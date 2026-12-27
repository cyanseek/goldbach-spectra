module

public import Recoverability

/-!
# One freely weighted duplicate makes every real Fourier power essential

Write a finite abelian group additively. The set S represents its quotient
by the subgroup {0,h}. A signal may be nonzero on S and at h.
No restriction to positive or prime indicators is imposed.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace PowerWitness

variable {G : Type*} [AddCommGroup G] [Fintype G] {h t : G} {S : Finset G}

def half (S : Finset G) (h : G) : Prop := ∀ x, x+h ∈ S ↔ x ∉ S

def ft (f : G → ℂ) (χ : AddChar G ℂ) := ∑ x, f x * χ x

def powers (f : G → ℂ) (χ : AddChar G ℂ) := ‖ft f χ‖^2

def corr (t : G) (f : G → ℂ) := ∑ x, f x * f (x+t)

def spike (x : G) (a : G) : ℂ := if x = a then 1 else 0

def base (χ : AddChar G ℂ) (h x : G) := spike x 0 + χ h * spike x h

def wave (χ : AddChar G ℂ) (S : Finset G) (x : G) :=
  if x ∈ S then χ x + (-χ) x else 0

omit [Fintype G] in
lemma order_two (χ : AddChar G ℂ) (hh : h+h = 0) :
    χ h = 1 ∨ χ h = -1 := by
  rw [← mul_self_eq_one_iff, ← χ.map_add_eq_mul, hh, χ.map_zero_eq_one]

omit [Fintype G] in
lemma self_neg (hh : h+h = 0) (χ : AddChar G ℂ) : (-χ) h = χ h := by
  rw [AddChar.neg_apply, show -h = h from (neg_eq_of_add_eq_zero_left hh)]

lemma real_signals (χ : AddChar G ℂ) (hh : h+h = 0) (S : Finset G) (x : G) :
    conj (base χ h x) = base χ h x ∧ conj (wave χ S x) = wave χ S x := by
  constructor
  · have hχ : conj (χ h) = χ h := by rw [← χ.map_neg_eq_conj]; exact self_neg hh χ
    by_cases he : x = h <;> simp [base,spike,hχ,he]
  · by_cases hx : x ∈ S
    · rw [wave,ite_eq_left hx,AddChar.neg_apply,χ.map_neg_eq_conj,map_add,
        starRingEnd_self_apply,add_comm]
    · simp [wave,hx]

lemma base_fourier (χ ψ : AddChar G ℂ) (h : G) :
    ft (base χ h) ψ = 1 + χ h * ψ h := by
  unfold ft base spike
  simp [add_mul, sum_add_distrib]

lemma vanishing (hs : half S h) (χ : AddChar G ℂ) (hne : χ ≠ 0) (hh : χ h = 1) :
    ∑ x ∈ S, χ x = 0 := by
  let f (x : G) := if x ∈ S then χ x else 0
  have he : ∀ x, f x + f (x+h) = χ x := by
    intro x
    by_cases hx : x ∈ S <;> simp [f, hs x, hx, χ.map_add_eq_mul, hh]
  have hz := (AddChar.sum_eq_zero_iff_ne_zero.mpr hne)
  simp_rw [← he] at hz
  rw [sum_add_distrib, show ∑ x, f (x+h) = ∑ x, f x from Equiv.sum_comp (Equiv.addRight h) f] at hz
  have hzero : ∑ x, f x = 0 := by
    apply (mul_eq_zero.mp (show (2:ℂ) * ∑ x, f x = 0 by rw [two_mul]; exact hz)).resolve_left
    norm_num
  simpa [f] using hzero

lemma wave_fourier (hs : half S h) (hh : h+h = 0)
    (χ ψ : AddChar G ℂ) (h₁ : ψ ≠ χ) (h₂ : ψ ≠ -χ) (he : ψ h = χ h) :
    ft (wave χ S) ψ = 0 := by
  have h' : χ h * ψ h = 1 := by rw [he,← χ.map_add_eq_mul,hh,χ.map_zero_eq_one]
  have hu := vanishing hs (χ + ψ) (fun h => h₂ (neg_eq_iff_eq_neg.mp (neg_eq_of_add_eq_zero_left h)))
    (by rw [AddChar.add_apply,h'])
  have hv := vanishing hs (-χ + ψ)
    (fun h => h₁ (by simpa using neg_eq_of_add_eq_zero_left h))
    (by rw [AddChar.add_apply,self_neg hh,h'])
  unfold ft wave
  simp only [ite_mul,zero_mul,add_mul,← AddChar.add_apply]
  rw [← sum_filter,show univ.filter (fun x => x ∈ S) = S by ext; simp,
    sum_add_distrib,hu,hv,add_zero]

lemma same_powers (hs : half S h) (hh : h+h = 0)
    (χ ψ : AddChar G ℂ) (h₁ : ψ ≠ χ) (h₂ : ψ ≠ -χ) :
    powers (base χ h + wave χ S) ψ = powers (base χ h - wave χ S) ψ := by
  have hu (f g : G → ℂ) : ft (f+g) ψ = ft f ψ + ft g ψ := by
    simp [ft,add_mul,sum_add_distrib]
  have hv (f g : G → ℂ) : ft (f-g) ψ = ft f ψ - ft g ψ := by
    simp [ft,sub_mul,sum_sub_distrib]
  rw [powers,powers,hu,hv]
  by_cases he : ψ h = χ h
  · rw [wave_fourier hs hh χ ψ h₁ h₂ he,add_zero,sub_zero]
  · have hz : ft (base χ h) ψ = 0 := by
      rw [base_fourier]
      rcases order_two χ hh with hc|hc <;> rcases order_two ψ hh with hp|hp <;>
        simp_all
    rw [hz,zero_add,zero_sub,norm_neg]

lemma polar (ht : t+t = 0) (f g : G → ℂ) :
    corr t (f+g) - corr t (f-g) = 4 * ∑ x, f x * g (x+t) := by
  have he : ∑ x, g x * f (x+t) = ∑ x, f x * g (x+t) := by
    refine Fintype.sum_equiv (Equiv.addRight t) _ _ fun x => ?_
    change g x * f (x+t) = f (x+t) * g (x+t+t)
    rw [add_assoc,ht,add_zero,mul_comm]
  calc
    _ = 2*(∑ x, f x * g (x+t)) + 2*(∑ x, g x * f (x+t)) := by
      rw [corr,corr,← sum_sub_distrib,mul_sum,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro x _
      simp only [Pi.add_apply,Pi.sub_apply]
      ring
    _ = _ := by rw [he]; ring

lemma distinct_total (hs : half S h) (ht : t+t = 0) (htS : t ∈ S) (χ : AddChar G ℂ) :
    corr t (base χ h + wave χ S) - corr t (base χ h - wave χ S) = 8 * χ t := by
  have hn : h+t ∉ S := by rw [add_comm,hs t]; exact not_not.mpr htS
  have hw : wave χ S (h+t) = 0 := by simp [wave,hn]
  have hwt : wave χ S t = 2 * χ t := by rw [wave,ite_eq_left htS,self_neg ht,two_mul]
  rw [polar ht]
  simp [base,spike,add_mul,sum_add_distrib,hw,hwt]
  ring

/-- Real-valued inputs on the half system with one additional point. -/
def Allowed (S : Finset G) (h : G) (f : G → ℂ) : Prop :=
  ∀ x, conj (f x) = f x ∧ (x ∉ S → x ≠ h → f x = 0)

theorem witnesses (hs : half S h) (h₀ : (0:G) ∈ S) (hh : h+h = 0)
    (ht : t+t = 0) (htS : t ∈ S) (χ : AddChar G ℂ) :
    ∃ f g : G → ℂ, Allowed S h f ∧ Allowed S h g ∧
    corr t f - corr t g = 8 * χ t ∧
    ∀ ψ, ψ ≠ χ → ψ ≠ -χ → powers f ψ = powers g ψ := by
  refine ⟨base χ h + wave χ S,base χ h - wave χ S,?_,?_,
    distinct_total hs ht htS χ, fun ψ => same_powers hs hh χ ψ⟩
  all_goals
    intro x
    obtain ⟨hu,hv⟩ := real_signals χ hh S x
    constructor
    · simp only [Pi.add_apply,Pi.sub_apply,map_add,map_sub,hu,hv]
    · intro hx hx'
      have hn : x ≠ 0 := fun he => hx (he.symm ▸ h₀)
      simp [wave,base,spike,hx,hx',hn]

/-- No decoder from a fixed family of powers can omit a whole conjugate pair. -/
theorem necessary (hs : half S h) (h₀ : (0:G) ∈ S) (hh : h+h = 0)
    (ht : t+t = 0) (htS : t ∈ S) (I : Set (AddChar G ℂ))
    (d : (I → ℝ) → ℂ)
    (hd : ∀ f, Allowed S h f → d (fun ψ : I => powers f ψ) = corr t f)
    (χ : AddChar G ℂ) : χ ∈ I ∨ -χ ∈ I := by
  by_contra! hmiss
  obtain ⟨f,g,hf,hg,hc,he⟩ := witnesses hs h₀ hh ht htS χ
  have heq : (fun ψ : I => powers f ψ) = fun ψ : I => powers g ψ := by
    ext ψ
    exact he ψ (fun h => hmiss.1 (h ▸ ψ.property)) (fun h => hmiss.2 (h ▸ ψ.property))
  rw [← hd f hf,← hd g hg,heq, sub_self] at hc
  rcases order_two χ ht with h|h <;> rw [h] at hc <;> norm_num at hc

end PowerWitness
