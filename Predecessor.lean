module

public import Mathlib

/-!
# Ratios and collisions on a set of predecessors

All finite reductions are independent of sieve or Goldbach estimates.
-/
@[expose] public section
open Finset
open scoped Classical

namespace Predecessor

def red (v : ℕ × ℕ) := (v.1 / v.1.gcd v.2, v.2 / v.1.gcd v.2)

lemma mul_identity (r s g h : ℕ) : (r*g)*(s*h)=(s*g)*(r*h) := by ring

lemma circle_identity {K : Type*} [CommRing K] (u v g h : K) :
    (h*v+g*u)^2+(h*u-g*v)^2=(h*v-g*u)^2+(h*u+g*v)^2 := by ring

theorem circle_equation {a b c d : ℕ} (hac : c ≤ a) (hdb : b ≤ d)
    (he : a^2+b^2=c^2+d^2) :
    (a-c)*(a+c)=(d-b)*(d+b) := by
  zify [hac,hdb] at *
  nlinarith

theorem no_parallel {K : Type*} [Field K] (u v : K) (hu : u ≠ 0)
    (hv : v ≠ 0) (h : u^2 ≠ v^2) (h' : u^2 ≠ -v^2) :
    v/u ≠ u/v ∧ v/u ≠ -(u/v) := by
  constructor
  · intro he
    rw [div_eq_div_iff hu hv] at he
    exact h (by simpa only [sq] using he.symm)
  · intro he
    rw [← neg_div,div_eq_div_iff hu hv] at he
    exact h' (by linear_combination he)

lemma red_mul {g : ℕ} (hg : 0 < g) (a b : ℕ) : red (g*a,g*b)=red (a,b) := by
  simp only [red,Nat.gcd_mul_left,Nat.mul_div_mul_left _ _ hg]

theorem line_iff {a b r s : ℕ} (hr : 0 < r) (hc : r.Coprime s) :
    s*a = r*b ↔ ∃ g, a=r*g ∧ b=s*g := by
  constructor
  · intro he
    have hd : r ∣ s*a := he.symm ▸ (dvd_mul_right r b)
    obtain ⟨g,hg⟩ := hc.dvd_of_dvd_mul_left hd
    exact ⟨g,hg,Nat.eq_of_mul_eq_mul_left hr (by rw [← he,hg]; ring)⟩
  · rintro ⟨g,rfl,rfl⟩
    ring

theorem rectangle {a b c d : ℕ} (ha : 0<a) (he : a*b=c*d) :
    ∃ r s g h : ℕ, r.Coprime s ∧ a=r*g ∧ c=s*g ∧ d=r*h ∧ b=s*h := by
  let g := a.gcd c
  let r := a/g
  let s := c/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left c ha
  have hc : r.Coprime s := Nat.coprime_div_gcd_div_gcd hg
  have h₁ : r*g = a := Nat.div_mul_cancel (Nat.gcd_dvd_left a c)
  have h₂ : s*g = c := Nat.div_mul_cancel (Nat.gcd_dvd_right a c)
  have hr : 0 < r := Nat.pos_of_ne_zero fun hz => by rw [hz,zero_mul] at h₁; omega
  have hl : s*d=r*b := Nat.mul_right_cancel hg (by
    calc
      s*d*g=s*g*d := by ring
      _=r*g*b := by rw [h₁,h₂,he]
      _=r*b*g := by ring)
  obtain ⟨h,hd,hb⟩ := (line_iff hr hc).mp hl
  exact ⟨r,s,g,h,hc,h₁.symm,h₂.symm,hd,hb⟩

theorem circles {a b c d : ℕ} (hac : c < a) (hdb : b ≤ d) (he : a^2+b^2=c^2+d^2) :
    ∃ u v g h : ℕ, u.Coprime v ∧ a-c=u*g ∧ d-b=v*g ∧ d+b=u*h ∧ a+c=v*h :=
  rectangle (Nat.sub_pos_of_lt hac) (circle_equation hac.le hdb he)

theorem reduction_card (s : Finset (ℕ × ℕ)) (K : ℕ)
    (h : ∀ a ∈ s, 0 < a.1 ∧ a.1.gcd a.2 ≤ K) :
    s.card ≤ K*(s.image red).card := by
  apply card_le_mul_card_image
  intro b _
  have hs : s.filter (fun a => red a=b) ⊆
      (Icc 1 K).image (fun g => (b.1*g,b.2*g)) := by
    rintro ⟨x,y⟩ hv
    obtain ⟨ha,he⟩ := mem_filter.mp hv
    have hh := h _ ha
    refine mem_image.mpr ⟨x.gcd y,mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left y hh.1,hh.2⟩,?_⟩
    rw [← he]
    simp only [red,Nat.div_mul_cancel (Nat.gcd_dvd_left x y),
      Nat.div_mul_cancel (Nat.gcd_dvd_right x y)]
  exact ((card_le_card hs).trans card_image_le).trans (by rw [Nat.card_Icc]; omega)

theorem support {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ a ∈ s, f a)^2 ≤ ((s.filter fun a => f a ≠ 0).card:ℝ) *
      ∑ a ∈ s, (f a)^2 := by
  let t := s.filter fun a => f a ≠ 0
  have ht : t ⊆ s := filter_subset _ _
  have hsum : (∑ a ∈ t, f a) = ∑ a ∈ s, f a :=
    sum_subset ht (fun _ ha hn => by_contra fun hh => hn (mem_filter.mpr ⟨ha,hh⟩))
  have h := sum_mul_sq_le_sq_mul_sq t (fun _ => (1:ℝ)) f
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,hsum] at h
  exact h.trans <| mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg ht fun _ _ _ => sq_nonneg _) (Nat.cast_nonneg _)

end Predecessor
