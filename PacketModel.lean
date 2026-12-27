module

public import Mathlib

/-!
# Finite arithmetic for centred packets, large-prime gaps and rough complements

The distributional inputs are separate from these elementary statements.
-/

@[expose] public section
open Finset
open scoped Classical

namespace PacketModel

def pairs (N : ℕ) : Finset ℕ :=
  (Icc 1 (N-1)).filter fun x => x.Prime ∧ (N-x).Prime

def offsets (N : ℕ) :=
  ((pairs N).filter fun x => 2*x<N).image fun x => N-2*x

def triples (N : ℕ) :=
  (((offsets N) ×ˢ (offsets N)) ×ˢ (offsets N)).filter fun v =>
    v.1.1 < v.1.2 ∧ v.1.2 < v.2 ∧ v.1.1*v.2=v.1.2^2

def test (k a : ℕ) := a < k ∧ (k-a).Prime ∧ (k+a).Prime

lemma offset {k a : ℕ} (ha : 0 < a) (h : test k a) : 2*a ∈ offsets (2*k) := by
  obtain ⟨hl,hp,hq⟩ := h
  have hx : k-a ∈ pairs (2*k) := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hp,?_⟩
    rwa [show 2*k-(k-a)=k+a by omega]
  exact mem_image.mpr ⟨k-a,mem_filter.mpr ⟨hx,by omega⟩,by omega⟩

theorem geometric {k r : ℕ} (hr : 1 < r) (s : Finset ℕ)
    (h : ∀ a ∈ s, 0 < a ∧ test k a ∧ test k (r*a) ∧ test k (r^2*a)) :
    s.card ≤ (triples (2*k)).card := by
  let f := fun a : ℕ => ((2*a, 2*(r*a)), 2*(r^2*a))
  have hm : s.image f ⊆ triples (2*k) := by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    obtain ⟨hp,h₁,h₂,h₃⟩ := h a ha
    have hlt : a < r*a := by simpa using Nat.mul_lt_mul_of_pos_right hr hp
    have hlt' : r*a < r^2*a := by
      rw [sq, mul_assoc]
      simpa using Nat.mul_lt_mul_of_pos_right hr (show 0<r*a by omega)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨offset hp h₁,
      offset (by omega) h₂⟩,offset (by omega) h₃⟩,by dsimp [f]; omega,
      by dsimp [f]; omega, by dsimp [f]; ring⟩
  have hi : Set.InjOn f ↑s := by
    intro a _ b _ he
    have ht := congrArg (fun z : (ℕ × ℕ) × ℕ => z.1.1) he
    dsimp [f] at ht
    omega
  rw [← card_image_of_injOn hi]
  exact card_le_card hm

theorem at_most_four {X d : ℕ} (hX : 17 ≤ X) (hd : 0 < d) (hd' : d ≤ 2*X)
    (s : Finset ℕ) (h : ∀ p ∈ s, p.Prime ∧ p ∣ d ∧ X ≤ p^4) :
    s.card ≤ 4 := by
  have hs : s ⊆ d.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨(h p hp).1,(h p hp).2.1,hd.ne'⟩
  have hprod : (∏ p ∈ s, p) ≤ d :=
    (prod_le_prod_of_subset_of_one_le hs (fun p hp _ =>
      (Nat.mem_primeFactors.mp hp).1.pos)).trans
        (Nat.le_of_dvd hd (Nat.prod_primeFactors_dvd d))
  have hc := prod_le_prod (s:=s) (f:=fun _ => X) (g:=fun p => p^4)
    (fun p hp => (h p hp).2.2)
  rw [prod_const,prod_pow] at hc
  by_contra! hl
  have h₁ : X^5 ≤ (2*X)^4 :=
    (Nat.pow_le_pow_right (by omega : 0 < X) hl).trans
      (hc.trans (Nat.pow_le_pow_left (hprod.trans hd') 4))
  have h₂ := Nat.mul_lt_mul_of_pos_right (show 16<X by omega)
    (show 0<X^4 by positivity)
  nlinarith

theorem inclusion {n : ℕ} (h : n ≤ 4) :
    (if n=0 then (1:ℤ) else 0) = 1-(n:ℤ)+n.choose 2-n.choose 3+n.choose 4 := by
  interval_cases n <;> decide

theorem gap_fraction {J : ℝ} (h : J ≤ 1/6) :
    0.517 < 1-Real.log 2+(Real.log 2)^2/2-J/6 := by
  have he : Real.log 2 ≤ 0.7 := Real.log_two_lt_d9.le.trans (by norm_num)
  nlinarith [sq_nonneg (Real.log 2-0.7)]

def omegaCount (m : ℕ) := ∑ p ∈ m.primeFactors, m.factorization p

lemma count_list (l : List ℕ) (s : Finset ℕ) (h : ∀ p ∈ l, p ∈ s) :
    ∑ p ∈ s, l.count p = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have hl : ∀ p ∈ l, p ∈ s := fun p hp => h p (List.mem_cons_of_mem a hp)
    simp only [List.count_cons,beq_iff_eq,sum_add_distrib,ih hl,List.length_cons]
    simp [ha]

lemma omega_length {m : ℕ} (hm : m ≠ 0) : omegaCount m = m.primeFactorsList.length := by
  unfold omegaCount
  simp only [← Nat.primeFactorsList_count_eq]
  apply count_list
  intro p hp
  obtain ⟨ha,hb⟩ := (Nat.mem_primeFactorsList hm).mp hp
  exact Nat.mem_primeFactors.mpr ⟨ha,hb,hm⟩

theorem rough_cases {N m : ℕ} (hm : 2 ≤ m) (hu : m ≤ N)
    (h : ∀ p ∈ m.primeFactors, N < p^3) :
    (m.Prime ∧ omegaCount m = 1) ∨
    (¬ m.Prime ∧ omegaCount m = 2 ∧ ∃ a b : ℕ,
      a.Prime ∧ b.Prime ∧ N < a^3 ∧ N < b^3 ∧ m=a*b) := by
  have hm' : m ≠ 0 := by omega
  have he := Nat.prod_primeFactorsList hm'
  have hl := omega_length hm'
  have hp (p : ℕ) (hh : p ∈ m.primeFactorsList) : p.Prime ∧ N < p^3 := by
    obtain ⟨ha,hb⟩ := (Nat.mem_primeFactorsList hm').mp hh
    exact ⟨ha,h p (Nat.mem_primeFactors.mpr ⟨ha,hb,hm'⟩)⟩
  match hc : m.primeFactorsList with
  | [] =>
    rw [hc] at he
    simp only [List.prod_nil] at he
    omega
  | [a] =>
    have ha := hp a (by rw [hc]; simp)
    rw [hc] at he hl
    simp only [List.prod_cons,List.prod_nil,mul_one] at he
    exact Or.inl ⟨he ▸ ha.1,hl⟩
  | [a,b] =>
    have ha := hp a (by rw [hc]; simp)
    have hb := hp b (by rw [hc]; simp)
    rw [hc] at he hl
    simp only [List.prod_cons,List.prod_nil,mul_one] at he
    right
    refine ⟨?_,hl,a,b,ha.1,hb.1,ha.2,hb.2,he.symm⟩
    intro hh
    rw [Nat.primeFactorsList_prime hh] at hc
    simp at hc
  | a :: b :: c :: l =>
    have ha := hp a (by rw [hc]; simp)
    have hb := hp b (by rw [hc]; simp)
    have hd := hp c (by rw [hc]; simp)
    have hdiv : a*b*c ∣ m := by
      refine ⟨l.prod,?_⟩
      rw [hc] at he
      simpa only [List.prod_cons,mul_assoc] using he.symm
    have h₁ : (N+1)^3 ≤ (a*b*c)^3 := by
      rw [mul_pow,mul_pow, show (N+1)^3 = (N+1)*(N+1)*(N+1) by ring]
      exact Nat.mul_le_mul (Nat.mul_le_mul ha.2 hb.2) hd.2
    have h₂ := Nat.pow_le_pow_left ((Nat.le_of_dvd (by omega) hdiv).trans hu) 3
    exact False.elim ((Nat.pow_lt_pow_left (Nat.lt_succ_self N) (by decide : (3:ℕ) ≠ 0)).not_ge
      (h₁.trans h₂))

def rough (N : ℕ) :=
  (Icc 2 (N-2)).filter fun p => p.Prime ∧ ∀ r ∈ (N-p).primeFactors, N < r^3

def one (N : ℕ) := (rough N).filter fun p => (N-p).Prime

def two (N : ℕ) := (rough N).filter fun p => ¬(N-p).Prime

noncomputable def signed (N : ℕ) := ∑ p ∈ rough N, (-1:ℝ)^(omegaCount (N-p))

theorem split (N : ℕ) : signed N = (two N).card-((one N).card:ℝ) := by
  have hcase (p : ℕ) (hp : p ∈ rough N) :
      (-1:ℝ)^(omegaCount (N-p)) =
        (if ¬(N-p).Prime then (1:ℝ) else 0) - (if (N-p).Prime then 1 else 0) := by
    obtain ⟨hb,_,hh⟩ := mem_filter.mp hp
    have h := mem_Icc.mp hb
    rcases rough_cases (show 2≤N-p by omega) (Nat.sub_le _ _) hh with ⟨ha,ha'⟩|⟨ha,ha',_⟩
    · simp [ha,ha']
    · simp [ha,ha']
  unfold signed two one
  rw [sum_congr rfl hcase,sum_sub_distrib,← sum_filter,← sum_filter]
  simp

theorem one_le (N : ℕ) : (one N).card ≤ (pairs N).card := by
  apply card_le_card
  intro p hp
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
  obtain ⟨hb,ha,_⟩ := mem_filter.mp h₁
  have h := mem_Icc.mp hb
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,ha,h₂⟩

theorem surplus_bound (N : ℕ)
    (h : (N:ℝ) ≤ 10*(Real.log N)^2*(-signed N)) :
    (N:ℝ) ≤ 10*(Real.log N)^2*(pairs N).card := by
  rw [split,neg_sub] at h
  exact h.trans <| mul_le_mul_of_nonneg_left
    ((sub_le_self _ (Nat.cast_nonneg _)).trans (Nat.cast_le.mpr (one_le N))) (by positivity)

end PacketModel
