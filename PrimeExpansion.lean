module

public import Mathlib

/-!
# Finite support, residue and moment reductions

The hypotheses on collision counts, truncated fluctuations and local sums
stand separately from the estimates for prime sums.
-/
@[expose] public section
open Finset
open scoped Classical
noncomputable section

namespace PrimeExpansion

variable {α β : Type*} [DecidableEq β]

def mass (s : Finset α) (f : α → β) (b : β) : ℝ :=
  ∑ x ∈ s, if f x = b then (1:ℝ) else 0

lemma mass_total (s : Finset α) (f : α → β) :
    ∑ b ∈ s.image f, mass s f b = (s.card : ℝ) := by
  unfold mass
  rw [sum_comm]
  have h (x : α) (hx : x ∈ s) :
      ∑ b ∈ s.image f, (if f x = b then (1:ℝ) else 0) = 1 := by
    simp [mem_image_of_mem f hx]
  rw [sum_congr rfl h]
  simp

theorem collision_support (s : Finset α) (f : α → β) :
    (s.card:ℝ)^2 ≤ ((s.image f).card:ℝ) * ∑ b ∈ s.image f, mass s f b ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq (s.image f) (fun _ => (1:ℝ)) (mass s f)
  simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,mass_total] using h

def phi (v : (ℕ × ℕ) × ℕ) : ℕ := v.1.1*v.1.2+v.2

def triples (s : Finset ℕ) := (s ×ˢ s) ×ˢ s

theorem expansion (s : Finset ℕ) (N : ℕ) (hs : s.Nonempty)
    (h : (N:ℝ)^2 * (∑ b ∈ (triples s).image phi, mass (triples s) phi b ^ 2)
           ≤ 60 * (s.card:ℝ)^6) :
    N^2 ≤ 60*((triples s).image phi).card := by
  let cnt := ((triples s).image phi).card
  have hpos : 0 < (s.card:ℝ)^6 := pow_pos (Nat.cast_pos.mpr (card_pos.mpr hs)) _
  have hc := collision_support (triples s) phi
  have eq : ((triples s).card:ℝ)^2 = (s.card:ℝ)^6 := by
    simp only [triples,card_product,Nat.cast_mul]
    ring
  rw [eq] at hc
  have ht : (N:ℝ)^2 * (s.card:ℝ)^6 ≤ (60*(cnt:ℝ)) * (s.card:ℝ)^6 := by
    refine (mul_le_mul_of_nonneg_left hc (sq_nonneg (N:ℝ))).trans ?_
    have hm := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) cnt)
    unfold cnt at *
    convert hm using 1 <;> ring
  have hh := le_of_mul_le_mul_right ht hpos
  exact_mod_cast hh

theorem local_squares {ι : Type*} (s : Finset ι) (f g : ι → ℝ) {m : ℝ} (hm : 0 < m)
    (hg : ∀ i ∈ s, |g i| ≤ 3/m) (hf : ∑ i ∈ s, (f i)^2 ≤ 2/m) :
    ∑ i ∈ s, (f i*g i)^2 ≤ 18/m^3 := by
  calc
    _ ≤ ∑ i ∈ s, (f i)^2*(3/m)^2 := by
      apply sum_le_sum
      intro i hi
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hg i hi) 2) (sq_nonneg _)
    _ = (∑ i ∈ s, (f i)^2)*(3/m)^2 := (sum_mul _ _ _).symm
    _ ≤ (2/m)*(3/m)^2 := mul_le_mul_of_nonneg_right hf (sq_nonneg _)
    _ = 18/m^3 := by field_simp; ring

lemma normalization {x : ℝ} (h : x ≤ 13/4) :
    12*x/(1-2*(1/20))^4 < 60 := by
  rw [div_lt_iff₀ (by norm_num)]
  norm_num
  linarith

/-- Two residue tests on opposite sides of a fixed target. -/
theorem coincident {R : Type*} [CommRing R] (x N h k : R) :
    x+h=0 ∧ N-x+k=0 ↔ x = -h ∧ N+h+k=0 := by
  constructor
  · rintro ⟨hx,hy⟩
    exact ⟨eq_neg_of_add_eq_zero_left hx,by linear_combination hx + hy⟩
  · rintro ⟨rfl,he⟩
    exact ⟨neg_add_cancel _,by simpa using he⟩

theorem same_side {R : Type*} [CommRing R] (x h k : R)
    (ha : x+h=0) (hb : x+k=0) : h=k := by
  linear_combination ha - hb

theorem pairing_weight (p : ℝ) (hp : 0 < p) :
    (1/p)*(1-1/p)^2+(1-1/p)*(-1/p)^2=1/p-1/p^2 := by
  field_simp
  ring

theorem reflected_scale (a b μ u c : ℝ) :
    u*((a-μ)/c) + (-u)*((b-μ)/c) = u*((a-b)/c) := by ring

/-- A locally positive model can miss few points if the squared error is small. -/
theorem missed {ι : Type*} (s : Finset ι) (r h : ι → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hh : ∀ n ∈ s, b ≤ h n) :
    ((s.filter fun n => r n = 0).card:ℝ)*b^2 ≤
      ∑ n ∈ s, (r n - h n)^2 := by
  let t := s.filter fun n => r n = 0
  calc
    _ = ∑ _ ∈ t, b^2 := by simp [t]
    _ ≤ ∑ n ∈ t, (r n-h n)^2 := by
      apply sum_le_sum
      intro n hn
      obtain ⟨ha,hz⟩ := mem_filter.mp hn
      rw [hz,zero_sub,neg_sq]
      exact pow_le_pow_left₀ hb (hh n ha) _
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)

/-- Fix a nonzero first entry. At most two choices of the second entry can be lost. -/
theorem local_choices {K : Type*} [Field K] (A : Finset K)
    (a n u v : K) (ha : a≠0) (hh : ∀ x : K, x ∉ A → x=u ∨ x=v) :
    A.card ≤ (A.filter fun b => n-a*b ∈ A).card + 2 := by
  let t := A.filter fun b => n-a*b ∈ A
  have hs : A ⊆ t ∪ {(n-u)/a, (n-v)/a} := by
    intro b hb
    by_cases he : n-a*b ∈ A
    · exact mem_union_left _ (mem_filter.mpr ⟨hb,he⟩)
    · apply mem_union_right
      rcases hh _ he with h|h
      · exact mem_insert.mpr (Or.inl ((eq_div_iff ha).mpr (by linear_combination -h)))
      · exact mem_insert.mpr (Or.inr (mem_singleton.mpr
          ((eq_div_iff ha).mpr (by linear_combination -h))))
  have hc : (insert ((n-u)/a) ({(n-v)/a} : Finset K)).card ≤ 2 := by
    exact (card_insert_le _ _).trans (by simp)
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left hc _))

end PrimeExpansion
