module

public import Mathlib

/-!
# A finite lower bound for simultaneous sieves

Truncate inclusion-exclusion separately in each group, with a correction
for the sum of all local errors. This file only uses finite operations.
-/

@[expose] public section
noncomputable section
open Finset

namespace ContactSieve

def trunc (n k : ℕ) : ℝ := ∑ j ∈ range (k+1), (-1:ℝ)^j * (n.choose j:ℝ)

def clean (n : ℕ) : ℝ := if n=0 then 1 else 0

lemma trunc_succ (n k : ℕ) : trunc (n+1) k = (-1:ℝ)^k * (n.choose k:ℝ) := by
  induction k with
  | zero => simp [trunc]
  | succ k ih =>
    rw [trunc, sum_range_succ, ← trunc, ih, Nat.choose_succ_succ, Nat.cast_add, pow_succ]
    ring

lemma trunc_zero (k : ℕ) : trunc 0 k = 1 := by
  induction k with
  | zero => simp [trunc]
  | succ k ih =>
    rw [trunc, sum_range_succ, ← trunc, ih, Nat.choose_eq_zero_of_lt (by omega)]
    simp

lemma envelope (n k : ℕ) :
    trunc n (2*k+1) ≤ clean n ∧ clean n ≤ trunc n (2*k) ∧ 0 ≤ clean n := by
  cases n with
  | zero => simp [clean, trunc_zero]
  | succ n =>
    rw [trunc_succ, trunc_succ, pow_succ, pow_mul]
    simp [clean]

lemma width (n k : ℕ) :
    trunc n (2*k) - trunc n (2*k+1) = (n.choose (2*k+1):ℝ) := by
  have h : trunc n (2*k+1) = trunc n (2*k) + (-1:ℝ)^(2*k+1) * n.choose (2*k+1) := by
    rw [trunc, sum_range_succ, ← trunc]
  rw [h, pow_succ, pow_mul]
  norm_num

variable {ι : Type*} [DecidableEq ι]

def loss (s : Finset ι) (u l : ι → ℝ) :=
  ∑ i ∈ s, (u i-l i) * ∏ j ∈ s.erase i, u j

def lower (s : Finset ι) (u l : ι → ℝ) :=
  (∏ i ∈ s, u i) - loss s u l

lemma loss_insert {s : Finset ι} {i : ι} (hi : i ∉ s) (u l : ι → ℝ) :
    loss (insert i s) u l = (u i-l i) * (∏ j ∈ s, u j) + u i * loss s u l := by
  rw [loss, sum_insert hi, erase_insert hi, loss, mul_sum]
  congr 1
  apply sum_congr rfl
  intro j hj
  have hne : i ≠ j := ne_of_mem_of_not_mem hj hi |>.symm
  rw [erase_insert_of_ne hne, prod_insert (notMem_mono (erase_subset ..) hi)]
  ring

lemma loss_nonneg (s : Finset ι) (u t l : ι → ℝ)
    (ht : ∀ i ∈ s, 0 ≤ t i) (hl : ∀ i ∈ s, l i ≤ t i) (hu : ∀ i ∈ s, t i ≤ u i) :
    0 ≤ loss s u l := by
  exact sum_nonneg fun i hi => mul_nonneg (sub_nonneg.mpr ((hl i hi).trans (hu i hi)))
    (prod_nonneg fun j hj =>
      (ht j (mem_of_mem_erase hj)).trans (hu j (mem_of_mem_erase hj)))

theorem lower_le (s : Finset ι) (u t l : ι → ℝ)
    (ht : ∀ i ∈ s, 0 ≤ t i) (hl : ∀ i ∈ s, l i ≤ t i) (hu : ∀ i ∈ s, t i ≤ u i) :
    lower s u l ≤ ∏ i ∈ s, t i := by
  induction s using Finset.induction_on with
  | empty => simp [lower,loss]
  | @insert i s hi ih =>
    have hin : ∀ j ∈ s, j ∈ insert i s := fun _ hj => mem_insert_of_mem hj
    have ht' := fun j hj => ht j (hin j hj)
    have hl' := fun j hj => hl j (hin j hj)
    have hu' := fun j hj => hu j (hin j hj)
    have ht0 := ht i (mem_insert_self ..)
    have hu0 := hu i (mem_insert_self ..)
    have hl0 := hl i (mem_insert_self ..)
    have hprod : 0 ≤ ∏ j ∈ s, u j :=
      prod_nonneg fun j hj => (ht' j hj).trans (hu' j hj)
    have hsum := loss_nonneg s u t l ht' hl' hu'
    have hih := mul_le_mul_of_nonneg_left (ih ht' hl' hu') ht0
    rw [lower, prod_insert hi, loss_insert hi, prod_insert hi]
    rw [lower] at hih
    nlinarith only [hih, mul_le_mul_of_nonneg_right hl0 hprod,
      mul_le_mul_of_nonneg_right hu0 hsum]

theorem clean_lower (s : Finset ι) (n k : ι → ℕ) :
    lower s (fun i => trunc (n i) (2*k i)) (fun i => trunc (n i) (2*k i+1))
      ≤ ∏ i ∈ s, clean (n i) :=
  lower_le s _ _ _ (fun i _ => (envelope (n i) (k i)).2.2)
    (fun i _ => (envelope (n i) (k i)).1)
    (fun i _ => (envelope (n i) (k i)).2.1)

theorem model_lower (s : Finset ι) (u t l e : ι → ℝ)
    (ht : ∀ i ∈ s, 0 ≤ t i) (hu : ∀ i ∈ s, t i ≤ u i)
    (he : ∀ i ∈ s, u i-l i ≤ e i*u i)
    (hs : (∑ i ∈ s, e i) ≤ (1/4:ℝ)) :
    (3/4:ℝ) * (∏ i ∈ s, t i) ≤ lower s u l := by
  have hpu : ∀ i ∈ s, 0 ≤ u i := fun i hi => (ht i hi).trans (hu i hi)
  have hsum : loss s u l ≤ (1/4:ℝ) * ∏ i ∈ s, u i := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (prod_nonneg hpu))
    rw [loss, sum_mul]
    apply sum_le_sum
    intro i hi
    have hn : 0 ≤ ∏ j ∈ s.erase i, u j :=
      prod_nonneg fun j hj => hpu j (mem_of_mem_erase hj)
    apply (mul_le_mul_of_nonneg_right (he i hi) hn).trans_eq
    rw [mul_assoc, mul_comm (u i), prod_erase_mul _ _ hi]
  have hp := prod_le_prod₀ ht hu
  rw [lower]
  linarith only [hsum, hp]

theorem transferred {α : Type*} (S : Finset α) (s : Finset ι)
    (n : α → ι → ℕ) (k : ι → ℕ) (u t l e : ι → ℝ)
    (ht : ∀ i ∈ s, 0 ≤ t i) (hu : ∀ i ∈ s, t i ≤ u i)
    (he : ∀ i ∈ s, u i-l i ≤ e i*u i)
    (hs : (∑ i ∈ s, e i) ≤ (1/4:ℝ))
    (E : ℝ) (hE : S.card * lower s u l - E ≤
      ∑ x ∈ S, lower s (fun i => trunc (n x i) (2*k i)) (fun i => trunc (n x i) (2*k i+1))) :
    S.card * ((3/4:ℝ) * ∏ i ∈ s, t i) - E ≤ ∑ x ∈ S, ∏ i ∈ s, clean (n x i) := by
  have hmod := mul_le_mul_of_nonneg_left (model_lower s u t l e ht hu he hs)
    (Nat.cast_nonneg S.card : 0 ≤ (S.card:ℝ))
  have hsum := hE.trans (sum_le_sum fun x _ => clean_lower s (n x) k)
  linarith only [hmod, hsum]

end ContactSieve
