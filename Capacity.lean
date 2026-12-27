module

/-
A deterministic passage from polynomial sampling to Vandermonde capacity.
The arithmetic sampling hypothesis remains open.
Released under the Apache License, Version 2.0.
-/
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

open Finset Polynomial

namespace Capacity

/-- Chebyshev's monic minimax inequality, with an arbitrary nonnegative bound. -/
theorem monic_bound {n : ℕ} {Q : ℝ[X]} (hm : Q.Monic)
    (hn : Q.natDegree ≤ n) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |Q.eval t| ≤ c) :
    1 ≤ (2 : ℝ) ^ (n - 1) * c := by
  let b := (2 : ℝ) ^ (n - 1)
  by_contra! hf
  have hbpos : 0 < b := by unfold b; positivity
  have hc' : c < b⁻¹ := by
    rw [← one_div, lt_div_iff₀ hbpos, mul_comm]
    exact hf
  let r := (c + b⁻¹) / 2
  have hr : 0 < r := by unfold r; positivity
  have hcr : c ≤ r := by unfold r; linarith
  have hrb : r < b⁻¹ := by unfold r; linarith
  have hyp : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |(C r⁻¹ * Q).eval t| ≤ 1 := by
    intro t ht
    rw [eval_mul, eval_C, abs_mul, abs_of_pos (inv_pos.mpr hr), inv_mul_le_iff₀ hr, mul_one]
    exact (hb t ht).trans hcr
  have h := Chebyshev.leadingCoeff_le_of_forall_abs_le_one
    (degree_le_of_natDegree_le ((natDegree_C_mul_le _ _).trans hn)) hyp
  rw [leadingCoeff_mul, leadingCoeff_C, hm.leadingCoeff, mul_one] at h
  have hi := (inv_le_iff_one_le_mul₀ hr).mp h
  rw [← one_div, lt_div_iff₀ hbpos, mul_comm] at hrb
  exact (not_lt_of_ge hi) hrb

/-- A one-step extension works for an arbitrary finite set of labels and real coordinates. -/
theorem grow {α : Type*} [DecidableEq α] (S T : Finset α) (g : α → ℝ)
    (sample : ∀ P : ℝ[X], P.natDegree ≤ T.card → ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      ∃ x ∈ S, |P.eval u| ≤ 2 * |P.eval (g x)|) :
    ∃ x ∈ S, x ∉ T ∧ (1 / 4 : ℝ) ^ T.card ≤ ∏ y ∈ T, |g x - g y| := by
  obtain ⟨z, hz, _⟩ := sample 1 (by simp) 0 le_rfl zero_le_one
  by_cases h0 : T.card = 0
  · have ht := card_eq_zero.mp h0
    exact ⟨z, hz, by simp [ht], by simp [ht]⟩
  let P : ℝ[X] := ∏ y ∈ T, (X - C (g y))
  let Q : ℝ[X] := ∏ y ∈ T, (X - C (2 * g y - 1))
  have hp : P.natDegree = T.card := natDegree_finsetProd_X_sub_C_eq_card _ _
  obtain ⟨x, hx, hmax⟩ := exists_max_image S (fun i => |P.eval (g i)|) ⟨z, hz⟩
  let a := |P.eval (g x)|
  have ha : 0 ≤ a := abs_nonneg _
  have hb : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |Q.eval t| ≤ 2 ^ T.card * (2 * a) := by
    intro t ht
    obtain ⟨i, hi, hu⟩ := sample P hp.le ((t + 1) / 2) (by linarith [ht.1]) (by linarith [ht.2])
    have ev : Q.eval t = 2 ^ T.card * P.eval ((t + 1) / 2) := by
      unfold Q P
      rw [eval_prod, eval_prod, ← prod_const, ← prod_mul_distrib]
      refine prod_congr rfl ?_
      intro y _
      simp only [eval_sub, eval_X, eval_C]
      ring
    rw [ev, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ T.card)]
    exact mul_le_mul_of_nonneg_left
      (hu.trans (mul_le_mul_of_nonneg_left (hmax i hi) (by norm_num))) (by positivity)
  have h := monic_bound (n := T.card) (Q := Q) (monic_prod_X_sub_C _ _)
    (natDegree_finsetProd_X_sub_C_eq_card _ _).le (by positivity) hb
  have hn : (2 : ℝ) ^ (T.card - 1) * 2 = 2 ^ T.card := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ T.card)]
  have hv : (1 / 4 : ℝ) ^ T.card ≤ a := by
    rw [div_pow, one_pow, div_le_iff₀ (by positivity)]
    calc
      _ ≤ _ := h
      _ = a * ((2 ^ (T.card - 1) * 2) * 2 ^ T.card) := by ring
      _ = a * 4 ^ T.card := by rw [hn, ← mul_pow]; norm_num
  have hprod : a = ∏ y ∈ T, |g x - g y| := by
    unfold a P
    simp only [eval_prod, eval_sub, eval_X, eval_C, abs_prod]
  rw [hprod] at hv
  refine ⟨x, hx, ?_, hv⟩
  intro hxt
  have he : ∏ y ∈ T, |g x - g y| = 0 := prod_eq_zero hxt (by simp)
  rw [he] at hv
  exact (not_lt_of_ge hv) (by positivity)

/-- The double product counts both orientations of each edge. -/
theorem insert_volume {α : Type*} [DecidableEq α] (T : Finset α) (g : α → ℝ)
    {x : α} (hx : x ∉ T) :
    (∏ i ∈ insert x T, ∏ j ∈ (insert x T).erase i, |g i - g j|) =
    (∏ i ∈ T, ∏ j ∈ T.erase i, |g i - g j|) * (∏ i ∈ T, |g x - g i|) ^ 2 := by
  rw [prod_insert hx, erase_insert hx]
  have h : (∏ i ∈ T, ∏ j ∈ (insert x T).erase i, |g i - g j|) =
      ∏ i ∈ T, (|g x - g i| * ∏ j ∈ T.erase i, |g i - g j|) := by
    refine prod_congr rfl ?_
    intro i hi
    have hxi : x ≠ i := by rintro rfl; contradiction
    rw [erase_insert_of_ne hxi, prod_insert (by simp [hx]), abs_sub_comm (g i) (g x)]
  rw [h, prod_mul_distrib]
  ring

/-- Norming to capacity. Only degree less than d is needed, with sampling loss at most 2. -/
theorem norming_capacity {α : Type*} [DecidableEq α] (S : Finset α) (g : α → ℝ)
    (d : ℕ) (sample : ∀ P : ℝ[X], P.natDegree < d → ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      ∃ x ∈ S, |P.eval u| ≤ 2 * |P.eval (g x)|) :
    ∃ T : Finset α, T ⊆ S ∧ T.card = d ∧
      (1 / 4 : ℝ) ^ (d * (d - 1)) ≤ ∏ i ∈ T, ∏ j ∈ T.erase i, |g i - g j| := by
  induction d with
  | zero => exact ⟨∅, by simp⟩
  | succ d ih =>
    obtain ⟨T, hT, ht, hvol⟩ := ih (fun P hP => sample P (by omega))
    obtain ⟨x, hx, hxT, hprod⟩ := grow S T g (fun P hP => sample P (by omega))
    refine ⟨insert x T, insert_subset hx hT, by rw [card_insert_of_notMem hxT, ht], ?_⟩
    have he : (d + 1) * (d + 1 - 1) = d * (d - 1) + T.card * 2 := by
      rw [ht]
      cases d with
      | zero => simp
      | succ k => simp only [Nat.succ_sub_one]; ring
    rw [insert_volume T g hxT, he, pow_add, pow_mul _ T.card 2]
    exact mul_le_mul hvol (pow_le_pow_left₀ (by positivity) hprod 2) (by positivity)
      ((by positivity : (0 : ℝ) ≤ (1 / 4) ^ (d * (d - 1))).trans hvol)

/-- Pointwise form retaining the input degree parameter. -/
theorem from_sampling (S : Finset ℕ) (g : ℕ → ℝ) (L : ℝ) (hL : 1 ≤ L)
    (hs : ∀ P : ℝ[X], (P.natDegree : ℝ) ≤ L ^ 3 →
      ∀ u : ℝ, 0 ≤ u → u ≤ 1 → ∃ x ∈ S, |P.eval u| ≤ (1 + 1 / L) * |P.eval (g x)|)
    (d : ℕ) (hd : (d : ℝ) ≤ L ^ 3 + 1) :
    ∃ T : Finset ℕ, T ⊆ S ∧ T.card = d ∧
      (1 / 4 : ℝ) ^ (d * (d - 1)) ≤ ∏ i ∈ T, ∏ j ∈ T.erase i, |g i - g j| := by
  apply norming_capacity S g d
  intro P hp u hu hu'
  have hpd : (P.natDegree : ℝ) + 1 ≤ d := by exact_mod_cast hp
  obtain ⟨x, hx, hv⟩ := hs P (by linarith) u hu hu'
  have hij : 1 / L ≤ 1 := by rw [div_le_iff₀ (by linarith : 0 < L), one_mul]; exact hL
  exact ⟨x, hx, hv.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))⟩

/-- The two statements below are hypotheses and goals, not asserted arithmetic facts. -/
def normingPrompt : Prop := by
  classical
  exact
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let S := (Finset.Icc (1:ℕ) (N-1)).filter fun x => Nat.Prime x ∧ Nat.Prime (N-x)
    let M : ℝ := S.card
    let L := Real.log (N:ℝ)
    let X := fun x : ℕ => (x:ℝ)/N
    let D := fun x y : ℕ => |X x-X y|
    ∀ P : Polynomial ℝ, (P.natDegree:ℝ) ≤ L^3 →
    ∀ u : ℝ, 0 ≤ u → u ≤ 1 → ∃ x ∈ S, |P.eval u| ≤ (1+1/L)*|P.eval (X x)|

def capacityPrompt : Prop := by
  classical
  exact
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let S := (Finset.Icc (1:ℕ) (N-1)).filter fun x => Nat.Prime x ∧ Nat.Prime (N-x)
    let M : ℝ := S.card
    let L := Real.log (N:ℝ)
    let X := fun x : ℕ => (x:ℝ)/N
    let D := fun x y : ℕ => |X x-X y|
    ∀ d : ℕ, L ≤ (d:ℝ) → (d:ℝ) ≤ L^2 →
    ∃ T : Finset ℕ, T ⊆ S ∧ T.card = d ∧
     ((1:ℝ)/4)^(d*(d-1)) ≤ ∏ x ∈ T, ∏ y ∈ T.erase x, D x y

/-- The original sampling statement implies the original capacity statement. -/
theorem target : normingPrompt → capacityPrompt := by
  rintro ⟨n₀, h⟩
  obtain ⟨k, hk⟩ := exists_nat_ge (Real.exp 1)
  refine ⟨max k n₀, ?_⟩
  intro N hn he
  have hn' : Real.exp 1 ≤ (N : ℝ) := hk.trans (by exact_mod_cast (le_of_max_le_left hn))
  have hL : 1 ≤ Real.log (N : ℝ) :=
    (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hn')).mpr hn'
  have h23 : Real.log (N : ℝ) ^ 2 ≤ Real.log (N : ℝ) ^ 3 :=
    pow_le_pow_right₀ hL (by decide)
  dsimp only
  intro d _ hd
  exact from_sampling _ _ _ hL (h N (le_of_max_le_right hn) he) d (by linarith)

end Capacity
