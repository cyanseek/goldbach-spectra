module

/-
Pointwise bounds from three evaluations of a regularized logarithmic potential.
No lower bound for the number of Goldbach representations is assumed.
Released under the Apache License, Version 2.0.
-/
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Cast.Order.Ring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

open Finset
open Real (log)

namespace Potential

/-- Removing the shift costs at most a multiple of the negative shifted log. -/
theorem remove_shift {N t : ℝ} (ht : 1 ≤ t) (htN : t + 1 ≤ N) :
    0 ≤ log (N / t) + log ((t + 1) / N) ∧
    (log (N / t) + log ((t + 1) / N)) * log N ≤ 1 - log ((t + 1) / N) := by
  have ht' : 0 < t := by linarith
  have hn : 0 < N := by linarith
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < (t + 1) / t)
  have h₁ : log ((t + 1) / t) * t ≤ 1 := by
    have hc := mul_le_mul_of_nonneg_right h ht'.le
    rw [sub_mul, div_mul_cancel₀ _ ht'.ne', one_mul] at hc
    linarith
  have h₀ : 0 ≤ log ((t + 1) / t) := Real.log_nonneg
    ((one_le_div ht').mpr (by linarith))
  have h₂ := Real.log_le_sub_one_of_pos (by positivity : 0 < t+1)
  have h₃ := Real.log_le_log (by positivity) htN
  have h₄ : log ((t + 1) / t) ≤ 1 := by nlinarith
  have he : log (N / t) + log ((t + 1) / N) = log ((t + 1) / t) := by
    rw [Real.log_div hn.ne' ht'.ne', Real.log_div (by positivity) hn.ne',
      Real.log_div (by positivity) ht'.ne']
    ring
  rw [he, Real.log_div (by positivity) hn.ne']
  exact ⟨h₀, by nlinarith [mul_nonneg (sub_nonneg.mpr h₄) (sub_nonneg.mpr h₃)]⟩

theorem bound {L M A B : ℝ} (hl : 1 ≤ L) (hm : 0 ≤ M) (ha : |A + M| ≤ 8*M/L)
    (hlo : 0 ≤ B + A) (hhi : (B + A)*L ≤ M - A) :
    |B-M| ≤ 18*M/L := by
  have hp : 0 < L := by linarith
  have h1 : 8*M/L ≤ 8*M := (div_le_iff₀ hp).mpr (by nlinarith)
  obtain ⟨h₂,h₃⟩ := abs_le.mp ha
  have hc : B + A ≤ 10*M/L := (le_div_iff₀ hp).mpr (by linarith)
  have he : 18*M/L = 8*M/L + 10*M/L := by ring
  rw [he]
  exact abs_le.mpr ⟨by linarith [show 0 ≤ 10*M/L by positivity], by linarith⟩

/-- Empty finite sets are permitted. -/
theorem transport {α : Type*} (S : Finset α) (t : α → ℝ) (N : ℝ)
    (hL : 1 ≤ log N) (ht : ∀ x ∈ S, 1 ≤ t x ∧ t x + 1 ≤ N)
    (ha : |(∑ x ∈ S, log ((t x + 1) / N)) + S.card| ≤ 8*(S.card:ℝ)/log N) :
    |(∑ x ∈ S, log (N / t x)) - S.card| ≤ 18*(S.card:ℝ)/log N := by
  have hh := sum_le_sum (s := S) (fun i hi => (remove_shift (ht i hi).1 (ht i hi).2).2)
  have hl := sum_nonneg (s := S) (fun i hi => (remove_shift (ht i hi).1 (ht i hi).2).1)
  rw [sum_add_distrib] at hl
  rw [← sum_mul, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one] at hh
  exact bound hL (by positivity) ha hl hh

def holds (S : Finset ℕ) (N : ℝ) (u : ℝ) : Prop :=
  |(∑ x ∈ S, log (|u-(x:ℝ)/N|+1/N)) -
    (S.card:ℝ)*(u*log u+(1-u)*log (1-u)-1)| ≤ 8*(S.card:ℝ)/log N

def interior (S : Finset ℕ) (N : ℝ) : Prop :=
  ∀ x ∈ S, 1 ≤ (x:ℝ) ∧ (x:ℝ) + 1 ≤ N

theorem center (S : Finset ℕ) (N : ℝ) (hn : 0 < N) (hl : 1 ≤ log N)
    (hi : interior S N) (hc : holds S N (1/2)) :
    |(∑ x ∈ S, log (N / (1+|2*(x:ℝ)-N|))) - S.card| ≤ 18*(S.card:ℝ)/log N := by
  apply transport S (fun x => 1 + |2*(x:ℝ)-N|) N hl
  · intro x hx
    obtain ⟨a,b⟩ := hi x hx
    have h : |2*(x:ℝ)-N| ≤ N - 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact ⟨by linarith [abs_nonneg (2*(x:ℝ)-N)], by linarith⟩
  · have hlog : log (1/2) = -log 2 := by rw [one_div, Real.log_inv]
    have h1 : (1:ℝ)-1/2 = 1/2 := by norm_num
    unfold holds at hc
    rw [h1, hlog] at hc
    have ht (x : ℕ) : log ((1+|2*(x:ℝ)-N|+1)/N) =
        log (|1/2-(x:ℝ)/N|+1/N) + log 2 := by
      have he : |2*(x:ℝ)-N| = |1/2-(x:ℝ)/N| * (2*N) := by
        rw [← abs_of_pos (by positivity : (0 : ℝ) < 2*N), ← abs_mul, abs_sub_comm]
        congr 1
        field_simp
      rw [← Real.log_mul (by positivity) (by norm_num), he]
      congr 1
      field_simp
      ring
    simp_rw [ht, sum_add_distrib, sum_const, nsmul_eq_mul]
    convert hc using 2
    ring

theorem endpoints (S : Finset ℕ) (N : ℝ) (hn : 0 < N) (hl : 1 ≤ log N)
    (hi : interior S N) (h0 : holds S N 0) (h1 : holds S N 1) :
    |(∑ x ∈ S, log (N^2 / ((x:ℝ)*(N-x)))) - 2*S.card| ≤ 36*(S.card:ℝ)/log N := by
  have left : |(∑ x ∈ S, log (N / (x:ℝ))) - S.card| ≤ 18*(S.card:ℝ)/log N := by
    apply transport S (fun x => (x:ℝ)) N hl hi
    unfold holds at h0
    simp only [zero_sub, abs_neg, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hn.le),
      zero_mul, sub_zero, Real.log_one, one_mul, add_zero, zero_sub, mul_neg, mul_one,
      sub_neg_eq_add] at h0
    simpa only [add_div] using h0
  have right : |(∑ x ∈ S, log (N / (N-x))) - S.card| ≤ 18*(S.card:ℝ)/log N := by
    apply transport S (fun x => N-(x:ℝ)) N hl
    · intro x hx
      obtain ⟨a,b⟩ := hi x hx
      constructor <;> linarith
    · unfold holds at h1
      simp only [Real.log_one, mul_zero, sub_self, zero_mul, add_zero, zero_sub, mul_neg,
        mul_one, sub_neg_eq_add] at h1
      have he : (∑ x ∈ S, log ((N-(x:ℝ)+1)/N)) = ∑ x ∈ S, log (|1-(x:ℝ)/N|+1/N) := by
        refine sum_congr rfl ?_
        intro x hx
        have hu := (hi x hx).2
        rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_one hn).mpr (by linarith : (x:ℝ) ≤ N))),
          add_div, sub_div, div_self hn.ne']
      rw [he]
      exact h1
  have ht : (∑ x ∈ S, log (N^2 / ((x:ℝ)*(N-x)))) =
      (∑ x ∈ S, log (N / (x:ℝ))) + (∑ x ∈ S, log (N / (N-x))) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl ?_
    intro x hx
    obtain ⟨a,b⟩ := hi x hx
    have hp : (0:ℝ) < x := by linarith
    have hq : 0 < N-(x:ℝ) := by linarith
    rw [sq, mul_div_mul_comm, Real.log_mul (by positivity) (by positivity)]
  rw [ht, show 36*(S.card:ℝ)/log N = 18*(S.card:ℝ)/log N+18*(S.card:ℝ)/log N by ring]
  convert (abs_add_le _ _).trans (add_le_add left right) using 2
  ring

/-- Exact task formulations. -/
def potentialPrompt : Prop := by
  classical
  exact
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let S := (Finset.Icc (1:ℕ) (N-1)).filter fun x => Nat.Prime x ∧ Nat.Prime (N-x)
    let M : ℝ := S.card
    let L := Real.log (N:ℝ)
    let X := fun x : ℕ => (x:ℝ)/N
    let D := fun x y : ℕ => |X x-X y|
    ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
    let V := ∑ x ∈ S, Real.log (|u-X x|+1/(N:ℝ))
    |V - M*(u*Real.log u+(1-u)*Real.log (1-u)-1)| ≤ 8*M/L

def jacobianPrompt : Prop := by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let S := (Finset.Icc 1 (N-1)).filter fun x => x.Prime ∧ (N-x).Prime
    let M : ℝ := S.card
    let L := Real.log (N:ℝ)
    |(∑ x ∈ S, Real.log ((N:ℝ) / (1+|2*(x:ℝ)-N|))) - M| ≤ ε*M

def productPrompt : Prop := by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    let S := (Finset.Icc 1 (N-1)).filter fun x => x.Prime ∧ (N-x).Prime
    let M : ℝ := S.card
    let L := Real.log (N:ℝ)
    |(∑ x ∈ S, Real.log ((N:ℝ)^2 / ((x:ℝ)*((N:ℝ)-x)))) - 2*M| ≤ ε*M

def pairs (N : ℕ) := (Finset.Icc 1 (N-1)).filter fun x => x.Prime ∧ (N-x).Prime

theorem pairs_interior (N : ℕ) : interior (pairs N) N := by
  intro x hx
  have hu := mem_Icc.mp ((mem_filter.mp hx).1)
  exact ⟨by exact_mod_cast hu.1, by exact_mod_cast (show x + 1 ≤ N by omega)⟩

/-- The exact potential premise is used only at u = 0, 1/2 and 1. -/
theorem large (h : potentialPrompt) (ε : ℝ) (he : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      0 < (N : ℝ) ∧ 1 ≤ log N ∧ 36 / log N ≤ ε ∧
      ∀ u : ℝ, 0 ≤ u → u ≤ 1 → holds (pairs N) N u := by
  obtain ⟨n₀, hn⟩ := h
  obtain ⟨k,hk⟩ := exists_nat_ge (Real.exp (max 1 (36 / ε)))
  refine ⟨max k n₀, ?_⟩
  intro N hn₀ heven
  have ht : Real.exp (max 1 (36 / ε)) ≤ (N:ℝ) :=
    hk.trans (by exact_mod_cast le_of_max_le_left hn₀)
  have hp := (Real.exp_pos _).trans_le ht
  have hl := (Real.le_log_iff_exp_le hp).mpr ht
  have hl₁ := le_of_max_le_left hl
  have hl₂ := (div_le_iff₀ he).mp (le_of_max_le_right hl)
  exact ⟨hp, hl₁, (div_le_iff₀ (by linarith : 0 < log N)).mpr (by linarith),
    hn N (le_of_max_le_right hn₀) heven⟩

theorem jacobian : potentialPrompt → jacobianPrompt := by
  intro h ε he
  obtain ⟨m, hm⟩ := large h ε he
  refine ⟨m, ?_⟩
  intro N hN heven
  obtain ⟨hp, hl, ht, hu⟩ := hm N hN heven
  have hi := center (pairs N) N hp hl (pairs_interior N) (hu _ (by norm_num) (by norm_num))
  have hh : 18 / log N ≤ ε := by
    exact (div_le_div_of_nonneg_right (by norm_num : (18:ℝ) ≤ 36) (by linarith)).trans ht
  exact hi.trans (by
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right hh (by positivity))

theorem product : potentialPrompt → productPrompt := by
  intro h ε he
  obtain ⟨m, hm⟩ := large h ε he
  refine ⟨m, ?_⟩
  intro N hN heven
  obtain ⟨hp, hl, ht, hu⟩ := hm N hN heven
  have hi := endpoints (pairs N) N hp hl (pairs_interior N)
    (hu 0 le_rfl zero_le_one) (hu 1 zero_le_one le_rfl)
  exact hi.trans (by
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right ht (by positivity))

end Potential
