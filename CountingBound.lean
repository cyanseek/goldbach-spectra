module

public import Mathlib

/-!
# Two elementary bounds for counting by a primorial cutoff

The primorial condition gives a logarithmic range for the cutoff.
Within that range the ratio of a cutoff to its logarithm is uniformly
bounded in terms of the logarithms of the original variable.
-/

public section
namespace CountingBound

theorem range : ∃ a b : ℝ, 1 ≤ a ∧ 1 ≤ b ∧ ∀ x y : ℕ, 3 ≤ x → primorial y ≤ x →
    ((y+1:ℕ):ℝ) ≤ a * Real.log x + b := by
  obtain ⟨c,hc⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨4, 4*c^2+8, by norm_num, by nlinarith [sq_nonneg c], ?_⟩
  intro x y hx hxy
  push_cast
  have hx₁ : 1 ≤ (x:ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
  have hl := Real.log_nonneg hx₁
  by_cases hy : 7 ≤ y
  · have ht : Chebyshev.theta y ≤ Real.log x := by
      rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]
      exact Real.log_le_log (Nat.cast_pos.mpr (primorial_pos _)) (by exact_mod_cast hxy)
    have hy₁ := Nat.cast_nonneg (α:=ℝ) y
    have hp := Chebyshev.psi_ge_of_seven_le hy
    have hp' : (y:ℝ)/2 ≤ (y:ℝ) * Real.log 2 := by
      nlinarith [Real.log_two_gt_d9]
    have he : c * Real.sqrt y ≤ (y:ℝ)/4 + c^2 := by
      nlinarith [sq_nonneg (Real.sqrt y - 2*c), Real.sq_sqrt hy₁]
    linarith [hc y]
  · have hy₁ : (y:ℝ) ≤ 6 := by exact_mod_cast (show y ≤ 6 by omega)
    nlinarith [sq_nonneg c]

private theorem log_vs_root {y : ℝ} (hy : 2 ≤ y) :
    Real.log y ≤ 3 * Real.sqrt (y / Real.log y) := by
  have hp : 0 < y := by linarith
  have hl := Real.log_pos (show 1 < y by linarith)
  have hb := Real.pow_div_factorial_le_exp (Real.log y) hl.le 3
  rw [Real.exp_log hp] at hb
  norm_num [Nat.factorial] at hb
  have hq : (Real.log y)^2 ≤ 6 * (y / Real.log y) := by
    rw [← mul_div_assoc, le_div_iff₀ hl]
    linarith
  have hn : 0 ≤ y / Real.log y := by positivity
  nlinarith [Real.sq_sqrt hn, Real.sqrt_nonneg (y / Real.log y)]

private theorem ratio {A u y : ℝ} (ha : 2 ≤ A) (hu : 1 < u) (hy : 2 ≤ y)
    (h : y ≤ A * u) : y / Real.log y ≤ 2 * A * (u / Real.log u) := by
  have hup : 0 < u := by linarith
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hlu : 0 < Real.log u := Real.log_pos hu
  rw [← mul_div_assoc, div_le_div_iff₀ hly hlu]
  by_cases hs : Real.log u ≤ 2 * Real.log y
  · have hy₀ : 0 ≤ y := by linarith
    have ha₀ : 0 ≤ A := by linarith
    exact (mul_le_mul h hs hlu.le (by positivity)).trans_eq (by ring)
  · have hys : y^2 ≤ u := by
      have hyp : 0 < y := by linarith
      apply (Real.log_le_log_iff (by positivity : 0 < y^2) hup).mp
      rw [Real.log_pow]
      norm_num
      linarith
    have hu₁ : Real.log u ≤ 2 * Real.sqrt u := by
      have hh := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hup)
      rw [Real.log_sqrt hup.le] at hh
      linarith
    have hy₁ : 1/2 ≤ Real.log y := by
      linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num) hy]
    calc
      _ ≤ Real.sqrt u * (2 * Real.sqrt u) :=
        mul_le_mul (Real.le_sqrt_of_sq_le hys) hu₁ hlu.le (Real.sqrt_nonneg _)
      _ = 2*u := by nlinarith [Real.sq_sqrt hup.le]
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right ha hup.le]

theorem bound {a b C : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hC : 0 < C) :
    ∃ K : ℝ, 0<K ∧ ∀ x : ℕ, 3 ≤ x → ∀ Y : ℕ, 2 ≤ Y →
      (Y:ℝ) ≤ a * Real.log x + b →
      40 * Real.log Y + C * Real.sqrt (Y / Real.log Y) ≤
        K * Real.sqrt (Real.log x / Real.log (Real.log x)) := by
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  refine ⟨(120+C)*Real.sqrt (2*(a+b)), by positivity, ?_⟩
  intro x hx Y hY hr
  have hx' : 1 < Real.log x := by
    have hx₁ : (3:ℝ) ≤ x := by exact_mod_cast hx
    linarith [Real.log_three_gt_d9, Real.log_le_log (by norm_num) hx₁]
  have hy' : (2:ℝ) ≤ Y := by exact_mod_cast hY
  have h := ratio (show 2 ≤ a+b by linarith) hx' hy' (by nlinarith)
  have hs := Real.sqrt_le_sqrt h
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2*(a+b))] at hs
  calc
    _ ≤ (120+C)*Real.sqrt (Y / Real.log Y) := by linarith [log_vs_root hy']
    _ ≤ _ := (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 120+C)).trans_eq
      (by ring)

end CountingBound
