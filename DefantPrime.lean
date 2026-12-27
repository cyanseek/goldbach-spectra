/-
Chebyshev's period-30 factorial ratio gives a prime between a and 8a/5
for every natural number a ≥ 4, without an external prime-gap assumption.
-/
module
public import Mathlib

@[expose] public section
noncomputable section
open Finset Real Chebyshev
open ArithmeticFunction hiding log
namespace Defant

/-- Logarithm of the factorial of the integer part. -/
def T (x : ℝ) : ℝ := ∑ i ∈ Ioc 0 ⌊x⌋₊, log i

theorem T_sum {n N : ℕ} (hn : n ≤ N) :
    (∑ i ∈ Ioc 0 n, log i) =
    ∑ d ∈ Ioc 0 N, ((n/d : ℕ) : ℝ) * Λ d := by
  calc
    _ = ∑ i ∈ Ioc 0 n, ∑ d ∈ Ioc 0 N, if d ∣ i then Λ d else 0 := by
      refine sum_congr rfl fun i hi => ?_
      obtain ⟨hi0, hin⟩ := mem_Ioc.mp hi
      have he : (Ioc 0 N).filter (fun d => d ∣ i) = i.divisors := by
        ext d
        rw [mem_filter, mem_Ioc, Nat.mem_divisors]
        exact ⟨fun h => ⟨h.2,hi0.ne'⟩, fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hi0,
          (Nat.le_of_dvd hi0 h.1).trans (hin.trans hn)⟩,h.1⟩⟩
      rw [← sum_filter, he, vonMangoldt_sum]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      have he : (Ioc 0 n).filter (fun i => d ∣ i) =
          (range n.succ).filter (fun i => i ≠ 0 ∧ d ∣ i) := by
        ext i
        simp only [mem_filter, mem_Ioc, mem_range]
        omega
      rw [← sum_filter, he, sum_const, Nat.card_multiples', nsmul_eq_mul]

theorem T_div (x : ℝ) (j : ℕ) :
    T (x / j) =
      ∑ d ∈ Ioc 0 ⌊x⌋₊, ((⌊x⌋₊ / d / j : ℕ) : ℝ) * Λ d := by
  rw [T, Nat.floor_div_natCast, T_sum (Nat.div_le_self _ j)]
  exact sum_congr rfl fun d _ => by rw [Nat.div_div_eq_div_mul, Nat.mul_comm j,
    ← Nat.div_div_eq_div_mul]

theorem period30 (k : ℕ) :
    k + k/30 ≤ 1 + k/2 + k/3 + k/5 := by
  omega

theorem factorial_ratio (x : ℝ) :
    T x + T (x/30) - T (x/2) - T (x/3) - T (x/5) ≤ ψ x := by
  have h30 := T_div x 30
  have h2 := T_div x 2
  have h3 := T_div x 3
  have h5 := T_div x 5
  norm_num only [Nat.cast_ofNat] at h2 h3 h5 h30
  rw [h30, h2, h3, h5, T, T_sum (le_refl _), ← sum_add_distrib,
    ← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib, psi]
  refine sum_le_sum fun d _ => ?_
  have h := period30 (⌊x⌋₊/d)
  have hu : (((⌊x⌋₊/d : ℕ) : ℝ) + (⌊x⌋₊/d/30 : ℕ)) ≤
      1 + (⌊x⌋₊/d/2 : ℕ) + (⌊x⌋₊/d/3 : ℕ) + (⌊x⌋₊/d/5 : ℕ) := by exact_mod_cast h
  linarith only [mul_le_mul_of_nonneg_right hu (vonMangoldt_nonneg (n := d))]

theorem T_bounds {x k : ℝ} (hk : 1 ≤ k) (hx : k ≤ x) :
    x/k*(log x - log k) - x/k - log x + 1 ≤ T (x/k) ∧
    T (x/k) ≤ x/k*(log x - log k) - x/k + log x + 1 := by
  have hk0 : 0 < k := by linarith
  have hx0 : 0 < x := hk0.trans_le hx
  have h1 := (one_le_div hk0).mpr hx
  have hl := Real.le_sum_log h1
  have hu := Real.sum_log_le h1
  rw [log_div hx0.ne' hk0.ne'] at hl hu
  unfold T
  constructor <;> linarith [log_nonneg hk]

theorem log_ratio :
    33 / 25 * log 2 ≤ (14 * log 2 + 9 * log 3 + 5 * log 5) / 30 := by
  have h3 := log_le_log (by norm_num : (0 : ℝ) < 2 ^ 11) (by norm_num : (2 : ℝ)^11 ≤ 3^7)
  have h5 := log_le_log (by norm_num : (0 : ℝ) < 2 ^ 23) (by norm_num : (2 : ℝ)^23 ≤ 5^10)
  rw [log_pow, log_pow] at h3 h5
  push_cast at h3 h5
  linarith [log_two_gt_d9]

theorem psi_bound {x : ℝ} (hx : 30 ≤ x) :
    33 / 25 * log 2 * x - 5 * log x - 1 ≤ ψ x := by
  have h1 : x * log x - x - log x + 1 ≤ T x :=
    Real.le_sum_log (by linarith : 1 ≤ x)
  have h30 := (T_bounds (by norm_num : (1 : ℝ) ≤ 30) hx).1
  have h2 := (T_bounds (by norm_num : (1 : ℝ) ≤ 2) (by linarith : 2 ≤ x)).2
  have h3 := (T_bounds (by norm_num : (1 : ℝ) ≤ 3) (by linarith : 3 ≤ x)).2
  have h5 := (T_bounds (by norm_num : (1 : ℝ) ≤ 5) (by linarith : 5 ≤ x)).2
  have hf : log 30 = log 2 + log 3 + log 5 := by
    rw [show (30:ℝ) = 2*3*5 by norm_num, log_mul (by norm_num) (by norm_num),
      log_mul (by norm_num) (by norm_num)]
  rw [hf] at h30
  linarith only [h1,h30,h2,h3,h5,factorial_ratio x,
    mul_le_mul_of_nonneg_right log_ratio (by linarith : 0 ≤ x)]

theorem theta_bound {x : ℝ} (hx : 1048576 ≤ x) : 5/4 * log 2 * x < θ x := by
  have hx0 : 0 < x := by linarith
  have hs : 1024 ≤ √x := by
    rw [le_sqrt (by norm_num) hx0.le]
    linarith
  have hp : 0 < √x := by linarith
  have hl := log_le_sub_one_of_pos (show 0 < √x / 1024 by positivity)
  rw [log_div hp.ne' (by norm_num), log_sqrt hx0.le, show (1024 : ℝ) = 2 ^ 10 by norm_num,
    log_pow] at hl
  norm_num at hl
  have hlog : 48 * log x ≤ √x * log 2 := by
    linarith only [hl,hs,log_two_lt_d9,mul_lt_mul_of_pos_left log_two_gt_d9 hp]
  have hxs := mul_le_mul_of_nonneg_left hlog hp.le
  rw [← mul_assoc (√x) (√x), ← sq, sq_sqrt hx0.le] at hxs
  have hone : 1 ≤ log x := by
    have h := log_le_log (by norm_num : (0 : ℝ) < 2 ^ 2) (by linarith : (2:ℝ)^2 ≤ x)
    rw [log_pow] at h
    push_cast at h
    linarith [log_two_gt_d9]
  linarith only [psi_bound (by linarith : 30 ≤ x),
    psi_sub_theta_le (by linarith : 1 ≤ x),hxs,hone,
    mul_le_mul_of_nonneg_right hs (by linarith : 0 ≤ log x),
    mul_pos (show 0 < log 2 by linarith [log_two_gt_d9]) hx0]

theorem prime_large (a : ℕ) (ha : 655360 ≤ a) :
    ∃ t : ℕ, t.Prime ∧ a < t ∧ 5*t ≤ 8*a := by
  have ha' : (655360 : ℝ) ≤ a := by exact_mod_cast ha
  have hl := theta_bound (by linarith : (1048576:ℝ) ≤ 8*a/5)
  have hu := theta_le_log4_mul_x (by positivity : (0:ℝ) ≤ a)
  rw [show (4:ℝ) = 2^2 by norm_num, log_pow] at hu
  push_cast at hu
  have hlt : θ a < θ (8*a/5) := by linarith
  by_contra! h
  have hsub : ((Ioc 0 ⌊(8:ℝ)*a/5⌋₊).filter Nat.Prime) ⊆
      ((Ioc 0 ⌊(a:ℝ)⌋₊).filter Nat.Prime) := by
    intro t ht
    obtain ⟨htt,hp⟩ := mem_filter.mp ht
    obtain ⟨ht0,htr⟩ := mem_Ioc.mp htt
    have htt' : (t:ℝ) ≤ 8*a/5 :=
      (Nat.le_floor_iff (by positivity : (0:ℝ) ≤ 8*a/5)).mp htr
    have hu' : 5*t ≤ 8*a := by exact_mod_cast (show (5:ℝ)*t ≤ 8*a by linarith)
    have hta : t ≤ a := le_of_not_gt fun hta => (h t hp hta).not_ge hu'
    rw [Nat.floor_natCast]
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨ht0,hta⟩,hp⟩
  exact hlt.not_ge (sum_le_sum_of_subset_of_nonneg hsub fun t ht _ =>
    log_nonneg (by exact_mod_cast (mem_filter.mp ht).2.one_lt.le))

theorem descend {a : ℕ} (t u : ℕ) (ht : t.Prime) (hu : 5*t ≤ 8*u)
    (h : a < u → ∃ p : ℕ, p.Prime ∧ a < p ∧ 5*p ≤ 8*a) (ha : a < t) :
    ∃ p : ℕ, p.Prime ∧ a < p ∧ 5*p ≤ 8*a := by
  by_cases hlt : a < u
  · exact h hlt
  exact ⟨t,ht,ha,by omega⟩

set_option maxHeartbeats 2400000 in
theorem prime_interval (a : ℕ) (ha : 4 ≤ a) :
    ∃ t : ℕ, t.Prime ∧ a < t ∧ 5*t ≤ 8*a := by
  by_cases hl : 655360 ≤ a
  · exact prime_large a hl
  have hs : a < 806581 := by omega
  revert hs
  refine descend 806581 504121 (by norm_num1) (by norm_num1) ?_
  refine descend 504121 315083 (by norm_num1) (by norm_num1) ?_
  refine descend 315083 196927 (by norm_num1) (by norm_num1) ?_
  refine descend 196927 123091 (by norm_num1) (by norm_num1) ?_
  refine descend 123091 76943 (by norm_num1) (by norm_num1) ?_
  refine descend 76943 48091 (by norm_num1) (by norm_num1) ?_
  refine descend 48091 30059 (by norm_num1) (by norm_num1) ?_
  refine descend 30059 18787 (by norm_num1) (by norm_num1) ?_
  refine descend 18787 11743 (by norm_num1) (by norm_num1) ?_
  refine descend 11743 7351 (by norm_num1) (by norm_num1) ?_
  refine descend 7351 4603 (by norm_num1) (by norm_num1) ?_
  refine descend 4603 2879 (by norm_num1) (by norm_num1) ?_
  refine descend 2879 1801 (by norm_num1) (by norm_num1) ?_
  refine descend 1801 1129 (by norm_num1) (by norm_num1) ?_
  refine descend 1129 709 (by norm_num1) (by norm_num1) ?_
  refine descend 709 449 (by norm_num1) (by norm_num1) ?_
  refine descend 449 283 (by norm_num1) (by norm_num1) ?_
  refine descend 283 179 (by norm_num1) (by norm_num1) ?_
  refine descend 179 113 (by norm_num1) (by norm_num1) ?_
  refine descend 113 73 (by norm_num1) (by norm_num1) ?_
  refine descend 73 47 (by norm_num1) (by norm_num1) ?_
  refine descend 47 31 (by norm_num1) (by norm_num1) ?_
  refine descend 31 23 (by norm_num1) (by norm_num1) ?_
  refine descend 23 17 (by norm_num1) (by norm_num1) ?_
  refine descend 17 11 (by norm_num1) (by norm_num1) ?_
  refine descend 11 7 (by norm_num1) (by norm_num1) ?_
  refine descend 7 5 (by norm_num1) (by norm_num1) ?_
  exact fun h => ⟨5,by decide,h,by omega⟩

end Defant
