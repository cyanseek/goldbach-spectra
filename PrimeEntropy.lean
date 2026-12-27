module

public import Mathlib

/-!
# Prime subsets of small total distance from a center

A bound for primes in intervals of all locations gives an explicit entropy
bound for subsets. All sums and products in the argument are finite.
-/
@[expose] public section
noncomputable section
open Finset

namespace PrimeEntropy

def near (Y : ℕ) : Finset (Finset ℕ) :=
  ((Nat.primesLE (2*Y)).powerset).filter (fun s => (∑ p ∈ s, Nat.dist p Y) ≤ 6*Y)

def weight (Y H p : ℕ) : ℝ := Real.exp (-((Nat.dist p Y : ℝ) / H))

def shell (Y H j : ℕ) : Finset ℕ :=
  (Nat.primesLE (2*Y)).filter fun p => Nat.dist p Y / H = j

lemma shell_cover (Y H j : ℕ) (hH : 2 ≤ H) :
    shell Y H j ⊆
      ((Ioc (Y-(j*H+H)) (Y-(j*H+H)+H)).filter Nat.Prime) ∪
      ((Ioc (Y+j*H-1) (Y+j*H-1+H)).filter Nat.Prime) := by
  intro p hp
  obtain ⟨hp,hj⟩ := mem_filter.mp hp
  have prime := Nat.prime_of_mem_primesLE hp
  have hpos := prime.pos
  have hlo := Nat.div_mul_le_self (Nat.dist p Y) H
  have hhi := Nat.lt_mul_div_succ (Nat.dist p Y) (show 0 < H by omega)
  rw [hj] at hlo
  rw [hj, Nat.mul_add, Nat.mul_one, mul_comm H j] at hhi
  rw [mem_union]
  by_cases he : p ≤ Y
  · rw [Nat.dist_eq_sub_of_le he] at hlo hhi
    exact Or.inl (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, prime⟩)
  · rw [Nat.dist_eq_sub_of_le_right (by omega : Y ≤ p)] at hlo hhi
    exact Or.inr (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, prime⟩)

lemma shell_size (C : ℝ)
    (hC : ∀ a H : ℕ, 2 ≤ H →
      (((Ioc a (a+H)).filter Nat.Prime).card : ℝ) * Real.log H ≤ C * H)
    (Y H j : ℕ) (hH : 2 ≤ H) :
    ((shell Y H j).card : ℝ) ≤ 2 * C * H / Real.log H := by
  have hlog := Real.log_pos (show 1 < (H : ℝ) by exact_mod_cast (show 1 < H by omega))
  apply (le_div_iff₀ hlog).mpr
  have hs := (card_le_card (shell_cover Y H j hH)).trans (card_union_le _ _)
  have hr := Nat.cast_le (α:=ℝ) |>.mpr hs
  rw [Nat.cast_add] at hr
  apply (mul_le_mul_of_nonneg_right hr hlog.le).trans
  rw [add_mul]
  linarith only [hC (Y-(j*H+H)) H hH, hC (Y+j*H-1) H hH]

lemma weight_bound (Y H j p : ℕ) (hH : 2 ≤ H) (hp : p ∈ shell Y H j) :
    weight Y H p ≤ (1/2 : ℝ)^j := by
  have hlo := Nat.div_mul_le_self (Nat.dist p Y) H
  rw [(mem_filter.mp hp).2] at hlo
  have hh : 0 < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj : (j : ℝ) ≤ (Nat.dist p Y : ℝ) / H :=
    (le_div_iff₀ hh).mpr (by exact_mod_cast hlo)
  calc
    _ ≤ Real.exp (-(j : ℝ)) := Real.exp_le_exp.mpr (neg_le_neg hj)
    _ = Real.exp (-1)^j := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ _ := by
      apply pow_le_pow_left₀ (Real.exp_pos _).le
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) Real.exp_one_gt_two.le

lemma shell_mass (C : ℝ)
    (hC : ∀ a H : ℕ, 2 ≤ H →
      (((Ioc a (a+H)).filter Nat.Prime).card : ℝ) * Real.log H ≤ C * H)
    (Y H j : ℕ) (hH : 2 ≤ H) :
    ∑ p ∈ shell Y H j, weight Y H p ≤ 2*C*H / Real.log H * (1/2 : ℝ)^j := by
  apply (sum_le_sum (fun p hp => weight_bound Y H j p hH hp)).trans
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (shell_size C hC Y H j hH) (by positivity)

lemma mass (C : ℝ) (hC0 : 0 < C)
    (hC : ∀ a H : ℕ, 2 ≤ H →
      (((Ioc a (a+H)).filter Nat.Prime).card : ℝ) * Real.log H ≤ C * H)
    (Y H : ℕ) (hH : 2 ≤ H) :
    ∑ p ∈ Nat.primesLE (2*Y), weight Y H p ≤ 4*C*H / Real.log H := by
  have maps (p : ℕ) (hp : p ∈ Nat.primesLE (2*Y)) :
      Nat.dist p Y / H ∈ range (Y+1) := by
    rw [mem_range]
    have h := Nat.le_of_mem_primesLE hp
    have hl := Nat.div_le_self (Nat.dist p Y) H
    by_cases he : p ≤ Y
    · rw [Nat.dist_eq_sub_of_le he] at hl ⊢
      omega
    · rw [Nat.dist_eq_sub_of_le_right (by omega : Y ≤ p)] at hl ⊢
      omega
  have hg : ∑ j ∈ range (Y+1), (1/2 : ℝ)^j ≤ 2 := by
    linarith only [geom_sum_mul_neg (1/2 : ℝ) (Y+1), show 0 ≤ (1/2 : ℝ)^(Y+1) by positivity]
  have hlog := Real.log_pos (show 1 < (H : ℝ) by exact_mod_cast (show 1 < H by omega))
  calc
    _ = ∑ j ∈ range (Y+1), ∑ p ∈ shell Y H j, weight Y H p :=
      (sum_fiberwise_of_maps_to (g:=fun p => Nat.dist p Y / H) maps (weight Y H)).symm
    _ ≤ ∑ j ∈ range (Y+1), 2*C*H / Real.log H * (1/2 : ℝ)^j :=
      sum_le_sum fun j _ => shell_mass C hC Y H j hH
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 2*C*H / Real.log H)).trans_eq
        (by ring)

lemma partition (Y H : ℕ) :
    ∑ s ∈ (Nat.primesLE (2*Y)).powerset, ∏ p ∈ s, weight Y H p ≤
      Real.exp (∑ p ∈ Nat.primesLE (2*Y), weight Y H p) := by
  rw [← prod_add_one, Real.exp_sum]
  exact prod_le_prod₀ (fun p _ => add_nonneg (Real.exp_pos _).le zero_le_one)
    (fun p _ => Real.add_one_le_exp _)

lemma charge {Y H : ℕ} (s : Finset ℕ) (hs : s ∈ near Y) :
    Real.exp (-(6*(Y : ℝ) / H)) ≤ ∏ p ∈ s, weight Y H p := by
  have hc : ∑ p ∈ s, (Nat.dist p Y : ℝ) ≤ 6*(Y : ℝ) := by
    exact_mod_cast (mem_filter.mp hs).2
  unfold weight
  rw [← Real.exp_sum, sum_neg_distrib, ← sum_div]
  exact Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right hc (Nat.cast_nonneg _)))

theorem log_card (Y H : ℕ) :
    Real.log ((near Y).card : ℝ) ≤
      6*(Y : ℝ)/H + ∑ p ∈ Nat.primesLE (2*Y), weight Y H p := by
  have hpos : 0 < ((near Y).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨∅, by simp [near]⟩)
  have he : ((near Y).card : ℝ) * Real.exp (-(6*(Y : ℝ) / H)) ≤
      Real.exp (∑ p ∈ Nat.primesLE (2*Y), weight Y H p) := by
    calc
      _ = ∑ _s ∈ near Y, Real.exp (-(6*(Y : ℝ) / H)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ s ∈ near Y, ∏ p ∈ s, weight Y H p := sum_le_sum fun s hs => charge s hs
      _ ≤ ∑ s ∈ (Nat.primesLE (2*Y)).powerset, ∏ p ∈ s, weight Y H p :=
        sum_le_sum_of_subset_of_nonneg (filter_subset ..)
          (fun s _ _ => prod_nonneg fun p _ => (Real.exp_pos _).le)
      _ ≤ _ := partition Y H
  have h := Real.log_le_log (mul_pos hpos (Real.exp_pos _)) he
  rw [Real.log_mul hpos.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at h
  linarith only [h]

theorem count_at_scale (C : ℝ) (hC0 : 0 < C)
    (hC : ∀ a H : ℕ, 2 ≤ H →
      (((Ioc a (a+H)).filter Nat.Prime).card : ℝ) * Real.log H ≤ C * H)
    (Y H : ℕ) (hH : 2 ≤ H) :
    Real.log ((near Y).card : ℝ) ≤ 6*(Y : ℝ)/H + 4*C*H/Real.log H :=
  (log_card Y H).trans (add_le_add_right (mass C hC0 hC Y H hH) _)

/-- A choice of scale valid through the endpoint Y=2. -/
lemma choose_scale (Y : ℕ) (hy : 2 ≤ Y) :
    ∃ H : ℕ, 2 ≤ H ∧
      6*(Y : ℝ)/H ≤ 3 * Real.sqrt (Y / Real.log Y) ∧
      (H : ℝ)/Real.log H ≤ 6 * Real.sqrt (Y / Real.log Y) := by
  let r := Real.sqrt (Y / Real.log Y)
  let R := Real.sqrt (Y * Real.log Y)
  let H := ⌈2*R⌉₊
  have hy2 : 2 ≤ (Y : ℝ) := by exact_mod_cast hy
  have hY : 0 < (Y : ℝ) := by linarith only [hy2]
  have hloLog : 1/2 ≤ Real.log Y := by
    linarith only [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hy2, Real.log_two_gt_d9]
  have hl : 0 < Real.log Y := by linarith only [hloLog]
  have hr : 0 < r := Real.sqrt_pos_of_pos (div_pos hY hl)
  have hR : 1 ≤ R := (Real.le_sqrt zero_le_one (mul_pos hY hl).le).mpr
    (by nlinarith only [hy2, hloLog])
  have hRR : R^2 = (Y : ℝ) * Real.log Y := Real.sq_sqrt (mul_pos hY hl).le
  have hlower : 2*R ≤ (H : ℝ) := Nat.le_ceil _
  have hupper : (H : ℝ) ≤ 3*R := by
    have hu : (H : ℝ) < 2*R+1 := Nat.ceil_lt_add_one (by linarith only [hR])
    linarith only [hu,hR]
  have hh2 : 2 ≤ (H : ℝ) := by linarith only [hlower,hR]
  have hh : 0 < (H : ℝ) := by linarith only [hh2]
  have hhlog := Real.log_pos (show 1 < (H : ℝ) by linarith only [hh2])
  have hlog : Real.log Y ≤ 2 * Real.log H := by
    have hs : (Y : ℝ) ≤ (H : ℝ)^2 := by
      nlinarith only [hRR, pow_le_pow_left₀ (by linarith only [hR] : 0 ≤ 2*R) hlower 2,
        mul_le_mul_of_nonneg_left hloLog hY.le, hY]
    simpa only [Real.log_pow, Nat.cast_ofNat] using Real.log_le_log hY hs
  have hprod : r * R = Y := by
    unfold r R
    rw [← Real.sqrt_mul (div_pos hY hl).le,
      show (Y : ℝ) / Real.log Y * (Y * Real.log Y) = (Y : ℝ)^2 by field_simp,
      Real.sqrt_sq hY.le]
  have hrel : r * Real.log Y = R := by
    calc
      _ = r * Real.sqrt (Real.log Y ^ 2) := by rw [Real.sqrt_sq hl.le]
      _ = R := by
        unfold r R
        rw [← Real.sqrt_mul (div_pos hY hl).le,
          show (Y : ℝ) / Real.log Y * Real.log Y ^ 2 = Y * Real.log Y by field_simp]
  refine ⟨H, by exact_mod_cast hh2, (div_le_iff₀ hh).mpr ?_, (div_le_iff₀ hhlog).mpr ?_⟩
  · change 6*(Y : ℝ) ≤ 3*r*H
    linarith only [mul_le_mul_of_nonneg_left hlower hr.le, hprod]
  · change (H : ℝ) ≤ 6*r*Real.log H
    linarith only [hupper, hrel, mul_le_mul_of_nonneg_left hlog hr.le]

theorem count_explicit (C : ℝ) (hC0 : 0 < C)
    (hC : ∀ a H : ℕ, 2 ≤ H →
      (((Ioc a (a+H)).filter Nat.Prime).card : ℝ) * Real.log H ≤ C * H)
    (Y : ℕ) (hy : 2 ≤ Y) :
    Real.log ((near Y).card : ℝ) ≤ (3+24*C) * Real.sqrt (Y / Real.log Y) := by
  obtain ⟨H,hH,h1,h2⟩ := choose_scale Y hy
  apply (count_at_scale C hC0 hC Y H hH).trans
  rw [mul_div_assoc (4*C)]
  linarith only [h1, mul_le_mul_of_nonneg_left h2 hC0.le]

theorem count (C : ℝ) (hC0 : 0 < C)
    (hC : ∀ a H : ℕ, 2 ≤ H →
      (((Ioc a (a+H)).filter Nat.Prime).card : ℝ) * Real.log H ≤ C * H) :
    ∃ K : ℝ, 0 < K ∧ ∀ Y : ℕ, 2 ≤ Y →
      Real.log ((near Y).card : ℝ) ≤ K * Real.sqrt (Y / Real.log Y) :=
  ⟨3+24*C, by positivity, count_explicit C hC0 hC⟩

end PrimeEntropy
