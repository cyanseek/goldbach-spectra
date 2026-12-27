module

/-
The original project window, unchanged.  Analytic input: the explicit absolute
Mellin tail in FixedWindow.md.  The scalar choice of height and the transfer to
the noncentral moment are proved here.  The low moment gap remains a hypothesis.
-/
public import Mathlib

@[expose] public section

open Finset
noncomputable section

namespace FixedWindow

def window (u : ℝ) : ℝ :=
  Real.smoothTransition (16*(u-3/8)) * Real.smoothTransition (16*(5/8-u))

def order (L : ℝ) : ℕ := ⌈2 * Real.log L⌉₊ + 9

def height (L : ℝ) : ℝ := 40 * (order L : ℝ)^2

def tailBound (L : ℝ) : ℝ :=
  10000 * (L + Real.log (height L + 2) + 9) * (order L : ℝ)^2 *
    Real.exp (-(2 * (order L : ℝ)))

lemma log_floor {N : ℕ} (hn : 625001627654 ≤ N) : 27 ≤ Real.log N := by
  have h : (625001627654 : ℝ) ≤ N := by exact_mod_cast hn
  apply (Real.le_log_iff_exp_le (by linarith : (0:ℝ) < N)).mpr
  have h1 := pow_le_pow_left₀ (Real.exp_pos 1).le
    (show Real.exp 1 ≤ 2.72 by linarith [Real.exp_one_lt_d9]) 27
  rw [← Real.exp_nat_mul] at h1
  norm_num at h1
  linarith

lemma order_range {L : ℝ} (h : 27 ≤ L) :
    16 ≤ order L ∧ (order L : ℝ) ≤ L ∧ height L ≤ L^4 ∧
    L + Real.log (height L + 2) + 9 ≤ 2*L := by
  have hl : 0 < L := by linarith
  have hc : 3 < Real.log L := by
    apply (Real.lt_log_iff_exp_lt hl).mpr
    have h1 := pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by decide : 3 ≠ 0)
    rw [← Real.exp_nat_mul] at h1
    norm_num at h1
    linarith
  have hu : Real.log L ≤ L/8 + 2 := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < L / 2^3)
    rw [Real.log_div hl.ne' (by norm_num), Real.log_pow] at h1
    norm_num at h1
    linarith [Real.log_two_lt_d9]
  have hlo : 16 ≤ order L := by
    have h1 : (6:ℝ) < (⌈2 * Real.log L⌉₊ : ℝ) := by
      linarith [Nat.le_ceil (2 * Real.log L)]
    have h2 : 6 < ⌈2 * Real.log L⌉₊ := by exact_mod_cast h1
    unfold order
    omega
  have hhi : (order L : ℝ) ≤ L := by
    unfold order
    push_cast
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ 2 * Real.log L)]
  have hs : height L ≤ 40 * L^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hhi 2) (by norm_num)
  have hL2 : 40 ≤ L^2 := by nlinarith
  refine ⟨hlo, hhi, hs.trans ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_right hL2 (sq_nonneg L)]
  · have hm : height L + 2 ≤ 2^6 * L^2 := by linarith
    have hx := Real.log_le_log (by unfold height; positivity) hm
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at hx
    norm_num at hx
    linarith [Real.log_two_lt_d9]

lemma tail_budget {L : ℝ} (hl : 27 ≤ L) : tailBound L ≤ 1 / (2048 * L) := by
  obtain ⟨_,hu,_,ha⟩ := order_range hl
  have hp : 0 < L := by linarith
  have hj : 4 * Real.log L + 18 ≤ 2 * (order L : ℝ) := by
    unfold order
    push_cast
    linarith [Nat.le_ceil (2 * Real.log L)]
  have he : 40960000 * L^4 ≤ Real.exp (2 * (order L : ℝ)) := by
    apply le_trans _ (Real.exp_le_exp.mpr hj)
    rw [Real.exp_add, show (4:ℝ) * Real.log L = ↑(4:ℕ) * Real.log L by norm_num,
      Real.exp_nat_mul, Real.exp_log hp, mul_comm (L^4)]
    have h1 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
      (show 2.7 ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) 18
    rw [← Real.exp_nat_mul] at h1
    norm_num at h1
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  unfold tailBound
  rw [Real.exp_neg, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (Real.exp_pos _) (by positivity : 0 < 2048 * L)).mpr
  calc
    _ ≤ 10000 * (2*L) * L^2 * (2048*L) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) hu 2)
        (by positivity) (by positivity)
    _ ≤ _ := by linarith

def diagonal (N : ℕ) : ℝ :=
  (1/(N : ℝ)) * ∑ n ∈ Icc 1 N,
    if n.Coprime N then (ArithmeticFunction.vonMangoldt n)^2 * (window ((n : ℝ)/N))^2 else 0

lemma diagonal_le {N : ℕ} [NeZero N] : diagonal N ≤ (Real.log N)^2 := by
  have hp : (0:ℝ) < N := Nat.cast_pos.mpr (NeZero.pos _)
  have hw (u : ℝ) : (window u)^2 ≤ 1 := by
    have h₁ : 0 ≤ window u := mul_nonneg (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.nonneg _)
    have h₂ : window u ≤ 1 := (mul_le_mul (Real.smoothTransition.le_one _)
      (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _) zero_le_one).trans_eq
        (one_mul _)
    nlinarith
  unfold diagonal
  calc
    _ ≤ (1/(N:ℝ)) * ∑ _n ∈ Icc 1 N, (Real.log N)^2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine sum_le_sum fun n hn => ?_
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp hn
      split
      · have h₃ : ArithmeticFunction.vonMangoldt n ≤ Real.log N :=
          ArithmeticFunction.vonMangoldt_le_log.trans
            (Real.log_le_log (by exact_mod_cast h₁) (by exact_mod_cast h₂))
        have h₄ := pow_le_pow_left₀ ArithmeticFunction.vonMangoldt_nonneg h₃ 2
        exact (mul_le_mul_of_nonneg_left (hw _) (sq_nonneg _)).trans
          (by simpa using h₄)
      · exact sq_nonneg _
    _ = _ := by simp [Nat.card_Icc]; field_simp

lemma pointwise {L : ℝ} (hl : 27 ≤ L) {x y : ℂ}
    (h : ‖y - x‖ ≤ 1 / (2048 * L)) :
    ‖y‖^2 ≤ (1 + 1 / (256 * L^2)) * ‖x‖^2 + 1/4096 := by
  have hp : 0 < L := by linarith
  have hn : ‖y‖ ≤ ‖x‖ + 1 / (2048 * L) := by
    have h1 := norm_add_le x (y - x)
    rw [show x + (y - x) = y by abel] at h1
    linarith
  refine (pow_le_pow_left₀ (norm_nonneg y) hn 2).trans ?_
  field_simp
  nlinarith [sq_nonneg (128 * ‖x‖ - 16 * L)]

variable {N : ℕ} [NeZero N]

def moment (X : DirichletCharacter ℂ N → ℂ) : ℝ := by
  classical
  exact (2 / (N.totient : ℝ)) * ∑ χ : DirichletCharacter ℂ N,
    if χ (-1 : ZMod N) = -1 then ‖X χ‖^2 else 0

lemma moment_le (X Y : DirichletCharacter ℂ N → ℂ)
    (hn : 625001627654 ≤ N)
    (hxy : ∀ χ : DirichletCharacter ℂ N, χ (-1 : ZMod N) = -1 →
      ‖Y χ - X χ‖ ≤ tailBound (Real.log N)) :
    moment Y ≤ (1 + 1 / (256 * (Real.log N)^2)) * moment X + 1/2048 := by
  classical
  have ht : (0:ℝ) < N.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos _))
  have hc : Fintype.card (DirichletCharacter ℂ N) = N.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity _ _
  let a := 1 + 1 / (256 * (Real.log N)^2)
  unfold moment
  calc
    _ ≤ (2/(N.totient : ℝ)) * ∑ χ : DirichletCharacter ℂ N,
        (a * (if χ (-1 : ZMod N) = -1 then ‖X χ‖^2 else 0) + 1/4096) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine sum_le_sum fun χ _ => ?_
      by_cases ho : χ (-1 : ZMod N) = -1
      · rw [ite_eq_left ho, ite_eq_left ho]
        exact pointwise (log_floor hn) ((hxy χ ho).trans (tail_budget (log_floor hn)))
      · simp [ho]
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, hc, nsmul_eq_mul]
      unfold a
      field_simp
      ring

theorem transfer (X Y : DirichletCharacter ℂ N → ℂ)
    (hn : 625001627654 ≤ N)
    (hxy : ∀ χ : DirichletCharacter ℂ N, χ (-1 : ZMod N) = -1 →
      ‖Y χ - X χ‖ ≤ tailBound (Real.log N))
    (hgap : moment X ≤ diagonal N - 17/128) :
    moment Y ≤ diagonal N - 1/8 := by
  have hl : 0 < Real.log N := by linarith [log_floor hn]
  have hd : moment X ≤ (Real.log N)^2 := by linarith [diagonal_le (N := N)]
  have hb : 1 / (256 * (Real.log N)^2) * moment X ≤ 1/256 := by
    exact (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 1 / (256 * (Real.log N)^2))).trans
      (by field_simp; exact le_rfl)
  linarith [moment_le X Y hn hxy]

def zeros (χ : DirichletCharacter ℂ N) :=
  {z : ℂ // z.re = 1/2 ∧ χ.LFunction z = 0}

def term (χ : DirichletCharacter ℂ N) (z : zeros χ) : ℂ :=
  (analyticOrderNatAt χ.LFunction z.val : ℂ) *
    (N : ℂ)^(Complex.I * (z.val.im : ℂ)) *
    (∫ u in Set.Icc (3/8 : ℝ) (5/8),
      (window u : ℂ) * (u : ℂ)^(-(1/2 : ℂ) + Complex.I * (z.val.im : ℂ)))

def low (χ : DirichletCharacter ℂ N) : ℂ := by
  classical
  exact ∑' z : zeros χ,
    if z.val.im ≠ 0 ∧ |z.val.im| ≤ height (Real.log N) then term χ z else 0

def off (χ : DirichletCharacter ℂ N) : ℂ := by
  classical
  exact ∑' z : zeros χ, if z.val.im = 0 then 0 else term χ z

def high (χ : DirichletCharacter ℂ N) (z : zeros χ) : ℂ := by
  classical
  exact if height (Real.log N) < |z.val.im| then term χ z else 0

lemma norm_diff (χ : DirichletCharacter ℂ N)
    (hs : Summable fun z : zeros χ => ‖term χ z‖) :
    ‖off χ - low χ‖ ≤ ∑' z : zeros χ, ‖high χ z‖ := by
  classical
  have hi (p : zeros χ → Prop) [DecidablePred p] :
      Summable fun z : zeros χ => if p z then term χ z else 0 := by
    convert hs.of_norm.indicator {z | p z} using 1
    funext z
    by_cases h : p z <;> simp [Set.indicator, h]
  have hu : Summable fun z : zeros χ => if z.val.im = 0 then 0 else term χ z := by
    simpa only [ne_eq, ite_not] using hi (fun z => z.val.im ≠ 0)
  have hv := hi (fun z => z.val.im ≠ 0 ∧ |z.val.im| ≤ height (Real.log N))
  have hh : 0 ≤ height (Real.log N) := by unfold height; positivity
  have h : off χ - low χ = ∑' z : zeros χ, high χ z := by
    unfold off low
    rw [← hu.tsum_sub hv]
    refine tsum_congr fun z => ?_
    by_cases hz : z.val.im = 0
    · simp [high, hz, not_lt.mpr hh]
    · by_cases ht : |z.val.im| ≤ height (Real.log N)
      · simp [high, hz, ht, not_lt.mpr ht]
      · simp [high, hz, ht, lt_of_not_ge ht]
  rw [h]
  exact norm_tsum_le_tsum_norm (hi (fun z => height (Real.log N) < |z.val.im|)).norm

/-- Analytic input proved on paper in FixedWindow.md. -/
def tailInput (N : ℕ) [NeZero N] : Prop :=
  ∀ χ : DirichletCharacter ℂ N, χ (-1 : ZMod N) = -1 →
    ∑' z : zeros χ, ‖high χ z‖ ≤ tailBound (Real.log N)

/-- This implication does not require local GRH.  Both sums use critical-line zeros only. -/
theorem noncentral_of_low (hn : 625001627654 ≤ N)
    (ha : tailInput N)
    (hs : ∀ χ : DirichletCharacter ℂ N, χ (-1 : ZMod N) = -1 →
      Summable fun z : zeros χ => ‖term χ z‖)
    (hgap : moment (N:=N) low ≤ diagonal N - 17/128) :
    moment (N:=N) off ≤ diagonal N - 1/8 :=
  transfer low off hn (fun χ ho => (norm_diff χ (hs χ ho)).trans (ha χ ho)) hgap

end FixedWindow
