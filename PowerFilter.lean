module

/-
A linear prime-power removal filter on the inverse character transform.
No zeros of the L-functions of the powered characters are required.
-/
public import DoubledGoldbach
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

@[expose] public section

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section
namespace DoubledGoldbach

def support (N : ℕ) : Finset ℕ :=
  (range (2*N)).filter fun n => 2 ≤ n ∧ n.Coprime (2*N) ∧ 2*n < 3*N

def base (w : ℕ → ℝ) (n : ℕ) : ℂ :=
  (w n : ℂ) * (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log n : ℂ)

def wave (N : ℕ) (f : ℕ → ℂ) (χ : DirichletCharacter ℂ (2*N)) : ℂ :=
  ∑ n ∈ support N, f n * χ n

def inverseWave (N : ℕ) [NeZero (2*N)] (X : DirichletCharacter ℂ (2*N) → ℂ) (n : ℕ) : ℂ :=
  (∑ χ, X χ * conj (χ n)) / ((2*N).totient : ℂ)

def liftPower (N : ℕ) (w : ℕ → ℝ) (k : ℕ) (f : ℕ → ℂ) (m : ℕ) : ℂ :=
  (if k=1 then 1 else (w m : ℂ)) * ∑ n ∈ support N, if n^k=m then f n else 0

def removePowers (N M : ℕ) (w : ℕ → ℝ) (f : ℕ → ℂ) (m : ℕ) : ℂ :=
  ∑ k ∈ Icc 1 M, (ArithmeticFunction.moebius k : ℂ)/k * liftPower N w k f m

def corrected (N M : ℕ) [NeZero (2*N)] (w : ℕ → ℝ)
    (X : DirichletCharacter ℂ (2*N) → ℂ) : DirichletCharacter ℂ (2*N) → ℂ :=
  wave N (removePowers N M w (inverseWave N X))

variable {N M n m p k j : ℕ}

lemma mem_support :
    n ∈ support N ↔ 2 ≤ n ∧ n.Coprime (2*N) ∧ 2*n < 3*N := by
  simp only [support, mem_filter, mem_range]
  exact ⟨And.right, fun h => ⟨by omega,h⟩⟩

lemma lift_eval (w : ℕ → ℝ) (f : ℕ → ℂ) (hk : 0 < k)
    (hn : n ∈ support N) (h : n^k=m) :
    liftPower N w k f m = (if k=1 then 1 else (w m : ℂ)) * f n := by
  rw [liftPower, sum_eq_single_of_mem n hn, ite_eq_left h]
  intro d _ hne
  exact ite_eq_right (fun hd => hne (Nat.pow_left_injective hk.ne' (hd.trans h.symm)))

lemma support_of_power (hm : n^k ∈ support N) (hk : 0 < k) (hn : 2 ≤ n) :
    n ∈ support N := by
  have ht := mem_support.mp hm
  have hle := Nat.le_self_pow hk.ne' n
  exact mem_support.mpr ⟨hn, ht.2.1.of_dvd_left (dvd_pow_self _ hk.ne'), by omega⟩

lemma root_in_plateau (hm : n^k ∈ support N) (hk : 2 ≤ k) (hn : 2 ≤ n) :
    n ≤ N := by
  have ht := mem_support.mp hm
  have hx := Nat.pow_le_pow_right (by omega : 0 < n) hk
  nlinarith

lemma base_prime_power (w : ℕ → ℝ) (hp : p.Prime) (hj : 0 < j) :
    base w (p^j) = (w (p^j) : ℂ) / j := by
  have hl : (Real.log p : ℂ) ≠ 0 := by
    exact_mod_cast (Real.log_pos (by exact_mod_cast hp.one_lt : (1:ℝ) < p)).ne'
  have hj' : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
  rw [base, ArithmeticFunction.vonMangoldt_apply_pow hj.ne',
    ArithmeticFunction.vonMangoldt_apply_prime hp, Nat.cast_pow, Real.log_pow,
    Complex.ofReal_mul, Complex.ofReal_natCast]
  field_simp

lemma power_term (w : ℕ → ℝ) (hw : ∀ n, 2 ≤ n → n ≤ N → w n=1)
    (hp : p.Prime) (hj : 0 < j) (hm : p^j ∈ support N) (hk : k ∈ j.divisors) :
    (ArithmeticFunction.moebius k : ℂ)/k * liftPower N w k (base w) (p^j) =
      (w (p^j) : ℂ) * ((ArithmeticFunction.moebius k : ℂ)/j) := by
  have hk' := Nat.pos_of_mem_divisors hk
  obtain ⟨d,rfl⟩ := Nat.dvd_of_mem_divisors hk
  have hd : 0 < d := Nat.pos_of_mul_pos_left hj
  have hpow : (p^d)^k = p^(k*d) := by rw [← pow_mul, mul_comm]
  have hn : 2 ≤ p^d := Nat.one_lt_pow hd.ne' hp.one_lt
  have hm' : (p^d)^k ∈ support N := hpow.symm ▸ hm
  rw [lift_eval w _ hk' (support_of_power hm' hk' hn) hpow,
      base_prime_power w hp hd, Nat.cast_mul]
  by_cases hk1 : k=1
  · simp [hk1, div_eq_mul_inv]
  · rw [ite_eq_right hk1, hw _ hn (root_in_plateau hm' (by omega) hn), Complex.ofReal_one]
    ring

lemma no_power_term (w : ℕ → ℝ) (f : ℕ → ℂ) (hp : p.Prime) (hj : 0 < j)
    (hk : k ∉ j.divisors) : liftPower N w k f (p^j) = 0 := by
  rw [liftPower, sum_eq_zero, mul_zero]
  intro d _
  refine ite_eq_right fun heq => hk (Nat.mem_divisors.mpr ⟨⟨d.factorization p, ?_⟩, hj.ne'⟩)
  have he := congrArg (fun n : ℕ => n.factorization p) heq.symm
  simpa [Nat.factorization_pow, hp.factorization_self] using he

/-- Exact cancellation on every integer in the sampled interval, including its
    transition zone above N. Only the input at genuine roots needs weight one. -/
theorem remove_base (hM : 2*N ≤ 2^M) (w : ℕ → ℝ)
    (hw : ∀ n, 2 ≤ n → n ≤ N → w n=1) (hm : m ∈ support N) :
    removePowers N M w (base w) m = if m.Prime then (w m : ℂ) else 0 := by
  by_cases h : IsPrimePow m
  · obtain ⟨p,j,hp,hj,rfl⟩ := (isPrimePow_nat_iff _).mp h
    have hm' := mem_support.mp hm
    have hlo : 2^j ≤ p^j := Nat.pow_le_pow_left hp.two_le j
    have hjM : j ≤ M := ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
      (show 2^j < 2^M by omega)).le
    have hdiv : j.divisors ⊆ Icc 1 M := fun k hk => mem_Icc.mpr
      ⟨Nat.pos_of_mem_divisors hk, (Nat.le_of_dvd hj (Nat.dvd_of_mem_divisors hk)).trans hjM⟩
    calc
      _ = (w (p^j) : ℂ) * ∑ k ∈ j.divisors, (ArithmeticFunction.moebius k : ℂ)/j := by
        rw [removePowers, mul_sum]
        symm
        apply sum_subset_zero_on_sdiff hdiv
        · intro k hk
          rw [no_power_term w _ hp hj (mem_sdiff.mp hk).2, mul_zero]
        · exact fun k hk => (power_term w hw hp hj hm hk).symm
      _ = _ := by
        rw [power_coefficient]
        have hpr : (p^j).Prime ↔ j=1 := ⟨Nat.Prime.eq_one_of_pow, fun hj1 => by simpa [hj1]⟩
        simp [hpr]
  · rw [ite_eq_right (fun hp => h hp.prime.isPrimePow), removePowers]
    refine sum_eq_zero fun k hk => mul_eq_zero_of_right _ ?_
    rw [liftPower]
    refine mul_eq_zero_of_right _ (sum_eq_zero fun d _ => ?_)
    split_ifs with hd
    · have hnp : ¬IsPrimePow d := fun hpd => h (hd ▸ hpd.pow (by have := (mem_Icc.mp hk).1; omega))
      simp [base, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnp]
    · rfl

lemma orth_wave [NeZero (2*N)] (f : ℕ → ℂ) (hn : n ∈ support N) :
    (∑ χ : DirichletCharacter ℂ (2*N), wave N f χ * conj (χ n)) =
      f n * ((2*N).totient : ℂ) := by
  have hu := (ZMod.isUnit_iff_coprime n (2*N)).mpr (mem_support.mp hn).2.1
  simp only [wave, sum_mul]
  rw [sum_comm]
  have hw (m : ℕ) :
      (∑ χ : DirichletCharacter ℂ (2*N), f m * χ m * conj (χ n)) =
        f m * (if (n : ZMod (2*N)) = m then ((2*N).totient : ℂ) else 0) := by
    rw [← DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu, mul_sum]
    refine sum_congr rfl fun χ _ => ?_
    rw [conj_apply χ _ hu]
    ring
  rw [sum_eq_single_of_mem n hn, hw]
  · simp
  · intro m hm hne
    have hne' : (n : ZMod (2*N)) ≠ m := by
      rw [Ne, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hn).1),
        Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hm).1)]
      exact Ne.symm hne
    simp [hw, hne']

lemma inverse_wave [NeZero (2*N)] (f : ℕ → ℂ) (hn : n ∈ support N) :
    inverseWave N (wave N f) n = f n := by
  have h : ((2*N).totient : ℂ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))).ne'
  rw [inverseWave, orth_wave f hn, mul_div_cancel_right₀ _ h]

lemma wave_pairing [NeZero (2*N)] (X : DirichletCharacter ℂ (2*N) → ℂ) (f : ℕ → ℂ) :
    (∑ χ, X χ * conj (wave N f χ)) =
      ((2*N).totient : ℂ) * ∑ n ∈ support N, inverseWave N X n * conj (f n) := by
  have h : ((2*N).totient : ℂ) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))).ne'
  simp only [wave, map_sum, map_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [inverseWave, ← mul_assoc, mul_div_cancel₀ _ h, sum_mul]
  exact sum_congr rfl fun χ _ => by ring

lemma wave_norm [NeZero (2*N)] (f : ℕ → ℂ) :
    (∑ χ : DirichletCharacter ℂ (2*N), ‖wave N f χ‖^2) =
      ((2*N).totient : ℝ) * ∑ n ∈ support N, ‖f n‖^2 := by
  have h : (∑ χ : DirichletCharacter ℂ (2*N), wave N f χ * conj (wave N f χ)) =
      ((2*N).totient : ℂ) * ∑ n ∈ support N, f n * conj (f n) := by
    rw [wave_pairing]
    congr 1
    exact sum_congr rfl fun n hn => by rw [inverse_wave f hn]
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_sum] at h
  exact_mod_cast h

lemma wave_bessel [NeZero (2*N)] (X : DirichletCharacter ℂ (2*N) → ℂ) :
    ((2*N).totient : ℝ) * (∑ n ∈ support N, ‖inverseWave N X n‖^2) ≤
      ∑ χ, ‖X χ‖^2 := by
  let f := inverseWave N X
  have h := congrArg Complex.re (wave_pairing X f)
  change (∑ χ, X χ * conj (wave N f χ)).re =
    (((2*N).totient : ℂ) * ∑ n ∈ support N, f n * conj (f n)).re at h
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, zero_mul, sub_zero, Complex.re_sum, Complex.ofReal_re] at h
  have hq : 2 * (∑ χ, (X χ * conj (wave N f χ)).re) ≤
      (∑ χ, ‖X χ‖^2) + (∑ χ, ‖wave N f χ‖^2) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun χ _ => ?_
    have hl : (X χ * conj (wave N f χ)).re ≤ ‖X χ‖ * ‖wave N f χ‖ := by
      simpa using Complex.re_le_norm (X χ * conj (wave N f χ))
    nlinarith [sq_nonneg (‖X χ‖ - ‖wave N f χ‖)]
  simp only [Complex.mul_re] at hq
  rw [h, wave_norm] at hq
  change ((2*N).totient : ℝ) * (∑ n ∈ support N, ‖f n‖^2) ≤ _
  linarith

lemma lift_norm_point (w : ℕ → ℝ) (f : ℕ → ℂ) (hk : 0 < k)
    (hb : ∀ m ∈ support N, |w m| ≤ 1) (hm : m ∈ support N) :
    ‖liftPower N w k f m‖^2 ≤ ∑ n ∈ support N, if n^k=m then ‖f n‖^2 else 0 := by
  by_cases h : ∃ d ∈ support N, d^k=m
  · obtain ⟨d,hd,hpow⟩ := h
    rw [lift_eval w _ hk hd hpow, sum_eq_single_of_mem d hd, ite_eq_left hpow, norm_mul]
    · have hfac : ‖if k=1 then (1:ℂ) else (w m : ℂ)‖ ≤ 1 := by
        split_ifs
        · simp
        · simpa using hb m hm
      apply pow_le_pow_left₀ (by positivity)
      exact mul_le_of_le_one_left (norm_nonneg _) hfac
    · intro a _ hne
      exact ite_eq_right (fun heq => hne (Nat.pow_left_injective hk.ne' (heq.trans hpow.symm)))
  · have hn : ∀ d ∈ support N, d^k ≠ m := fun d hd hdm => h ⟨d,hd,hdm⟩
    simp [liftPower, sum_eq_zero (s:=support N)
      (f:=fun n => if n^k=m then f n else 0) (fun n h => ite_eq_right (hn n h)),
      sum_eq_zero (s:=support N)
      (f:=fun n => if n^k=m then ‖f n‖^2 else 0) (fun n h => ite_eq_right (hn n h))]

/-- Pushing coordinates along an injective power map, followed by a bounded
    window, cannot increase the squared norm. -/
theorem lift_contraction (w : ℕ → ℝ) (f : ℕ → ℂ)
    (hb : ∀ m ∈ support N, |w m| ≤ 1) (hk : 0 < k) :
    (∑ m ∈ support N, ‖liftPower N w k f m‖^2) ≤ ∑ n ∈ support N, ‖f n‖^2 := by
  refine (sum_le_sum (fun m hm => lift_norm_point w f hk hb hm)).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun n _ => ?_
  rw [sum_ite_eq]
  split_ifs
  · exact le_rfl
  · positivity

lemma abs_coeff (hk : 0 < k) :
    ‖(ArithmeticFunction.moebius k : ℂ)/k‖ ≤ 1 := by
  rw [norm_div, Complex.norm_intCast, Complex.norm_natCast]
  have h : |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=k))
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  rw [div_le_iff₀ (by linarith : 0 < (k:ℝ))]
  linarith

theorem remove_bound (M : ℕ) (w : ℕ → ℝ) (f : ℕ → ℂ)
    (hb : ∀ m ∈ support N, |w m| ≤ 1) :
    (∑ m ∈ support N, ‖removePowers N M w f m‖^2) ≤
      (M : ℝ)^2 * ∑ n ∈ support N, ‖f n‖^2 := by
  calc
    _ ≤ ∑ m ∈ support N, (M : ℝ) * (∑ k ∈ Icc 1 M, ‖liftPower N w k f m‖^2) := by
      refine sum_le_sum fun m _ => ?_
      have h :
          ‖removePowers N M w f m‖ ≤ ∑ k ∈ Icc 1 M, ‖liftPower N w k f m‖ := by
        rw [removePowers]
        refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (abs_coeff (mem_Icc.mp hk).1)
      apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
      simpa [Nat.card_Icc] using sum_mul_sq_le_sq_mul_sq (Icc 1 M) (fun _ => (1:ℝ))
        (fun k => ‖liftPower N w k f m‖)
    _ = (M : ℝ) * ∑ k ∈ Icc 1 M, ∑ m ∈ support N, ‖liftPower N w k f m‖^2 := by
      rw [← mul_sum, sum_comm]
    _ ≤ (M : ℝ) * ∑ _k ∈ Icc 1 M, ∑ n ∈ support N, ‖f n‖^2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum fun k hk => lift_contraction w f hb (mem_Icc.mp hk).1
    _ = _ := by simp [Nat.card_Icc, pow_two, mul_assoc]

lemma remove_sub (M : ℕ) (w : ℕ → ℝ) {f g h : ℕ → ℂ}
    (hsub : ∀ n ∈ support N, f n - g n = h n) (m : ℕ) :
    removePowers N M w f m - removePowers N M w g m = removePowers N M w h m := by
  rw [removePowers, removePowers, removePowers, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_sub, liftPower, liftPower, liftPower, ← mul_sub, ← sum_sub_distrib]
  congr 2
  refine sum_congr rfl fun n hn => ?_
  split_ifs
  · exact hsub n hn
  · simp

lemma sample_support : samples N = (support N).filter Nat.Prime := by
  ext n
  rw [mem_samples, mem_filter, mem_support]
  exact ⟨fun ⟨hp,hc,ha⟩ => ⟨⟨hp.two_le,hc,ha⟩,hp⟩,
    fun ⟨⟨_,hc,ha⟩,hp⟩ => ⟨hp,hc,ha⟩⟩

lemma hit_primes (hM : 2*N ≤ 2^M) (w : ℕ → ℝ)
    (hw : ∀ n, 2 ≤ n → n ≤ N → w n=1) :
    wave N (removePowers N M w (base w)) = primeSum N w := by
  funext χ
  rw [primeSum, sample_support, sum_filter, wave]
  refine sum_congr rfl fun n hn => ?_
  rw [remove_base hM w hw hn]
  split_ifs <;> simp

lemma inverse_sub [NeZero (2*N)] (f : ℕ → ℂ) (X : DirichletCharacter ℂ (2*N) → ℂ)
    (hn : n ∈ support N) :
    inverseWave N X n - f n = inverseWave N (fun χ => X χ - wave N f χ) n := by
  conv_lhs => rhs; rw [← inverse_wave f hn]
  rw [inverseWave, inverseWave, inverseWave, ← sub_div, ← sum_sub_distrib]
  simp only [sub_mul]

/-- The mean-square loss from using a single unpowered transform is at most M².
    The sharper H_M² follows from the same contraction with the coefficients kept. -/
theorem corrected_bound [NeZero (2*N)] (hM : 2*N ≤ 2^M) (w : ℕ → ℝ)
    (hw : ∀ n, 2 ≤ n → n ≤ N → w n=1) (hb : ∀ n ∈ support N, |w n| ≤ 1)
    (X : DirichletCharacter ℂ (2*N) → ℂ) :
    (∑ χ, ‖corrected N M w X χ - primeSum N w χ‖^2) ≤
      (M : ℝ)^2 * ∑ χ, ‖X χ - wave N (base w) χ‖^2 := by
  let Y := fun χ => X χ - wave N (base w) χ
  have hd (χ : DirichletCharacter ℂ (2*N)) :
      corrected N M w X χ - primeSum N w χ =
        wave N (removePowers N M w (inverseWave N Y)) χ := by
    rw [corrected, ← hit_primes hM w hw, wave, wave, wave, ← sum_sub_distrib]
    refine sum_congr rfl fun m _ => ?_
    rw [← sub_mul, remove_sub M w (h:=inverseWave N Y) (fun n hn => inverse_sub _ _ hn)]
  simp only [hd]
  rw [wave_norm]
  calc
    _ ≤ ((2*N).totient : ℝ) * ((M : ℝ)^2 * ∑ n ∈ support N, ‖inverseWave N Y n‖^2) := by
      exact mul_le_mul_of_nonneg_left (remove_bound M w _ hb) (by positivity)
    _ = (M : ℝ)^2 * (((2*N).totient : ℝ) * ∑ n ∈ support N, ‖inverseWave N Y n‖^2) :=
      mul_left_comm _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (wave_bessel Y) (sq_nonneg _)

/-- An explicit interface for a single finite-height sum per character. -/
theorem one_family [NeZero (2*N)] (hn : 4 ≤ N) (he : Even N) (hM : 2*N ≤ 2^M)
    (w : ℕ → ℝ) (hw : ∀ n, 2 ≤ n → n ≤ N → w n=1) (hb : ∀ n ∈ support N, |w n| ≤ 1)
    (X : DirichletCharacter ℂ (2*N) → ℂ)
    (herr : 64 * (N : ℝ) * ((M : ℝ)^2 * ∑ χ, ‖X χ - wave N (base w) χ‖^2) ≤
      ((2*N).totient : ℝ)) :
    |signedEnergy N (corrected N M w X) + diagonal N - (representations N).card| ≤ 25/64 ∧
      (1/2 < signedEnergy N (corrected N M w X) + diagonal N ↔
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=N) := by
  have hw' := fun n (hp : n.Prime) h => hw n hp.two_le h
  have hb' : ∀ n ∈ samples N, |w n| ≤ 1 := fun n h =>
    hb n (mem_filter.mp (sample_support ▸ h)).1
  have bound := (mul_le_mul_of_nonneg_left (corrected_bound hM w hw hb X)
    (by positivity : 0 ≤ 64 * (N : ℝ))).trans herr
  exact ⟨stable_count hn he w hw' hb' _ bound, threshold_iff hn he w hw' hb' _ bound⟩

lemma numerical_budget (hm : 3 ≤ M) (hM : 2*N ≤ 2^M) :
    64 * (N : ℝ) * (M : ℝ)^2 * (90 * N / (4:ℝ)^(M+6))^2 ≤ 1/4 := by
  have hm2 : M^2 ≤ 4*2^M := by
    clear hM
    induction M, hm using Nat.le_induction with
    | base => decide
    | succ t ht ih =>
      rw [pow_succ 2 t]
      nlinarith
  have hm' : (M : ℝ)^2 ≤ 4*(2:ℝ)^M := by exact_mod_cast hm2
  have hn' : (N : ℝ) ≤ (2:ℝ)^M := by exact_mod_cast (show N ≤ 2^M by omega)
  have hden : (4:ℝ)^(M+6) = ((2:ℝ)^M)^2*4096 := by
    rw [pow_add, ← pow_mul, mul_comm M 2, pow_mul]
    norm_num
  rw [hden]
  calc
    _ ≤ 64 * (2:ℝ)^M * (4*2^M) * (90*2^M / (((2:ℝ)^M)^2*4096))^2 := by
      gcongr
    _ = (2025 : ℝ)/16384 := by
      field_simp
      ring
    _ ≤ _ := by norm_num

/-- Sufficient uniform tail bound for one zero family, including the cost
    of the power-removal operator. A factor two in amplitude is left over. -/
theorem tail_budget [NeZero (2*N)] (hm : 3 ≤ M) (hM : 2*N ≤ 2^M)
    (f : ℕ → ℂ) (X : DirichletCharacter ℂ (2*N) → ℂ)
    (htail : ∀ χ, ‖X χ - wave N f χ‖ ≤ 90 * (N : ℝ) / (4:ℝ)^(M+6)) :
    64 * (N : ℝ) * ((M : ℝ)^2 * ∑ χ, ‖X χ - wave N f χ‖^2) ≤
      ((2*N).totient : ℝ) / 4 := by
  have hc : Fintype.card (DirichletCharacter ℂ (2*N)) = (2*N).totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity _ _
  calc
    _ ≤ 64 * (N : ℝ) * ((M : ℝ)^2 * ∑ _χ : DirichletCharacter ℂ (2*N),
          (90 * (N : ℝ) / (4:ℝ)^(M+6))^2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum fun χ _ => pow_le_pow_left₀ (norm_nonneg _) (htail χ) _
    _ = (64 * (N : ℝ) * (M : ℝ)^2 * (90 * N / (4:ℝ)^(M+6))^2) *
        ((2*N).totient : ℝ) := by
      rw [sum_const, card_univ, hc, nsmul_eq_mul]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (numerical_budget hm hM)
      (Nat.cast_nonneg (α:=ℝ) (2*N).totient)).trans_eq (by ring)

/-- The only analytic input to this corollary is the bound for the raw
    character sums. The explicit-formula argument is in the companion note. -/
theorem count_of_raw_tail [NeZero (2*N)] (hn : 4 ≤ N) (he : Even N)
    (hm : 3 ≤ M) (hM : 2*N ≤ 2^M)
    (w : ℕ → ℝ) (hw : ∀ n, 2 ≤ n → n ≤ N → w n=1) (hb : ∀ n ∈ support N, |w n| ≤ 1)
    (X : DirichletCharacter ℂ (2*N) → ℂ)
    (htail : ∀ χ, ‖X χ - wave N (base w) χ‖ ≤ 90 * (N : ℝ) / (4:ℝ)^(M+6)) :
    |signedEnergy N (corrected N M w X) + diagonal N - (representations N).card| ≤ 25/64 ∧
      (1/2 < signedEnergy N (corrected N M w X) + diagonal N ↔
        ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=N) := by
  apply one_family hn he hM w hw hb X
  exact (tail_budget hm hM _ X htail).trans (by linarith [Nat.cast_nonneg (α:=ℝ) (2*N).totient])

end DoubledGoldbach
