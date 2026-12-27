module

/-
An exact binary Goldbach projector using all characters modulo 2N.
Only elementary finite identities and stability under perturbation are formalized.
No analytic zero-sum estimates are assumed.
-/
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Tactic

@[expose] public section

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section
namespace DoubledGoldbach

/-- The upper limit is strict, so two sampled integers have sum less than 3N. -/
def samples (N : ℕ) : Finset ℕ :=
  (range (2*N)).filter fun p => p.Prime ∧ p.Coprime (2*N) ∧ 2*p < 3*N

def representations (N : ℕ) : Finset ℕ :=
  (range (N+1)).filter fun p => p.Prime ∧ (N-p).Prime

def diagonal (N : ℕ) : ℕ := if (N/2).Prime then 1 else 0

def primeSum (N : ℕ) (w : ℕ → ℝ) (χ : DirichletCharacter ℂ (2*N)) : ℂ :=
  ∑ p ∈ samples N, (w p : ℂ) * χ (p : ZMod (2*N))

def signedEnergy (N : ℕ) [NeZero (2*N)] (S : DirichletCharacter ℂ (2*N) → ℂ) : ℝ :=
  (∑ χ : DirichletCharacter ℂ (2*N), (χ ((N : ZMod (2*N)) - 1)).re * ‖S χ‖^2) /
    ((2*N).totient : ℝ)

variable {N p q : ℕ}

lemma mem_samples : p ∈ samples N ↔ p.Prime ∧ p.Coprime (2*N) ∧ 2*p < 3*N := by
  simp only [samples, mem_filter, mem_range]
  exact ⟨And.right, fun h => ⟨by omega, h⟩⟩

/-- On odd residues, multiplication by N−1 modulo 2N sends p to N−p.
The padding keeps the next congruent sum, 3N, strictly outside the sample. -/
theorem reflection (hn : 4 ≤ N) (hp : p ∈ samples N) (hq : q ∈ samples N) :
    (q : ZMod (2*N)) = ((N : ZMod (2*N)) - 1) * p ↔ p+q = N := by
  obtain ⟨_, hc, hp'⟩ := mem_samples.mp hp
  have hq' := (mem_samples.mp hq).2.2
  obtain ⟨k,hk⟩ := Nat.coprime_two_right.mp (hc.of_dvd_right (dvd_mul_right 2 N))
  have hx : (N : ZMod (2*N)) * p = N := by
    have h2 : (2 : ZMod (2*N)) * N = 0 := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using ZMod.natCast_self (2*N)
    rw [hk, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    calc
      _ = (2 * (N : ZMod (2*N))) * k + N := by ring
      _ = _ := by rw [h2, zero_mul, zero_add]
  rw [sub_mul, hx, one_mul, eq_sub_iff_add_eq, add_comm, ← Nat.cast_add,
      ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (show N < 2*N by omega)]
  by_cases h : p+q < 2*N
  · rw [Nat.mod_eq_of_lt h]
  · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt h), Nat.mod_eq_of_lt (by omega)]
    omega

lemma coprime_of_distinct (he : Even N) (hp : p.Prime) (hq : q.Prime)
    (hs : p+q=N) (hne : p ≠ q) : p.Coprime (2*N) := by
  rw [hp.coprime_iff_not_dvd]
  intro hd
  have h : p ∣ N := (hp.dvd_mul.mp hd).elim (fun h2 => dvd_trans h2 (even_iff_two_dvd.mp he)) id
  rw [← hs] at h
  exact hne ((hq.dvd_iff_eq hp.ne_one).mp ((Nat.dvd_add_right (dvd_refl p)).mp h)).symm

lemma paired_samples (hn : 4 ≤ N) (he : Even N) :
    ((samples N).filter fun p => N-p ∈ samples N) = (representations N).erase (N/2) := by
  ext p
  simp only [mem_filter, mem_samples, mem_erase, representations, mem_range]
  have hev := (even_iff_two_dvd.mp he)
  constructor
  · rintro ⟨⟨hp,hc,_⟩,hq,_⟩
    have hpos := hq.pos
    have hne : p ≠ N/2 := by
      intro heq
      have h : p ∣ 2*N := ⟨4, by omega⟩
      exact hp.coprime_iff_not_dvd.mp hc h
    exact ⟨hne, by omega, hp, hq⟩
  · rintro ⟨hne, hlt, hp, hq⟩
    exact ⟨⟨hp, coprime_of_distinct he hp hq (by omega) (by omega), by omega⟩,
      hq, coprime_of_distinct he hq hp (by omega) (by omega), by omega⟩

lemma count_diagonal (he : Even N) :
    ((representations N).erase (N/2)).card + diagonal N = (representations N).card := by
  have hmem : N/2 ∈ representations N ↔ (N/2).Prime := by
    have hev := even_iff_two_dvd.mp he
    simp [representations, show N - N/2 = N/2 by omega, show N/2 < N+1 by omega]
  simp only [card_erase_eq_ite, diagonal, hmem]
  split_ifs with h
  · have hpos := Finset.card_pos.mpr ⟨_, hmem.mpr h⟩
    omega
  · omega

lemma conj_apply {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m) (a : ZMod m)
    (ha : IsUnit a) : conj (χ a) = χ a⁻¹ := by
  have hz : χ a ≠ 0 := MulChar.apply_ne_zero_iff.mpr ha
  rw [← Complex.star_def, MulChar.star_apply', MulChar.inv_apply_eq_inv']
  apply mul_left_cancel₀ hz
  rw [mul_inv_cancel₀ hz, ← map_mul, ZMod.mul_inv_of_unit a ha, map_one]


/-- A finite Parseval identity with an arbitrary multiplier. -/
theorem expansion [NeZero (2*N)] (h : ZMod (2*N)) (w : ℕ → ℝ) :
    (∑ χ : DirichletCharacter ℂ (2*N), χ h * (‖primeSum N w χ‖^2 : ℝ)) =
      ∑ p ∈ samples N, ∑ q ∈ samples N,
        (w p : ℂ) * (w q : ℂ) * (if (q : ZMod (2*N)) = h*p then ((2*N).totient : ℂ) else 0) := by
  calc
    _ = ∑ χ : DirichletCharacter ℂ (2*N), ∑ p ∈ samples N, ∑ q ∈ samples N,
      χ h * ((w p : ℂ) * χ p) * conj ((w q : ℂ) * χ q) := by
      refine sum_congr rfl fun χ _ => ?_
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← mul_assoc]
      simp only [primeSum, map_sum, mul_sum, sum_mul]
      rw [sum_comm]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun q hq => ?_
      have hu : IsUnit (q : ZMod (2*N)) :=
        (ZMod.isUnit_iff_coprime _ _).mpr (mem_samples.mp hq).2.1
      rw [← DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu, mul_sum]
      refine sum_congr rfl fun χ _ => ?_
      rw [map_mul, Complex.conj_ofReal, conj_apply χ _ hu, map_mul]
      ring

lemma cast_eq_iff (hp : p ∈ samples N) (hq : q ∈ samples N) :
    (q : ZMod (2*N)) = p ↔ q = p := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hq).1),
    Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hp).1)]

theorem parseval [NeZero (2*N)] (w : ℕ → ℝ) :
    (∑ χ : DirichletCharacter ℂ (2*N), ‖primeSum N w χ‖^2) =
      (∑ p ∈ samples N, (w p)^2) * ((2*N).totient : ℝ) := by
  have h : (∑ χ : DirichletCharacter ℂ (2*N), (‖primeSum N w χ‖^2 : ℝ) * (1 : ℂ)) =
      ∑ p ∈ samples N, (w p : ℂ)^2 * ((2*N).totient : ℂ) := by
    have h := expansion (N:=N) 1 w
    simp only [map_one, one_mul] at h
    simp only [mul_one]
    rw [h]
    refine sum_congr rfl fun p hp => ?_
    rw [sum_eq_single_of_mem p hp]
    · simp [pow_two]
    · intro q hq hne
      simp [cast_eq_iff hp hq, hne]
  simp only [mul_one, ← sum_mul, ← Complex.ofReal_pow, ← Complex.ofReal_sum] at h
  exact_mod_cast h

theorem energy_bound [NeZero (2*N)] (w : ℕ → ℝ) (hb : ∀ p ∈ samples N, |w p| ≤ 1) :
    (∑ χ : DirichletCharacter ℂ (2*N), ‖primeSum N w χ‖^2) ≤
      2 * (N : ℝ) * ((2*N).totient : ℝ) := by
  rw [parseval]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ∑ _p ∈ samples N, (1 : ℝ) := by
      refine sum_le_sum fun p hp => ?_
      simpa using pow_le_pow_left₀ (abs_nonneg _) (hb p hp) 2
    _ ≤ _ := by
      have h : (samples N).card ≤ 2*N :=
        (card_filter_le ..).trans_eq (card_range (2*N))
      simp only [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast h

lemma sum_pairs (hn : 4 ≤ N) (he : Even N) (z : ℂ) :
    (∑ p ∈ samples N, ∑ q ∈ samples N, if p+q=N then z else 0) =
      (((representations N).erase (N/2)).card : ℂ) * z := by
  calc
    _ = ∑ p ∈ samples N, if N-p ∈ samples N then z else 0 := by
      refine sum_congr rfl fun p _ => ?_
      calc
        _ = ∑ q ∈ samples N, if N-p=q then z else 0 := by
          refine sum_congr rfl fun q hq => ?_
          have hp := (mem_samples.mp hq).1.pos
          simp only [show p+q=N ↔ N-p=q by omega]
        _ = _ := sum_ite_eq _ _ (fun _ => z)
    _ = _ := by rw [← sum_filter, paired_samples hn he, sum_const, nsmul_eq_mul]

theorem exact_complex [NeZero (2*N)] (hn : 4 ≤ N) (he : Even N) (w : ℕ → ℝ)
    (hw : ∀ n, n.Prime → n ≤ N → w n = 1) :
    (∑ χ : DirichletCharacter ℂ (2*N),
        χ ((N : ZMod (2*N))-1) * (‖primeSum N w χ‖^2 : ℝ)) =
      (((representations N).erase (N/2)).card : ℂ) * ((2*N).totient : ℂ) := by
  rw [expansion, ← sum_pairs hn he]
  refine sum_congr rfl fun p hp => sum_congr rfl fun q hq => ?_
  simp only [reflection hn hp hq]
  split_ifs with h
  · rw [hw p (mem_samples.mp hp).1 (by omega), hw q (mem_samples.mp hq).1 (by omega)]
    simp
  · simp

/-- The signed energy plus one elementary diagonal bit is the number of ordered
    Goldbach representations. No assumption on prime distribution occurs here. -/
theorem exact_count [NeZero (2*N)] (hn : 4 ≤ N) (he : Even N) (w : ℕ → ℝ)
    (hw : ∀ n, n.Prime → n ≤ N → w n = 1) :
    signedEnergy N (primeSum N w) + diagonal N = ((representations N).card : ℝ) := by
  have h := congrArg Complex.re (exact_complex hn he w hw)
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero] at h
  have ht : ((2*N).totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (by omega : 0 < 2*N)).ne'
  rw [signedEnergy, h, mul_div_cancel_right₀ _ ht]
  exact_mod_cast count_diagonal he

/-- The coefficient of a prime power p^j in the Möbius-corrected transform.
    Each k dividing j supplies μ(k)/j. -/
theorem power_coefficient (j : ℕ) :
    (∑ k ∈ j.divisors, (ArithmeticFunction.moebius k : ℂ) / j) =
      if j=1 then 1 else 0 := by
  have h : (∑ k ∈ j.divisors, ArithmeticFunction.moebius k) = if j=1 then (1:ℤ) else 0 := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply]
  rw [← sum_div, ← Int.cast_sum, h]
  split_ifs with hj
  · simp [hj]
  · simp

lemma weighted_error {r a : ℝ} (hr : 1 ≤ r) (ha : |a| ≤ 1) (x y : ℂ) :
    8*r*|a*‖x‖^2 - a*‖y‖^2| ≤ 72*r^2 * ‖x-y‖^2 + ‖y‖^2 := by
  have h : |a*‖x‖^2 - a*‖y‖^2| ≤ ‖x-y‖ * (‖x-y‖ + 2*‖y‖) := by
    rw [← mul_sub, sq_sub_sq, abs_mul, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _)
      (norm_nonneg _))]
    calc
      _ ≤ 1 * ((‖x-y‖ + 2*‖y‖) * ‖x-y‖) :=
        mul_le_mul ha (mul_le_mul (by linarith [norm_sub_norm_le x y])
          (abs_norm_sub_norm_le x y) (abs_nonneg _) (by positivity)) (by positivity) zero_le_one
      _ = _ := by ring
  have hp : 0 ≤ 8*r := by linarith
  have hrr : r ≤ r^2 := by nlinarith
  apply (mul_le_mul_of_nonneg_left h hp).trans
  nlinarith [sq_nonneg (8*r*‖x-y‖ - ‖y‖),
    mul_le_mul_of_nonneg_right hrr (sq_nonneg ‖x-y‖)]

/-- Stability needs only a *mean* squared error of at most 1/(64N).
    The inputs S can be any approximations, including rigorous enclosures of
    truncated sums after the prime-power and ramification corrections. -/
theorem stable_count [NeZero (2*N)] (hn : 4 ≤ N) (he : Even N) (w : ℕ → ℝ)
    (hw : ∀ n, n.Prime → n ≤ N → w n = 1) (hb : ∀ p ∈ samples N, |w p| ≤ 1)
    (S : DirichletCharacter ℂ (2*N) → ℂ)
    (herr : 64 * (N : ℝ) * (∑ χ, ‖S χ - primeSum N w χ‖^2) ≤ ((2*N).totient : ℝ)) :
    |signedEnergy N S + diagonal N - (representations N).card| ≤ 25/64 := by
  let t := ((2*N).totient : ℝ)
  let c := fun χ : DirichletCharacter ℂ (2*N) => (χ ((N : ZMod (2*N))-1)).re
  have ht : 0 < t := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega : 0 < 2*N))
  have hn1 : 1 ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hc (χ : DirichletCharacter ℂ (2*N)) : |c χ| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (χ.norm_le_one _)
  have hf :
      8*(N : ℝ)*|(∑ χ, c χ * ‖S χ‖^2) - (∑ χ, c χ * ‖primeSum N w χ‖^2)| ≤
        (25/8)*(N : ℝ)*t := by
    rw [← sum_sub_distrib]
    calc
      _ ≤ 8*(N : ℝ) * (∑ χ, |c χ * ‖S χ‖^2 - c χ * ‖primeSum N w χ‖^2|) :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ ∑ χ, (72*(N : ℝ)^2 * ‖S χ - primeSum N w χ‖^2 + ‖primeSum N w χ‖^2) := by
        rw [mul_sum]
        exact sum_le_sum fun χ _ => weighted_error hn1 (hc χ) _ _
      _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum]
        dsimp [t]
        nlinarith [mul_le_mul_of_nonneg_left herr (Nat.cast_nonneg (α:=ℝ) N),
          energy_bound w hb]
  rw [← exact_count hn he w hw, add_sub_add_right_eq_sub, signedEnergy, signedEnergy,
    ← sub_div, abs_div, abs_of_pos ht, div_le_iff₀ ht]
  apply (mul_le_mul_iff_right₀ (show 0 < 8 * (N : ℝ) by linarith)).mp
  exact hf.trans_eq (by dsimp [t]; ring)

/-- A verified threshold for a *particular* even number, without an asymptotic
    main term. No hypothesis here asserts that the threshold is attained. -/
theorem threshold_iff [NeZero (2*N)] (hn : 4 ≤ N) (he : Even N) (w : ℕ → ℝ)
    (hw : ∀ n, n.Prime → n ≤ N → w n = 1) (hb : ∀ p ∈ samples N, |w p| ≤ 1)
    (S : DirichletCharacter ℂ (2*N) → ℂ)
    (herr : 64 * (N : ℝ) * (∑ χ, ‖S χ - primeSum N w χ‖^2) ≤ ((2*N).totient : ℝ)) :
    1/2 < signedEnergy N S + diagonal N ↔ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=N := by
  obtain ⟨hl, hu⟩ := abs_le.mp (stable_count hn he w hw hb S herr)
  constructor
  · intro h
    have hr : 0 < ((representations N).card : ℝ) := by linarith
    obtain ⟨p,hp⟩ := card_pos.mp (Nat.cast_pos.mp hr)
    simp only [representations, mem_filter, mem_range] at hp
    exact ⟨p, N-p, hp.2.1, hp.2.2, by omega⟩
  · rintro ⟨p,q,hp,hq,hs⟩
    have hx : p ∈ representations N := by
      simp only [representations, mem_filter, mem_range]
      exact ⟨by omega, hp, by rwa [show N-p=q by omega]⟩
    have hr : 1 ≤ ((representations N).card : ℝ) := by
      exact_mod_cast (show 1 ≤ (representations N).card from card_pos.mpr ⟨_,hx⟩)
    linarith

end DoubledGoldbach
