module

public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.DirichletCharacter.Bounds
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Tactic

/-! # A single character sector recovers the first quarter of a period.

For modulus 4m, retain only the characters taking value −1 on both −1 and 1+2m.
Positive integers below m occupy at most one site per four-element orbit.
-/
@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quarter

abbrev Char (m : ℕ) := DirichletCharacter ℂ (4*m)
abbrev RingMod (m : ℕ) := ZMod (4*m)

def lift (m : ℕ) : RingMod m := 1 + ↑(2*m)

def sector (m : ℕ) [NeZero (4*m)] : Finset (Char m) := by
  classical
  exact univ.filter fun χ => χ (-1) = -1 ∧ χ (lift m) = -1

variable {m a b : ℕ} [NeZero (4*m)]

lemma lift_sq (m : ℕ) : (lift m) ^ 2 = 1 := by
  have hz : (4 : RingMod m) * m = 0 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using ZMod.natCast_self (4*m)
  unfold lift
  push_cast
  linear_combination ((m : RingMod m)+1) * hz

lemma weight (χ : Char m) :
    (1 - χ (-1)) * (1 - χ (lift m)) = if χ ∈ sector m then 4 else 0 := by
  classical
  have s : ∀ t : RingMod m, t^2 = 1 → χ t = 1 ∨ χ t = -1 := by
    intro t ht
    apply sq_eq_one_iff.mp
    rw [← map_pow, ht, map_one]
  have hneg : (1:ℂ) ≠ -1 := by norm_num
  rcases s (-1) (by simp) with h|h <;>
    rcases s (lift m) (lift_sq m) with h'|h' <;> simp [sector,h,h',hneg]; norm_num

omit [NeZero (4*m)] in
lemma lift_mul (hb : Odd b) :
    lift m * b = (↑(2*m+b) : RingMod m) := by
  obtain ⟨k,rfl⟩ := hb
  have hz : (4 : RingMod m) * m = 0 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using ZMod.natCast_self (4*m)
  unfold lift
  push_cast
  linear_combination (k : RingMod m) * hz

omit [NeZero (4*m)] in
lemma neg_ne {t : ℕ} (ha : 0 < a) (hat : a+t < 4*m) :
    (a : RingMod m) ≠ -(t : RingMod m) := by
  intro h
  have hh : ((a+t : ℕ) : RingMod m) = ((0 : ℕ) : RingMod m) := by
    rw [Nat.cast_add, h, neg_add_cancel, Nat.cast_zero]
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hat, Nat.zero_mod] at hh
  omega

/-- Orthogonality on the restricted set, including the normalization. -/
theorem kernel (ha : 0 < a) (ham : a < m) (hu : a.Coprime (4*m))
    (hb : Odd b) (hbm : b < m) :
    4 * (∑ χ ∈ sector m, χ (a : RingMod m)⁻¹ * χ b) =
      if a=b then ((4*m).totient : ℂ) else 0 := by
  classical
  have hunit : IsUnit (a : RingMod m) := (ZMod.isUnit_iff_coprime ..).mpr hu
  have h0 : (a : RingMod m) = b ↔ a = b := by
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (show a < 4*m by omega),
      Nat.mod_eq_of_lt (show b < 4*m by omega)]
  have h1 : (a : RingMod m) ≠ -b := neg_ne ha (by omega)
  have h2 : (a : RingMod m) ≠ lift m * b := by
    rw [lift_mul hb, Ne, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (show a < 4*m by omega),
      Nat.mod_eq_of_lt (show 2*m+b < 4*m by omega)]
    omega
  have h3 : (a : RingMod m) ≠ -(lift m * b) := by
    rw [lift_mul hb]
    exact neg_ne ha (by omega)
  let f := fun (x : RingMod m) (χ : Char m) => χ (a : RingMod m)⁻¹ * χ x
  calc
    _ = ∑ χ : Char m, (f b χ - f (-b) χ - f (lift m * b) χ + f (-(lift m * b)) χ) := by
      rw [mul_sum, ← show univ.filter (fun χ => χ ∈ sector m) = sector m by ext; simp, sum_filter]
      apply sum_congr rfl
      intro χ _
      have h : (- (b : RingMod m)) = (-1) * b := by ring
      have h' : -(lift m * b) = (-1) * (lift m * b) := by ring
      unfold f
      simp only [h, h', map_mul]
      have hw := weight χ
      split_ifs with hh
      · rw [ite_eq_left hh] at hw
        linear_combination - (χ (a : RingMod m)⁻¹ * χ b) * hw
      · rw [ite_eq_right hh] at hw
        linear_combination - (χ (a : RingMod m)⁻¹ * χ b) * hw
    _ = _ := by
      simp only [f, sum_add_distrib, sum_sub_distrib,
        DirichletCharacter.sum_char_inv_mul_char_eq ℂ hunit, h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
      ring

/-- This sector contains precisely one quarter of the characters. -/
theorem sector_size (hm : 1 < m) : 4 * (sector m).card = (4*m).totient := by
  have h := kernel (a:=1) (b:=1) (by decide) hm (by simp) (by decide) hm
  simp only [Nat.cast_one, ZMod.inv_one, map_one, mul_one, sum_const, nsmul_eq_mul, ↓reduceIte] at h
  exact_mod_cast h

def support (m : ℕ) : Finset ℕ :=
  (Ico 1 m).filter fun n => n.Coprime (4*m)

def transform (f : ℕ → ℝ) (χ : Char m) : ℂ :=
  ∑ n ∈ support m, (f n : ℂ) * χ n

def readout (S : Char m → ℂ) (a : ℕ) : ℂ :=
  (4 * ∑ χ ∈ sector m, χ (a : RingMod m)⁻¹ * S χ) / ((4*m).totient : ℂ)

theorem exact_entry (ha : a ∈ support m) (f : ℕ → ℝ) :
    readout (m:=m) (transform f) a = f a := by
  have htot := Nat.totient_pos.mpr (NeZero.pos (4*m))
  have ht : ((4*m).totient : ℂ) ≠ 0 := by exact_mod_cast htot.ne'
  apply (div_eq_iff ht).mpr
  simp only [transform, mul_sum]
  rw [sum_comm, ← sum_ite_eq_of_mem (support m) a (fun x => (f x : ℂ) * ((4*m).totient : ℂ)) ha]
  refine sum_congr rfl fun b hb => ?_
  obtain ⟨ha',hu⟩ := mem_filter.mp ha
  obtain ⟨hb',hv⟩ := mem_filter.mp hb
  have odd : Odd b := Nat.coprime_two_right.mp (hv.of_dvd_right (by exact ⟨2*m, by omega⟩))
  have h := kernel (mem_Ico.mp ha').1 (mem_Ico.mp ha').2 hu odd (mem_Ico.mp hb').2
  calc
    _ = (f b : ℂ) * (4 * (∑ χ ∈ sector m, χ (a : RingMod m)⁻¹ * χ b)) := by
      simp only [mul_sum]
      exact sum_congr rfl fun χ _ => by ring
    _ = _ := by rw [h]; split <;> simp

/-- Uniform stability with no dimension factor.  Only the average absolute
error over the retained sector enters. -/
theorem stable_entry (ha : a ∈ support m) (f : ℕ → ℝ) (S : Char m → ℂ)
    (ε : ℝ) (herr : 4 * (∑ χ ∈ sector m, ‖S χ - transform f χ‖) ≤
      ε * ((4*m).totient : ℝ)) :
    |(readout S a).re - f a| ≤ ε := by
  have ht : 0 < ((4*m).totient : ℝ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos (4*m)))
  have hh : ‖readout S a - readout (m:=m) (transform f) a‖ ≤ ε := by
    unfold readout
    rw [← sub_div, ← mul_sub, ← sum_sub_distrib, norm_div, norm_mul, Complex.norm_natCast,
      div_le_iff₀ ht]
    norm_num only [Complex.norm_ofNat]
    refine le_trans ?_ herr
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply (norm_sum_le ..).trans
    refine sum_le_sum fun χ _ => ?_
    rw [← mul_sub, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one ..)
  rw [exact_entry ha f] at hh
  exact (Complex.abs_re_le_norm (readout S a - (f a : ℂ))).trans hh

/-- Proper powers carry at most half of a prime's normalized signal. -/
theorem composite_gap {n : ℕ} (hn : 1 < n) (hc : ¬n.Prime) :
    2 * ArithmeticFunction.vonMangoldt n ≤ Real.log n := by
  rw [ArithmeticFunction.vonMangoldt_apply]
  split
  · have hpos : (0 : ℝ) < n.minFac := by exact_mod_cast Nat.minFac_pos n
    have hsq : (n.minFac : ℝ)^2 ≤ n := by
      exact_mod_cast Nat.minFac_sq_le_self (by omega : 0 < n) hc
    have hh := Real.log_le_log (pow_pos hpos 2) hsq
    rwa [Real.log_pow, Nat.cast_ofNat] at hh
  · simpa using Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn.le)

/-- Classify one entry without testing for prime powers. -/
theorem prime_test (hn : 1 < a) {x : ℝ}
    (he : |x - ArithmeticFunction.vonMangoldt a| < Real.log a / 4) :
    3 * Real.log a / 4 < x ↔ a.Prime := by
  obtain ⟨hl,hu⟩ := abs_lt.mp he
  constructor
  · intro h
    by_contra hnp
    linarith [composite_gap hn hnp]
  · intro hp
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp] at hl
    linarith

def signal (w : ℕ → ℝ) (n : ℕ) := w n * ArithmeticFunction.vonMangoldt n

theorem detect (ha : a ∈ support m) (hn : 1 < a) (w : ℕ → ℝ) (hw : w a = 1)
    (S : Char m → ℂ) (ε : ℝ) (hε : ε < Real.log a / 4)
    (herr : 4 * (∑ χ ∈ sector m, ‖S χ - transform (signal w) χ‖) ≤
      ε * ((4*m).totient : ℝ)) :
    3 * Real.log a / 4 < (readout S a).re ↔ a.Prime := by
  apply prime_test hn
  have h := (stable_entry ha (signal w) S ε herr).trans_lt hε
  simpa only [signal, hw, one_mul] using h

/-- Include the excluded prime 2 explicitly. No primality oracle is used. -/
def recognized (S : Char m → ℂ) (a : ℕ) : Prop :=
  a = 2 ∨ (1 < a ∧ a ∈ support m ∧ 3 * Real.log a / 4 < (readout S a).re)

def pairs (S : Char m → ℂ) (N : ℕ) : Finset ℕ :=
  (range (N+1)).filter fun a => recognized S a ∧ recognized S (N-a)

variable {X : ℕ} {w : ℕ → ℝ} {S : Char m → ℂ} {ε : ℝ}

theorem recognized_iff (hpow : ∃ e : ℕ, 4*m = 2^e) (hX : X < m)
    (hw : ∀ n, 3 ≤ n → n ≤ X → w n = 1) (hε : ε < Real.log 3 / 4)
    (herr : 4 * (∑ χ ∈ sector m, ‖S χ - transform (signal w) χ‖) ≤
      ε * ((4*m).totient : ℝ)) (ha : a ≤ X) : recognized S a ↔ a.Prime := by
  by_cases he : a = 2
  · subst a
    exact iff_of_true (Or.inl rfl) Nat.prime_two
  have test : ∀ hn : 1 < a, a ∈ support m →
      (3 * Real.log a / 4 < (readout S a).re ↔ a.Prime) := by
    intro hn hu
    have ha3 : 3 ≤ a := by omega
    have hl := Real.log_le_log (by norm_num : (0:ℝ) < 3)
      (show (3 : ℝ) ≤ a by exact_mod_cast ha3)
    exact detect hu hn w (hw a ha3 ha) S ε (by linarith) herr
  constructor
  · rintro (h | ⟨hn,hu,ht⟩)
    · contradiction
    · exact (test hn hu).mp ht
  · intro hp
    have hu : a ∈ support m := by
      refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hp.pos, by omega⟩, ?_⟩
      obtain ⟨e, h⟩ := hpow
      rw [h]
      exact (hp.coprime_iff_not_dvd.mpr fun hd =>
        he ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp hd).symm).pow_right e
    exact Or.inr ⟨hp.one_lt, hu, (test hp.one_lt hu).mpr hp⟩

/-- One set of measurements suffices for all targets through X at once.
The pairs are ordered, and the midpoint is counted exactly once. -/
theorem recover_all (hpow : ∃ e : ℕ, 4*m = 2^e) (hX : X < m)
    (hw : ∀ n, 3 ≤ n → n ≤ X → w n = 1) (hε : ε < Real.log 3 / 4)
    (herr : 4 * (∑ χ ∈ sector m, ‖S χ - transform (signal w) χ‖) ≤
      ε * ((4*m).totient : ℝ)) (N : ℕ) (hN : N ≤ X) :
    pairs S N = (range (N+1)).filter fun a => a.Prime ∧ (N-a).Prime := by
  ext a
  simp only [pairs, mem_filter, mem_range]
  by_cases ha : a < N+1
  · rw [recognized_iff hpow hX hw hε herr (by omega : a ≤ X),
      recognized_iff hpow hX hw hε herr (by omega : N-a ≤ X)]
  · simp [ha]

end Quarter
