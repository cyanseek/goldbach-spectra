module

public import Quarter
public import DoubledGoldbach

/-!
# Odd characters on the two sides of reduction modulo 2m

Take N = 2m. On the units represented by labels from 1 to N−1, the odd
characters modulo 2N split into two equal parts. The difference of the two
unnormalized second moments isolates exactly the reflected pairs. Keeping
the same additive constant in both moments costs nothing on an interior
support. The constant is modelled by the label 1.
-/

@[expose] public section
noncomputable section

open Finset
open scoped Classical ComplexConjugate

namespace OddPair
open Quarter

/-- Odd characters modulo 4m induced from the lower modulus 2m. -/
def lower (m : ℕ) [NeZero (4*m)] : Finset (Char m) :=
  univ.filter fun χ => χ (-1) = -1 ∧ χ (lift m) = 1

variable {m a b : ℕ} [NeZero (4*m)]

lemma signed_weight (χ : Char m) :
    χ (-(lift m)) - χ (lift m) =
      (if χ ∈ sector m then 2 else 0) - (if χ ∈ lower m then 2 else 0) := by
  have r : χ (-1) = 1 ∨ χ (-1) = -1 :=
    sq_eq_one_iff.mp (by rw [← map_pow]; simp)
  have s : χ (lift m) = 1 ∨ χ (lift m) = -1 :=
    sq_eq_one_iff.mp (by rw [← map_pow, lift_sq, map_one])
  rw [show -(lift m) = (-1)*lift m by simp, map_mul]
  rcases r with hr|hr <;> rcases s with hs|hs <;> norm_num [sector, lower, hr, hs]

omit [NeZero (4*m)] in
lemma reflection (ha : 0 < a) (ham : a < 2*m) (hb : Odd b) (hbm : b < 2*m) :
    (a : RingMod m) = -(lift m) * b ↔ a+b = 2*m := by
  rw [neg_mul, lift_mul hb, eq_neg_iff_add_eq_zero, ← Nat.cast_add]
  have hh : ((0:ℕ) : RingMod m) = 0 := by simp
  rw [← hh, ZMod.natCast_eq_natCast_iff', Nat.zero_mod]
  by_cases h : a+(2*m+b) < 4*m
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

omit [NeZero (4*m)] in
lemma no_shift (ham : a < 2*m) (hb : Odd b) (hbm : b < 2*m) :
    (a : RingMod m) ≠ lift m * b := by
  rw [lift_mul hb, Ne, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (show a < 4*m by omega),
    Nat.mod_eq_of_lt (show 2*m+b < 4*m by omega)]
  omega

theorem kernel (ha : 0 < a) (ham : a < 2*m) (hu : a.Coprime (4*m))
    (hb : Odd b) (hbm : b < 2*m) :
    2 * ((∑ χ ∈ sector m, conj (χ a) * χ b) -
         (∑ χ ∈ lower m, conj (χ a) * χ b)) =
      if a+b = 2*m then ((4*m).totient : ℂ) else 0 := by
  have ha' : IsUnit (a : RingMod m) := (ZMod.isUnit_iff_coprime ..).mpr hu
  calc
    _ = ∑ χ : Char m, (χ (a : RingMod m)⁻¹ * χ (-(lift m) * b) -
                        χ (a : RingMod m)⁻¹ * χ (lift m * b)) := by
      rw [← show univ.filter (fun χ => χ ∈ sector m) = sector m by ext; simp,
        ← show univ.filter (fun χ => χ ∈ lower m) = lower m by ext; simp,
        sum_filter, sum_filter, ← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun χ _ => ?_
      rw [DoubledGoldbach.conj_apply χ _ ha', map_mul, map_mul]
      have hw := signed_weight χ
      split_ifs at hw ⊢ <;> linear_combination - (χ (a : RingMod m)⁻¹ * χ b) * hw
    _ = _ := by
      simp only [sum_sub_distrib, DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha',
        reflection ha ham hb hbm, ite_eq_right (no_shift ham hb hbm), sub_zero]

theorem lower_size (hm : 1 < m) :
    4 * (lower m).card = (4*m).totient := by
  have h := kernel (m:=m) (a:=1) (b:=1) (by decide) (by omega) (by simp) (by decide) (by omega)
  simp [show 2 ≠ 2*m by omega] at h
  have h' : (sector m).card = (lower m).card := by
    exact_mod_cast (sub_eq_zero.mp h)
  rw [← h', sector_size hm]

def transform (S : Finset ℕ) (w : ℕ → ℝ) (χ : Char m) : ℂ :=
  ∑ a ∈ S, (w a : ℂ) * χ a

def reflected (m : ℕ) (S : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ a ∈ S, ∑ b ∈ S, if a+b = 2*m then w a * w b else 0

omit [NeZero (4*m)] in
lemma expansion (S : Finset ℕ) (w : ℕ → ℝ) (A : Finset (Char m)) :
    (∑ χ ∈ A, ((‖transform S w χ‖^2 : ℝ) : ℂ)) =
      ∑ a ∈ S, ∑ b ∈ S, (w a : ℂ) * w b * (∑ χ ∈ A, conj (χ a) * χ b) := by
  calc
    _ = ∑ χ ∈ A, ∑ a ∈ S, ∑ b ∈ S,
          conj ((w a : ℂ) * χ a) * ((w b : ℂ) * χ b) := by
      refine sum_congr rfl fun χ _ => ?_
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, mul_comm]
      simp only [transform, map_sum, sum_mul, mul_sum]
      rw [sum_comm]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun χ _ => ?_
      rw [map_mul, Complex.conj_ofReal]
      ring

/-- Signed identity for any real weights on an arbitrary subset of the units
represented between 1 and 2m−1. The two sides involve odd characters only. -/
theorem energy (S : Finset ℕ) (w : ℕ → ℝ)
    (hs : ∀ a ∈ S, 0 < a ∧ a < 2*m ∧ a.Coprime (4*m)) :
    2 * ((∑ χ ∈ sector m, ‖transform S w χ‖^2) -
         (∑ χ ∈ lower m, ‖transform S w χ‖^2)) =
      ((4*m).totient : ℝ) * reflected m S w := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_sum,
    Complex.ofReal_ofNat, Complex.ofReal_natCast, expansion, reflected]
  rw [← sum_sub_distrib, mul_sum, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [← sum_sub_distrib, mul_sum, mul_sum]
  refine sum_congr rfl fun b hb => ?_
  obtain ⟨ha',ham,hu⟩ := hs a ha
  obtain ⟨_,hbm,hv⟩ := hs b hb
  have ho : Odd b := Nat.coprime_two_right.mp (hv.of_dvd_right (by exact ⟨2*m, by omega⟩))
  rw [← mul_sub, mul_left_comm, kernel ha' ham hu ho hbm]
  split_ifs <;> simp [mul_comm]

/-- The integral term in the two odd explicit formulas can have any common
value. It vanishes from the difference on an interior support. -/
theorem interior (hm : 1 < m) (S : Finset ℕ) (w : ℕ → ℝ) (t : ℝ)
    (hs : ∀ a ∈ S, 1 < a ∧ a+1 < 2*m ∧ a.Coprime (4*m)) :
    2 * ((∑ χ ∈ sector m, ‖-(transform S w χ + t)‖^2) -
         (∑ χ ∈ lower m, ‖-(transform S w χ + t)‖^2)) =
      ((4*m).totient : ℝ) * reflected m S w := by
  let W := fun x : ℕ => if x = 1 then t else w x
  have hn : 1 ∉ S := fun hx => lt_irrefl _ (hs 1 hx).1
  have hw (x : ℕ) (hx : x ∈ S) : W x = w x := ite_eq_right (hs x hx).1.ne'
  have hh (x : ℕ) (hx : x ∈ insert 1 S) : 0 < x ∧ x < 2*m ∧ x.Coprime (4*m) := by
    rcases mem_insert.mp hx with rfl|hx
    · exact ⟨by omega, by omega, by simp⟩
    obtain ⟨h₁,h₂,h₃⟩ := hs x hx
    exact ⟨by omega, by omega, h₃⟩
  have h₁ (χ : Char m) : transform (insert 1 S) W χ = transform S w χ + t := by
    rw [transform, transform, sum_insert hn, add_comm]
    simp only [Nat.cast_one, map_one, mul_one, show W 1 = t by simp [W]]
    congr 1
    exact sum_congr rfl fun x hx => by rw [hw x hx]
  have h₂ : reflected m (insert 1 S) W = reflected m S w := by
    rw [reflected, reflected, sum_insert hn, sum_insert hn, ite_eq_right (by omega)]
    have hz : (∑ b ∈ S, if 1+b = 2*m then W 1 * W b else 0) = 0 :=
      sum_eq_zero fun b hb => ite_eq_right (by have := (hs b hb).2.1; omega)
    rw [hz, zero_add, zero_add]
    refine sum_congr rfl fun a ha => ?_
    rw [sum_insert hn, ite_eq_right (by have := (hs a ha).2.1; omega), zero_add, hw a ha]
    exact sum_congr rfl fun b hb => by rw [hw b hb]
  simpa only [h₁, h₂, norm_neg] using energy (insert 1 S) W hh

end OddPair
