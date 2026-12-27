module

public import Matched

/-! # Local mean square and an obstruction at a nearby rational -/
@[expose] public section
noncomputable section

open Finset ZMod
open scoped Classical

namespace Resonance

variable {q : ℕ} [NeZero q]

def raw (a t : ZMod q) : ℂ :=
  if t=0 then 1 else 1+stdAddChar (a*t)

lemma local_sq (a t : ZMod q) :
    ‖raw a t‖^2 = 2 + 2 * (stdAddChar (a*t)).re - if t=0 then 3 else 0 := by
  unfold raw
  by_cases h : t=0
  · simp [h,AddChar.map_zero_eq_one]
    norm_num
  · rw [ite_eq_right h,ite_eq_right h,sub_zero,Complex.sq_norm,
      Complex.normSq_add,Complex.normSq_one,Complex.normSq_eq_norm_sq]
    have hz : ‖stdAddChar (a*t)‖ = 1 := by rw [stdAddChar_apply,Circle.norm_coe]
    rw [hz,one_mul,Complex.conj_re]
    ring

theorem local_sum (a : ZMod q) (ha : a ≠ 0) :
    ∑ t : ZMod q, ‖raw a t‖^2 = 2*(q:ℝ)-3 := by
  have hψ : (stdAddChar.mulShift a : AddChar (ZMod q) ℂ) ≠ 1 :=
    (ZMod.isPrimitive_stdAddChar q) ha
  have h := AddChar.sum_eq_zero_of_ne_one hψ
  simp only [AddChar.mulShift_apply] at h
  simp_rw [local_sq]
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← Complex.re_sum,h]
  simp [ZMod.card]
  ring

def weight (p : ℝ) := p * Real.sqrt (p*(2*p-3)) / (p-1)^2

/-- Average over all classes of the full twisted local factor at a prime. -/
theorem local_average (a : ZMod q) (ha : a ≠ 0) (hq : 3 ≤ q) :
    (∑ t : ZMod q, ‖(-(q:ℂ)/((q:ℂ)-1)^2)*raw a t‖^2)/(q:ℝ) =
      (weight q / q)^2 := by
  have hq' : (3:ℝ) ≤ q := by exact_mod_cast hq
  have hq₀ : (0:ℝ) < q := by linarith
  have h1 : 0 < (q:ℝ)-1 := by linarith
  have h2 : ‖(q:ℂ)-1‖ = (q:ℝ)-1 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1]
  simp_rw [norm_mul, mul_pow]
  rw [← mul_sum, local_sum a ha,norm_div,norm_neg,norm_pow,h2,
    Complex.norm_natCast, weight, div_pow, div_pow, div_pow, mul_pow,Real.sq_sqrt (by nlinarith)]
  field_simp

/-- An exact integer construction. If D is much larger than q,
there is a reduced b/d with d divisible by 4 at distance 1/(qd) from 1/q. -/
theorem nearby {q D : ℕ} (hq : Odd q) (hr : 16*q ≤ D) :
    ∃ b d : ℕ, 3*D < 4*d ∧ d ≤ D ∧ 4 ∣ d ∧ b.Coprime d ∧ q*b=d+1 := by
  have hu := Nat.odd_iff.mp hq
  have hq₀ : 0 < q := by omega
  let r := q%4
  have hr' : r=1 ∨ r=3 := by unfold r; omega
  have hdef : (q*r)%4 = 1 := by
    rw [Nat.mul_mod]
    change (r*(r%4))%4 = 1
    rcases hr' with he|he <;> rw [he]
  have hlow : q*r ≤ 3*q := by nlinarith [show r ≤ 3 by omega]
  let k := (D+1-q*r)/(4*q)
  let b := r+4*k
  have hmul : q*b = q*r+4*q*k := by unfold b; ring
  have hk : 4*q*k ≤ D+1-q*r := Nat.mul_div_le _ _
  have hk' : D+1-q*r < 4*q*k+4*q := by
    have h := Nat.div_add_mod (D+1-q*r) (4*q)
    have hh := Nat.mod_lt (D+1-q*r) (show 0 < 4*q by omega)
    unfold k
    omega
  let d := q*b-1
  have he : q*b=d+1 := by unfold d; omega
  have hd : 4∣d := by
    rw [Nat.dvd_iff_mod_eq_zero]
    have h : q*b = q*r+4*(q*k) := by rw [hmul];ring
    omega
  refine ⟨b,d,by omega,by omega,hd,?_,he⟩
  apply Nat.coprime_iff_gcd_eq_one.mpr
  have h₁ : Nat.gcd b d ∣ d+1 := he ▸ dvd_mul_of_dvd_right (Nat.gcd_dvd_left b d) q
  have h₂ := Nat.dvd_sub h₁ (Nat.gcd_dvd_right b d)
  exact Nat.eq_one_of_dvd_one (by simpa using h₂)


theorem separation {b d q : ℕ} (hd : 0 < d) (hq : 0 < q) (he : q*b=d+1) :
    (b:ℝ)/d - 1/q = 1/((d:ℝ)*q) := by
  have h : (q:ℝ)*b = d+1 := by exact_mod_cast he
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  field_simp
  linarith

/-- Apply to the pointwise discrepancy inequality from partial summation.
The loss here is independent of the length and the denominators. -/
theorem obstruction {ι : Type*} (s : Finset ι) {A R T : ι → ℝ} {u v J : ℝ}
    (hA : ∀ i ∈ s, 0 ≤ u*A i)
    (h : ∀ i ∈ s, u*A i ≤ R i + v*T i)
    (hR : ∑ i ∈ s, (R i)^2 ≤ J) (hT : ∑ i ∈ s, (T i)^2 ≤ J) :
    u^2 * ∑ i ∈ s, (A i)^2 ≤ 2*(1+v^2)*J := by
  calc
    _ = ∑ i ∈ s, (u*A i)^2 := by simp_rw [mul_pow, mul_sum]
    _ ≤ ∑ i ∈ s, (2*(R i)^2+2*v^2*(T i)^2) := by
      refine sum_le_sum fun i hi => ?_
      have h₀ := pow_le_pow_left₀ (hA i hi) (h i hi) 2
      nlinarith [sq_nonneg (R i-v*T i)]
    _ = 2*∑ i ∈ s, (R i)^2 + 2*v^2*∑ i ∈ s, (T i)^2 := by
      rw [sum_add_distrib,← mul_sum,← mul_sum]
    _ ≤ 2*(1+v^2)*J := by nlinarith [mul_le_mul_of_nonneg_left hT (sq_nonneg v)]

end Resonance
