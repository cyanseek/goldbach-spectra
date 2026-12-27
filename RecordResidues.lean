module

public import Mathlib

/-!
# Recovering exact small-modulus residue counts from integer power sums

An integer polynomial implements each residue indicator modulo a prime power.
This is an alternative to working modulo X^p - 1 in the paper proof.
-/

@[expose] public section
noncomputable section
open Finset Polynomial

namespace RecordResidues

def test (p e b : ℕ) : ℤ[X] := (1 - (X - C (b:ℤ))^(p-1))^e

lemma test_degree (p e b : ℕ) : (test p e b).natDegree ≤ e*(p-1) := by
  rw [test, natDegree_pow]
  apply Nat.mul_le_mul_left
  apply (natDegree_sub_le _ _).trans
  rw [natDegree_one, natDegree_pow, natDegree_X_sub_C, mul_one]
  omega

lemma indicator {p e : ℕ} (hp : p.Prime) (he : e ≤ p-1) (b t : ℕ) :
    ((eval (t:ℤ) (test p e b) : ℤ) : ZMod (p^e)) =
      if t ≡ b [MOD p] then 1 else 0 := by
  let : Fact (Nat.Prime p) := ⟨hp⟩
  rw [test, eval_pow, eval_sub, eval_one, eval_pow, eval_sub, eval_X, eval_C]
  by_cases h : t ≡ b [MOD p]
  · rw [ite_eq_left h]
    have hd : (p:ℤ) ∣ (t:ℤ)-b := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr h.symm)
    have hpow : ((p^e:ℕ):ℤ) ∣ ((t:ℤ)-b)^(p-1) := by
      rw [Nat.cast_pow]
      exact (pow_dvd_pow (p:ℤ) he).trans (pow_dvd_pow_of_dvd hd _)
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hpow
    rw [Int.cast_pow, Int.cast_sub, hz, Int.cast_one, sub_zero, one_pow]
  · rw [ite_eq_right h, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]
    apply pow_dvd_pow_of_dvd
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hne : (t:ZMod p) - b ≠ 0 := sub_ne_zero.mpr
      (fun heq => h ((ZMod.natCast_eq_natCast_iff t b p).mp heq))
    push_cast
    rw [ZMod.pow_card_sub_one_eq_one hne, sub_self]

lemma sum_eval {A B : Finset ℕ} {k : ℕ} (hc : A.card = B.card)
    (hm : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      ∑ t ∈ A, (t:ℤ)^j = ∑ t ∈ B, (t:ℤ)^j)
    {f : ℤ[X]} (hf : f.natDegree ≤ k) :
    ∑ t ∈ A, eval (t:ℤ) f = ∑ t ∈ B, eval (t:ℤ) f := by
  simp_rw [eval_eq_sum_range]
  rw [sum_comm, sum_comm (s:=B)]
  apply sum_congr rfl
  intro j hj
  rw [← mul_sum, ← mul_sum]
  by_cases hz : j = 0
  · simp [hz,hc]
  · have hj' := mem_range.mp hj
    rw [hm j (by omega) (by omega)]

lemma eval_counts {p e : ℕ} (hp : p.Prime) (he : e ≤ p-1) (A : Finset ℕ) (b : ℕ) :
    ((∑ t ∈ A, eval (t:ℤ) (test p e b) : ℤ) : ZMod (p^e)) =
      ((A.filter fun t => t ≡ b [MOD p]).card : ZMod (p^e)) := by
  rw [Int.cast_sum]
  simp_rw [indicator hp he]
  exact sum_boole _ _

theorem residue_counts {A B : Finset ℕ} {k p e : ℕ}
    (hp : p.Prime) (he : e ≤ p-1) (hd : e*(p-1) ≤ k)
    (hc : A.card = B.card) (hs : A.card < p^e)
    (hm : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      ∑ t ∈ A, (t:ℤ)^j = ∑ t ∈ B, (t:ℤ)^j) (b : ℕ) :
    (A.filter fun t => t ≡ b [MOD p]).card = (B.filter fun t => t ≡ b [MOD p]).card := by
  have hse := sum_eval hc hm ((test_degree p e b).trans hd)
  have hn : ((A.filter fun t => t ≡ b [MOD p]).card : ZMod (p^e)) =
      ((B.filter fun t => t ≡ b [MOD p]).card : ZMod (p^e)) := by
    rw [← eval_counts hp he, ← eval_counts hp he, hse]
  exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp hn).eq_of_lt_of_lt
    ((card_filter_le _ _).trans_lt hs)
    ((card_filter_le _ _).trans_lt (hc ▸ hs))

end RecordResidues
