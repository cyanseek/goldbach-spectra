module

public import RecordMoments

/-!
# Applying the integer moment comparison to squarefree numbers

One compares two ordinary integers and their totients, with a common
reference primorial. The final statement contains no logarithmic premise.
-/

@[expose] public section
noncomputable section
open Finset

namespace RecordMoments

def changes (Y n : ℕ) : Finset ℕ :=
  (n.primeFactors \ Y.primesLE) ∪ (Y.primesLE \ n.primeFactors)

lemma signed_sum (Y n : ℕ) (g : ℕ → ℝ) :
    ∑ p ∈ changes Y n, (sign Y p:ℝ) * g p =
      (∑ p ∈ n.primeFactors, g p) - ∑ p ∈ Y.primesLE, g p := by
  have hd : Disjoint (n.primeFactors \ Y.primesLE) (Y.primesLE \ n.primeFactors) :=
    disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₁).2 (mem_sdiff.mp h₂).1
  rw [changes, sum_union hd, ← sum_sdiff_sub_sum_sdiff]
  rw [sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  · refine sum_congr rfl fun p hp => ?_
    obtain ⟨hi,hj⟩ := mem_sdiff.mp hp
    have h : Y < p := lt_of_not_ge fun hn =>
      hj (Nat.mem_primesLE.mpr ⟨hn,Nat.prime_of_mem_primeFactors hi⟩)
    simp [sign,h]
  · refine sum_congr rfl fun p hp => ?_
    have h : ¬ Y < p := not_lt.mpr (Nat.le_of_mem_primesLE (mem_sdiff.mp hp).1)
    simp [sign,h]

def baseLog (Y d : ℕ) : ℝ :=
  ∑ p ∈ Y.primesLE, Real.log (1 - (offset Y p:ℝ)/((Y:ℝ)-d))

lemma score_product (Y n d : ℕ) (hY : 1 < Y) (hd : d ≤ 1) :
    score Y (changes Y n) ((Y:ℝ)-d) =
      Real.log ((∏ p ∈ n.primeFactors, (p-d) : ℕ) : ℝ) -
      (n.primeFactors.card:ℝ) * Real.log ((Y:ℝ)-d) - baseLog Y d := by
  have hy : 0 < (Y:ℝ)-d := sub_pos.mpr (by exact_mod_cast (show d < Y by omega))
  have hp (p : ℕ) (h : p ∈ n.primeFactors) : d < p :=
    lt_of_le_of_lt hd (Nat.prime_of_mem_primeFactors h).one_lt
  rw [score, signed_sum, Nat.cast_prod, Real.log_prod
    (fun p hi => (Nat.cast_pos.mpr (Nat.sub_pos_of_lt (hp p hi)) : (0:ℝ) < _).ne')]
  congr 1
  rw [← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
  refine sum_congr rfl fun p hi => ?_
  have hpd : ((p-d:ℕ):ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.sub_pos_of_lt (hp p hi))).ne'
  rw [← Real.log_div hpd hy.ne', Nat.cast_sub (hp p hi).le, offset]
  push_cast
  congr 1
  field_simp
  ring

lemma squarefree_totient {n : ℕ} (hn : Squarefree n) :
    (∏ p ∈ n.primeFactors, (p-1)) = n.totient := by
  rw [Nat.totient_eq_div_primeFactors_mul,
    Nat.prod_primeFactors_of_squarefree hn, Nat.div_self (Nat.pos_of_ne_zero hn.ne_zero), one_mul]

lemma score_number {Y n : ℕ} (hY : 1 < Y) (hn : Squarefree n) :
    score Y (changes Y n) Y = Real.log n -
      (n.primeFactors.card:ℝ) * Real.log Y - baseLog Y 0 := by
  simpa only [Nat.cast_zero, sub_zero, Nat.sub_zero,
    Nat.prod_primeFactors_of_squarefree hn] using score_product Y n 0 hY (by decide)

lemma score_totient {Y n : ℕ} (hY : 1 < Y) (hn : Squarefree n) :
    score Y (changes Y n) ((Y:ℝ)-1) = Real.log n.totient -
      (n.primeFactors.card:ℝ) * Real.log ((Y:ℝ)-1) - baseLog Y 1 := by
  simpa only [Nat.cast_one, squarefree_totient hn] using score_product Y n 1 hY le_rfl

/-- A larger competitor of no greater totient has the same first k moments,
once both supports are known to have the indicated sizes and costs. -/
theorem preserve {Y n u k : ℕ} {B : ℝ}
    (hn : Squarefree n) (hu : Squarefree u)
    (hcard : n.primeFactors.card = u.primeFactors.card)
    (hnB : cost Y (changes Y n) ≤ B) (huB : cost Y (changes Y u) ≤ B)
    (hb : 1 ≤ B) (hz : 4*B^(k+1) < (Y:ℝ)-1)
    (ho : n ≤ u) (hf : u.totient ≤ n.totient) :
    ∀ j : ℕ, 1 ≤ j → j ≤ k → moment Y (changes Y n) j = moment Y (changes Y u) j := by
  have hY : 1 < Y := by
    have hp : 0 < B := by linarith
    have hy : (1:ℝ) < Y := by linarith [show 0 < 4*B^(k+1) by positivity]
    exact_mod_cast hy
  apply same_moments hnB huB hb hz
  · rw [score_number hY hn, score_number hY hu, hcard]
    have hp : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn.ne_zero)
    exact sub_le_sub (sub_le_sub (Real.log_le_log hp (by exact_mod_cast ho)) le_rfl) le_rfl
  · rw [score_totient hY hu, score_totient hY hn, hcard]
    have hp : (0:ℝ) < u.totient :=
      Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hu.ne_zero))
    exact sub_le_sub (sub_le_sub (Real.log_le_log hp (by exact_mod_cast hf)) le_rfl) le_rfl

end RecordMoments
