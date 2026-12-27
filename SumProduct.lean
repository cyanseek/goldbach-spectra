module

public import RecordCases

/-! # A negative answer to Question 8 of Das, Eyyunni and Patil

No two natural numbers have both their sum and their product sparsely
totient.  The proof uses a stronger obstruction on two arbitrary records.
The final statement also treats the image of the last-preimage map.
-/
@[expose] public section
noncomputable section

open Nat SparseTotient RecordExchange RecordOverlap RecordCases
open scoped Classical

namespace SumProduct

variable {x y n z p a b : ℕ}

lemma lower (hz : Record z) (ha : a ∣ rep z) (hb : b ∣ rad z) : a*b ≤ z :=
  (Nat.mul_le_mul (Nat.le_of_dvd (rep_pos hz.1) ha)
    (Nat.le_of_dvd (rad_pos z) hb)).trans_eq (split_n z)

lemma extend_rad (hz : Record z) (ha : a ∣ rad z) (hd : p ∣ z) (hp : p.Prime)
    (hc : a.Coprime p) : a*p ∣ rad z :=
  hc.mul_dvd_of_dvd_of_dvd ha (rad_dvd hz hp hd)

lemma times (h : Compatible n z) (ha : a ∣ rep z) (hp : p.Prime) (hc : a.Coprime p)
    (hl : p ∣ n) (hr : p ∣ z) : a*p ∣ rep z :=
  hc.mul_dvd_of_dvd_of_dvd ha (h.common p hp hl hr)

lemma size_test (h : Compatible n z) (hl : b ≤ z) (hu : n ≤ a)
    (hb : a^2 < 4*b) : False :=
  (h.size.trans (Nat.pow_le_pow_left hu 2)).not_gt
    (hb.trans_le (Nat.mul_le_mul_left 4 hl))

lemma six (h : Compatible n z) : 6 ∣ rep z := by
  have hn := even_record h.left
  have hz := even_record h.right
  have hd := h.common 2 Nat.prime_two hn hz
  have he : 4 ≤ z := lower h.right hd (rad_dvd h.right Nat.prime_two hz)
  have hn' : 2 < n := lt_of_not_ge fun ht => size_test h he ht (by decide)
  exact times h hd Nat.prime_three (by decide)
    (three h.left hn') (three h.right (by omega))

lemma five_right (h : Compatible n z) : 5 ∣ z := by
  have h6 := six h
  have h7 : 7 ∣ z := force_of h.right (by decide) h6 (by decide)
  by_contra hm
  have he := single h.right (by decide : Nat.Prime 5) hm h6
    (prime_mem h.right (by decide : Nat.Prime 7) h7)
  norm_num at he

lemma thirty (h : Compatible n z) : 30 ∣ rep z := by
  have h6 := six h
  have h2 := even_record h.right
  have h3 : 3 ∣ z := ((by decide : 3 ∣ 6).trans h6).trans (rep_dvd _)
  have h5 := five_right h
  have h7 : 7 ∣ z := force_of h.right (by decide) h6 (by decide)
  apply times h h6 (by decide : Nat.Prime 5) (by decide) _ h5
  by_contra hm
  obtain ⟨h₁,h₂⟩ := five_bound h.left hm
  have v2 := rad_dvd h.right (by decide : Nat.Prime 2) h2
  have v3 : 6 ∣ rad z := extend_rad h.right v2 h3 (by decide) (by decide)
  have v5 : 30 ∣ rad z := extend_rad h.right v3 h5 (by decide) (by decide)
  have hv : 210 ∣ rad z := extend_rad h.right v5 h7 (by decide) (by decide)
  have hl := lower h.right h6 hv
  have hn : 7 ∣ n := by
    by_contra hne
    exact size_test h hl (h₂ hne) (by decide)
  have h42 := times h h6 (by decide : Nat.Prime 7) (by decide) hn h7
  have h43 : 43 ∣ z := force_of h.right (by decide) h42 (by decide)
  have ht : 210*43 ∣ rad z := Nat.Coprime.mul_dvd_of_dvd_of_dvd
    (by decide) hv (rad_dvd h.right (by decide) h43)
  exact size_test h (lower h.right h42 ht) h₁ (by decide)

lemma two_ten (h : Compatible n z) : 210 ∣ rep z := by
  have ha := thirty h
  have h2 : 2 ∣ z := force_of h.right (by decide)
    ((by decide : 1 ∣ 30).trans ha) (by decide)
  have h3 : 3 ∣ z := force_of h.right (by decide)
    ((by decide : 2 ∣ 30).trans ha) (by decide)
  have h5 : 5 ∣ z := force_of h.right (by decide)
    ((by decide : 30 ∣ 30).trans ha) (by decide)
  have h7 : 7 ∣ z := force_of h.right (by decide)
    ((by decide : 6 ∣ 30).trans ha) (by decide)
  have h11 : 11 ∣ z := force_of h.right (by decide)
    ((by decide : 10 ∣ 30).trans ha) (by decide)
  have h31 : 31 ∣ z := force_of h.right (by decide)
    ((by decide : 30 ∣ 30).trans ha) (by decide)
  apply times h ha (by decide : Nat.Prime 7) (by decide) _ h7
  by_contra hm
  obtain ⟨h₁,h₂⟩ := seven_bound h.left hm
  have v2 := rad_dvd h.right (by decide : Nat.Prime 2) h2
  have v3 : 6 ∣ rad z := extend_rad h.right v2 h3 (by decide) (by decide)
  have v5 : 30 ∣ rad z := extend_rad h.right v3 h5 (by decide) (by decide)
  have v7 : 210 ∣ rad z := extend_rad h.right v5 h7 (by decide) (by decide)
  have v11 : 2310 ∣ rad z := extend_rad h.right v7 h11 (by decide) (by decide)
  have hv : 71610 ∣ rad z := extend_rad h.right v11 h31 (by decide) (by decide)
  have hl := lower h.right ha hv
  have hn : 11 ∣ n := by
    by_contra hne
    exact size_test h hl (h₂ hne) (by decide)
  have hr := times h ha (by decide : Nat.Prime 11) (by decide) hn h11
  have hu := Nat.le_of_dvd (rep_pos h.right.1) hr
  have hs := primorial_forced h.right ((by decide : 17*17 ≤ 30*11).trans hu)
  have ht := (Nat.mul_le_mul hu hs).trans_eq (split_n z)
  exact size_test h ht h₁ (by decide)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
lemma last_step (h : Compatible n z) : 2310 ≤ rep z := by
  have ha := two_ten h
  have h2 : 2 ∣ z := force_of h.right (by decide)
    ((by decide : 1 ∣ 210).trans ha) (by decide)
  have h3 : 3 ∣ z := force_of h.right (by decide)
    ((by decide : 2 ∣ 210).trans ha) (by decide)
  have h5 : 5 ∣ z := force_of h.right (by decide)
    ((by decide : 210 ∣ 210).trans ha) (by decide)
  have h7 : 7 ∣ z := force_of h.right (by decide)
    ((by decide : 6 ∣ 210).trans ha) (by decide)
  have h11 : 11 ∣ z := force_of h.right (by decide)
    ((by decide : 10 ∣ 210).trans ha) (by decide)
  have h13 : 13 ∣ z := force_of h.right (by decide)
    ((by decide : 210 ∣ 210).trans ha) (by decide)
  have h17 : 17 ∣ z := force_of h.right (by decide)
    ((by decide : 210 ∣ 210).trans ha) (by decide)
  have h31 : 31 ∣ z := force_of h.right (by decide)
    ((by decide : 30 ∣ 210).trans ha) (by decide)
  have h43 : 43 ∣ z := force_of h.right (by decide)
    ((by decide : 42 ∣ 210).trans ha) (by decide)
  have h53 : 53 ∣ z := force_of h.right (by decide)
    ((by decide : 105 ∣ 210).trans ha) (by decide)
  have h71 : 71 ∣ z := force_of h.right (by decide)
    ((by decide : 70 ∣ 210).trans ha) (by decide)
  have h211 : 211 ∣ z := force_of h.right (by decide)
    ((by decide : 210 ∣ 210).trans ha) (by decide)
  have v2 := rad_dvd h.right (by decide : Nat.Prime 2) h2
  have v3 : 6 ∣ rad z := extend_rad h.right v2 h3 (by decide) (by decide)
  have v5 : 30 ∣ rad z := extend_rad h.right v3 h5 (by decide) (by decide)
  have v7 : 210 ∣ rad z := extend_rad h.right v5 h7 (by decide) (by decide)
  have v11 : 2310 ∣ rad z := extend_rad h.right v7 h11 (by decide) (by decide)
  have v13 : 30030 ∣ rad z := extend_rad h.right v11 h13 (by decide) (by decide)
  have v17 : 510510 ∣ rad z := extend_rad h.right v13 h17 (by decide) (by decide)
  have v31 : 15825810 ∣ rad z := extend_rad h.right v17 h31 (by decide) (by decide)
  have v43 : 680509830 ∣ rad z := extend_rad h.right v31 h43 (by decide) (by decide)
  have v53 : 36067020990 ∣ rad z := extend_rad h.right v43 h53 (by decide) (by decide)
  have v71 : 2560758490290 ∣ rad z := extend_rad h.right v53 h71 (by decide) (by decide)
  have hv : 540320041451190 ∣ rad z := extend_rad h.right v71 h211 (by decide) (by decide)
  have hl := lower h.right ha hv
  have hc : 22 * primorial 22 ≤ n := le_of_not_gt fun hss =>
    size_test h hl hss.le (by decide)
  by_contra! hh
  have miss (p : ℕ) (hp : p.Prime) (hc : Nat.Coprime 210 p) (hb : 11 ≤ p)
      (hz : p ∣ z) : ¬p ∣ n := by
    intro hn
    have hu := Nat.le_of_dvd (rep_pos h.right.1) (times h ha hp hc hn hz)
    exact hh.not_ge ((Nat.mul_le_mul_left 210 hb).trans hu)
  exact three_misses h.left hc (miss 11 (by decide) (by decide) (by decide) h11)
    (miss 13 (by decide) (by decide) (by decide) h13)
    (miss 17 (by decide) (by decide) (by decide) h17)

theorem incompatible (n z : ℕ) : ¬Compatible n z :=
  fun h => (bounded_repeat h).not_ge (last_step h)

/-- The statement for strict future minima. -/
theorem no_sum_product (x y : ℕ) : ¬ (Record (x+y) ∧ Record (x*y)) :=
  fun h => incompatible _ _ (compatible_of_sum_product h.1 h.2)

/-- Positive n is the largest integer with totient at most m. -/
def IsLast (n m : ℕ) : Prop :=
  0 < n ∧ n.totient ≤ m ∧ ∀ t : ℕ, t.totient ≤ m → t ≤ n

theorem last_iff (n : ℕ) : (∃ m : ℕ, (∃ k : ℕ, 0 < k ∧ k.totient = m) ∧ IsLast n m) ↔
    Record n := by
  constructor
  · rintro ⟨m,_,hn,hl,hu⟩
    exact ⟨hn,fun t ht => hl.trans_lt (lt_of_not_ge fun he => ht.not_ge (hu t he))⟩
  · intro h
    exact ⟨n.totient,⟨n,h.1,rfl⟩,h.1,le_rfl,
      fun t ht => le_of_not_gt fun he => (h.2 _ he).not_ge ht⟩

/-- The image in the original question, with m ranging over positive-input totients. -/
def N₁ : Set ℕ := {n | ∃ m : ℕ, (∃ k : ℕ, 0 < k ∧ k.totient = m) ∧ IsLast n m}

theorem question_eight (x y : ℕ) : ¬ (x + y ∈ N₁ ∧ x * y ∈ N₁) :=
  fun h => no_sum_product x y ⟨(last_iff _).mp h.1,(last_iff _).mp h.2⟩

end SumProduct
