/-
A prime square cannot be a sparsely Schemmel totient number.
Conjecture 1 in INTEGERS 15 (2015), A18, Conjecture 3.1 in arXiv:1412.3080.
-/
module
public import Defant
public import DefantPrime

@[expose] public section
open Finset

namespace Defant

variable {r p n : ℕ}

/-- Defant's first conjecture, for every positive order and every prime. -/
theorem no_prime_square (hr : 0 < r) (hp : p.Prime) : ¬ F r (p^2) :=
  square_of_shortPrime prime_interval hr hp

theorem S_nonneg (r n : ℕ) : 0 ≤ S r n := by
  unfold S
  exact mul_nonneg (by positivity) (prod_nonneg fun _ _ => by positivity)

theorem S_repeat (r : ℕ) (hp : p.Prime) (hn : 0 < n) (hd : p ∣ n) :
    S r (p*n) = p*S r n := by
  have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hd,hn.ne'⟩
  rw [S, S, Nat.primeFactors_mul hp.ne_zero hn.ne', hp.primeFactors, singleton_union,
    insert_eq_of_mem hmem, Nat.cast_mul, mul_assoc]

theorem S_new (r : ℕ) (hp : p.Prime) (hn : 0 < n) (hd : ¬ p ∣ n) :
    S r (p*n) = (p-r : ℕ)*S r n := by
  have hmem : p ∉ n.primeFactors := fun h => hd (Nat.mem_primeFactors.mp h).2.1
  have hp0 : (p:ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [S, S, Nat.primeFactors_mul hp.ne_zero hn.ne', hp.primeFactors, singleton_union,
    prod_insert hmem, Nat.cast_mul]
  field_simp

theorem S_mul_le (r m : ℕ) (hn : 0 < n) : S r (m*n) ≤ m*S r n := by
  by_cases hm : m = 0
  · subst m
    simp [S]
  rw [S,S,Nat.primeFactors_mul hm hn.ne', Nat.cast_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
  rw [← sdiff_union_self_eq_union, prod_union sdiff_disjoint]
  refine mul_le_of_le_one_left (prod_nonneg fun _ _ => by positivity) ?_
  refine prod_le_one₀ (fun _ _ => by positivity) fun p h => ?_
  have hp := Nat.prime_of_mem_primeFactors (mem_sdiff.mp h).1
  exact (div_le_one (show (0:ℚ) < p by exact_mod_cast hp.pos)).mpr
    (by exact_mod_cast Nat.sub_le p r)

/-- Removing a repeated prime preserves the strict record property. -/
theorem descend_repeat (hp : p.Prime) (hn : 0 < n) (hd : p ∣ n)
    (hf : F r (p*n)) : F r n := by
  have hbp := B.prime hp (hf.1.2 p hp (dvd_mul_right p n))
  refine ⟨⟨hn,fun q hq hqn => hf.1.2 q hq (dvd_mul_of_dvd_right hqn p)⟩, ?_⟩
  intro m hnm hm
  have h := hf.2 (p*m) (Nat.mul_lt_mul_of_pos_left hnm hp.pos) (hbp.mul hm)
  rw [S_repeat r hp hn hd] at h
  exact lt_of_mul_lt_mul_left (h.trans_le (S_mul_le r p hm.1)) (by positivity)

/-- Consequently no proper prime power can be a record. -/
theorem no_proper_prime_power (hr : 0 < r) (hp : p.Prime) {a : ℕ} (ha : 2 ≤ a) :
    ¬ F r (p^a) := by
  induction a, ha using Nat.le_induction with
  | base => exact no_prime_square hr hp
  | succ a ha ih =>
    rw [pow_succ']
    exact fun hf => ih (descend_repeat hp (pow_pos hp.pos _) (dvd_pow_self p (by omega)) hf)

end Defant
