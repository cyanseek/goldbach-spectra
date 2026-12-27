module

public import PrimeBoundary

/-!
# A square test fails for three holes

The arithmetic uses the omitted factors only. Neither primorial is
expanded, and the equal-totient witness is the other quotient.
-/

@[expose] public section
noncomputable section
open Finset RecordMoments
open scoped Classical

namespace ThreeGaps

variable {Y : ℕ} {A B : Finset ℕ}

def dropSet (Y : ℕ) (A : Finset ℕ) : ℕ := primorial Y / ∏ p ∈ A, p

lemma ratios (ha : A ⊆ Y.primesLE) :
    0 < dropSet Y A ∧
    (∏ p ∈ A, p) * dropSet Y A = primorial Y ∧
    (∏ p ∈ A, (p-1)) * (dropSet Y A).totient = (primorial Y).totient := by
  let T := Y.primesLE \ A
  have ht : ∀ p ∈ T, Nat.Prime p :=
    fun p hp => Nat.prime_of_mem_primesLE (mem_sdiff.mp hp).1
  have hp : 0 < ∏ p ∈ A, p := prod_pos fun p h => (Nat.prime_of_mem_primesLE (ha h)).pos
  have hf (f : ℕ → ℕ) :
      (∏ p ∈ A, f p) * (∏ p ∈ T, f p) = ∏ p ∈ Y.primesLE, f p := by
    rw [mul_comm]
    exact prod_sdiff ha
  have hi : (∏ p ∈ A, p) * (∏ p ∈ T, p) = primorial Y := by
    rw [primorial_eq_prod_primesLE]
    exact hf id
  have he : dropSet Y A = ∏ p ∈ T, p := by
    rw [dropSet, ← hi, Nat.mul_div_cancel_left _ hp]
  have hT : (dropSet Y A).primeFactors = T := by rw [he]; exact Nat.primeFactors_prod ht
  have hs : Squarefree (dropSet Y A) := by
    have h := Nat.squarefree_prod_primeFactors (dropSet Y A)
    rw [hT] at h
    rw [he]
    exact h
  refine ⟨Nat.pos_of_ne_zero hs.ne_zero, by rw [he, hi], ?_⟩
  rw [← squarefree_totient hs,hT,← reduced_primorial, reduced,primeFactors_primorial]
  exact hf fun p => p-1

lemma collision (ha : A ⊆ Y.primesLE) (hb : B ⊆ Y.primesLE)
    (h : (∏ p ∈ B, p) < ∏ p ∈ A, p)
    (he : (∏ p ∈ A, (p-1)) = ∏ p ∈ B, (p-1)) :
    dropSet Y A < dropSet Y B ∧
    (dropSet Y A).totient = (dropSet Y B).totient ∧
    ¬ isRecord (dropSet Y A) := by
  obtain ⟨ha₀,ha₁,ha₂⟩ := ratios ha
  obtain ⟨_,hb₁,hb₂⟩ := ratios hb
  have hl : dropSet Y A < dropSet Y B := by
    have hlt := Nat.mul_lt_mul_of_pos_right h ha₀
    rw [ha₁, ← hb₁] at hlt
    exact Nat.lt_of_mul_lt_mul_left hlt
  have ht : (dropSet Y A).totient = (dropSet Y B).totient := by
    have hp : 0 < ∏ p ∈ B, (p-1) :=
      prod_pos fun p h => Nat.sub_pos_of_lt (Nat.prime_of_mem_primesLE (hb h)).one_lt
    rw [he] at ha₂
    exact Nat.eq_of_mul_eq_mul_left hp (ha₂.trans hb₂.symm)
  exact ⟨hl,ht,fun hr => (ne_of_lt (hr.2 _ hl)) ht⟩

def first : Finset ℕ := {826849,826729,826151}
def second : Finset ℕ := {826957,826561,826211}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
lemma six_primes :
    first ⊆ (826957:ℕ).primesLE ∧ second ⊆ (826957:ℕ).primesLE := by
  constructor
  · intro p h
    simp only [first,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl <;> rw [Nat.mem_primesLE] <;> norm_num
  · intro p h
    simp only [second,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl <;> rw [Nat.mem_primesLE] <;> norm_num

theorem counterexample :
    dropSet 826957 first < dropSet 826957 second ∧
    (dropSet 826957 first).totient = (dropSet 826957 second).totient ∧
    ¬ isRecord (dropSet 826957 first) := by
  apply collision six_primes.1 six_primes.2
  · norm_num [first,second]
  · norm_num [first,second]

def top : Finset ℕ := (Icc 826927 826957).filter Nat.Prime

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
lemma top_eq : top = {826927,826939,826957} := by
  ext x
  simp only [top,mem_filter,mem_Icc,mem_insert,mem_singleton]
  by_cases h : 826927 ≤ x ∧ x ≤ 826957
  · obtain ⟨h₁,h₂⟩ := h
    interval_cases x <;> norm_num
  · simp only [h,false_and,false_iff]
    omega

theorem square_test_fails :
    first.card = 3 ∧ top.card = 3 ∧ first ⊆ (826957:ℕ).primesLE ∧
    (let D := (∑ p ∈ top, p) - ∑ p ∈ first, p
     D = 1094 ∧ D^2 < 2*(826927-1-D)) ∧
    ¬ isRecord (dropSet 826957 first) := by
  refine ⟨?_,?_,six_primes.1,?_,counterexample.2.2⟩
  · norm_num [first]
  · rw [top_eq]; norm_num
  · rw [top_eq]; norm_num [first]

end ThreeGaps
