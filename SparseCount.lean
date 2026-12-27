module

public import RecordCodes
public import PrimeEntropy
public import ShortSieve
public import CountingBound

/-! # Counting strict future minima of Euler's totient

The proof also counts the larger set passing only one comparison.
It uses no input besides the preceding Lean files and Mathlib.
-/

@[expose] public section
noncomputable section
open Finset SmoothModulus SparseTotient RecordCodes
open scoped Classical

namespace SparseCount

theorem records_pos {X : ℕ} (hx : 2 ≤ X) : 0 < (records X).card := by
  have ht : Record 2 := by
    refine ⟨by decide, fun m hm => ?_⟩
    have hp := Nat.totient_pos.mpr (by omega : 0 < m)
    rw [Nat.totient_two]
    have h : m.totient ≠ 1 := fun h =>
      (by have := Nat.totient_eq_one_iff.mp h; omega)
    omega
  exact card_pos.mpr ⟨2,mem_filter.mpr ⟨mem_Icc.mpr ⟨by decide,hx⟩,ht⟩⟩

def rate (X : ℕ) : ℝ :=
  Real.sqrt (Real.log X / Real.log (Real.log X))

theorem masks_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℕ, 2 ≤ Y →
      Real.log ((masks Y).card : ℝ) ≤ C * Real.sqrt (Y / Real.log Y) := by
  obtain ⟨c,hc,hs⟩ := ShortSieve.prime_interval
  exact PrimeEntropy.count c hc hs

theorem log_candidates :
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 3 ≤ X →
      Real.log ((candidates X).card : ℝ) ≤ K * rate X := by
  obtain ⟨C,hC,hE⟩ := masks_bound
  obtain ⟨a,b,ha,hb,hcut⟩ := CountingBound.range
  obtain ⟨K,hK,hbound⟩ := CountingBound.bound ha hb hC
  refine ⟨2*K, by positivity, ?_⟩
  intro X hx
  have h₁ : 1 ≤ X := by omega
  let B := threshold X + 1
  have hB : 2 ≤ B := Nat.succ_le_succ (cutoff X h₁).1
  have hB' : (1:ℝ) ≤ B := by exact_mod_cast (by omega : 1 ≤ B)
  have ub : (B:ℝ) ≤ a * Real.log X + b := hcut X _ hx (primorial_le h₁)
  obtain ⟨t,ht,hu⟩ := candidate_bound h₁
  have ht' := mem_Icc.mp ht
  have ht2 : 2 ≤ t+1 := by omega
  have htB : t+1 ≤ B := Nat.succ_le_succ ht'.2
  have htU : (↑(t+1:ℕ):ℝ) ≤ a * Real.log X + b := le_trans (by exact_mod_cast htB) ub
  have hbp := hbound X hx B hB ub
  have htp := hbound X hx (t+1) ht2 htU
  have h₀ : 0 < (B:ℝ) := by linarith
  have h₂ : 0 < ((masks (t+1)).card:ℝ) := Nat.cast_pos.mpr (masks_pos _)
  calc
    _ ≤ Real.log (((B:ℝ)^8) * (masks (t+1)).card) :=
      Real.log_le_log (Nat.cast_pos.mpr (candidates_pos (by omega)))
        (by exact_mod_cast hu)
    _ = 8 * Real.log B + Real.log ((masks (t+1)).card:ℝ) := by
      rw [Real.log_mul (by positivity) h₂.ne', Real.log_pow]
      norm_num
    _ ≤ _ := by
      have h3 := Real.log_nonneg hB'
      have h4 := Real.log_nonneg (show (1:ℝ) ≤ ↑(t+1:ℕ) by exact_mod_cast (by omega : 1 ≤ t+1))
      have h5 : 0 ≤ C * Real.sqrt (B / Real.log B) := by positivity
      unfold rate
      linarith [hE (t+1) ht2]

/-- The simultaneous count, including the single-comparison superset. -/
theorem log_count :
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 3 ≤ X →
      Real.log ((records X).card : ℝ) ≤ Real.log ((candidates X).card : ℝ) ∧
      Real.log ((candidates X).card : ℝ) ≤
        K * Real.sqrt (Real.log X / Real.log (Real.log X)) := by
  obtain ⟨K,hK,h⟩ := log_candidates
  refine ⟨K,hK, fun X hx => ⟨?_,h X hx⟩⟩
  exact Real.log_le_log (Nat.cast_pos.mpr (records_pos (by omega)))
    (by exact_mod_cast records_le X)

/-- Standalone version. All sets and all quantifiers in the conclusion are explicit. -/
theorem sparsely_totient :
    ∃ K : ℝ, 0 < K ∧ ∀ X : ℕ, 3 ≤ X →
      Real.log ((((Icc 1 X).filter fun n => ∀ m : ℕ, n < m → n.totient < m.totient).card) : ℝ)
        ≤ K * Real.sqrt (Real.log X / Real.log (Real.log X)) := by
  obtain ⟨K,hK,h⟩ := log_count
  refine ⟨K,hK, fun X hx => ?_⟩
  have he : ((Icc 1 X).filter fun n => ∀ m : ℕ, n < m → n.totient < m.totient) =
      records X := by
    ext n
    simp only [records, mem_filter, mem_Icc, Record]
    exact ⟨fun h => ⟨h.1,h.1.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  rw [he]
  exact (h X hx).1.trans (h X hx).2

end SparseCount
