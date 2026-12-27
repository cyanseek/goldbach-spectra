module

public import RecordHistogram

/-!
# Local counts with exactly as many prime factors as the primorial

A single finite exponential sum over nearby primes bounds the logarithm
of the candidate count. No totient inequalities are required.
-/

@[expose] public section
noncomputable section
open Finset RecordMoments
open scoped Classical

namespace RecordWindow

def candidates (Y B : ℕ) : Finset ℕ :=
  (range (2 * primorial Y)).filter fun u =>
    primorial Y ≤ u ∧ u.primeFactors.card = Y.primesLE.card ∧
      Y * u ≤ (Y+B) * primorial Y

def neighbours (Y B : ℕ) : Finset ℕ :=
  (Icc (Y-B) (Y+B)).filter Nat.Prime

def weight (Y : ℕ) (T : ℝ) (p : ℕ) : ℝ :=
  Real.exp (-(|(offset Y p:ℝ)|/T))

variable {u Y B : ℕ}

lemma base_mem (Y B : ℕ) : primorial Y ∈ candidates Y B := by
  have h : 0 < primorial Y := primorial_pos _
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),le_rfl,
    by rw [primeFactors_primorial], Nat.mul_le_mul_right _ (by omega)⟩

lemma budget (hy : 0 < Y) (hu : u ∈ candidates Y B) :
    Squarefree u ∧ cost Y (changes Y u) ≤ (B:ℝ) := by
  obtain ⟨hu',hp,hc,hw⟩ := mem_filter.mp hu
  have hu₂ := mem_range.mp hu'
  have hn := (primorial_pos Y).trans_le hp
  have hp₀ : (0:ℝ) < primorial Y := Nat.cast_pos.mpr (primorial_pos _)
  have hy₀ : (0:ℝ) < Y := Nat.cast_pos.mpr hy
  have hrad : rad u ≤ u := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd _)
  have h := rad_cost hy hc
  have hn₀ : 0 ≤ cost Y (changes Y u)/Y := by unfold cost; positivity
  have hp' : primorial Y ≤ rad u := by
    exact_mod_cast (one_le_div hp₀).mp (show 1 ≤ (rad u:ℝ)/primorial Y by linarith)
  have he : u = rad u := Nat.eq_of_dvd_of_lt_two_mul hn.ne' (Nat.prod_primeFactors_dvd _)
    (hu₂.trans_le (Nat.mul_le_mul_left _ hp'))
  have h' : (rad u:ℝ)/primorial Y ≤ 1+(B:ℝ)/Y := by
    have ha : (Y:ℝ) * rad u ≤ ((Y:ℝ)+B) * primorial Y := by
      exact_mod_cast (Nat.mul_le_mul_left Y hrad).trans hw
    field_simp
    nlinarith
  refine ⟨he ▸ (show Squarefree (rad u) from Nat.squarefree_prod_primeFactors _),?_⟩
  exact (div_le_div_iff_of_pos_right hy₀).mp (by linarith)

lemma recover (hy : 0 < Y) (B : ℕ) :
    Set.InjOn (changes Y) ↑(candidates Y B) := by
  intro m hm n hn he
  rw [← Nat.prod_primeFactors_of_squarefree (budget hy hm).1,
    ← Nat.prod_primeFactors_of_squarefree (budget hy hn).1]
  have he' : m.primeFactors = n.primeFactors := by
    ext p
    have hit : p ∈ changes Y m ↔ p ∈ changes Y n := by rw [he]
    simp only [changes, mem_union, mem_sdiff] at hit
    tauto
  rw [he']

lemma cover (hy : 0 < Y) (B : ℕ) :
    (candidates Y B).image (changes Y) ⊆ (neighbours Y B).powerset := by
  intro s hs
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hs
  apply mem_powerset.mpr
  intro p hp
  refine mem_filter.mpr ⟨changed_span (budget hy hn).2 p hp,?_⟩
  rcases mem_union.mp hp with h | h
  · exact Nat.prime_of_mem_primeFactors (mem_sdiff.mp h).1
  · exact Nat.prime_of_mem_primesLE (mem_sdiff.mp h).1

/-- A local exponential bound for all candidates with the specified prime count. -/
theorem log_card (hy : 0 < Y) (B : ℕ) {T : ℝ} (ht : 0 < T) :
    Real.log ((candidates Y B).card:ℝ) ≤ (B:ℝ)/T + ∑ p ∈ neighbours Y B, weight Y T p := by
  have hpos : (0:ℝ) < (candidates Y B).card :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨_,base_mem Y B⟩)
  have hi : (candidates Y B).card = ((candidates Y B).image (changes Y)).card :=
    (card_image_of_injOn (recover hy B)).symm
  have hc (s : Finset ℕ) (hs : s ∈ (candidates Y B).image (changes Y)) :
      Real.exp (-(B:ℝ)/T) ≤ ∏ p ∈ s, weight Y T p := by
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hs
    unfold weight
    rw [← Real.exp_sum, sum_neg_distrib, ← sum_div, neg_div]
    exact Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right
      (budget hy hn).2 ht.le))
  have he : ((candidates Y B).card:ℝ) * Real.exp (-(B:ℝ)/T) ≤
      Real.exp (∑ p ∈ neighbours Y B, weight Y T p) := by
    calc
      _ = ∑ _s ∈ (candidates Y B).image (changes Y), Real.exp (-(B:ℝ)/T) := by
        rw [sum_const, nsmul_eq_mul, ← hi]
      _ ≤ ∑ s ∈ (candidates Y B).image (changes Y), ∏ p ∈ s, weight Y T p :=
        sum_le_sum hc
      _ ≤ ∑ s ∈ (neighbours Y B).powerset, ∏ p ∈ s, weight Y T p :=
        sum_le_sum_of_subset_of_nonneg (cover hy B)
          (fun _ _ _ => prod_nonneg fun _ _ => (Real.exp_pos _).le)
      _ ≤ _ := by
        rw [← prod_add_one, Real.exp_sum]
        exact prod_le_prod₀ (fun _ _ => add_nonneg (Real.exp_pos _).le zero_le_one)
          (fun _ _ => Real.add_one_le_exp _)
  have h := Real.log_le_log (mul_pos hpos (Real.exp_pos _)) he
  rw [Real.log_mul hpos.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp, neg_div] at h
  linarith

end RecordWindow
