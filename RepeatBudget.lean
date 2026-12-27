/-
Finite inequalities for the repeated-prime profiles.
For the record application the parameter R is n / rad(n).
-/
module
public import Mathlib

@[expose] public section
noncomputable section
open Finset Real

namespace RepeatBudget

/-- Exact multiplicity row in R. -/
def row (R e : ℕ) := R.primeFactors.filter (R.factorization · = e)

/-- Unnormalized contribution to log R of one whole row. -/
def mass (R e : ℕ) : ℝ := e * ∑ p ∈ row R e, log p

theorem row_prime {R e p : ℕ} (hp : p ∈ row R e) : p.Prime :=
  Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1

theorem row_nonneg (R e : ℕ) : 0 ≤ mass R e := by
  exact mul_nonneg (by positivity) (sum_nonneg fun p hp =>
    log_nonneg (by exact_mod_cast (row_prime hp).one_lt.le))

theorem full_log {R : ℕ} (hR : 0 < R) :
    (∑ p ∈ R.primeFactors, (R.factorization p : ℝ)*log p) = log R := by
  have hv : (R:ℝ) = ∏ p ∈ R.primeFactors, (p:ℝ)^(R.factorization p) := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hR.ne'
  conv_rhs => rw [hv]
  rw [log_prod]
  · simp only [Real.log_pow]
  intro p hp
  exact pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)

theorem finite_mass {R : ℕ} (hR : 0 < R) (E : Finset ℕ) :
    ∑ e ∈ E, mass R e ≤ log R := by
  rw [← full_log hR]
  simp only [mass, row, sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_le_sum fun p hp => ?_
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
  rw [sum_ite_eq]
  split
  · exact le_rfl
  exact mul_nonneg (by positivity) (log_nonneg hp1)

/-- Ordered distinct positive integers are at least 1, 2, ..., k. -/
theorem factorial_lower (C : Finset ℕ) (hC : ∀ p ∈ C, 0 < p) :
    C.card.factorial ≤ ∏ p ∈ C, p := by
  induction C using Finset.strongInductionOn with
  | _ C ih =>
    rcases C.eq_empty_or_nonempty with h | h
    · simp [h]
    let m := C.max' h
    have hm : m ∈ C := max'_mem C h
    have hc : C.card ≤ m := by
      have hh : C ⊆ Icc 1 m := fun p hp => mem_Icc.mpr ⟨hC p hp,le_max' C p hp⟩
      exact (card_le_card hh).trans (by simp)
    have he := ih (C.erase m) (erase_ssubset hm) (fun p hp => hC p (mem_erase.mp hp).2)
    calc
      _ = C.card * (C.erase m).card.factorial := by
        have hh := card_erase_add_one hm
        rw [← hh,Nat.factorial_succ]
      _ ≤ m * ∏ p ∈ C.erase m, p := Nat.mul_le_mul hc he
      _ = _ := mul_prod_erase C (fun p => p) hm

theorem sum_log_lower (C : Finset ℕ) (hC : ∀ p ∈ C, 0 < p) :
    (C.card:ℝ)*log C.card-C.card ≤ ∑ p ∈ C, log p := by
  have h := Real.le_sum_log_nat C.card
  rw [Real.sum_log_eq_log_factorial] at h
  apply h.trans
  rw [← log_prod (by exact fun p hp => Nat.cast_ne_zero.mpr (hC p hp).ne')]
  rw [← Nat.cast_prod]
  exact log_le_log (by positivity) (by exact_mod_cast factorial_lower C hC)

/-- One may keep any head of the row and charge the rest by its cardinality. -/
theorem head_and_count {R e : ℕ} {A : Finset ℕ} (hA : A ⊆ row R e) :
    let k := (row R e \ A).card
    (e:ℝ) * ((∑ p ∈ A, log p) + (k:ℝ)*log k-k) ≤ mass R e := by
  dsimp only [mass]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg e)
  have h := sum_log_lower (row R e \ A)
    (fun _ h => (row_prime (mem_sdiff.mp h).1).pos)
  rw [← sum_sdiff hA]
  linarith

/-- Joint finite budget, valid for every selection of rows and heads. -/
theorem budget {R : ℕ} (hR : 0 < R) (E : Finset ℕ) (A : ℕ → Finset ℕ)
    (hA : ∀ e ∈ E, A e ⊆ row R e) :
    (∑ e ∈ E, let k := (row R e \ A e).card
      (e:ℝ) * ((∑ p ∈ A e, log p) + (k:ℝ)*log k-k)) ≤ log R :=
  (sum_le_sum (fun e he => head_and_count (hA e he))).trans (finite_mass hR E)

open Filter Topology

variable {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ} {u : ℝ}

/-- Finite budgets pass to nonnegative coordinatewise limits. -/
theorem limit_budget (hpos : ∀ n i, 0 ≤ f n i)
    (hlim : ∀ i, Tendsto (fun n => f n i) atTop (𝓝 (g i)))
    {b : ℕ → ℝ} (hbound : ∀ n (E : Finset ℕ), ∑ i ∈ E, f n i ≤ b n)
    (hb : Tendsto b atTop (𝓝 u)) :
    Summable g ∧ ∑' i, g i ≤ u := by
  have hg : 0 ≤ g := fun i => ge_of_tendsto (hlim i) (Eventually.of_forall fun n => hpos n i)
  have h (E : Finset ℕ) : ∑ i ∈ E, g i ≤ u := by
    exact le_of_tendsto_of_tendsto
      (tendsto_finsetSum E (fun i _ => hlim i)) hb (Eventually.of_forall fun n => hbound n E)
  exact ⟨summable_of_sum_le hg h, Real.tsum_le_of_sum_le hg h⟩

/-- In particular this applies to any positive normalization of the row masses. -/
theorem row_limit {R : ℕ → ℕ} (hR : ∀ n, 0 < R n)
    {U : ℕ → ℝ} (hU : ∀ n, 0 < U n)
    (hlim : ∀ e, Tendsto (fun n => mass (R n) e / U n) atTop (𝓝 (g e)))
    (hb : Tendsto (fun n => log (R n) / U n) atTop (𝓝 u)) :
    Summable g ∧ ∑' e, g e ≤ u := by
  refine limit_budget (f := fun n e => mass (R n) e / U n)
    (fun n e => div_nonneg (row_nonneg _ _) (hU n).le) hlim ?_ hb
  intro n E
  rw [← sum_div]
  exact div_le_div_of_nonneg_right (finite_mass (hR n) E) (hU n).le

/-- The limiting l1 distance is exactly the mass missed by fixed coordinates. -/
theorem l1_defect (hpos : ∀ n i, 0 ≤ f n i) (hf : ∀ n, Summable (f n))
    (hlim : ∀ i, Tendsto (fun n => f n i) atTop (𝓝 (g i)))
    (hb : Tendsto (fun n => ∑' i, f n i) atTop (𝓝 u)) :
    Tendsto (fun n => ∑' i, |f n i - g i|) atTop (𝓝 (u - ∑' i, g i)) := by
  have hg : Summable g := (limit_budget hpos hlim
    (fun n E => (hf n).sum_le_tsum E (fun i _ => hpos n i)) hb).1
  have hg0 (i : ℕ) : 0 ≤ g i := ge_of_tendsto (hlim i)
    (Eventually.of_forall fun n => hpos n i)
  let v := fun n i => min (f n i) (g i)
  have hv0 (n i : ℕ) : 0 ≤ v n i := le_min (hpos n i) (hg0 i)
  have hv (n : ℕ) : Summable (v n) :=
    Summable.of_nonneg_of_le (hv0 n) (fun i => min_le_right _ _) hg
  have hconv : Tendsto (fun n => ∑' i, v n i) atTop (𝓝 (∑' i, g i)) := by
    refine tendsto_tsum_of_dominated_convergence (f := v) hg ?_ ?_
    · intro i
      simpa only [v,min_self] using (hlim i).min (tendsto_const_nhds (x := g i))
    exact Eventually.of_forall fun n i => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hv0 n i)]
      exact min_le_right _ _
  have he (n : ℕ) : (∑' i, |f n i - g i|) =
      ((∑' i, f n i)+(∑' i, g i))-((∑' i, v n i)+(∑' i, v n i)) := by
    rw [← (hf n).tsum_add hg, ← (hv n).tsum_add (hv n),
      ← ((hf n).add hg).tsum_sub ((hv n).add (hv n))]
    refine tsum_congr fun i => ?_
    change |f n i - g i| = f n i + g i - (min (f n i) (g i) + min (f n i) (g i))
    rcases le_total (f n i) (g i) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring
  simp_rw [he]
  have hc := (hb.add (tendsto_const_nhds (x := ∑' i, g i))).sub (hconv.add hconv)
  rwa [show u+(∑' i,g i)-((∑' i,g i)+(∑' i,g i)) = u-(∑' i,g i) by ring] at hc

theorem tangent_lower (k : ℕ) {z : ℝ} (hz : 0 < z) :
    k*log z-z ≤ k*log k-k := by
  rcases Nat.eq_zero_or_pos k with h | h
  · subst k
    simp [hz.le]
  have hk : (0:ℝ) < k := by exact_mod_cast h
  have hl := log_le_sub_one_of_pos (div_pos hz hk)
  rw [log_div hz.ne' hk.ne'] at hl
  have hm := mul_le_mul_of_nonneg_left hl hk.le
  rw [mul_sub (k:ℝ) (z/k), mul_div_cancel₀ z hk.ne', mul_one] at hm
  linarith

def headMass (e : ℕ) (A : Finset ℕ) : ℝ := e * ∑ p ∈ A, log p

theorem normalized_lower {R e : ℕ} {A : Finset ℕ} (hA : A ⊆ row R e)
    {U : ℝ} (hU : 1 < U) :
    headMass e A / U + e * ((((row R e).card:ℝ) * (log U / U) -
      (A.card:ℝ)*(log U / U)) * (1-2*(log (log U)/log U)) - (log U)⁻¹^2)
    ≤ mass R e / U := by
  have hu : 0 < U := by linarith
  have hv := log_pos hU
  have ht := tangent_lower (row R e \ A).card (div_pos hu (pow_pos hv 2))
  rw [log_div hu.ne' (pow_pos hv 2).ne',log_pow] at ht
  push_cast at ht
  have hh := head_and_count hA
  dsimp only at hh
  have hs := card_sdiff_add_card_eq_card hA
  have hs' : ((row R e).card:ℝ) = ((row R e \ A).card:ℝ) + A.card := by exact_mod_cast hs.symm
  rw [hs']
  calc
    _ = (e:ℝ) * ((∑ p ∈ A,log p) +
        (((row R e\A).card:ℝ)*(log U-2*log (log U))-U/(log U)^2))/U := by
      unfold headMass
      field_simp
      ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hu.le
      linarith only [hh,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) e)]

theorem head_limit {R : ℕ → ℕ} {U : ℕ → ℝ} {e J : ℕ} {m c a : ℝ}
    {A : ℕ → Finset ℕ} (hA : ∀ n, A n ⊆ row (R n) e) (hJ : ∀ n, (A n).card ≤ J)
    (hU : Tendsto U atTop atTop)
    (hm : Tendsto (fun n => mass (R n) e / U n) atTop (𝓝 m))
    (hc : Tendsto (fun n => ((row (R n) e).card:ℝ)*(log (U n) / U n)) atTop (𝓝 c))
    (ha : Tendsto (fun n => headMass e (A n) / U n) atTop (𝓝 a)) :
    a + e*c ≤ m := by
  have hu := hU.eventually (eventually_gt_atTop 1)
  have hv := Real.tendsto_log_atTop.comp hU
  have hl : Tendsto (fun n => log (U n)/U n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hU
  have hl' : Tendsto (fun n => log (log (U n))/log (U n)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hv
  have hne : Tendsto (fun n => (A n).card * (log (U n)/U n)) atTop (𝓝 0) := by
    have hhi := (tendsto_const_nhds (x := (J:ℝ))).mul hl
    rw [mul_zero] at hhi
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [hu] with n hn
      exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (log_nonneg hn.le) (by linarith))
    filter_upwards [hu] with n hn
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hJ n)
      (div_nonneg (log_nonneg hn.le) (by linarith))
  have hfac := (tendsto_const_nhds (x := (1:ℝ))).sub
    ((tendsto_const_nhds (x := (2:ℝ))).mul hl')
  have htail := ((hc.sub hne).mul hfac).sub (hv.inv_tendsto_atTop.pow 2)
  have hh := ha.add ((tendsto_const_nhds (x := (e:ℝ))).mul htail)
  have hh' := le_of_tendsto_of_tendsto hh hm (hu.mono fun n hn => normalized_lower (hA n) hn)
  simpa using hh'

theorem row_limit_with_count {R : ℕ → ℕ} {U : ℕ → ℝ} {e : ℕ} {m c : ℝ}
    (hU : Tendsto U atTop atTop)
    (hm : Tendsto (fun n => mass (R n) e / U n) atTop (𝓝 m))
    (hc : Tendsto (fun n => ((row (R n) e).card:ℝ)*(log (U n) / U n)) atTop (𝓝 c))
    (hg : ∀ j, 0 ≤ g j)
    (heads : ∀ J : ℕ, ∃ A : ℕ → Finset ℕ, (∀ n, A n ⊆ row (R n) e) ∧
      (∀ n, (A n).card ≤ J) ∧
      Tendsto (fun n => headMass e (A n)/U n) atTop (𝓝 (∑ j ∈ range J, g j))) :
    Summable g ∧ (∑' j, g j) + e*c ≤ m := by
  have hh (J : ℕ) : (∑ j ∈ range J, g j) ≤ m-e*c := by
    obtain ⟨A,hA,hJ,ha⟩ := heads J
    exact le_sub_iff_add_le.mpr (head_limit hA hJ hU hm hc ha)
  exact ⟨summable_of_sum_range_le hg hh, le_sub_iff_add_le.mp
    (Real.tsum_le_of_sum_range_le hg hh)⟩

end RepeatBudget
