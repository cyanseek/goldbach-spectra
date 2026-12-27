module

public import Mathlib

/-!
# Decoding primes from one real evaluation per Dirichlet character

For every character modulo q, take the principal logarithm of its L-function
at 2. Orthogonality and a telescoping tail bound separate prime powers from
primes. The same q may be used for many targets N.
-/
@[expose] public section

open Finset ArithmeticFunction
open scoped ComplexConjugate

noncomputable section
namespace OneSample

def mass (n : ℕ) : ℝ := Λ n / Real.log n

def atom (n : ℕ) : ℝ := mass n / (n : ℝ)^2

theorem mass_nonneg (n : ℕ) : 0 ≤ mass n :=
  div_nonneg vonMangoldt_nonneg (Real.log_natCast_nonneg n)

theorem mass_bound (n : ℕ) : mass n ≤ 1 := by
  by_cases h : 0 < Real.log (n : ℝ)
  · exact (div_le_iff₀ h).mpr (by rw [one_mul]; exact vonMangoldt_le_log)
  · have hz := le_antisymm (le_of_not_gt h) (Real.log_natCast_nonneg n)
    simp [mass, hz]

theorem mass_prime {n : ℕ} (h : n.Prime) : mass n = 1 := by
  rw [mass, vonMangoldt_apply_prime h, div_self h.log_ne_zero]

theorem mass_nonprime {n : ℕ} (h : ¬n.Prime) : mass n ≤ 1/2 := by
  by_cases hv : IsPrimePow n
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hv
    have hk2 : 2 ≤ k := by
      have hk1 : k ≠ 1 := by rintro rfl; exact h (by simpa using hp)
      omega
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    rw [mass, vonMangoldt_apply_pow hk.ne', vonMangoldt_apply_prime hp,
      Nat.cast_pow, Real.log_pow, mul_comm, ← div_div, div_self hp.log_ne_zero]
    exact one_div_le_one_div_of_le (by norm_num) hk'
  · rw [mass, vonMangoldt_eq_zero_iff.mpr hv]
    norm_num

theorem atom_nonneg (n : ℕ) : 0 ≤ atom n :=
  div_nonneg (mass_nonneg n) (sq_nonneg _)

theorem atom_bound (n : ℕ) : atom n ≤ 1 / (n : ℝ)^2 :=
  div_le_div_of_nonneg_right (mass_bound n) (sq_nonneg _)

theorem atom_summable : Summable atom :=
  Summable.of_nonneg_of_le atom_nonneg atom_bound hasSum_zeta_two.summable

variable {q a : ℕ}

theorem term_bound (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖(atom n : ℂ) * χ (n : ZMod q)‖ ≤ atom n := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (atom_nonneg n)]
  exact mul_le_of_le_one_right (atom_nonneg n) (χ.norm_le_one _)

theorem term_summable (χ : DirichletCharacter ℂ q) :
    Summable fun n : ℕ => (atom n : ℂ) * χ (n : ZMod q) :=
  Summable.of_norm_bounded atom_summable (term_bound χ)

/-- The principal branch is forced by an absolute norm bound below π. -/
theorem log_sample [NeZero q] (χ : DirichletCharacter ℂ q) :
    Complex.log (χ.LFunction 2) = ∑' n : ℕ, (atom n : ℂ) * χ (n : ZMod q) := by
  have hs : 1 < (2 : ℂ).re := by norm_num
  have hb : ‖∑' n : ℕ, (atom n : ℂ) * χ (n : ZMod q)‖ < Real.pi := by
    calc
      _ ≤ ∑' n : ℕ, ‖(atom n : ℂ) * χ (n : ZMod q)‖ :=
        norm_tsum_le_tsum_norm (term_summable χ).norm
      _ ≤ ∑' n : ℕ, 1 / (n : ℝ)^2 :=
        (term_summable χ).norm.tsum_le_tsum
          (fun n => (term_bound χ n).trans (atom_bound n)) hasSum_zeta_two.summable
      _ < Real.pi := by
        rw [hasSum_zeta_two.tsum_eq]
        nlinarith [Real.pi_gt_three, Real.pi_lt_d2]
  have hi := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt hb)
  rw [χ.LFunction_eq_LSeries hs, ← χ.LSeries_eulerProduct_exp_log hs,
    χ.eulerProduct_log_eq_LSeries hs, LSeries_def₀ (by simp)]
  have ht (n : ℕ) :
      χ (n : ZMod q) * (Λ n : ℂ) / (Real.log n : ℂ) / (n : ℂ) ^ (2 : ℂ) =
        (atom n : ℂ) * χ (n : ZMod q) := by
    simp only [atom, mass, Complex.cpow_two, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_natCast]
    simp only [div_eq_mul_inv]
    ring
  simp_rw [ht]
  exact Complex.log_exp hi.1 hi.2.le

/-- Unnormalized Fourier inversion on the unit class a. -/
def traceAt (q : ℕ) [NeZero q] (U : DirichletCharacter ℂ q → ℂ) (a : ℕ) : ℂ :=
  ∑ χ : DirichletCharacter ℂ q, χ ((a : ZMod q)⁻¹) * U χ

def query (q : ℕ) [NeZero q] (U : DirichletCharacter ℂ q → ℂ) (a : ℕ) : ℝ :=
  (a : ℝ)^2 * (traceAt q U a).re / q.totient

def exactData (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ :=
  Complex.log (χ.LFunction 2)

theorem progression_injective (a : ℕ) [NeZero q] :
    Function.Injective (fun j : ℕ => a + q*j) := by
  intro i j h
  exact Nat.eq_of_mul_eq_mul_left (NeZero.pos q) (Nat.add_left_cancel h)

theorem trace_eq [NeZero q] (ha : a < q) (hu : a.Coprime q) :
    traceAt q (exactData q) a =
      ((∑' j : ℕ, atom (a+q*j) : ℝ) : ℂ) * (q.totient : ℂ) := by
  let F (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
    χ ((a : ZMod q)⁻¹) * ((atom n : ℂ) * χ n)
  have hf (χ : DirichletCharacter ℂ q) (_ : χ ∈ univ) : Summable (F χ) :=
    (term_summable χ).mul_left _
  let G (n : ℕ) : ℂ := if a = n % q then (atom n : ℂ) * (q.totient : ℂ) else 0
  have hg : Function.support G ⊆ Set.range (fun j : ℕ => a + q*j) := by
    intro n hn
    have he : a = n % q := by
      by_contra h
      exact hn (by simp [G, h])
    exact ⟨n/q, by dsimp; rw [he, Nat.mod_add_div]⟩
  have hau := (ZMod.isUnit_iff_coprime a q).mpr hu
  calc
    _ = ∑ χ : DirichletCharacter ℂ q, ∑' n : ℕ, F χ n := by
      refine sum_congr rfl fun χ _ => ?_
      rw [exactData, log_sample, ← tsum_mul_left]
    _ = ∑' n : ℕ, ∑ χ : DirichletCharacter ℂ q, F χ n :=
      (Summable.tsum_finsetSum hf).symm
    _ = ∑' n : ℕ, G n := by
      refine tsum_congr fun n => ?_
      have he (χ : DirichletCharacter ℂ q) :
          F χ n = (atom n : ℂ) * (χ ((a : ZMod q)⁻¹) * χ n) := by
        unfold F; ring
      simp_rw [he]
      rw [← mul_sum, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hau]
      simp only [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt ha, G, mul_ite, mul_zero]
    _ = _ := by
      rw [← (progression_injective (q:=q) a).tsum_eq hg, Complex.ofReal_tsum, ← tsum_mul_right]
      refine tsum_congr fun j => ?_
      simp [G, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

theorem query_eq [NeZero q] (ha : a < q) (hu : a.Coprime q) :
    query q (exactData q) a = (a : ℝ)^2 * ∑' j : ℕ, atom (a+q*j) := by
  have hp : (q.totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  rw [query, trace_eq ha hu]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
  field_simp

/-- For a ≤ q/2, the kth later term lies under a telescoping majorant. -/
theorem later_term (ha : 0 < a) (hq : 2*a ≤ q) (k : ℕ) :
    (a : ℝ)^2 * atom (a+q*(k+1)) ≤
      1/(4*((k : ℝ)+1)) - 1/(4*((k : ℝ)+2)) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hq' : 2*(a : ℝ) ≤ q := by exact_mod_cast hq
  have hk : (0 : ℝ) ≤ k := by positivity
  calc
    _ ≤ (a : ℝ)^2 * (1 / ((a : ℝ)+q*(k+1))^2) := by
      have h := atom_bound (a+q*(k+1))
      push_cast at h
      exact mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ (a : ℝ)^2 * (1 / ((a : ℝ)+2*a*(k+1))^2) := by gcongr
    _ = 1 / (2*(k : ℝ) + 3)^2 := by
      rw [show (a : ℝ)+2*a*(k+1) = a*(2*k+3) by ring]
      field_simp
    _ ≤ _ := by field_simp; nlinarith

theorem alias_bound [NeZero q] (ha : 0 < a) (hq : 2*a ≤ q) (hu : a.Coprime q) :
    mass a ≤ query q (exactData q) a ∧ query q (exactData q) a ≤ mass a + 1/4 := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hs : Summable (fun j : ℕ => atom (a + q*j)) :=
    atom_summable.comp_injective (progression_injective a)
  have ht : Summable (fun k : ℕ => (a : ℝ)^2 * atom (a+q*(k+1))) :=
    (hs.comp_injective Nat.succ_injective).mul_left _
  have h0 : 0 ≤ ∑' k : ℕ, (a : ℝ)^2 * atom (a+q*(k+1)) :=
    tsum_nonneg fun k => mul_nonneg (sq_nonneg _) (atom_nonneg _)
  have h1 : ∑' k : ℕ, (a : ℝ)^2 * atom (a+q*(k+1)) ≤ 1/4 := by
    refine le_of_tendsto ht.hasSum.tendsto_sum_nat (Filter.Eventually.of_forall fun d => ?_)
    let f (k : ℕ) : ℝ := 1 / (4*((k : ℝ)+1))
    calc
      _ ≤ ∑ k ∈ range d, (f k - f (k+1)) := by
        refine sum_le_sum fun k _ => ?_
        simpa only [f, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
          later_term ha hq k
      _ = f 0 - f d := Finset.sum_range_sub' f d
      _ ≤ 1/4 := by
        have h : 0 ≤ f d := by unfold f; positivity
        exact (sub_le_self _ h).trans_eq (by norm_num [f])
  have head : (a : ℝ)^2 * atom a = mass a := by unfold atom; field_simp
  rw [query_eq (by omega) hu, hs.tsum_eq_zero_add, mul_add, mul_zero, add_zero, head,
    ← tsum_mul_left]
  exact ⟨le_add_of_nonneg_right h0, add_le_add_right h1 _⟩

variable [NeZero q]

/-- A total error budget over the characters. Errors can be unequal. -/
def Budget (q : ℕ) [NeZero q] (U : DirichletCharacter ℂ q → ℂ) : Prop :=
  4 * (q : ℝ)^2 * (∑ χ : DirichletCharacter ℂ q, ‖U χ - exactData q χ‖) ≤ (q.totient : ℝ)

theorem budget_of_uniform {U : DirichletCharacter ℂ q → ℂ}
    (h : ∀ χ, ‖U χ - exactData q χ‖ ≤ 1/(4*(q : ℝ)^2)) : Budget q U := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  unfold Budget
  calc
    _ ≤ 4 * (q : ℝ)^2 * (∑ _χ : DirichletCharacter ℂ q, 1/(4*(q : ℝ)^2)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun χ _ => h χ) (by positivity)
    _ = _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
      field_simp

theorem stability {U : DirichletCharacter ℂ q → ℂ}
    (h : Budget q U) (hq : 2*a ≤ q) :
    |query q U a - query q (exactData q) a| ≤ 1/16 := by
  have hp : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have hq' : (2 : ℝ)*a ≤ q := by exact_mod_cast hq
  have hv : ‖traceAt q U a - traceAt q (exactData q) a‖ ≤
      ∑ χ : DirichletCharacter ℂ q, ‖U χ - exactData q χ‖ := by
    rw [traceAt, traceAt, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans (sum_le_sum fun χ _ => ?_)
    rw [← mul_sub, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
  rw [query, query, ← sub_div, ← mul_sub, ← Complex.sub_re, abs_div,
    abs_of_pos hp, div_le_iff₀ hp, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have h1 : 16 * (a : ℝ)^2 ≤ 4 * (q : ℝ)^2 := by
    nlinarith [pow_le_pow_left₀ (by positivity) hq' 2]
  have h2 := mul_le_mul_of_nonneg_right h1 (abs_nonneg
    ((traceAt q U a - traceAt q (exactData q) a).re))
  have h3 := mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hv)
    (show 0 ≤ 4 * (q : ℝ)^2 by positivity)
  unfold Budget at h
  linarith

/-- A single noisy logarithm per character decides all units up to q/2. -/
theorem prime_iff {U : DirichletCharacter ℂ q → ℂ} (h : Budget q U)
    (ha : 0 < a) (hq : 2*a ≤ q) (hu : a.Coprime q) :
    7/8 < query q U a ↔ a.Prime := by
  have ht := alias_bound ha hq hu
  have hs := abs_le.mp (stability h hq)
  constructor
  · intro hpos
    by_contra hnp
    linarith [mass_nonprime hnp]
  · intro hp
    linarith [mass_prime hp]

def detected (q : ℕ) [NeZero q] (U : DirichletCharacter ℂ q → ℂ) (a : ℕ) : Prop :=
  a = 2 ∨ (0 < a ∧ a.Coprime q ∧ 7/8 < query q U a)

theorem detected_iff {U : DirichletCharacter ℂ q → ℂ} (h : Budget q U)
    (hq : 2*a ≤ q) (hp2 : ∃ e : ℕ, q = 2^e) : detected q U a ↔ a.Prime := by
  constructor
  · rintro (rfl | ⟨ha, hu, he⟩)
    · exact Nat.prime_two
    · exact (prime_iff h ha hq hu).mp he
  · intro hp
    by_cases he : a = 2
    · exact Or.inl he
    · have hu : a.Coprime q := by
        obtain ⟨e, hpow⟩ := hp2
        rw [hpow]
        exact (hp.coprime_iff_not_dvd.mpr fun hd =>
          he ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp hd).symm).pow_right e
      exact Or.inr ⟨hp.pos, hu, (prime_iff h hp.pos hq hu).mpr hp⟩

def decoded (q : ℕ) [NeZero q] (U : DirichletCharacter ℂ q → ℂ) (N : ℕ) : Finset ℕ := by
  classical
  exact (range (N+1)).filter fun p => detected q U p ∧ detected q U (N-p)

/-- With one power-of-two modulus and one noisy logarithm per character, the
same data recover every ordered prime-pair set up to q/2, including the diagonal. -/
theorem recover_all {U : DirichletCharacter ℂ q → ℂ} (h : Budget q U)
    (hp2 : ∃ e : ℕ, q = 2^e) (N : ℕ) (hN : 2*N ≤ q) :
    decoded q U N = (range (N+1)).filter fun p => p.Prime ∧ (N-p).Prime := by
  classical
  ext p
  simp only [decoded, mem_filter, mem_range]
  by_cases hl : p < N+1
  · rw [detected_iff h (by omega : 2*p ≤ q) hp2,
      detected_iff h (by omega : 2*(N-p) ≤ q) hp2]
  · simp [hl]

theorem recover_exact (hp2 : ∃ e : ℕ, q = 2^e) (N : ℕ) (hN : 2*N ≤ q) :
    decoded q (exactData q) N = (range (N+1)).filter fun p => p.Prime ∧ (N-p).Prime :=
  recover_all (budget_of_uniform (by intro χ; simp)) hp2 N hN

end OneSample
