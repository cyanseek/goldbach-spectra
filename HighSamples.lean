module

public import OneSample

/-!
# Trading characters for precision by increasing the integer sample

Write d + 1 for the integer argument of L. Subtract the contributions of
already decoded primes in each residue class before deciding its next member.
-/

@[expose] public section

open Finset ArithmeticFunction OneSample
noncomputable section

namespace HighSamples
variable {d q a X : ℕ}

def term (d n : ℕ) : ℝ := mass n / (n : ℝ)^(d+1)

theorem term_nonneg (d n : ℕ) : 0 ≤ term d n :=
  div_nonneg (mass_nonneg n) (by positivity)

theorem term_bound (hd : 0 < d) (n : ℕ) : term d n ≤ 1/(n : ℝ)^2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [term]
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  unfold term
  refine (div_le_div_of_nonneg_right (mass_bound n) (by positivity : 0 ≤ (n : ℝ)^(d+1))).trans ?_
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hn1 (by omega))

theorem summable_term (hd : 0 < d) : Summable (term d) :=
  Summable.of_nonneg_of_le (term_nonneg d) (term_bound hd) hasSum_zeta_two.summable

theorem summable_twist (hd : 0 < d) (χ : DirichletCharacter ℂ q) :
    Summable fun n : ℕ => (term d n : ℂ) * χ (n : ZMod q) := by
  refine Summable.of_norm_bounded (summable_term hd) fun n => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (term_nonneg d n)]
  exact mul_le_of_le_one_right (term_nonneg d n) (χ.norm_le_one _)

def data (d q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ :=
  Complex.log (χ.LFunction ((d+1 : ℕ) : ℂ))

theorem series [NeZero q] (hd : 0 < d) (χ : DirichletCharacter ℂ q) :
    data d q χ = ∑' n : ℕ, (term d n : ℂ) * χ (n : ZMod q) := by
  have hs : 1 < ((d+1 : ℕ) : ℂ).re := by
    rw [Complex.natCast_re]
    exact_mod_cast (show 1 < d + 1 by omega)
  have hb : ‖∑' n : ℕ, (term d n : ℂ) * χ (n : ZMod q)‖ < Real.pi := by
    calc
      _ ≤ ∑' n : ℕ, ‖(term d n : ℂ) * χ (n : ZMod q)‖ :=
        norm_tsum_le_tsum_norm (summable_twist hd χ).norm
      _ ≤ ∑' n : ℕ, 1 / (n : ℝ)^2 := by
        refine (summable_twist hd χ).norm.tsum_le_tsum ?_ hasSum_zeta_two.summable
        intro n
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (term_nonneg d n)]
        exact (mul_le_of_le_one_right (term_nonneg d n) (χ.norm_le_one _)).trans (term_bound hd n)
      _ < Real.pi := by
        rw [hasSum_zeta_two.tsum_eq]
        nlinarith [Real.pi_gt_three, Real.pi_lt_d2]
  have hi := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt hb)
  rw [data, χ.LFunction_eq_LSeries hs, ← χ.LSeries_eulerProduct_exp_log hs,
    χ.eulerProduct_log_eq_LSeries hs, LSeries_def₀ (by simp)]
  have ht (n : ℕ) :
      χ (n : ZMod q) * (Λ n : ℂ) / (Real.log n : ℂ) / (n : ℂ)^((d+1 : ℕ) : ℂ) =
        (term d n : ℂ) * χ (n : ZMod q) := by
    simp only [term, mass, Complex.cpow_natCast, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_natCast]
    simp only [div_eq_mul_inv]
    ring
  simp_rw [ht]
  exact Complex.log_exp hi.1 hi.2.le

/-- The inverse transform includes all integers in a residue class. -/
def raw (q : ℕ) [NeZero q] (U : DirichletCharacter ℂ q → ℂ) (a : ℕ) : ℝ :=
  (traceAt q U a).re / q.totient

theorem raw_eq [NeZero q] (hd : 0 < d) (hu : a.Coprime q) :
    raw q (data d q) a = ∑' j : ℕ, term d (a%q+q*j) := by
  let F (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
    χ ((a : ZMod q)⁻¹) * ((term d n : ℂ) * χ n)
  have hf (χ : DirichletCharacter ℂ q) (_ : χ ∈ univ) : Summable (F χ) :=
    (summable_twist hd χ).mul_left _
  let G (n : ℕ) : ℂ := if a % q = n % q then (term d n : ℂ) * (q.totient : ℂ) else 0
  have hg : Function.support G ⊆ Set.range (fun j : ℕ => a % q + q*j) := by
    intro n hn
    have he : a % q = n % q := by
      by_contra h
      exact hn (by simp [G, h])
    exact ⟨n/q, by dsimp; rw [he, Nat.mod_add_div]⟩
  have hau := (ZMod.isUnit_iff_coprime a q).mpr hu
  have eqt : traceAt q (data d q) a =
      ((∑' j : ℕ, term d (a%q+q*j) : ℝ) : ℂ) * (q.totient : ℂ) := by
    calc
      _ = ∑ χ : DirichletCharacter ℂ q, ∑' n : ℕ, F χ n := by
        refine sum_congr rfl fun χ _ => ?_
        rw [series hd, ← tsum_mul_left]
      _ = ∑' n : ℕ, ∑ χ : DirichletCharacter ℂ q, F χ n :=
        (Summable.tsum_finsetSum hf).symm
      _ = ∑' n : ℕ, G n := by
        refine tsum_congr fun n => ?_
        have he (χ : DirichletCharacter ℂ q) :
            F χ n = (term d n : ℂ) * (χ ((a : ZMod q)⁻¹) * χ n) := by
          unfold F; ring
        simp_rw [he]
        rw [← mul_sum, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hau]
        simp only [ZMod.natCast_eq_natCast_iff', G, mul_ite, mul_zero]
      _ = _ := by
        rw [← (progression_injective (q:=q) (a%q)).tsum_eq hg, Complex.ofReal_tsum,
          ← tsum_mul_right]
        refine tsum_congr fun j => ?_
        simp [G, Nat.add_mul_mod_self_left]
  have hp : (q.totient : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  rw [raw, eqt]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero, mul_div_cancel_right₀ _ hp]

/-- Bernoulli's inequality gives a telescoping tail without an asymptotic. -/
theorem step_bound {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (d : ℕ) :
    d*y/(x+y)^(d+1) ≤ 1/x^d - 1/(x+y)^d := by
  have he : 1 + y/x = (x+y)/x := by field_simp
  have hb := one_add_mul_le_pow
    (show -(2 : ℝ) ≤ y/x by linarith [div_pos hy hx]) d
  rw [he, div_pow] at hb
  have hc : (1 + d * (y/(x+y))) / (x+y)^d ≤ 1/x^d := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← le_div_iff₀ (by positivity)]
    refine le_trans ?_ hb
    gcongr
    linarith
  rw [le_sub_iff_add_le]
  calc
    _ = (1 + d * (y/(x+y))) / (x+y)^d := by rw [pow_succ]; field_simp; ring
    _ ≤ _ := hc

theorem half_tail [NeZero q] (hd : 0 < d) (ha : 0 < a) (hq : 2*a ≤ d*q) :
    0 ≤ (a : ℝ)^(d+1) * (∑' k : ℕ, term d (a+q*(k+1))) ∧
    (a : ℝ)^(d+1) * (∑' k : ℕ, term d (a+q*(k+1))) ≤ 1/2 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hq' : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have h2 : 2*(a : ℝ) ≤ d*q := by exact_mod_cast hq
  have hs : Summable (fun k : ℕ => term d (a+q*(k+1))) :=
    ((summable_term hd).comp_injective (progression_injective a)).comp_injective
      Nat.succ_injective
  have ht : (d : ℝ)*q * (∑' k : ℕ, term d (a+q*(k+1))) ≤ 1 / (a : ℝ)^d := by
    rw [← tsum_mul_left]
    refine le_of_tendsto (hs.mul_left ((d : ℝ)*q)).hasSum.tendsto_sum_nat
      (Filter.Eventually.of_forall fun l => ?_)
    let f (k : ℕ) := 1 / ((a : ℝ) + q*k)^d
    calc
      _ ≤ ∑ k ∈ range l, (f k - f (k+1)) := by
        refine sum_le_sum fun k _ => ?_
        have hm : term d (a+q*(k+1)) ≤ 1 / ((a : ℝ)+q*k+q)^(d+1) := by
          unfold term
          push_cast
          rw [show (a : ℝ)+q*(k+1) = (a : ℝ)+q*k+q by ring]
          exact div_le_div_of_nonneg_right (mass_bound _) (by positivity)
        refine (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (d : ℝ)*q)).trans ?_
        rw [mul_one_div]
        have hp := step_bound (show (0 : ℝ) < a + q * (k : ℝ) by positivity) hq' d
        unfold f
        push_cast
        rw [show (a : ℝ)+q*(k+1) = (a : ℝ)+q*k+q by ring]
        exact hp
      _ = f 0 - f l := sum_range_sub' f l
      _ ≤ _ := by
        have hh : 0 ≤ f l := by unfold f; positivity
        exact (sub_le_self _ hh).trans_eq (by simp [f])
  have h0 : 0 ≤ ∑' k : ℕ, term d (a+q*(k+1)) := tsum_nonneg fun k => term_nonneg _ _
  refine ⟨by positivity, ?_⟩
  have h3 := (mul_le_mul_of_nonneg_right h2 h0).trans ht
  rw [le_div_iff₀ (by positivity)] at h3
  rw [pow_succ]
  linarith

/-- The coefficient computable from powers of previously found primes only. -/
def known (S : Finset ℕ) (m : ℕ) : ℝ := by
  classical
  exact if h : ∃ p ∈ S, ∃ k : ℕ, 0 < k ∧ p^k = m then
    Real.log (h.choose : ℝ) / Real.log m else 0

def Correct (S : Finset ℕ) (a : ℕ) : Prop := ∀ p, p ∈ S ↔ p < a ∧ p.Prime

theorem known_eq {S : Finset ℕ} {m : ℕ} (hS : Correct S a) (hm : m ≤ a) :
    known S m = if m = a ∧ a.Prime then 0 else mass m := by
  unfold known
  split
  · rename_i h
    obtain ⟨hp, k, hk, he⟩ := h.choose_spec
    generalize h.choose = p at *
    obtain ⟨hlt, hprime⟩ := (hS _).mp hp
    have hn : ¬(m = a ∧ a.Prime) := by
      rintro ⟨rfl, hprimem⟩
      have hd : p ∣ m := he ▸ dvd_pow_self p hk.ne'
      exact (ne_of_lt hlt) ((hprimem.dvd_iff_eq hprime.ne_one).mp hd).symm
    rw [ite_eq_right hn, mass, ← he, vonMangoldt_apply_pow hk.ne',
      vonMangoldt_apply_prime hprime]
  · rename_i h
    split
    · rfl
    · rename_i hn
      have hz : ¬IsPrimePow m := by
        intro hpp
        obtain ⟨p, k, hp, hk, he⟩ := (isPrimePow_nat_iff m).mp hpp
        have hlt : p < a := by
          have hle : p ≤ m := he ▸ Nat.le_self_pow hk.ne' p
          by_contra! hge
          exact hn ⟨by omega, by rwa [show a = p by omega]⟩
        exact h ⟨p, (hS p).mpr ⟨hlt, hp⟩, k, hk, he⟩
      rw [mass, vonMangoldt_eq_zero_iff.mpr hz, zero_div]

def correction (d q : ℕ) (S : Finset ℕ) (a : ℕ) : ℝ :=
  (∑ j ∈ range (a/q), known S (a%q+q*j) / ((a%q+q*j : ℕ) : ℝ)^(d+1)) +
    known S a / (a : ℝ)^(d+1)

def score (d q : ℕ) [NeZero q] (U : DirichletCharacter ℂ q → ℂ)
    (S : Finset ℕ) (a : ℕ) : ℝ :=
  (a : ℝ)^(d+1) * (raw q U a - correction d q S a)

variable [NeZero q] {S : Finset ℕ}

theorem score_eq (hd : 0 < d) (ha : 0 < a) (hu : a.Coprime q) (hS : Correct S a) :
    score d q (data d q) S a = (if a.Prime then (1 : ℝ) else 0) +
      (a : ℝ)^(d+1) * ∑' k : ℕ, term d (a+q*(k+1)) := by
  have hq0 := NeZero.pos q
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hi : (∑ j ∈ range (a/q), known S (a%q+q*j) / ((a%q+q*j : ℕ) : ℝ)^(d+1)) =
      ∑ j ∈ range (a/q), term d (a%q+q*j) := by
    refine sum_congr rfl fun j hj => ?_
    have hj' := Nat.mul_lt_mul_of_pos_left (mem_range.mp hj) hq0
    have ht : a%q+q*j < a := by have := Nat.mod_add_div a q; omega
    rw [known_eq hS ht.le, ite_eq_right (fun h => ht.ne h.1), term]
  have hs : Summable (fun j : ℕ => term d (a%q + q*j)) :=
    (summable_term hd).comp_injective (progression_injective (a%q))
  have hs' : Summable (fun j : ℕ => term d (a+q*j)) :=
    (summable_term hd).comp_injective (progression_injective a)
  have hstep : ∀ k : ℕ, a%q + q*(k + a/q) = a + q*k := by
    intro k; rw [mul_add, add_comm (q*k), ← add_assoc, Nat.mod_add_div]
  rw [score, correction, hi, raw_eq hd hu, ← hs.sum_add_tsum_nat_add (a/q)]
  simp_rw [hstep]
  rw [hs'.tsum_eq_zero_add, mul_zero, add_zero, known_eq hS le_rfl,
    show term d a = mass a / (a : ℝ)^(d+1) from rfl]
  by_cases hp : a.Prime
  · simp only [hp, mass_prime hp, and_self, ite_true]
    field_simp
    ring
  · simp only [hp, and_false, ite_false]
    ring

def Budget (d q X : ℕ) [NeZero q] (U : DirichletCharacter ℂ q → ℂ) : Prop :=
  8 * (X : ℝ)^(d+1) * (∑ χ, ‖U χ - data d q χ‖) ≤ (q.totient : ℝ)

variable {U : DirichletCharacter ℂ q → ℂ}

theorem uniform_budget (hx : 0 < X)
    (h : ∀ χ, ‖U χ - data d q χ‖ ≤ 1/(8*(X : ℝ)^(d+1))) :
    Budget d q X U := by
  have hx' : (0 : ℝ) < X := by exact_mod_cast hx
  unfold Budget
  calc
    _ ≤ 8*(X : ℝ)^(d+1) * (∑ _χ : DirichletCharacter ℂ q, 1/(8*(X : ℝ)^(d+1))) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun χ _ => h χ) (by positivity)
    _ = _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
      field_simp

theorem stability (h : Budget d q X U) (ha : a ≤ X) (S : Finset ℕ) :
    |score d q U S a - score d q (data d q) S a| ≤ 1/8 := by
  have hp : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have hx : (a : ℝ) ≤ X := by exact_mod_cast ha
  have hv : ‖traceAt q U a - traceAt q (data d q) a‖ ≤
      ∑ χ : DirichletCharacter ℂ q, ‖U χ - data d q χ‖ := by
    rw [traceAt, traceAt, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans (sum_le_sum fun χ _ => ?_)
    rw [← mul_sub, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
  rw [score, score, ← mul_sub, sub_sub_sub_cancel_right, raw, raw, ← sub_div, ← Complex.sub_re,
    ← mul_div_assoc, abs_div, abs_of_pos hp, div_le_iff₀ hp, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (a : ℝ)^(d+1))]
  have h1 := mul_le_mul (pow_le_pow_left₀ (by positivity) hx (d+1))
    ((Complex.abs_re_le_norm _).trans hv) (abs_nonneg _) (by positivity)
  unfold Budget at h
  linarith

theorem prime_iff (h : Budget d q X U) (hd : 0 < d) (hm : 2*X ≤ d*q)
    (ha : 0 < a) (hx : a ≤ X) (hu : a.Coprime q) (hS : Correct S a) :
    3/4 < score d q U S a ↔ a.Prime := by
  have h1 := abs_le.mp (stability h hx S)
  rw [score_eq hd ha hu hS] at h1
  have h2 := half_tail hd ha (show 2*a ≤ d*q by omega)
  by_cases hp : a.Prime
  · simp only [hp, ite_true] at h1
    exact iff_of_true (by linarith) hp
  · simp only [hp, ite_false] at h1
    exact iff_of_false (by linarith) hp

/-- The caller supplies the exceptional primes missing from the characters. -/
def Covers (q : ℕ) (E : Finset ℕ) : Prop :=
  (∀ p ∈ E, p.Prime) ∧ (∀ p : ℕ, p.Prime → p ∉ E → p.Coprime q)

omit [NeZero q] in
theorem covers_dyadic (hp2 : ∃ e : ℕ, q = 2^e) : Covers q {2} := by
  refine ⟨by simp [Nat.prime_two], fun p hp he => ?_⟩
  obtain ⟨e, hpow⟩ := hp2
  rw [hpow]
  rw [mem_singleton] at he
  exact (hp.coprime_iff_not_dvd.mpr fun hd =>
    he ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp hd).symm).pow_right e

theorem covers_one : Covers 1 ∅ := by simp [Covers]

def accepted (d q : ℕ) [NeZero q] (U : DirichletCharacter ℂ q → ℂ)
    (E S : Finset ℕ) (a : ℕ) : Prop :=
  a ∈ E ∨ (0 < a ∧ a.Coprime q ∧ 3/4 < score d q U S a)

variable {E : Finset ℕ}

theorem accepted_iff (h : Budget d q X U) (hd : 0 < d) (hm : 2*X ≤ d*q)
    (he : Covers q E) (hx : a ≤ X) (hS : Correct S a) :
    accepted d q U E S a ↔ a.Prime := by
  constructor
  · rintro (he' | ⟨ha, hu, hs⟩)
    · exact he.1 _ he'
    · exact (prime_iff h hd hm ha hx hu hS).mp hs
  · intro hp
    by_cases hi : a ∈ E
    · exact Or.inl hi
    · have hu := he.2 a hp hi
      exact Or.inr ⟨hp.pos, hu, (prime_iff h hd hm hp.pos hx hu hS).mpr hp⟩

open Classical in
def decode (d q : ℕ) [NeZero q] (U : DirichletCharacter ℂ q → ℂ)
    (E : Finset ℕ) : ℕ → Finset ℕ
  | 0 => ∅
  | n+1 =>
    let S := decode d q U E n
    if accepted d q U E S n then insert n S else S

theorem correct_decode (h : Budget d q X U) (hd : 0 < d) (hm : 2*X ≤ d*q)
    (he : Covers q E) (n : ℕ) (hn : n ≤ X+1) :
    Correct (decode d q U E n) n := by
  classical
  induction n with
  | zero => simp [decode, Correct]
  | succ n ih =>
    have hi := ih (by omega)
    have ht := accepted_iff h hd hm he (by omega : n ≤ X) hi
    intro p
    rw [decode]
    by_cases hc : accepted d q U E (decode d q U E n) n
    · rw [ite_eq_left hc, mem_insert, hi p]
      constructor
      · rintro (rfl | ⟨hl, hp⟩)
        · exact ⟨by omega, ht.mp hc⟩
        · exact ⟨by omega, hp⟩
      · rintro ⟨hl, hp⟩
        rcases lt_or_eq_of_le (show p ≤ n by omega) with hlt | heq
        · exact Or.inr ⟨hlt, hp⟩
        · exact Or.inl heq
    · rw [ite_eq_right hc, hi p]
      constructor
      · rintro ⟨hl, hp⟩
        exact ⟨by omega, hp⟩
      · rintro ⟨hl, hp⟩
        have hne : p ≠ n := fun hpn => hc <| ht.mpr (hpn ▸ hp)
        exact ⟨by omega, hp⟩

def pairs (P : Finset ℕ) (N : ℕ) : Finset ℕ :=
  (range (N+1)).filter fun p => p ∈ P ∧ N-p ∈ P

theorem recover_all (h : Budget d q X U) (hd : 0 < d) (hm : 2*X ≤ d*q)
    (he : Covers q E) (N : ℕ) (hN : N ≤ X) :
    pairs (decode d q U E (X+1)) N =
      (range (N+1)).filter fun p => p.Prime ∧ (N-p).Prime := by
  have hs := correct_decode h hd hm he (X+1) le_rfl
  ext p
  simp only [pairs, mem_filter, mem_range, hs p, hs (N-p)]
  by_cases hx : p < N+1
  · simp [hx, show p < X+1 by omega, show N-p < X+1 by omega]
  · simp [hx]

/-- At modulus one the entire input is one approximate logarithm of zeta.
No exceptional prime table is required. -/
theorem zeta_recovery (hx : 0 < X) {z : ℂ}
    (hz : ‖z - Complex.log (riemannZeta ((2*X+1 : ℕ) : ℂ))‖ ≤ 1/(8*(X : ℝ)^(2*X+1)))
    (N : ℕ) (hN : N ≤ X) :
    pairs (decode (2*X) 1 (fun _ => z) ∅ (X+1)) N =
      (range (N+1)).filter fun p => p.Prime ∧ (N-p).Prime := by
  refine recover_all (uniform_budget hx ?_) (by omega) (by omega) covers_one N hN
  intro χ
  rw [data, DirichletCharacter.LFunction_modOne_eq]
  exact hz

end HighSamples
