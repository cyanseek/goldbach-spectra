module

public import OneSample

/-!
# Prime recovery on the entire reduced residue interval at s = 2

Two ways to control later terms permit the same logarithmic measurements to
be used all the way up to q - 1. The first excludes perfect squares before
decoding. The second uses one arithmetic subprogression and does not require
a square test.
-/
@[expose] public section

open Finset ArithmeticFunction OneSample

noncomputable section
namespace FullResidues

variable {n q a : ℕ}

theorem small_power {k p : ℕ} (hp : p.Prime) (hk : 0 < k) :
    mass (p^k) = 1 / (k : ℝ) := by
  rw [mass, vonMangoldt_apply_pow hk.ne', vonMangoldt_apply_prime hp,
    Nat.cast_pow, Real.log_pow, mul_comm, ← div_div, div_self hp.log_ne_zero]

theorem no_square (hp : n.Prime) : ¬IsSquare n := by
  rintro ⟨m, hm⟩
  have hd : m ∣ n := by rw [hm]; exact dvd_mul_right m m
  rcases (Nat.dvd_prime hp).mp hd with he | he
  · rw [he, one_mul] at hm
    exact hp.ne_one hm
  · rw [he] at hm
    nlinarith [hp.two_le]

theorem nonsquare_mass (hs : ¬IsSquare n) (hp : ¬n.Prime) : mass n ≤ 1/3 := by
  by_cases h : IsPrimePow n
  · obtain ⟨p,k,hp',hk,rfl⟩ := (isPrimePow_nat_iff n).mp h
    have h1 : k ≠ 1 := by rintro rfl; exact hp (by simpa using hp')
    have h2 : k ≠ 2 := by rintro rfl; exact hs ⟨p, pow_two _⟩
    rw [small_power hp' hk]
    exact one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast (show 3 ≤ k by omega))
  · rw [mass, vonMangoldt_eq_zero_iff.mpr h]
    norm_num

theorem small_three (hn : 244 ≤ n) (hd : 3 ∣ n) : mass n ≤ 1/6 := by
  by_cases h : IsPrimePow n
  · obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff n).mp h
    have h3 := (hp.dvd_iff_eq (by decide : 3 ≠ 1)).mp
      (Nat.prime_three.dvd_of_dvd_pow hd)
    subst p
    have h6 : 6 ≤ k := by
      by_contra! ht
      have hpow : 3^k ≤ (3 : ℕ)^5 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rw [small_power hp hk]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h6)
  · rw [mass, vonMangoldt_eq_zero_iff.mpr h]
    norm_num

def invsq (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)^2

def majorant (k : ℕ) : ℝ := 1 / ((k : ℝ) + 2)^2

def later (q a k : ℕ) : ℝ := (a : ℝ)^2 * atom (a+q*(k+1))

theorem invsq_summable : Summable invsq := by
  simpa only [Function.comp_def, Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one] using!
    hasSum_zeta_two.summable.comp_injective Nat.succ_injective

theorem majorant_summable : Summable majorant := by
  simpa only [invsq, Function.comp_def, Nat.succ_eq_add_one, Nat.cast_add,
    Nat.cast_one, add_assoc, one_add_one_eq_two] using!
    invsq_summable.comp_injective Nat.succ_injective

theorem invsq_total : ∑' k, invsq k = Real.pi^2/6 := by
  have h := hasSum_zeta_two.summable.tsum_eq_zero_add
  rw [hasSum_zeta_two.tsum_eq] at h
  simpa [invsq] using h.symm

theorem majorant_total : ∑' k, majorant k = Real.pi^2/6 - 1 := by
  have h := invsq_summable.tsum_eq_zero_add
  rw [invsq_total] at h
  simp only [invsq, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] at h
  norm_num at h
  simp only [majorant, one_div]
  linarith

theorem later_bound (ha : 0 < a) (hq : a < q) (k : ℕ) :
    later q a k ≤ mass (a+q*(k+1)) * majorant k := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hq' : (a : ℝ) ≤ q := by exact_mod_cast hq.le
  set n := a+q*(k+1)
  have hn : a*((k : ℝ)+2) ≤ (n : ℝ) := by
    unfold n
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hq' (show 0 ≤ (k : ℝ)+1 by positivity)]
  have hn0 : (0 : ℝ) < n := (by positivity : 0 < (a : ℝ)*(k+2)).trans_le hn
  have hw : (a : ℝ)^2 / (n : ℝ)^2 ≤ majorant k := by
    unfold majorant
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hn 2
  unfold later atom
  change (a : ℝ)^2 * (mass n / (n : ℝ)^2) ≤ mass n * majorant k
  rw [← mul_div_assoc, mul_comm _ (mass n), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hw (mass_nonneg n)

theorem later_le (ha : 0 < a) (hq : a < q) (k : ℕ) : later q a k ≤ majorant k := by
  have hh : 0 ≤ majorant k := by unfold majorant; positivity
  exact (later_bound ha hq k).trans (mul_le_of_le_one_left hh (mass_bound _))

theorem later_summable [NeZero q] (a : ℕ) : Summable (later q a) := by
  have hs : Summable (fun j : ℕ => atom (a + q*j)) :=
    atom_summable.comp_injective (progression_injective a)
  exact (hs.comp_injective Nat.succ_injective).mul_left _

theorem exact_split [NeZero q] (ha : 0 < a) (hq : a < q) (hu : a.Coprime q) :
    query q (exactData q) a = mass a + ∑' k, later q a k := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hs : Summable (fun j : ℕ => atom (a + q*j)) :=
    atom_summable.comp_injective (progression_injective a)
  have head : (a : ℝ)^2 * atom a = mass a := by unfold atom; field_simp
  rw [query_eq hq hu, hs.tsum_eq_zero_add, mul_add, mul_zero, add_zero, head, ← tsum_mul_left]
  rfl

theorem tail_bound [NeZero q] (ha : 0 < a) (hq : a < q) :
    ∑' k, later q a k ≤ Real.pi^2/6 - 1 := by
  rw [← majorant_total]
  exact (later_summable a).tsum_le_tsum (later_le ha hq) majorant_summable

theorem one_progression (ha : ¬3 ∣ a) (hq : ¬3 ∣ q) :
    ∃ r : ℕ, r ≤ 1 ∧ 3 ∣ a + q*(r+1) := by
  by_cases h : 3 ∣ a + q
  · exact ⟨0, by decide, by simpa using h⟩
  · refine ⟨1, by decide, ?_⟩
    rw [Nat.dvd_iff_mod_eq_zero] at *
    have ha' : a % 3 = 1 ∨ a % 3 = 2 := by omega
    have hq' : q % 3 = 1 ∨ q % 3 = 2 := by omega
    rw [Nat.add_mod] at h ⊢
    rw [Nat.mul_mod]
    rcases ha' with h₁ | h₁ <;> rcases hq' with h₂ | h₂ <;> simp [h₁, h₂] at h ⊢

/-- An entire third of the later indices carry tiny coefficients. -/
theorem tail_mod_three [NeZero q] (ha : 0 < a) (hq : a < q)
    (hm : 244 ≤ q) (ha3 : ¬3 ∣ a) (hq3 : ¬3 ∣ q) :
    ∑' k, later q a k ≤ 40/81 := by
  obtain ⟨r, hr, h3⟩ := one_progression ha3 hq3
  let j (k : ℕ) := r+3*k
  have inj : Function.Injective j := by
    intro x y h
    unfold j at h
    omega
  have hs : ∀ k, 5/54 * invsq k ≤ majorant (j k) - later q a (j k) := by
    intro k
    have ht : 3 ∣ a + q*(j k+1) := by
      rw [show a + q*(j k+1) = a + q*(r+1) + 3*(q*k) by unfold j; ring]
      exact dvd_add h3 (dvd_mul_right _ _)
    have hu : 244 ≤ a + q*(j k+1) := by
      rw [mul_add, mul_one]; omega
    have hZ : 0 ≤ majorant (j k) := by unfold majorant; positivity
    have hM := (later_bound ha hq (j k)).trans
      (mul_le_mul_of_nonneg_right (small_three hu ht) hZ)
    have hdiff : invsq k ≤ 9 * majorant (j k) := by
      have hi : (j k : ℝ) ≤ 1 + 3*(k : ℝ) := by
        exact_mod_cast (show j k ≤ 1 + 3*k by unfold j; omega)
      unfold invsq majorant
      have hp : (j k : ℝ) + 2 ≤ 3*((k : ℝ)+1) := by linarith
      have hsq := pow_le_pow_left₀ (by positivity) hp 2
      field_simp
      nlinarith
    linarith
  have hZ (k : ℕ) (_ : k ∉ Set.range j) : 0 ≤ majorant k - later q a k :=
    sub_nonneg.mpr (later_le ha hq k)
  have hs' := Summable.tsum_le_tsum_of_inj j inj hZ hs
    (invsq_summable.mul_left (5/54 : ℝ)) (majorant_summable.sub (later_summable a))
  rw [tsum_mul_left, invsq_total, majorant_summable.tsum_sub (later_summable a),
    majorant_total] at hs'
  have hpi : Real.pi < 22/7 := by linarith [Real.pi_lt_d4]
  nlinarith [sq_lt_sq₀ Real.pi_pos.le (by norm_num) |>.mpr hpi]

variable [NeZero q]

/-- A single noise budget for the whole reduced residue interval. -/
def Budget (q : ℕ) [NeZero q] (U : DirichletCharacter ℂ q → ℂ) : Prop :=
  648 * (q : ℝ)^2 * (∑ χ : DirichletCharacter ℂ q, ‖U χ - exactData q χ‖) ≤ (q.totient : ℝ)

variable {U : DirichletCharacter ℂ q → ℂ}

theorem uniform_budget (h : ∀ χ, ‖U χ - exactData q χ‖ ≤ 1/(648*(q : ℝ)^2)) :
    Budget q U := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  unfold Budget
  calc
    _ ≤ 648*(q : ℝ)^2 * (∑ _χ : DirichletCharacter ℂ q, 1/(648*(q : ℝ)^2)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun χ _ => h χ) (by positivity)
    _ = _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
      field_simp

theorem stability (h : Budget q U) (hq : a < q) :
    |query q U a - query q (exactData q) a| ≤ 1/648 := by
  have hp : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have hq' : (a : ℝ) ≤ q := by exact_mod_cast hq.le
  have hv : ‖traceAt q U a - traceAt q (exactData q) a‖ ≤
      ∑ χ : DirichletCharacter ℂ q, ‖U χ - exactData q χ‖ := by
    rw [traceAt, traceAt, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans (sum_le_sum fun χ _ => ?_)
    rw [← mul_sub, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
  rw [query, query, ← sub_div, ← mul_sub, ← Complex.sub_re, abs_div,
    abs_of_pos hp, div_le_iff₀ hp, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have h1 := mul_le_mul (pow_le_pow_left₀ (by positivity) hq' 2)
    ((Complex.abs_re_le_norm _).trans hv) (abs_nonneg _) (sq_nonneg _)
  unfold Budget at h
  linarith

theorem detection (h : Budget q U) (ha : 0 < a) (hq : a < q) (hu : a.Coprime q)
    (hb : ¬a.Prime → mass a + ∑' k, later q a k ≤ 161/162) :
    323/324 < query q U a ↔ a.Prime := by
  have hh := abs_le.mp (stability h hq)
  rw [exact_split ha hq hu] at hh
  constructor
  · intro hd
    by_contra hp
    linarith [hb hp]
  · intro hp
    have hz : 0 ≤ ∑' k, later q a k :=
      tsum_nonneg fun k => mul_nonneg (sq_nonneg _) (atom_nonneg _)
    linarith [mass_prime hp]

/-- Arbitrary modulus. Nontrivial squares are excluded separately. -/
theorem prime_iff_sq (h : Budget q U) (ha : 0 < a) (hq : a < q) (hu : a.Coprime q) :
    (¬IsSquare a ∧ 323/324 < query q U a) ↔ a.Prime := by
  have h1 (hs : ¬IsSquare a) : 323/324 < query q U a ↔ a.Prime := by
    apply detection h ha hq hu
    intro hp
    have hm := nonsquare_mass hs hp
    have ht := tail_bound ha hq
    have hpi : Real.pi < 22/7 := by linarith [Real.pi_lt_d4]
    nlinarith [sq_lt_sq₀ Real.pi_pos.le (by norm_num) |>.mpr hpi]
  exact ⟨fun h' => (h1 h'.1).mp h'.2, fun hp => ⟨no_square hp, (h1 (no_square hp)).mpr hp⟩⟩

/-- For q coprime to 3, a single residue check replaces the square test. -/
theorem prime_iff_three (h : Budget q U) (ha : 0 < a) (hq : a < q) (hu : a.Coprime q)
    (hm : 244 ≤ q) (ha3 : ¬3 ∣ a) (hq3 : ¬3 ∣ q) :
    323/324 < query q U a ↔ a.Prime := by
  apply detection h ha hq hu
  intro hp
  linarith [mass_nonprime hp, tail_mod_three ha hq hm ha3 hq3]

def detected (q : ℕ) [NeZero q] (U : DirichletCharacter ℂ q → ℂ) (a : ℕ) : Prop :=
  a = 2 ∨ a = 3 ∨ (0 < a ∧ a.Coprime q ∧ ¬3 ∣ a ∧ 323/324 < query q U a)

theorem detected_iff (h : Budget q U) (hq : a < q) (hm : 244 ≤ q)
    (hp2 : ∃ e : ℕ, q = 2^e) : detected q U a ↔ a.Prime := by
  have hq3 : ¬3 ∣ q := by
    obtain ⟨e, he⟩ := hp2
    rw [he]
    exact fun hd => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)
  constructor
  · rintro (rfl | rfl | ⟨ha, hu, h3, he⟩)
    · exact Nat.prime_two
    · exact Nat.prime_three
    · exact (prime_iff_three h ha hq hu hm h3 hq3).mp he
  · intro hp
    by_cases h2 : a = 2
    · exact Or.inl h2
    by_cases h3 : a = 3
    · exact Or.inr (Or.inl h3)
    have hu : a.Coprime q := by
      obtain ⟨e, he⟩ := hp2
      rw [he]
      exact (hp.coprime_iff_not_dvd.mpr fun hd =>
        h2 ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp hd).symm).pow_right e
    have h3' : ¬3 ∣ a := fun hd => h3 ((hp.dvd_iff_eq (by decide : 3 ≠ 1)).mp hd)
    exact Or.inr (Or.inr ⟨hp.pos, hu, h3', (prime_iff_three h hp.pos hq hu hm h3' hq3).mpr hp⟩)

def decoded (q : ℕ) [NeZero q] (U : DirichletCharacter ℂ q → ℂ) (N : ℕ) : Finset ℕ := by
  classical
  exact (range (N+1)).filter fun p => detected q U p ∧ detected q U (N-p)

theorem recover_all (h : Budget q U) (hp2 : ∃ e : ℕ, q = 2^e) (hm : 244 ≤ q)
    (N : ℕ) (hN : N < q) :
    decoded q U N = (range (N+1)).filter fun p => p.Prime ∧ (N-p).Prime := by
  classical
  ext p
  simp only [decoded, mem_filter, mem_range]
  by_cases hl : p < N+1
  · rw [detected_iff h (by omega : p < q) hm hp2, detected_iff h (by omega : N-p < q) hm hp2]
  · simp [hl]

theorem recover_exact (hp2 : ∃ e : ℕ, q = 2^e) (hm : 244 ≤ q)
    (N : ℕ) (hN : N < q) :
    decoded q (exactData q) N = (range (N+1)).filter fun p => p.Prime ∧ (N-p).Prime :=
  recover_all (uniform_budget (by intro χ; simp)) hp2 hm N hN

end FullResidues
