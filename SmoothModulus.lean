module

public import FullResidues

/-! # Choosing a modulus with nearly the fewest Dirichlet characters

Choose the largest y with y times the primorial through y at most X.
Take the first multiple of that primorial strictly above X. This minimizes
the sample count up to the explicit factor (1+1/y)^3 among all moduli > X.
-/

@[expose] public section
noncomputable section
open Finset Nat
open scoped Classical

namespace SmoothModulus

def density (p : ℕ) : ℚ := 1 - (p : ℚ)⁻¹

def ratio (q : ℕ) : ℚ := ∏ p ∈ q.primeFactors, density p

theorem ratio_mul (q : ℕ) : (q.totient : ℚ) = q * ratio q :=
  Nat.totient_eq_mul_prod_factors q

lemma density_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ density p := by
  have h : (1:ℚ) ≤ p := by exact_mod_cast hp.one_le
  exact sub_nonneg.mpr (inv_le_one_of_one_le₀ h)

lemma ratio_nonneg (q : ℕ) : 0 ≤ ratio q :=
  prod_nonneg fun _ hp => density_nonneg (Nat.prime_of_mem_primeFactors hp)

lemma ratio_anti {a b : ℕ} (h : a ∣ b) (hb : b ≠ 0) : ratio b ≤ ratio a := by
  apply Finset.prod_le_prod_of_subset_of_le_one₀ (Nat.primeFactors_mono h hb)
  · exact fun _ hp => density_nonneg (Nat.prime_of_mem_primeFactors hp)
  · intro i _ _
    unfold density
    exact sub_le_self _ (by positivity)

lemma compare_products (T S : Finset ℕ) (f : ℕ → ℚ) (r : ℚ)
    (hr : 0 ≤ r) (hf : ∀ p ∈ T, 0 ≤ f p)
    (ht : ∀ p ∈ T, f p ≤ r) (hs : ∀ p ∈ S, p ∉ T → r ≤ f p) :
    (∏ p ∈ T, f p) * r^S.card ≤ (∏ p ∈ S, f p) * r^T.card := by
  let I := T ∩ S
  have hi : I ⊆ T := inter_subset_left
  have hj : I ⊆ S := inter_subset_right
  have hb : (∏ p ∈ T \ I, f p) ≤ r^(T \ I).card := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun p h => hf p (mem_sdiff.mp h).1) (fun p h => ht p (mem_sdiff.mp h).1)
  have ha : r^(S \ I).card ≤ ∏ p ∈ S \ I, f p := by
    rw [← prod_const]
    refine prod_le_prod₀ (fun _ _ => hr) fun p h => ?_
    obtain ⟨h1,h2⟩ := mem_sdiff.mp h
    exact hs p h1 (fun ht' => h2 (mem_inter.mpr ⟨ht',h1⟩))
  have hI : 0 ≤ ∏ p ∈ I, f p := prod_nonneg fun p h => hf p (hi h)
  have hT : (T \ I).card + I.card = T.card := card_sdiff_add_card_eq_card hi
  have hS : (S \ I).card + I.card = S.card := card_sdiff_add_card_eq_card hj
  rw [← prod_sdiff hi, ← prod_sdiff hj, ← hS, ← hT, pow_add, pow_add]
  calc
    _ ≤ r^(T \ I).card * (∏ p ∈ I, f p) * (r^(S \ I).card * r^I.card) := by
      gcongr
    _ = r^(S \ I).card * (∏ p ∈ I, f p) * (r^(T \ I).card * r^I.card) := by ring
    _ ≤ _ := by gcongr

def threshold (X : ℕ) : ℕ := Nat.findGreatest (fun y => y * primorial y ≤ X) X

def next (X : ℕ) : ℕ := primorial (threshold X) * (X / primorial (threshold X) + 1)

lemma cutoff (X : ℕ) (hX : 1 ≤ X) :
    1 ≤ threshold X ∧ threshold X * primorial (threshold X) ≤ X ∧
    X < (threshold X + 1)^2 * primorial (threshold X) := by
  let y := threshold X
  have h1 : 1 * primorial 1 ≤ X := by simpa [show primorial 1 = 1 by decide] using hX
  have h2 : 1 ≤ y := Nat.le_findGreatest (P:=fun t => t * primorial t ≤ X) hX h1
  refine ⟨h2, Nat.findGreatest_spec (P:=fun t => t * primorial t ≤ X) hX h1, ?_⟩
  have hl : X < (y+1)*primorial (y+1) := by
    by_cases h : y+1 ≤ X
    · exact Nat.lt_of_not_ge (Nat.findGreatest_is_greatest
        (P:=fun t => t * primorial t ≤ X) (by exact Nat.lt_succ_self y) h)
    · exact lt_of_lt_of_le (by omega : X < y+1) (Nat.le_mul_of_pos_right _ (primorial_pos _))
  have hu : primorial (y+1) ≤ (y+1)*primorial y := by
    rw [primorial_eq_prod_primesLE, Nat.primesLE_succ, primorial_eq_prod_primesLE]
    split
    · rw [prod_insert (by simp [Nat.mem_primesLE])]
    · exact Nat.le_mul_of_pos_left _ (by omega)
  exact hl.trans_le ((Nat.mul_le_mul_left (y+1) hu).trans_eq (by dsimp [y]; ring))

lemma interval (X : ℕ) : X < next X ∧ next X ≤ X + primorial (threshold X) := by
  unfold next
  refine ⟨Nat.lt_mul_div_succ X (primorial_pos _), ?_⟩
  rw [Nat.mul_add, mul_one]
  exact Nat.add_le_add_right (Nat.mul_div_le X _) _

theorem harmonic_control (y : ℕ) : harmonic y * ratio (primorial y) ≤ 1 := by
  let L := Nat.lcmUpto y
  have hL : L ≠ 0 := Nat.lcmUpto_ne_zero _
  have hL' : (0:ℚ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  have hR : ratio (primorial y) = ratio L := by
    simp [ratio, L, primeFactors_primorial, Nat.primeFactors_lcmUpto]
  have hsub : Icc 1 y ⊆ L.divisors := by
    intro d hd
    exact Nat.mem_divisors.mpr ⟨Finset.dvd_lcm hd, hL⟩
  rw [hR, harmonic_eq_sum_Icc, sum_mul]
  apply le_of_mul_le_mul_left _ hL'
  rw [mul_sum, mul_one]
  calc
    _ ≤ ∑ d ∈ Icc 1 y, ((L/d).totient : ℚ) := by
      refine sum_le_sum fun d hd => ?_
      have hd0 : 0 < d := (mem_Icc.mp hd).1
      have hdn := (Nat.mem_divisors.mp (hsub hd)).1
      have hdn' := Nat.div_dvd_of_dvd hdn
      have hpos : (d : ℚ) ≠ 0 := by exact_mod_cast hd0.ne'
      rw [ratio_mul, ← mul_assoc, ← div_eq_mul_inv, ← Nat.cast_div hdn hpos]
      exact mul_le_mul_of_nonneg_left (ratio_anti hdn' hL) (by positivity)
    _ ≤ ∑ d ∈ L.divisors, ((L/d).totient : ℚ) :=
      sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _ = L := by exact_mod_cast (Nat.sum_div_divisors L Nat.totient).trans (Nat.sum_totient L)


/-- A multiple of a primorial has a small normalized count of characters. -/
theorem samples_upper (X : ℕ) (hX : 1 ≤ X) :
    (next X).totient * harmonic (threshold X) ≤ (next X : ℚ) ∧
    ((next X).totient : ℚ) ≤ (X : ℚ) * (1 + 1 / (threshold X : ℚ)) *
      ratio (primorial (threshold X)) := by
  obtain ⟨hy,hxy,_⟩ := cutoff X hX
  have hq := interval X
  have hd : primorial (threshold X) ∣ next X := dvd_mul_right _ _
  have hr := ratio_anti hd (Nat.ne_of_gt (by omega))
  rw [ratio_mul]
  constructor
  · rw [mul_assoc, mul_comm (ratio _)]
    apply mul_le_of_le_one_right (by positivity)
    exact (mul_le_mul_of_nonneg_left hr (harmonic_pos (by omega : threshold X ≠ 0)).le).trans
      (harmonic_control _)
  · refine mul_le_mul ?_ hr (ratio_nonneg _) (by positivity)
    have hy' : (0:ℚ) < threshold X := by exact_mod_cast hy
    have hh := hq.2
    have hcast : (next X : ℚ) ≤ X + (primorial (threshold X) : ℚ) := by exact_mod_cast hh
    apply hcast.trans
    rw [mul_add, mul_one, ← div_eq_mul_one_div]
    gcongr
    exact (le_div_iff₀ hy').mpr (by rw [mul_comm]; exact_mod_cast hxy)

lemma reduced_product (q : ℕ) :
    (∏ p ∈ q.primeFactors, ((p:ℚ)-1)) = (∏ p ∈ q.primeFactors, (p : ℚ)) * ratio q := by
  unfold ratio
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun p h => ?_
  have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors h).ne_zero
  unfold density
  field_simp

lemma sparse_lower {y q : ℕ} (hy : 1 ≤ y)
    (hc : q.primeFactors.card ≤ y.primesLE.card + 2) :
    ((y:ℚ)/(y+1))^2 * ratio (primorial y) ≤ ratio q := by
  let r := (y:ℚ) / (y+1)
  have hr : 0 < r := by unfold r; positivity
  have hu : r ≤ 1 := (div_le_one (by positivity : (0 : ℚ) < y+1)).mpr (by linarith)
  have h := compare_products y.primesLE q.primeFactors density r hr.le
    (fun _ h => density_nonneg (Nat.mem_primesLE.mp h).2) (by
      intro p hp
      have h0 : (0:ℚ) < p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos
      have h1 : (p:ℚ) ≤ y := by exact_mod_cast (Nat.mem_primesLE.mp hp).1
      unfold density r
      field_simp
      linarith) (by
      intro p hp hny
      have h0 : (0:ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
      have h1 : (y:ℚ) + 1 ≤ p := by
        exact_mod_cast Nat.lt_of_not_ge (fun hx => hny
          (Nat.mem_primesLE.mpr ⟨hx,Nat.prime_of_mem_primeFactors hp⟩))
      unfold density r
      field_simp
      linarith)
  change r ^ 2 * ratio (primorial y) ≤ _
  apply le_of_mul_le_mul_right _ (pow_pos hr y.primesLE.card)
  rw [mul_comm (r^2), mul_assoc, ← pow_add, add_comm 2]
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hu hc)
    (ratio_nonneg _)) ?_
  simpa only [ratio, primeFactors_primorial] using h

lemma dense_lower {y q : ℕ} (hy : 1 ≤ y) (hq : 0 < q)
    (hc : y.primesLE.card + 2 ≤ q.primeFactors.card) :
    (y:ℚ)^2 * (primorial y).totient ≤ q.totient := by
  have hy' : (1:ℚ) ≤ y := by exact_mod_cast hy
  have h := compare_products y.primesLE q.primeFactors (fun p => (p:ℚ)-1) y
    (by positivity) (by
      intro p hp
      exact sub_nonneg.mpr (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le)) (by
      intro p hp
      exact (sub_le_self _ (by norm_num : (0:ℚ) ≤ 1)).trans
        (by exact_mod_cast (Nat.mem_primesLE.mp hp).1)) (by
      intro p hp hny
      apply le_sub_iff_add_le.mpr
      exact_mod_cast Nat.lt_of_not_ge (fun hx => hny
        (Nat.mem_primesLE.mpr ⟨hx,Nat.prime_of_mem_primeFactors hp⟩)))
  rw [← primeFactors_primorial, reduced_product, reduced_product,
    primeFactors_primorial, ← Nat.cast_prod, ← Nat.cast_prod,
    ← primorial_eq_prod_primesLE, ← ratio_mul] at h
  have hrad : ((∏ p ∈ q.primeFactors, p : ℕ) : ℚ) ≤ q := by
    exact_mod_cast Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
  apply le_of_mul_le_mul_right _ (pow_pos (by positivity : (0:ℚ)<y) y.primesLE.card)
  rw [mul_comm ((y:ℚ)^2), mul_assoc, ← pow_add, add_comm 2]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy' hc) (by positivity)).trans
    (h.trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hrad
      (ratio_nonneg _)).trans_eq (ratio_mul q).symm) (by positivity)))


/-- A lower bound valid for every competing modulus, however large. -/
theorem samples_lower {X q : ℕ} (hX : 1 ≤ X) (hq : X < q) :
    (X:ℚ) * ((threshold X:ℚ) / (threshold X + 1))^2 * ratio (primorial (threshold X))
    ≤ q.totient := by
  let y := threshold X
  obtain ⟨hy,_,ht⟩ := cutoff X hX
  have hpos : (0:ℚ) < y := by exact_mod_cast hy
  change (X:ℚ) * ((y:ℚ) / (y + 1))^2 * ratio (primorial y) ≤ _
  rcases le_total q.primeFactors.card (y.primesLE.card+2) with hc|hc
  · rw [ratio_mul, mul_assoc]
    exact mul_le_mul (by exact_mod_cast hq.le) (sparse_lower hy hc)
      (mul_nonneg (sq_nonneg _) (ratio_nonneg _)) (by positivity)
  · refine le_trans ?_ (dense_lower hy (by omega : 0 < q) hc)
    have h : (X:ℚ) ≤ ((y:ℚ)+1)^2 * primorial y := by exact_mod_cast ht.le
    rw [ratio_mul (primorial y), ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (ratio_nonneg _)
    refine (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans_eq ?_
    field_simp
    exact mul_comm _ _

/-- Within a factor tending to one of the minimum possible full character count. -/
theorem near_optimal {X q : ℕ} (hX : 1 ≤ X) (hq : X < q) :
    ((next X).totient : ℚ) ≤ (1 + 1/(threshold X:ℚ))^3 * q.totient := by
  have hy : (0:ℚ) < threshold X := by exact_mod_cast (cutoff X hX).1
  refine (samples_upper X hX).2.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (samples_lower hX hq) (by positivity))
  field_simp
  exact le_rfl

theorem log_samples {X : ℕ} (hX : 1 ≤ X) :
    ((next X).totient : ℝ) * Real.log (↑(threshold X+1) : ℝ) ≤ next X := by
  refine (mul_le_mul_of_nonneg_left (log_add_one_le_harmonic (threshold X))
    (by positivity : 0 ≤ ((next X).totient : ℝ))).trans ?_
  exact_mod_cast (samples_upper X hX).1

theorem threshold_grows (y X : ℕ) (h : y * primorial y ≤ X) : y ≤ threshold X :=
  Nat.le_findGreatest (P:=fun t => t * primorial t ≤ X)
    ((Nat.le_mul_of_pos_right _ (primorial_pos y)).trans h) h

/-- The only extra finite input is the set of prime factors of the single modulus.
The nonunit candidates use this same set for all targets. -/
def identified {q : ℕ} [NeZero q] (U : DirichletCharacter ℂ q → ℂ) (a : ℕ) : Prop :=
  a ∈ q.primeFactors ∨
    (0 < a ∧ a.Coprime q ∧ ¬IsSquare a ∧ 323/324 < OneSample.query q U a)

def pairs {q : ℕ} [NeZero q] (U : DirichletCharacter ℂ q → ℂ) (N : ℕ) : Finset ℕ :=
  (range (N+1)).filter fun a => identified U a ∧ identified U (N-a)

lemma identified_iff {q a : ℕ} [NeZero q] {U : DirichletCharacter ℂ q → ℂ}
    (he : FullResidues.Budget q U) (ha : a < q) : identified U a ↔ a.Prime := by
  constructor
  · rintro (h|⟨hp,hu,ht⟩)
    · exact Nat.prime_of_mem_primeFactors h
    · exact (FullResidues.prime_iff_sq he hp ha hu).mp ht
  · intro hp
    by_cases hd : a ∣ q
    · exact Or.inl (hp.mem_primeFactors hd (NeZero.ne _))
    · have hu := hp.coprime_iff_not_dvd.mpr hd
      exact Or.inr ⟨hp.pos,hu,(FullResidues.prime_iff_sq he hp.pos ha hu).mpr hp⟩

theorem recover_all {q : ℕ} [NeZero q] {U : DirichletCharacter ℂ q → ℂ}
    (he : FullResidues.Budget q U) (N : ℕ) (hN : N < q) :
    pairs U N = (range (N+1)).filter fun a => a.Prime ∧ (N-a).Prime := by
  ext a
  simp only [pairs, mem_filter, mem_range]
  by_cases ha : a < N+1
  · rw [identified_iff he (by omega : a < q), identified_iff he (by omega : N-a < q)]
  · simp [ha]

instance chosen_ne_zero (X : ℕ) : NeZero (next X) := ⟨(Nat.lt_of_le_of_lt (Nat.zero_le X)
  (interval X).1).ne'⟩

/-- One batch recovers all pair sets through X and competes against every modulus > X. -/
theorem chosen {X : ℕ} (hX : 1 ≤ X) {U : DirichletCharacter ℂ (next X) → ℂ}
    (he : FullResidues.Budget (next X) U) :
    (∀ q : ℕ, X < q → ((next X).totient : ℚ) ≤ (1 + 1/(threshold X:ℚ))^3 * q.totient) ∧
    (∀ N ≤ X, pairs U N = (range (N+1)).filter fun a => a.Prime ∧ (N-a).Prime) :=
  ⟨fun _ hq => near_optimal hX hq, fun N hN => recover_all he N (hN.trans_lt (interval X).1)⟩

end SmoothModulus
