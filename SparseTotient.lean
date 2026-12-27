module

public import SmoothModulus

/-! # Stability of primorial comparison for sparsely totient integers -/
@[expose] public section
noncomputable section
open Nat Finset SmoothModulus
open scoped Classical

namespace SparseTotient

/-- Strict future minima of Euler's totient. -/
def Record (n : ℕ) : Prop := 0 < n ∧ ∀ m : ℕ, n < m → n.totient < m.totient

/-- The only local comparison needed. -/
def Local (n : ℕ) : Prop := 0 < n ∧ n.totient < (SmoothModulus.next n).totient

theorem Record.localize {n : ℕ} (h : Record n) : Local n := ⟨h.1,h.2 _ (interval n).1⟩

def r (y : ℕ) : ℚ := y / ((y:ℚ)+1)
def missed (n y : ℕ) := y.primesLE \ n.primeFactors
def extra (n y : ℕ) := n.primeFactors \ y.primesLE

variable {n y p : ℕ}

lemma rpos (hy : 1 ≤ y) : 0 < r y := by unfold r; positivity
lemma rlt (y : ℕ) : r y < 1 := (div_lt_one (by positivity : (0:ℚ)<y+1)).mpr (by linarith)

lemma dpos (hp : p.Prime) : 0 < density p := by
  unfold density
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))

lemma ratiopos (n : ℕ) : 0 < ratio n :=
  prod_pos fun _ h => dpos (Nat.prime_of_mem_primeFactors h)

lemma ml (hp : p ∈ missed n y) : p.Prime ∧ p ≤ y :=
  (Nat.mem_primesLE.mp (mem_sdiff.mp hp).1).symm

lemma el (hp : p ∈ extra n y) : p.Prime ∧ y+1 ≤ p := by
  have h := Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1
  exact ⟨h, Nat.lt_of_not_ge fun hh => (mem_sdiff.mp hp).2 (Nat.mem_primesLE.mpr ⟨hh,h⟩)⟩

theorem local_ratio (hn : Local n) (hy : y = threshold n) :
    ratio n * r y < ratio (primorial y) := by
  subst y
  have ht := (cutoff n hn.1).1
  have hpos : (0:ℚ) < n := by exact_mod_cast hn.1
  have hle : (n:ℚ) * ratio n < (n:ℚ) * (1 + 1 / (threshold n : ℚ)) *
      ratio (primorial (threshold n)) := by
    rw [← ratio_mul]
    exact lt_of_lt_of_le (by exact_mod_cast hn.2) (samples_upper n hn.1).2
  rw [mul_assoc] at hle
  have h := mul_lt_mul_of_pos_right ((mul_lt_mul_iff_right₀ hpos).mp hle) (rpos ht)
  refine h.trans_eq ?_
  unfold r
  have : (0:ℚ) < threshold n := by exact_mod_cast ht
  field_simp

lemma density_compare (hy : 1 ≤ y) (n : ℕ) :
    ratio (primorial y) * r y ^ n.primeFactors.card ≤
      ratio n * r y ^ y.primesLE.card := by
  have h := compare_products y.primesLE n.primeFactors density (r y) (rpos hy).le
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
  simpa only [ratio, primeFactors_primorial] using h

lemma radical_compare (y n : ℕ) :
    (primorial y : ℚ) * ((y:ℚ)+1)^n.primeFactors.card ≤
      (∏ p ∈ n.primeFactors, (p:ℚ)) * ((y:ℚ)+1)^y.primesLE.card := by
  rw [primorial_eq_prod_primesLE, Nat.cast_prod]
  refine compare_products _ _ _ _ (by positivity) (by intros; positivity) ?_ ?_
  · intro p hp
    exact_mod_cast (Nat.mem_primesLE.mp hp).1.trans (Nat.le_succ y)
  · intro p hp hny
    exact_mod_cast Nat.lt_of_not_ge (fun hx => hny
      (Nat.mem_primesLE.mpr ⟨hx,Nat.prime_of_mem_primeFactors hp⟩))

/-- The number of distinct primes lies in two consecutive slots. -/
theorem counts (hn : Local n) (hy : y = threshold n) :
    y.primesLE.card ≤ n.primeFactors.card ∧
    n.primeFactors.card ≤ y.primesLE.card + 1 := by
  have hc := cutoff n hn.1
  rw [← hy] at hc
  have hp := rpos hc.1
  constructor
  · by_contra! h
    have h1 := local_ratio hn hy
    have h2 := density_compare hc.1 n
    have h3 := pow_le_pow_of_le_one hp.le (rlt y).le
      (show n.primeFactors.card+1 ≤ y.primesLE.card by omega)
    have h4 := h2.trans (mul_le_mul_of_nonneg_left h3 (ratio_nonneg n))
    rw [pow_succ, ← mul_assoc, mul_right_comm (ratio n)] at h4
    exact (not_le_of_gt h1) ((mul_le_mul_iff_left₀ (pow_pos hp n.primeFactors.card)).mp h4)
  · by_contra! h
    have hr := radical_compare y n
    have h3 := pow_le_pow_right₀ (by simp : (1:ℚ) ≤ y+1)
      (show y.primesLE.card+2 ≤ n.primeFactors.card by omega)
    have hrad : (∏ p ∈ n.primeFactors, (p:ℚ)) ≤ n := by
      rw [← Nat.cast_prod]
      exact_mod_cast Nat.le_of_dvd hn.1 (Nat.prod_primeFactors_dvd n)
    have h4 := (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α:=ℚ) (primorial y))).trans
      (hr.trans (mul_le_mul_of_nonneg_right hrad (by positivity)))
    rw [pow_add, ← mul_assoc, mul_right_comm (primorial y : ℚ)] at h4
    have h5 := (mul_le_mul_iff_left₀ (by positivity : (0:ℚ)< (y+1:ℚ)^y.primesLE.card)).mp h4
    rw [mul_comm] at h5
    exact (not_le_of_gt hc.2.2) (by exact_mod_cast h5)


def loss (y p : ℕ) : ℚ := r y / density p
def gain (y p : ℕ) : ℚ := density p / r y

def penalty (n y : ℕ) : ℚ :=
  (∏ p ∈ missed n y, loss y p) * (∏ p ∈ extra n y, gain y p)

lemma penalty_eq (hn : Local n) (hy : y = threshold n) :
    penalty n y * ratio (primorial y) * r y ^ n.primeFactors.card =
      ratio n * r y ^ y.primesLE.card := by
  have hp := (show 1 ≤ y by rw [hy]; exact (cutoff n hn.1).1)
  have hr := rpos hp
  let T := y.primesLE
  let S := n.primeFactors
  let I := T ∩ S
  have hi : I ⊆ T := inter_subset_left
  have hj : I ⊆ S := inter_subset_right
  have hu : T \ I = missed n y := by ext x; simp [missed,I,T,S]
  have hv : S \ I = extra n y := by ext x; simp [extra,I,T,S]
  have hT : (T \ I).card + I.card = T.card := card_sdiff_add_card_eq_card hi
  have hS : (S \ I).card + I.card = S.card := card_sdiff_add_card_eq_card hj
  have hD : 0 < ∏ p ∈ T \ I, density p :=
    prod_pos fun _ h => dpos (Nat.mem_primesLE.mp (mem_sdiff.mp h).1).2
  unfold penalty ratio loss gain
  rw [primeFactors_primorial, ← hu, ← hv, prod_div_distrib,prod_div_distrib,
    prod_const,prod_const]
  change _ * (∏ p ∈ T, density p) * r y ^ S.card = (∏ p ∈ S, density p) * r y ^ T.card
  rw [← prod_sdiff hi, ← prod_sdiff hj, ← hT, ← hS, pow_add, pow_add]
  field_simp

lemma loss_one (hp : p ∈ missed n y) : 1 ≤ loss y p := by
  have h := ml hp
  apply (one_le_div (dpos h.1)).mpr
  have h0 : (0 : ℚ) < p := by exact_mod_cast h.1.pos
  have h1 : (p:ℚ) ≤ y := by exact_mod_cast h.2
  unfold density r
  field_simp
  linarith

lemma gain_one (hy : 1 ≤ y) (hp : p ∈ extra n y) : 1 ≤ gain y p := by
  have h := el hp
  apply (one_le_div (rpos hy)).mpr
  have h0 : (0 : ℚ) < p := by exact_mod_cast h.1.pos
  have h1 : (y:ℚ) + 1 ≤ p := by exact_mod_cast h.2
  unfold density r
  field_simp
  linarith

/-- A multiplicative budget for all changes of support, using one comparison. -/
theorem penalty_lt (hn : Local n) (hy : y = threshold n) :
    penalty n y < (1 + 1/(y:ℚ))^2 := by
  have ht := (show 1 ≤ y by rw [hy]; exact (cutoff n hn.1).1)
  have hu : (0:ℚ) < y := by exact_mod_cast ht
  have hr := rpos ht
  have hc := (counts hn hy).2
  have h0 : 0 ≤ penalty n y := mul_nonneg
    (prod_nonneg fun _ h => zero_le_one.trans (loss_one h))
    (prod_nonneg fun _ h => zero_le_one.trans (gain_one ht h))
  have h1 := pow_le_pow_of_le_one hr.le (rlt y).le hc
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg h0 (ratio_nonneg (primorial y)))
  rw [penalty_eq hn hy, pow_succ, ← mul_assoc,
    mul_right_comm (penalty n y * ratio (primorial y))] at h2
  have h3 := (mul_le_mul_iff_left₀ (pow_pos hr y.primesLE.card)).mp h2
  have h4 := (mul_le_mul_of_nonneg_right h3 hr.le).trans_lt (local_ratio hn hy)
  have h5 : penalty n y * (r y)^2 < 1 := by
    apply (mul_lt_mul_iff_left₀ (ratiopos (primorial y))).mp
    rw [one_mul]
    convert h4 using 1
    ring
  have hid : (1 + 1/(y:ℚ))^2 * (r y)^2 = 1 := by
    unfold r
    field_simp
  apply (mul_lt_mul_iff_left₀ (pow_pos hr 2)).mp
  rwa [hid]

lemma sum_cost (s : Finset ℕ) (f : ℕ → ℚ) (h : ∀ p ∈ s, 1 ≤ f p) :
    1 + ∑ p ∈ s, (f p-1) ≤ ∏ p ∈ s, f p := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs : ∀ p ∈ s, 1 ≤ f p := fun p hp => h p (mem_insert.mpr (.inr hp))
    have h1 := h a (mem_insert_self ..)
    have h3 : 1 ≤ ∏ p ∈ s, f p := Finset.one_le_prod₀ hs
    rw [prod_insert ha, sum_insert ha]
    nlinarith [ih hs, mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h3)]

lemma total_cost (hn : Local n) (hy : y = threshold n) :
    (∑ p ∈ missed n y, (loss y p-1)) + (∑ p ∈ extra n y, (gain y p-1)) <
      (1 + 1/(y:ℚ))^2 - 1 := by
  have ht : 1 ≤ y := by rw [hy]; exact (cutoff n hn.1).1
  have ha := sum_cost (missed n y) (loss y) (fun _ h => loss_one h)
  have hb := sum_cost (extra n y) (gain y) (fun _ h => gain_one ht h)
  have h1 : 1 ≤ ∏ p ∈ missed n y, loss y p := Finset.one_le_prod₀ (fun _ h => loss_one h)
  have h2 : 1 ≤ ∏ p ∈ extra n y, gain y p := Finset.one_le_prod₀ (fun _ h => gain_one ht h)
  have h := penalty_lt hn hy
  unfold penalty at h
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]


def distance (n y : ℕ) : ℕ :=
  (∑ p ∈ missed n y, (y + 1 - p)) +
  ∑ p ∈ extra n y, min (p-(y+1)) (y+1)

lemma missed_cost (hy : 1 ≤ y) (hp : p ∈ missed n y) :
    ((y + 1 - p : ℕ) : ℚ) ≤ 2 * y * ((y:ℚ)+1) * (loss y p - 1) := by
  have hh := ml hp
  have h0 : (1:ℚ) < p := by exact_mod_cast hh.1.one_lt
  have h1 : (p:ℚ) ≤ y := by exact_mod_cast hh.2
  have h2 : (0:ℚ) < p := by linarith
  have h3 : (0:ℚ) < y := by exact_mod_cast hy
  have h4 : (0:ℚ) < (p:ℚ)-1 := by linarith
  rw [Nat.cast_sub (hh.2.trans (Nat.le_succ _)), Nat.cast_succ]
  unfold loss r density
  field_simp
  nlinarith [mul_nonneg (by linarith : (0:ℚ) ≤ y+1-p) (by linarith : (0:ℚ) ≤ 2*y-(p-1:ℚ))]

lemma extra_cost (hy : 1 ≤ y) (hp : p ∈ extra n y) :
    ((min (p-(y+1)) (y+1) : ℕ) : ℚ) ≤ 2 * y * ((y:ℚ)+1) * (gain y p - 1) := by
  have hh := el hp
  have h0 : (0:ℚ) < p := by exact_mod_cast hh.1.pos
  have h1 : (y:ℚ)+1 ≤ p := by exact_mod_cast hh.2
  have h2 : (0:ℚ) < y := by exact_mod_cast hy
  rw [Nat.cast_min, Nat.cast_sub hh.2, Nat.cast_add, Nat.cast_one]
  unfold gain r density
  rcases le_total (p:ℚ) (2*(y+1)) with h|h
  · rw [min_eq_left (by linarith)]
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h)]
  · rw [min_eq_right (by linarith)]
    field_simp
    nlinarith [mul_nonneg (by positivity : (0:ℚ) ≤ y+1) (sub_nonneg.mpr h)]

/-- Total truncated displacement, in integer units, from a primorial. -/
theorem distance_bound (hn : Local n) (hy : y = threshold n) :
    distance n y < 6 * (y + 1) := by
  have ht : 1 ≤ y := by rw [hy]; exact (cutoff n hn.1).1
  have hy' : (1:ℚ) ≤ y := by exact_mod_cast ht
  let K := 2 * (y:ℚ) * (y+1)
  have hb : (distance n y : ℚ) ≤ K *
      ((∑ p ∈ missed n y, (loss y p-1)) + ∑ p ∈ extra n y, (gain y p-1)) := by
    rw [distance, Nat.cast_add, Nat.cast_sum, Nat.cast_sum, mul_add, mul_sum, mul_sum]
    exact add_le_add (sum_le_sum fun _ hp => missed_cost ht hp)
      (sum_le_sum fun _ hp => extra_cost ht hp)
  have hu : K * ((1 + 1/(y:ℚ))^2 - 1) ≤ 6 * ((y:ℚ) + 1) := by
    have hpos : (0:ℚ) < y := by linarith
    unfold K
    field_simp
    nlinarith
  have he := (hb.trans_lt (mul_lt_mul_of_pos_left (total_cost hn hy)
    (by unfold K; positivity : 0 < K))).trans_le hu
  exact_mod_cast he

/-- A positive integer which wins this one comparison has few repeated factors. -/
theorem repeated (hn : Local n) (hy : y = threshold n) :
    n < (y+1)^2 * ∏ p ∈ n.primeFactors, p := by
  have h := radical_compare y n
  have h1 := (counts hn hy).1
  have h2 := pow_le_pow_right₀ (by simp : (1:ℚ) ≤ y+1) h1
  have h3 := (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℚ) (primorial y))).trans h
  have h4 := (mul_le_mul_iff_left₀ (by positivity : (0:ℚ)< (y+1:ℚ)^y.primesLE.card)).mp h3
  rw [← Nat.cast_prod] at h4
  have h5 : primorial y ≤ ∏ p ∈ n.primeFactors, p := by exact_mod_cast h4
  have h6 := (cutoff n hn.1).2.2
  rw [← hy] at h6
  exact h6.trans_le (Nat.mul_le_mul_left _ h5)


/-- Any missing prime must lie above an explicit threshold. -/
theorem missing_bound (hn : Local n) (hy : y = threshold n)
    (hp : p.Prime) (hd : ¬p ∣ n) : y + 1 < 3 * p := by
  have ht : 1 ≤ y := by rw [hy]; exact (cutoff n hn.1).1
  have hp2 := hp.two_le
  by_cases hpy : p ≤ y
  · have hmem : p ∈ missed n y := mem_sdiff.mpr
      ⟨Nat.mem_primesLE.mpr ⟨hpy,hp⟩, fun h => hd (Nat.mem_primeFactors.mp h).2.1⟩
    have hu := total_cost hn hy
    have ha : loss y p - 1 ≤ ∑ t ∈ missed n y, (loss y t-1) :=
      single_le_sum (f:=fun t => loss y t-1)
        (fun _ h => sub_nonneg.mpr (loss_one h)) hmem
    have hb : 0 ≤ ∑ t ∈ extra n y, (gain y t-1) :=
      sum_nonneg fun _ h => sub_nonneg.mpr (gain_one ht h)
    have h : r y / density p < (1 + 1/(y:ℚ))^2 := by
      change loss y p < _
      linarith
    have hr := rpos ht
    have he : r y ^ 3 < density p := by
      have hm := mul_lt_mul_of_pos_right ((div_lt_iff₀ (dpos hp)).mp h)
        (pow_pos hr 2)
      have hid : (1 + 1/(y:ℚ))^2 * density p * r y ^ 2 = density p := by
        have : (0:ℚ) < y := by exact_mod_cast ht
        unfold r
        field_simp
      rw [hid] at hm
      convert hm using 1
      ring
    have hf : 3*r y - 2 < density p := by
      nlinarith [mul_nonneg (sq_nonneg (1-r y)) (show 0 ≤ r y+2 by linarith)]
    have h0 : (0:ℚ) < p := by exact_mod_cast hp.pos
    unfold density r at hf
    field_simp at hf
    have hrat : (y:ℚ)+1 < 3*p := by linarith
    exact_mod_cast hrat
  · omega

theorem forced_divisor (hn : Local n) (hp : p.Prime)
    (h : (3*p-1) * primorial (3*p-1) ≤ n) : p ∣ n := by
  by_contra hd
  have hx := threshold_grows (3*p-1) n h
  have hy := missing_bound hn rfl hp hd
  omega

end SparseTotient
