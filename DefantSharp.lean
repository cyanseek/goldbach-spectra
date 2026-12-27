/-
Sharpness at every largest prime. The construction is the untwisted
primorial case of Defant's Theorem 1. We also prove necessity for an
arbitrary prescribed repeated divisor no larger than the largest prime.
-/
module
public import DefantCube

@[expose] public section
open Finset

namespace Defant

variable {r p m q d n : ℕ}

def small (r p : ℕ) := p.primesLE.filter (r < ·)

def base (r p : ℕ) := ∏ a ∈ small r p, a

def weight (r q : ℕ) : ℚ := ((q-r:ℕ):ℚ) / q

theorem mem_small : q ∈ small r p ↔ q.Prime ∧ r < q ∧ q ≤ p := by
  rw [small, mem_filter, Nat.mem_primesLE]
  tauto

theorem base_support (r p : ℕ) : (base r p).primeFactors = small r p :=
  Nat.primeFactors_prod fun _ h => (mem_small.mp h).1

theorem base_pos (r p : ℕ) : 0 < base r p :=
  prod_pos fun _ h => (mem_small.mp h).1.pos

theorem support_B {n : ℕ} (hn : 0 < n) (hs : n.primeFactors = small r p) :
    B r n := by
  refine ⟨hn,fun q hq hd => ?_⟩
  exact (mem_small.mp (hs ▸ Nat.mem_primeFactors.mpr ⟨hq,hd,hn.ne'⟩ : q ∈ small r p)).2.1

theorem weight_pos (hrq : r < q) : 0 < weight r q := by
  have hq : 0 < q := by omega
  have hs : 0 < q-r := by omega
  unfold weight
  positivity

theorem weight_le_one (hrq : r < q) : weight r q ≤ 1 := by
  have hq : (0:ℚ) < q := by exact_mod_cast (show 0 < q by omega)
  exact (div_le_one hq).mpr (by exact_mod_cast Nat.sub_le q r)

theorem weight_mono (hrq : r < q) (hqp : q ≤ p) : weight r q ≤ weight r p := by
  have hq : 0 < (q:ℚ) := by exact_mod_cast (show 0 < q by omega)
  have hp : 0 < (p:ℚ) := by exact_mod_cast (show 0 < p by omega)
  rw [weight, weight, Nat.cast_sub hrq.le, Nat.cast_sub (hrq.le.trans hqp)]
  have hqp' : (q:ℚ) ≤ p := by exact_mod_cast hqp
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hqp' (Nat.cast_nonneg (α := ℚ) r)]

theorem split_prod (A C : Finset ℕ) (f : ℕ → ℚ) :
    (∏ a ∈ A, f a) = (∏ a ∈ A \ C, f a)*(∏ a ∈ A ∩ C, f a) := by
  rw [← prod_union (disjoint_sdiff_inter A C),sdiff_union_inter]

theorem product_step (A C : Finset ℕ) (f : ℕ → ℚ) {k h : ℚ}
    (hk : 0 ≤ k) (hh : 0 ≤ h)
    (ha : ∀ a ∈ A, 0 ≤ f a ∧ f a ≤ k)
    (hc : ∀ a ∈ C, a ∉ A → k ≤ f a)
    (hs : h*k^(A\C).card ≤ k^(C\A).card) :
    h*(∏ a ∈ A, f a) ≤ ∏ a ∈ C, f a := by
  have h1 : (∏ a ∈ A\C, f a) ≤ k^(A\C).card := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ h => (ha _ (mem_sdiff.mp h).1).1)
      (fun _ h => (ha _ (mem_sdiff.mp h).1).2)
  have h2 : k^(C\A).card ≤ ∏ a ∈ C\A, f a := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => hk) (fun _ h =>
      hc _ (mem_sdiff.mp h).1 (mem_sdiff.mp h).2)
  rw [split_prod A C, split_prod C A, inter_comm C A, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left h1 hh).trans (hs.trans h2))
    (prod_nonneg fun _ h => (ha _ (mem_inter.mp h).1).1)

theorem product_value (r : ℕ) (A : Finset ℕ) (ha : ∀ a ∈ A, a.Prime) :
    (∏ a ∈ A, ((a-r:ℕ):ℚ)) = ((∏ a ∈ A, a:ℕ):ℚ)*(∏ a ∈ A, weight r a) := by
  rw [Nat.cast_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun a h => ?_
  have ha0 : (a:ℚ) ≠ 0 := by exact_mod_cast (ha a h).ne_zero
  rw [weight]
  field_simp

theorem base_value (r p : ℕ) :
    S r (base r p) = ∏ a ∈ small r p, ((a-r:ℕ):ℚ) := by
  rw [S, base_support, product_value r _ (fun _ h => (mem_small.mp h).1)]
  rfl

theorem support_cost (r : ℕ) (hm : 0 < m) :
    (∏ a ∈ m.primeFactors, ((a-r:ℕ):ℚ)) ≤ S r m := by
  rw [product_value r _ (fun _ h => Nat.prime_of_mem_primeFactors h), S]
  refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun _ _ => by unfold weight; positivity)
  exact_mod_cast Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)

theorem density_floor (hrp : r < p) (hm : B r m)
    (hcard : m.primeFactors.card ≤ (small r p).card) :
    (∏ a ∈ small r p, weight r a) ≤ ∏ a ∈ m.primeFactors, weight r a := by
  have h := weight_pos hrp
  have hi : (m.primeFactors \ small r p).card ≤ (small r p \ m.primeFactors).card := by
    rw [card_sdiff,card_sdiff,inter_comm]
    omega
  rw [← one_mul (∏ a ∈ small r p, weight r a)]
  refine product_step _ _ _ h.le zero_le_one ?_ ?_ ?_
  · intro a ha
    obtain ⟨_,hra,hap⟩ := mem_small.mp ha
    exact ⟨(weight_pos hra).le,weight_mono hra hap⟩
  · intro a ha hna
    obtain ⟨hpa,hda,_⟩ := Nat.mem_primeFactors.mp ha
    exact weight_mono hrp (le_of_not_ge fun hh =>
      hna (mem_small.mpr ⟨hpa,hm.2 a hpa hda,hh⟩))
  rw [one_mul]
  exact pow_le_pow_of_le_one h.le (weight_le_one hrp) hi

theorem support_floor (hd : B r d) (hm : B r m)
    (hcard : (small r p).card < m.primeFactors.card)
    (hgap : ∀ q : ℕ, q.Prime → p < q → d+r < q) :
    (d:ℚ)*S r (base r p) < S r m := by
  let c := max (p-r) (d+1)
  have hc : d+1 ≤ c := le_max_right _ _
  have hc' : p-r ≤ c := le_max_left _ _
  have hd0 := hd.1
  have hc0 : (1:ℚ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
  have hpos : 0 < S r (base r p) := by
    rw [base_value]
    exact prod_pos fun a ha => by exact_mod_cast Nat.sub_pos_of_lt (mem_small.mp ha).2.1
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_right
    (show (d:ℚ) < c by exact_mod_cast (show d < c by omega)) hpos)
  apply le_trans _ (support_cost r hm.1)
  rw [base_value]
  refine product_step _ _ _ (k := (c:ℚ)) (by positivity) (by positivity) ?_ ?_ ?_
  · intro a ha
    have hap := (mem_small.mp ha).2.2
    exact ⟨by positivity,by exact_mod_cast (show a-r ≤ c by omega)⟩
  · intro a ha hna
    obtain ⟨hpa,hda,_⟩ := Nat.mem_primeFactors.mp ha
    have hpa' : p < a := lt_of_not_ge fun hh =>
      hna (mem_small.mpr ⟨hpa,hm.2 a hpa hda,hh⟩)
    have hda' := hgap a hpa hpa'
    exact_mod_cast (show c ≤ a-r by unfold c; omega)
  rw [← pow_succ']
  apply pow_le_pow_right₀ hc0
  have h1 := card_sdiff_add_card_inter (small r p) m.primeFactors
  have h2 := card_sdiff_add_card_inter m.primeFactors (small r p)
  rw [inter_comm] at h2
  omega

theorem base_multiple_support (hd : B r d) (hdp : d ≤ p) :
    (d * base r p).primeFactors = small r p := by
  rw [Nat.primeFactors_mul hd.1.ne' (base_pos r p).ne', base_support]
  refine union_eq_right.mpr fun q hq => ?_
  obtain ⟨hp, hqd, _⟩ := Nat.mem_primeFactors.mp hq
  exact mem_small.mpr ⟨hp, hd.2 q hp hqd, (Nat.le_of_dvd hd.1 hqd).trans hdp⟩

theorem base_largest (hp : p.Prime) (hrp : r < p) (hd : B r d)
    (hdp : d ≤ p) : Largest p (d*base r p) := by
  have hs := base_multiple_support hd hdp
  have hpos := Nat.mul_pos hd.1 (base_pos r p)
  refine ⟨hp,Nat.dvd_of_mem_primeFactors ?_, fun q hq hqd => ?_⟩
  · rw [hs]
    exact mem_small.mpr ⟨hp,hrp,le_rfl⟩
  · have hmem := Nat.mem_primeFactors.mpr ⟨hq,hqd,hpos.ne'⟩
    rw [hs] at hmem
    exact (mem_small.mp hmem).2.2

theorem base_record (hrp : r < p) (hd : B r d) (hdp : d ≤ p)
    (hgap : ∀ q : ℕ, q.Prime → p < q → d+r < q) :
    F r (d*base r p) := by
  have hs := base_multiple_support hd hdp
  refine ⟨support_B (Nat.mul_pos hd.1 (base_pos r p)) hs,fun m hm hbm => ?_⟩
  rcases le_or_gt m.primeFactors.card (small r p).card with h | h
  · have hu := density_floor hrp hbm h
    have hpos : 0 < ∏ a ∈ small r p, weight r a :=
      prod_pos fun _ ha => weight_pos (mem_small.mp ha).2.1
    rw [S, hs, S]
    exact (mul_lt_mul_of_pos_right (show ((d*base r p : ℕ):ℚ) < m by exact_mod_cast hm)
      hpos).trans_le (mul_le_mul_of_nonneg_left hu (by positivity))
  have h1 := support_floor hd hbm h hgap
  rwa [S,base_support,← mul_assoc,← Nat.cast_mul,← hs] at h1

/-- Removing d from n leaves every prime factor of d still present. -/
def Repeated (d n : ℕ) : Prop :=
  ∃ b : ℕ, n = d*b ∧ d.primeFactors ⊆ b.primeFactors

theorem repeated_necessary (hn : F r n) (hp : Largest p n) (hdp : d ≤ p)
    (hrep : Repeated d n) :
    B r d ∧ ∀ q : ℕ, q.Prime → p < q → d+r < q := by
  obtain ⟨b,rfl,hsub⟩ := hrep
  have hd := hn.1.of_dvd (dvd_mul_right d b)
  have hb := hn.1.of_dvd (dvd_mul_left b d)
  refine ⟨hd,fun q hq hpq => ?_⟩
  have hrq := (hn.1.2 p hp.1 hp.2.1).trans hpq
  have hbig := Nat.mul_lt_mul_of_pos_right (hdp.trans_lt hpq) hb.1
  have hlt := hn.2 _ hbig ((B.prime hq hrq).mul hb)
  have he : S r (d*b) = d*S r b := by
    rw [S, S, Nat.primeFactors_mul hd.1.ne' hb.1.ne', union_eq_right.mpr hsub,
      Nat.cast_mul, mul_assoc]
  rw [he, S_new r hq hb.1 (hp.not_dvd hq hpq (dvd_mul_left _ _))] at hlt
  have hdq : d < q-r := by exact_mod_cast lt_of_mul_lt_mul_right hlt (S_nonneg _ _)
  omega

/-- Exact feasibility criterion for a prescribed repeated divisor d ≤ p. -/
theorem repeated_iff (hp : p.Prime) (hrp : r < p) (hdp : d ≤ p) :
    (∃ n : ℕ, F r n ∧ Largest p n ∧ Repeated d n) ↔
      B r d ∧ ∀ q : ℕ, q.Prime → p < q → d+r < q := by
  constructor
  · rintro ⟨n,hn,hl,hrep⟩
    exact repeated_necessary hn hl hdp hrep
  rintro ⟨hd,hgap⟩
  refine ⟨d*base r p,base_record hrp hd hdp hgap,base_largest hp hrp hd hdp,
    base r p,rfl,?_⟩
  rw [base_support]
  intro q hq
  obtain ⟨hq',hqd,_⟩ := Nat.mem_primeFactors.mp hq
  exact mem_small.mpr ⟨hq',hd.2 q hq' hqd,(Nat.le_of_dvd hd.1 hqd).trans hdp⟩

theorem repeated_prime_iff (hp : p.Prime) (hn : 0 < n) :
    Repeated p n ↔ p^2 ∣ n := by
  constructor
  · rintro ⟨b,rfl,hsub⟩
    rw [hp.primeFactors,singleton_subset_iff] at hsub
    rw [sq]
    exact mul_dvd_mul_left _ (Nat.dvd_of_mem_primeFactors hsub)
  rintro ⟨b,rfl⟩
  have h0 : b ≠ 0 := fun h => by simp [h] at hn
  refine ⟨p*b,by ring,?_⟩
  rw [Nat.primeFactors_mul hp.ne_zero h0]
  exact subset_union_left

theorem base_squarefree (r p : ℕ) : Squarefree (base r p) := by
  have hd : base r p ∣ primorial p := by
    rw [base, primorial_eq_prod_primesLE]
    exact prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)
  rw [Nat.squarefree_iff_prime_squarefree]
  exact fun a ha h => (Nat.squarefree_iff_prime_squarefree.mp (squarefree_primorial p) a ha)
    (h.trans hd)

/-- A record with the largest prime appearing exactly once is always possible. -/
theorem exponent_one (hp : p.Prime) (hrp : r < p) :
    ∃ n : ℕ, F r n ∧ Largest p n ∧ ¬ p^2 ∣ n := by
  have h1 : B r 1 := ⟨by decide,fun q hq hd => (hq.not_dvd_one hd).elim⟩
  have hle := hp.one_lt.le
  have hgap : ∀ q : ℕ, q.Prime → p < q → 1+r < q := fun _ _ h => by omega
  refine ⟨1*base r p,base_record hrp h1 hle hgap,base_largest hp hrp h1 hle,?_⟩
  rw [one_mul,sq]
  exact Nat.squarefree_iff_prime_squarefree.mp (base_squarefree r p) p hp

/-- Sharpness at exactly exponent two, for each prime and each order.
This criterion has no analytic or computational input. -/
theorem exponent_two_iff (hp : p.Prime) (hrp : r < p) :
    (∃ n : ℕ, F r n ∧ Largest p n ∧ p^2 ∣ n ∧ ¬ p^3 ∣ n) ↔
      ∀ q : ℕ, q.Prime → p < q → p+r < q := by
  constructor
  · rintro ⟨n,hn,hl,h2,_⟩
    exact (repeated_necessary hn hl le_rfl ((repeated_prime_iff hp hn.1.1).mpr h2)).2
  intro hgap
  have hm := B.prime hp hrp
  refine ⟨p*base r p,base_record hrp hm le_rfl hgap,base_largest hp hrp hm le_rfl,?_,?_⟩
  · rw [sq]
    exact mul_dvd_mul_left _ (Nat.dvd_of_mem_primeFactors (by
      rw [base_support]
      exact mem_small.mpr ⟨hp,hrp,le_rfl⟩))
  rw [pow_succ' p 2, Nat.mul_dvd_mul_iff_left hp.pos, sq]
  exact Nat.squarefree_iff_prime_squarefree.mp (base_squarefree r p) p hp

theorem square_largest_iff (hp : p.Prime) (hrp : r < p) :
    (∃ n : ℕ, F r n ∧ Largest p n ∧ p^2 ∣ n) ↔
      ∀ q : ℕ, q.Prime → p < q → p+r < q := by
  constructor
  · rintro ⟨n,hn,hl,h2⟩
    exact (repeated_necessary hn hl le_rfl ((repeated_prime_iff hp hn.1.1).mpr h2)).2
  intro hgap
  obtain ⟨n,hn,hl,h2,_⟩ := (exponent_two_iff hp hrp).mpr hgap
  exact ⟨n,hn,hl,h2⟩

/-- A factorial produces a prime gap longer than r beyond any cutoff. -/
theorem gaps_unbounded (r y : ℕ) :
    ∃ p : ℕ, p.Prime ∧ y < p ∧ r < p ∧ ∀ q : ℕ, q.Prime → p < q → p+r < q := by
  obtain ⟨b,hb,hb0,_⟩ := Nat.exists_prime_lt_and_le_two_mul (r+y+1) (by omega)
  let T := (b.factorial+1).primesLE
  have hbT : b ∈ T := Nat.mem_primesLE.mpr
    ⟨(Nat.self_le_factorial b).trans (Nat.le_succ b.factorial),hb⟩
  have ht : T.Nonempty := ⟨b,hbT⟩
  let p := T.max' ht
  have hbp : b ≤ p := le_max' T b hbT
  obtain ⟨hp1,hp⟩ := Nat.mem_primesLE.mp (show p ∈ T from max'_mem T ht)
  refine ⟨p,hp,by omega,by omega,fun q hq hpq => ?_⟩
  have hq1 : b.factorial+1 < q := by
    by_contra! h
    exact hpq.not_ge (le_max' T q (Nat.mem_primesLE.mpr ⟨h,hq⟩))
  by_contra! h
  let j := q-b.factorial
  have h2 : 2 ≤ j := by unfold j; omega
  have h3 : j ≤ b := by unfold j; omega
  have hd : j ∣ b.factorial := Nat.dvd_factorial (by omega) h3
  have hdq : j ∣ q := by
    have he : q = b.factorial+j := by unfold j; omega
    rw [he]
    exact dvd_add hd (dvd_refl _)
  rcases (Nat.dvd_prime hq).mp hdq with h1 | h2'
  · omega
  have hpos := Nat.factorial_pos b
  unfold j at h2'
  omega

/-- For every fixed order the exponent two is attained at unbounded largest primes. -/
theorem unbounded_exponent_two (r y : ℕ) :
    ∃ p n : ℕ, y < p ∧ F r n ∧ Largest p n ∧ p^2 ∣ n ∧ ¬ p^3 ∣ n := by
  obtain ⟨p,hp,hyp,hrp,hgap⟩ := gaps_unbounded r y
  obtain ⟨n,hn⟩ := (exponent_two_iff hp hrp).mpr hgap
  exact ⟨p,n,hyp,hn⟩

end Defant
