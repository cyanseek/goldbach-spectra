module

public import RecordPreserve

/-!
# Forcing a true record without changing the first k moments

This file treats all larger competitors with totient no larger than that
of the starting number. It proves equality of their prime counts, bounds
their distance to the common primorial, and selects a strict future minimum.
-/

@[expose] public section
noncomputable section

open Finset

namespace RecordMoments

def rad (n : ℕ) := ∏ p ∈ n.primeFactors, p

def reduced (n : ℕ) := ∏ p ∈ n.primeFactors, (p-1)

def density (n : ℕ) : ℝ := (n.totient:ℝ) / n

def localFactor (p : ℕ) : ℝ := ((p:ℝ)-1)/p

lemma rad_pos (n : ℕ) : 0 < rad n :=
  prod_pos fun _ h => (Nat.prime_of_mem_primeFactors h).pos

lemma reduced_pos (n : ℕ) : 0 < reduced n :=
  prod_pos fun _ h => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors h).one_lt

lemma rad_primorial (Y : ℕ) : rad (primorial Y) = primorial Y := by
  rw [rad, primeFactors_primorial, primorial_eq_prod_primesLE]

lemma reduced_primorial (Y : ℕ) : reduced (primorial Y) = (primorial Y).totient := by
  have h : (primorial Y).totient * rad (primorial Y) =
      primorial Y * reduced (primorial Y) := Nat.totient_mul_prod_primeFactors _
  rw [rad_primorial, mul_comm] at h
  exact (Nat.eq_of_mul_eq_mul_left (primorial_pos Y) h).symm

lemma reduced_le {n : ℕ} (hn : 0 < n) : reduced n ≤ n.totient := by
  have h : n.totient * rad n = n * reduced n := Nat.totient_mul_prod_primeFactors n
  have hu : rad n ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  exact Nat.le_of_mul_le_mul_left (by rw [← h, mul_comm]; exact Nat.mul_le_mul_right _ hu) hn

lemma density_pos {n : ℕ} (hn : 0 < n) : 0 < density n :=
  div_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hn)) (Nat.cast_pos.mpr hn)

lemma density_prod {n : ℕ} (hn : 0 < n) :
    density n = ∏ p ∈ n.primeFactors, localFactor p := by
  have he : (n.totient:ℝ) * rad n = (n:ℝ) * reduced n := by
    exact_mod_cast Nat.totient_mul_prod_primeFactors n
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hr : (0:ℝ) < rad n := Nat.cast_pos.mpr (rad_pos n)
  have hf : (reduced n:ℝ) = ∏ p ∈ n.primeFactors, ((p:ℝ)-1) := by
    rw [reduced, Nat.cast_prod]
    exact prod_congr rfl fun p hi =>
      (Nat.cast_sub (Nat.prime_of_mem_primeFactors hi).one_le).trans (by norm_num)
  unfold localFactor density
  rw [prod_div_distrib, ← hf, ← Nat.cast_prod]
  exact (div_eq_div_iff hp.ne' hr.ne').mpr (he.trans (mul_comm _ _))

variable {Y n u : ℕ}

lemma extra_data {p : ℕ} (h : p ∈ n.primeFactors \ Y.primesLE) :
    Y < p ∧ p.Prime := by
  obtain ⟨hm,ht⟩ := mem_sdiff.mp h
  have hp := Nat.prime_of_mem_primeFactors hm
  exact ⟨lt_of_not_ge fun hl => ht (Nat.mem_primesLE.mpr ⟨hl,hp⟩), hp⟩

lemma positive_factor {p : ℕ} (hp : 1 < p) : 0 < localFactor p := by
  have hh : (1:ℝ) < p := by exact_mod_cast hp
  exact div_pos (by linarith) (by linarith)

lemma factor_monotone {p q : ℕ} (hp : 1 < p) (hpq : p ≤ q) :
    localFactor p ≤ localFactor q := by
  have h₁ : (1:ℝ) < p := by exact_mod_cast hp
  have h₂ : (p:ℝ) ≤ q := by exact_mod_cast hpq
  rw [localFactor, localFactor, div_le_div_iff₀ (by linarith) (by linarith)]
  linarith

lemma normalized (Y n : ℕ) (f : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (hp : ∀ p ∈ Y.primesLE, 0 < f p)
    (h₁ : ∀ p ∈ Y.primesLE, f p ≤ c)
    (h₂ : ∀ p ∈ n.primeFactors \ Y.primesLE, c ≤ f p) :
    (∏ p ∈ Y.primesLE, f p) * c^n.primeFactors.card ≤
      (∏ p ∈ n.primeFactors, f p) * c^Y.primesLE.card := by
  let g (p : ℕ) := f p / c
  let I := n.primeFactors ∩ Y.primesLE
  have hi : 0 ≤ ∏ p ∈ I, g p :=
    prod_nonneg fun p h => (div_pos (hp p (mem_inter.mp h).2) hc).le
  have hm : ∏ p ∈ Y.primesLE \ n.primeFactors, g p ≤ 1 :=
    prod_le_one₀ (fun p h => (div_pos (hp p (mem_sdiff.mp h).1) hc).le)
      (fun p h => (div_le_one hc).mpr (h₁ p (mem_sdiff.mp h).1))
  have he : 1 ≤ ∏ p ∈ n.primeFactors \ Y.primesLE, g p := by
    calc
      _ = ∏ _ ∈ n.primeFactors \ Y.primesLE, (1:ℝ) := by simp
      _ ≤ _ := prod_le_prod₀ (fun _ _ => zero_le_one) (fun p h => (one_le_div hc).mpr (h₂ p h))
  have h : ∏ p ∈ Y.primesLE, g p ≤ ∏ p ∈ n.primeFactors, g p := by
    rw [← prod_sdiff (show I ⊆ Y.primesLE from inter_subset_right),
      ← prod_sdiff (show I ⊆ n.primeFactors from inter_subset_left)]
    unfold I
    rw [sdiff_inter_self_right, sdiff_inter_self_left]
    exact mul_le_mul_of_nonneg_right (hm.trans he) hi
  unfold g at h
  rw [prod_div_distrib, prod_div_distrib, prod_const, prod_const,
    div_le_div_iff₀ (by positivity) (by positivity)] at h
  exact h

lemma normalized_density (hY : 1 < Y) (hn : 0 < n) :
    density (primorial Y) * (localFactor Y)^n.primeFactors.card ≤
      density n * (localFactor Y)^Y.primesLE.card := by
  rw [density_prod (primorial_pos _), primeFactors_primorial, density_prod hn]
  exact normalized Y n localFactor (localFactor Y) (positive_factor hY)
    (fun _ h => positive_factor (Nat.one_lt_of_mem_primesLE h))
    (fun _ h => factor_monotone (Nat.one_lt_of_mem_primesLE h) (Nat.le_of_mem_primesLE h))
    (fun _ h => factor_monotone hY (extra_data h).1.le)

lemma count_le (hY : 3 ≤ Y) (hu : 0 < u)
    (h : u.totient < 2*(primorial Y).totient) :
    u.primeFactors.card ≤ Y.primesLE.card := by
  have hy : (2:ℝ) ≤ ((Y-1:ℕ):ℝ) := by exact_mod_cast (show 2 ≤ Y-1 by omega)
  let c : ℝ := ((Y-1:ℕ):ℝ)
  have hc : 2 ≤ c := hy
  have hc₀ : 0 < c := by linarith
  have he := normalized Y u (fun p => ((p-1:ℕ):ℝ)) c hc₀
    (fun _ hp => Nat.cast_pos.mpr (Nat.sub_pos_of_lt (Nat.one_lt_of_mem_primesLE hp)))
    (fun _ hp => Nat.cast_le.mpr (Nat.sub_le_sub_right (Nat.le_of_mem_primesLE hp) _))
    (fun _ hp => Nat.cast_le.mpr (Nat.sub_le_sub_right (extra_data hp).1.le _))
  have hp : (∏ p ∈ Y.primesLE, ((p-1:ℕ):ℝ)) = ((primorial Y).totient : ℝ) := by
    rw [← Nat.cast_prod, ← reduced_primorial, reduced, primeFactors_primorial]
  rw [hp, ← Nat.cast_prod] at he
  have hr : ((∏ p ∈ u.primeFactors, (p-1):ℕ):ℝ) < 2 * ((primorial Y).totient:ℝ) := by
    exact_mod_cast ((reduced_le hu).trans_lt h)
  by_contra! hb
  have hz : 2 * c^Y.primesLE.card ≤ c^u.primeFactors.card := by
    apply le_trans _ (pow_le_pow_right₀ (by linarith : 1 ≤ c)
      (show Y.primesLE.card+1 ≤ u.primeFactors.card by omega))
    rw [pow_succ, mul_comm]
    exact mul_le_mul_of_nonneg_left hc (by positivity)
  have hp' : (0:ℝ) ≤ (primorial Y).totient := Nat.cast_nonneg _
  have hp'' := mul_le_mul_of_nonneg_left hz hp'
  have hg := mul_lt_mul_of_pos_right hr (show 0 < c^Y.primesLE.card by positivity)
  linarith

lemma count_ge (hY : 1 < Y) (hu : 0 < u)
    (h : density u * localFactor Y < density (primorial Y)) :
    Y.primesLE.card ≤ u.primeFactors.card := by
  have hc := positive_factor hY
  have hc₁ : localFactor Y ≤ 1 := by
    rw [localFactor, div_le_one (Nat.cast_pos.mpr (by omega))]
    linarith
  by_contra! hb
  have hz := pow_le_pow_of_le_one hc.le hc₁
    (show u.primeFactors.card+1 ≤ Y.primesLE.card by omega)
  rw [pow_succ] at hz
  have hi := mul_le_mul_of_nonneg_left hz (density_pos hu).le
  have hg := mul_lt_mul_of_pos_right h (pow_pos hc u.primeFactors.card)
  linarith [normalized_density hY hu]


lemma lower_product {s : Finset ℕ} {g : ℕ → ℝ} (hg : ∀ i ∈ s, 0 ≤ g i) :
    1 + ∑ i ∈ s, g i ≤ ∏ i ∈ s, (1+g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hx₀ := hg x (mem_insert_self _ _)
    have hs (i : ℕ) (hi : i ∈ s) := hg i (mem_insert_of_mem hi)
    have hw : 0 ≤ ∑ i ∈ s, g i := sum_nonneg hs
    rw [prod_insert hx, sum_insert hx]
    nlinarith [ih hs]

lemma rad_cost (hY : 0 < Y) (hc : n.primeFactors.card = Y.primesLE.card) :
    1 + cost Y (changes Y n) / Y ≤ (rad n:ℝ) / primorial Y := by
  let g (p : ℕ) := if Y < p then (p:ℝ)/Y else (Y:ℝ)/p
  let f (p : ℕ) := (p:ℝ) / Y
  let I := n.primeFactors ∩ Y.primesLE
  let T := Y.primesLE
  let S := n.primeFactors
  have hy : (0:ℝ) < Y := Nat.cast_pos.mpr hY
  have hd : Disjoint (S \ T) (T \ S) :=
    disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₁).2 (mem_sdiff.mp h₂).1
  have he : ∏ p ∈ S \ T, g p = ∏ p ∈ S \ T, f p :=
    prod_congr rfl fun _ hp => ite_eq_left (extra_data hp).1
  have hm : (∏ p ∈ T \ S, g p) * (∏ p ∈ T \ S, f p) = 1 := by
    rw [← prod_mul_distrib]
    refine prod_eq_one fun p hp => ?_
    have ht := (mem_sdiff.mp hp).1
    have hp₀ : (0:ℝ) < p := Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE ht).pos
    unfold g f
    rw [ite_eq_right (not_lt.mpr (Nat.le_of_mem_primesLE ht))]
    field_simp
  have hh : (∏ p ∈ changes Y n, g p) * (∏ p ∈ T, f p) = ∏ p ∈ S, f p := by
    rw [changes, prod_union hd,
      ← prod_sdiff (show I ⊆ T from inter_subset_right),
      ← prod_sdiff (show I ⊆ S from inter_subset_left)]
    change (∏ p ∈ S \ T, g p) * (∏ p ∈ T \ S, g p) *
      ((∏ p ∈ T \ (S ∩ T), f p) * ∏ p ∈ I, f p) =
      (∏ p ∈ S \ (S ∩ T), f p) * ∏ p ∈ I, f p
    rw [sdiff_inter_self_right, sdiff_inter_self_left, he, ← mul_assoc,
      mul_assoc (∏ p ∈ S \ T, f p), hm, mul_one]
  have hp : (0:ℝ) < primorial Y := Nat.cast_pos.mpr (primorial_pos _)
  have heq : ∏ p ∈ changes Y n, g p = (rad n:ℝ)/primorial Y := by
    unfold f T S at hh
    rw [prod_div_distrib, prod_div_distrib, prod_const, prod_const, hc,
      ← Nat.cast_prod, ← Nat.cast_prod, ← primorial_eq_prod_primesLE] at hh
    have hr : (0:ℝ) < (Y:ℝ)^Y.primesLE.card := by positivity
    rw [← mul_div_assoc, div_left_inj₀ hr.ne'] at hh
    exact (eq_div_iff hp.ne').mpr hh
  rw [← heq, cost, sum_div]
  apply (lower_product (s:=changes Y n)
    (g:=fun p => |(offset Y p:ℝ)| / Y) fun _ _ => by positivity).trans
  apply prod_le_prod₀ (fun _ _ => by positivity)
  intro p hp'
  unfold g offset
  push_cast
  rcases mem_union.mp hp' with h₁|h₂
  · have hlt := (extra_data h₁).1
    have hr : (Y:ℝ) < p := by exact_mod_cast hlt
    rw [ite_eq_left hlt, abs_of_neg (by linarith : (Y:ℝ)-p < 0)]
    field_simp
    linarith
  · have hp₁ := (mem_sdiff.mp h₂).1
    have hp₂ := Nat.le_of_mem_primesLE hp₁
    have hr : (p:ℝ) ≤ Y := by exact_mod_cast hp₂
    have hp₀ : (0:ℝ) < p := Nat.cast_pos.mpr (Nat.prime_of_mem_primesLE hp₁).pos
    rw [ite_eq_right (not_lt.mpr hp₂), abs_of_nonneg (sub_nonneg.mpr hr)]
    field_simp
    nlinarith [sq_nonneg ((Y:ℝ)-p)]

lemma density_mul {m : ℕ} (hm : 0 < m) : density m * m = (m.totient:ℝ) := by
  rw [density, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne')]

lemma competitor {B : ℝ} (hY : 3 ≤ Y) (hb : B < Y) (hn : 0 < n)
    (hφ : (n.totient:ℝ) ≤ (1 + B/Y) * (primorial Y).totient)
    (hρ : density n * localFactor Y < density (primorial Y))
    (hnu : n ≤ u) (huφ : u.totient ≤ n.totient) :
    u < 2 * primorial Y ∧ u.primeFactors.card = Y.primesLE.card ∧
      Squarefree u ∧ cost Y (changes Y u) ≤ B := by
  have hu : 0 < u := hn.trans_le hnu
  have hy : 1 < Y := by omega
  have hy₀ : (0:ℝ) < Y := Nat.cast_pos.mpr (by omega)
  have hp : (0:ℝ) < primorial Y := Nat.cast_pos.mpr (primorial_pos _)
  have hp' : (0:ℝ) < (primorial Y).totient :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (primorial_pos _))
  have hu' : (0:ℝ) < u := Nat.cast_pos.mpr hu
  have hb' : 1 + B/Y < 2 := by linarith [(div_lt_one hy₀).mpr hb]
  have hφ' : (u.totient:ℝ) ≤ (1 + B/Y) * (primorial Y).totient :=
    (Nat.cast_le.mpr huφ).trans hφ
  have hr : density u ≤ density n := by
    apply le_of_mul_le_mul_right _ hu'
    rw [density_mul hu]
    calc
      _ ≤ (n.totient:ℝ) := Nat.cast_le.mpr huφ
      _ = density n * n := (density_mul hn).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hnu) (density_pos hn).le
  have hcard : u.primeFactors.card = Y.primesLE.card := le_antisymm
    (count_le hY hu (by exact_mod_cast hφ'.trans_lt (mul_lt_mul_of_pos_right hb' hp')))
    (count_ge hy hu ((mul_le_mul_of_nonneg_right hr (positive_factor hy).le).trans_lt hρ))
  have hρ' : density (primorial Y) ≤ density u := by
    have hd := normalized_density hy hu
    rw [hcard] at hd
    exact le_of_mul_le_mul_right hd (pow_pos (positive_factor hy) _)
  have huB : (u:ℝ) ≤ (1+B/Y) * primorial Y := by
    apply le_of_mul_le_mul_left _ (density_pos (primorial_pos Y))
    calc
      _ ≤ density u * u := mul_le_mul_of_nonneg_right hρ' hu'.le
      _ = (u.totient:ℝ) := density_mul hu
      _ ≤ _ := by rw [mul_left_comm, density_mul (primorial_pos Y)]; exact hφ'
  have hu₂ : u < 2 * primorial Y := by
    exact_mod_cast huB.trans_lt (mul_lt_mul_of_pos_right hb' hp)
  have hc := rad_cost (show 0 < Y by omega) hcard
  have hrp : (rad u:ℝ) ≤ u := Nat.cast_le.mpr (Nat.le_of_dvd hu (Nat.prod_primeFactors_dvd _))
  have hcost := hc.trans ((div_le_iff₀ hp).mpr (hrp.trans huB))
  have hpn : (primorial Y:ℝ) ≤ rad u := by
    have ht : 0 ≤ cost Y (changes Y u) / Y := by unfold cost; positivity
    exact (one_le_div hp).mp (by linarith)
  have hpn' : primorial Y ≤ rad u := by exact_mod_cast hpn
  have heu : u = rad u := Nat.eq_of_dvd_of_lt_two_mul hu.ne'
    (Nat.prod_primeFactors_dvd u) (hu₂.trans_le (Nat.mul_le_mul_left _ hpn'))
  have hs : Squarefree u := heu ▸ (show Squarefree (rad u) from Nat.squarefree_prod_primeFactors u)
  refine ⟨hu₂, hcard, hs, ?_⟩
  apply (div_le_div_iff_of_pos_right hy₀).mp
  linarith


def isRecord (u : ℕ) : Prop :=
  0 < u ∧ ∀ m : ℕ, u < m → u.totient < m.totient

/-- A strict future minimum carrying the same moments. -/
theorem lift {B : ℝ} {k : ℕ} (hY : 3 ≤ Y) (hn : Squarefree n)
    (hcard : n.primeFactors.card = Y.primesLE.card)
    (hs : cost Y (changes Y n) ≤ B)
    (hb : 1 ≤ B) (hz : 4*B^(k+1) < (Y:ℝ)-1)
    (hφ : (n.totient:ℝ) ≤ (1 + B/Y) * (primorial Y).totient)
    (hρ : density n * localFactor Y < density (primorial Y)) :
    ∃ u : ℕ, n ≤ u ∧ u < 2 * primorial Y ∧ isRecord u ∧
      Squarefree u ∧ u.primeFactors.card = Y.primesLE.card ∧
      cost Y (changes Y u) ≤ B ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ k → moment Y (changes Y n) j = moment Y (changes Y u) j := by
  have hby : B < Y := by
    have hp := pow_le_pow_right₀ hb (show 1 ≤ k+1 by omega)
    rw [pow_one] at hp
    linarith
  have hin {u : ℕ} (a : n ≤ u) (b : u.totient ≤ n.totient) :=
    competitor hY hby (Nat.pos_of_ne_zero hn.ne_zero) hφ hρ a b
  let V := (range (2 * primorial Y)).filter fun v => n ≤ v ∧ v.totient ≤ n.totient
  have hnV : n ∈ V := mem_filter.mpr
    ⟨mem_range.mpr (hin (u:=n) le_rfl le_rfl).1, le_rfl, le_rfl⟩
  let u := V.max' ⟨n,hnV⟩
  have hnu : n ≤ u := V.le_max' n hnV
  have huφ : u.totient ≤ n.totient := (mem_filter.mp (V.max'_mem ⟨n,hnV⟩)).2.2
  obtain ⟨hu₂,hc,hu,huB⟩ := hin hnu huφ
  have hrec : isRecord u := by
    refine ⟨(Nat.pos_of_ne_zero hn.ne_zero).trans_le hnu, ?_⟩
    intro m hum
    by_contra! hm
    have hnm := hnu.trans hum.le
    have hm' := hm.trans huφ
    have hmV : m ∈ V := mem_filter.mpr ⟨mem_range.mpr (hin hnm hm').1, hnm, hm'⟩
    exact (not_le.mpr hum) (V.le_max' m hmV)
  exact ⟨u,hnu,hu₂,hrec,hu,hc,huB,
    preserve hn hu (hcard.trans hc.symm) hs huB hb hz hnu huφ⟩

end RecordMoments
