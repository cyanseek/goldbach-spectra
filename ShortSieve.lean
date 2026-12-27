module

public import Mathlib

/-!
# A uniform prime count in translated intervals

A finite Selberg upper-bound sieve with diagonal data μ(k)/k.
The proof includes the lower bound for the squarefree harmonic sum and the
rounding error for multiples. The constant is independent of the translation.
-/

@[expose] public section

noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace ShortSieve

abbrev seg (D : ℕ) := Icc 1 D

def z (k : ℕ) : ℝ := (μ k : ℝ)^2 / k
def Z (D : ℕ) : ℝ := ∑ k ∈ seg D, z k

theorem z_nonneg (k : ℕ) : 0 ≤ z k := by unfold z; positivity

theorem z_of_squarefree {k : ℕ} (hk : Squarefree k) : z k = (k : ℝ)⁻¹ := by
  have hμ : (μ k : ℝ)^2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree hk
  rw [z, hμ, one_div]

theorem Z_ge_one {D : ℕ} (hD : 1 ≤ D) : 1 ≤ Z D := by
  have h := single_le_sum (f:=z) (fun k _ => z_nonneg k)
    (show 1 ∈ seg D by simp [seg, hD])
  exact le_trans (by simp [z] : 1 ≤ z 1) h

theorem sum_inv_sq_le (D : ℕ) : (∑ b ∈ seg D, 1 / (b : ℝ)^2) ≤ 2 := by
  calc
    _ ≤ ∑' b : ℕ, 1 / (b : ℝ)^2 :=
      hasSum_zeta_two.summable.sum_le_tsum _ (fun _ _ => by positivity)
    _ ≤ _ := by rw [hasSum_zeta_two.tsum_eq]; nlinarith [Real.pi_gt_three, Real.pi_lt_d2]

/-- Every positive integer n up to D is b² a with a squarefree.
Extending the two sums to the full square costs at most a factor of two. -/
theorem harmonic_le_two_Z (D : ℕ) : (harmonic D : ℝ) ≤ 2 * Z D := by
  let F (n b a : ℕ) : ℝ := if n = b^2*a then 1/(b : ℝ)^2 * z a else 0
  have hf (n b a : ℕ) : 0 ≤ F n b a := by
    unfold F
    split
    · exact mul_nonneg (by positivity) (z_nonneg a)
    · exact le_rfl
  have dominate (n : ℕ) (hn : n ∈ seg D) :
      (n : ℝ)⁻¹ ≤ ∑ b ∈ seg D, ∑ a ∈ seg D, F n b a := by
    obtain ⟨hn1, hnD⟩ := mem_Icc.mp hn
    obtain ⟨a,b,ha,hb,he,hs⟩ := Nat.sq_mul_squarefree_of_pos hn1
    have had : a ∣ n := he ▸ dvd_mul_left a (b^2)
    have hbd : b ∣ n := he ▸ dvd_mul_of_dvd_left (dvd_pow_self b (by decide : 2 ≠ 0)) a
    have haD := mem_Icc.mpr ⟨ha, (Nat.le_of_dvd hn1 had).trans hnD⟩
    have hbD := mem_Icc.mpr ⟨hb, (Nat.le_of_dvd hn1 hbd).trans hnD⟩
    calc
      _ = F n b a := by
        rw [show F n b a = 1/(b : ℝ)^2 * z a by simp [F, he], z_of_squarefree hs, ← he]
        simp [one_div, mul_comm]
      _ ≤ ∑ m ∈ seg D, F n b m := single_le_sum (f:=F n b) (fun i _ => hf n b i) haD
      _ ≤ _ := single_le_sum (f:=fun i => ∑ j ∈ seg D, F n i j)
        (fun i _ => sum_nonneg fun j _ => hf n i j) hbD
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  calc
    _ ≤ ∑ n ∈ seg D, ∑ b ∈ seg D, ∑ a ∈ seg D, F n b a := sum_le_sum dominate
    _ ≤ ∑ b ∈ seg D, 1/(b : ℝ)^2 * Z D := by
      rw [sum_comm]
      refine sum_le_sum fun b _ => ?_
      rw [sum_comm, Z, mul_sum]
      refine sum_le_sum fun a _ => ?_
      unfold F
      rw [sum_ite_eq']
      split
      · exact le_rfl
      · exact mul_nonneg (by positivity) (z_nonneg a)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_inv_sq_le D) (sum_nonneg fun _ _ => z_nonneg _)

/-- The diagonal profile and its finite Möbius inverse. -/
def y (k : ℕ) : ℝ := (μ k : ℝ) / k

def w (D d : ℕ) : ℝ :=
  ∑ k ∈ seg D, if d ∣ k then (μ (k/d) : ℝ) * y k else 0

def coeff (D d : ℕ) : ℝ := d * w D d

theorem coeff_one (D : ℕ) : coeff D 1 = Z D := by
  simp only [coeff, w, Nat.cast_one, one_mul, one_dvd, ite_true, Nat.div_one, Z, y, z]
  exact sum_congr rfl (fun _ _ => by ring)

theorem coeff_bound {D d : ℕ} (h : d ∈ seg D) : |coeff D d| ≤ D * Z D := by
  have hw : |w D d| ≤ Z D := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
    split
    · rw [abs_mul, y, abs_div, Nat.abs_cast]
      have hm : |(μ (k/d) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n:=k/d)
      have he : |(μ k : ℝ)| = (μ k : ℝ)^2 := by
        exact_mod_cast (abs_moebius (n:=k)).trans moebius_sq.symm
      rw [he]
      exact mul_le_of_le_one_left (z_nonneg k) hm
    · rw [abs_zero]
      exact z_nonneg k
  rw [coeff, abs_mul, Nat.abs_cast]
  exact mul_le_mul (by exact_mod_cast (mem_Icc.mp h).2) hw (abs_nonneg _) (by positivity)

theorem mu_cancel (n : ℕ) :
    (∑ d ∈ n.divisors, (μ (n/d) : ℝ)) = if n = 1 then 1 else 0 := by
  rw [Nat.sum_div_divisors n (fun i => (μ i : ℝ))]
  simpa only [coe_zeta_mul_apply, intCoe_apply, ArithmeticFunction.one_apply] using
    congrArg (fun f : ArithmeticFunction ℝ => f n) (coe_zeta_mul_coe_moebius (R:=ℝ))

theorem invert_sum {D l k : ℕ} (hl : l ∈ seg D) (hk : k ∈ seg D) :
    (∑ d ∈ seg D, if l ∣ d ∧ d ∣ k then (μ (k/d) : ℝ) else 0) =
      if k = l then 1 else 0 := by
  have hl1 : 0 < l := (mem_Icc.mp hl).1
  have hk1 : 0 < k := (mem_Icc.mp hk).1
  by_cases hlk : l ∣ k
  · have hk0 : k/l ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hk1 hlk) hl1).ne'
    have he : k/l = 1 ↔ k = l := by
      constructor
      · intro h
        have hi := Nat.div_mul_cancel hlk
        rwa [h, one_mul, eq_comm] at hi
      · rintro rfl; exact Nat.div_self hl1
    simp only [← he]
    rw [← mu_cancel, ← sum_filter]
    symm
    refine sum_bij' (fun i _ => l*i) (fun d _ => d/l) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      have hd := (Nat.dvd_div_iff_mul_dvd hlk).mp (Nat.dvd_of_mem_divisors hi)
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, (Nat.le_of_dvd hk1 hd).trans (mem_Icc.mp hk).2⟩,
        dvd_mul_right _ _, hd⟩
      exact Nat.pos_of_dvd_of_pos hd hk1
    · intro d hd
      obtain ⟨_, hld, hdk⟩ := mem_filter.mp hd
      rw [Nat.mem_divisors, Nat.dvd_div_iff_mul_dvd hlk, Nat.mul_div_cancel' hld]
      exact ⟨hdk, hk0⟩
    · intro i _; exact Nat.mul_div_cancel_left i hl1
    · intro d hd; exact Nat.mul_div_cancel' (mem_filter.mp hd).2.1
    · intro i _; rw [Nat.div_div_eq_div_mul]
  · have hne : k ≠ l := by rintro rfl; exact hlk (dvd_refl _)
    rw [ite_eq_right hne]
    exact sum_eq_zero fun _ _ => ite_eq_right fun h => hlk (h.1.trans h.2)

theorem inverse {D l : ℕ} (hl : l ∈ seg D) :
    (∑ d ∈ seg D, if l ∣ d then w D d else 0) = y l := by
  simp only [w, ite_sum_zero, ← ite_and]
  rw [sum_comm]
  calc
    _ = ∑ k ∈ seg D, (if k = l then (1 : ℝ) else 0) * y k := by
      refine sum_congr rfl fun k hk => ?_
      rw [← invert_sum hl hk, sum_mul]
      simp [ite_mul]
    _ = _ := by simp [ite_mul, hl]

theorem gcd_sum {D d e : ℕ} (hd : d ∈ seg D) (_he : e ∈ seg D) :
    (d.gcd e : ℝ) =
      ∑ l ∈ seg D, if l ∣ d ∧ l ∣ e then (l.totient : ℝ) else 0 := by
  have hd0 : 0 < d := (mem_Icc.mp hd).1
  have hg : 0 < d.gcd e := Nat.gcd_pos_of_pos_left e hd0
  have hle : d.gcd e ≤ D := (Nat.gcd_le_left e hd0).trans (mem_Icc.mp hd).2
  have hs : (seg D).filter (fun l => l ∣ d ∧ l ∣ e) = (d.gcd e).divisors := by
    ext l
    rw [mem_filter, Nat.mem_divisors, mem_Icc, ← Nat.dvd_gcd_iff]
    exact ⟨fun h => ⟨h.2,hg.ne'⟩, fun h =>
      ⟨⟨Nat.pos_of_dvd_of_pos h.1 hg, (Nat.le_of_dvd hg h.1).trans hle⟩, h.1⟩⟩
  rw [← sum_filter, hs, ← Nat.cast_sum, Nat.sum_totient]

theorem diagonal (D : ℕ) :
    (∑ d ∈ seg D, ∑ e ∈ seg D, (d.gcd e : ℝ) * (w D d * w D e)) ≤ Z D := by
  let F (d e l : ℕ) : ℝ :=
    (l.totient : ℝ) * ((if l ∣ d then w D d else 0) * (if l ∣ e then w D e else 0))
  calc
    _ = ∑ d ∈ seg D, ∑ e ∈ seg D, ∑ l ∈ seg D, F d e l := by
      refine sum_congr rfl fun d hd => sum_congr rfl fun e he => ?_
      rw [gcd_sum hd he, sum_mul]
      refine sum_congr rfl fun l _ => ?_
      by_cases h₁ : l ∣ d <;> by_cases h₂ : l ∣ e <;> simp [F, h₁, h₂]
    _ = ∑ d ∈ seg D, ∑ l ∈ seg D, ∑ e ∈ seg D, F d e l :=
      sum_congr rfl fun _ _ => sum_comm
    _ = ∑ l ∈ seg D, ∑ d ∈ seg D, ∑ e ∈ seg D, F d e l := sum_comm
    _ = ∑ l ∈ seg D, (l.totient : ℝ) * (y l)^2 := by
      refine sum_congr rfl fun l hl => ?_
      rw [← inverse hl, pow_two, sum_mul]
      simp only [F, mul_sum]
    _ ≤ _ := by
      refine sum_le_sum fun l hl => ?_
      have hl0 : (0 : ℝ) < l := by exact_mod_cast (show 0 < l from (mem_Icc.mp hl).1)
      have hφ : (l.totient : ℝ) ≤ l := by exact_mod_cast Nat.totient_le l
      calc
        _ ≤ (l : ℝ) * (y l)^2 := mul_le_mul_of_nonneg_right hφ (sq_nonneg _)
        _ = z l := by unfold y z; field_simp

def multiples (a H d : ℕ) : ℝ :=
  ∑ n ∈ Ioc a (a+H), if d ∣ n then (1 : ℝ) else 0

theorem multiples_prefix (x d : ℕ) :
    (∑ n ∈ Ioc 0 x, if d ∣ n then (1 : ℝ) else 0) = ((x/d : ℕ) : ℝ) := by
  have hs : (Ioc 0 x).filter (fun n => d ∣ n) =
      (range x.succ).filter (fun n => n ≠ 0 ∧ d ∣ n) := by
    ext n
    simp only [mem_filter, mem_Ioc, mem_range]
    omega
  rw [← sum_filter, hs, sum_const, Nat.card_multiples', nsmul_eq_mul, mul_one]

theorem multiples_error (a H : ℕ) {d : ℕ} (hd : 0 < d) :
    |multiples a H d - H/(d : ℝ)| ≤ 1 := by
  have hj : ((a/d : ℕ) : ℝ) + multiples a H d = (((a+H)/d : ℕ) : ℝ) := by
    rw [← multiples_prefix, ← multiples_prefix, multiples, ← sum_union
      (Ioc_disjoint_Ioc_of_le (le_refl a)), Ioc_union_Ioc_eq_Ioc (Nat.zero_le a)
        (Nat.le_add_right a H)]
  have hr (x : ℕ) : ((x%d : ℕ) : ℝ) + (d : ℝ) * ((x/d : ℕ) : ℝ) = x := by
    exact_mod_cast Nat.mod_add_div x d
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have he : (multiples a H d - H/(d : ℝ)) * d =
      ((a%d : ℕ) : ℝ) - (((a+H)%d : ℕ) : ℝ) := by
    rw [sub_mul, div_mul_cancel₀ _ hd'.ne']
    have hh := hr (a+H)
    rw [Nat.cast_add, ← hj] at hh
    linarith [hr a]
  have hr' (x : ℕ) : ((x%d : ℕ) : ℝ) < d := by exact_mod_cast Nat.mod_lt x hd
  rw [← mul_le_mul_iff_left₀ hd', ← abs_of_pos hd', ← abs_mul, abs_of_pos hd', he,
    one_mul, abs_le]
  constructor <;> linarith [hr' a, hr' (a+H), Nat.cast_nonneg (α:=ℝ) (a%d),
    Nat.cast_nonneg (α:=ℝ) ((a+H)%d)]

/-- Real quadratic weights supported on d ≤ D. -/
def squareWeight (D n : ℕ) : ℝ :=
  (∑ d ∈ seg D, if d ∣ n then coeff D d else 0)^2

theorem squareWeight_of_prime {D p : ℕ} (hD : 1 ≤ D) (hp : p.Prime) (hlt : D < p) :
    squareWeight D p = (Z D)^2 := by
  rw [squareWeight, sum_eq_single_of_mem 1 (show 1 ∈ seg D by simp [seg, hD])]
  · simp [coeff_one]
  · intro d hd hd1
    have hnd : ¬ d ∣ p := by
      intro hdp
      have he := (hp.dvd_iff_eq hd1).mp hdp
      have hdD := (mem_Icc.mp hd).2
      omega
    simp [hnd]

theorem primes_le_weights (a H : ℕ) {D : ℕ} (hD : 1 ≤ D) :
    (((Ioc a (a+H)).filter Nat.Prime).card : ℝ) * (Z D)^2 ≤
      D * (Z D)^2 + ∑ n ∈ Ioc a (a+H), squareWeight D n := by
  have hcount : (((Ioc a (a+H)).filter (fun n => n ≤ D)).card : ℝ) ≤ D := by
    have hsub : (Ioc a (a+H)).filter (fun n => n ≤ D) ⊆ seg D := by
      intro n hn
      obtain ⟨hi, hd⟩ := mem_filter.mp hn
      exact mem_Icc.mpr ⟨Nat.succ_le_of_lt ((Nat.zero_le a).trans_lt (mem_Ioc.mp hi).1), hd⟩
    have hc := card_le_card hsub
    rw [seg, Nat.card_Icc, Nat.add_sub_cancel] at hc
    exact_mod_cast hc
  calc
    _ = ∑ n ∈ Ioc a (a+H), if n.Prime then (Z D)^2 else 0 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ Ioc a (a+H), ((if n ≤ D then (Z D)^2 else 0) + squareWeight D n) := by
      refine sum_le_sum fun n _ => ?_
      have hi : 0 ≤ squareWeight D n := sq_nonneg _
      by_cases h : n ≤ D
      · rw [ite_eq_left h]
        split <;> linarith [sq_nonneg (Z D)]
      · rw [ite_eq_right h, zero_add]
        split
        · rename_i hp
          exact (squareWeight_of_prime hD hp (lt_of_not_ge h)).symm.le
        · exact hi
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hcount (sq_nonneg _)) le_rfl

theorem weight_expansion (a H D : ℕ) :
    (∑ n ∈ Ioc a (a+H), squareWeight D n) =
      ∑ d ∈ seg D, ∑ e ∈ seg D, (coeff D d * coeff D e) * multiples a H (d.lcm e) := by
  let F (n d e : ℕ) : ℝ :=
    (coeff D d * coeff D e) * (if d.lcm e ∣ n then (1 : ℝ) else 0)
  calc
    _ = ∑ n ∈ Ioc a (a+H), ∑ d ∈ seg D, ∑ e ∈ seg D, F n d e := by
      refine sum_congr rfl fun n _ => ?_
      rw [squareWeight, pow_two, sum_mul]
      simp only [mul_sum]
      refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
      by_cases h₁ : d ∣ n <;> by_cases h₂ : e ∣ n <;>
        simp [F, Nat.lcm_dvd_iff, h₁, h₂]
    _ = ∑ d ∈ seg D, ∑ n ∈ Ioc a (a+H), ∑ e ∈ seg D, F n d e := sum_comm
    _ = ∑ d ∈ seg D, ∑ e ∈ seg D, ∑ n ∈ Ioc a (a+H), F n d e :=
      sum_congr rfl fun _ _ => sum_comm
    _ = _ := by simp only [multiples, mul_sum, F]

theorem pair_bound (a H : ℕ) {D d e : ℕ} (hd : d ∈ seg D) (he : e ∈ seg D) :
    (coeff D d * coeff D e) * multiples a H (d.lcm e) ≤
      H * ((d.gcd e : ℝ) * (w D d * w D e)) + (D * Z D)^2 := by
  have hd0 : 0 < d := (mem_Icc.mp hd).1
  have he0 : 0 < e := (mem_Icc.mp he).1
  have hm := Nat.lcm_pos hd0 he0
  have hm' : (0 : ℝ) < d.lcm e := by exact_mod_cast hm
  have hprod : (d.gcd e : ℝ) * d.lcm e = (d : ℝ) * e := by
    exact_mod_cast Nat.gcd_mul_lcm d e
  have hprincipal : (coeff D d * coeff D e) * ((H : ℝ) / d.lcm e) =
      H * ((d.gcd e : ℝ) * (w D d * w D e)) := by
    rw [coeff, coeff, ← mul_div_assoc, div_eq_iff hm'.ne']
    linear_combination -((H : ℝ) * w D d * w D e) * hprod
  rw [← hprincipal, ← sub_le_iff_le_add', ← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul]
  have hb := (abs_nonneg _).trans (coeff_bound hd)
  refine le_trans (mul_le_of_le_one_right (by positivity) (multiples_error a H hm)) ?_
  rw [pow_two]
  exact mul_le_mul (coeff_bound hd) (coeff_bound he) (abs_nonneg _) hb

theorem weights_bound (a H D : ℕ) :
    (∑ n ∈ Ioc a (a+H), squareWeight D n) ≤
      H * Z D + (D : ℝ)^4 * (Z D)^2 := by
  rw [weight_expansion]
  calc
    _ ≤ ∑ d ∈ seg D, ∑ e ∈ seg D,
        ((H : ℝ) * ((d.gcd e : ℝ) * (w D d * w D e)) + (D * Z D)^2) :=
      sum_le_sum fun _ hd => sum_le_sum fun _ he => pair_bound a H hd he
    _ = (H : ℝ) * (∑ d ∈ seg D, ∑ e ∈ seg D, (d.gcd e : ℝ) * (w D d * w D e)) +
        (D : ℝ)^4 * (Z D)^2 := by
      simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, seg, Nat.card_Icc,
        Nat.add_sub_cancel]
      ring
    _ ≤ _ := by gcongr; exact diagonal D

theorem sieve_bound (a H : ℕ) {D : ℕ} (hD : 1 ≤ D) :
    (((Ioc a (a+H)).filter Nat.Prime).card : ℝ) ≤ H / Z D + (D + (D : ℝ)^4) := by
  have hz : 0 < Z D := lt_of_lt_of_le zero_lt_one (Z_ge_one hD)
  rw [← mul_le_mul_iff_left₀ (sq_pos_of_pos hz)]
  refine (primes_le_weights a H hD).trans ?_
  calc
    _ ≤ D * (Z D)^2 + (H * Z D + (D : ℝ)^4 * (Z D)^2) :=
      add_le_add le_rfl (weights_bound a H D)
    _ = _ := by field_simp; ring

theorem choose_cutoff {H : ℕ} (hH : 2 ≤ H) :
    ∃ D : ℕ, 1 ≤ D ∧ D^5 ≤ H ∧ H < (D+1)^5 := by
  have hex : ∃ d : ℕ, H < (d+1)^5 :=
    ⟨H, lt_of_lt_of_le (Nat.lt_succ_self H) (Nat.le_self_pow (by decide : 5 ≠ 0) _)⟩
  let D := Nat.find hex
  have hu : H < (D+1)^5 := Nat.find_spec hex
  have hD : 1 ≤ D := by
    by_contra! h
    have he : D = 0 := by omega
    rw [he] at hu
    norm_num at hu
    omega
  refine ⟨D, hD, ?_, hu⟩
  have hlow := Nat.find_min hex (m:=D-1) (show D-1 < D by omega)
  rw [Nat.sub_add_cancel hD] at hlow
  exact le_of_not_gt hlow

/-- For every translated integer interval of length H ≥ 2, π(a+H)−π(a) ≤ 20 H/log H. -/
theorem prime_interval_explicit (a H : ℕ) (hH : 2 ≤ H) :
    (((Ioc a (a+H)).filter Nat.Prime).card : ℝ) * Real.log H ≤ 20 * H := by
  obtain ⟨D,hD,hL,hU⟩ := choose_cutoff hH
  have hz : 0 < Z D := lt_of_lt_of_le zero_lt_one (Z_ge_one hD)
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
  have hH0 : (0 : ℝ) < H := zero_lt_one.trans_le hH1
  have hlog : Real.log H ≤ 5 * Real.log ((D : ℝ)+1) := by
    have hh : (H : ℝ) ≤ ((D : ℝ)+1)^5 := by exact_mod_cast hU.le
    have h := Real.log_le_log hH0 hh
    rw [Real.log_pow] at h
    norm_num at h
    exact h
  have hZ : Real.log H ≤ 10 * Z D := by
    have ht := (log_add_one_le_harmonic D).trans (harmonic_le_two_Z D)
    rw [Nat.cast_add, Nat.cast_one] at ht
    linarith
  have hlogD : Real.log H ≤ 5 * (D : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < D+1 by positivity)]
  have hp : (D : ℝ)^5 ≤ H := by exact_mod_cast hL
  have hp2 : (D : ℝ)^2 ≤ (D : ℝ)^5 := pow_le_pow_right₀ hD1 (by decide)
  calc
    _ ≤ (H / Z D + (D + (D : ℝ)^4)) * Real.log H :=
      mul_le_mul_of_nonneg_right (sieve_bound a H hD) (Real.log_nonneg hH1)
    _ ≤ H / Z D * (10 * Z D) + (D + (D : ℝ)^4) * (5 * D) := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hZ (by positivity))
        (mul_le_mul_of_nonneg_left hlogD (by positivity))
    _ = 10 * H + 5 * (D : ℝ)^2 + 5 * (D : ℝ)^5 := by field_simp; ring
    _ ≤ _ := by linarith

theorem prime_interval : ∃ C : ℝ, 0 < C ∧ ∀ a H : ℕ, 2 ≤ H →
    (((Finset.Ioc a (a+H)).filter Nat.Prime).card : ℝ) * Real.log H ≤ C * H :=
  ⟨20, by norm_num, prime_interval_explicit⟩

end ShortSieve
