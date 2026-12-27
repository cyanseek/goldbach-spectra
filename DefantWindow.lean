module

public import DefantSharp
public import PrimeSwitch

/-!
# An interval certificate for Schemmel records

The distribution of primes supplying the list of exchanges
is external. The small range reuses the finite witness test.
-/

@[expose] public section
noncomputable section
open Finset PrimeSwitch

namespace Defant

variable {n m r p d b w s q t : ℕ}

def logDensity (r n : ℕ) : ℝ :=
  ∑ q ∈ n.primeFactors, Real.log (((q-r:ℕ):ℝ)/q)

lemma log_cost (hn : B r n) :
    0 < (S r n:ℝ) ∧ Real.log (S r n:ℝ) = Real.log n + logDensity r n := by
  have hpos (q : ℕ) (hq : q ∈ n.primeFactors) :
      0 < ((q-r:ℕ):ℝ) / q := by
    have hp := Nat.prime_of_mem_primeFactors hq
    have ht := hn.2 q hp (Nat.dvd_of_mem_primeFactors hq)
    exact div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hp.pos)
  have hp := prod_pos hpos
  have h₀ : (0:ℝ) < n := Nat.cast_pos.mpr hn.1
  rw [S]
  push_cast
  refine ⟨mul_pos h₀ hp,?_⟩
  rw [Real.log_mul h₀.ne' hp.ne', Real.log_prod (fun i hi => (hpos i hi).ne')]
  rfl

/-- Inserting a missing prime together with any allowed multiplier. -/
theorem replace_repeated (hn : F r n) (hd : Repeated d n)
    (hs : s.Prime) (hrs : r < s) (hmiss : ¬s ∣ n) (hw : B r w)
    (hsize : d < s*w) : d < (s-r)*w := by
  obtain ⟨b,rfl,hsub⟩ := hd
  have hb : B r b := hn.1.of_dvd (dvd_mul_left _ _)
  have hd₀ : 0 < d := Nat.pos_of_dvd_of_pos (dvd_mul_right _ _) hn.1.1
  have hs' : ¬s ∣ b := fun h => hmiss (h.trans (dvd_mul_left _ _))
  have he : S r (d*b) = d*S r b := by
    rw [S,S,Nat.primeFactors_mul hd₀.ne' hb.1.ne',union_eq_right.mpr hsub,
      Nat.cast_mul,mul_assoc]
  have ht := hn.2 (w*(s*b)) (by
    rw [← mul_assoc,mul_comm w]
    exact Nat.mul_lt_mul_of_pos_right hsize hb.1) (hw.mul ((B.prime hs hrs).mul hb))
  rw [he] at ht
  have hu := S_mul_le r w (Nat.mul_pos hs.pos hb.1)
  rw [S_new r hs hb.1 hs',← mul_assoc (w:ℚ),mul_comm (w:ℚ),← Nat.cast_mul] at hu
  have hc : 0 < S r b := by exact_mod_cast (log_cost hb).1
  exact_mod_cast (lt_of_mul_lt_mul_right (ht.trans_le hu) hc.le)

/-- A finite list of independent options, measured in units of 1/Y. -/
def Options (r n : ℕ) (Y δ u gain : ℝ) (l : List ℝ) : Prop :=
  0 < Y ∧ 0 ≤ u ∧ u < l.sum ∧ Chain δ l ∧
  ∀ v : ℝ, Pick l v → ∃ m : ℕ, B r m ∧
    Y*(Real.log m - Real.log n) = v-u ∧
    gain ≤ Y*(logDensity r n - logDensity r m)

theorem options_exclude {Y δ u gain : ℝ} {l : List ℝ}
    (h : Options r n Y δ u gain l) (hprice : δ < gain) : ¬ F r n := by
  intro hn
  obtain ⟨hy,hu,hu',hc,hreal⟩ := h
  obtain ⟨v,hv,ha,hb⟩ := hc.strict_above hu hu'
  obtain ⟨m,hm,he,hl⟩ := hreal v hv
  have hnm : n < m := by
    by_contra! hx
    have hlog := Real.log_le_log (Nat.cast_pos.mpr hm.1) (Nat.cast_le.mpr hx)
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hy.le (sub_nonpos.mpr hlog)]
  obtain ⟨hnp,hnl⟩ := log_cost hn.1
  have hcost := Real.log_lt_log hnp (show (S r n:ℝ) < S r m from
    by exact_mod_cast hn.2 m hnm hm)
  rw [hnl,(log_cost hm).2] at hcost
  nlinarith [mul_lt_mul_of_pos_left hcost hy]

lemma price_small {Y e : ℝ} (he : 0 ≤ e) (h : e < 1/1000)
    (hY : Y < 117/1000) (hr : 23 ≤ r) :
    20 < (r:ℝ)*(1/(1+e) - 1001/1000*Y) := by
  have h1 : (999:ℝ)/1000 < 1/(1+e) := by
    rw [lt_div_iff₀ (by linarith : 0 < 1+e)]
    linarith
  have h2 : (23:ℝ) ≤ r := by exact_mod_cast hr
  nlinarith [mul_le_mul_of_nonneg_right h2
    (show 0 ≤ 1/(1+e) - 1001/1000*Y by linarith)]

lemma price_large {Y e L : ℝ} (he : 0 ≤ e) (h : e < 1/1000)
    (hY : Y < 82/1000) (hl : 0 < L) (hr : 118/100*L ≤ (r:ℝ)) :
    107/100*L < (r:ℝ)*(1/(1+e) - 1001/1000*Y) := by
  have h1 : (999:ℝ)/1000 < 1/(1+e) := by
    rw [lt_div_iff₀ (by linarith : 0 < 1+e)]
    linarith
  have hg : 916/1000 < 1/(1+e) - 1001/1000*Y := by linarith
  nlinarith [mul_lt_mul_of_pos_left hg hl, mul_le_mul_of_nonneg_right hr
    (show 0 ≤ 1/(1+e) - 1001/1000*Y by linarith)]


theorem replace_two (hn : F r n) (hp : Largest p n) (hd : Repeated d n)
    (hq : q.Prime) (ht : t.Prime) (hpq : p < q) (hqt : q < t)
    (hw : B r w) (hsize : d*p < q*t*w) : d*(p-r) < (q-r)*(t-r)*w := by
  obtain ⟨b,rfl,hsub⟩ := hd
  have hb := hn.1.of_dvd (dvd_mul_left b d)
  have hd₀ : 0 < d := Nat.pos_of_dvd_of_pos (dvd_mul_right _ _) hn.1.1
  have hpb : p ∣ b := by
    rcases hp.1.dvd_mul.mp hp.2.1 with h | h
    · exact Nat.dvd_of_mem_primeFactors (hsub (Nat.mem_primeFactors.mpr ⟨hp.1,h,hd₀.ne'⟩))
    exact h
  have he : S r (d*b) = d*S r b := by
    rw [S,S,Nat.primeFactors_mul hd₀.ne' hb.1.ne',union_eq_right.mpr hsub,
      Nat.cast_mul,mul_assoc]
  obtain ⟨c,rfl⟩ := hpb
  have hcdiv : c ∣ d*(p*c) := (dvd_mul_left c p).trans (dvd_mul_left _ _)
  have hc := hn.1.of_dvd hcdiv
  have hrq := (hn.1.2 p hp.1 hp.2.1).trans hpq
  have hm := hw.mul ((B.prime hq hrq).mul ((B.prime ht (hrq.trans hqt)).mul hc))
  have hlt := hn.2 _ (show d*(p*c) < w*(q*(t*c)) by
    rw [← Nat.mul_assoc d, ← Nat.mul_assoc q, ← Nat.mul_assoc w, Nat.mul_comm w]
    exact Nat.mul_lt_mul_of_pos_right hsize hc.1) hm
  have hq' : ¬ q ∣ t*c := by
    rw [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq ht]
    exact not_or_intro hqt.ne (hp.not_dvd hq hpq hcdiv)
  have ht' := hp.not_dvd ht (hpq.trans hqt) hcdiv
  have htc := Nat.mul_pos ht.pos hc.1
  have hu := S_mul_le r w (Nat.mul_pos hq.pos htc)
  rw [S_new r hq htc hq', S_new r ht hc.1 ht', ← mul_assoc ((q-r:ℕ):ℚ),
    ← mul_assoc (w:ℚ), mul_comm (w:ℚ)] at hu
  rw [he] at hlt
  have hl := mul_le_mul_of_nonneg_left (S_prime_mul_lower r hp.1 hc.1)
    (Nat.cast_nonneg (α := ℚ) d)
  rw [← mul_assoc] at hl
  have hpos : 0 < S r c := by exact_mod_cast (log_cost hc).1
  exact_mod_cast (lt_of_mul_lt_mul_right ((hl.trans_lt hlt).trans_le hu) hpos.le)

/-- The two analytic regimes share the same exchange certificate. -/
def Window (r n : ℕ) : Prop :=
  ∃ (Y e T L u : ℝ) (l : List ℝ), 0 ≤ e ∧ e < 1/1000 ∧
    ((23 ≤ r ∧ T < 117/1000 ∧
      Options r n Y 20 u (r*(1/(1+e) - 1001/1000*T)) l) ∨
     (0 < L ∧ 118/100*L ≤ (r:ℝ) ∧ T < 82/1000 ∧
      Options r n Y (107/100*L) u (r*(1/(1+e) - 1001/1000*T)) l))

theorem window_exclude (hc : Window r n) : ¬ F r n := by
  obtain ⟨_,_,_,_,_,_,he,he',h | h⟩ := hc
  · obtain ⟨hr,hT,hop⟩ := h
    exact options_exclude hop (price_small he he' hT hr)
  obtain ⟨hl,hr,hT,hop⟩ := h
  exact options_exclude hop (price_large he he' hT hl hr)

/-- Explicit external input. No record or nonrecord assumption on n. -/
def WindowInput (limit : ℕ) : Prop :=
  ∀ r n d p : ℕ, 0 < r → B r n → Largest p n → limit ≤ p →
    Repeated d n → p^2 ≤ d →
    (∃ s w : ℕ, s.Prime ∧ r < s ∧ ¬ s ∣ n ∧ B r w ∧ d < s*w ∧ (s-r)*w ≤ d) ∨
    (∃ q t w : ℕ, q.Prime ∧ t.Prime ∧ p < q ∧ q < t ∧ B r w ∧
      d*p < q*t*w ∧ (q-r)*(t-r)*w ≤ d*(p-r)) ∨ Window r n

theorem repeated_of_windows {limit : ℕ} (hl : WindowInput limit) (hr : 0 < r)
    (hn : F r n) (hp : Largest p n) (hx : limit ≤ p) (hd : Repeated d n) :
    d < p^2 := by
  by_contra! h
  rcases hl r n d p hr hn.1 hp hx hd h with h | h | h
  · obtain ⟨_,_,hs,hrs,hmiss,hw,hsize,hcost⟩ := h
    exact (replace_repeated hn hd hs hrs hmiss hw hsize).not_ge hcost
  · obtain ⟨_,_,_,hq,ht,hpq,hqt,hw,hsize,hcost⟩ := h
    exact (replace_two hn hp hd hq ht hpq hqt hw hsize).not_ge hcost
  exact window_exclude h hn

theorem cube_of_windows {limit : ℕ} (hs : FiniteInput limit) (hl : WindowInput limit)
    (hr : 0 < r) (hn : F r n) (hp : Largest p n) : ¬ p^3 ∣ n := by
  rcases le_total p limit with h | h
  · obtain ⟨q,w,hq,hpq,hw,hbig,hcost⟩ := hs p r hp.1 h hr (hn.1.2 p hp.1 hp.2.1)
    exact no_cube_one hn hp hq hpq hw hbig hcost
  rintro ⟨c,hc⟩
  have hd : Repeated (p^2) n := by
    rw [pow_succ, Nat.mul_assoc] at hc
    refine ⟨p*c,hc,?_⟩
    have hpc := (hn.1.of_dvd (show p*c ∣ n by rw [hc]; exact dvd_mul_left _ _)).1
    intro a ha
    have ha' := Nat.prime_of_mem_primeFactors ha
    have hdiv := ha'.dvd_of_dvd_pow (Nat.dvd_of_mem_primeFactors ha)
    exact Nat.mem_primeFactors.mpr ⟨ha',dvd_mul_of_dvd_left hdiv c,hpc.ne'⟩
  exact (repeated_of_windows hl hr hn hp h hd).false

end Defant
