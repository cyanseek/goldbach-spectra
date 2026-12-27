/-
Arithmetic reductions for the largest-prime cube exclusion (Defant, Conjecture 2).
The analytic prime-product input and finite checking input are explicit hypotheses.
-/
module
public import DefantSquare

@[expose] public section

namespace Defant

variable {r p n q t w b : ℕ}

/-- The largest prime divisor of n is p. -/
def Largest (p n : ℕ) : Prop :=
  p.Prime ∧ p ∣ n ∧ ∀ q : ℕ, q.Prime → q ∣ n → q ≤ p

theorem Largest.not_dvd (hp : Largest p n) (hq : q.Prime) (hpq : p < q)
    (hb : b ∣ n) : ¬ q ∣ b :=
  fun h => hpq.not_ge (hp.2.2 q hq (h.trans hb))

theorem B.of_dvd (hn : B r n) (hb : b ∣ n) : B r b :=
  ⟨Nat.pos_of_dvd_of_pos hb hn.1, fun q hq hqb => hn.2 q hq (hqb.trans hb)⟩

theorem S_two_repeats (r : ℕ) (hp : p.Prime) (hb : 0 < b) (hd : p ∣ b) :
    S r (p^2*b) = (p:ℚ)^2*S r b := by
  rw [sq, sq, mul_assoc, S_repeat r hp (Nat.mul_pos hp.pos hb) (dvd_mul_right _ _),
    S_repeat r hp hb hd, mul_assoc]

theorem S_prime_mul_lower (r : ℕ) (hp : p.Prime) (hb : 0 < b) :
    (p-r : ℕ)*S r b ≤ S r (p*b) := by
  by_cases hd : p ∣ b
  · rw [S_repeat r hp hb hd]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le p r) (S_nonneg _ _)
  exact (S_new r hp hb hd).ge

theorem S_cube_lower (r : ℕ) (hp : p.Prime) (hb : 0 < b) :
    (p:ℚ)^2*(p-r : ℕ)*S r b ≤ S r (p^3*b) := by
  rw [pow_succ p 2, Nat.mul_assoc, S_two_repeats r hp (Nat.mul_pos hp.pos hb) (dvd_mul_right _ _),
    mul_assoc]
  exact mul_le_mul_of_nonneg_left (S_prime_mul_lower r hp hb) (sq_nonneg _)

/-- A single prime above the support and a rough multiplier. -/
theorem no_cube_one (hn : F r n) (hp : Largest p n) (hq : q.Prime) (hpq : p < q)
    (hw : B r w) (hbig : p^2 < q*w) (hcost : (q-r)*w ≤ p^2) : ¬ p^3 ∣ n := by
  rintro ⟨b,rfl⟩
  rw [pow_succ, Nat.mul_assoc] at hn hp
  have hpb : p*b ∣ p^2*(p*b) := dvd_mul_left _ _
  have hb := hn.1.of_dvd hpb
  have hrq := (hn.1.2 p hp.1 hp.2.1).trans hpq
  have hm := hw.mul ((B.prime hq hrq).mul hb)
  have hlt := hn.2 _ (show p^2*(p*b) < w*(q*(p*b)) by
    rw [← Nat.mul_assoc w, Nat.mul_comm w]
    exact Nat.mul_lt_mul_of_pos_right hbig hb.1) hm
  apply hlt.not_ge
  have hu := S_mul_le r w (Nat.mul_pos hq.pos hb.1)
  rw [S_new r hq hb.1 (hp.not_dvd hq hpq hpb), ← mul_assoc (w:ℚ), mul_comm (w:ℚ)] at hu
  rw [S_two_repeats r hp.1 hb.1 (dvd_mul_right _ _)]
  exact hu.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcost) (S_nonneg _ _))

theorem no_cube_gap (hn : F r n) (hp : Largest p n) (hq : q.Prime) (hpq : p < q)
    (hgap : q ≤ p+r) : ¬ p^3 ∣ n := by
  refine no_cube_one hn hp hq hpq (B.prime hp.1 (hn.1.2 p hp.1 hp.2.1)) ?_ ?_
  · rw [sq]
    exact Nat.mul_lt_mul_of_pos_right hpq hp.1.pos
  rw [sq]
  exact Nat.mul_le_mul_right _ (by omega)

/-- Two distinct primes above the support and a rough multiplier. -/
theorem no_cube_two (hn : F r n) (hp : Largest p n) (hq : q.Prime) (ht : t.Prime)
    (hpq : p < q) (hqt : q < t) (hw : B r w)
    (hbig : p^3 < q*t*w) (hcost : (q-r)*(t-r)*w ≤ p^2*(p-r)) : ¬ p^3 ∣ n := by
  rintro ⟨b,rfl⟩
  have hbdiv : b ∣ p^3*b := dvd_mul_left _ _
  have hb := hn.1.of_dvd hbdiv
  have hrq := (hn.1.2 p hp.1 hp.2.1).trans hpq
  have hrt := hrq.trans hqt
  have hm := hw.mul ((B.prime hq hrq).mul ((B.prime ht hrt).mul hb))
  have hlt := hn.2 _ (show p^3*b < w*(q*(t*b)) by
    rw [← Nat.mul_assoc q, ← Nat.mul_assoc w, Nat.mul_comm w]
    exact Nat.mul_lt_mul_of_pos_right hbig hb.1) hm
  apply hlt.not_ge
  have hq' : ¬ q ∣ t*b := by
    rw [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq ht]
    exact not_or_intro hqt.ne (hp.not_dvd hq hpq hbdiv)
  have ht' := hp.not_dvd ht (hpq.trans hqt) hbdiv
  have htb := Nat.mul_pos ht.pos hb.1
  have hu := S_mul_le r w (Nat.mul_pos hq.pos htb)
  rw [S_new r hq htb hq', S_new r ht hb.1 ht', ← mul_assoc ((q-r:ℕ):ℚ),
    ← mul_assoc (w:ℚ), mul_comm (w:ℚ)] at hu
  exact hu.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast hcost) (S_nonneg _ _)).trans
    (S_cube_lower r hp.1 hb.1))

/-- The arithmetic comparison needed when both new primes are at most four-thirds
of the previous largest prime. -/
theorem two_discount {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hvu : v ≤ u) (hs : 100*u ≤ 1) :
    (1 - 3*u/4)^2 ≤ (1-u)*(1-12*v/25) := by
  nlinarith [mul_nonneg hu hv, mul_le_mul_of_nonneg_right hs hu]

theorem real_product_cost {P Q T W R : ℝ} (hP : 0 < P) (hPQ : P < Q)
    (hQT : Q < T) (hW : 0 < W) (hR : 1 ≤ R) (hRP : 100*R ≤ P)
    (hT : 3*T ≤ 4*P)
    (hlog : Real.log (Q*T*W/P^3) < 12/(25*P)) :
    (Q-R)*(T-R)*W ≤ P^2*(P-R) := by
  have hQ := hP.trans hPQ
  have hT0 := hQ.trans hQT
  have hR0 : 0 < R := by linarith
  have hP0 : R < P := by linarith
  have hT1 : 0 < 1-3*(R/P)/4 := by
    field_simp
    linarith
  have hd := two_discount (div_nonneg hR0.le hP.le) (div_nonneg zero_le_one hP.le)
    (div_le_div_of_nonneg_right hR hP.le) (by field_simp; linarith)
  have hQd : Q-R ≤ Q*(1-3*(R/P)/4) := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : 3*Q ≤ 4*P) hR0.le]
  have hTd : T-R ≤ T*(1-3*(R/P)/4) := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hT hR0.le]
  have hlt : (1-12*(1/P)/25)*(Q*T*W) ≤ P^3 := by
    have hl := Real.one_sub_inv_le_log_of_pos (show 0 < Q*T*W/P^3 by positivity)
    rw [inv_div] at hl
    have hh : 1-12*(1/P)/25 ≤ P^3/(Q*T*W) := by
      rw [show 12*(1/P)/25 = 12/(25*P) by ring]
      linarith
    exact (le_div_iff₀ (by positivity)).mp hh
  calc
    _ ≤ (Q*(1-3*(R/P)/4))*(T*(1-3*(R/P)/4))*W := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hQd hTd (by linarith) (by positivity)) hW.le
    _ = (1-3*(R/P)/4)^2 * (Q*T*W) := by ring
    _ ≤ (1-R/P)*(1-12*(1/P)/25)*(Q*T*W) :=
      mul_le_mul_of_nonneg_right hd (by positivity)
    _ ≤ (1-R/P)*P^3 := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hlt (sub_nonneg.mpr ((div_le_one hP).mpr hP0.le))
    _ = P^2*(P-R) := by field_simp

/-- The logarithmic window in the analytic prime product argument, specialized
to integer p. -/
def PrimeProduct (p : ℕ) : Prop :=
  ∃ q t w : ℕ, q.Prime ∧ t.Prime ∧ w.Prime ∧ 9*p < 16*w ∧ w < p ∧
    p < q ∧ q < t ∧ 3*t ≤ 4*p ∧
    0 < Real.log ((q:ℝ)*t*w/p^3) ∧ Real.log ((q:ℝ)*t*w/p^3) < 12/(25*p)

theorem no_cube_product (hr : 0 < r) (hn : F r n) (hp : Largest p n)
    (hsmall : 100*r ≤ p) (hprod : PrimeProduct p) : ¬ p^3 ∣ n := by
  obtain ⟨q,t,w,hq,ht,hw,hw0,_,hpq,hqt,htu,hlo,hhi⟩ := hprod
  refine no_cube_two hn hp hq ht hpq hqt (B.prime hw (by omega)) ?_ ?_
  · have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.1.pos
    have hq0 : 0 < (q:ℝ) := by exact_mod_cast hq.pos
    have ht0 : 0 < (t:ℝ) := by exact_mod_cast ht.pos
    have hw' : 0 < (w:ℝ) := by exact_mod_cast hw.pos
    have h := (Real.log_pos_iff (by positivity : 0 ≤ (q:ℝ)*t*w/p^3)).mp hlo
    exact_mod_cast (one_lt_div (by positivity : (0:ℝ) < p^3)).mp h
  · have h := real_product_cost (P := p) (Q := q) (T := t) (W := w) (R := r)
      (by exact_mod_cast hp.1.pos) (by exact_mod_cast hpq) (by exact_mod_cast hqt)
      (by exact_mod_cast hw.pos) (by exact_mod_cast hr) (by exact_mod_cast hsmall)
      (by exact_mod_cast htu) hhi
    have hrq : r ≤ q := by omega
    have hrt : r ≤ t := by omega
    have hrp : r ≤ p := by omega
    exact_mod_cast (show ((((q-r:ℕ):ℝ)*((t-r:ℕ):ℝ))*w) ≤
      (p:ℝ)^2*((p-r:ℕ):ℝ) by
        rw [Nat.cast_sub hrq, Nat.cast_sub hrt, Nat.cast_sub hrp]
        exact h)

/-- The two computational and analytic inputs are exposed so their scope
can be checked directly. -/
def FiniteInput (limit : ℕ) : Prop :=
  ∀ p r : ℕ, p.Prime → p ≤ limit → 0 < r → r < p →
    ∃ q w : ℕ, q.Prime ∧ p < q ∧ B r w ∧ p^2 < q*w ∧ (q-r)*w ≤ p^2

def LargeInput (limit : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → limit ≤ p →
    PrimeProduct p ∧ ∃ q : ℕ, q.Prime ∧ p < q ∧ 100*q ≤ 101*p

theorem cube_of_inputs {limit : ℕ} (hs : FiniteInput limit) (hl : LargeInput limit)
    (hr : 0 < r) (hn : F r n) (hp : Largest p n) : ¬ p^3 ∣ n := by
  rcases le_total p limit with h | h
  · obtain ⟨q,w,hq,hpq,hw,hbig,hcost⟩ := hs p r hp.1 h hr (hn.1.2 p hp.1 hp.2.1)
    exact no_cube_one hn hp hq hpq hw hbig hcost
  obtain ⟨hprod,q,hq,hpq,hclose⟩ := hl p hp.1 h
  by_cases hsmall : 100*r ≤ p
  · exact no_cube_product hr hn hp hsmall hprod
  exact no_cube_gap hn hp hq hpq (by omega)

end Defant
