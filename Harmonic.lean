module

public import Mathlib

/-!
# Common denominators for simultaneous shifts and harmonics

An elementary finite step for Weyl sum applications. The input consists
of integer approximants with small residuals, and a separate moment
bound for each summand. No asymptotic theorem is used in this file.
-/

@[expose] public section
noncomputable section
open Finset

namespace Harmonic

lemma factor {a Q m n : ℕ} (ha : a ∣ Q) (h : a ∣ m*n) :
    a ∣ Nat.gcd Q m * n := by
  rw [← Nat.gcd_mul_right]
  exact Nat.dvd_gcd (ha.trans (dvd_mul_right _ _)) h

lemma gcd_product (Q g h : ℕ) : Nat.gcd Q (g*h) ∣ Nat.gcd Q g * Nat.gcd Q h := by
  have hq := Nat.gcd_dvd_left Q (g*h)
  have h₁ := factor hq (Nat.gcd_dvd_right Q (g*h))
  rw [mul_comm (Nat.gcd Q g)] at h₁ ⊢
  exact factor hq h₁

lemma gcd_sum (Q U : ℕ) (hq : 0 < Q) :
    ∑ j ∈ Icc 1 U, Nat.gcd Q j ≤ Q.divisors.card * U := by
  have hm (j : ℕ) (_ : j ∈ Icc 1 U) : Nat.gcd Q j ∈ Q.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left Q j, hq.ne'⟩
  rw [← sum_fiberwise_of_maps_to (g:=Nat.gcd Q) hm]
  have hbound (d : ℕ) (hd : d ∈ Q.divisors) :
      ∑ j ∈ (Icc 1 U).filter (fun j => Nat.gcd Q j = d), Nat.gcd Q j ≤ U := by
    let T := (Icc 1 U).filter (fun j => Nat.gcd Q j = d)
    have hd0 := Nat.pos_of_mem_divisors hd
    have he (j : ℕ) (hj : j ∈ T) : j / d * d = j := by
      apply Nat.div_mul_cancel
      rw [← (mem_filter.mp hj).2]
      exact Nat.gcd_dvd_right Q j
    have hc : T.card ≤ (Icc 1 (U/d)).card := by
      refine card_le_card_of_injOn (fun j => j/d) ?_ ?_
      · intro j hj
        have hu := mem_Icc.mp (mem_filter.mp hj).1
        refine mem_Icc.mpr ⟨?_, Nat.div_le_div_right hu.2⟩
        have hdj : d ∣ j := by
          rw [← (mem_filter.mp hj).2]
          exact Nat.gcd_dvd_right Q j
        exact Nat.div_pos (Nat.le_of_dvd hu.1 hdj) hd0
      · intro j hj k hk hjk
        change j/d = k/d at hjk
        rw [← he j hj, hjk, he k hk]
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
    calc
      _ = ∑ _j ∈ T, d := sum_congr rfl fun _ hj => (mem_filter.mp hj).2
      _ = T.card*d := by rw [sum_const, smul_eq_mul]
      _ ≤ U := (Nat.mul_le_mul_right d hc).trans (Nat.div_mul_le_self U d)
  exact (sum_le_sum hbound).trans_eq (by rw [sum_const, smul_eq_mul])

def box (G H : ℕ) : Finset (ℕ × ℕ) := (Icc 1 G) ×ˢ (Icc 1 H)

lemma gcd_double (G H Q : ℕ) (hq : 0 < Q) :
    ∑ z ∈ box G H, Nat.gcd Q (z.1*z.2) ≤ G*H*Q.divisors.card^2 := by
  calc
    _ ≤ ∑ z ∈ box G H, Nat.gcd Q z.1 * Nat.gcd Q z.2 := by
      refine sum_le_sum (fun z _ => Nat.le_of_dvd ?_ (gcd_product Q z.1 z.2))
      exact Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hq) (Nat.gcd_pos_of_pos_left _ hq)
    _ = (∑ g ∈ Icc 1 G, Nat.gcd Q g) * ∑ h ∈ Icc 1 H, Nat.gcd Q h := by
      rw [box, sum_product, sum_mul_sum]
    _ ≤ (Q.divisors.card*G) * (Q.divisors.card*H) :=
      Nat.mul_le_mul (gcd_sum Q G hq) (gcd_sum Q H hq)
    _ = _ := by ring

lemma cross {α E D : ℝ} {m n : ℕ} {b c : ℤ}
    (hm : (m:ℝ) ≤ D) (hn : (n:ℝ) ≤ D)
    (hb : |m*α-b| ≤ E) (hc : |n*α-c| ≤ E) (he : 2*D*E < 1) :
    b*n = c*m := by
  have hE := (abs_nonneg _).trans hb
  have hi : |((b*n-c*m : ℤ):ℝ)| < 1 := by
    push_cast
    rw [show (b:ℝ)*n-c*m = (n*α-c)*m-(m*α-b)*n by ring]
    apply lt_of_le_of_lt (abs_sub ..) ?_
    simp only [abs_mul, Nat.abs_cast]
    apply lt_of_le_of_lt _ he
    nlinarith only [mul_le_mul hc hm (Nat.cast_nonneg m) hE,
      mul_le_mul hb hn (Nat.cast_nonneg n) hE]
  have hj : |b*(n:ℤ)-c*(m:ℤ)| < 1 := by exact_mod_cast hi
  have ht := abs_lt.mp hj
  omega

lemma denominator {m : ℕ} (hm : 0 < m) {b : ℤ} (hb : b ≠ 0) :
    ∃ Q : ℕ, 0 < Q ∧ Q ≤ m ∧ (m:ℝ) ≤ |(b:ℝ)| * Q ∧
      ∀ (n : ℕ) (c : ℤ), b*n=c*m → Q ∣ n := by
  let g := Nat.gcd m b.natAbs
  let Q := m / g
  let A := b.natAbs / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hm
  have hm' : g*Q = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m b.natAbs)
  have hb' : g*A = b.natAbs := Nat.mul_div_cancel' (Nat.gcd_dvd_right m b.natAbs)
  have hq : 0 < Q := Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left ..)) hg
  have ha : g ≤ b.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hb) (Nat.gcd_dvd_right ..)
  refine ⟨Q, hq, Nat.div_le_self .., ?_, ?_⟩
  · have he : m ≤ b.natAbs*Q := hm'.symm.trans_le (Nat.mul_le_mul_right Q ha)
    have hr : (m:ℝ) ≤ (b.natAbs:ℝ)*Q := by exact_mod_cast he
    have habs : (b.natAbs:ℝ) = |(b:ℝ)| := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rw [habs] at hr
    exact hr
  · intro n c hc
    have hcop : Nat.Coprime Q A := Nat.coprime_div_gcd_div_gcd hg
    have he : b.natAbs*n = c.natAbs*m := by
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hc
    have ht : A*n = Q*c.natAbs := by
      apply Nat.eq_of_mul_eq_mul_left hg
      rw [← mul_assoc, ← mul_assoc, hm', hb', he, mul_comm]
    exact hcop.dvd_of_dvd_mul_left (by rw [ht]; exact dvd_mul_right Q c.natAbs)

lemma mean_power {ι : Type*} (S : Finset ι) (hs : S.Nonempty)
    (v : ι → ℝ) (hv : ∀ z ∈ S, 0 ≤ v z) (k : ℕ) :
    ((∑ z ∈ S, v z) / S.card)^k * S.card ≤ ∑ z ∈ S, v z ^ k := by
  have hc : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
  have hw : ∑ _z ∈ S, (S.card:ℝ)⁻¹ = 1 := by
    rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc.ne']
  have h := (convexOn_pow (𝕜:=ℝ) k).map_sum_le
    (fun _ _ => inv_nonneg.mpr hc.le) hw (p:=v) (fun z hz => hv z hz)
  simp only [smul_eq_mul, ← div_eq_inv_mul, ← sum_div] at h
  exact (le_div_iff₀ hc).mp h

def den (q : ℕ × ℕ → ℕ) (z : ℕ × ℕ) : ℕ := z.1*z.2*q z

lemma den_pos {G H : ℕ} {z : ℕ × ℕ} (hz : z ∈ box G H)
    {q : ℕ × ℕ → ℕ} (hq : 0 < q z) : 0 < den q z := by
  obtain ⟨hg,hh⟩ := mem_product.mp hz
  exact Nat.mul_pos (Nat.mul_pos (mem_Icc.mp hg).1 (mem_Icc.mp hh).1) hq

theorem moment {G H Q k : ℕ} (hQ : 0 < Q) {C : ℝ} (hC : 0 ≤ C)
    {S : Finset (ℕ × ℕ)} (hs : S.Nonempty) (hsub : S ⊆ box G H)
    {q : ℕ × ℕ → ℕ} (hq : ∀ z ∈ S, 0 < q z)
    (hd : ∀ z ∈ S, Q ∣ den q z)
    {v : ℕ × ℕ → ℝ} (hv : ∀ z ∈ S, 0 ≤ v z)
    (hb : ∀ z ∈ S, v z ^ k * q z ≤ C) :
    (Q:ℝ) * (((∑ z ∈ S, v z) / S.card)^k * S.card) ≤
      C * (G*H*Q.divisors.card^2 : ℕ) := by
  have hpoint (z : ℕ × ℕ) (hz : z ∈ S) :
      (Q:ℝ) * v z ^ k ≤ C * Nat.gcd Q (z.1*z.2) := by
    have hdv : Q ∣ Nat.gcd Q (z.1*z.2) * q z :=
      factor (dvd_refl Q) (hd z hz)
    have hle := Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hQ) (hq z hz)) hdv
    have hle' : (Q:ℝ) ≤ Nat.gcd Q (z.1*z.2) * (q z:ℝ) := by exact_mod_cast hle
    refine (mul_le_mul_of_nonneg_right hle' (pow_nonneg (hv z hz) k)).trans ?_
    rw [show (Nat.gcd Q (z.1*z.2):ℝ) * q z * v z ^ k =
        v z ^ k * q z * Nat.gcd Q (z.1*z.2) by ring]
    exact mul_le_mul_of_nonneg_right (hb z hz) (Nat.cast_nonneg _)
  have hsum : ∑ z ∈ S, Nat.gcd Q (z.1*z.2) ≤ G*H*Q.divisors.card^2 :=
    (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _).trans
      (gcd_double G H Q hQ)
  calc
    _ ≤ (Q:ℝ) * ∑ z ∈ S, v z ^ k :=
      mul_le_mul_of_nonneg_left (mean_power S hs v hv k) (Nat.cast_nonneg _)
    _ ≤ C * ∑ z ∈ S, (Nat.gcd Q (z.1*z.2):ℝ) := by
      rw [mul_sum, mul_sum]
      exact sum_le_sum hpoint
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hsum) hC

lemma reciprocal {m Q : ℕ} (hm : 0 < m)
    {b : ℤ} (hr : (m:ℝ) ≤ |(b:ℝ)| * Q)
    {α E : ℝ} (hb : |m*α-b| ≤ E) : 1 ≤ (|α|+E)*(Q:ℝ) := by
  have hE := (abs_nonneg _).trans hb
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have h₁ : |(b:ℝ)| ≤ (m:ℝ) * (|α|+E) := by
    calc
      _ = |m*α - (m*α - b)| := by rw [sub_sub_cancel]
      _ ≤ |m*α| + |m*α-b| := abs_sub ..
      _ ≤ _ := by
        rw [abs_mul, Nat.abs_cast, mul_add]
        exact add_le_add le_rfl (hb.trans (le_mul_of_one_le_left hE hm'))
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hm : 0 < (m:ℝ))
  rw [mul_one, ← mul_assoc]
  exact hr.trans (mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg _))

/-- All approximating numerators vanish if each admissible denominator
is separated from zero at the scale of the phase plus the residual. -/
theorem eliminate {G H k : ℕ} {C D E α : ℝ} (hC : 0 ≤ C)
    {S : Finset (ℕ × ℕ)} (hsub : S ⊆ box G H)
    {q : ℕ × ℕ → ℕ} (hq : ∀ z ∈ S, 0 < q z)
    {v : ℕ × ℕ → ℝ} (hv : ∀ z ∈ S, 0 ≤ v z)
    (hb : ∀ z ∈ S, v z ^ k * q z ≤ C)
    {b : ℕ × ℕ → ℤ} (hD : ∀ z ∈ S, (den q z:ℝ) ≤ D)
    (hE : ∀ z ∈ S, |den q z*α-b z| ≤ E) (he : 2*D*E < 1)
    (hsmall : ∀ Q : ℕ, 0 < Q → (Q:ℝ) ≤ D →
      (Q:ℝ) * (((∑ z ∈ S, v z) / S.card)^k * S.card) ≤
        C * (G*H*Q.divisors.card^2 : ℕ) → (|α|+E)*(Q:ℝ) < 1) :
    ∀ z ∈ S, b z = 0 := by
  intro z hz
  by_contra hn
  have hp := den_pos (hsub hz) (hq z hz)
  obtain ⟨Q,hQ,hQle,hr,hd⟩ := denominator hp hn
  have hdiv (w : ℕ × ℕ) (hw : w ∈ S) : Q ∣ den q w :=
    hd _ (b w) (cross (hD z hz) (hD w hw) (hE z hz) (hE w hw) he)
  have hm := moment hQ hC ⟨z,hz⟩ hsub hq hdiv hv hb
  have hQD := (Nat.cast_le (α:=ℝ) |>.mpr hQle).trans (hD z hz)
  exact (hsmall Q hQ hQD hm).not_ge (reciprocal hp hr (hE z hz))


lemma dilute {n m T r : ℝ} (hm : 0 < m) (hmn : m ≤ n) (hr : 0 ≤ r)
    (ht : n*r ≤ T) (l : ℕ) : n*r^(l+1) ≤ (T/m)^(l+1)*m := by
  have hl : r ≤ T/m := (le_div_iff₀ hm).mpr (by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hmn hr).trans ht)
  calc
    _ = r^l * (n*r) := by ring
    _ ≤ (T/m)^l * T :=
      mul_le_mul (pow_le_pow_left₀ hr hl l) ht
        (mul_nonneg (hm.le.trans hmn) hr) (pow_nonneg (hr.trans hl) l)
    _ = _ := by rw [pow_succ, mul_assoc, div_mul_cancel₀ T hm.ne']

/-- A version requiring only a lower bound on total mass and a divisor bound
up to D. The moment order is l+1, e.g. l=2 for cubics and l=3 for quartics. -/
theorem eliminate_of_mass {G H l : ℕ} {C D E α B r : ℝ} (hC : 0 ≤ C)
    {S : Finset (ℕ × ℕ)} (hsub : S ⊆ box G H)
    {q : ℕ × ℕ → ℕ} (hq : ∀ z ∈ S, 0 < q z)
    {v : ℕ × ℕ → ℝ} (hv : ∀ z ∈ S, 0 ≤ v z)
    (hb : ∀ z ∈ S, v z ^ (l+1) * q z ≤ C)
    {b : ℕ × ℕ → ℤ} (hD : ∀ z ∈ S, (den q z:ℝ) ≤ D)
    (hE : ∀ z ∈ S, |den q z*α-b z| ≤ E) (he : 2*D*E < 1)
    (hr : 0 ≤ r) (ht : (G:ℝ)*H*r ≤ ∑ z ∈ S, v z)
    (hB : ∀ Q : ℕ, 0 < Q → (Q:ℝ) ≤ D → (Q.divisors.card:ℝ) ≤ B)
    (hgap : (|α|+E)*C*B^2 < r^(l+1)) :
    ∀ z ∈ S, b z = 0 := by
  intro z hz
  have hc : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨z,hz⟩)
  have hmn : (S.card:ℝ) ≤ (G:ℝ)*H := by
    have h := card_le_card hsub
    rw [box, card_product, Nat.card_Icc, Nat.card_Icc, Nat.add_sub_cancel, Nat.add_sub_cancel] at h
    exact_mod_cast h
  have hN := hc.trans_le hmn
  have hrp := dilute hc hmn hr ht l
  have hE0 := (abs_nonneg _).trans (hE z hz)
  refine eliminate hC hsub hq hv hb hD hE he ?_ z hz
  intro Q hQ hQD hmoment
  have hh := (mul_le_mul_of_nonneg_left hrp (Nat.cast_nonneg Q : 0 ≤ (Q:ℝ))).trans hmoment
  have hB2 := pow_le_pow_left₀ (Nat.cast_nonneg _ : (0:ℝ) ≤ Q.divisors.card) (hB Q hQ hQD) 2
  have hqr : (Q:ℝ)*r^(l+1) ≤ C*B^2 := by
    apply le_of_mul_le_mul_left _ hN
    push_cast at hh
    calc
      _ = (Q:ℝ)*(G*H*r^(l+1)) := by ring
      _ ≤ _ := hh
      _ = ((G:ℝ)*H*C)*(Q.divisors.card:ℝ)^2 := by ring
      _ ≤ ((G:ℝ)*H*C)*B^2 := mul_le_mul_of_nonneg_left hB2 (mul_nonneg hN.le hC)
      _ = _ := by ring
  have hgap' := (mul_le_mul_of_nonneg_left hqr (add_nonneg (abs_nonneg α) hE0)).trans_lt
    (show (|α|+E)*(C*B^2) < r^(l+1) by rw [← mul_assoc]; exact hgap)
  apply lt_of_mul_lt_mul_right _ (pow_nonneg hr (l+1))
  rwa [one_mul, mul_assoc]

end Harmonic
