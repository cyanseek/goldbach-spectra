module

public import CountingBound

/-! # The third consecutive-prime window of Das, Eyyunni and Patil

Number the primes starting at index zero. We prove infinitude with
no bounded-gap input. Both real endpoints of the original window
are retained, including the closed endpoint on the right.
-/
@[expose] public section
noncomputable section

open Finset Nat

namespace ThirdWindow

def P (i : ℕ) := Nat.nth Nat.Prime i

theorem prime (i : ℕ) : (P i).Prime := Nat.prime_nth_prime i

theorem inc : StrictMono P := Nat.nth_strictMono Nat.infinite_setOfPred_prime

lemma index_le (i : ℕ) : i ≤ P i := inc.id_le i

/-- A uniform cluster with an arbitrary fixed safety factor C. -/
theorem clusters (C L : ℕ) :
    ∃ i H : ℕ, L < i ∧ 1 ≤ H ∧ C*H^3 + 1 < P i ∧ P (i+3) ≤ P i + H := by
  obtain ⟨a,b,ha,hb,hr⟩ := CountingBound.range
  obtain ⟨K,hK⟩ := exists_nat_gt (8*a*((C:ℝ)+6)+b+L+10)
  have hK' : L+2 < K := by
    have : (L:ℝ) + 2 < K := by
      have hh : 0 ≤ 8*a*((C:ℝ)+6) := by
        have : 0 ≤ a := by linarith
        positivity
      linarith
    exact_mod_cast this
  let H := K^2
  have hH : 1 ≤ H := Nat.one_le_pow _ _ (by omega)
  let M := H^4
  let i₀ := (C+3)*H^3
  have hi : L+1 < i₀ := by
    have hle : K ≤ H^3 := by
      dsimp [H]
      rw [← pow_mul]
      exact Nat.le_self_pow (by decide) _
    unfold i₀
    nlinarith
  have hc : C*H^3+1 < i₀ := by
    have : 0 < H^3 := by positivity
    unfold i₀
    nlinarith
  by_contra! he
  have hstep (j : ℕ) (hj : i₀ ≤ j) : P j + H < P (j+3) :=
    he j H (by omega) hH (lt_of_lt_of_le hc (hj.trans (index_le _)))
  have hl (r : ℕ) : 1 + r*H ≤ P (i₀ + 3*r) := by
    induction r with
    | zero => simpa using (prime i₀).one_le
    | succ r ih =>
      rw [Nat.succ_mul, Nat.mul_succ, ← add_assoc, ← add_assoc]
      have := hstep (i₀+3*r) (by omega)
      omega
  have hle : M+1 ≤ P ((C+6)*H^3) := by
    have hh := hl (H^3)
    rw [show i₀ + 3*H^3 = (C+6)*H^3 by unfold i₀; ring] at hh
    rw [show M = H^3*H by unfold M; ring]
    omega
  have hcard : M.primesLE.card ≤ (C+6)*H^3 := by
    rw [Nat.primesLE_card_eq_primeCounting]
    exact (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mpr hle
  have hM : 3 ≤ M := by
    dsimp [M,H]
    exact le_trans (by norm_num : 3 ≤ ((2:ℕ)^2)^4)
      (Nat.pow_le_pow_left (Nat.pow_le_pow_left (by omega) _) _)
  have hp : primorial M ≤ M^((C+6)*H^3) := by
    rw [primorial_eq_prod_primesLE]
    refine (prod_le_pow_card _ _ _ fun _ h => (Nat.mem_primesLE.mp h).1).trans ?_
    exact Nat.pow_le_pow_right (by omega) hcard
  have hk : (1:ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
  have hh : 1 ≤ (H:ℝ)^3 := by exact_mod_cast (Nat.one_le_pow _ _ hH)
  have hm' : 3 ≤ M^((C+6)*H^3) := hM.trans (Nat.le_self_pow (by positivity) _)
  have hu := hr _ M hm' hp
  push_cast at hu
  rw [Real.log_pow] at hu
  push_cast at hu
  have hlog : Real.log M ≤ 8*K := by
    dsimp [M,H]
    push_cast
    rw [Real.log_pow, Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < K)]
  have ha0 : 0 < a := by linarith
  have hupper : (M:ℝ) ≤ (8*a*((C:ℝ)+6)*K+b)*(H:ℝ)^3 := by
    have ha1 := mul_le_mul_of_nonneg_left hlog
      (by positivity : (0:ℝ) ≤ ((C:ℝ)+6)*(H:ℝ)^3)
    have ha2 := mul_le_mul_of_nonneg_left ha1 ha0.le
    have hb1 := mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ b)
    linarith
  have hlow : 8*a*((C:ℝ)+6)*K+b < (H:ℝ) := by
    dsimp [H]
    push_cast
    nlinarith [mul_lt_mul_of_pos_right hK (by linarith : (0:ℝ)<K),
      mul_le_mul_of_nonneg_left hk (by linarith : 0 ≤ b)]
  have hbad := hupper.trans_lt (mul_lt_mul_of_pos_right hlow (by positivity : 0 < (H:ℝ)^3))
  dsimp [M] at hbad
  push_cast at hbad
  linarith

/-- The sign of the comparison cannot reverse when the base is lowered by one. -/
theorem shift {a b c u v H x : ℕ} (ha : a ≤ H) (hb : b ≤ H) (hc : c ≤ H)
    (hH : 1 ≤ H) (hx : 10*H^3 < x)
    (h : (x+1+a)*(x+1+b)*(x+1+c) < (x+1)*(x+1+u)*(x+1+v)) :
    (x+a)*(x+b)*(x+c) < x*(x+u)*(x+v) := by
  let A := a+b+c
  let B := a*b+a*c+b*c
  let E := a*b*c
  let U := u+v
  let V := u*v
  have h₁ : A*(x+1)^2+B*(x+1)+E < U*(x+1)^2+V*(x+1) := by
    dsimp [A,B,E,U,V]
    linarith
  have h₂ : B+E < x := by
    have hb' : B ≤ H^2+H^2+H^2 := by
      dsimp [B]
      simp only [pow_two]
      exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul ha hb) (Nat.mul_le_mul ha hc))
        (Nat.mul_le_mul hb hc)
    have he' : E ≤ H^3 := by
      dsimp [E]
      rw [pow_succ,pow_two]
      exact Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc
    nlinarith [Nat.pow_le_pow_right hH (by decide : 2 ≤ 3)]
  have hau : A ≤ U := by
    by_contra! hlt
    have hu : u ≤ 3*H := by dsimp [U,A] at hlt; omega
    have hv : v ≤ 3*H := by dsimp [U,A] at hlt; omega
    have hv' : V < x+1 := by
      dsimp [V]
      nlinarith [Nat.mul_le_mul hu hv, Nat.pow_le_pow_right hH (by decide : 2 ≤ 3)]
    have hl := Nat.mul_le_mul_right ((x+1)^2) hlt
    have hm := Nat.mul_le_mul_right (x+1) hv'
    nlinarith
  have hj : A*x^2+B*x+E < U*x^2+V*x := by
    rcases hau.eq_or_lt with he|he
    · rw [he] at h₁ ⊢
      have hv : B < V := by
        by_contra! he'
        nlinarith [Nat.mul_le_mul_right (x+1) he']
      nlinarith [Nat.mul_le_mul_right x hv]
    · have hh : 1 ≤ x := by omega
      nlinarith [Nat.mul_le_mul_right (x^2) he,Nat.mul_le_mul_right x h₂,
        Nat.mul_le_mul_left E hh]
  dsimp [A,B,E,U,V] at hj
  linarith

def E₃ (i : ℕ) : Prop := ∀ q r : ℕ, q.Prime → r.Prime → P i < q → q < r →
  ¬ ((P (i+1) : ℝ) * P (i+2) * P (i+3) / (P i * (q:ℝ)) < r ∧
     (r:ℝ) ≤ 1 + ((P (i+1):ℝ)-1) * (P (i+2)-1 : ℝ) * (P (i+3)-1 : ℝ) /
       (((P i : ℝ)-1) * ((q:ℝ)-1)))

def value (i k : ℕ) := primorial (P (i+k)) / P i

def Y₃ : Set ℕ := {n | ∃ i, 11 ≤ P i ∧ E₃ i ∧ n = value i 3}

theorem third {i H : ℕ} (hH : 1 ≤ H) (hx : 10*H^3+1 < P i)
    (hs : P (i+3) ≤ P i + H) : E₃ i := by
  intro q r hq hr h1 h2 hbad
  have h0 := (prime i).one_lt
  have hp : 1 < (P i : ℝ) := by exact_mod_cast h0
  have hq' : 1 < (q : ℝ) := by exact_mod_cast hq.one_lt
  have hd : (0:ℝ) < P i * (q:ℝ) := by positivity
  have hd' := mul_pos (sub_pos.mpr hp) (sub_pos.mpr hq')
  have hh := (div_lt_iff₀ hd).mp hbad.1
  have ha : P (i+1)*P (i+2)*P (i+3) < P i*q*r := by
    rw [mul_comm (r:ℝ)] at hh
    exact_mod_cast hh
  have hle : P i ≤ P (i+1) := (inc (by omega : i < i+1)).le
  have hl2 : P (i+1) ≤ P (i+2) := (inc (by omega : i+1 < i+2)).le
  have hl3 : P (i+2) ≤ P (i+3) := (inc (by omega : i+2 < i+3)).le
  have hf := shift (a:=P (i+1)-P i) (b:=P (i+2)-P i) (c:=P (i+3)-P i)
    (u:=q-P i) (v:=r-P i) (H:=H) (x:=P i-1)
    (by omega) (by omega) (by omega) hH (by omega)
    (by rw [show P i-1+1 = P i by omega, Nat.add_sub_of_le hle,
           Nat.add_sub_of_le (hle.trans hl2), Nat.add_sub_of_le ((hle.trans hl2).trans hl3),
           Nat.add_sub_of_le h1.le, Nat.add_sub_of_le (h1.trans h2).le]
        exact ha)
  rw [show P i-1+(P (i+1)-P i) = P (i+1)-1 by omega,
      show P i-1+(P (i+2)-P i) = P (i+2)-1 by omega,
      show P i-1+(P (i+3)-P i) = P (i+3)-1 by omega,
      show P i-1+(q-P i) = q-1 by omega,show P i-1+(r-P i) = r-1 by omega] at hf
  have ht : ((P (i+1):ℝ)-1)*((P (i+2):ℝ)-1)*((P (i+3):ℝ)-1) <
      ((P i:ℝ)-1)*((q:ℝ)-1)*((r:ℝ)-1) := by
    have hcast := (Nat.cast_lt (α:=ℝ)).mpr hf
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul] at hcast
    simp only [Nat.cast_sub (prime (i+1)).one_le, Nat.cast_sub (prime (i+2)).one_le,
      Nat.cast_sub (prime (i+3)).one_le, Nat.cast_sub (prime i).one_le,
      Nat.cast_sub hq.one_le,Nat.cast_sub hr.one_le,Nat.cast_one] at hcast
    exact hcast
  have hh' := (div_lt_iff₀ hd').mpr (by rw [mul_comm ((r:ℝ)-1)]; exact ht :
    ((P (i+1):ℝ)-1)*((P (i+2):ℝ)-1)*((P (i+3):ℝ)-1) <
      ((r:ℝ)-1)*(((P i:ℝ)-1)*((q:ℝ)-1)))
  linarith only [hh',hbad.2]

lemma value_large (i k : ℕ) (hk : 0 < k) : P i < value i k := by
  have hh := inc (show i < i+k by omega)
  have hd := (prime (i+k)).dvd_primorial
  have hco := (Nat.coprime_primes (prime (i+k)) (prime i)).mpr hh.ne'
  have hi := (prime i).dvd_primorial_iff.mpr hh.le
  have hv : P (i+k) ∣ value i k :=
    hco.dvd_of_dvd_mul_left (by unfold value; rw [Nat.mul_div_cancel' hi]; exact hd)
  exact hh.trans_le (Nat.le_of_dvd ((Nat.div_pos
    (Nat.le_of_dvd (primorial_pos _) hi) (prime i).pos)) hv)

theorem question_seven_second : Y₃.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro L
  obtain ⟨i,H,hi,hH,hp,hw⟩ := clusters 10 (L+11)
  have := index_le i
  exact ⟨value i 3,⟨i,by omega,third hH hp hw,rfl⟩,
    (show L < P i by omega).trans (value_large _ _ (by decide))⟩


def exceptions (H X : ℕ) : Finset ℕ := by
  classical
  exact (range (X+1)).filter fun i => 10*H^3+1 < P i ∧ P i ≤ X ∧ ¬E₃ i

lemma telescope (f : ℕ → ℕ) (hf : Monotone f) (n : ℕ) :
    (∑ i ∈ range n, (f (i+3)-f i)) + f 0 + f 1 + f 2 =
      f n + f (n+1) + f (n+2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have := hf (by omega : n ≤ n+3)
    change _ = f (n+1)+f (n+2)+f (n+3)
    omega

/-- Number of exceptional starting primes in the full interval
10 H^3 + 1 < p ≤ X. This includes triples running past the upper endpoint. -/
theorem exception_bound {H : ℕ} (hH : 1 ≤ H) (X : ℕ) :
    (exceptions H X).card * H ≤ 3*(X+H) := by
  classical
  let f (i : ℕ) := min (P i) (X+H)
  have hf : Monotone f := fun _ _ h => min_le_min_right _ (inc.monotone h)
  have h1 : (exceptions H X).card * H ≤ ∑ i ∈ range (X+1), (f (i+3)-f i) := by
    calc
      _ = ∑ _ ∈ exceptions H X, H := by simp
      _ ≤ ∑ i ∈ exceptions H X, (f (i+3)-f i) := by
        refine sum_le_sum fun i hi => ?_
        obtain ⟨_,hl,hu,he⟩ := mem_filter.mp hi
        have hgt : P i + H < P (i+3) := lt_of_not_ge fun h => he (third hH hl h)
        dsimp [f]
        omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _
  have h2 := telescope f hf (X+1)
  have hu (i : ℕ) : f i ≤ X+H := min_le_right _ _
  have := hu (X+1)
  have := hu (X+1+1)
  have := hu (X+1+2)
  omega

end ThirdWindow
