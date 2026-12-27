module

public import Mathlib

/-!
# A dyadic Fourier power reads a sum of rational squares

The decoder takes an exact algebraic input. Its restriction to the
cyclotomic field is the constant coefficient in the power basis.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace DyadicPower

variable {r : ℕ} {z : ℂ}

lemma independent (hr : ∃ k : ℕ, r = 2^k) (hz : IsPrimitiveRoot z (2*r)) :
    LinearIndependent ℚ (fun i : Fin r => z ^ (i:ℕ)) := by
  obtain ⟨k,rfl⟩ := hr
  have he : (minpoly ℚ z).natDegree = 2^k := by
    rw [← Polynomial.cyclotomic_eq_minpoly_rat hz (by positivity),
      Polynomial.natDegree_cyclotomic, mul_comm, ← pow_succ,
      Nat.totient_prime_pow Nat.prime_two (by omega)]
    simp
  have h := linearIndependent_pow (K:=ℚ) z
  rw [he] at h
  exact h

lemma half_turn (hr : 0 < r) (hz : IsPrimitiveRoot z (2*r)) : z^r = -1 := by
  have he : z^r * z^r = 1 := by rw [← pow_add,← two_mul,hz.pow_eq_one]
  exact (mul_self_eq_one_iff.mp he).resolve_left
    (hz.pow_ne_one_of_pos_of_lt hr.ne' (by omega))

lemma constant_term (hr : ∃ k : ℕ, r = 2^k) (hz : IsPrimitiveRoot z (2*r)) :
    ∃ L : ℂ →ₗ[ℚ] ℚ, L 1 = 1 ∧ ∀ k : ℕ, 0 < k → k < r → L (z^k) = 0 := by
  have hpos : 0 < r := by obtain ⟨k,rfl⟩ := hr; positivity
  let b := Module.Basis.span (independent hr hz)
  let root : Fin r := ⟨0,hpos⟩
  obtain ⟨L,hL⟩ := LinearMap.exists_extend (b.coord root)
  have ha (i : Fin r) : L (z^(i:ℕ)) = if i = root then 1 else 0 := by
    have ht := LinearMap.congr_fun hL (b i)
    rw [Module.Basis.coord_apply,Module.Basis.repr_self,Finsupp.single_apply] at ht
    change L ((b i).val) = _ at ht
    rw [show (b i).val = z^(i:ℕ) by unfold b; rw [Module.Basis.span_apply]] at ht
    exact ht
  refine ⟨L,?_,?_⟩
  · simpa [root] using ha root
  · intro k hk hkr
    have hne : (⟨k,hkr⟩ : Fin r) ≠ root := fun h =>
      hk.ne (congrArg Fin.val h).symm
    exact (ha ⟨k,hkr⟩).trans (ite_eq_right hne)

lemma orthogonal (hr : 0 < r) (hz : IsPrimitiveRoot z (2*r))
    (L : ℂ →ₗ[ℚ] ℚ) (h1 : L 1 = 1)
    (h0 : ∀ k : ℕ, 0 < k → k < r → L (z^k) = 0) (i j : Fin r) :
    L ((z ^ (i:ℕ)) * conj (z ^ (j:ℕ))) = if i = j then 1 else 0 := by
  have hunit : z^(j:ℕ) * conj (z^(j:ℕ)) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,
      hz.norm'_eq_one (by omega),one_pow,one_pow,Complex.ofReal_one]
  split
  next he => rw [he,hunit,h1]
  next he =>
    have hne : i.val ≠ j.val := fun h => he (Fin.ext h)
    rcases lt_or_gt_of_ne hne with h|h
    · have ht : (z:ℂ)^(i:ℕ) * conj (z^(j:ℕ)) = -(z^((i:ℕ)+r-j.val)) := by
        have hk : z^((i:ℕ)+r-j.val) * z^(j:ℕ) = -(z^(i:ℕ)) := by
          rw [← pow_add, Nat.sub_add_cancel (by omega),pow_add,half_turn hr hz]
          ring
        calc
          _ = -(z^((i:ℕ)+r-j.val) * z^(j:ℕ)) * conj (z^(j:ℕ)) := by rw [hk,neg_neg]
          _ = _ := by rw [neg_mul,mul_assoc,hunit,mul_one]
      rw [ht,map_neg,h0 _ (by omega) (by omega),neg_zero]
    · have ht : z^(i:ℕ) = z^((i:ℕ)-j.val) * z^(j:ℕ) := by
        rw [← pow_add,Nat.sub_add_cancel h.le]
      rw [ht,mul_assoc,hunit,mul_one,h0 _ (by omega) (by omega)]

def power (z : ℂ) (a : Fin r → ℚ) : ℝ := ‖∑ i, (a i:ℂ) * z^(i:ℕ)‖^2

theorem decode (hr : ∃ k : ℕ, r = 2^k) (hz : IsPrimitiveRoot z (2*r)) :
    ∃ L : ℂ →ₗ[ℚ] ℚ, ∀ a : Fin r → ℚ, L (power z a) = ∑ i, a i ^ 2 := by
  obtain ⟨L,h1,h0⟩ := constant_term hr hz
  have hpos : 0 < r := by obtain ⟨k,rfl⟩ := hr; positivity
  refine ⟨L,fun a => ?_⟩
  rw [power,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,map_sum,
    sum_mul_sum,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_sum]
  have hd (j : Fin r) : L ((a i:ℂ)*z^(i:ℕ) * conj ((a j:ℂ)*z^(j:ℕ))) =
      (a i * a j) * (if i = j then 1 else 0) := by
    have he : (a i:ℂ)*z^(i:ℕ) * conj ((a j:ℂ)*z^(j:ℕ)) =
        (a i * a j) • (z^(i:ℕ) * conj (z^(j:ℕ))) := by
      rw [Rat.smul_def,Rat.cast_mul,map_mul,map_ratCast]
      ring
    rw [he,map_smul,orthogonal hpos hz L h1 h0,smul_eq_mul]
  simp_rw [hd]
  simp [pow_two]

def mass (x y : Fin r → ℚ) := ∑ i, (x i + y i)
def ordered (x y : Fin r → ℚ) := 2 * ∑ i, x i * y i
def bit (x : Fin r → ℚ) : Prop := ∀ i, x i = 0 ∨ x i = 1

/-- The single-power identity uses known population and binary labels. -/
theorem one_power (hr : ∃ k : ℕ, r = 2^k) (hz : IsPrimitiveRoot z (2*r)) :
    ∃ L : ℂ →ₗ[ℚ] ℚ, ∀ x y : Fin r → ℚ, bit x → bit y →
    ordered x y = mass x y - L (power z (x-y)) ∧
    ordered x y = L (power z (x+y)) - mass x y := by
  obtain ⟨L,hL⟩ := decode hr hz
  refine ⟨L,fun x y hx hy => ?_⟩
  unfold ordered mass
  rw [hL,hL,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  constructor <;> apply sum_congr rfl <;> intro i _
  all_goals rcases hx i with hi|hi <;> rcases hy i with hj|hj <;> norm_num [hi,hj]

/-- Two powers suffice without knowing population, even over rational weights. -/
theorem two_powers (hr : ∃ k : ℕ, r = 2^k) (hz : IsPrimitiveRoot z (2*r)) :
    ∃ L : ℂ →ₗ[ℚ] ℚ, ∀ x y : Fin r → ℚ,
    ordered x y = (L (power z (x+y)) - L (power z (x-y))) / 2 := by
  obtain ⟨L,hL⟩ := decode hr hz
  refine ⟨L,fun x y => ?_⟩
  rw [ordered,hL,hL,mul_sum,← sum_sub_distrib,sum_div]
  apply sum_congr rfl
  intro i _
  simp only [Pi.add_apply,Pi.sub_apply]
  ring

/-- A representative may have to be moved to the other half of the group.
For the primitive characters this introduces a known local sign. -/
theorem signed_binary (hr : ∃ k : ℕ, r = 2^k) (hz : IsPrimitiveRoot z (2*r)) :
    ∃ L : ℂ →ₗ[ℚ] ℚ, ∀ s x y : Fin r → ℚ, (∀ i, s i ^ 2 = 1) → bit x → bit y →
    ordered x y = mass x y - L (power z (s*(x-y))) ∧
    ordered x y = L (power z (s*(x+y))) - mass x y := by
  obtain ⟨L,hL⟩ := decode hr hz
  refine ⟨L,fun s x y hs hx hy => ?_⟩
  have he (a : Fin r → ℚ) : L (power z (s*a)) = ∑ i, a i ^ 2 := by
    rw [hL]
    apply sum_congr rfl
    intro i _
    rw [Pi.mul_apply,mul_pow,hs,one_mul]
  unfold ordered mass
  rw [he,he,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  constructor <;> apply sum_congr rfl <;> intro i _
  all_goals rcases hx i with hi|hi <;> rcases hy i with hj|hj <;> norm_num [hi,hj]

/-- The first polynomial has five singleton orbits. The second has one
double and one singleton. Their Fourier powers are identical. -/
theorem five_vs_three (hz : IsPrimitiveRoot z 16) :
    ‖1 + z^2 + z^4 + z^6 + z^7‖^2 = ‖2*z + z^3‖^2 := by
  have h : z^8 = -1 := half_turn (by decide) hz
  have hn := hz.ne_zero (by decide)
  have hc (i : ℕ) (hi : i ≤ 7) : z^7 * conj (z^i) = z^(7-i) := by
    have hu : z^i * conj (z^i) = 1 := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,
        hz.norm'_eq_one (by decide),one_pow,one_pow,Complex.ofReal_one]
    calc
      _ = (z^(7-i) * z^i) * conj (z^i) := by rw [← pow_add,Nat.sub_add_cancel hi]
      _ = _ := by rw [mul_assoc,hu,mul_one]
  apply Complex.ofReal_injective
  rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,
    ← Complex.mul_conj,← Complex.mul_conj]
  apply mul_right_cancel₀ (pow_ne_zero 7 hn)
  have hu : z^7 * conj (1 + z^2 + z^4 + z^6 + z^7) =
      z^7 + z^5 + z^3 + z + 1 := by
    rw [map_add,map_add,map_add,map_add,map_one,mul_add,mul_add,mul_add,mul_add,
      mul_one,hc 2 (by decide),hc 4 (by decide),hc 6 (by decide),hc 7 (by decide)]
    norm_num
  have hv : z^7 * conj (2*z + z^3) = 2*z^6 + z^4 := by
    rw [map_add,map_mul,map_ofNat,mul_add,mul_left_comm (z^7) 2,hc 3 (by decide)]
    rw [show z^7 * conj z = z^6 by simpa using hc 1 (by decide)]
  rw [mul_assoc,mul_assoc (2*z+z^3),mul_comm _ (z^7),hu,mul_comm _ (z^7),hv]
  linear_combination (1 + z + z^2 + 2*z^3 + z^4 + z^5 + z^6) * h

end DyadicPower
