module

public import Mathlib

/-!
# Rational twists of matched arcs

At each prime the main term is the Fourier transform of the
indicator excluding two residues. The identities below retain
the case in which those residues coincide, including modulus 2.
-/
@[expose] public section
noncomputable section

open Finset ZMod
open scoped Classical
namespace Matched

variable {q : ℕ} [NeZero q]

lemma invert (f : ZMod q → ℂ) (t : ZMod q) :
    (∑ h : ZMod q, dft f (-h) * stdAddChar (h*t)) = (q:ℂ)*f (-t) := by
  have h := congrFun (dft_dft f) t
  simp only [dft_apply (dft f), smul_eq_mul] at h
  refine Eq.trans ?_ h
  refine Fintype.sum_equiv (Equiv.neg (ZMod q)) _ _ fun x => ?_
  change dft f (-x)*stdAddChar (x*t) = stdAddChar (-(-x*t))*dft f (-x)
  rw [neg_mul, neg_neg, mul_comm]

theorem translated (f g : ZMod q → ℂ) (N b : ZMod q) :
    (∑ h : ZMod q, dft f (-h) * dft g (-(h+b)) * stdAddChar (-(N*h))) =
      (q:ℂ) * ∑ u : ZMod q, f (N-u) * g u * stdAddChar (u*b) := by
  simp only [dft_apply g, smul_eq_mul, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  have h := invert f (u-N)
  rw [neg_sub] at h
  calc
    _ = ∑ h : ZMod q, (dft f (-h) * stdAddChar (h*(u-N))) *
        (g u * stdAddChar (u*b)) := by
          refine sum_congr rfl fun h _ => ?_
          have hψ : stdAddChar (-(u * -(h+b))) * stdAddChar (-(N*h)) =
              stdAddChar (h*(u-N)) * stdAddChar (u*b) := by
            rw [← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul]
            congr 1
            ring
          calc
            _ = (dft f (-h)*g u)*(stdAddChar (-(u * -(h+b))) *
                stdAddChar (-(N*h))) := by ring
            _ = _ := by rw [hψ]; ring
    _ = _ := by rw [← sum_mul,h]; ring

def nonzeroMask (u : ZMod q) : ℂ := if u=0 then 0 else 1

def localCoeff (h : ZMod q) : ℂ := if h=0 then (q:ℂ)-1 else -1

theorem mask_dft (h : ZMod q) : dft nonzeroMask (-h) = localCoeff h := by
  have h1 : nonzeroMask = fun u : ZMod q => (1:ℂ) - if u = 0 then 1 else 0 := by
    ext u
    by_cases hu : u = 0 <;> simp [nonzeroMask,hu]
  rw [h1,dft_apply]
  simp only [smul_eq_mul,mul_neg,neg_neg,mul_sub,mul_one,mul_ite,mul_zero,
    sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,zero_mul,AddChar.map_zero_eq_one]
  by_cases he : h=0
  · simp [he,localCoeff,ZMod.card]
  · have hh : (stdAddChar.mulShift h : AddChar (ZMod q) ℂ) ≠ 1 :=
      (ZMod.isPrimitive_stdAddChar q) he
    have hz := AddChar.sum_eq_zero_of_ne_one hh
    simp only [AddChar.mulShift_apply] at hz
    rw [show (∑ i : ZMod q, stdAddChar (i * h)) = ∑ i : ZMod q, stdAddChar (h*i)
      from sum_congr rfl fun i _ => by rw [mul_comm], hz]
    simp [localCoeff,he]

theorem local_identity (N b : ZMod q) :
    (∑ h : ZMod q, localCoeff h * localCoeff (h+b) * stdAddChar (-(N*h))) =
      (q:ℂ) * ∑ u : ZMod q,
        if u ≠ 0 ∧ u ≠ N then stdAddChar (u*b) else 0 := by
  have h := translated nonzeroMask nonzeroMask N b
  simp only [mask_dft] at h
  rw [h]
  congr 1
  refine sum_congr rfl fun u _ => ?_
  by_cases h₀ : u=0
  · simp [h₀,nonzeroMask]
  by_cases h₁ : u=N
  · simp [h₁,nonzeroMask]
  simp [nonzeroMask,h₀,h₁,sub_eq_zero,Ne.symm h₁]

end Matched
