module

public import RecordPairs
public import SpanGram

/-!
# From a Gram energy inequality to genuine sparsely totient numbers
-/

@[expose] public section
noncomputable section
open Finset RecordMoments SpanSums
open scoped Classical

namespace RecordPairs

/-- The inputs are a finite list of disjoint prime exchanges, admissible
small moduli and a single strict quadratic energy inequality. -/
theorem local_gram_lower_bound {ι J : Type*} [Fintype J] {S : Finset ι}
    {Y B k b c : ℕ} {l r : ι → ℕ} {p e a : J → ℕ} {d : ℝ}
    (h : Pairs Y l r S)
    (hk : 1 ≤ k) (hb : 4 ≤ B) (hz : 4*(B:ℝ)^(k+1) < (Y:ℝ)-1)
    (hw : (∑ i ∈ S, ((r i:ℝ) - l i)) ≤ (B:ℝ)/4)
    (hp : ∀ j, (p j).Prime ∧ e j ≤ p j-1 ∧ e j*(p j-1) ≤ k ∧ 2*B+1 < p j^(e j))
    (hd : 0 ≤ d) (hdiag : ∀ i ∈ S, d ≤ vector l r p a i ⬝ᵥ vector l r p a i)
    (he : (b:ℝ) * energy (vector l r p a) S < (((c:ℝ)+1)*d)^2) :
    (S.card - c).choose b ≤ (localRecords Y B).card :=
  (choose_bound _ (robust_span _ hd hdiag he)).trans (exchange_sums h hk hb hz hw hp)

/-- A consequence for the unrestricted record count. -/
theorem gram_lower_bound {ι J : Type*} [Fintype J] {S : Finset ι}
    {Y B k b c : ℕ} {l r : ι → ℕ} {p e a : J → ℕ} {d : ℝ}
    (h : Pairs Y l r S)
    (hk : 1 ≤ k) (hb : 4 ≤ B) (hz : 4*(B:ℝ)^(k+1) < (Y:ℝ)-1)
    (hw : (∑ i ∈ S, ((r i:ℝ) - l i)) ≤ (B:ℝ)/4)
    (hp : ∀ j, (p j).Prime ∧ e j ≤ p j-1 ∧ e j*(p j-1) ≤ k ∧ 2*B+1 < p j^(e j))
    (hd : 0 ≤ d) (hdiag : ∀ i ∈ S, d ≤ vector l r p a i ⬝ᵥ vector l r p a i)
    (he : (b:ℝ) * energy (vector l r p a) S < (((c:ℝ)+1)*d)^2) :
    (S.card - c).choose b ≤ ((range (2 * primorial Y)).filter isRecord).card :=
  span_lower_bound h hk hb hz hw hp (robust_span _ hd hdiag he)

end RecordPairs
