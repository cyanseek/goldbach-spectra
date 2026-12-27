module

public import FullResidues

/-! A false positive if the original half-interval test is used outside its range. -/

@[expose] public section

open OneSample FullResidues Finset

namespace SampleBoundary

/-- The original threshold incorrectly declares 9 prime if it is used at
    modulus 10, where 9 lies outside its proven half-interval. -/
theorem old_threshold_fails :
    ¬Nat.Prime 9 ∧ 7/8 < query 10 (exactData 10) 9 := by
  refine ⟨by decide, ?_⟩
  rw [query_eq (by decide) (by decide)]
  have hs : Summable (fun j : ℕ => atom (9 + 10*j)) :=
    atom_summable.comp_injective (progression_injective 9)
  let I : Finset ℕ := {0,1,2,4,5,7,8}
  have h9 : mass 9 = 1/2 := by
    simpa using small_power (p:=3) (k:=2) (by decide) (by decide)
  have h49 : mass 49 = 1/2 := by
    simpa using small_power (p:=7) (k:=2) (by decide) (by decide)
  calc
    _ < (9 : ℝ)^2 * ∑ j ∈ I, atom (9+10*j) := by
      norm_num [I, atom, h9, h49, mass_prime (by decide : Nat.Prime 19),
        mass_prime (by decide : Nat.Prime 29), mass_prime (by decide : Nat.Prime 59),
        mass_prime (by decide : Nat.Prime 79), mass_prime (by decide : Nat.Prime 89)]
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left (hs.sum_le_tsum I fun _ _ => atom_nonneg _) (by positivity)

end SampleBoundary
