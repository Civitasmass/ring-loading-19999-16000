module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Solution

/-!
Independent top-level check stated using only Mathlib types (`ℕ`, `Fin`, `ℝ`, `Finset.sum`),
with no custom definitions from `C95`.
-/

@[expose] public section

theorem verified_ring_loading_constant :
    ∀ (m : ℕ) (u v : Fin m → ℝ),
      (∀ i, 0 ≤ u i) → (∀ i, 0 ≤ v i) → (∀ i, u i + v i ≤ 1) →
      ∃ z : Fin m → ℝ, (∀ i, z i = v i ∨ z i = -u i) ∧
        ∀ k : Fin (m + 1),
          |(∑ i : Fin m with i.1 < k.1, z i) - (∑ i : Fin m with k.1 ≤ i.1, z i)|
            ≤ 19999 / 16000 :=
  ring_loading_19999_16000

#check @verified_ring_loading_constant
#print axioms verified_ring_loading_constant
