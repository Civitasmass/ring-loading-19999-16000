module

public import C95.Sec8_Final

/-! The ring loading bound, in the original units. -/
@[expose] public section

namespace C95

theorem ring_loading_upper_bound : RingLoadingGoal := by
  by_contra h
  obtain ⟨rs, hnorm⟩ := reduce_to_normalized h
  obtain ⟨C, _⟩ := exists_two_references hnorm
  exact no_two_ref_context C

theorem ring_loading_19999_16000
    (m : ℕ) (u v : Fin m → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hd : ∀ i, u i + v i ≤ 1) :
    ∃ z : Fin m → ℝ, (∀ i, z i = v i ∨ z i = -u i) ∧
      ∀ k : Fin (m + 1),
        |(∑ i : Fin m with i.1 < k.1, z i) - (∑ i : Fin m with k.1 ≤ i.1, z i)|
          ≤ 19999 / 16000 :=
  ring_loading_upper_bound m u v hu hv hd

end C95
