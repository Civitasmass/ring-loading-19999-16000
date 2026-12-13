/-
Copyright (c) 2026 Jing Qian. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import C95

/-!
# Proved Solution

Provides the complete, unconditional, kernel-verified Lean 4 proof of
`ring_loading_19999_16000` matching `Challenge.lean` identically.
-/

@[expose] public section

/-- Complete proof of Theorem 1.1 (`C_95 ≤ 19999 / 16000`), re-exported from `C95.Main`. -/
theorem ring_loading_19999_16000
    (m : ℕ) (u v : Fin m → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hd : ∀ i, u i + v i ≤ 1) :
    ∃ z : Fin m → ℝ, (∀ i, z i = v i ∨ z i = -u i) ∧
      ∀ k : Fin (m + 1),
        |(∑ i : Fin m with i.1 < k.1, z i) - (∑ i : Fin m with k.1 ≤ i.1, z i)|
          ≤ 19999 / 16000 :=
  C95.ring_loading_19999_16000 m u v hu hv hd
