/-
Copyright (c) 2026 George A. Constantinides. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George A. Constantinides (selection, specification), Claude (formalisation, proof)
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Order.Interval.Set.Defs

/-!
# Signed-permutation folds: the definitions the statements read

Support module of `MiscMath/Analysis/SignedPermutationFolds.lean`. It holds the three
definitions that the roof's advertised statements are stated through, and nothing else, so
that they can be read, and if need be restated, on their own.

* `IsPolyhedron C`: `C ⊆ ℝ^d` is a finite intersection of closed half-spaces
  `{x | a ⬝ᵥ x ≤ c}`. No constraint gives the whole space; `a = 0` is allowed.
* `pwaClass M`: the maps `F : ℝ^d → ℝ^d` that, on each cell of a finite cover of the unit cube
  `[0,1]^d` by polyhedra, agree on the cube with an affine map `x ↦ A x + b` whose matrix `A`
  lies in `M`. Only the values of `F` on the cube are constrained.
* `foldClass s`: `pwaClass` for the matrices `s • (diagonal ε * σ.permMatrix ℝ)`, with `σ` a
  permutation and every `ε i = ±1`: `s` times a signed permutation matrix, in Mathlib's
  vocabulary. The gain `s` is one number shared by all cells.

`ℝ^d` is `Fin d → ℝ`, whose norm in Mathlib is the sup norm, and `[0,1]^d` is `Set.Icc 0 1`
in the pointwise order.
-/

@[expose] public section

namespace MiscMath.Analysis.SignedPermutationFolds

open Set

/-- A closed convex polyhedron in `ℝ^d`: a finite intersection of closed half-spaces. -/
def IsPolyhedron {d : ℕ} (C : Set (Fin d → ℝ)) : Prop :=
  ∃ (m : ℕ) (a : Fin m → Fin d → ℝ) (c : Fin m → ℝ),
    C = {x | ∀ k, dotProduct (a k) x ≤ c k}

/-- Piecewise-affine maps on the unit cube whose matrix on every cell lies in `M`: on each
cell of a finite polyhedral cover of `[0,1]^d`, `F x = A x + b` with `A ∈ M`. -/
def pwaClass {d : ℕ} (M : Set (Matrix (Fin d) (Fin d) ℝ)) :
    Set ((Fin d → ℝ) → Fin d → ℝ) :=
  {F | ∃ (n : ℕ) (C : Fin n → Set (Fin d → ℝ)) (A : Fin n → Matrix (Fin d) (Fin d) ℝ)
      (b : Fin n → Fin d → ℝ),
      (∀ k, IsPolyhedron (C k)) ∧ (∀ k, A k ∈ M) ∧
      Icc 0 1 ⊆ ⋃ k, C k ∧
      ∀ k, ∀ x ∈ Icc 0 1 ∩ C k, F x = (A k).mulVec x + b k}

/-- Signed-permutation folds of gain `s`: piecewise-affine maps on the unit cube whose matrix
on every cell is `s` times a signed permutation matrix `diagonal ε * σ.permMatrix ℝ`. The
gain `s` is shared by all cells; the permutation and the signs may vary from cell to cell. -/
def foldClass {d : ℕ} (s : ℝ) : Set ((Fin d → ℝ) → Fin d → ℝ) :=
  pwaClass {A | ∃ (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℝ), (∀ i, ε i = 1 ∨ ε i = -1) ∧
    A = s • (Matrix.diagonal ε * σ.permMatrix ℝ)}

end MiscMath.Analysis.SignedPermutationFolds
