/-
Copyright (c) 2026 George A. Constantinides. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George A. Constantinides (selection, specification), Claude (formalisation, proof)
-/
module

public import MiscMath.Analysis.SignedPermutationFolds.SignedPerm
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Tactic

/-!
# Signed-permutation folds: shorthand for the proof

Support module of `MiscMath/Analysis/SignedPermutationFolds.lean`. The roof states its
theorems with `Fin d → ℝ`, `Set.Icc 0 1` and the approximation condition written out; the
proof modules use shorter names for them, collected here:

* `Vec d` for `Fin d → ℝ` (an `abbrev`, carrying Mathlib's sup norm);
* `cube d` for the unit cube `Set.Icc 0 1`;
* `UniformlyWithin F f ε` for `∃ δ < ε, ∀ x ∈ cube d, ‖F x - f x‖ ≤ δ`, that is
  `sup_{x ∈ cube d} ‖F x - f x‖ < ε`, stated without `sSup` and its junk value on unbounded
  sets;
* `IsUniversal 𝓕`: `𝓕` approximates every target continuous on the cube to within every
  `ε > 0` in that sense.

It also records two facts about `foldClass` that the proof uses: it is contained in
`pwaClass univ`, and it contains the identity for gain `1`.
-/

@[expose] public section

namespace MiscMath.Analysis.SignedPermutationFolds

open Set

/-- `ℝ^d`, carrying Mathlib's sup norm. -/
abbrev Vec (d : ℕ) := Fin d → ℝ

variable {d : ℕ}

/-- The unit cube `K = [0,1]^d`. -/
def cube (d : ℕ) : Set (Vec d) := Icc 0 1

/-- `F` approximates `f` on `K` to within `ε` in the uniform (sup-max) norm:
`sup_{x∈K} ‖F x - f x‖ < ε`. -/
def UniformlyWithin (F f : Vec d → Vec d) (ε : ℝ) : Prop :=
  ∃ δ < ε, ∀ x ∈ cube d, ‖F x - f x‖ ≤ δ

/-- A class of maps is *universal* on `K` if it approximates every continuous
target `f : K → ℝ^d` uniformly to within every `ε > 0`. -/
def IsUniversal (𝓕 : Set (Vec d → Vec d)) : Prop :=
  ∀ f : Vec d → Vec d, ContinuousOn f (cube d) →
    ∀ ε > 0, ∃ F ∈ 𝓕, UniformlyWithin F f ε

/-- A larger class than a universal one is universal. -/
theorem IsUniversal.mono {𝓕 𝓖 : Set (Vec d → Vec d)} (h𝓕 : IsUniversal 𝓕)
    (h : 𝓕 ⊆ 𝓖) : IsUniversal 𝓖 := by
  intro f hf ε hε
  obtain ⟨F, hF, hFf⟩ := h𝓕 f hf ε hε
  exact ⟨F, h hF, hFf⟩

/-- Signed-permutation folds are a special case of general piecewise-affine maps. -/
theorem foldClass_subset_pwaClass (s : ℝ) :
    foldClass (d := d) s ⊆ pwaClass univ := by
  rintro F ⟨n, C, A, b, hC, -, hcov, hF⟩
  exact ⟨n, C, A, b, hC, fun _ => mem_univ _, hcov, hF⟩

/-- The whole space is a polyhedron (empty intersection of half-spaces). -/
theorem isPolyhedron_univ : IsPolyhedron (univ : Set (Vec d)) :=
  ⟨0, Fin.elim0, Fin.elim0, by ext x; simp⟩

/-- The identity map lies in `foldClass 1`: one cell, the whole space, with the identity
permutation and every sign `+1`. -/
theorem id_mem_foldClass_one : (id : Vec d → Vec d) ∈ foldClass 1 := by
  refine ⟨1, fun _ => univ, fun _ => 1, fun _ => 0, fun _ => isPolyhedron_univ,
    fun _ => ⟨1, fun _ => 1, fun _ => Or.inl rfl, by simp [Matrix.permMatrix_one]⟩, ?_, ?_⟩
  · intro x _; simp
  · intro k x _; simp

end MiscMath.Analysis.SignedPermutationFolds
