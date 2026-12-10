/-
Copyright (c) 2026 George A. Constantinides. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George A. Constantinides (selection, specification), Claude (formalisation, proof)
-/
module

public import MiscMath.Analysis.SignedPermutationFolds.Basic

/-!
# Polyhedra with constraints indexed by an arbitrary finite type

Support module of `MiscMath/Analysis/SignedPermutationFolds.lean`.

`IsPolyhedral C` for `C : Set (ι → ℝ)` says that `C` is a finite intersection of closed
half-spaces `{x | a ⬝ᵥ x ≤ c}`, with the constraints indexed by any `Fintype`. Over
`Vec d = Fin d → ℝ` this is equivalent to `IsPolyhedron` of `Spec`
(`isPolyhedral_iff_isPolyhedron`), so the conversion to `Fin m`-indexed constraints happens
only once, at extraction.

Closure properties: `univ`, half-spaces, binary and finite intersections, preimages under
affine maps `x ↦ A *ᵥ x + b`, and a constraint between two coordinates
(`isPolyhedral_coord_affine_le`), which covers every piece used by the construction.
-/

@[expose] public section

namespace MiscMath.Analysis.SignedPermutationFolds

open Set

variable {ι ι' : Type} [Fintype ι] [Fintype ι']

/-- A closed convex polyhedron in `ι → ℝ`: a finite intersection of closed half-spaces,
with the constraints indexed by an arbitrary finite type `κ`. -/
def IsPolyhedral (C : Set (ι → ℝ)) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (a : κ → ι → ℝ) (c : κ → ℝ),
    C = {x | ∀ k, dotProduct (a k) x ≤ c k}

/-- A single closed half-space is polyhedral. -/
theorem isPolyhedral_halfspace (a : ι → ℝ) (c : ℝ) :
    IsPolyhedral {x : ι → ℝ | dotProduct a x ≤ c} :=
  ⟨Unit, inferInstance, fun _ => a, fun _ => c, by ext x; simp⟩

/-- The whole space is polyhedral (no constraints). -/
theorem isPolyhedral_univ : IsPolyhedral (univ : Set (ι → ℝ)) :=
  ⟨Empty, inferInstance, Empty.elim, Empty.elim, by ext x; simp⟩

/-- The empty set is polyhedral (`0 ⬝ᵥ x ≤ -1`). -/
theorem isPolyhedral_empty : IsPolyhedral (∅ : Set (ι → ℝ)) :=
  ⟨Unit, inferInstance, fun _ => 0, fun _ => -1, by ext x; simp⟩

/-- Intersections of two polyhedra are polyhedral. -/
theorem IsPolyhedral.inter {C D : Set (ι → ℝ)} (hC : IsPolyhedral C) (hD : IsPolyhedral D) :
    IsPolyhedral (C ∩ D) := by
  obtain ⟨κ, _, a, c, rfl⟩ := hC
  obtain ⟨κ', _, a', c', rfl⟩ := hD
  refine ⟨κ ⊕ κ', inferInstance, Sum.elim a a', Sum.elim c c', ?_⟩
  ext x
  simp [Sum.forall]

/-- Finite intersections of polyhedra are polyhedral. -/
theorem IsPolyhedral.iInter {J : Type} [Finite J] {C : J → Set (ι → ℝ)}
    (hC : ∀ j, IsPolyhedral (C j)) : IsPolyhedral (⋂ j, C j) := by
  choose κ hκ a c hc using hC
  have := Fintype.ofFinite J
  let : ∀ j, Fintype (κ j) := hκ
  refine ⟨Σ j, κ j, inferInstance, fun p => a p.1 p.2, fun p => c p.1 p.2, ?_⟩
  ext x
  simp only [mem_iInter, mem_ofPred_eq, Sigma.forall]
  exact forall_congr' fun j => by rw [hc j]; rfl

/-- Preimages of polyhedra under affine maps `x ↦ A *ᵥ x + b` are polyhedral. -/
theorem IsPolyhedral.preimage_mulVec_add {C : Set (ι' → ℝ)} (hC : IsPolyhedral C)
    (A : Matrix ι' ι ℝ) (b : ι' → ℝ) :
    IsPolyhedral {x : ι → ℝ | A.mulVec x + b ∈ C} := by
  obtain ⟨κ, _, a, c, rfl⟩ := hC
  refine ⟨κ, inferInstance, fun k => Matrix.vecMul (a k) A, fun k => c k - dotProduct (a k) b, ?_⟩
  ext x
  simp only [mem_ofPred_eq, dotProduct_add, Matrix.dotProduct_mulVec, le_sub_iff_add_le]

/-- A constraint `α * x i + β ≤ γ * x j + δ` between (at most) two coordinates is
polyhedral. With `i = j` this gives one-dimensional interval constraints. -/
theorem isPolyhedral_coord_affine_le (i j : ι) (α β γ δ : ℝ) :
    IsPolyhedral {x : ι → ℝ | α * x i + β ≤ γ * x j + δ} := by
  classical
  convert isPolyhedral_halfspace (Pi.single i α - Pi.single j γ) (δ - β) using 1
  ext x
  simp only [mem_ofPred_eq, sub_dotProduct, single_dotProduct]
  constructor <;> intro h <;> linarith

/-- `{x | x i ≤ c}` is polyhedral. -/
theorem isPolyhedral_coord_le (i : ι) (c : ℝ) :
    IsPolyhedral {x : ι → ℝ | x i ≤ c} := by
  convert isPolyhedral_coord_affine_le i i 1 0 0 c using 1
  ext x
  simp

/-- `{x | c ≤ x i}` is polyhedral. -/
theorem isPolyhedral_le_coord (i : ι) (c : ℝ) :
    IsPolyhedral {x : ι → ℝ | c ≤ x i} := by
  convert isPolyhedral_coord_affine_le i i 0 c 1 0 using 1
  ext x
  simp

/-- `{x | x i ∈ [lo, hi]}` is polyhedral. -/
theorem isPolyhedral_coord_mem_Icc (i : ι) (lo hi : ℝ) :
    IsPolyhedral {x : ι → ℝ | x i ∈ Icc lo hi} := by
  convert (isPolyhedral_le_coord i lo).inter (isPolyhedral_coord_le i hi) using 1
  ext x; simp [Set.mem_Icc]

/-- Over `Vec d`, `IsPolyhedral` is `IsPolyhedron` of `Spec` (constraints indexed by
`Fin m`). -/
theorem isPolyhedral_iff_isPolyhedron {d : ℕ} {C : Set (Vec d)} :
    IsPolyhedral C ↔ IsPolyhedron C := by
  constructor
  · rintro ⟨κ, _, a, c, rfl⟩
    let e := Fintype.equivFin κ
    refine ⟨Fintype.card κ, fun k => a (e.symm k), fun k => c (e.symm k), ?_⟩
    ext x
    simp only [mem_ofPred_eq]
    exact ⟨fun h k => h _, fun h k => by simpa using h (e k)⟩
  · rintro ⟨m, a, c, rfl⟩
    exact ⟨Fin m, inferInstance, a, c, rfl⟩

end MiscMath.Analysis.SignedPermutationFolds
