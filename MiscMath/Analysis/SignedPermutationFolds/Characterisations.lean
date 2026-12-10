/-
Copyright (c) 2026 George A. Constantinides. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George A. Constantinides (selection, specification), Claude (formalisation, proof)
-/
module

public import MiscMath.Analysis.SignedPermutationFolds.Main
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Signed-permutation folds: closedness, compactness, and universality as density

Support module of `MiscMath/Analysis/SignedPermutationFolds.lean`.

* `isClosed_cube`, `IsPolyhedron.isClosed`: the cube and every polyhedron are closed, which
  is what the roof's `continuousOn_of_mem_pwaClass` (pasting over a finite closed cover)
  needs.
* `compactSpace_cube`: the cube is compact, so `C(cube d, Vec d)` carries the sup metric.
* `isUniversal_iff_dense`: for a class of maps continuous on the cube, `IsUniversal` is
  density of their restrictions in `C(K, ℝ^d)`, Mathlib's space of continuous maps with the
  compact-open topology, which on a compact space is the topology of uniform convergence.
  The roof reads its density statements off `isUniversal_foldClass` and
  `isUniversal_pwaClass` through it.
-/

@[expose] public section

namespace MiscMath.Analysis.SignedPermutationFolds

open Set

variable {d : ℕ}

/-- The cube is closed. -/
theorem isClosed_cube : IsClosed (cube d) := isClosed_Icc

/-- Polyhedra are closed. -/
theorem IsPolyhedron.isClosed {C : Set (Vec d)} (hC : IsPolyhedron C) : IsClosed C := by
  obtain ⟨m, a, c, rfl⟩ := hC
  simp only [ofPred_forall]
  exact isClosed_iInter fun k =>
    isClosed_le (by fun_prop) continuous_const

/-- The cube is compact, so `C(cube d, Vec d)` carries the sup metric. -/
instance compactSpace_cube : CompactSpace (cube d) := isCompact_iff_compactSpace.mp isCompact_Icc

/-- For maps continuous on the cube, universality is density of their restrictions in
`C(K, ℝ^d)`. -/
theorem isUniversal_iff_dense {𝓕 : Set (Vec d → Vec d)}
    (h𝓕 : ∀ F ∈ 𝓕, ContinuousOn F (cube d)) :
    IsUniversal 𝓕 ↔
      Dense {g : C(cube d, Vec d) | ∃ F ∈ 𝓕, ∀ x : cube d, g x = F x} := by
  constructor
  · intro hU
    rw [Metric.dense_iff]
    intro g ε hε
    classical
    let f : Vec d → Vec d := fun x => if h : x ∈ cube d then g ⟨x, h⟩ else 0
    have hf : ContinuousOn f (cube d) := by
      rw [continuousOn_iff_continuous_domRestrict]
      convert g.continuous using 1
      ext x : 1
      simp [f, x.property]
    obtain ⟨F, hF, δ, hδ, hFf⟩ := hU f hf ε hε
    let gF : C(cube d, Vec d) := ⟨fun x => F x, (h𝓕 F hF).domRestrict⟩
    refine ⟨gF, ?_, F, hF, fun x => rfl⟩
    rw [Metric.mem_ball]
    have hδ0 : 0 ≤ δ := le_trans (norm_nonneg _) (hFf 0 ⟨le_rfl, zero_le_one⟩)
    refine lt_of_le_of_lt ((ContinuousMap.dist_le hδ0).2 fun x => ?_) hδ
    have := hFf x x.property
    have hfx : f x = g x := by simp [f, x.property]
    rw [dist_eq_norm]
    rw [hfx] at this
    exact this
  · intro hD f hf ε hε
    let g : C(cube d, Vec d) := ⟨fun x => f x, hf.domRestrict⟩
    obtain ⟨g', hg', F, hF, hg'F⟩ := Metric.dense_iff.1 hD g ε hε
    refine ⟨F, hF, dist g' g, Metric.mem_ball.1 hg', fun x hx => ?_⟩
    have := ContinuousMap.dist_apply_le_dist (f := g') (g := g) ⟨x, hx⟩
    rw [hg'F, dist_eq_norm] at this
    exact this

end MiscMath.Analysis.SignedPermutationFolds
