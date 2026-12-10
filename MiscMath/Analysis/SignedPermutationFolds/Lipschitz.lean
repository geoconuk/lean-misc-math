/-
Copyright (c) 2026 George A. Constantinides. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George A. Constantinides (selection, specification), Claude (formalisation, proof)
-/
module

public import MiscMath.Analysis.SignedPermutationFolds.Characterisations
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Signed-permutation folds are Lipschitz

Support module of `MiscMath/Analysis/SignedPermutationFolds.lean`: the source's remark that every
map in `𝓕_s` is `s`-Lipschitz for the max norm.

The argument is the source's. Take `x, y` in the cube and the segment `γ u = x + u (y - x)`,
`u ∈ [0, 1]`, which stays in the cube. Each cell meets the segment in a closed sub-interval of
`[0, 1]`, possibly empty or a single point (`IsPolyhedron.convex`, `IsPolyhedron.isClosed`). The
cells are finitely many, so every `u ∈ [0, 1)` has a right neighbourhood inside one of them, where
`F ∘ γ` is affine with derivative `A (y - x)`, `A = s • (diagonal ε * σ.permMatrix ℝ)`. That
vector has max norm at most `|s| ‖y - x‖` (`norm_smul_signedPerm_mulVec_le`), and the mean value
inequality for right derivatives gives `‖F y - F x‖ ≤ |s| ‖y - x‖`. Continuity of `F` on the cube
is taken as a hypothesis here; the roof supplies it from `continuousOn_of_mem_pwaClass`.
-/

@[expose] public section

namespace MiscMath.Analysis.SignedPermutationFolds

open Set Filter Topology

variable {d : ℕ}

/-- Polyhedra are convex. -/
theorem IsPolyhedron.convex {C : Set (Fin d → ℝ)} (hC : IsPolyhedron C) : Convex ℝ C := by
  obtain ⟨m, a, c, rfl⟩ := hC
  intro x hx y hy p q hp hq hpq
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  intro k
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have h1 := mul_le_mul_of_nonneg_left (hx k) hp
  have h2 := mul_le_mul_of_nonneg_left (hy k) hq
  have h3 : p * c k + q * c k = c k := by rw [← add_mul, hpq, one_mul]
  linarith

/-- `s` times a signed permutation matrix stretches max-norm lengths by at most `|s|`. -/
theorem norm_smul_signedPerm_mulVec_le (s : ℝ) {σ : Equiv.Perm (Fin d)} {ε : Fin d → ℝ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (v : Fin d → ℝ) :
    ‖(s • (Matrix.diagonal ε * σ.permMatrix ℝ)).mulVec v‖ ≤ |s| * ‖v‖ := by
  have hentry : ∀ i, (s • (Matrix.diagonal ε * σ.permMatrix ℝ)).mulVec v i =
      s * (ε i * v (σ i)) := by
    intro i
    rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_mulVec,
      Matrix.permMatrix_mulVec, Matrix.mulVec_diagonal, Function.comp_apply]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have hεi : |ε i| = 1 := by rcases hε i with h | h <;> simp [h]
  rw [hentry, Real.norm_eq_abs, abs_mul, abs_mul, hεi, one_mul]
  have hv : |v (σ i)| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v (σ i)
  exact mul_le_mul_of_nonneg_left hv (abs_nonneg s)

/-- A map in `foldClass s` that is continuous on the unit cube is `|s|`-Lipschitz there, for the
max norm. -/
theorem lipschitzOnWith_of_mem_foldClass_of_continuousOn {s : ℝ}
    {F : (Fin d → ℝ) → Fin d → ℝ} (hF : F ∈ foldClass s) (hc : ContinuousOn F (Icc 0 1)) :
    LipschitzOnWith ‖s‖₊ F (Icc 0 1) := by
  obtain ⟨n, C, A, b, hC, hA, hcov, hFk⟩ := hF
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro x hx y hy
  let γ : ℝ →ᵃ[ℝ] (Fin d → ℝ) := AffineMap.lineMap x y
  have hγ : ∀ u : ℝ, γ u = x + u • (y - x) := fun u => by
    simp only [γ, AffineMap.lineMap_apply_module', add_comm]
  have hγK : ∀ u ∈ Icc (0 : ℝ) 1, γ u ∈ Icc (0 : Fin d → ℝ) 1 := fun u hu => by
    rw [hγ]; exact (convex_Icc (0 : Fin d → ℝ) 1).add_smul_sub_mem hx hy hu
  have hγc : Continuous γ := by
    have h : (γ : ℝ → Fin d → ℝ) = fun u => x + u • (y - x) := funext hγ
    rw [h]; fun_prop
  let g : ℝ → Fin d → ℝ := fun u => F (γ u)
  have hgc : ContinuousOn g (Icc 0 1) := hc.comp hγc.continuousOn hγK
  have hderiv : ∀ t ∈ Ico (0 : ℝ) 1,
      ∃ v, HasDerivWithinAt g v (Ici t) t ∧ ‖v‖ ≤ |s| * ‖y - x‖ := by
    intro t ht
    have hev : ∀ᶠ u in 𝓝[>] t, u ∈ Ioo t 1 := Ioo_mem_nhdsGT ht.2
    have hfreq : ∃ᶠ u in 𝓝[>] t, ∃ k, γ u ∈ C k := by
      refine (hev.mono fun u hu => ?_).frequently
      exact mem_iUnion.1 (hcov (hγK u ⟨ht.1.trans hu.1.le, hu.2.le⟩))
    obtain ⟨k, hk⟩ := Filter.frequently_exists.1 hfreq
    have htk : γ t ∈ C k := by
      have h := mem_closure_of_frequently_of_tendsto hk
        ((hγc.tendsto t).mono_left nhdsWithin_le_nhds)
      rwa [(hC k).isClosed.closure_eq] at h
    obtain ⟨u₀, hu₀C, hu₀⟩ := (hk.and_eventually hev).exists
    have hconv : Convex ℝ (γ ⁻¹' C k) := (hC k).convex.affine_preimage γ
    have hIcc : Icc t u₀ ⊆ γ ⁻¹' C k := (convex_iff_ordConnected.1 hconv).out htk hu₀C
    obtain ⟨σ, ε, hε, hAk⟩ := hA k
    refine ⟨(A k).mulVec (y - x), ?_, ?_⟩
    · have hh : HasDerivAt (fun u : ℝ => (A k).mulVec x + b k + u • (A k).mulVec (y - x))
          ((A k).mulVec (y - x)) t := by
        simpa using ((hasDerivAt_id t).smul_const ((A k).mulVec (y - x))).const_add
          ((A k).mulVec x + b k)
      refine hh.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [Icc_mem_nhdsGE hu₀.1] with u hu
        have huK : u ∈ Icc (0 : ℝ) 1 := ⟨ht.1.trans hu.1, hu.2.trans hu₀.2.le⟩
        simp only [g]
        rw [hFk k (γ u) ⟨hγK u huK, hIcc hu⟩, hγ, Matrix.mulVec_add, Matrix.mulVec_smul]
        abel
      · simp only [g]
        rw [hFk k (γ t) ⟨hγK t (Ico_subset_Icc_self ht), htk⟩, hγ, Matrix.mulVec_add,
          Matrix.mulVec_smul]
        abel
    · rw [hAk]
      exact norm_smul_signedPerm_mulVec_le s hε (y - x)
  choose! g' hg' hg'b using hderiv
  have key := norm_image_sub_le_of_norm_deriv_right_le_segment hgc hg' hg'b 1
    ⟨zero_le_one, le_rfl⟩
  simp only [g, hγ, zero_smul, add_zero, one_smul, add_sub_cancel, sub_zero, mul_one] at key
  rw [norm_sub_rev, coe_nnNorm, Real.norm_eq_abs, norm_sub_rev x y]
  exact key

end MiscMath.Analysis.SignedPermutationFolds
