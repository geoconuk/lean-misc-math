/-
Copyright (c) 2026 George A. Constantinides. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George A. Constantinides (selection, specification), Claude (formalisation, proof)
-/
module

public import MiscMath.Analysis.SignedPermutationFolds.Basic

/-!
# Cone approximation

Support module of `MiscMath/Analysis/SignedPermutationFolds.lean`: the source's
cone-approximation lemma.

Pure analysis, no fold lists. For continuous `f` on `K = cube d` and `η > 0` there are a
slope `L > 0` and finitely many centres `z n` such that every output component satisfies

`|max_n (f_i (z n) - L ‖x - z n‖) - f_i x| ≤ η` on `K`

(the Zhang et al. cone formula applied to `f` directly; no triangulation).

Unlike the source's lemma, `exists_coneMax_approx` does not record that the centres lie in the
cube. The construction chooses them there, but nothing downstream needs it.
-/

@[expose] public section

namespace MiscMath.Analysis.SignedPermutationFolds

open Set

/-- The cone approximant `max_n (w n - L ‖x - z n‖)` over `N ≠ 0` centres (sup norm). -/
noncomputable def coneMax {d N : ℕ} [NeZero N] (L : ℝ) (z : Fin N → Vec d) (w : Fin N → ℝ)
    (x : Vec d) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun n => w n - L * ‖x - z n‖

/-- The two §2.1 inequalities, given the uniform-continuity modulus `δ`, the bound `M`, the
slope `L` and a covering of `cube d` by balls of radius `r` around the centres. -/
private lemma coneMax_approx_of_cover {d N : ℕ} [NeZero N] (f : Vec d → Vec d)
    {L δ M η r : ℝ} (z : Fin N → Vec d) (hzK : ∀ n, z n ∈ cube d)
    (hcov : ∀ x ∈ cube d, ∃ n, ‖x - z n‖ < r) (hδ : 0 < δ) (hL : 0 ≤ L)
    (hLM : 2 * M ≤ L * δ) (hM : ∀ x ∈ cube d, ∀ i, |f x i| ≤ M)
    (huc : ∀ x ∈ cube d, ∀ y ∈ cube d, ‖x - y‖ ≤ δ → ∀ i, |f x i - f y i| ≤ η / 2)
    (hr : L * r ≤ η / 2) (hrδ : r ≤ δ) :
    ∀ x ∈ cube d, ∀ i, |coneMax L z (fun n => f (z n) i) x - f x i| ≤ η := by
  intro x hx i
  have hη : 0 ≤ η / 2 := (abs_nonneg _).trans (huc x hx x hx (by simp [hδ.le]) i)
  rw [abs_sub_le_iff]
  constructor
  · -- upper bound: every cone lies below `f x i + η/2`
    rw [sub_le_iff_le_add]
    refine Finset.sup'_le _ _ fun n _ => ?_
    have hLn := mul_nonneg hL (norm_nonneg (x - z n))
    rcases le_or_gt ‖x - z n‖ δ with h | h
    · have h1 := (abs_sub_le_iff.mp (huc x hx (z n) (hzK n) h i)).2
      linarith
    · have h2 := (abs_le.mp (hM (z n) (hzK n) i)).2
      have h3 := (abs_le.mp (hM x hx i)).1
      nlinarith [mul_le_mul_of_nonneg_left h.le hL]
  · -- lower bound: the cone at a nearby centre
    obtain ⟨n, hn⟩ := hcov x hx
    have h1 := (abs_sub_le_iff.mp (huc x hx (z n) (hzK n) (hn.le.trans hrδ) i)).1
    have h2 := mul_le_mul_of_nonneg_left hn.le hL
    have h3 : f (z n) i - L * ‖x - z n‖ ≤ coneMax L z (fun n => f (z n) i) x :=
      Finset.le_sup' (fun n => f (z n) i - L * ‖x - z n‖) (Finset.mem_univ n)
    linarith

/-- **Cone approximation.** Proof (with `η/2`): uniform continuity
(`IsCompact.uniformContinuousOn_of_continuous`, `Metric.uniformContinuousOn_iff_le`) gives
`δ`; `IsCompact.exists_bound_of_continuousOn` gives `‖f‖ ≤ M` on `K`; take
`L = max 1 (2M/δ)` (so `L > 0` even if `M = 0`) and centres `z n ∈ K` from
`IsCompact.finite_cover_balls` with radius `min δ (η/(2L))`, indexed by `Fin N`
(`N ≠ 0` since `0 ∈ K`). Upper bound: a centre within `δ` contributes `≤ f_i x + η/2`, a
farther one `≤ M - 2M ≤ f_i x`. Lower bound: the nearest centre. -/
theorem exists_coneMax_approx {d : ℕ} (f : Vec d → Vec d) (hf : ContinuousOn f (cube d))
    {η : ℝ} (hη : 0 < η) :
    ∃ L > 0, ∃ N : ℕ, ∃ _ : NeZero N, ∃ z : Fin N → Vec d,
      ∀ x ∈ cube d, ∀ i, |coneMax L z (fun n => f (z n) i) x - f x i| ≤ η := by
  have hK : IsCompact (cube d) := isCompact_Icc
  have h0 : (0 : Vec d) ∈ cube d := ⟨le_rfl, zero_le_one⟩
  obtain ⟨δ, hδ, hδf⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hK.uniformContinuousOn_of_continuous hf) (η / 2) (by positivity)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf
  set L := max 1 (2 * M / δ) with hLdef
  have hL : 0 < L := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hLM : 2 * M ≤ L * δ := by
    have := le_max_right 1 (2 * M / δ)
    rwa [div_le_iff₀ hδ] at this
  set r := min δ (η / (2 * L)) with hrdef
  have hr0 : 0 < r := lt_min hδ (by positivity)
  obtain ⟨t, htK, htfin, hcov⟩ := hK.finite_cover_balls hr0
  set T := htfin.toFinset with hTdef
  have hTne : T.Nonempty := by
    obtain ⟨y, hy, -⟩ := mem_iUnion₂.mp (hcov h0)
    exact ⟨y, htfin.mem_toFinset.mpr hy⟩
  have : NeZero T.card := ⟨hTne.card_pos.ne'⟩
  let z : Fin T.card → Vec d := fun n => (T.equivFin.symm n : Vec d)
  refine ⟨L, hL, T.card, inferInstance, z,
    coneMax_approx_of_cover (r := r) f z ?_ ?_ hδ hL.le hLM ?_ ?_ ?_ (min_le_left _ _)⟩
  · intro n
    exact htK (htfin.mem_toFinset.mp (T.equivFin.symm n).property)
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hcov hx)
    refine ⟨T.equivFin ⟨y, htfin.mem_toFinset.mpr hy⟩, ?_⟩
    simpa [z, Metric.mem_ball, dist_eq_norm] using hxy
  · intro x hx i
    exact (Real.norm_eq_abs (f x i) ▸ norm_le_pi_norm (f x) i).trans (hM x hx)
  · intro x hx y hy hxy i
    have h := hδf x hx y hy (by rwa [dist_eq_norm])
    rw [dist_eq_norm] at h
    exact (Real.norm_eq_abs (f x i - f y i) ▸ norm_le_pi_norm (f x - f y) i).trans h
  · calc L * r ≤ L * (η / (2 * L)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hL.le
      _ = η / 2 := by field_simp

end MiscMath.Analysis.SignedPermutationFolds
