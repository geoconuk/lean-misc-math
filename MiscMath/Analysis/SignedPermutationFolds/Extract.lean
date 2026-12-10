/-
Copyright (c) 2026 George A. Constantinides. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George A. Constantinides (selection, specification), Claude (formalisation, proof)
-/
module

public import MiscMath.Analysis.SignedPermutationFolds.FoldList

/-!
# Extraction

Support module of `MiscMath/Analysis/SignedPermutationFolds.lean`: the source's Extraction lemma.

If every active set of a fold list is exactly the set of designated slots `univ.map slot`,
then the designated entries form a map in `foldClass s`: on cell `k`, output `i` reads
coordinate `π_k i` (where `emb k (π_k i) = slot i`), so the cell matrix is `s • P_k` with
`P_k i j = if j = π_k i then sign k j else 0`, a signed permutation. This is the step that turns
the fold-list witness into the matrix cover `foldClass` asks for, and the only place in the proof
where matrices and `Fin n`-indexed cells are built.
-/

@[expose] public section

namespace MiscMath.Analysis.SignedPermutationFolds

open Set

/-- **Extraction.** Proof: for each cell `k` and output `i`, `slot i ∈ W.active k` gives
`π_k i` with `W.emb k (π_k i) = slot i`; `π_k` is injective (as `slot` is), hence bijective on
`Fin d`; set `A_k = s • P_k` as above and `b_k i = W.const k (slot i)`; prove
`IsSignedPerm P_k` and `(A_k).mulVec x i = W.sign k (π_k i) * s * x (π_k i)`
(`Fintype.sum_eq_single`); reindex cells by `Fintype.equivFin W.ι` and convert polyhedra
with `isPolyhedral_iff_isPolyhedron`. -/
theorem mem_foldClass_of_isFoldListWith {d : ℕ} {I : Type} {s : ℝ} {Φ : Vec d → I → ℝ}
    (slot : Fin d ↪ I) (hΦ : IsFoldListWith s (fun S => S = Finset.univ.map slot) Φ) :
    (fun x i => Φ x (slot i)) ∈ foldClass s := by
  classical
  obtain ⟨W, hW⟩ := hΦ
  -- `π k i`: the input coordinate driving output `slot i` on cell `k`.
  have hex : ∀ k i, ∃ j, W.emb k j = slot i := fun k i =>
    W.mem_active.1 (by rw [hW k]; exact Finset.mem_map_of_mem _ (Finset.mem_univ i))
  choose π hπ using hex
  have hπinj : ∀ k, Function.Injective (π k) := fun k i i' h =>
    slot.injective (by rw [← hπ k i, ← hπ k i', h])
  have hπsurj : ∀ k, Function.Surjective (π k) := fun k =>
    Finite.injective_iff_surjective.1 (hπinj k)
  let P : W.ι → Matrix (Fin d) (Fin d) ℝ := fun k i j => if j = π k i then W.sign k j else 0
  have hsign0 : ∀ k j, W.sign k j ≠ 0 := fun k j => by
    rcases W.sign_eq k j with h | h <;> rw [h] <;> norm_num
  have hP : ∀ k i j, P k i j ≠ 0 ↔ j = π k i := fun k i j => by
    by_cases h : j = π k i
    · simp [P, h, hsign0]
    · simp [P, h]
  have hPsp : ∀ k, IsSignedPerm (P k) := by
    intro k
    refine ⟨fun i => ⟨π k i, (hP k i _).2 rfl, fun j hj => (hP k i j).1 hj⟩,
      fun j => ?_, fun i j h => ?_⟩
    · obtain ⟨i, hi⟩ := hπsurj k j
      exact ⟨i, (hP k i j).2 hi.symm, fun i' hi' =>
        hπinj k (((hP k i' j).1 hi').symm.trans hi.symm)⟩
    · have hj := (hP k i j).1 h
      simp only [P, hj, ite_true]
      exact W.sign_eq k _
  have hmul : ∀ k (x : Vec d) i,
      ((s • P k).mulVec x) i = W.sign k (π k i) * s * x (π k i) := by
    intro k x i
    rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
      Fintype.sum_eq_single (π k i) (fun j hj => by simp [P, hj])]
    simp only [P, ite_true]
    ring
  let e := Fintype.equivFin W.ι
  refine ⟨Fintype.card W.ι, fun m => W.cell (e.symm m), fun m => s • P (e.symm m),
    fun m i => W.const (e.symm m) (slot i), fun m => ?_, fun m =>
      (exists_perm_diagonal_iff_isSignedPerm s _).2 ⟨P (e.symm m), hPsp _, rfl⟩,
    ?_, ?_⟩
  · exact isPolyhedral_iff_isPolyhedron.1 (W.isPolyhedral_cell _)
  · intro x hx
    obtain ⟨k, hk⟩ := mem_iUnion.1 (W.cube_subset hx)
    exact mem_iUnion.2 ⟨e k, by simpa using hk⟩
  · intro m x hx
    funext i
    have h := W.apply_emb (e.symm m) x hx (π (e.symm m) i)
    rw [hπ] at h
    simp only [Pi.add_apply, hmul]
    exact h

end MiscMath.Analysis.SignedPermutationFolds
