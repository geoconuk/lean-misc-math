/-
Copyright (c) 2026 George A. Constantinides. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George A. Constantinides (selection, specification), Claude (formalisation, proof)
-/
module

public import MiscMath.Analysis.SignedPermutationFolds.Spec
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.Common

/-!
# Signed permutation matrices, entry by entry

Support module of `MiscMath/Analysis/SignedPermutationFolds.lean`. `foldClass` reads signed
permutation matrices in Mathlib's form, `diagonal ε * σ.permMatrix ℝ` with every `ε i = ±1`.
The source defines them entry by entry instead: exactly one nonzero entry in each row and in
each column, and every nonzero entry `1` or `-1`. `IsSignedPerm` transcribes that definition,
and `isSignedPerm_iff` proves the two readings agree; the roof's `mem_signedPerms_iff` is the
consequence for the matrices `foldClass` allows.
-/

@[expose] public section

namespace MiscMath.Analysis.SignedPermutationFolds

variable {d : ℕ}

/-- A signed permutation matrix, entry by entry: exactly one nonzero entry in each row and each
column, and each nonzero entry equals `1` or `-1`. -/
def IsSignedPerm (P : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ i, ∃! j, P i j ≠ 0) ∧ (∀ j, ∃! i, P i j ≠ 0) ∧
    ∀ i j, P i j ≠ 0 → P i j = 1 ∨ P i j = -1

/-- The identity matrix is a signed permutation. -/
theorem isSignedPerm_one : IsSignedPerm (1 : Matrix (Fin d) (Fin d) ℝ) := by
  refine ⟨fun i => ⟨i, by simp, fun j hj => ?_⟩, fun j => ⟨j, by simp, fun i hi => ?_⟩,
    fun i j h => ?_⟩
  · by_contra hne; exact hj (Matrix.one_apply_ne' hne)
  · by_contra hne; exact hi (Matrix.one_apply_ne hne)
  · left; by_contra hne
    by_cases hij : i = j
    · subst hij; simp at hne
    · exact h (Matrix.one_apply_ne hij)

/-- A signed permutation is exactly `diagonal ε * σ.permMatrix ℝ` with `σ` a permutation
and every `ε i = ±1`. -/
theorem isSignedPerm_iff {P : Matrix (Fin d) (Fin d) ℝ} :
    IsSignedPerm P ↔ ∃ (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℝ),
      (∀ i, ε i = 1 ∨ ε i = -1) ∧ P = Matrix.diagonal ε * σ.permMatrix ℝ := by
  have hentry : ∀ (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℝ) i j,
      (Matrix.diagonal ε * σ.permMatrix ℝ) i j = if σ i = j then ε i else 0 := by
    intro σ ε i j
    simp [Matrix.diagonal_mul, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  constructor
  · rintro ⟨hrow, hcol, hval⟩
    choose f hf huniq using hrow
    have hinj : Function.Injective f := by
      intro i i' h
      obtain ⟨r, -, hr⟩ := hcol (f i)
      have h1 := hr i (hf i)
      have h2 := hr i' (h ▸ hf i')
      exact h1.trans h2.symm
    let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
    refine ⟨σ, fun i => P i (f i), fun i => hval i (f i) (hf i), ?_⟩
    ext i j
    rw [hentry]
    by_cases h : f i = j
    · simp [σ, h]
    · have : P i j = 0 := by
        by_contra hne; exact h (huniq i j hne).symm
      simp [σ, h, this]
  · rintro ⟨σ, ε, hε, rfl⟩
    have hε0 : ∀ i, ε i ≠ 0 := fun i => by rcases hε i with h | h <;> simp [h]
    refine ⟨fun i => ⟨σ i, ?_, fun j hj => ?_⟩, fun j => ⟨σ.symm j, ?_, fun i hi => ?_⟩,
      fun i j h => ?_⟩
    · simp [hentry, hε0]
    · by_contra hne; apply hj; simp only [hentry]; exact ite_eq_right (Ne.symm hne)
    · simp [hentry, hε0]
    · by_contra hne; apply hi; simp only [hentry]
      exact ite_eq_right (fun h => hne (by rw [← h]; simp))
    · rw [hentry] at h ⊢
      split_ifs at h ⊢ with h'
      · exact hε i
      · exact absurd rfl h

/-- The matrices `foldClass s` allows are `s • P` with `P` a signed permutation entry by
entry. -/
theorem exists_perm_diagonal_iff_isSignedPerm (s : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    (∃ (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℝ), (∀ i, ε i = 1 ∨ ε i = -1) ∧
      A = s • (Matrix.diagonal ε * σ.permMatrix ℝ)) ↔
    ∃ P : Matrix (Fin d) (Fin d) ℝ, IsSignedPerm P ∧ A = s • P := by
  constructor
  · rintro ⟨σ, ε, hε, rfl⟩
    exact ⟨_, isSignedPerm_iff.2 ⟨σ, ε, hε, rfl⟩, rfl⟩
  · rintro ⟨P, hP, rfl⟩
    obtain ⟨σ, ε, hε, rfl⟩ := isSignedPerm_iff.1 hP
    exact ⟨σ, ε, hε, rfl⟩

end MiscMath.Analysis.SignedPermutationFolds
