/-
Copyright (c) 2026 George A. Constantinides. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George A. Constantinides (selection, specification), Claude (formalisation, proof)
-/
module

public import MiscMath.Analysis.SignedPermutationFolds.FoldList

/-!
# Fold morphisms and the composition lemma

Support module of `MiscMath/Analysis/SignedPermutationFolds.lean`: the source's fold
morphisms and its Composition lemma.

A *fold morphism* `G : (I → ℝ) → (I' → ℝ)` comes with finitely many polyhedral pieces
`piece l ⊆ I → ℝ` (they need **not** cover everything; coverage is a hypothesis of the
composition lemma). On each piece, `G` is a signed partial injection plus a translation:
an embedding `dst l : I ↪ I'` with signs `±1`, so that

* `G y (dst l i) = sign l i * y i + const l (dst l i)`;
* `G y i' = const l i'` for `i'` outside the range of `dst l`.

In matrix terms: every column of the piece matrix has exactly one nonzero entry `±1` and
every row at most one. The active set `S` of a fold list is carried to `S.map (dst l)`.

**Composition lemma** (`FoldCover.isFoldListWith_comp`). Composing a fold list with a fold
morphism, keeping for each cell `k` only the pieces `l` with `R k l` (pruning), gives a fold
list with cells `C k ∩ ℓ_k⁻¹(piece l)`, where `ℓ_k` is the affine formula of cell `k` (not
`Φ⁻¹`), and active sets `(W.active k).map (M.dst l)`. All primitives of the construction
are instances: 1-D folds, copies, sorts, and the fused transfer morphism.
-/

@[expose] public section

namespace MiscMath.Analysis.SignedPermutationFolds

open Set

variable {d : ℕ}

/-- Witness that `G : (I → ℝ) → (I' → ℝ)` is a fold morphism on finitely many polyhedral
pieces: on `piece l`, input `i` is sent with sign `±1` to output `dst l i`, outputs outside
the range of `dst l` are constant. -/
structure FoldMorphism (I I' : Type) [Fintype I] (G : (I → ℝ) → I' → ℝ) : Type 1 where
  /-- Index type of the pieces. -/
  ι : Type
  [instFintype : Fintype ι]
  /-- The pieces (polyhedra in `I → ℝ`; they need not cover `I → ℝ`). -/
  piece : ι → Set (I → ℝ)
  isPolyhedral_piece : ∀ l, IsPolyhedral (piece l)
  /-- Where each input entry goes on piece `l`. -/
  dst : ι → I ↪ I'
  sign : ι → I → ℝ
  sign_eq : ∀ l i, sign l i = 1 ∨ sign l i = -1
  const : ι → I' → ℝ
  apply_dst : ∀ l, ∀ y ∈ piece l, ∀ i, G y (dst l i) = sign l i * y i + const l (dst l i)
  apply_of_forall_ne : ∀ l, ∀ y ∈ piece l, ∀ i', (∀ i, dst l i ≠ i') → G y i' = const l i'

attribute [instance] FoldMorphism.instFintype

/-- **Composition lemma with pruning.** Let `W` witness that `Φ` is a fold list, `M` that
`G` is a fold morphism, and `R k l` a relation selecting, for each cell `k`, the pieces kept
for it, such that every point of `cube d ∩ cell k` is sent by `Φ` into some kept piece. Then
`G ∘ Φ` is a fold list whose active sets are the `(W.active k).map (M.dst l)` with `R k l`.
Proof: new cells `{p : W.ι × M.ι // R p.1 p.2}`, cell `W.cell k ∩ {x | A_k *ᵥ x + W.const k ∈
M.piece l}` with `A_k i j = if W.emb k j = i then W.sign k j * s else 0` (polyhedral by
`IsPolyhedral.preimage_mulVec_add`), embedding `(W.emb k).trans (M.dst l)`, sign
`M.sign l (W.emb k j) * W.sign k j`, constants pushed through `M`. -/
theorem FoldCover.isFoldListWith_comp {I : Type} [Fintype I] {s : ℝ} {Φ : Vec d → I → ℝ}
    (W : FoldCover s I Φ) {I' : Type} {G : (I → ℝ) → I' → ℝ} (M : FoldMorphism I I' G)
    (R : W.ι → M.ι → Prop)
    (hR : ∀ k, ∀ x ∈ cube d ∩ W.cell k, ∃ l, R k l ∧ Φ x ∈ M.piece l)
    {Q' : Finset I' → Prop} (hQ' : ∀ k l, R k l → Q' ((W.active k).map (M.dst l))) :
    IsFoldListWith s Q' (fun x => G (Φ x)) := by
  classical
  -- the affine formula `ℓ k x = A k *ᵥ x + const k` of cell `k`
  let A : W.ι → Matrix I (Fin d) ℝ := fun k =>
    Matrix.of fun i j => if W.emb k j = i then W.sign k j * s else 0
  let ℓ : W.ι → Vec d → I → ℝ := fun k x => (A k).mulVec x + W.const k
  have hℓ_emb : ∀ k x j, ℓ k x (W.emb k j) = W.sign k j * s * x j + W.const k (W.emb k j) := by
    intro k x j
    simp only [ℓ, A, Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul,
      zero_mul]
    rw [Finset.sum_eq_single j (fun j' _ hj' => ite_eq_right fun h => hj' ((W.emb k).injective h))
      (fun h => absurd (Finset.mem_univ j) h), ite_eq_left rfl]
  have hℓ_not : ∀ k x i, (∀ j, W.emb k j ≠ i) → ℓ k x i = W.const k i := by
    intro k x i hi
    simp [ℓ, A, Matrix.mulVec, dotProduct, hi]
  have hℓ : ∀ k, ∀ x ∈ cube d ∩ W.cell k, Φ x = ℓ k x := by
    intro k x hx
    funext i
    by_cases h : ∃ j, W.emb k j = i
    · obtain ⟨j, rfl⟩ := h
      rw [W.apply_emb k x hx j, hℓ_emb]
    · push Not at h
      rw [W.apply_of_forall_ne k x hx i h, hℓ_not k x i h]
  -- constants of the composite
  let c' : W.ι → M.ι → I' → ℝ := fun k l i' =>
    if h : ∃ i, M.dst l i = i' then M.sign l h.choose * W.const k h.choose + M.const l i'
    else M.const l i'
  have hc'_dst : ∀ k l i,
      c' k l (M.dst l i) = M.sign l i * W.const k i + M.const l (M.dst l i) := by
    intro k l i
    have h : ∃ i₀, M.dst l i₀ = M.dst l i := ⟨i, rfl⟩
    simp only [c', dite_eq_left h]
    rw [(M.dst l).injective h.choose_spec]
  have hc'_not : ∀ k l i', (∀ i, M.dst l i ≠ i') → c' k l i' = M.const l i' := by
    intro k l i' h
    simp only [c']
    rw [dite_eq_right (by push Not; exact h)]
  refine ⟨{ ι := {p : W.ι × M.ι // R p.1 p.2},
             cell := fun p => W.cell p.val.1 ∩ {x | ℓ p.val.1 x ∈ M.piece p.val.2},
             isPolyhedral_cell := fun p => (W.isPolyhedral_cell _).inter
               ((M.isPolyhedral_piece _).preimage_mulVec_add _ _),
             cube_subset := ?_,
             emb := fun p => (W.emb p.val.1).trans (M.dst p.val.2),
             sign := fun p j => M.sign p.val.2 (W.emb p.val.1 j) * W.sign p.val.1 j,
             sign_eq := ?_,
             const := fun p => c' p.val.1 p.val.2,
             apply_emb := ?_,
             apply_of_forall_ne := ?_ }, ?_⟩
  · intro x hx
    obtain ⟨k, hk⟩ := mem_iUnion.1 (W.cube_subset hx)
    obtain ⟨l, hRl, hl⟩ := hR k x ⟨hx, hk⟩
    refine mem_iUnion.2 ⟨⟨(k, l), hRl⟩, hk, ?_⟩
    change ℓ k x ∈ M.piece l
    rw [← hℓ k x ⟨hx, hk⟩]
    exact hl
  · intro p j
    rcases M.sign_eq p.val.2 (W.emb p.val.1 j) with h1 | h1 <;>
      rcases W.sign_eq p.val.1 j with h2 | h2 <;> simp [h1, h2]
  · rintro ⟨⟨k, l⟩, hRkl⟩ x ⟨hxK, hxk, hxl⟩ j
    have hy : Φ x ∈ M.piece l := by rw [hℓ k x ⟨hxK, hxk⟩]; exact hxl
    simp only [Function.Embedding.trans_apply]
    rw [M.apply_dst l (Φ x) hy, W.apply_emb k x ⟨hxK, hxk⟩ j, hc'_dst]
    ring
  · rintro ⟨⟨k, l⟩, hRkl⟩ x ⟨hxK, hxk, hxl⟩ i' hi'
    have hy : Φ x ∈ M.piece l := by rw [hℓ k x ⟨hxK, hxk⟩]; exact hxl
    by_cases h : ∃ i, M.dst l i = i'
    · obtain ⟨i, rfl⟩ := h
      have hi : ∀ j, W.emb k j ≠ i := fun j hj => hi' j (by simp [hj])
      simp only
      rw [M.apply_dst l (Φ x) hy, W.apply_of_forall_ne k x ⟨hxK, hxk⟩ i hi, hc'_dst]
    · push Not at h
      simp only
      rw [M.apply_of_forall_ne l (Φ x) hy i' h, hc'_not k l i' h]
  · rintro ⟨⟨k, l⟩, hRkl⟩
    convert hQ' k l hRkl using 1
    simp [FoldCover.active, Finset.map_map]

/-- Composition without pruning: if the pieces cover the values of `Φ` on `cube d`, then
`G ∘ Φ` is a fold list whose active sets are images of the old ones. -/
theorem IsFoldListWith.comp_of_cover {I : Type} [Fintype I] {s : ℝ} {Q : Finset I → Prop}
    {Φ : Vec d → I → ℝ} (hΦ : IsFoldListWith s Q Φ) {I' : Type} {G : (I → ℝ) → I' → ℝ}
    (M : FoldMorphism I I' G) (hcov : ∀ x ∈ cube d, ∃ l, Φ x ∈ M.piece l)
    {Q' : Finset I' → Prop} (hQ' : ∀ S l, Q S → Q' (S.map (M.dst l))) :
    IsFoldListWith s Q' (fun x => G (Φ x)) := by
  obtain ⟨W, hW⟩ := hΦ
  refine W.isFoldListWith_comp M (fun _ _ => True) (fun k x hx => ?_)
    (fun k l _ => hQ' _ l (hW k))
  obtain ⟨l, hl⟩ := hcov x hx.1
  exact ⟨l, trivial, hl⟩

end MiscMath.Analysis.SignedPermutationFolds
