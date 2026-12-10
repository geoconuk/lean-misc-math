/-
Copyright (c) 2026 George A. Constantinides. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George A. Constantinides (selection, specification), Claude (formalisation, proof)
-/
module

public import MiscMath.Analysis.SignedPermutationFolds.Polyhedra

/-!
# Fold lists with an activity predicate

Support module of `MiscMath/Analysis/SignedPermutationFolds.lean`: the source's fold lists.

A *fold list* with gain `s` indexed by a finite type `I` is a map `Φ : Vec d → (I → ℝ)`
together with a finite cover of `K = cube d` by polyhedra `C k`, such that on `K ∩ C k`:

* exactly `d` entries are *active*: entry `emb k j` equals `sign k j * s * x j + const k (emb k j)`
  with `sign k j = ±1`, so the active entries use the `d` distinct input coordinates;
* every other entry `i` is the constant `const k i`.

The *active set* of cell `k` is `W.active k = univ.map (emb k)`, a `Finset I` of card `d`.
`IsFoldListWith s Q Φ` says that some witness exists all of whose active sets satisfy `Q`.

The invariant is kept on **every** closed cell, degenerate ones included, which
is why refinements must be pruned (`FoldCover.isFoldListWith_comp`, relation `R`).
-/

@[expose] public section

namespace MiscMath.Analysis.SignedPermutationFolds

open Set

variable {d : ℕ} {I : Type}

/-- Witness that `Φ : Vec d → (I → ℝ)` is a fold list with gain `s`: a finite polyhedral
cover of `cube d`, and on each cell an embedding `emb k : Fin d ↪ I` of active entries with
signs `±1`, plus constants for every entry. Only the values on `cube d ∩ cell k` matter. -/
structure FoldCover (s : ℝ) (I : Type) (Φ : Vec d → I → ℝ) : Type 1 where
  /-- Index type of the cells. -/
  ι : Type
  [instFintype : Fintype ι]
  /-- The cells: closed polyhedra covering `cube d`. -/
  cell : ι → Set (Vec d)
  isPolyhedral_cell : ∀ k, IsPolyhedral (cell k)
  cube_subset : cube d ⊆ ⋃ k, cell k
  /-- Active entries on cell `k`: input coordinate `j` drives entry `emb k j`. -/
  emb : ι → Fin d ↪ I
  /-- Signs of the active entries. -/
  sign : ι → Fin d → ℝ
  sign_eq : ∀ k j, sign k j = 1 ∨ sign k j = -1
  /-- Constant parts (for active entries: the offset; otherwise: the value). -/
  const : ι → I → ℝ
  apply_emb : ∀ k, ∀ x ∈ cube d ∩ cell k, ∀ j,
    Φ x (emb k j) = sign k j * s * x j + const k (emb k j)
  apply_of_forall_ne : ∀ k, ∀ x ∈ cube d ∩ cell k, ∀ i, (∀ j, emb k j ≠ i) →
    Φ x i = const k i

attribute [instance] FoldCover.instFintype

namespace FoldCover

variable {s : ℝ} {Φ : Vec d → I → ℝ}

/-- The active set of cell `k`. -/
def active (W : FoldCover s I Φ) (k : W.ι) : Finset I :=
  Finset.univ.map (W.emb k)

theorem mem_active (W : FoldCover s I Φ) {k : W.ι} {i : I} :
    i ∈ W.active k ↔ ∃ j, W.emb k j = i := by
  simp [active]

/-- Every active set has exactly `d` elements. -/
theorem card_active (W : FoldCover s I Φ) (k : W.ι) : (W.active k).card = d := by
  simp [active]

/-- An inactive entry is constant on its cell. -/
theorem apply_of_not_mem_active (W : FoldCover s I Φ) {k : W.ι} {x : Vec d}
    (hx : x ∈ cube d ∩ W.cell k) {i : I} (hi : i ∉ W.active k) : Φ x i = W.const k i :=
  W.apply_of_forall_ne k x hx i fun j hj => hi (W.mem_active.2 ⟨j, hj⟩)

/-- Fold-list entries are bounded on `cube d` (from the cell formulas:
`|entry| ≤ |s| + ∑ |const|`). This is what makes `v ≤ ρ` available in the transfer step. -/
theorem exists_bound [Finite I] (W : FoldCover s I Φ) :
    ∃ B, ∀ x ∈ cube d, ∀ i, |Φ x i| ≤ B := by
  cases nonempty_fintype I
  refine ⟨|s| + ∑ k, ∑ i, |W.const k i|, fun x hx i => ?_⟩
  obtain ⟨k, hk⟩ := mem_iUnion.1 (W.cube_subset hx)
  have hc : ∀ i', |W.const k i'| ≤ ∑ k, ∑ i, |W.const k i| := fun i' =>
    (Finset.single_le_sum (f := fun i => |W.const k i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ i')).trans
      (Finset.single_le_sum (f := fun k => ∑ i, |W.const k i|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k))
  by_cases h : ∃ j, W.emb k j = i
  · obtain ⟨j, rfl⟩ := h
    rw [W.apply_emb k x ⟨hx, hk⟩ j]
    have hx0 : 0 ≤ x j := hx.1 j
    have hx1 : x j ≤ 1 := hx.2 j
    have hxj : |x j| ≤ 1 := abs_le.2 ⟨by linarith, hx1⟩
    have hsg : |W.sign k j| = 1 := by rcases W.sign_eq k j with h | h <;> simp [h]
    calc |W.sign k j * s * x j + W.const k (W.emb k j)|
        ≤ |W.sign k j * s * x j| + |W.const k (W.emb k j)| := abs_add_le _ _
      _ ≤ |s| + ∑ k, ∑ i, |W.const k i| := by
          refine add_le_add ?_ (hc _)
          rw [abs_mul, abs_mul, hsg, one_mul]
          exact mul_le_of_le_one_right (abs_nonneg s) hxj
  · push Not at h
    rw [W.apply_of_forall_ne k x ⟨hx, hk⟩ i h]
    linarith [abs_nonneg s, hc i]

end FoldCover

/-- `Φ` is a fold list with gain `s` all of whose active sets satisfy `Q`. -/
def IsFoldListWith (s : ℝ) (Q : Finset I → Prop) (Φ : Vec d → I → ℝ) : Prop :=
  ∃ W : FoldCover s I Φ, ∀ k, Q (W.active k)

namespace IsFoldListWith

variable {s : ℝ} {Q Q' : Finset I → Prop} {Φ Ψ : Vec d → I → ℝ}

/-- Weakening the activity predicate. -/
theorem mono (hΦ : IsFoldListWith s Q Φ) (h : ∀ S, Q S → Q' S) : IsFoldListWith s Q' Φ :=
  let ⟨W, hW⟩ := hΦ
  ⟨W, fun k => h _ (hW k)⟩

/-- Every active set has card `d`; record it in the predicate. -/
theorem and_card (hΦ : IsFoldListWith s Q Φ) :
    IsFoldListWith s (fun S => Q S ∧ S.card = d) Φ :=
  let ⟨W, hW⟩ := hΦ
  ⟨W, fun k => ⟨hW k, W.card_active k⟩⟩

/-- Only the values on `cube d` matter. -/
theorem congr (hΦ : IsFoldListWith s Q Φ) (h : ∀ x ∈ cube d, Φ x = Ψ x) :
    IsFoldListWith s Q Ψ := by
  obtain ⟨W, hW⟩ := hΦ
  refine ⟨{ W with
    apply_emb := fun k x hx j => by rw [← h x hx.1]; exact W.apply_emb k x hx j
    apply_of_forall_ne := fun k x hx i hi => by
      rw [← h x hx.1]; exact W.apply_of_forall_ne k x hx i hi }, hW⟩

/-- Fold-list entries are bounded on `cube d`. -/
theorem exists_bound [Finite I] (hΦ : IsFoldListWith s Q Φ) :
    ∃ B, ∀ x ∈ cube d, ∀ i, |Φ x i| ≤ B :=
  let ⟨W, _⟩ := hΦ
  W.exists_bound

end IsFoldListWith

/-- The start list `Φ₀ x = s • x`, indexed by `Fin d`: one cell, identity embedding. -/
theorem isFoldListWith_start (s : ℝ) :
    IsFoldListWith s (fun _ : Finset (Fin d) => True) (fun x j => s * x j) :=
  ⟨{ ι := Unit
     cell := fun _ => univ
     isPolyhedral_cell := fun _ => isPolyhedral_univ
     cube_subset := fun x _ => mem_iUnion.2 ⟨(), mem_univ x⟩
     emb := fun _ => Function.Embedding.refl _
     sign := fun _ _ => 1
     sign_eq := fun _ _ => Or.inl rfl
     const := fun _ _ => 0
     apply_emb := fun _ _ _ _ => by simp
     apply_of_forall_ne := fun _ _ _ i hi => absurd rfl (hi i) }, fun _ => trivial⟩

end MiscMath.Analysis.SignedPermutationFolds
