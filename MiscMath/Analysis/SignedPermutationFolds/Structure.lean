/-
Copyright (c) 2026 George A. Constantinides. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George A. Constantinides (selection, specification), Claude (formalisation, proof)
-/
module

public import MiscMath.Analysis.SignedPermutationFolds.Compose
public import MiscMath.Analysis.SignedPermutationFolds.Values

/-!
# The pre-transfer list is a fold list

Support module of `MiscMath/Analysis/SignedPermutationFolds.lean`: the structure of the source's
pre-transfer list, built from its three families of fold morphisms.

Three combinators, each a fold morphism followed by `IsFoldListWith.comp_of_cover`:

* `map_entrywise`: apply a 1-D fold `g i` to every entry `i` (`|· - c|`, `c - ·`).
  Active sets are unchanged (`dst = id`, slopes `±1`).
* `map_copies`: replace every entry `i` by the copies `g j`, `j : J`, of it (staircase);
  output index `J × I`.
* `map_sortBlocks`: sort each block (pieces `{y | Monotone (y ∘ σ)}` per block,
  `σ : Perm (Fin n)`; on a piece the sort is the fixed permutation `σ`,
  by `Tuple.comp_sort_eq_comp_iff_monotone`).

`ConeData.isFoldListWith_preTransfer` composes them.
The activity predicate is not tracked here (`fun _ => True`): the sweep only needs
`card = d`, which every fold list has (`IsFoldListWith.and_card`).
-/

@[expose] public section

namespace MiscMath.Analysis.SignedPermutationFolds

open Set

variable {d : ℕ} {I : Type} [Finite I] {s : ℝ} {Q : Finset I → Prop} {Φ : Vec d → I → ℝ}

/-- **Entrywise 1-D folds.** Pieces: products over `i` of the intervals of `g i` covering
`[-B, B]`, `B` a bound for `Φ` on `cube d` (`IsFoldListWith.exists_bound`), indexed by
`(i : I) → ι i`; `dst = id`, so `Q` is preserved. -/
theorem IsFoldListWith.map_entrywise (hΦ : IsFoldListWith s Q Φ) (g : I → ℝ → ℝ)
    (hg : ∀ i B, IsFold1 (g i) (Icc (-B) B)) :
    IsFoldListWith s Q (fun x i => g i (Φ x i)) := by
  classical
  cases nonempty_fintype I
  obtain ⟨B, hB⟩ := hΦ.exists_bound
  choose ι hι lo hi σ κ hσ hcov hval using fun i => hg i B
  let : ∀ i, Fintype (ι i) := hι
  let M : FoldMorphism I I (fun y i => g i (y i)) :=
    { ι := (i : I) → ι i
      piece := fun p => ⋂ i, {y : I → ℝ | y i ∈ Icc (lo i (p i)) (hi i (p i))}
      isPolyhedral_piece := fun p =>
        IsPolyhedral.iInter fun i => isPolyhedral_coord_mem_Icc i _ _
      dst := fun _ => Function.Embedding.refl I
      sign := fun p i => σ i (p i)
      sign_eq := fun p i => hσ i (p i)
      const := fun p i => κ i (p i)
      apply_dst := fun p y hy i => hval i (p i) (y i) (mem_iInter.1 hy i)
      apply_of_forall_ne := fun _ _ _ i' h => absurd rfl (h i') }
  refine hΦ.comp_of_cover M (fun x hx => ?_) (fun S _ hS => by simpa [M] using hS)
  have h : ∀ i, ∃ p, Φ x i ∈ Icc (lo i p) (hi i p) := fun i =>
    mem_iUnion.1 (hcov i (abs_le.1 (hB x hx i)))
  choose p hp using h
  exact ⟨p, mem_iInter.2 hp⟩

/-- **Copies.** Pieces: for each entry `i` an interval `p i` of the copies cover of `[-B, B]`,
indexed by `(i : I) → ι`; `dst p i = (q (p i), i)` (the moving copy), every other output
`(j, i)` is constant. -/
theorem IsFoldListWith.map_copies (hΦ : IsFoldListWith s Q Φ) {J : Type} (g : J → ℝ → ℝ)
    (hg : ∀ B, IsCopies1 g (Icc (-B) B)) :
    IsFoldListWith s (fun _ => True) (fun x (p : J × I) => g p.1 (Φ x p.2)) := by
  classical
  cases nonempty_fintype I
  obtain ⟨B, hB⟩ := hΦ.exists_bound
  obtain ⟨ι, hι, lo, hi, q, σ, κ, hσ, hcov, hval⟩ := hg B
  let M : FoldMorphism I (J × I) (fun y p => g p.1 (y p.2)) :=
    { ι := I → ι
      piece := fun p => ⋂ i, {y : I → ℝ | y i ∈ Icc (lo (p i)) (hi (p i))}
      isPolyhedral_piece := fun p =>
        IsPolyhedral.iInter fun i => isPolyhedral_coord_mem_Icc i _ _
      dst := fun p => ⟨fun i => (q (p i), i), fun i i' h => congrArg Prod.snd h⟩
      sign := fun p i => σ (p i)
      sign_eq := fun p i => hσ (p i)
      const := fun p ji => κ (p ji.2) ji.1
      apply_dst := fun p y hy i => (hval (p i) (y i) (mem_iInter.1 hy i)).1
      apply_of_forall_ne := fun p y hy ji h =>
        (hval (p ji.2) (y ji.2) (mem_iInter.1 hy ji.2)).2 ji.1 fun hj =>
          h ji.2 (Prod.ext hj.symm rfl) }
  refine hΦ.comp_of_cover M (fun x hx => ?_) (fun _ _ _ => trivial)
  have h : ∀ i, ∃ p, Φ x i ∈ Icc (lo p) (hi p) := fun i =>
    mem_iUnion.1 (hcov (abs_le.1 (hB x hx i)))
  choose p hp using h
  exact ⟨p, mem_iInter.2 hp⟩

/-- **Blockwise sort.** Pieces indexed by `σ : β → Equiv.Perm (Fin n)`:
`{y | ∀ b, Monotone fun k => y (e (b, σ b k))}` (polyhedral: finitely many `≤` between two
coordinates); they cover everything (`σ b = Tuple.sort _`, `Tuple.monotone_sort`); on a piece
`sortBlocks e y (e (b, k)) = y (e (b, σ b k))` (`Tuple.comp_sort_eq_comp_iff_monotone`), so
`dst σ (e (b, k)) = e (b, (σ b).symm k)`, sign `1`, constant `0`. -/
theorem IsFoldListWith.map_sortBlocks (hΦ : IsFoldListWith s Q Φ) {β : Type} [Finite β]
    {n : ℕ} (e : β × Fin n ≃ I) :
    IsFoldListWith s (fun _ => True) (fun x => sortBlocks e (Φ x)) := by
  classical
  cases nonempty_fintype I
  cases nonempty_fintype β
  -- on the piece of `σ`, entry `e (b, k)` of the sorted list is `y (e (b, σ b k))`
  have key : ∀ (σ : β → Equiv.Perm (Fin n)) (y : I → ℝ),
      (∀ b, Monotone fun k => y (e (b, σ b k))) →
      ∀ b k, sortBlocks e y (e (b, k)) = y (e (b, σ b k)) := by
    intro σ y hy b k
    have h := (Tuple.comp_sort_eq_comp_iff_monotone (f := fun k => y (e (b, k)))
      (σ := σ b)).2 (hy b)
    simpa [sortBlocks] using (congrFun h k).symm
  let D : (β → Equiv.Perm (Fin n)) → I ≃ I := fun σ =>
    e.symm.trans ((Equiv.prodShear (Equiv.refl β) fun b => (σ b).symm).trans e)
  have hD : ∀ σ b k, D σ (e (b, k)) = e (b, (σ b).symm k) := by
    intro σ b k
    simp [D, Equiv.prodShear]
  let pc : (β → Equiv.Perm (Fin n)) → Set (I → ℝ) := fun σ =>
    ⋂ (p : β × {kk : Fin n × Fin n // kk.1 ≤ kk.2}),
      {y : I → ℝ | 1 * y (e (p.1, σ p.1 p.2.val.1)) + 0 ≤ 1 * y (e (p.1, σ p.1 p.2.val.2)) + 0}
  have hmono : ∀ σ, ∀ y ∈ pc σ, ∀ b, Monotone fun k => y (e (b, σ b k)) := by
    intro σ y hy b k k' hkk'
    simpa using mem_iInter.1 hy (b, ⟨(k, k'), hkk'⟩)
  let M : FoldMorphism I I (sortBlocks e) :=
    { ι := β → Equiv.Perm (Fin n)
      piece := pc
      isPolyhedral_piece := fun σ =>
        IsPolyhedral.iInter fun _ => isPolyhedral_coord_affine_le _ _ _ _ _ _
      dst := fun σ => (D σ).toEmbedding
      sign := fun _ _ => 1
      sign_eq := fun _ _ => Or.inl rfl
      const := fun _ _ => 0
      apply_dst := ?_
      apply_of_forall_ne := ?_ }
  · refine hΦ.comp_of_cover M (fun x _ => ?_) (fun _ _ _ => trivial)
    refine ⟨fun b => Tuple.sort fun k => Φ x (e (b, k)), mem_iInter.2 fun p => ?_⟩
    have := Tuple.monotone_sort (fun k => Φ x (e (p.1, k))) p.2.property
    simpa using this
  · intro σ y hy i
    obtain ⟨⟨b, k⟩, rfl⟩ := e.surjective i
    change sortBlocks e y (D σ (e (b, k))) = 1 * y (e (b, k)) + 0
    rw [hD, key σ y (hmono σ y hy) b]
    simp
  · intro σ _ _ i' h
    exact absurd ((D σ).apply_symm_apply i') (h _)

/-- **The pre-transfer list is a fold list with gain `s = m L`.** -/
theorem ConeData.isFoldListWith_preTransfer {N : ℕ} [NeZero d] [NeZero N] (P : ConeData d N)
    (hL : 0 < P.L) (hM : 0 < P.M) :
    IsFoldListWith P.gain (fun _ => True) P.preTransfer := by
  have hm : 0 < d * N := Nat.mul_pos (NeZero.pos d) (NeZero.pos N)
  have hs : 0 < P.gain := mul_pos (by exact_mod_cast hm) hL
  have hH : 0 < P.gain / P.M := div_pos hs (by exact_mod_cast hM)
  have h1 := (isFoldListWith_start (d := d) P.gain).map_copies
    (fun (q : Fin d × Fin N) t => stair (P.gain / P.M) (d * N) (finProdFinEquiv q) t)
    (fun B => isCopies1_stair finProdFinEquiv hm hH (-B) B)
  have h2 := h1.map_entrywise (fun (p : Idx d N) t => |t - P.L * P.z p.1.2 p.2|)
    (fun _ _ => isFold1_abs_sub _ _ _)
  have h3 := h2.map_sortBlocks (Equiv.refl (Idx d N))
  have h4 := h3.map_entrywise (fun (p : Idx d N) t => P.w p.1.1 p.1.2 - t)
    (fun _ _ => isFold1_const_sub _ _ _)
  exact h4.map_sortBlocks (centreBlocks d N)

end MiscMath.Analysis.SignedPermutationFolds
