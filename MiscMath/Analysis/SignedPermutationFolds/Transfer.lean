/-
Copyright (c) 2026 George A. Constantinides. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George A. Constantinides (selection, specification), Claude (formalisation, proof)
-/
module

public import MiscMath.Analysis.SignedPermutationFolds.Compose
public import MiscMath.Analysis.SignedPermutationFolds.OneDim
public import MiscMath.Analysis.SignedPermutationFolds.Sweep

/-!
# The fused activity transfer

Support module of `MiscMath/Analysis/SignedPermutationFolds.lean`: the source's Transfer lemma.

For entries `a ≠ b`, centres `C` (the constants of `a` on cells where `a` is inactive),
a radius `ρ` and a 1-D fold `v` (vanishing at the constants `D` of `b` on cells where `b` is
inactive, values in `[0, ρ]` on the range of `b`), the fused transfer map is

`a' = ψ(a) + max(φ(a), v(b))`, `b' = min(φ(a), v(b))`, all other entries unchanged,

with `φ = capDist C ρ`, `ψ = bumpPsi C ρ = u - φ`. Outside the intervals `[c - ρ, c + ρ]`
this is `(u(a), v(b))`; inside the interval about `c` it is
`(u(c) + max(|a - c|, v(b)), min(|a - c|, v(b)))`, the source's formula.

On every piece of the fused morphism, `dst` is the identity or the swap of `a` and `b`
(`exists_transferMorphism`). Pruning (relation `R` in `IsFoldListWith.transfer`):

* `a` inactive on cell `k` (value `c ∈ C`): keep only swap pieces. They cover, since
  `|a - c| = 0 ≤ v(b)`. Active set: `S.map (swap a b) = T_{a,b} S`.
* `a` active, `b` inactive (value in `D`, `v = 0`): keep only identity pieces. They cover,
  since `φ(a) ≥ 0 = v(b)`. Active set: `S = T_{a,b} S`.
* both active: keep all pieces; `S.map (swap a b) = S = T_{a,b} S`.

Error on `a`: `|a' - a| ≤ |u(a) - a| + (max(φ, v) - φ) ≤ 2|C|ρ + ρ`.
-/

@[expose] public section

namespace MiscMath.Analysis.SignedPermutationFolds

open Set

variable {I : Type} [DecidableEq I]

/-- The fused transfer map on `I → ℝ` (identity off `{a, b}`). -/
noncomputable def transferMap (a b : I) (C : Finset ℝ) (ρ : ℝ) (v : ℝ → ℝ) (y : I → ℝ) :
    I → ℝ :=
  Function.update
    (Function.update y a (bumpPsi C ρ (y a) + max (capDist C ρ (y a)) (v (y b))))
    b (min (capDist C ρ (y a)) (v (y b)))

section transferMap

variable {a b : I} {C : Finset ℝ} {ρ : ℝ} {v : ℝ → ℝ}

theorem transferMap_apply_left (hab : a ≠ b) (y : I → ℝ) :
    transferMap a b C ρ v y a = bumpPsi C ρ (y a) + max (capDist C ρ (y a)) (v (y b)) := by
  simp [transferMap, Function.update_of_ne hab]

theorem transferMap_apply_right (y : I → ℝ) :
    transferMap a b C ρ v y b = min (capDist C ρ (y a)) (v (y b)) := by
  simp [transferMap]

theorem transferMap_apply_of_ne {i : I} (hia : i ≠ a) (hib : i ≠ b) (y : I → ℝ) :
    transferMap a b C ρ v y i = y i := by
  simp [transferMap, Function.update_of_ne hia, Function.update_of_ne hib]

/-- Perturbation bound on the designated entry: `|a' - a| ≤ (2|C| + 1) ρ` whenever
`v(b) ≤ ρ`. -/
theorem abs_transferMap_sub_le (hab : a ≠ b) (hρ : 0 ≤ ρ) (hC : RhoSep C ρ) (y : I → ℝ)
    (hv1 : v (y b) ≤ ρ) :
    |transferMap a b C ρ v y a - y a| ≤ (2 * C.card + 1) * ρ := by
  rw [transferMap_apply_left hab]
  set φ := capDist C ρ (y a)
  have hu := abs_bumpU_sub_le C hρ (y a)
  have hφ : 0 ≤ φ := capDist_nonneg hρ hC (y a)
  have hsplit : bumpPsi C ρ (y a) + max φ (v (y b)) - y a =
      (bumpU C ρ (y a) - y a) + (max φ (v (y b)) - φ) := by
    simp only [bumpPsi, φ]; ring
  have hm0 : 0 ≤ max φ (v (y b)) - φ := sub_nonneg.2 (le_max_left _ _)
  have hm1 : max φ (v (y b)) - φ ≤ ρ := by
    rcases le_total φ (v (y b)) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  rw [hsplit]
  calc |bumpU C ρ (y a) - y a + (max φ (v (y b)) - φ)|
      ≤ |bumpU C ρ (y a) - y a| + |max φ (v (y b)) - φ| := abs_add_le _ _
    _ ≤ 2 * C.card * ρ + ρ := add_le_add hu (by rw [abs_of_nonneg hm0]; exact hm1)
    _ = (2 * C.card + 1) * ρ := by ring

end transferMap

/-- An embedding equal to the identity or to a swap is surjective. -/
private theorem exists_eq_of_refl_or_swap {a b : I} {e : I ↪ I}
    (he : e = Function.Embedding.refl I ∨ e = (Equiv.swap a b).toEmbedding) (j : I) :
    ∃ i, e i = j := by
  rcases he with rfl | rfl
  · exact ⟨j, rfl⟩
  · exact ⟨Equiv.swap a b j, by simp⟩

/-- **The fused transfer morphism.** With `ρ`-separated centres `C`, an `a`-side split `hA`
of `[-B, B]`, and a fold `v` on `[-B, B]` with values in `[0, ρ]` vanishing on `D`, the
transfer map is a fold morphism on the box `|y a|, |y b| ≤ B` whose pieces act on `{a, b}` as
the identity or the swap, with the three coverage properties used for pruning. Proof: pieces
indexed by (`a`-interval `p` of `hA`, `v`-interval `r` of `hv`, a comparison bit), each
`{y | y a ∈ [lo p, hi p], y b ∈ [lo r, hi r] ∩ [-B, B], ± (φ(y a) - v(y b)) ≥ 0}` (on inner
`p` both sides are affine: `isPolyhedral_coord_affine_le`). Outer `p`: `max(ρ, v) = ρ`, so
`dst = id`. Inner `p`: `φ ≥ v` gives `dst = id`, `φ ≤ v` gives `dst = swap`. Coverage uses
`capDist_eq_zero` (swap) and `capDist_nonneg` with `v = 0` on `D` (identity). -/
theorem exists_transferMorphism [Fintype I] {a b : I} (hab : a ≠ b) {C : Finset ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (hC : RhoSep C ρ) {B : ℝ} (hA : ASideCover C ρ B) {D : Finset ℝ}
    {v : ℝ → ℝ} (hv : IsFold1 v (Icc (-B) B)) (hvρ : ∀ t ∈ Icc (-B) B, 0 ≤ v t ∧ v t ≤ ρ)
    (hvD : ∀ t ∈ D, v t = 0) :
    ∃ M : FoldMorphism I I (transferMap a b C ρ v),
      (∀ l, M.dst l = Function.Embedding.refl I ∨ M.dst l = (Equiv.swap a b).toEmbedding) ∧
      (∀ y : I → ℝ, |y a| ≤ B → |y b| ≤ B → ∃ l, y ∈ M.piece l) ∧
      (∀ y : I → ℝ, y a ∈ C → |y a| ≤ B → |y b| ≤ B →
        ∃ l, M.dst l = (Equiv.swap a b).toEmbedding ∧ y ∈ M.piece l) ∧
      (∀ y : I → ℝ, y b ∈ D → |y a| ≤ B → |y b| ≤ B →
        ∃ l, M.dst l = Function.Embedding.refl I ∧ y ∈ M.piece l) := by
  obtain ⟨ιA, _, lo, hi, inner, σ, κψ, κφ, hσ, hcovA, hout, hin, hcen⟩ := hA
  obtain ⟨ιv, _, lo', hi', σ', κ', hσ', hcovv, hvf⟩ := hv
  -- the comparison constraint of a piece (`β = true`: `φ ≤ v`, swap; else `v ≤ φ`, identity)
  let cons : ιA → ιv → Bool → Set (I → ℝ) := fun p r β =>
    if inner p = true then
      (if β = true then {y | σ p * y a + κφ p ≤ σ' r * y b + κ' r}
       else {y | σ' r * y b + κ' r ≤ σ p * y a + κφ p})
    else univ
  let piece : ιA × ιv × Bool → Set (I → ℝ) := fun l =>
    {y | y a ∈ Icc (lo l.1) (hi l.1)} ∩ {y | y b ∈ Icc (lo' l.2.1) (hi' l.2.1)} ∩
      {y | y b ∈ Icc (-B) B} ∩ cons l.1 l.2.1 l.2.2
  let isSwap : ιA × ιv × Bool → Prop := fun l => inner l.1 = true ∧ l.2.2 = true
  let dst : ιA × ιv × Bool → I ↪ I := fun l =>
    if isSwap l then (Equiv.swap a b).toEmbedding else Function.Embedding.refl I
  let sign : ιA × ιv × Bool → I → ℝ := fun l i =>
    if i = a then σ l.1 else if i = b then σ' l.2.1 else 1
  let const : ιA × ιv × Bool → I → ℝ := fun l j =>
    if j = a then
      κψ l.1 + (if inner l.1 = true then (if l.2.2 = true then κ' l.2.1 else κφ l.1) else ρ)
    else if j = b then (if isSwap l then κφ l.1 else κ' l.2.1) else 0
  have hdst : ∀ l, dst l = Function.Embedding.refl I ∨ dst l = (Equiv.swap a b).toEmbedding := by
    intro l
    by_cases h : isSwap l
    · exact Or.inr (ite_eq_left h)
    · exact Or.inl (ite_eq_right h)
  have hba : b ≠ a := hab.symm
  refine ⟨{ ι := ιA × ιv × Bool,
             piece := piece,
             isPolyhedral_piece := ?_,
             dst := dst,
             sign := sign,
             sign_eq := ?_,
             const := const,
             apply_dst := ?_,
             apply_of_forall_ne := ?_ }, hdst, ?_, ?_, ?_⟩
  · -- polyhedrality
    rintro ⟨p, r, β⟩
    refine (((isPolyhedral_coord_mem_Icc a _ _).inter (isPolyhedral_coord_mem_Icc b _ _)).inter
      (isPolyhedral_coord_mem_Icc b _ _)).inter ?_
    change IsPolyhedral (cons p r β)
    simp only [cons]
    split_ifs
    · exact isPolyhedral_coord_affine_le a b _ _ _ _
    · exact isPolyhedral_coord_affine_le b a _ _ _ _
    · exact isPolyhedral_univ
  · intro l i
    simp only [sign]
    split_ifs
    · exact hσ _
    · exact hσ' _
    · exact Or.inl rfl
  · -- the values on each piece
    rintro ⟨p, r, β⟩ y ⟨⟨⟨hya, hyb⟩, hyB⟩, hcons⟩ i
    have hw : v (y b) = σ' r * y b + κ' r := hvf r (y b) hyb
    have hvB := hvρ (y b) hyB
    have hL := transferMap_apply_left (C := C) (ρ := ρ) (v := v) hab y
    have hR := transferMap_apply_right (a := a) (C := C) (ρ := ρ) (v := v) (b := b) y
    cases hp : inner p
    · -- outer `a`-interval: identity
      obtain ⟨hφ, hψ⟩ := hout p hp (y a) hya
      have hdl : dst (p, r, β) = Function.Embedding.refl I := ite_eq_right (by simp [isSwap, hp])
      rw [hdl, Function.Embedding.refl_apply]
      by_cases hia : i = a
      · subst hia
        rw [hL, hφ, hψ, max_eq_left hvB.2]
        simp [sign, const, hp]; ring
      by_cases hib : i = b
      · subst hib
        rw [hR, hφ, min_eq_right hvB.2, hw]
        simp [sign, const, hia, isSwap, hp]
      · rw [transferMap_apply_of_ne hia hib]
        simp [sign, const, hia, hib]
    · obtain ⟨hψ, hφ⟩ := hin p hp (y a) hya
      cases β
      · -- inner, `v ≤ φ`: identity
        have hc : v (y b) ≤ capDist C ρ (y a) := by
          simp only [cons, hp, ite_true, Bool.false_eq_true, ite_false, mem_ofPred_eq] at hcons
          rw [hw, hφ]; exact hcons
        have hdl : dst (p, r, false) = Function.Embedding.refl I := ite_eq_right (by simp [isSwap])
        rw [hdl, Function.Embedding.refl_apply]
        by_cases hia : i = a
        · subst hia
          rw [hL, hψ, max_eq_left hc, hφ]
          simp [sign, const, hp]; ring
        by_cases hib : i = b
        · subst hib
          rw [hR, min_eq_right hc, hw]
          simp [sign, const, hia, isSwap]
        · rw [transferMap_apply_of_ne hia hib]
          simp [sign, const, hia, hib]
      · -- inner, `φ ≤ v`: swap
        have hc : capDist C ρ (y a) ≤ v (y b) := by
          simp only [cons, hp, ite_true, mem_ofPred_eq] at hcons
          rw [hw, hφ]; exact hcons
        have hdl : dst (p, r, true) = (Equiv.swap a b).toEmbedding := ite_eq_left ⟨hp, rfl⟩
        rw [hdl, Equiv.toEmbedding_apply]
        by_cases hia : i = a
        · subst hia
          rw [Equiv.swap_apply_left, hR, min_eq_left hc, hφ]
          simp [sign, const, hba, isSwap, hp]
        by_cases hib : i = b
        · subst hib
          rw [Equiv.swap_apply_right, hL, hψ, max_eq_right hc, hw]
          simp [sign, const, hia, hp]; ring
        · rw [Equiv.swap_apply_of_ne_of_ne hia hib, transferMap_apply_of_ne hia hib]
          simp [sign, const, hia, hib]
  · -- every output is hit, so this is vacuous
    intro l y _ i' hi'
    obtain ⟨i, hi⟩ := exists_eq_of_refl_or_swap (hdst l) i'
    exact absurd hi (hi' i)
  · -- coverage of the box
    intro y hya hyb
    obtain ⟨p, hp⟩ := mem_iUnion.1 (hcovA (abs_le.1 hya))
    obtain ⟨r, hr⟩ := mem_iUnion.1 (hcovv (abs_le.1 hyb))
    have hw : v (y b) = σ' r * y b + κ' r := hvf r (y b) hr
    cases hip : inner p
    · exact ⟨(p, r, false), ⟨⟨⟨hp, hr⟩, abs_le.1 hyb⟩, by simp [cons, hip]⟩⟩
    · obtain ⟨-, hφ⟩ := hin p hip (y a) hp
      rcases le_total (capDist C ρ (y a)) (v (y b)) with h | h
      · refine ⟨(p, r, true), ⟨⟨⟨hp, hr⟩, abs_le.1 hyb⟩, ?_⟩⟩
        simp only [cons, hip, ite_true, mem_ofPred_eq]
        rw [← hw, ← hφ]; exact h
      · refine ⟨(p, r, false), ⟨⟨⟨hp, hr⟩, abs_le.1 hyb⟩, ?_⟩⟩
        simp only [cons, hip, ite_true, Bool.false_eq_true, ite_false, mem_ofPred_eq]
        rw [← hw, ← hφ]; exact h
  · -- `a` at a centre: a swap piece
    intro y hyC hya hyb
    obtain ⟨p, hip, hp⟩ := hcen (y a) hyC (abs_le.1 hya)
    obtain ⟨r, hr⟩ := mem_iUnion.1 (hcovv (abs_le.1 hyb))
    have hw : v (y b) = σ' r * y b + κ' r := hvf r (y b) hr
    obtain ⟨-, hφ⟩ := hin p hip (y a) hp
    refine ⟨(p, r, true), ite_eq_left ⟨hip, rfl⟩, ⟨⟨⟨hp, hr⟩, abs_le.1 hyb⟩, ?_⟩⟩
    simp only [cons, hip, ite_true, mem_ofPred_eq]
    rw [← hw, ← hφ, capDist_eq_zero hρ.le hC hyC]
    exact (hvρ _ (abs_le.1 hyb)).1
  · -- `b` at a zero of `v`: an identity piece
    intro y hyD hya hyb
    obtain ⟨p, hp⟩ := mem_iUnion.1 (hcovA (abs_le.1 hya))
    obtain ⟨r, hr⟩ := mem_iUnion.1 (hcovv (abs_le.1 hyb))
    have hw : v (y b) = σ' r * y b + κ' r := hvf r (y b) hr
    refine ⟨(p, r, false), ite_eq_right (by simp [isSwap]), ⟨⟨⟨hp, hr⟩, abs_le.1 hyb⟩, ?_⟩⟩
    cases hip : inner p
    · simp [cons, hip]
    · obtain ⟨-, hφ⟩ := hin p hip (y a) hp
      simp only [cons, hip, ite_true, Bool.false_eq_true, ite_false, mem_ofPred_eq]
      rw [← hw, ← hφ, hvD _ hyD]
      exact capDist_nonneg hρ.le hC _

/-- **Transfer lemma.** For a fold list `Φ`, entries `a ≠ b` and `η > 0`
there is a fold list `Φ'` whose active sets are the `T_{a,b}` images of the old ones, which
moves entry `a` by at most `η` on `cube d`, and which leaves every entry other than `a`, `b`
unchanged. -/
theorem IsFoldListWith.transfer [Finite I] {d : ℕ} {s : ℝ} {Q : Finset I → Prop}
    {Φ : Vec d → I → ℝ} (hΦ : IsFoldListWith s Q Φ) {a b : I} (hab : a ≠ b) {η : ℝ}
    (hη : 0 < η) :
    ∃ Φ' : Vec d → I → ℝ, IsFoldListWith s (transferPred a b Q) Φ' ∧
      (∀ x ∈ cube d, |Φ' x a - Φ x a| ≤ η) ∧
      (∀ x ∈ cube d, ∀ i, i ≠ a → i ≠ b → Φ' x i = Φ x i) := by
  cases nonempty_fintype I
  classical
  obtain ⟨W, hW⟩ := hΦ
  obtain ⟨B, hB⟩ := W.exists_bound
  -- the centres `C` (constants of inactive `a`) and the zeros `D` (constants of inactive `b`)
  set C : Finset ℝ := (Finset.univ.filter fun k => a ∉ W.active k).image fun k => W.const k a
  set D : Finset ℝ := (Finset.univ.filter fun k => b ∉ W.active k).image fun k => W.const k b
  -- the radius
  obtain ⟨ρ₀, hρ₀, hsep₀⟩ := exists_rhoSep C
  set ρ := min ρ₀ (η / (2 * C.card + 1))
  have hρ : 0 < ρ := lt_min hρ₀ (div_pos hη (by positivity))
  have hsep : RhoSep C ρ := hsep₀.mono (min_le_left _ _)
  have hρη : (2 * C.card + 1) * ρ ≤ η := by
    have : ρ ≤ η / (2 * C.card + 1) := min_le_right _ _
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  -- the fold `v` and the morphism
  obtain ⟨v, hv, hvρ, hvD⟩ := exists_vFold D hρ B
  obtain ⟨M, hdst, hall, hswap, hid⟩ :=
    exists_transferMorphism hab hρ hsep (exists_aSide_cover hρ hsep B) hv hvρ hvD
  refine ⟨fun x => transferMap a b C ρ v (Φ x), ?_, fun x hx => ?_,
    fun x _ i hia hib => transferMap_apply_of_ne hia hib (Φ x)⟩
  · refine W.isFoldListWith_comp M
      (fun k l => (a ∉ W.active k → M.dst l = (Equiv.swap a b).toEmbedding) ∧
        (a ∈ W.active k → b ∉ W.active k → M.dst l = Function.Embedding.refl I))
      (fun k x hx => ?_) (fun k l hR => ?_)
    · -- coverage by the kept pieces
      have hxa := hB x hx.1 a
      have hxb := hB x hx.1 b
      by_cases ha : a ∈ W.active k
      · by_cases hb : b ∈ W.active k
        · obtain ⟨l, hl⟩ := hall (Φ x) hxa hxb
          exact ⟨l, ⟨fun h => absurd ha h, fun _ h => absurd hb h⟩, hl⟩
        · have hD : Φ x b ∈ D := by
            rw [W.apply_of_not_mem_active hx hb]
            exact Finset.mem_image.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩, rfl⟩
          obtain ⟨l, hl, hy⟩ := hid (Φ x) hD hxa hxb
          exact ⟨l, ⟨fun h => absurd ha h, fun _ _ => hl⟩, hy⟩
      · have hCx : Φ x a ∈ C := by
          rw [W.apply_of_not_mem_active hx ha]
          exact Finset.mem_image.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩, rfl⟩
        obtain ⟨l, hl, hy⟩ := hswap (Φ x) hCx hxa hxb
        exact ⟨l, ⟨fun _ => hl, fun h => absurd h ha⟩, hy⟩
    · -- the new active set is `T_{a,b}` of the old one
      refine ⟨W.active k, hW k, ?_⟩
      by_cases ha : a ∈ W.active k
      · rw [transferSet_of_mem ha]
        by_cases hb : b ∈ W.active k
        · rcases hdst l with h | h
          · rw [h, Finset.map_refl]
          · rw [h, map_swap_of_mem_of_mem ha hb]
        · rw [hR.2 ha hb, Finset.map_refl]
      · rw [hR.1 ha, map_swap_eq_transferSet ha]
  · -- the error on `a`
    have hv' := hvρ _ (abs_le.1 (hB x hx b))
    exact (abs_transferMap_sub_le hab hρ.le hsep (Φ x) hv'.2).trans hρη

end MiscMath.Analysis.SignedPermutationFolds
