/-
Copyright (c) 2026 George A. Constantinides. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George A. Constantinides (selection, specification), Claude (formalisation, proof)
-/
module

public import MiscMath.Analysis.SignedPermutationFolds.OneDim
public import MiscMath.Analysis.SignedPermutationFolds.Cone
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# The pre-transfer list as explicit functions

Support module of `MiscMath/Analysis/SignedPermutationFolds.lean`: the values of the source's
pre-transfer list.

Values are separated from structure: here the pre-transfer list is an explicit function and
its designated entries are estimated against the cone approximant by plain analysis.
`Structure.lean` shows separately that the same function is a fold list.

**Index type.** `Idx d N = (Fin d × Fin N) × Fin d`, entry `((i, n), j)` = (output `i`,
centre `n`, coordinate `j`). The block `(i, n)` is grouped first so that the copies combinator
produces this type directly.

**Stages** (`P : ConeData d N`, gain `s = m L` with `m = d N`, period `H = s / M`):

1. `copies`: entry `((i, n), j)` is staircase copy number `finProdFinEquiv (i, n)` of
   `s x_j`, within `H/m = L/M` of `L x_j`;
2. `absStage`: `|copy - L z_n j|`, close to `L |x_j - z_n j|`;
3. `coordMax`: sort each block `((i, n), ·)`; its last entry is the max over `j`;
4. `negStage`: `w i n - ·`;
5. `preTransfer`: sort each block `((i, ·), j)`; entry `((i, top), top)` is the max over `n`.

Stages 4 and 5 differ harmlessly from the source, which applies them only to the entries with
`j = top d`: here `negStage` acts on every entry and `preTransfer` sorts every block `((i, ·), j)`.
The designated entries carry the same double maximum either way.

**Designated slots.** `desigSlot d N i = ((i, top N), top d)`, where `top n = n - 1`.
-/

@[expose] public section

namespace MiscMath.Analysis.SignedPermutationFolds

open Set

/-- Sort every block. `e : β × Fin n ≃ I` exhibits `I` as blocks indexed by `β`, each of
length `n`; within each block the entries are rearranged increasingly (`Tuple.sort`). -/
noncomputable def sortBlocks {β I : Type} {n : ℕ} (e : β × Fin n ≃ I) (y : I → ℝ) : I → ℝ :=
  fun i => y (e ((e.symm i).1, Tuple.sort (fun k => y (e ((e.symm i).1, k))) (e.symm i).2))

/-- The last entry of a sorted block is the block maximum. -/
theorem sortBlocks_apply_top {β I : Type} {n : ℕ} [NeZero n] (e : β × Fin n ≃ I)
    (y : I → ℝ) (b : β) :
    sortBlocks e y (e (b, (⊤ : Fin n))) =
      Finset.univ.sup' Finset.univ_nonempty fun k => y (e (b, k)) := by
  set f : Fin n → ℝ := fun k => y (e (b, k))
  have h1 : sortBlocks e y (e (b, (⊤ : Fin n))) = f (Tuple.sort f (⊤ : Fin n)) := by
    simp [sortBlocks, f]
  rw [h1]
  refine le_antisymm (Finset.le_sup' f (Finset.mem_univ _)) (Finset.sup'_le _ _ fun k _ => ?_)
  have hk : (Tuple.sort f).symm k ≤ ⊤ := le_top
  simpa using Tuple.monotone_sort f hk

/-- Index type of the auxiliary list: `((i, n), j)` = (output, centre, coordinate). -/
abbrev Idx (d N : ℕ) := (Fin d × Fin N) × Fin d

/-- Blocks for the maximum over centres: block `(i, j)`, position `n`. -/
def centreBlocks (d N : ℕ) : (Fin d × Fin d) × Fin N ≃ Idx d N where
  toFun p := ((p.1.1, p.2), p.1.2)
  invFun p := ((p.1.1, p.2), p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Data of the pre-transfer construction: centres `z`, target values `w i n` (in the end
`f (z n) i`), cone slope `L`, number `M` of staircase periods on `[0, 1]`. -/
structure ConeData (d N : ℕ) where
  z : Fin N → Vec d
  w : Fin d → Fin N → ℝ
  L : ℝ
  M : ℕ

namespace ConeData

variable {d N : ℕ} (P : ConeData d N)

/-- The gain `s = m L`, with `m = d N` copies of each coordinate. -/
def gain : ℝ := ((d * N : ℕ) : ℝ) * P.L

/-- Stage 1: entry `((i, n), j)` is staircase copy `finProdFinEquiv (i, n)` of `s x_j`. -/
noncomputable def copies (x : Vec d) : Idx d N → ℝ :=
  fun p => stair (P.gain / P.M) (d * N) (finProdFinEquiv p.1) (P.gain * x p.2)

/-- Stage 2: `|copy - L z_n j|`. -/
noncomputable def absStage (x : Vec d) : Idx d N → ℝ :=
  fun p => |P.copies x p - P.L * P.z p.1.2 p.2|

/-- Stage 3: sort each block `((i, n), ·)` (maximum over coordinates at the top). -/
noncomputable def coordMax (x : Vec d) : Idx d N → ℝ :=
  sortBlocks (Equiv.refl _) (P.absStage x)

/-- Stage 4: `w i n - ·`. -/
noncomputable def negStage (x : Vec d) : Idx d N → ℝ :=
  fun p => P.w p.1.1 p.1.2 - P.coordMax x p

/-- Stage 5, the pre-transfer list: sort each block `((i, ·), j)` (maximum over centres at
the top). -/
noncomputable def preTransfer (x : Vec d) : Idx d N → ℝ :=
  sortBlocks (centreBlocks d N) (P.negStage x)

end ConeData

/-- The designated slot of output `i`: `((i, top N), top d)`. -/
def desigSlot (d N : ℕ) [NeZero d] [NeZero N] : Fin d ↪ Idx d N :=
  ⟨fun i => ((i, (⊤ : Fin N)), (⊤ : Fin d)), fun i i' h => by
    simpa using congrArg (fun p : Idx d N => p.1.1) h⟩

/-- The designated entry is the double maximum `max_n (w i n - max_j |copy - L z_n j|)`. -/
theorem ConeData.preTransfer_desigSlot {d N : ℕ} [NeZero d] [NeZero N] (P : ConeData d N)
    (x : Vec d) (i : Fin d) :
    P.preTransfer x (desigSlot d N i) =
      Finset.univ.sup' Finset.univ_nonempty fun n => P.w i n -
        Finset.univ.sup' Finset.univ_nonempty fun j =>
          |P.copies x ((i, n), j) - P.L * P.z n j| := by
  have h := sortBlocks_apply_top (centreBlocks d N) (P.negStage x) (i, (⊤ : Fin d))
  simp only [centreBlocks, Equiv.coe_fn_mk] at h
  simp only [ConeData.preTransfer, desigSlot, centreBlocks]
  rw [show (((i, (⊤ : Fin N)), (⊤ : Fin d)) : Idx d N) =
      centreBlocks d N ((i, (⊤ : Fin d)), (⊤ : Fin N)) from rfl] at *
  simp only [centreBlocks] at h ⊢
  convert h using 3 with n
  have h' := sortBlocks_apply_top (Equiv.refl (Idx d N)) (P.absStage x) (i, n)
  simp only [ConeData.negStage, ConeData.coordMax]
  rw [show (((i, n), (⊤ : Fin d)) : Idx d N) =
      (Equiv.refl (Idx d N)) ((i, n), (⊤ : Fin d)) from rfl, h']
  rfl

/-- `sup'` is 1-Lipschitz for the sup distance. -/
private theorem abs_sup'_sub_sup'_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (f g : ι → ℝ) {c : ℝ} (h : ∀ k ∈ s, |f k - g k| ≤ c) :
    |s.sup' hs f - s.sup' hs g| ≤ c := by
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add]
    refine Finset.sup'_le _ _ fun k hk => ?_
    have := (abs_sub_le_iff.1 (h k hk)).1
    have := Finset.le_sup' g hk
    linarith
  · rw [sub_le_iff_le_add]
    refine Finset.sup'_le _ _ fun k hk => ?_
    have := (abs_sub_le_iff.1 (h k hk)).2
    have := Finset.le_sup' f hk
    linarith

/-- `L ‖v‖ = max_j L |v_j|` for `L ≥ 0` (sup norm). -/
private theorem mul_norm_eq_sup' {d : ℕ} [NeZero d] {L : ℝ} (hL : 0 ≤ L) (v : Vec d) :
    L * ‖v‖ = Finset.univ.sup' Finset.univ_nonempty fun j => L * |v j| := by
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun j _ => ?_)
  · rcases hL.lt_or_eq with hL | hL
    · rw [← le_div_iff₀' hL]
      refine (pi_norm_le_iff_of_nonneg (by
        exact div_nonneg ((mul_nonneg hL.le (abs_nonneg _)).trans
          (Finset.le_sup' (fun j => L * |v j|)
            (Finset.mem_univ ⟨0, Nat.pos_of_neZero d⟩))) hL.le)).2
        fun j => ?_
      rw [le_div_iff₀' hL, Real.norm_eq_abs]
      exact Finset.le_sup' (fun j => L * |v j|) (Finset.mem_univ j)
    · subst hL
      simp
  · exact mul_le_mul_of_nonneg_left (by simpa using norm_le_pi_norm v j) hL

/-- **Values estimate.** On `cube d` the designated entry is within `L/M` of the cone
approximant. Proof: `preTransfer_desigSlot`, then `|copy - L x_j| ≤ L/M`
(`abs_stair_sub_le` with `H = s/M`, `H/m = L/M`, needs `d N ≠ 0`), so each inner max is
within `L/M` of `max_j L |x_j - z_n j| = L ‖x - z n‖` (`pi_norm_le_iff_of_nonneg`,
`norm_le_pi_norm`, `L > 0`), and `sup'` is 1-Lipschitz for the sup distance. -/
theorem ConeData.abs_preTransfer_desigSlot_sub_le {d N : ℕ} [NeZero d] [NeZero N]
    (P : ConeData d N) (hL : 0 < P.L) (hM : 0 < P.M) (x : Vec d)
    (i : Fin d) :
    |P.preTransfer x (desigSlot d N i) - coneMax P.L P.z (P.w i) x| ≤ P.L / P.M := by
  rw [P.preTransfer_desigSlot, coneMax]
  refine abs_sup'_sub_sup'_le _ _ _ fun n _ => ?_
  rw [sub_sub_sub_cancel_left, abs_sub_comm, mul_norm_eq_sup' hL.le]
  refine abs_sup'_sub_sup'_le _ _ _ fun j _ => ?_
  have hm : 0 < d * N := Nat.mul_pos (Nat.pos_of_neZero d) (Nat.pos_of_neZero N)
  have hm' : (0 : ℝ) < ((d * N : ℕ) : ℝ) := by exact_mod_cast hm
  have hM' : (0 : ℝ) < (P.M : ℝ) := by exact_mod_cast hM
  have hH : 0 < P.gain / P.M := div_pos (mul_pos hm' hL) hM'
  have hs := abs_stair_sub_le hH hm (finProdFinEquiv (i, n)) (P.gain * x j)
  have e1 : P.gain * x j / ((d * N : ℕ) : ℝ) = P.L * x j := by
    simp only [ConeData.gain]; field_simp
  have e2 : P.gain / P.M / ((d * N : ℕ) : ℝ) = P.L / P.M := by
    simp only [ConeData.gain]; field_simp
  rw [e1, e2] at hs
  have hc : P.copies x ((i, n), j) =
      stair (P.gain / P.M) (d * N) (finProdFinEquiv (i, n)) (P.gain * x j) := rfl
  rw [hc, Pi.sub_apply, ← abs_of_pos hL, ← abs_mul, abs_of_pos hL, mul_sub]
  exact (abs_abs_sub_abs_le_abs_sub _ _).trans (by
    rw [show stair (P.gain / P.M) (d * N) (finProdFinEquiv (i, n)) (P.gain * x j) - P.L * P.z n j -
      (P.L * x j - P.L * P.z n j) =
      stair (P.gain / P.M) (d * N) (finProdFinEquiv (i, n)) (P.gain * x j) - P.L * x j by ring]
    exact hs)

end MiscMath.Analysis.SignedPermutationFolds
