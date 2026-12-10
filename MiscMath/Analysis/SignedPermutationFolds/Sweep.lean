/-
Copyright (c) 2026 George A. Constantinides. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George A. Constantinides (selection, specification), Claude (formalisation, proof)
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Basic
public import Mathlib.Tactic.Common

/-!
# Active-set combinatorics of the sweep

Support module of `MiscMath/Analysis/SignedPermutationFolds.lean`: the source's Sweep lemma.

Pure `Finset` combinatorics; no geometry. The transfer step for a designated entry `a` and an
auxiliary entry `b` acts on active sets by

`T_{a,b}(S) = S` if `a ∈ S` or `b ∉ S`, and `T_{a,b}(S) = S - b + a` otherwise

(`transferSet`). The sweep applies `T_{a,b}` for every designated `a` (outer loop) and every
auxiliary `b` (inner loop), in list order (`sweepPairs`, `sweepSet`). If every active set has
`card = #designated`, the sweep ends at exactly the designated set (`sweepSet_sweepPairs`).
-/

@[expose] public section

namespace MiscMath.Analysis.SignedPermutationFolds

variable {I : Type} [DecidableEq I]

/-- The active-set map `T_{a,b}`: `b` hands its activity to `a` if `a` is inactive and `b`
is active; otherwise nothing changes. -/
def transferSet (a b : I) (S : Finset I) : Finset I :=
  if a ∉ S ∧ b ∈ S then insert a (S.erase b) else S

/-- The activity predicate after one transfer: `T_{a,b} Q S' := ∃ S, Q S ∧ S' = T_{a,b} S`. -/
def transferPred (a b : I) (Q : Finset I → Prop) : Finset I → Prop :=
  fun S' => ∃ S, Q S ∧ S' = transferSet a b S

/-- Apply `T_{a,b}` for the pairs `(a, b)` in list order. -/
def sweepSet (pairs : List (I × I)) (S : Finset I) : Finset I :=
  pairs.foldl (fun S p => transferSet p.1 p.2 S) S

/-- The sweep order: for each designated `a` in turn, every auxiliary `b` in turn. -/
def sweepPairs (desig aux : List I) : List (I × I) :=
  desig.flatMap fun a => aux.map fun b => (a, b)

omit [DecidableEq I] in
theorem mem_sweepPairs {desig aux : List I} {p : I × I} :
    p ∈ sweepPairs desig aux ↔ p.1 ∈ desig ∧ p.2 ∈ aux := by
  obtain ⟨a, b⟩ := p
  simp [sweepPairs]

theorem sweepSet_nil (S : Finset I) : sweepSet [] S = S := rfl

theorem sweepSet_cons (p : I × I) (ps : List (I × I)) (S : Finset I) :
    sweepSet (p :: ps) S = sweepSet ps (transferSet p.1 p.2 S) := rfl

theorem transferSet_of_mem {a b : I} {S : Finset I} (ha : a ∈ S) : transferSet a b S = S := by
  simp [transferSet, ha]

theorem transferSet_of_not_mem {a b : I} {S : Finset I} (hb : b ∉ S) :
    transferSet a b S = S := by
  simp [transferSet, hb]

theorem card_transferSet (a b : I) (S : Finset I) : (transferSet a b S).card = S.card := by
  unfold transferSet
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (fun ha => h.1 (Finset.mem_of_mem_erase ha)),
      Finset.card_erase_of_mem h.2]
    have : 0 < S.card := Finset.card_pos.2 ⟨b, h.2⟩
    omega
  · rfl

/-- If `a` is inactive, swapping `a` and `b` acts on `S` as `T_{a,b}`. -/
theorem map_swap_eq_transferSet {a b : I} {S : Finset I} (ha : a ∉ S) :
    S.map (Equiv.swap a b).toEmbedding = transferSet a b S := by
  ext x
  simp only [Finset.mem_map_equiv, Equiv.symm_swap, transferSet]
  by_cases hb : b ∈ S
  · rw [ite_eq_left ⟨ha, hb⟩]
    rcases eq_or_ne x a with rfl | hxa
    · simp [Equiv.swap_apply_left, hb]
    rcases eq_or_ne x b with rfl | hxb
    · simp [Equiv.swap_apply_right, ha, hxa]
    · simp [Equiv.swap_apply_of_ne_of_ne hxa hxb, hxa, hxb]
  · rw [ite_eq_right (fun h => hb h.2)]
    rcases eq_or_ne x a with rfl | hxa
    · simp [Equiv.swap_apply_left, hb, ha]
    rcases eq_or_ne x b with rfl | hxb
    · simp [Equiv.swap_apply_right, ha, hb]
    · simp [Equiv.swap_apply_of_ne_of_ne hxa hxb]

/-- If `a` and `b` are both active, swapping them does not change `S`. -/
theorem map_swap_of_mem_of_mem {a b : I} {S : Finset I} (ha : a ∈ S) (hb : b ∈ S) :
    S.map (Equiv.swap a b).toEmbedding = S := by
  ext x
  simp only [Finset.mem_map_equiv, Equiv.symm_swap]
  rcases eq_or_ne x a with rfl | hxa
  · simp [Equiv.swap_apply_left, ha, hb]
  rcases eq_or_ne x b with rfl | hxb
  · simp [Equiv.swap_apply_right, ha, hb]
  · simp [Equiv.swap_apply_of_ne_of_ne hxa hxb]


/-- `T_{a,b}` keeps every member other than `b`. -/
theorem mem_transferSet_of_mem {a b x : I} {S : Finset I} (hx : x ∈ S) (hxb : x ≠ b) :
    x ∈ transferSet a b S := by
  unfold transferSet
  split_ifs with h
  · exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hxb, hx⟩)
  · exact hx

/-- After `T_{a,b}`, `a` is active if `a` or `b` was. -/
theorem mem_transferSet_self {a b : I} {S : Finset I} (h : a ∈ S ∨ b ∈ S) :
    a ∈ transferSet a b S := by
  unfold transferSet
  split_ifs with h'
  · exact Finset.mem_insert_self _ _
  · by_contra ha
    exact h' ⟨ha, h.resolve_left ha⟩

theorem sweepSet_append (l₁ l₂ : List (I × I)) (S : Finset I) :
    sweepSet (l₁ ++ l₂) S = sweepSet l₂ (sweepSet l₁ S) := by
  simp [sweepSet, List.foldl_append]

/-- Inner loop: sweeping a fixed `a` against `aux`. -/
theorem sweepSet_inner {Dset : Finset I} {a : I} (aux : List I) (haux : ∀ b ∈ aux, b ∉ Dset)
    (S : Finset I) (h : a ∈ S ∨ ∃ b ∈ aux, b ∈ S) :
    a ∈ sweepSet (aux.map fun b => (a, b)) S ∧
      (sweepSet (aux.map fun b => (a, b)) S).card = S.card ∧
      ∀ x ∈ Dset, x ∈ S → x ∈ sweepSet (aux.map fun b => (a, b)) S := by
  induction aux generalizing S with
  | nil => exact ⟨h.resolve_right (by simp), rfl, fun _ _ hx => hx⟩
  | cons b rest ih =>
    simp only [List.map_cons, sweepSet_cons]
    have hb : b ∉ Dset := haux b List.mem_cons_self
    have h₁ : a ∈ transferSet a b S ∨ ∃ b' ∈ rest, b' ∈ transferSet a b S := by
      by_cases ha : a ∈ S
      · exact Or.inl (by rw [transferSet_of_mem ha]; exact ha)
      by_cases hbS : b ∈ S
      · exact Or.inl (mem_transferSet_self (Or.inr hbS))
      · rw [transferSet_of_not_mem hbS]
        obtain ⟨b', hb', hb'S⟩ := h.resolve_left ha
        rcases List.mem_cons.1 hb' with rfl | hb'
        · exact absurd hb'S hbS
        · exact Or.inr ⟨b', hb', hb'S⟩
    obtain ⟨h1, h2, h3⟩ := ih (fun b' hb' => haux b' (List.mem_cons_of_mem _ hb')) _ h₁
    refine ⟨h1, by rw [h2, card_transferSet], fun x hx hxS => h3 x hx ?_⟩
    exact mem_transferSet_of_mem hxS fun hxb => hb (hxb ▸ hx)

/-- Outer loop over the designated entries. -/
theorem sweepSet_outer {Dset : Finset I} (desig aux : List I) (hdesig : ∀ a ∈ desig, a ∈ Dset)
    (haux : ∀ b, b ∈ aux ↔ b ∉ Dset) (S : Finset I) (hS : S.card = Dset.card) :
    (sweepSet (sweepPairs desig aux) S).card = S.card ∧
      (∀ a ∈ desig, a ∈ sweepSet (sweepPairs desig aux) S) ∧
      ∀ x ∈ Dset, x ∈ S → x ∈ sweepSet (sweepPairs desig aux) S := by
  induction desig generalizing S with
  | nil => exact ⟨rfl, by simp, fun _ _ hx => hx⟩
  | cons a rest ih =>
    have hsplit :
        sweepPairs (a :: rest) aux = (aux.map fun b => (a, b)) ++ sweepPairs rest aux := by
      simp [sweepPairs]
    rw [hsplit, sweepSet_append]
    have haD : a ∈ Dset := hdesig a List.mem_cons_self
    have hstart : a ∈ S ∨ ∃ b ∈ aux, b ∈ S := by
      by_cases ha : a ∈ S
      · exact Or.inl ha
      · right
        by_contra hno
        push Not at hno
        have hsub : S ⊆ Dset.erase a := fun x hx =>
          Finset.mem_erase.2 ⟨fun hxa => ha (hxa ▸ hx), by
            by_contra hxD; exact hno x ((haux x).2 hxD) hx⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem haD] at this
        have : 0 < Dset.card := Finset.card_pos.2 ⟨a, haD⟩
        omega
    obtain ⟨i1, i2, i3⟩ := sweepSet_inner aux (fun b hb => (haux b).1 hb) S hstart
    obtain ⟨o1, o2, o3⟩ := ih (fun a' ha' => hdesig a' (List.mem_cons_of_mem _ ha'))
      _ (by rw [i2, hS])
    refine ⟨by rw [o1, i2], fun a' ha' => ?_, fun x hx hxS => o3 x hx (i3 x hx hxS)⟩
    rcases List.mem_cons.1 ha' with rfl | ha'
    · exact o3 _ haD i1
    · exact o2 a' ha'

/-- **Sweep lemma.** If `desig` enumerates `Dset`, `aux` enumerates its complement, and
`S.card = Dset.card`, then sweeping ends at `Dset`. Proof: outer induction over `desig`
with invariant "card preserved, designated members kept" (`T` only erases auxiliaries);
inner induction over `aux` with invariant `a ∈ S ∨ ∃ b ∈ rest, b ∈ S`, which holds
initially because `a ∉ S` and `S.card = Dset.card` force `S ⊄ Dset`. -/
theorem sweepSet_sweepPairs {Dset : Finset I} {desig aux : List I}
    (hdesig : ∀ a, a ∈ desig ↔ a ∈ Dset) (haux : ∀ b, b ∈ aux ↔ b ∉ Dset)
    {S : Finset I} (hS : S.card = Dset.card) :
    sweepSet (sweepPairs desig aux) S = Dset := by
  obtain ⟨h1, h2, -⟩ := sweepSet_outer desig aux (fun a ha => (hdesig a).1 ha) haux S hS
  symm
  exact Finset.eq_of_subset_of_card_le (fun a ha => h2 a ((hdesig a).2 ha)) (by rw [h1, hS])

end MiscMath.Analysis.SignedPermutationFolds
