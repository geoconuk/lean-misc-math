/-
Copyright (c) 2026 George A. Constantinides. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George A. Constantinides (selection, specification), Claude (formalisation, proof)
-/
module

public import MiscMath.Analysis.SignedPermutationFolds.Structure
public import MiscMath.Analysis.SignedPermutationFolds.Transfer
public import MiscMath.Analysis.SignedPermutationFolds.Extract

/-!
# Assembly of the main theorem

Support module of `MiscMath/Analysis/SignedPermutationFolds.lean`. It assembles the main
theorem from the cone approximation (`Cone`), the pre-transfer list (`Values`, `Structure`),
the transfers and the sweep (`Transfer`, `Sweep`) and extraction (`Extract`), as in the
source's conclusion of the proof.

Error budget for `d ≠ 0` (quantifiers in this order): the cone approximation to within
`ε/4` fixes `L` and the centres; then `M > 4L/ε` periods give a values error `L/M < ε/4`;
then the transfer tolerance `η = (ε/4)/(#pairs + 1)` gives a sweep error `#pairs · η < ε/4`.
Total `≤ 3ε/4 < ε`.
-/

@[expose] public section

namespace MiscMath.Analysis.SignedPermutationFolds

open Set

variable {d : ℕ}

/-- **Iterated transfer.** Apply the transfer lemma along a list of pairs. Entries that
are never the second component of a pair move by at most `η` per pair. -/
theorem IsFoldListWith.transfer_list {I : Type} [Finite I] [DecidableEq I] {s : ℝ}
    {Q : Finset I → Prop} {Φ : Vec d → I → ℝ} (hΦ : IsFoldListWith s Q Φ)
    (pairs : List (I × I)) (hpairs : ∀ p ∈ pairs, p.1 ≠ p.2) {η : ℝ} (hη : 0 < η) :
    ∃ Φ' : Vec d → I → ℝ, IsFoldListWith s (fun S' => ∃ S, Q S ∧ S' = sweepSet pairs S) Φ' ∧
      ∀ x ∈ cube d, ∀ i, (∀ p ∈ pairs, p.2 ≠ i) → |Φ' x i - Φ x i| ≤ pairs.length * η := by
  induction pairs generalizing Q Φ with
  | nil => exact ⟨Φ, hΦ.mono fun S hS => ⟨S, hS, rfl⟩, fun x _ i _ => by simp⟩
  | cons p ps ih =>
    obtain ⟨Φ₁, hΦ₁, herr₁, hunch₁⟩ := hΦ.transfer (hpairs p List.mem_cons_self) hη
    obtain ⟨Φ', hΦ', herr'⟩ := ih hΦ₁ fun q hq => hpairs q (List.mem_cons_of_mem _ hq)
    refine ⟨Φ', hΦ'.mono ?_, fun x hx i hi => ?_⟩
    · rintro S' ⟨S₁, ⟨S, hS, rfl⟩, rfl⟩
      exact ⟨S, hS, rfl⟩
    · have h1 := herr' x hx i fun q hq => hi q (List.mem_cons_of_mem _ hq)
      have h2 : |Φ₁ x i - Φ x i| ≤ η := by
        by_cases hia : i = p.1
        · subst hia; exact herr₁ x hx
        · rw [hunch₁ x hx i hia fun h => hi p List.mem_cons_self h.symm, sub_self, abs_zero]
          exact hη.le
      calc |Φ' x i - Φ x i| ≤ |Φ' x i - Φ₁ x i| + |Φ₁ x i - Φ x i| := abs_sub_le _ _ _
        _ ≤ ps.length * η + η := add_le_add h1 h2
        _ = (p :: ps).length * η := by simp only [List.length_cons]; push_cast; ring

/-- The case `d = 0`: `Vec 0` is a single point, so any map is exact; take `s = 1`. -/
theorem exists_foldClass_uniformlyWithin_zero (f : Vec 0 → Vec 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ s > 0, ∃ F ∈ foldClass s, UniformlyWithin F f ε :=
  ⟨1, one_pos, id, id_mem_foldClass_one, 0, hε, fun x _ => by simp⟩

/-- The case `d ≠ 0`: cone approximation, pre-transfer list, sweep, extraction. -/
theorem exists_foldClass_uniformlyWithin_of_neZero [NeZero d] (f : Vec d → Vec d)
    (hf : ContinuousOn f (cube d)) (ε : ℝ) (hε : 0 < ε) :
    ∃ s > 0, ∃ F ∈ foldClass s, UniformlyWithin F f ε := by
  classical
  -- 1. cone approximation within `ε/4`
  obtain ⟨L, hL, N, hN, z, hz⟩ := exists_coneMax_approx f hf (η := ε / 4) (by positivity)
  -- 2. staircase periods: `L/M < ε/4`
  obtain ⟨M, hM⟩ := exists_nat_gt (4 * L / ε)
  have hMreal : (0 : ℝ) < M := lt_trans (by positivity) hM
  have hMpos : 0 < M := by exact_mod_cast hMreal
  have hLM : L / M < ε / 4 := by
    rw [div_lt_iff₀ hMreal]
    rw [div_lt_iff₀ hε] at hM
    linarith
  -- 3. the pre-transfer list, a fold list with gain `s = d N L`
  let P : ConeData d N := ⟨z, fun i n => f (z n) i, L, M⟩
  have hs : 0 < P.gain :=
    mul_pos (by exact_mod_cast Nat.mul_pos (NeZero.pos d) (NeZero.pos N)) hL
  have h0 := (P.isFoldListWith_preTransfer hL hMpos).and_card
  -- 4. the sweep: every designated slot against every auxiliary entry
  set Dset : Finset (Idx d N) := Finset.univ.map (desigSlot d N) with hDset
  set pairs := sweepPairs Dset.toList (Finset.univ \ Dset).toList with hpairs_def
  have hpairs : ∀ p ∈ pairs, p.1 ≠ p.2 := by
    intro p hp h
    obtain ⟨h1, h2⟩ := mem_sweepPairs.1 hp
    rw [Finset.mem_toList] at h1 h2
    exact (Finset.mem_sdiff.1 h2).2 (h ▸ h1)
  set η : ℝ := ε / 4 / (pairs.length + 1) with hη_def
  have hη : 0 < η := by positivity
  have hpη : (pairs.length : ℝ) * η < ε / 4 := by
    have : ((pairs.length : ℝ) + 1) * η = ε / 4 := by
      rw [hη_def]; field_simp
    linarith
  obtain ⟨Φ', hΦ', herr⟩ := h0.transfer_list pairs hpairs hη
  have hfin : IsFoldListWith P.gain (fun S => S = Dset) Φ' := by
    refine hΦ'.mono ?_
    rintro S' ⟨S, ⟨-, hS⟩, rfl⟩
    refine sweepSet_sweepPairs (fun a => Finset.mem_toList) (fun b => ?_) ?_
    · simp
    · rw [hS, hDset, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  -- 5. extraction and the error budget
  refine ⟨P.gain, hs, _, mem_foldClass_of_isFoldListWith (desigSlot d N) hfin, 3 * ε / 4,
    by linarith, fun x hx => ?_⟩
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  have hDi : desigSlot d N i ∈ Dset := Finset.mem_map_of_mem _ (Finset.mem_univ i)
  have h1 := herr x hx (desigSlot d N i) fun p hp h => by
    obtain ⟨-, h2⟩ := mem_sweepPairs.1 hp
    rw [Finset.mem_toList, Finset.mem_sdiff] at h2
    exact h2.2 (h ▸ hDi)
  have h2 := P.abs_preTransfer_desigSlot_sub_le hL hMpos x i
  have h3 := hz x hx i
  have htri : |Φ' x (desigSlot d N i) - f x i| ≤
      |Φ' x (desigSlot d N i) - P.preTransfer x (desigSlot d N i)| +
        |P.preTransfer x (desigSlot d N i) - coneMax L z (fun n => f (z n) i) x| +
          |coneMax L z (fun n => f (z n) i) x - f x i| := by
    have := abs_sub_le (Φ' x (desigSlot d N i)) (P.preTransfer x (desigSlot d N i)) (f x i)
    have := abs_sub_le (P.preTransfer x (desigSlot d N i))
      (coneMax L z (fun n => f (z n) i) x) (f x i)
    linarith
  have h2' : |P.preTransfer x (desigSlot d N i) - coneMax L z (fun n => f (z n) i) x| ≤ L / M :=
    h2
  linarith

/-! ## Main theorem: signed permutations with a free gain are universal -/

/-- **Main theorem.** For every continuous `f : K → ℝ^d` and `ε > 0` there are a gain
`s > 0` and a signed-permutation fold `F ∈ 𝓕_s` with `‖F - f‖_{∞,K} < ε`. The gain
may depend on `f` and `ε`, but is the same for every input. -/
theorem exists_foldClass_uniformlyWithin (f : Vec d → Vec d) (hf : ContinuousOn f (cube d))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ s > 0, ∃ F ∈ foldClass s, UniformlyWithin F f ε := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact exists_foldClass_uniformlyWithin_zero f ε hε
  · have : NeZero d := ⟨hd.ne'⟩
    exact exists_foldClass_uniformlyWithin_of_neZero f hf ε hε

/-- The main theorem as a universality statement. -/
theorem isUniversal_foldClass :
    IsUniversal (⋃ s > 0, foldClass (d := d) s) := by
  intro f hf ε hε
  obtain ⟨s, hs, F, hF, hFf⟩ := exists_foldClass_uniformlyWithin f hf ε hε
  exact ⟨F, mem_iUnion₂.2 ⟨s, hs, hF⟩, hFf⟩

/-- General matrices: continuous piecewise-affine maps are universal. This is
classical; here it follows from the main theorem because folds are a special case. -/
theorem isUniversal_pwaClass : IsUniversal (pwaClass (d := d) univ) :=
  isUniversal_foldClass.mono (iUnion₂_subset fun s _ => foldClass_subset_pwaClass s)

end MiscMath.Analysis.SignedPermutationFolds
