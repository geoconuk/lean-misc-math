/-
Copyright (c) 2026 George A. Constantinides. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George A. Constantinides (selection, specification), Claude (formalisation, proof)
-/
module

public import MiscMath.Analysis.SignedPermutationFolds.Basic

/-!
# One-dimensional fold functions

Support module of `MiscMath/Analysis/SignedPermutationFolds.lean`: the source's
one-dimensional folds and copy families, and the functions its Transfer lemma uses.

1-D piecewise-affine functions are encoded as finite families of closed intervals
`[lo p, hi p]` covering a set `U`, with an affine formula valid on the **whole** of each
interval (intervals may stick out of `U`; no ordering of breakpoints is required).

* `IsFold1 g U`: on each interval `g t = σ t + κ`, `σ = ±1` (absolute values, translations,
  negations, the fold `v` of the transfer step).
* `IsCopies1 g U` for a family `g : J → ℝ → ℝ`: on each interval exactly one copy moves
  with slope `±1` and all others are constant (the staircase copies).

Functions of the transfer step, for a finite set of centres `C` and a
radius `ρ` such that `C` is `RhoSep` (distinct centres more than `2ρ` apart):

* `bumpU C ρ t = t - 2 ∑_{c ∈ C} min ρ (max 0 (t - c + ρ))` (auxiliary);
* `capDist C ρ t = ρ - ∑_{c ∈ C} max 0 (ρ - |t - c|)`, which is `min ρ (dist t C)` for
  separated nonempty `C`, and `ρ` for `C = ∅`;
* `bumpPsi = bumpU - capDist`, the source's `ψ`, constant on each `[c - ρ, c + ρ]`.
-/

@[expose] public section

namespace MiscMath.Analysis.SignedPermutationFolds

open Set

/-- `g` is a 1-D fold on `U`: finitely many closed intervals cover `U`, and on each whole
interval `g t = σ * t + κ` with `σ = ±1`. -/
def IsFold1 (g : ℝ → ℝ) (U : Set ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (lo hi σ κ : ι → ℝ),
    (∀ p, σ p = 1 ∨ σ p = -1) ∧ U ⊆ ⋃ p, Icc (lo p) (hi p) ∧
      ∀ p, ∀ t ∈ Icc (lo p) (hi p), g t = σ p * t + κ p

/-- `g : J → ℝ → ℝ` is a family of 1-D copies on `U`: finitely many closed intervals cover
`U`, and on each whole interval exactly one copy `q p` moves (`g (q p) t = σ t + κ`,
`σ = ±1`) while every other copy is constant. -/
def IsCopies1 {J : Type} (g : J → ℝ → ℝ) (U : Set ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (lo hi : ι → ℝ) (q : ι → J) (σ : ι → ℝ) (κ : ι → J → ℝ),
    (∀ p, σ p = 1 ∨ σ p = -1) ∧ U ⊆ ⋃ p, Icc (lo p) (hi p) ∧
      ∀ p, ∀ t ∈ Icc (lo p) (hi p), g (q p) t = σ p * t + κ p (q p) ∧
        ∀ j, j ≠ q p → g j t = κ p j

/-! ### Simple folds -/

/-- `t ↦ |t - c|` is a 1-D fold on every bounded interval. -/
theorem isFold1_abs_sub (c lo hi : ℝ) : IsFold1 (fun t => |t - c|) (Icc lo hi) := by
  refine ⟨Bool, inferInstance, fun b => if b then c else min lo c,
    fun b => if b then max hi c else c, fun b => if b then 1 else -1,
    fun b => if b then -c else c, fun b => by cases b <;> simp, fun t ht => ?_, ?_⟩
  · rcases le_total t c with h | h
    · exact mem_iUnion.2 ⟨false, by simpa using ⟨Or.inl ht.1, h⟩⟩
    · exact mem_iUnion.2 ⟨true, by simpa using ⟨h, Or.inl ht.2⟩⟩
  · rintro (_ | _) t ⟨h1, h2⟩
    · simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
      rw [abs_of_nonpos (by linarith)]; ring
    · simp only [↓reduceIte] at h1 h2 ⊢
      rw [abs_of_nonneg (by linarith)]; ring

/-- `t ↦ c - t` is a 1-D fold on every bounded interval. -/
theorem isFold1_const_sub (c lo hi : ℝ) : IsFold1 (fun t => c - t) (Icc lo hi) :=
  ⟨Unit, inferInstance, fun _ => lo, fun _ => hi, fun _ => -1, fun _ => c,
    fun _ => Or.inr rfl, fun t ht => mem_iUnion.2 ⟨(), ht⟩, fun _ t _ => by ring⟩

/-! ### Staircase copies -/

/-- Staircase copy number `q` out of `m`, with period `H`: write `e = nH + r`, `r ∈ [0, H)`;
copy `q` advances with slope `1` while `r ∈ [qH/m, (q+1)H/m]` and is constant otherwise, so
on `[nH + pH/m, nH + (p+1)H/m]` exactly copy `p` moves. It stays within `H/m` of `e/m`. -/
noncomputable def stair (H : ℝ) (m q : ℕ) (e : ℝ) : ℝ :=
  ⌊e / H⌋ * (H / m) + min (H / m) (max 0 (e - ⌊e / H⌋ * H - q * (H / m)))

/-- Each staircase copy is within `H/m` of `e/m`. -/
theorem abs_stair_sub_le {H : ℝ} (hH : 0 < H) {m : ℕ} (hm : 0 < m) (q : ℕ) (e : ℝ) :
    |stair H m q e - e / m| ≤ H / m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set n : ℝ := (⌊e / H⌋ : ℝ)
  have hn1 : n * H ≤ e := (le_div_iff₀ hH).1 (Int.floor_le (e / H))
  have hn2 : e < n * H + H := by
    have := (div_lt_iff₀ hH).1 (Int.lt_floor_add_one (e / H))
    linarith
  set c := min (H / m) (max 0 (e - n * H - q * (H / m)))
  have hc0 : 0 ≤ c := le_min (by positivity) (le_max_left _ _)
  have hc1 : c ≤ H / m := min_le_left _ _
  have hst : stair H m q e - e / m = c - (e - n * H) / m := by
    simp only [stair, c, n]; ring
  have hr0 : 0 ≤ (e - n * H) / m := div_nonneg (by linarith) hm'.le
  have hr1 : (e - n * H) / m ≤ H / m := div_le_div_of_nonneg_right (by linarith) hm'.le
  rw [hst, abs_le]
  constructor <;> linarith

/-- On a period `[nH, (n+1)H]` (right endpoint included) the staircase copy `k < m` is
`nH/m + min (H/m) (max 0 (t - nH - kH/m))`. -/
private theorem stair_eq_of_mem {H : ℝ} (hH : 0 < H) {m : ℕ} (hm : 0 < m) {k : ℕ} (hk : k < m)
    (n : ℤ) {t : ℝ} (h1 : n * H ≤ t) (h2 : t ≤ n * H + H) :
    stair H m k t = n * (H / m) + min (H / m) (max 0 (t - n * H - k * (H / m))) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hδ : 0 < H / m := div_pos hH hm'
  have hmδ : (m : ℝ) * (H / m) = H := by field_simp
  have hk' : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rcases h2.lt_or_eq with h2 | h2
  · have hf : ⌊t / H⌋ = n := by
      rw [Int.floor_eq_iff]
      constructor
      · rw [le_div_iff₀ hH]; exact h1
      · rw [div_lt_iff₀ hH]; linarith
    simp only [stair, hf]
  · have hf : ⌊t / H⌋ = n + 1 := by
      rw [Int.floor_eq_iff, h2]
      have : (n * H + H) / H = n + 1 := by field_simp
      rw [this]; push_cast; constructor <;> linarith
    simp only [stair, hf]
    push_cast
    have e1 : t - (n + 1) * H - k * (H / m) = -(k * (H / m)) := by rw [h2]; ring
    have e2 : t - n * H - k * (H / m) = H - k * (H / m) := by rw [h2]; ring
    rw [e1, e2, max_eq_left (by nlinarith), min_eq_right hδ.le, max_eq_right (by nlinarith),
      min_eq_left (by nlinarith)]
    ring

/-- The `m` staircase copies (indexed through `e : J ≃ Fin m`) form an `IsCopies1` family on
every bounded interval. Pieces: `[nH + pH/m, nH + (p+1)H/m]` for `p : Fin m` and the finitely
many `n ∈ [⌊lo/H⌋, ⌊hi/H⌋]`; the moving copy is `e.symm p`, with slope `1`. Check the right
endpoint `(n+1)H` of the last subinterval separately (there `⌊t/H⌋ = n + 1`). -/
theorem isCopies1_stair {J : Type} {m : ℕ} (e : J ≃ Fin m) (hm : 0 < m) {H : ℝ} (hH : 0 < H)
    (lo hi : ℝ) : IsCopies1 (fun q t => stair H m (e q) t) (Icc lo hi) := by
  classical
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hδ : 0 < H / m := div_pos hH hm'
  have hmδ : (m : ℝ) * (H / m) = H := by field_simp
  let N := Finset.Icc ⌊lo / H⌋ ⌊hi / H⌋
  refine ⟨N × Fin m, inferInstance,
    fun x => (x.1 : ℤ) * H + ((x.2 : ℕ) : ℝ) * (H / m),
    fun x => (x.1 : ℤ) * H + ((x.2 : ℕ) + 1 : ℝ) * (H / m),
    fun x => e.symm x.2, fun _ => 1,
    fun x j => if e j = x.2 then (x.1 : ℤ) * (H / m) - (x.1 : ℤ) * H - ((x.2 : ℕ) : ℝ) * (H / m)
      else if e j < x.2 then (x.1 : ℤ) * (H / m) + H / m else (x.1 : ℤ) * (H / m),
    fun _ => Or.inl rfl, ?_, ?_⟩
  · intro t ht
    set n := ⌊t / H⌋ with hn
    have hnN : n ∈ N := Finset.mem_Icc.2
      ⟨Int.floor_mono (div_le_div_of_nonneg_right ht.1 hH.le),
        Int.floor_mono (div_le_div_of_nonneg_right ht.2 hH.le)⟩
    have hn1 : n * H ≤ t := (le_div_iff₀ hH).1 (Int.floor_le (t / H))
    have hn2 : t < n * H + H := by
      have := (div_lt_iff₀ hH).1 (Int.lt_floor_add_one (t / H))
      linarith
    set r := t - n * H with hr
    have hr0 : 0 ≤ r / (H / m) := div_nonneg (by linarith) hδ.le
    set p := ⌊r / (H / m)⌋₊ with hp
    have hpm : p < m := (Nat.floor_lt hr0).2 ((div_lt_iff₀ hδ).2 (by linarith))
    have hp1 : (p : ℝ) * (H / m) ≤ r := (le_div_iff₀ hδ).1 (Nat.floor_le hr0)
    have hp2 : r < ((p : ℝ) + 1) * (H / m) := (div_lt_iff₀ hδ).1 (Nat.lt_floor_add_one _)
    refine mem_iUnion.2 ⟨(⟨n, hnN⟩, ⟨p, hpm⟩), ?_, ?_⟩
    · simp only; linarith
    · simp only; linarith
  · rintro ⟨⟨n, hnN⟩, p⟩ t ⟨ht1, ht2⟩
    simp only at ht1 ht2 ⊢
    have hp : ((p : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast p.isLt
    have hpos : (0 : ℝ) ≤ (p : ℕ) := Nat.cast_nonneg _
    have key : ∀ k : Fin m, stair H m k t =
        n * (H / m) + min (H / m) (max 0 (t - n * H - ((k : ℕ) : ℝ) * (H / m))) := fun k =>
      stair_eq_of_mem hH hm k.isLt n (by nlinarith) (by nlinarith)
    refine ⟨?_, fun j hj => ?_⟩
    · rw [Equiv.apply_symm_apply, ite_eq_left rfl, key, max_eq_right (by linarith),
        min_eq_right (by nlinarith)]
      ring
    · have hj' : e j ≠ p := fun h => hj (by rw [← h, Equiv.symm_apply_apply])
      rw [ite_eq_right hj', key]
      by_cases hlt : e j < p
      · rw [ite_eq_left hlt]
        have : ((e j : ℕ) : ℝ) + 1 ≤ (p : ℕ) := by exact_mod_cast hlt
        rw [max_eq_right (by nlinarith), min_eq_left (by nlinarith)]
      · rw [ite_eq_right hlt]
        have hgt : p < e j := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hj')
        have : ((p : ℕ) : ℝ) + 1 ≤ (e j : ℕ) := by exact_mod_cast hgt
        rw [max_eq_left (by nlinarith), min_eq_right hδ.le, add_zero]

/-- Consecutive points of a finite set around `t`: if `Q` has points on both sides of `t`,
then `t ∈ [a, b]` for some `a, b ∈ Q` with no point of `Q` strictly between them. -/
private theorem exists_consec (Q : Finset ℝ) {t : ℝ} (h1 : ∃ r ∈ Q, r ≤ t)
    (h2 : ∃ r ∈ Q, t ≤ r) : ∃ a ∈ Q, ∃ b ∈ Q, a ≤ t ∧ t ≤ b ∧ ∀ s ∈ Q, s ≤ a ∨ b ≤ s := by
  classical
  obtain ⟨r1, hr1, hr1t⟩ := h1
  obtain ⟨r2, hr2, hr2t⟩ := h2
  have ne1 : (Q.filter (· ≤ t)).Nonempty := ⟨r1, Finset.mem_filter.2 ⟨hr1, hr1t⟩⟩
  have ne2 : (Q.filter (t ≤ ·)).Nonempty := ⟨r2, Finset.mem_filter.2 ⟨hr2, hr2t⟩⟩
  obtain ⟨ha, hat⟩ := Finset.mem_filter.1 (Finset.max'_mem _ ne1)
  obtain ⟨hb, htb⟩ := Finset.mem_filter.1 (Finset.min'_mem _ ne2)
  refine ⟨_, ha, _, hb, hat, htb, fun s hs => ?_⟩
  rcases le_total s t with h | h
  · exact Or.inl (Finset.le_max' _ s (Finset.mem_filter.2 ⟨hs, h⟩))
  · exact Or.inr (Finset.min'_le _ s (Finset.mem_filter.2 ⟨hs, h⟩))

/-! ### The one-dimensional functions of the transfer step -/

/-- The centres `C` are `ρ`-separated: distinct centres are more than `2ρ` apart, so the
intervals `[c - ρ, c + ρ]` are pairwise disjoint. -/
def RhoSep (C : Finset ℝ) (ρ : ℝ) : Prop :=
  ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → 2 * ρ < |c - c'|

theorem RhoSep.mono {C : Finset ℝ} {ρ ρ' : ℝ} (h : RhoSep C ρ) (h' : ρ' ≤ ρ) : RhoSep C ρ' :=
  fun c hc c' hc' hne => by linarith [h c hc c' hc' hne]

/-- Every finite set of centres is `ρ`-separated for some `ρ > 0`. -/
theorem exists_rhoSep (C : Finset ℝ) : ∃ ρ > 0, RhoSep C ρ := by
  classical
  by_cases h : C.offDiag.Nonempty
  · let g : ℝ × ℝ → ℝ := fun p => |p.1 - p.2|
    have hne : (C.offDiag.image g).Nonempty := h.image g
    set μ := (C.offDiag.image g).min' hne
    have hμ : 0 < μ := by
      obtain ⟨p, hp, hpμ⟩ := Finset.mem_image.1 (Finset.min'_mem _ hne)
      obtain ⟨-, -, hne'⟩ := Finset.mem_offDiag.1 hp
      rw [show μ = g p from hpμ.symm]
      exact abs_pos.2 (sub_ne_zero.2 hne')
    refine ⟨μ / 4, by positivity, fun c hc c' hc' hcc' => ?_⟩
    have : μ ≤ |c - c'| :=
      Finset.min'_le _ _ (Finset.mem_image.2 ⟨(c, c'), Finset.mem_offDiag.2 ⟨hc, hc', hcc'⟩, rfl⟩)
    linarith
  · exact ⟨1, one_pos, fun c hc c' hc' hcc' =>
      absurd ⟨(c, c'), Finset.mem_offDiag.2 ⟨hc, hc', hcc'⟩⟩ h⟩

/-- An auxiliary function `u`: `u t = t - 2 ∑_{c ∈ C} min ρ (max 0 (t - c + ρ))`. When `C` is
`ρ`-separated and `ρ > 0`: slope `-1` on each `[c - ρ, c]`, slope `1` elsewhere, and
`u t = u c + |t - c|` on `[c - ρ, c + ρ]`. -/
noncomputable def bumpU (C : Finset ℝ) (ρ t : ℝ) : ℝ :=
  t - 2 * ∑ c ∈ C, min ρ (max 0 (t - c + ρ))

/-- `φ t = ρ - ∑_{c ∈ C} max 0 (ρ - |t - c|)`, which equals `min ρ (dist t C)` when `C` is
`ρ`-separated (and `ρ` when `C = ∅`). -/
noncomputable def capDist (C : Finset ℝ) (ρ t : ℝ) : ℝ :=
  ρ - ∑ c ∈ C, max 0 (ρ - |t - c|)

/-- `ψ = u - φ`. When `C` is `ρ`-separated and `ρ > 0`: constant (`= u c`) on each
`[c - ρ, c + ρ]`, slope `1` outside. -/
noncomputable def bumpPsi (C : Finset ℝ) (ρ t : ℝ) : ℝ :=
  bumpU C ρ t - capDist C ρ t

/-- `|u t - t| ≤ 2 |C| ρ`. -/
theorem abs_bumpU_sub_le (C : Finset ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (t : ℝ) :
    |bumpU C ρ t - t| ≤ 2 * C.card * ρ := by
  set S := ∑ c ∈ C, min ρ (max 0 (t - c + ρ))
  have hs0 : 0 ≤ S := Finset.sum_nonneg fun c _ => le_min hρ (le_max_left _ _)
  have hs1 : S ≤ C.card * ρ := by
    have := Finset.sum_le_card_nsmul C (fun c => min ρ (max 0 (t - c + ρ))) ρ
      (fun c _ => min_le_left _ _)
    simpa using this
  have : bumpU C ρ t - t = -(2 * S) := by simp only [bumpU, S]; ring
  rw [this, abs_neg, abs_of_nonneg (by linarith)]
  linarith

/-- `φ ≤ ρ`. -/
theorem capDist_le (C : Finset ℝ) (ρ t : ℝ) : capDist C ρ t ≤ ρ := by
  have : 0 ≤ ∑ c ∈ C, max 0 (ρ - |t - c|) := Finset.sum_nonneg fun _ _ => le_max_left _ _
  simp only [capDist]
  linarith

/-- Only the nearest centre can contribute to `capDist` (separation). -/
private theorem sum_erase_capDist_eq_zero {C : Finset ℝ} {ρ : ℝ} (hC : RhoSep C ρ) {t c₀ : ℝ}
    (hc₀ : c₀ ∈ C) (ht : |t - c₀| ≤ ρ) :
    ∑ c ∈ C.erase c₀, max 0 (ρ - |t - c|) = 0 := by
  refine Finset.sum_eq_zero fun c hc => ?_
  obtain ⟨hne, hcC⟩ := Finset.mem_erase.1 hc
  have hsep := hC c hcC c₀ hc₀ hne
  have htri : |c - c₀| ≤ |c - t| + |t - c₀| := abs_sub_le c t c₀
  rw [abs_sub_comm c t] at htri
  exact max_eq_left (by linarith)

/-- `0 ≤ φ` for separated centres. -/
theorem capDist_nonneg {C : Finset ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hC : RhoSep C ρ) (t : ℝ) :
    0 ≤ capDist C ρ t := by
  simp only [capDist]
  by_cases h : ∃ c ∈ C, |t - c| < ρ
  · obtain ⟨c₀, hc₀, ht⟩ := h
    rw [← Finset.add_sum_erase C _ hc₀, sum_erase_capDist_eq_zero hC hc₀ ht.le, add_zero]
    have := abs_nonneg (t - c₀)
    rcases le_total 0 (ρ - |t - c₀|) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  · push Not at h
    rw [Finset.sum_eq_zero fun c hc => max_eq_left (by linarith [h c hc])]
    linarith

/-- `φ c = 0` at every centre, for separated centres. -/
theorem capDist_eq_zero {C : Finset ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hC : RhoSep C ρ) {c : ℝ}
    (hc : c ∈ C) : capDist C ρ c = 0 := by
  simp only [capDist]
  rw [← Finset.add_sum_erase C _ hc, sum_erase_capDist_eq_zero hC hc (by simpa using hρ)]
  simp [max_eq_right hρ]

private theorem bump_term_eq_zero {ρ c t : ℝ} (hρ : 0 ≤ ρ) (h : t ≤ c - ρ) :
    min ρ (max 0 (t - c + ρ)) = 0 := by
  rw [max_eq_left (by linarith), min_eq_right hρ]

private theorem bump_term_eq_rho {ρ c t : ℝ} (hρ : 0 ≤ ρ) (h : c ≤ t) :
    min ρ (max 0 (t - c + ρ)) = ρ := by
  rw [max_eq_right (by linarith), min_eq_left (by linarith)]

/-- Near a centre `c`, `φ t = |t - c|`. -/
private theorem capDist_eq_abs {C : Finset ℝ} {ρ : ℝ} (hC : RhoSep C ρ) {t c : ℝ} (hc : c ∈ C)
    (ht : |t - c| ≤ ρ) : capDist C ρ t = |t - c| := by
  simp only [capDist]
  rw [← Finset.add_sum_erase C _ hc, sum_erase_capDist_eq_zero hC hc ht, add_zero,
    max_eq_right (by linarith)]
  ring

/-- `ψ` is constant on each window `[c - ρ, c + ρ]`. -/
private theorem bumpPsi_eq_center {C : Finset ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hC : RhoSep C ρ)
    {t c : ℝ} (hc : c ∈ C) (ht : |t - c| ≤ ρ) : bumpPsi C ρ t = bumpPsi C ρ c := by
  have hS : ∑ c' ∈ C.erase c, min ρ (max 0 (t - c' + ρ)) =
      ∑ c' ∈ C.erase c, min ρ (max 0 (c - c' + ρ)) := by
    refine Finset.sum_congr rfl fun c' hc' => ?_
    obtain ⟨hne, hc'C⟩ := Finset.mem_erase.1 hc'
    have hsep := hC c' hc'C c hc hne
    have ht' := abs_le.1 ht
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rw [abs_of_neg (by linarith)] at hsep
      rw [bump_term_eq_rho hρ (by linarith), bump_term_eq_rho hρ (by linarith)]
    · rw [abs_of_pos (by linarith)] at hsep
      rw [bump_term_eq_zero hρ (by linarith), bump_term_eq_zero hρ (by linarith)]
  have hdec : ∀ s, ∑ c' ∈ C, min ρ (max 0 (s - c' + ρ)) =
      min ρ (max 0 (s - c + ρ)) + ∑ c' ∈ C.erase c, min ρ (max 0 (s - c' + ρ)) :=
    fun s => (Finset.add_sum_erase C _ hc).symm
  simp only [bumpPsi, bumpU]
  rw [capDist_eq_abs hC hc ht, capDist_eq_abs hC hc (by simpa using hρ), hdec t, hdec c, hS,
    bump_term_eq_rho hρ le_rfl, sub_self, abs_zero]
  have ht' := abs_le.1 ht
  rcases le_total t c with h | h
  · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith), min_eq_right (by linarith)]
    ring
  · rw [abs_of_nonneg (by linarith), bump_term_eq_rho hρ h]
    ring

/-- Off the windows `(c - ρ, c + ρ)`, `φ = ρ`. -/
private theorem capDist_eq_rho_of_gap {C : Finset ℝ} {ρ a b t : ℝ}
    (hg : ∀ c ∈ C, b ≤ c - ρ ∨ c + ρ ≤ a) (h1 : a ≤ t) (h2 : t ≤ b) : capDist C ρ t = ρ := by
  simp only [capDist]
  rw [Finset.sum_eq_zero fun c hc => ?_, sub_zero]
  refine max_eq_left ?_
  rcases hg c hc with h | h
  · have : ρ ≤ |t - c| := le_abs.2 (Or.inr (by linarith))
    linarith
  · have : ρ ≤ |t - c| := le_abs.2 (Or.inl (by linarith))
    linarith

/-- Off the windows `(c - ρ, c + ρ)`, `ψ` has slope `1`. -/
private theorem bumpPsi_eq_of_gap {C : Finset ℝ} {ρ a b t : ℝ} (hρ : 0 ≤ ρ)
    (hg : ∀ c ∈ C, b ≤ c - ρ ∨ c + ρ ≤ a) (h1 : a ≤ t) (h2 : t ≤ b) :
    bumpPsi C ρ t = 1 * t + (bumpPsi C ρ a - a) := by
  have hS : ∑ c ∈ C, min ρ (max 0 (t - c + ρ)) = ∑ c ∈ C, min ρ (max 0 (a - c + ρ)) := by
    refine Finset.sum_congr rfl fun c hc => ?_
    rcases hg c hc with h | h
    · rw [bump_term_eq_zero hρ (by linarith), bump_term_eq_zero hρ (by linarith)]
    · rw [bump_term_eq_rho hρ (by linarith), bump_term_eq_rho hρ (by linarith)]
  simp only [bumpPsi, bumpU]
  rw [capDist_eq_rho_of_gap hg h1 h2, capDist_eq_rho_of_gap hg le_rfl (h1.trans h2), hS]
  ring

/-- The `a`-side split of the transfer step on `[-B, B]`: finitely many closed intervals
cover `[-B, B]`; on each whole interval, either (`inner p = false`) `φ = ρ` and `ψ` has
slope `±1`, or (`inner p = true`) `ψ` is constant and `φ` has slope `±1`; every centre in
`[-B, B]` lies in an inner interval. -/
def ASideCover (C : Finset ℝ) (ρ B : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (lo hi : ι → ℝ) (inner : ι → Bool) (σ κψ κφ : ι → ℝ),
    (∀ p, σ p = 1 ∨ σ p = -1) ∧
    Icc (-B) B ⊆ ⋃ p, Icc (lo p) (hi p) ∧
    (∀ p, inner p = false → ∀ t ∈ Icc (lo p) (hi p),
        capDist C ρ t = ρ ∧ bumpPsi C ρ t = σ p * t + κψ p) ∧
    (∀ p, inner p = true → ∀ t ∈ Icc (lo p) (hi p),
        bumpPsi C ρ t = κψ p ∧ capDist C ρ t = σ p * t + κφ p) ∧
    ∀ c ∈ C, c ∈ Icc (-B) B → ∃ p, inner p = true ∧ c ∈ Icc (lo p) (hi p)

/-- **The `a`-side split exists** for `ρ`-separated centres. Proof: inner intervals
`[c - ρ, c]` (`φ t = c - t`) and `[c, c + ρ]` (`φ t = t - c`), where `ψ = u c` by separation;
outer intervals are the gaps between them (Voronoi-style `[c + ρ, c⁺ - ρ]` with `c⁺` the next
centre, plus two end pieces reaching `±B`), where `φ = ρ` and `ψ t = t - ρ - 2ρ·#{c | c < t}`.
-/
theorem exists_aSide_cover {C : Finset ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hC : RhoSep C ρ) (B : ℝ) :
    ASideCover C ρ B := by
  classical
  -- breakpoints `c ± ρ` and the ends `±B`
  let Q : Finset ℝ := C.image (· - ρ) ∪ C.image (· + ρ) ∪ {-B, B}
  -- an outer piece `[a, b]` lies in no open window `(c - ρ, c + ρ)`
  let gap : ℝ → ℝ → Prop := fun a b => ∀ c ∈ C, b ≤ c - ρ ∨ c + ρ ≤ a
  refine ⟨(C × Bool) ⊕ (Q × Q), inferInstance,
    Sum.elim (fun x => if x.2 then (x.1 : ℝ) else x.1 - ρ)
      (fun y => if gap y.1 y.2 then (y.1 : ℝ) else 1),
    Sum.elim (fun x => if x.2 then (x.1 : ℝ) + ρ else x.1)
      (fun y => if gap y.1 y.2 then (y.2 : ℝ) else 0),
    Sum.elim (fun _ => true) (fun _ => false),
    Sum.elim (fun x => if x.2 then 1 else -1) (fun _ => 1),
    Sum.elim (fun x => bumpPsi C ρ x.1) (fun y => bumpPsi C ρ y.1 - y.1),
    Sum.elim (fun x => if x.2 then -(x.1 : ℝ) else x.1) (fun _ => 0),
    ?_, ?_, ?_, ?_, ?_⟩
  · rintro (⟨c, b⟩ | y)
    · cases b <;> simp
    · simp
  · intro t ht
    refine mem_iUnion.2 ?_
    by_cases hin : ∃ c ∈ C, |t - c| ≤ ρ
    · obtain ⟨c, hc, htc⟩ := hin
      rw [abs_le] at htc
      rcases le_total t c with h | h
      · exact ⟨Sum.inl (⟨c, hc⟩, false), by simp; constructor <;> linarith⟩
      · exact ⟨Sum.inl (⟨c, hc⟩, true), by simp; constructor <;> linarith⟩
    · push Not at hin
      obtain ⟨a, ha, b, hb, hat, htb, hab⟩ :=
        exists_consec Q ⟨-B, by simp [Q], ht.1⟩ ⟨B, by simp [Q], ht.2⟩
      have hg : gap a b := by
        intro c hc
        have h1 := hab (c - ρ) (by
          simp only [Q, Finset.mem_union, Finset.mem_image]; exact Or.inl (Or.inl ⟨c, hc, rfl⟩))
        have h2 := hab (c + ρ) (by
          simp only [Q, Finset.mem_union, Finset.mem_image]; exact Or.inl (Or.inr ⟨c, hc, rfl⟩))
        have h3 := hin c hc
        rcases h1 with h1 | h1
        · rcases h2 with h2 | h2
          · exact Or.inr h2
          · exact absurd h3 (not_lt.2 (abs_le.2 ⟨by linarith, by linarith⟩))
        · exact Or.inl h1
      exact ⟨Sum.inr (⟨a, ha⟩, ⟨b, hb⟩), by
        simp only [Sum.elim_inr, ite_eq_left hg]; exact ⟨hat, htb⟩⟩
  · rintro (x | ⟨⟨a, ha⟩, ⟨b, hb⟩⟩) hp t ht
    · simp at hp
    · by_cases hg : gap a b
      · simp only [Sum.elim_inr, ite_eq_left hg] at ht ⊢
        exact ⟨capDist_eq_rho_of_gap hg ht.1 ht.2,
          bumpPsi_eq_of_gap hρ.le hg ht.1 ht.2⟩
      · simp only [Sum.elim_inr, ite_eq_right hg] at ht
        exact absurd (ht.1.trans ht.2) (by norm_num)
  · rintro (⟨⟨c, hc⟩, b⟩ | y) hp t ht
    · cases b
      · simp only [Sum.elim_inl, Bool.false_eq_true, ite_false] at ht ⊢
        have htc : |t - c| ≤ ρ := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
        refine ⟨bumpPsi_eq_center hρ.le hC hc htc, ?_⟩
        rw [capDist_eq_abs hC hc htc, abs_of_nonpos (by linarith [ht.2])]
        ring
      · simp only [Sum.elim_inl, ite_true] at ht ⊢
        have htc : |t - c| ≤ ρ := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
        refine ⟨bumpPsi_eq_center hρ.le hC hc htc, ?_⟩
        rw [capDist_eq_abs hC hc htc, abs_of_nonneg (by linarith [ht.1])]
        ring
    · simp at hp
  · intro c hc _
    exact ⟨Sum.inl (⟨c, hc⟩, true), rfl, by simp; linarith⟩

/-- **The fold `v` of the transfer step.** For a finite `D`, `ρ > 0` and `B`, there is a
1-D fold `v` on `[-B, B]` with values in `[0, ρ]` there, vanishing on `D`. Proof: `v` is the
distance to a finite set `P ⊇ D` that also contains points of `[-B, B]` at gaps `≤ 2ρ`
(e.g. `-B + 2kρ`); pieces are Voronoi intervals `[p, (p + p⁺)/2]`, `[(p⁻ + p)/2, p]`. -/
theorem exists_vFold (D : Finset ℝ) {ρ : ℝ} (hρ : 0 < ρ) (B : ℝ) :
    ∃ v : ℝ → ℝ, IsFold1 v (Icc (-B) B) ∧ (∀ t ∈ Icc (-B) B, 0 ≤ v t ∧ v t ≤ ρ) ∧
      ∀ t ∈ D, v t = 0 := by
  classical
  let G : Finset ℝ := (Finset.range (⌈2 * B / ρ⌉₊ + 1)).image (fun k : ℕ => -B + k * ρ)
  let Q : Finset ℝ := D ∪ G ∪ {-B, B}
  have hBQ : B ∈ Q := by simp [Q]
  have hmBQ : -B ∈ Q := by simp [Q]
  have hQ : Q.Nonempty := ⟨B, hBQ⟩
  -- `v` is the distance to `Q`
  let v : ℝ → ℝ := fun t => Q.inf' hQ (fun q => |t - q|)
  have hv0 : ∀ t, 0 ≤ v t := fun t => (Finset.le_inf'_iff _ _).2 fun _ _ => abs_nonneg _
  -- on a Voronoi half-cell next to `a`, `v t = |t - a|`
  have hvor : ∀ a ∈ Q, ∀ t, (∀ s ∈ Q, |t - a| ≤ |t - s|) → v t = |t - a| := fun a ha t h =>
    le_antisymm ((Finset.inf'_le_iff _).2 ⟨a, ha, le_rfl⟩) ((Finset.le_inf'_iff _ _).2 h)
  let valid : ℝ → ℝ → Prop := fun a b => ∀ s ∈ Q, s ≤ a ∨ b ≤ s
  refine ⟨v, ⟨Q × Q × Bool, inferInstance,
    fun x => if valid x.1 x.2.1 then (if x.2.2 then ((x.1 : ℝ) + x.2.1) / 2 else x.1) else 1,
    fun x => if valid x.1 x.2.1 then (if x.2.2 then (x.2.1 : ℝ) else ((x.1 : ℝ) + x.2.1) / 2)
      else 0,
    fun x => if x.2.2 then -1 else 1, fun x => if x.2.2 then (x.2.1 : ℝ) else -x.1,
    fun x => by by_cases h : x.2.2 <;> simp [h], ?_, ?_⟩, ?_, ?_⟩
  · intro t ht
    obtain ⟨a, ha, b, hb, hat, htb, hab⟩ := exists_consec Q ⟨-B, hmBQ, ht.1⟩ ⟨B, hBQ, ht.2⟩
    refine mem_iUnion.2 ?_
    rcases le_total t ((a + b) / 2) with h | h
    · exact ⟨(⟨a, ha⟩, ⟨b, hb⟩, false), by
        simp only [valid, ite_eq_left hab]; simpa using And.intro hat h⟩
    · exact ⟨(⟨a, ha⟩, ⟨b, hb⟩, true), by
        simp only [valid, ite_eq_left hab]; simpa using And.intro h htb⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, c⟩ t ht
    by_cases hv : valid a b
    · simp only [ite_eq_left hv] at ht
      cases c
      · simp only [Bool.false_eq_true, ite_false] at ht ⊢
        rw [hvor a ha t fun s hs => ?_, abs_of_nonneg (by linarith [ht.1])]
        · ring
        · rw [abs_of_nonneg (by linarith [ht.1])]
          rcases hv s hs with h | h
          · exact le_trans (by linarith) (le_abs_self _)
          · exact le_trans (by linarith [ht.2]) (neg_le_abs _)
      · simp only [ite_true] at ht ⊢
        rw [hvor b hb t fun s hs => ?_, abs_of_nonpos (by linarith [ht.2])]
        · ring
        · rw [abs_of_nonpos (by linarith [ht.2])]
          rcases hv s hs with h | h
          · exact le_trans (by linarith [ht.1]) (le_abs_self _)
          · exact le_trans (by linarith) (neg_le_abs _)
    · simp only [ite_eq_right hv] at ht
      exact absurd (ht.1.trans ht.2) (by norm_num)
  · intro t ht
    refine ⟨hv0 t, (Finset.inf'_le_iff _).2 ?_⟩
    have hx : 0 ≤ (t + B) / ρ := div_nonneg (by linarith [ht.1]) hρ.le
    set k := ⌊(t + B) / ρ⌋₊
    have hk1 : (k : ℝ) * ρ ≤ t + B := (le_div_iff₀ hρ).1 (Nat.floor_le hx)
    have hk2 : t + B < (k + 1) * ρ := (div_lt_iff₀ hρ).1 (Nat.lt_floor_add_one _)
    have hkN : k < ⌈2 * B / ρ⌉₊ + 1 := Nat.lt_succ_of_le
      ((Nat.floor_le_floor (div_le_div_of_nonneg_right (show t + B ≤ 2 * B by linarith [ht.2])
        hρ.le)).trans (Nat.floor_le_ceil _))
    refine ⟨-B + k * ρ, ?_, ?_⟩
    · simp only [Q, G, Finset.mem_union]
      exact Or.inl (Or.inr (Finset.mem_image.2 ⟨k, Finset.mem_range.2 hkN, rfl⟩))
    · rw [abs_of_nonneg (by linarith)]; linarith
  · intro t ht
    have : v t = |t - t| := hvor t (by simp [Q, ht]) t fun s _ => by simp
    simpa using this

end MiscMath.Analysis.SignedPermutationFolds
