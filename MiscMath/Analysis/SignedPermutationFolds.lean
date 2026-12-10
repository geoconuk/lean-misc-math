/-
Copyright (c) 2026 George A. Constantinides. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George A. Constantinides (selection, specification), Claude (formalisation, proof)
-/
module

public import MiscMath.Analysis.SignedPermutationFolds.Characterisations
public import MiscMath.Analysis.SignedPermutationFolds.Lipschitz
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Interval.Set.Infinite

/-!
# Universal approximation by signed-permutation folds

Every continuous map from the cube `[0,1]^d` to `ℝ^d` is a uniform limit of continuous
piecewise-affine maps whose linear part on each cell is `s P`, where `P` is a signed permutation
matrix that may vary from cell to cell and the gain `s > 0` is shared by all cells. The gain may
depend on the target and on the accuracy, and in general it must depend on the target: each such
map is `s`-Lipschitz for the max norm, so already in dimension `1` no gain fixed before the
target serves every target.

**The proof** follows the source in outline and is built in the support modules under
`MiscMath/Analysis/SignedPermutationFolds/`. The target is first approximated coordinatewise by a
maximum of cones `max_z (f_i(z) - L ‖x - z‖)` (`Cone`). That approximant is then realised, up to a
small error, by a *fold list*: a piecewise-affine map into a larger space `ℝ^I` that on each cell
sends each input coordinate, times `±s` and plus a constant, to its own output slot and is
constant in the others
(`FoldList`). Fold lists are stable under composition with coordinatewise folds, staircase copies
and sorting (`Compose`, `OneDim`, `Structure`), and these build one whose designated slots carry
the approximant (`Values`). Activity transfers (`Transfer`), applied in a fixed order (`Sweep`),
move every cell's active slots onto the designated ones while changing the designated slots by
arbitrarily little, and reading
those slots off gives a map whose matrix on every cell is `s` times a signed permutation
(`Extract`). `Main` assembles the error budget; `Characterisations` turns the result into
density in `C([0,1]^d, ℝ^d)`. `Lipschitz` proves the Lipschitz bound by the source's argument
along a segment.

## Informal statement

Fix `d`. Write `K = [0,1]^d`, and give `ℝ^d` the max norm `‖x‖ = maxᵢ |xᵢ|`.

* A **signed permutation matrix** is a real `d × d` matrix with exactly one nonzero entry in each
  row and in each column, every nonzero entry being `1` or `-1`. Equivalently, it is
  `diagonal ε * σ.permMatrix ℝ` for a permutation `σ` of `{1, …, d}` and signs `εᵢ = ±1`
  (`mem_signedPerms_iff`, read with `s = 1`).
* A **polyhedron** in `ℝ^d` is a finite intersection of half-spaces `{x | a ⬝ᵥ x ≤ c}`. The
  empty intersection is `ℝ^d`, and `a = 0` is allowed.
* For a set `M` of `d × d` matrices, **`PA_M`** is the set of maps `F : ℝ^d → ℝ^d` for which
  there are polyhedra `C₁, …, Cₙ` covering `K`, matrices `A_k ∈ M` and vectors `b_k` with
  `F x = A_k x + b_k` for every `x ∈ K ∩ C_k`. Only the values of `F` on `K` matter. `PA` is
  `PA_M` with `M` all matrices, and for a real `s`, **`𝓕_s`** is `PA_M` with `M` the matrices
  `s P`, `P` a signed permutation matrix: the *signed-permutation folds of gain `s`*.

Then:

1. **Continuity** (`continuousOn_of_mem_pwaClass`). Every map in `PA_M` is continuous on `K`.
2. **Main theorem** (`dense_foldClass`). The restrictions to `K` of the maps in `⋃_{s>0} 𝓕_s`
   are dense in `C(K, ℝ^d)`.
3. **Main theorem, with `ε`** (`exists_foldClass_approx`). For every `f : ℝ^d → ℝ^d` continuous
   on `K` and every `ε > 0` there are `s > 0` and `F ∈ 𝓕_s` with `sup_{x ∈ K} ‖F x - f x‖ < ε`.
4. **Corollary** (`dense_pwaClass`). The restrictions to `K` of the maps in `PA` are dense in
   `C(K, ℝ^d)`.
5. **Signed permutations, entry by entry** (`mem_signedPerms_iff`). For every real `s`, the
   matrices `s • (diagonal ε * σ.permMatrix ℝ)` with every `εᵢ = ±1` are exactly the matrices
   `s • P` with `P` a signed permutation matrix entry by entry.
6. **Lipschitz bound** (`lipschitzOnWith_of_mem_foldClass`). For every real `s`, every map in
   `𝓕_s` is `|s|`-Lipschitz on `K` for the max norm: `‖F x - F y‖ ≤ |s| ‖x - y‖` for all
   `x, y ∈ K`.

Statement 6 is why the gain must in general depend on the target: already for `d = 1`, for every
`s` there is a continuous target that no map in `𝓕_s` approximates with uniform error less than
`1/2` (the sanity checks). At `d = 0` every map is approximated exactly, at every gain. Statement 6
also implies that for some targets, such as `t ↦ √t` on `[0,1]`, which is not Lipschitz, the gain
must grow as the accuracy improves; that is not formalised here, and the source leaves open
whether it must for Lipschitz targets. The advertised statements give no upper bound on the gain;
the construction chooses `s = d N L` once the slope `L` and the `N` centres of the cone
approximation are fixed.

## How to read these statements

* `ℝ^d` is `Fin d → ℝ`, whose norm in Mathlib is the sup norm: the max norm above. `K` is
  `Set.Icc 0 1` in the pointwise order on `Fin d → ℝ`.
* The three definitions the statements read are in `SignedPermutationFolds/Spec.lean`:
  `IsPolyhedron`, `pwaClass M` (`PA_M`) and `foldClass s` (`𝓕_s`). `foldClass` reads a signed
  permutation matrix in Mathlib's form, `diagonal ε * σ.permMatrix ℝ`; statement 5 is the
  bridge to the entrywise definition.
* `C(Icc 0 1, Fin d → ℝ)` is Mathlib's type of continuous maps on `K`, with the compact-open
  topology. On a compact space that is the topology of uniform convergence, so `Dense` there is
  density for the uniform norm `sup_{x ∈ K} ‖g x‖`. In the density statements,
  `∀ x : Icc 0 1, g x = F x` says that `g` is the restriction of `F` to `K`.
* In statement 3, `∃ δ < ε, ∀ x ∈ Icc 0 1, ‖F x - f x‖ ≤ δ` is `sup_{x ∈ K} ‖F x - f x‖ < ε`,
  written without `sSup`.
* The cells may overlap, and a cell may meet `K` in a set with empty interior, where `F` need
  not determine `A_k`. The constraint on the matrices keeps its force all the same: in
  dimension `1` the zero map is in `PA` but in no `𝓕_s` with `s ≠ 0` (the sanity checks).
* `foldClass s` is defined for every real `s`. Statements 2 and 3 use it only for `s > 0`;
  statements 5 and 6 hold for every real `s`. For
  `s < 0` it equals `foldClass (-s)`, since the signs `εᵢ` absorb the sign of `s`. A map in
  `foldClass 0` is constant on each cell's part of `K`, and so, by statement 6, constant on
  `K`.
* In statement 6, `LipschitzOnWith ‖s‖₊ F (Icc 0 1)` is Mathlib's Lipschitz condition on `K`
  for the sup norm, with constant `‖s‖₊`, which is `|s|` as a non-negative real.
* At `d = 0`, `ℝ^0` is a point and every statement holds trivially.

## Source

G. A. Constantinides and Claude, *Universal approximation by signed-permutation folds*, preprint,
version dated 10 December 2026: Theorem 1 (statements 2 and 3) and
Corollary 2 (statement 4), read through Definitions 1–3 (statement 5 and the definitions in
`Spec`). Statement 1 is asserted, with a one-line reason, in the text following Definition 3.
Statement 6 is asserted in the abstract, and argued in a few lines in the remarks on related work
after Corollary 2. The preprint is to be posted on Zenodo, under the DOI
`10.5281/zenodo.25061927` reserved for it; until it is posted, the DOI does not resolve.

The source is the authors' own and has not been refereed. The usual check that an informal
statement is the theorem it claims to be, comparison with a published source, is therefore
weaker here than for a result from the literature: the informal statement above and the
preprint were written by the same people.

The proofs of statements 1–5 were first written in a separate Lean development accompanying the
preprint, on Lean and Mathlib `v4.28.0`, and ported here. The proof of statement 6 (`Lipschitz`)
was written here, after the port, following the source's argument.

## Relation to Mathlib

Searched on 2026-12-10, against the pinned Mathlib (`v4.37.0-rc2`, commit `0c200c9b`). Mathlib has
permutation matrices (`Equiv.Perm.permMatrix`), diagonal matrices, the sup norm on `Fin d → ℝ`,
the type `C(X, Y)` of continuous maps, and `LipschitzOnWith`, which statement 6 uses. It has no
predicate for a polyhedron as a finite intersection of affine half-spaces: the nearest are
`PointedCone.DualFG`, for half-spaces through the origin, and polytopes as convex hulls of finite
sets, as in `Convex.exists_subset_interior_convexHull_finset_of_isCompact`; a polytope predicate
was merged upstream after the pin (mathlib4#42647). It has no class of maps that are affine on
each cell of a finite polyhedral cover, with or without prescribed linear parts, no predicate for
signed permutation matrices, and no statement of the corollary. The three definitions in `Spec`
are new for that reason. `foldClass` states signed permutations through Mathlib's permutation
matrices, and `mem_signedPerms_iff` ties that reading to the source's entrywise definition.
`continuousOn_of_mem_pwaClass` shows that continuity, which the definition of `pwaClass` does not
ask for, holds all the same. The corollary is classical, and here it follows from the main
theorem. It could also be reached through Mathlib's lattice form of the Stone–Weierstrass theorem
(`ContinuousMap.sublattice_closure_eq_top`), applied coordinatewise, at the cost of showing that
piecewise-affine maps are closed under `max` and `min`.

Beyond Mathlib, also searched on 2026-12-10:

* [Tau Ceti](https://github.com/TauCetiProject/TauCeti) has `TauCeti.IsConvexPolyhedron`, the same
  sets as `IsPolyhedron` written with continuous affine functionals, and
  `TauCeti.IsPiecewiseAffineOn f V`: `V` is covered by finitely many convex polyhedra, on each of
  which `f` agrees with a continuous affine map. Up to writing each `x ↦ A x + b` as such a map,
  `pwaClass univ` is the set of `F` with `IsPiecewiseAffineOn F (Icc 0 1)`; `pwaClass M` adds the
  constraint on the linear parts, which Tau Ceti does not have. Tau Ceti also proves that such
  maps are Lipschitz on convex sets (`IsPiecewiseAffineOn.exists_lipschitzOnWith`). This library
  does not depend on Tau Ceti, so its definitions are not stated through Tau Ceti's.
* Google DeepMind's [`formal-papers`](https://github.com/google-deepmind/formal-papers) builds a
  library of piecewise-affine maps on Tau Ceti's. Its `lipschitzOnWith_sup_of_isClosed_cover` is the
  general form of statement 6: a map affine on each of finitely many closed sets covering a convex
  set is Lipschitz there with constant the largest operator norm of the affine pieces. Its
  `IsGeneralizedPermutation`, over `ℝ`, is a signed permutation matrix. It also has universal
  approximation theorems for ReLU networks, and
  [`formal-papers-2026`](https://github.com/google-deepmind/formal-papers-2026) one for continuous
  maps between topological vector spaces (arXiv:2609.07942). None is about signed-permutation
  folds, and none proves the corollary.
* The Lean project `uw-math-ai/lean-polyhedral-geometry`
  (<https://github.com/uw-math-ai/lean-polyhedral-geometry>) defines `IsPolyhedron` as a finite
  intersection of half-spaces. X. Allamigeon and R. D. Katz
  formalised convex polyhedra in Coq (arXiv:1706.10269), and A. Aleksandrov and K. Völlinger
  piecewise-affine activation functions of neural networks (arXiv:2301.12893). B. Goujon
  (arXiv:2611.37762, November 2026) reports a Lean proof that certifiably `1`-Lipschitz ReLU
  networks are universal approximators of the Euclidean `1`-Lipschitz maps, a neighbouring
  approximation theorem with different constraints on the linear parts.
* [Palomar](https://palomar-registry.org)'s registry and
  [Formalpedia](https://prove2.me/formalpedia) hold nothing on this theorem or on the density of
  piecewise-affine maps; Formalpedia has a natural-language definition of signed permutation
  matrices.

No formalisation of the main theorem was found.

## Where this differs from the source

* The source's maps in `PA_M` are maps `K → ℝ^d`; here they are maps `ℝ^d → ℝ^d` whose values
  off `K` are unconstrained. The density statements read them through their restrictions to
  `K`.
* The source fixes `d ≥ 1`; here `d = 0` is allowed.
* The source defines `𝓕_s` for `s > 0`; here `foldClass s` is defined for every real `s`.
  Statements 2 and 3 restrict to `s > 0`; statements 5 and 6 hold for every real `s`.
* The source defines signed permutation matrices entry by entry; `foldClass` uses Mathlib's
  permutation matrices, and statement 5 proves the two agree.
* The source asserts continuity (statement 1) in its text, with a one-line reason; here it is a
  theorem.
* The source shows that the cells meeting `K` in a set with empty interior can all be discarded,
  the rest still covering `K`, and that a map in `𝓕_s` has derivative of the form `s P` at almost
  every point of `K`. Neither is formalised. The sanity checks prove only a consequence in
  dimension `1`: the zero map is in `PA` but in no `𝓕_s` with `s ≠ 0`.
* The source states the Lipschitz bound (statement 6) for `s > 0`; here it holds for every real
  `s`, with constant `|s|`.
* The source's remarks on related work also bound the gain from below for one target, `s ≥
  d (1 - 2ε)` when `F ∈ 𝓕_s` is within `ε` of `x ↦ (x₁, …, x₁)` and `d ≥ 2`, and compare the
  result with the Euclidean case and with earlier constructions. None of that is formalised here.

## Provenance

Result selected and specified by George A. Constantinides, who has read its advertised
statements, and the definitions they are stated through, against the informal claim above on a
best-effort basis.

The advertised statements are six theorems, `dense_foldClass`, `exists_foldClass_approx`,
`dense_pwaClass`, `continuousOn_of_mem_pwaClass`, `mem_signedPerms_iff` and
`lipschitzOnWith_of_mem_foldClass`, stated through three definitions in
`SignedPermutationFolds/Spec.lean`: `IsPolyhedron`, `pwaClass` and `foldClass`.

The statements and their proofs were generated by Claude, and are kernel-verified and
axiom-audited; no human has read the proofs. Every other lemma and definition here is proof, and
may be read by no one. One machine read is on record, and its scope is stated exactly so that it
is not taken for more. On 2026-12-10 an independent review of commit `2c0dfb9` by an OpenAI Codex
agent (GPT-6) wrote down its own reading of the three definitions and six statements before
reading this docstring or the source, then compared it with both (pp. 1–3 of the preprint). It
re-ran the build, a fresh axiom audit, the import and convention checks and the audit self-test;
derived the bounded form of the main theorem from the density form in a Lean file of its own; and
enumerated the signed permutation matrices up to dimension `3`. It traced the outline of the proof
through the support modules and read selected declarations in several of them, among them
`Transfer`, `Main`, `Values` and `Cone`, but not every proof. It found no reason to change any
statement, and eleven points in the prose, corrected since. It reused the installed build of
Mathlib and ran no second kernel. It is not peer review, and a best-effort read is not a review
either — satisfy yourself that the statement says what you need before relying on it. See the
repository README.

Before George's read, the first five advertised statements were read back blind. An agent was given
them, and the three definitions they are stated through, and nothing else — no informal statement,
no source, no docstring. It rendered them into English, and the rendering was compared with the
informal statement above. It agrees clause by clause, including the order of the quantifiers in
statement 3: the gain, the fold and the margin are chosen after `f` and `ε`. It surfaced one point
the informal statement had left out, now said above: what `foldClass s` is for `s ≤ 0`. Its other
edge cases agree with what is said above and with the sanity checks — `d = 0`, and a margin `δ`
that could only be negative if the cube were empty — or follow from the definitions directly:
`pwaClass` of the empty set of matrices is empty, which no sanity check tests. The rendering is kept
verbatim
in `docs/readbacks/Analysis/SignedPermutationFolds.md`, with the model that wrote it and the date.

The sixth statement, added afterwards, was read back blind in the same way: an agent was given it
and the same three definitions, and nothing else. Its rendering agrees with statement 6: for all
`x, y` in `K`, the max-norm distance between `F x` and `F y` is at most `|s|` times that between
`x` and `y`, for every real `s`. It surfaced one point, now said above: at `s = 0` the statement
forces `F` to be constant on `K`. The rendering is kept in the same file.
-/

@[expose] public section

namespace MiscMath.Analysis

open Set SignedPermutationFolds

/-- **Continuity.** Every map in `pwaClass M` is continuous on the unit cube: it agrees there
with a continuous map on each of finitely many closed sets covering it. -/
theorem continuousOn_of_mem_pwaClass {d : ℕ} {M : Set (Matrix (Fin d) (Fin d) ℝ)}
    {F : (Fin d → ℝ) → Fin d → ℝ} (hF : F ∈ pwaClass M) : ContinuousOn F (Icc 0 1) := by
  obtain ⟨n, C, A, b, hC, -, hcov, hFk⟩ := hF
  have hU : ContinuousOn F (⋃ k, Icc 0 1 ∩ C k) :=
    (locallyFinite_of_finite _).continuousOn_iUnion
      (fun k => isClosed_Icc.inter (IsPolyhedron.isClosed (hC k)))
      (fun k => (Continuous.continuousOn (by fun_prop :
        Continuous fun x : Fin d → ℝ => (A k).mulVec x + b k)).congr (hFk k))
  refine hU.mono fun x hx => ?_
  obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov hx)
  exact mem_iUnion.2 ⟨k, hx, hk⟩

/-- **Main theorem.** The restrictions to the unit cube `K` of the signed-permutation folds with
a positive gain are dense in `C(K, ℝ^d)`. -/
theorem dense_foldClass (d : ℕ) :
    Dense {g : C(Icc (0 : Fin d → ℝ) 1, Fin d → ℝ) |
      ∃ s > 0, ∃ F ∈ foldClass s, ∀ x : Icc (0 : Fin d → ℝ) 1, g x = F x} := by
  have h := (isUniversal_iff_dense (𝓕 := ⋃ s > 0, foldClass (d := d) s) fun F hF => by
    obtain ⟨s, -, hF⟩ := mem_iUnion₂.1 hF
    exact continuousOn_of_mem_pwaClass hF).1 isUniversal_foldClass
  refine Dense.mono ?_ h
  rintro g ⟨F, hF, hg⟩
  obtain ⟨s, hs, hF⟩ := mem_iUnion₂.1 hF
  exact ⟨s, hs, F, hF, hg⟩

/-- **Main theorem, with `ε`.** For every `f` continuous on the unit cube `K` and every `ε > 0`
there are a gain `s > 0` and a signed-permutation fold `F` of gain `s` with
`sup_{x ∈ K} ‖F x - f x‖ < ε`. The gain may depend on `f` and `ε`. -/
theorem exists_foldClass_approx {d : ℕ} (f : (Fin d → ℝ) → Fin d → ℝ)
    (hf : ContinuousOn f (Icc 0 1)) (ε : ℝ) (hε : 0 < ε) :
    ∃ s > 0, ∃ F ∈ foldClass s, ∃ δ < ε, ∀ x ∈ Icc 0 1, ‖F x - f x‖ ≤ δ :=
  exists_foldClass_uniformlyWithin f hf ε hε

/-- **Corollary.** The restrictions to the unit cube `K` of the continuous piecewise-affine maps
are dense in `C(K, ℝ^d)`. -/
theorem dense_pwaClass (d : ℕ) :
    Dense {g : C(Icc (0 : Fin d → ℝ) 1, Fin d → ℝ) |
      ∃ F ∈ pwaClass univ, ∀ x : Icc (0 : Fin d → ℝ) 1, g x = F x} :=
  (isUniversal_iff_dense fun _ hF => continuousOn_of_mem_pwaClass hF).1 isUniversal_pwaClass

/-- **Signed permutations, entry by entry.** The matrices `foldClass s` allows,
`s • (diagonal ε * σ.permMatrix ℝ)` with every `ε i = ±1`, are exactly the matrices `s • P` with
`P` having exactly one nonzero entry in each row and in each column, every nonzero entry `±1`. -/
theorem mem_signedPerms_iff {d : ℕ} (s : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    (∃ (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℝ), (∀ i, ε i = 1 ∨ ε i = -1) ∧
      A = s • (Matrix.diagonal ε * σ.permMatrix ℝ)) ↔
    ∃ P : Matrix (Fin d) (Fin d) ℝ,
      ((∀ i, ∃! j, P i j ≠ 0) ∧ (∀ j, ∃! i, P i j ≠ 0) ∧
        ∀ i j, P i j ≠ 0 → P i j = 1 ∨ P i j = -1) ∧ A = s • P :=
  exists_perm_diagonal_iff_isSignedPerm s A

/-- **Lipschitz bound.** Every map in `foldClass s` is `|s|`-Lipschitz on the unit cube, for the
max norm on `ℝ^d`. -/
theorem lipschitzOnWith_of_mem_foldClass {d : ℕ} {s : ℝ} {F : (Fin d → ℝ) → Fin d → ℝ}
    (hF : F ∈ foldClass s) : LipschitzOnWith ‖s‖₊ F (Icc 0 1) :=
  lipschitzOnWith_of_mem_foldClass_of_continuousOn hF (continuousOn_of_mem_pwaClass hF)

/-! ## Sanity checks

Guards against the ways a correct proof can still accompany a useless statement. These are
`example`s: elaborated by the build, so one that stops holding breaks it, and exporting no
names. They are *not* reached by the axiom audit, which walks the named declarations a module
contributes to the environment, and an `example` contributes none. What covers them instead is
the textual escape-hatch scan in `scripts/check-conventions.sh`, which reads the file rather
than the environment.
-/

section Sanity

-- Satisfiability of the hypotheses of `exists_foldClass_approx`, at every `d`: the zero map is
-- continuous on the cube, and `ε = 1 > 0`. The density statements have no hypotheses.
example (d : ℕ) : ContinuousOn (0 : (Fin d → ℝ) → Fin d → ℝ) (Icc 0 1) ∧ (0 : ℝ) < 1 :=
  ⟨continuousOn_const, one_pos⟩

-- The norm on `Fin d → ℝ` is the max norm, not the Euclidean one: the all-ones vector in
-- `ℝ²` has norm `1`, not `√2`.
example : ‖(fun _ => 1 : Fin 2 → ℝ)‖ = 1 := by simp [pi_norm_const]

-- `Icc 0 1` is the cube `[0,1]^d` in the pointwise order: `(1/2, 1)` lies in it and `(2, 0)`
-- does not.
example : ![1 / 2, 1] ∈ Icc (0 : Fin 2 → ℝ) 1 ∧ ![2, 0] ∉ Icc (0 : Fin 2 → ℝ) 1 := by
  refine ⟨⟨fun i => ?_, fun i => ?_⟩, fun h => ?_⟩
  · fin_cases i <;> norm_num
  · fin_cases i <;> norm_num
  · have := h.2 0
    norm_num at this

-- The classes are not empty: the identity is a signed-permutation fold of gain `1`.
example (d : ℕ) : (id : (Fin d → ℝ) → Fin d → ℝ) ∈ foldClass 1 := id_mem_foldClass_one

-- The approximation condition of `exists_foldClass_approx` has force: at `ε = 0` no map meets
-- it, since the cube is not empty and a norm is not negative.
example (d : ℕ) (F f : (Fin d → ℝ) → Fin d → ℝ) :
    ¬ ∃ δ < (0 : ℝ), ∀ x ∈ Icc (0 : Fin d → ℝ) 1, ‖F x - f x‖ ≤ δ := by
  rintro ⟨δ, hδ, h⟩
  have := h 0 ⟨le_rfl, zero_le_one⟩
  linarith [norm_nonneg (F 0 - f 0)]

-- A signed permutation with a sign, `(0 -1; 1 0)`, is one of the matrices `foldClass 1` allows:
-- the transposition of the two coordinates, with signs `(-1, 1)`.
example : ∃ (σ : Equiv.Perm (Fin 2)) (ε : Fin 2 → ℝ), (∀ i, ε i = 1 ∨ ε i = -1) ∧
    !![0, -1; 1, 0] = (1 : ℝ) • (Matrix.diagonal ε * σ.permMatrix ℝ) := by
  refine ⟨Equiv.swap 0 1, ![-1, 1], fun i => by fin_cases i <;> simp, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.diagonal_mul, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

-- The shear `(1 1; 0 1)` is not: its first row has two nonzero entries.
example : ¬ ∃ (σ : Equiv.Perm (Fin 2)) (ε : Fin 2 → ℝ), (∀ i, ε i = 1 ∨ ε i = -1) ∧
    !![1, 1; 0, 1] = (1 : ℝ) • (Matrix.diagonal ε * σ.permMatrix ℝ) := by
  intro h
  obtain ⟨P, ⟨hrow, -, -⟩, hP⟩ := (mem_signedPerms_iff 1 _).1 h
  rw [one_smul] at hP
  obtain ⟨j, -, hj⟩ := hrow 0
  have h0 := hj 0 (by rw [← hP]; simp)
  have h1 := hj 1 (by rw [← hP]; simp)
  exact absurd (h0.trans h1.symm) (by decide)

-- The general piecewise-affine class contains the zero map (one cell, the whole line, matrix 0).
example : (0 : (Fin 1 → ℝ) → Fin 1 → ℝ) ∈ pwaClass univ :=
  ⟨1, fun _ => univ, fun _ => 0, fun _ => 0, fun _ => isPolyhedron_univ, fun _ => mem_univ _,
    fun x _ => mem_iUnion.2 ⟨0, mem_univ x⟩, fun _ x _ => by simp⟩

-- The constraint on the matrices has force although cells may be degenerate: in dimension `1`
-- the zero map is in no `foldClass s` with `s ≠ 0`. On each cell it would be `x ↦ ±s x + b`,
-- which vanishes at one point only, and finitely many points do not cover `[0,1]`. So
-- `foldClass s` is a proper part of `pwaClass univ`, and the main theorem is not the corollary
-- in disguise.
example (s : ℝ) (hs : s ≠ 0) : (0 : (Fin 1 → ℝ) → Fin 1 → ℝ) ∉ foldClass s := by
  rintro ⟨n, C, A, b, -, hA, hcov, hF⟩
  choose σ ε hε hAeq using hA
  have hsub : Icc (0 : Fin 1 → ℝ) 1 ⊆
      range (fun k : Fin n => fun _ : Fin 1 => -b k 0 / (s * ε k 0)) := by
    intro x hx
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov hx)
    have h := congrFun (hF k x ⟨hx, hk⟩) 0
    have hσ : σ k = 1 := Subsingleton.elim _ _
    have hε0 : ε k 0 ≠ 0 := by rcases hε k 0 with h | h <;> simp [h]
    rw [hAeq k, hσ, Matrix.permMatrix_one, Matrix.mul_one] at h
    simp [Matrix.mulVec, dotProduct] at h
    refine ⟨k, funext fun i => ?_⟩
    rw [Subsingleton.elim i 0]
    field_simp
    linarith
  have hinf : (Icc (0 : Fin 1 → ℝ) 1).Infinite := by
    have h1 : ((fun t : ℝ => fun _ : Fin 1 => t) '' Icc 0 1).Infinite :=
      (infinite_image_iff fun a _ b _ h => congrFun h 0).2 (Icc_infinite zero_lt_one)
    refine h1.mono ?_
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨fun _ => ht.1, fun _ => ht.2⟩
  exact hinf ((finite_range _).subset hsub)

-- The gain in `exists_foldClass_approx` cannot be chosen before the target, already in dimension
-- `1`: for every gain `s` there is a continuous target, `x ↦ (|s| + 1) x` on `[0,1]`, that no
-- signed-permutation fold of gain `s` approximates with uniform error less than `1/2`; every such
-- fold is off by at least `1/2` somewhere. By `lipschitzOnWith_of_mem_foldClass` a fold of gain
-- `s` rises by at most `|s|` from `0` to `1`, and the target rises by `|s| + 1`. Error exactly
-- `1/2` can occur: at `s = 1` the fold `x ↦ x + 1/2` has it for the target `x ↦ 2 x`.
example (s : ℝ) : ∃ f : (Fin 1 → ℝ) → Fin 1 → ℝ, ContinuousOn f (Icc 0 1) ∧
    ∀ F ∈ foldClass s, ∃ x ∈ Icc (0 : Fin 1 → ℝ) 1, 1 / 2 ≤ ‖F x - f x‖ := by
  refine ⟨fun x => (|s| + 1) • x, by fun_prop, fun F hF => ?_⟩
  by_contra h
  push Not at h
  have h0 : (0 : Fin 1 → ℝ) ∈ Icc (0 : Fin 1 → ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : Fin 1 → ℝ) ∈ Icc (0 : Fin 1 → ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hL := lipschitzOnWith_iff_norm_sub_le.1 (lipschitzOnWith_of_mem_foldClass hF) h1 h0
  have hn1 : ‖(1 : Fin 1 → ℝ)‖ = 1 := by simp
  rw [sub_zero, hn1, mul_one, coe_nnNorm, Real.norm_eq_abs] at hL
  have hf : ‖(|s| + 1) • (1 : Fin 1 → ℝ) - (|s| + 1) • (0 : Fin 1 → ℝ)‖ = |s| + 1 := by
    rw [smul_zero, sub_zero, norm_smul, hn1, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have htri : ‖(|s| + 1) • (1 : Fin 1 → ℝ) - (|s| + 1) • (0 : Fin 1 → ℝ)‖ ≤
      ‖F 1 - (|s| + 1) • (1 : Fin 1 → ℝ)‖ + ‖F 1 - F 0‖ +
        ‖F 0 - (|s| + 1) • (0 : Fin 1 → ℝ)‖ := by
    have e : (|s| + 1) • (1 : Fin 1 → ℝ) - (|s| + 1) • (0 : Fin 1 → ℝ) =
        -(F 1 - (|s| + 1) • (1 : Fin 1 → ℝ)) + (F 1 - F 0) +
          (F 0 - (|s| + 1) • (0 : Fin 1 → ℝ)) := by
      abel
    rw [e]
    refine (norm_add₃_le).trans ?_
    rw [norm_neg]
  have ha := h 1 h1
  have hb := h 0 h0
  linarith

end Sanity

end MiscMath.Analysis
