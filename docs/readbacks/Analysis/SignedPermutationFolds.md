# Read-back: `Analysis/SignedPermutationFolds`

The blind read-backs of the advertised statements of universal approximation by
signed-permutation folds, produced as [`docs/READBACK.md`](../../READBACK.md) describes. Two
rounds, both current:

- **Round 2** renders the sixth statement, `lipschitzOnWith_of_mem_foldClass`, added after the
  first five had been read, together with the three definitions it reads.
- **Round 1** renders the first five statements and the three definitions. None of them has
  changed since.

## Round 2 (current for `lipschitzOnWith_of_mem_foldClass`), 2026-12-10

### What was sent

- **Taken from:** an uncommitted draft on branch `signed-permutation-folds`, based on `d4c0ea2`,
  on 2026-12-10. The SHA-256 of each stripped module exactly as sent is
  - `3c3e2858a90975896d0ebe3507005a8c0eb639003cf9e6ce47bce46f09b57436` for Module 1, the same
    file as in round 1;
  - `28f787c5c0675563d51540279afbb56b202d456207e42196b3a16c24c0fef62e` for Module 2.
- **Declaration:** `lipschitzOnWith_of_mem_foldClass`, from
  `MiscMath/Analysis/SignedPermutationFolds.lean`. Only what changed was sent; the five round-1
  statements were not.
- **Definitions:** `IsPolyhedron`, `pwaClass` and `foldClass`, unchanged since round 1.
- **The preamble:** Module 2 imports `Spec` and the Mathlib modules that give the norm on
  `Fin d → ℝ` and `LipschitzOnWith`. With the proof replaced by `sorry`, it was elaborated against
  the library before sending; the declaration as sent was checked, after normalising whitespace,
  against the source.
- **The prompt** was Part 2 of `READBACK.md`, verbatim, followed by the two stripped modules as
  unlabelled Lean blocks; SHA-256
  `6fd3b9693932b8023a135c2f5cffde40af04d0da702cdd6462a7aaa50cf8436d`. The agent's transcript
  shows it received exactly this text, and one further message: the harness's instruction on how
  to return its report.

### Who wrote it

`claude-opus-5-5` (Claude Opus 5.5), as a fresh subagent with no prior context, on 2026-12-10. It
made four tool calls, checked in its transcript:

- three ran in Mathlib's source and nowhere else: they read the definitions of
  `Equiv.Perm.permMatrix` and `PEquiv.toMatrix`, looked for the extended distance on function
  types, and checked the two `Real.Basic` import paths;
- one was the hand-back.

It opened no file of the repository outside Mathlib. Its hand-back is recorded below whole.

### What the comparison found

The rendering agrees with statement 6. For every `d`, every real `s` and every `F` in
`foldClass s`, and for all `x, y` in the cube, `max_i |F(x)_i - F(y)_i| ≤ |s| · max_i |x_i - y_i|`.
The rendering reads this, from Mathlib's source, off the extended sup distance on `Fin d → ℝ`. Its
renderings of the three definitions agree with round 1's.

It surfaced one point the roof had not made: at `s = 0` the statement forces `F` to be constant on
the whole cube, where the roof had said only that a map in `foldClass 0` is constant on each
cell's part of it. The roof's "How to read these statements" now says both. Its other edge cases
(`d = 0`, `s < 0`, nothing said off the cube) agree with the roof, and its example that the
hypothesis holds for every `d` and `s` (an affine map `x ↦ s x + b` on one cell) is correct.

No error of substance was found in the rendering.

### The rendering, verbatim

Read-back of the supplied Lean, rendered from the Lean alone. I opened only Mathlib sources, to settle three Mathlib conventions: the permutation-matrix convention (`Equiv.Perm.permMatrix` / `PEquiv.toMatrix`), the metric on `Fin d → ℝ` (`edist_pi_def`), and whether the import `Mathlib.Basic.Real.Basic` exists. It does exist in this Mathlib checkout, and `Mathlib.Data.Real.Basic` is now a deprecated re-export of it.

Notation: ℝ^d means the type of functions `Fin d → ℝ`, with vectors x = (x_0, …, x_{d−1}). The order on it is coordinatewise. So `Icc 0 1` in ℝ^d is the set {x : 0 ≤ x_i ≤ 1 for every i}, which is the unit cube [0,1]^d. The 0 and 1 there are the constant vectors.

---

**IsPolyhedron** (definition)

Binders: an implicit natural number d, and a set C ⊆ ℝ^d.

Meaning: C is a polyhedron when there exist:
- a natural number m,
- vectors a_0, …, a_{m−1} ∈ ℝ^d,
- reals c_0, …, c_{m−1},

such that C = {x ∈ ℝ^d : Σ_i a_{k,i} x_i ≤ c_k for every k < m}. In words, C is the solution set of finitely many non-strict linear inequalities.

*Edge cases:* m = 0 is allowed, and then C = ℝ^d. A row with a_k = 0 is allowed: it imposes nothing if c_k ≥ 0, and makes C = ∅ if c_k < 0. So ∅ and ℝ^d both count as polyhedra. Nothing requires C to be bounded, nonempty or full-dimensional, so a hyperplane counts (via a pair of opposite inequalities). When d = 0 the dot product is the empty sum 0.

---

**pwaClass** (definition)

Binders: an implicit natural number d, and a set M of d×d real matrices.

Meaning: pwaClass M is the set of all functions F : ℝ^d → ℝ^d for which there exist:
- a natural number n,
- sets C_0, …, C_{n−1} ⊆ ℝ^d,
- matrices A_0, …, A_{n−1} (d×d, real),
- vectors b_0, …, b_{n−1} ∈ ℝ^d,

such that all four of these hold:
1. every C_k is a polyhedron in the sense of IsPolyhedron above;
2. every A_k belongs to M;
3. [0,1]^d ⊆ C_0 ∪ … ∪ C_{n−1};
4. for every k and every x in both [0,1]^d and C_k, F(x) = A_k x + b_k. Here A_k x is the ordinary matrix–vector product, (A_k x)_i = Σ_j (A_k)_{ij} x_j.

*Edge cases:*
- F is unconstrained outside [0,1]^d.
- The pieces C_k may extend beyond the cube, may overlap, may be empty, and need not partition anything.
- Where two pieces overlap inside the cube, condition 4 forces both affine formulas to give the value F(x) there.
- Continuity of F is not stated as a separate requirement.
- The cube is nonempty for every d (for d = 0 it is the single point of ℝ^0), so n = 0 never satisfies condition 3, and n ≥ 1 in every witness.
- The b_k are arbitrary vectors.

---

**foldClass** (definition)

Binders: an implicit natural number d, and a real number s.

Meaning: foldClass s is pwaClass M_s, where M_s is the set of d×d real matrices A for which there exist:
- a permutation σ of {0, …, d−1},
- a function ε : {0, …, d−1} → ℝ with ε_i = 1 or ε_i = −1 for every i,

such that A = s · (diag(ε) · P_σ).

- P_σ is Mathlib's permutation matrix of σ, with (P_σ)_{ij} = 1 if j = σ(i) and 0 otherwise, so (P_σ x)_i = x_{σ(i)}.
- diag(ε) is the diagonal matrix with ε_0, …, ε_{d−1} on its diagonal.
- s · multiplies every entry by s.

So A has entry s·ε_i at position (i, σ(i)) and 0 elsewhere, and (A x)_i = s ε_i x_{σ(i)}. Since σ and ε range over all choices, M_s is exactly {s·Q : Q a d×d signed permutation matrix}.

Unfolded, F ∈ foldClass s means: there are finitely many (n ≥ 1) polyhedra C_k covering [0,1]^d, and for each k a permutation σ_k, signs ε_k ∈ {±1}^d and a vector b_k ∈ ℝ^d, such that for every x ∈ [0,1]^d ∩ C_k and every i,

  F(x)_i = s · ε_{k,i} · x_{σ_k(i)} + b_{k,i}.

The same s is used on every piece. σ_k, ε_k and b_k may differ from piece to piece.

*Edge cases:*
- s may be any real number. If s = 0, M_s contains only the zero matrix, so F must be piecewise constant on the pieces.
- s and −s give the same class, because ε absorbs the sign.
- If d = 0, M_s contains only the empty matrix, and every F : ℝ^0 → ℝ^0 belongs to foldClass s.

---

**lipschitzOnWith_of_mem_foldClass** (theorem)

Binders, all implicit and universally quantified, chosen in this order:
- a natural number d,
- a real number s,
- a function F : ℝ^d → ℝ^d.

Hypothesis: F ∈ foldClass s, as unfolded above.

Conclusion: F is Lipschitz on [0,1]^d with constant ‖s‖₊, the absolute value |s| taken as a nonnegative real. Literally: for all x, y ∈ [0,1]^d,

  edist(F(x), F(y)) ≤ |s| · edist(x, y),

with both sides read in the extended nonnegative reals [0, ∞].

This reading turns on Mathlib's metric on `Fin d → ℝ`. That is the product (sup) metric, edist(x, y) = max_i |x_i − y_i|, with the maximum over the empty index set equal to 0 when d = 0. Every distance involved is finite, so the statement is equivalent to

  max_i |F(x)_i − F(y)_i| ≤ |s| · max_i |x_i − y_i|  for all x, y ∈ [0,1]^d.

Both the domain and the codomain use the ℓ^∞ (sup) distance. The Euclidean distance is not used.

*Edge cases:*
- The conclusion concerns only points of the closed cube [0,1]^d and says nothing about F elsewhere.
- d = 0: the cube is a single point, every distance is 0, and the conclusion holds trivially for every F (all of which are in the class).
- s = 0: the conclusion says F takes one constant value on all of [0,1]^d.
- s < 0: the constant is |s|.
- The hypothesis is satisfiable for every d and s. For example, F(x) = s·x + b with any b ∈ ℝ^d is in the class: take n = 1, C_0 = ℝ^d (m = 0 inequalities), σ the identity and ε ≡ 1.
- No continuity, disjointness of pieces, boundedness of pieces or condition on s is assumed beyond what the class definition states.

### The Lean sent

Module 1: the same file as in round 1, below.

Module 2:

```lean
import MiscMath.Analysis.SignedPermutationFolds.Spec
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.EMetricSpace.Lipschitz

namespace MiscMath.Analysis

open Set SignedPermutationFolds

theorem lipschitzOnWith_of_mem_foldClass {d : ℕ} {s : ℝ} {F : (Fin d → ℝ) → Fin d → ℝ}
    (hF : F ∈ foldClass s) : LipschitzOnWith ‖s‖₊ F (Icc 0 1)

end MiscMath.Analysis
```

## Round 1 (current for the first five statements), 2026-12-10

### What was sent

- **Taken from:** an uncommitted draft on branch `signed-permutation-folds`, based on `75d0152`,
  on 2026-12-10. The SHA-256 of each stripped module exactly as sent is
  - `3c3e2858a90975896d0ebe3507005a8c0eb639003cf9e6ce47bce46f09b57436` for Module 1;
  - `92119c122a3ecb3cfb7636d157eee82f4a46466d9dbac30e9156f4d29db5baab` for Module 2.
- **Declarations:** `continuousOn_of_mem_pwaClass`, `dense_foldClass`, `exists_foldClass_approx`,
  `dense_pwaClass` and `mem_signedPerms_iff`, from `MiscMath/Analysis/SignedPermutationFolds.lean`.
- **Definitions:** `IsPolyhedron`, `pwaClass` and `foldClass`, from
  `MiscMath/Analysis/SignedPermutationFolds/Spec.lean`. They are the only project constants the
  statements reach.
- **The preamble:** Module 1 carries `Spec.lean`'s own imports. The roof imports the support
  modules that hold the proofs; Module 2 imports `Spec` in their place, with the Mathlib modules
  the statements need in order to parse (`C(·, ·)` and its topology, `![…]` notation, infinite
  intervals). Each declaration and definition as sent was checked, after normalising whitespace,
  against the source.
- **The prompt** was Part 2 of `READBACK.md`, verbatim, followed by the two stripped modules below
  as unlabelled Lean blocks; SHA-256
  `40e553b20f4e4a4962e4d41280d7dd04059aaa1406a7008776f68418608bada6`. The agent's transcript
  shows it received exactly this text, and one further message: the harness's instruction on how
  to return its report.

### Who wrote it

`claude-opus-5-5` (Claude Opus 5.5), as a fresh subagent with no prior context, on 2026-12-10. It
made five tool calls, checked in its transcript:

- four ran in Mathlib's source and nowhere else: one read the definition of
  `Equiv.Perm.permMatrix` and `PEquiv.toMatrix`, two read the topology and the metric on
  `C(X, Y)` for compact `X`, and one checked that both `Mathlib.Basic.Real.Basic` and
  `Mathlib.Data.Real.Basic` exist;
- one was the hand-back.

It opened no file of the repository outside Mathlib. Its hand-back is recorded below whole,
including its opening sentence and closing paragraph.

### What the comparison found

The rendering agrees with the informal statement clause by clause:

- **The definitions.** `IsPolyhedron` is a finite intersection of half-spaces, with `m = 0` giving
  the whole space and `a = 0` allowed. `pwaClass M` is the maps that agree on the cube, cell by
  cell, with affine maps whose matrices lie in `M`, over a finite cover of the cube by
  polyhedra. `foldClass s` takes those matrices to be `s ε_i x_{σ(i)}` row by row, with the
  permutation, the signs and the offset free per cell and `s` common to all cells.
- **`continuousOn_of_mem_pwaClass`:** continuity on the cube, for the subspace topology.
- **`dense_foldClass` and `dense_pwaClass`:** density in `C(K, ℝ^d)`, which the rendering reads,
  from Mathlib's source, as density for the uniform distance; `s` may vary with the element.
- **`exists_foldClass_approx`:** `s`, `F` and `δ` are chosen after `f` and `ε`, and the
  conclusion is `sup_{x ∈ K} ‖F x - f x‖ < ε`, strictly.
- **`mem_signedPerms_iff`:** both directions, with the entrywise conditions as in the source.

It surfaced one point the informal statement had left out: `foldClass s` is defined for every
real `s`, equals `foldClass (-s)` for `s < 0`, and at `s = 0` holds the maps constant on each
cell. The roof's "How to read these statements" now says so. Its other edge cases agree with what
the roof says and with its sanity checks — `d = 0`, where the density statements say only that
their sets are not empty, and a margin `δ` that could only be negative if the cube were empty —
or follow from the definitions directly: for an empty set of matrices `pwaClass` is empty and the
continuity statement says nothing, which no sanity check tests. (Corrected on 2026-12-10, after
an external review: this paragraph first said all three agreed with the sanity checks.)

No error of substance was found in the rendering.

### The rendering, verbatim

Read-back of the SignedPermutationFolds declarations (rendered blind from the supplied Lean only; I consulted the local Mathlib checkout solely to confirm the permutation-matrix convention and the topology on C(K, ℝ^d)).

**Notation used throughout.** For $d \in \mathbb N$, $\mathbb R^d$ means the functions $\{0,\dots,d-1\} \to \mathbb R$, with coordinatewise operations and the coordinatewise partial order. $Q = [0,1]^d$ is the closed order interval from the constant vector $0$ to the constant vector $1$, so $Q = \{x : 0 \le x_i \le 1 \text{ for all } i\}$. $Q$ is never empty; for $d = 0$ it is the single point of $\mathbb R^0$. "Matrix" means a real $d\times d$ matrix indexed by $\{0,\dots,d-1\}^2$, and $(Ax)_i = \sum_j A_{ij}x_j$. $\mathbb R^d$ carries the product topology, and its norm is Mathlib's: the sup norm $\|y\| = \max_i |y_i|$, equal to $0$ when $d=0$.

---

**IsPolyhedron** (definition). The binders are $d \in \mathbb N$ (implicit) and a set $C \subseteq \mathbb R^d$. $C$ is a polyhedron when there exist $m \in \mathbb N$, vectors $a_0,\dots,a_{m-1} \in \mathbb R^d$ and reals $c_0,\dots,c_{m-1}$ such that
$C = \{x \in \mathbb R^d : \sum_i a_{k,i} x_i \le c_k \text{ for every } k < m\}$.
*Edge cases:* $m = 0$ gives $C = \mathbb R^d$. The $a_k$ may be zero, so $\emptyset$ qualifies (take $a = 0$, $c < 0$). $C$ need not be bounded, nonempty or full-dimensional: hyperplanes and lower-dimensional faces qualify via pairs of opposite inequalities. Every such set is closed and convex.

---

**pwaClass** (definition). The binders are $d \in \mathbb N$ (implicit) and a set $M$ of real $d\times d$ matrices. pwaClass $M$ is a set of arbitrary functions $F:\mathbb R^d \to \mathbb R^d$, with no continuity or measurability assumed. $F$ belongs to it iff there exist:
- $n \in \mathbb N$;
- sets $C_0,\dots,C_{n-1} \subseteq \mathbb R^d$;
- matrices $A_0,\dots,A_{n-1}$;
- vectors $b_0,\dots,b_{n-1} \in \mathbb R^d$,

such that
(i) every $C_k$ is a polyhedron in the sense above;
(ii) every $A_k \in M$;
(iii) $Q \subseteq C_0 \cup \dots \cup C_{n-1}$;
(iv) for every $k$ and every $x \in Q \cap C_k$, $F(x) = A_k x + b_k$.

*Edge cases:*
- Nothing is required of $F$ outside $Q$.
- Pieces may overlap, be unbounded, empty or lower-dimensional. There is no disjoint-interiors condition.
- On an overlap inside $Q$ the affine formulas must agree, since both equal $F(x)$.
- Domain and codomain have the same dimension $d$.
- Because $Q \neq \emptyset$, $n \ge 1$ is forced. So if $M = \emptyset$ the class is empty.
- With $n=1$ and $C_0 = \mathbb R^d$, every map that agrees on $Q$ with one affine map $x \mapsto Ax+b$, $A \in M$, belongs.
- The offsets $b_k$ are unrestricted.
- For $d = 0$ the class is all functions if $M$ is nonempty (that is, $M$ = {the empty matrix}), and empty otherwise.

---

**foldClass** (definition). The binders are $d \in \mathbb N$ (implicit) and $s \in \mathbb R$, with no sign condition in the definition. foldClass $s$ is pwaClass $M_s$, where
$M_s = \{A : \exists$ a permutation $\sigma$ of $\{0,\dots,d-1\}$ and $\exists\, \varepsilon \in \mathbb R^d$ with every $\varepsilon_i \in \{1,-1\}$, such that $A = s\cdot(\mathrm{diag}(\varepsilon)\,P_\sigma)\}$.

$P_\sigma$ is Mathlib's permutation matrix: $(P_\sigma)_{ij} = 1$ if $j = \sigma(i)$ and $0$ otherwise. So $(P_\sigma x)_i = x_{\sigma(i)}$ and $(Ax)_i = s\,\varepsilon_i\,x_{\sigma(i)}$. Since $\sigma$ ranges over all permutations, $M_s$ does not depend on that convention.

So $F \in$ foldClass $s$ iff finitely many polyhedra $C_k$ cover $Q$ and, on each $Q\cap C_k$, $F(x)_i = s\,\varepsilon^{(k)}_i x_{\sigma_k(i)} + b_{k,i}$. The permutation $\sigma_k$, the sign vector $\varepsilon^{(k)}$ and the offset $b_k$ may differ from piece to piece. The scalar $s$ is common to all pieces.

*Edge cases:*
- $s = 0$: $M_0 = \{0\}$, so $F$ is constant on each $Q\cap C_k$.
- $s < 0$: $M_s = M_{|s|}$, because $\varepsilon \mapsto -\varepsilon$ permutes sign vectors.
- $d = 0$: $M_s$ is {the empty matrix} for every $s$.

---

**continuousOn_of_mem_pwaClass.** For every $d\in\mathbb N$, every set $M$ of real $d\times d$ matrices and every function $F:\mathbb R^d\to\mathbb R^d$ (all implicit): if $F \in$ pwaClass $M$ (unfolded above), then $F$ is continuous on $Q$. That is, the restriction of $F$ to $Q$ is continuous for the subspace topology on $Q$ and the product topology on $\mathbb R^d$.
*Edge cases:* Nothing is said about $F$ off $Q$. For $M = \emptyset$ the hypothesis cannot be satisfied, so the statement is vacuous for that $M$. For any nonempty $M$ it is satisfiable (one affine piece with $C_0 = \mathbb R^d$). For $d=0$ the statement is trivial.

---

**dense_foldClass.** For every $d \in \mathbb N$ (explicit):

Let $K$ be $Q$ as a topological space (subspace topology), and let $C(K,\mathbb R^d)$ be the space of continuous maps $K\to\mathbb R^d$. Let $S$ be the set of $g \in C(K,\mathbb R^d)$ for which there exist a real $s > 0$ and an $F \in$ foldClass $s$ with $g(x) = F(x)$ for every $x \in K$. The choice of $s$ and $F$ may depend on $g$.

Then $S$ is dense in $C(K,\mathbb R^d)$: its closure is the whole space.

The reading turns on the topology Mathlib puts on $C(K,\mathbb R^d)$. That is the compact-open topology; for compact $K$ it is the topology of uniform convergence, and Mathlib's metric on this space is the supremum distance, compatible with it. Under that topology the statement is equivalent to this: for every continuous $h: Q\to\mathbb R^d$ and every $\eta>0$ there is a $g \in S$ with $\sup_{x\in Q}\|g(x)-h(x)\|<\eta$.

Membership of $g$ in $S$, unfolded, means: some $s>0$, finitely many polyhedra covering $Q$, and per-piece permutations $\sigma_k$, sign vectors $\varepsilon^{(k)}$ and offsets $b_k$ with $g(x)_i = s\,\varepsilon^{(k)}_i x_{\sigma_k(i)} + b_{k,i}$ on $Q\cap C_k$.

*Edge cases:*
- $s$ may differ between elements of $S$, and there is no bound on $s$, the number of pieces or the offsets.
- For $d=0$, $C(K,\mathbb R^0)$ is a single point, and the statement then only asserts that $S$ is nonempty.

---

**exists_foldClass_approx.** The binders are:
- $d \in \mathbb N$ (implicit);
- an arbitrary function $f:\mathbb R^d\to\mathbb R^d$;
- the hypothesis that $f$ is continuous on $Q$ (in the sense above);
- a real $\varepsilon$, not the sign vectors of foldClass;
- the hypothesis $\varepsilon > 0$.

Conclusion: there exist a real $s > 0$, an $F \in$ foldClass $s$ and a real $\delta < \varepsilon$ such that for every $x \in Q$, $\|F(x) - f(x)\| \le \delta$, with the sup norm on $\mathbb R^d$. The witnesses $s$, $F$ and $\delta$ are chosen after $f$ and $\varepsilon$ and may depend on both.

Equivalently, $\sup_{x\in Q}\|F(x)-f(x)\| < \varepsilon$, a strict inequality.

*Edge cases:*
- $\delta$ is not required to be nonnegative. Because norms are $\ge 0$ and $Q\neq\emptyset$, any witness has $\delta \ge 0$ anyway.
- The values of $f$ and $F$ off $Q$ are irrelevant.
- For $d=0$ all norms are $0$ and the statement is trivial.

---

**dense_pwaClass.** For every $d\in\mathbb N$ (explicit), with $K$ and $C(K,\mathbb R^d)$ as in dense_foldClass:

Let $S'$ be the set of $g \in C(K,\mathbb R^d)$ for which there is an $F \in$ pwaClass(all real $d\times d$ matrices) with $g(x) = F(x)$ for all $x\in K$. Unfolded, $g$ is given on $Q$ by finitely many polyhedral pieces covering $Q$, each carrying an arbitrary affine map $x\mapsto A_kx+b_k$.

Then $S'$ is dense in $C(K,\mathbb R^d)$. The topology is the same as in dense_foldClass (compact-open, which here is uniform convergence).

*Edge cases:* There is no constraint on the linear parts. For $d=0$ the statement reduces to $S'\neq\emptyset$.

---

**mem_signedPerms_iff.** The binders are $d\in\mathbb N$ (implicit), $s\in\mathbb R$ (explicit) and a real $d\times d$ matrix $A$ (explicit). Both $s$ and $A$ are universally quantified outside the equivalence. The following two conditions are equivalent (↔, both directions):

- **(L)** There exist a permutation $\sigma$ of $\{0,\dots,d-1\}$ and $\varepsilon\in\mathbb R^d$ with every $\varepsilon_i\in\{1,-1\}$ such that $A = s\cdot\mathrm{diag}(\varepsilon)P_\sigma$, with $P_\sigma$ as in foldClass. That is, $A \in M_s$.
- **(R)** There exists a real $d\times d$ matrix $P$ such that:
  (a) every row $i$ has exactly one column $j$ with $P_{ij}\neq 0$;
  (b) every column $j$ has exactly one row $i$ with $P_{ij}\ne 0$;
  (c) every nonzero entry $P_{ij}$ equals $1$ or $-1$;
  and $A = s\cdot P$ (entrywise scalar multiple).

*Edge cases:*
- $P$ in (R) is just some matrix; for $s\neq0$ it is determined by $A$ as $A/s$.
- $s=0$: both sides say exactly $A = 0$. (L) is witnessed by $\sigma=\mathrm{id}$, $\varepsilon=1$, and (R) by $P=I$.
- $d=0$: both sides hold for the unique empty matrix.

---

The rendering above is the whole deliverable. I did not read the project's source file, its docstrings or its informal statement. One check on the preamble: the import `Mathlib.Basic.Real.Basic` does exist in the local Mathlib, as does `Mathlib.Data.Real.Basic`, so it does not affect the rendering.

### The Lean sent

Module 1:

```lean
import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Order.Interval.Set.Defs

namespace MiscMath.Analysis.SignedPermutationFolds

open Set

def IsPolyhedron {d : ℕ} (C : Set (Fin d → ℝ)) : Prop :=
  ∃ (m : ℕ) (a : Fin m → Fin d → ℝ) (c : Fin m → ℝ),
    C = {x | ∀ k, dotProduct (a k) x ≤ c k}

def pwaClass {d : ℕ} (M : Set (Matrix (Fin d) (Fin d) ℝ)) :
    Set ((Fin d → ℝ) → Fin d → ℝ) :=
  {F | ∃ (n : ℕ) (C : Fin n → Set (Fin d → ℝ)) (A : Fin n → Matrix (Fin d) (Fin d) ℝ)
      (b : Fin n → Fin d → ℝ),
      (∀ k, IsPolyhedron (C k)) ∧ (∀ k, A k ∈ M) ∧
      Icc 0 1 ⊆ ⋃ k, C k ∧
      ∀ k, ∀ x ∈ Icc 0 1 ∩ C k, F x = (A k).mulVec x + b k}

def foldClass {d : ℕ} (s : ℝ) : Set ((Fin d → ℝ) → Fin d → ℝ) :=
  pwaClass {A | ∃ (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℝ), (∀ i, ε i = 1 ∨ ε i = -1) ∧
    A = s • (Matrix.diagonal ε * σ.permMatrix ℝ)}

end MiscMath.Analysis.SignedPermutationFolds
```

Module 2:

```lean
import MiscMath.Analysis.SignedPermutationFolds.Spec
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Interval.Set.Infinite

namespace MiscMath.Analysis

open Set SignedPermutationFolds

theorem continuousOn_of_mem_pwaClass {d : ℕ} {M : Set (Matrix (Fin d) (Fin d) ℝ)}
    {F : (Fin d → ℝ) → Fin d → ℝ} (hF : F ∈ pwaClass M) : ContinuousOn F (Icc 0 1)

theorem dense_foldClass (d : ℕ) :
    Dense {g : C(Icc (0 : Fin d → ℝ) 1, Fin d → ℝ) |
      ∃ s > 0, ∃ F ∈ foldClass s, ∀ x : Icc (0 : Fin d → ℝ) 1, g x = F x}

theorem exists_foldClass_approx {d : ℕ} (f : (Fin d → ℝ) → Fin d → ℝ)
    (hf : ContinuousOn f (Icc 0 1)) (ε : ℝ) (hε : 0 < ε) :
    ∃ s > 0, ∃ F ∈ foldClass s, ∃ δ < ε, ∀ x ∈ Icc 0 1, ‖F x - f x‖ ≤ δ

theorem dense_pwaClass (d : ℕ) :
    Dense {g : C(Icc (0 : Fin d → ℝ) 1, Fin d → ℝ) |
      ∃ F ∈ pwaClass univ, ∀ x : Icc (0 : Fin d → ℝ) 1, g x = F x}

theorem mem_signedPerms_iff {d : ℕ} (s : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    (∃ (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℝ), (∀ i, ε i = 1 ∨ ε i = -1) ∧
      A = s • (Matrix.diagonal ε * σ.permMatrix ℝ)) ↔
    ∃ P : Matrix (Fin d) (Fin d) ℝ,
      ((∀ i, ∃! j, P i j ≠ 0) ∧ (∀ j, ∃! i, P i j ≠ 0) ∧
        ∀ i j, P i j ≠ 0 → P i j = 1 ∨ P i j = -1) ∧ A = s • P

end MiscMath.Analysis
```
