# Read-back: `Probability/PoissonTrialsFixedMean`

The renderings of this result's original read-back, before publication, were not kept; the
roof's `## Provenance` holds what survives of it. This file holds read-backs made since, produced
as [`docs/READBACK.md`](../../READBACK.md) describes.

## `bernExp_eq_integral_pi_bernoulliMeasure`, 2026-12-10

### Why it was read back

On the bump to Lean and Mathlib `v4.37.0-rc2`, Mathlib's standard linter set began to reject
numeric projections on subtypes. The statement's signature read `⟨p z.1, h0 z.1 z.2, h1 z.1 z.2⟩`
and now reads `⟨p z.val, h0 z.val z.property, h1 z.val z.property⟩`. The two elaborate to the
same term: the statement's type has the same hash and prints identically before and after.
The text changed, though, so it was read back.

### What was sent

Taken from the working tree on branch `bump-v4.37.0-rc2` at `4c63092` plus this edit: the
statement `bernExp_eq_integral_pi_bernoulliMeasure` and the two definitions it reads, `bernWt`
and `bernExp`, with docstrings, comments and the proof removed, their preambles (imports, `open`,
`variable`, namespace), and the brief of `docs/READBACK.md`. Nothing else.

### The rendering

Written by `claude-opus-5-5` (a fresh subagent), 2026-12-10, verbatim:

> **Supporting definitions (as used below)**
>
> Throughout, $\iota$ is an arbitrary type with decidable equality and $\mathbb{k}$ is an arbitrary commutative ring.
>
> - **bernWt** $(s, p, A)$: for a finite set $s \subseteq \iota$, a function $p : \iota \to \mathbb{k}$ and a finite set $A \subseteq \iota$, this is
>   $$\mathrm{bernWt}(s,p,A) = \Big(\prod_{i \in A} p_i\Big)\cdot \prod_{i \in s \setminus A} (1 - p_i).$$
>   $A$ is not required to be a subset of $s$. An empty product equals $1$.
> - **bernExp** $(s, p, g)$: for $s$ and $p$ as above and a function $g : \mathbb{N} \to \mathbb{k}$,
>   $$\mathrm{bernExp}(s,p,g) = \sum_{A \subseteq s} \Big(\prod_{i\in A} p_i\Big)\Big(\prod_{i\in s\setminus A}(1-p_i)\Big)\, g(|A|).$$
>   The sum runs over all $2^{|s|}$ subsets $A$ of $s$, the empty set and $s$ itself included.
>
> ---
>
> **bernExp_eq_integral_pi_bernoulliMeasure**
>
> *Binders, in order:*
> - an implicit type $\iota$ with decidable equality;
> - an implicit finite set $s$ of elements of $\iota$;
> - an implicit function $p : \iota \to \mathbb{R}$;
> - the hypothesis $h_0$: $0 \le p_i$ for every $i \in s$;
> - the hypothesis $h_1$: $p_i \le 1$ for every $i \in s$;
> - an explicit, arbitrary function $g : \mathbb{N} \to \mathbb{R}$, with no conditions on it.
>
> Here $\mathbb{k} = \mathbb{R}$. Nothing is assumed about $p$ off $s$.
>
> *Conclusion:* $\mathrm{bernExp}(s,p,g)$, i.e.
> $$\sum_{A\subseteq s}\Big(\prod_{i\in A}p_i\Big)\Big(\prod_{i\in s\setminus A}(1-p_i)\Big)g(|A|),$$
> equals a Bochner integral $\int g(N(\omega))\,d\mu(\omega)$, where:
> - **The space.** $\omega$ ranges over all functions from the subtype $\{x : x \in s\}$ (the elements of $s$, viewed as a finite type) to the Booleans $\{\text{true}, \text{false}\}$.
> - **The integrand.** $N(\omega)$ is the number of elements $z$ of $s$ with $\omega(z) = \text{true}$. It is the cardinality of the filter of the finite universe of the subtype. The integrand is $g(N(\omega))$.
> - **The measure.** $\mu$ is Mathlib's product measure $\mathrm{Measure.pi}$ of the coordinate measures. Coordinate $z$ gets Mathlib's `bernoulliMeasure true false q_z`.
>   - $q_z$ is the real number $p_{z}$ (the underlying element of $\iota$), packaged as an element of the unit interval $[0,1]$. The proofs $h_0$ and $h_1$ at that element show it lies there.
>   - By Mathlib's definition, `bernoulliMeasure x y q` is $q\,\delta_x + (1-q)\,\delta_y$, with $1-q$ being the unit-interval reflection of $q$. So coordinate $z$ gives mass $p_z$ to **true** and mass $1-p_z$ to **false**.
>   - $\mu$ is therefore the law of independent coordinates, with coordinate $z$ equal to true with probability $p_z$.
> - **The equality.** It is an equality of real numbers.
>
> *Edge cases:*
> - **$s = \emptyset$.** The hypotheses are vacuous. The left side is $1\cdot 1\cdot g(0) = g(0)$. The space of functions from the empty subtype to Bool has exactly one point, and the empty product measure is the Dirac mass there. So the right side is $g(0)$.
> - **$p_i \in \{0,1\}$.** This is allowed, and some coordinate measures are then Dirac masses.
> - **Values of $p$ outside $s$.** These are unconstrained and appear on neither side.
> - **$g$.** It is arbitrary: unbounded, negative or constant are all allowed.
> - **Integral junk value.** The Bochner integral would return $0$ for a non-integrable integrand. That case does not arise here: the space is finite, every function on it is measurable (Bool carries the discrete σ-algebra), and the measure is finite. So the integral is a genuine finite sum.
> - **Satisfiability.** The hypotheses can hold together, for example with $p \equiv \tfrac12$. The statement is not vacuous.
> - **Use of $h_0$ and $h_1$.** They do two things: they let the coordinate measures be formed at all, and they are the only restriction on $p$.

### What the comparison found

The rendering agrees with what the roof and `Bridge.lean` claim for this statement: that the
model `bernExp` is the integral of `g` of the number of successes against the product of
independent Bernoulli measures on `Bool`, each with its own parameter. Its one reading that turns
on Mathlib, that `bernoulliMeasure true false q` gives mass `q` to `true`, was checked against
Mathlib's definition (`toNNReal p • dirac x + toNNReal (σ p) • dirac y`). It surfaced nothing new.
