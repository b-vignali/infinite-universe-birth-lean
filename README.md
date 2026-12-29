# How the expansion of space shapes order-invariant and Gibbs measures on sprinkled causal sets: Lean 4 proofs

This project proves in Lean 4 two theorems of the article
B. Vignali, *How the expansion of space shapes order-invariant and Gibbs measures on sprinkled
causal sets* (2026), https://doi.org/10.5281/zenodo.25733559
(version 1.0 had the title *How can an infinite universe be born?*).

## The result in simple words

Take an expanding universe whose space is flat and infinite, and scatter events in it at random, in
proportion to the volume of spacetime. Light and matter allow some events to influence others: this gives a
partial order, "the cause comes before the effect". Can these events be born **one at a time**, in a random
list `x₀, x₁, x₂, …`, if no event may come before one of its causes and if no causal order is preferred? The
second condition means: given the set of the first `k` events, all their causal orders are equally likely.
The law of such a list is called an *order-invariant measure* (Brightwell and Łuczak).

The list may leave some events out forever.

It depends on how the universe expands. If it expands too slowly, there is almost surely no such list: in
larger and larger finite sets of events, the place of the first event escapes to infinity. If light can travel
only a finite distance in the whole future, and the volume per unit of comoving space grows without bound, there is
one. For expansions that are nearly linear at late times, one number decides, the *birth blur*: there is a list
if and only if it is finite. For a general expansion the question is open.

## What is proved

The universe has the metric `-dt² + a(t)² |dx|²`, with `x` in `ℝ^d` and `d ≥ 1`. The function `a`
is positive and locally Lipschitz; it need not increase. The number `V(t)` is the
volume before the time `t` per unit of comoving space, `v = log V`, and `ℓ = V / a^(d+1)`. In the three theorems the
causal pasts have finite volume, and "almost surely" is meant for the random events.

| Lean theorem | Article | What is proved |
| --- | --- | --- |
| `UniverseBirth.no_first_event` | Theorem A | If time runs from `0` to `∞` and the derivative `a'` is essentially bounded at late times, then almost surely there is no order-invariant measure. Moreover, almost surely, the probability that the first event of a uniform causal order of a finite set `D`, which contains the causes of its elements, lies in a given bounded region tends to `0` as the number of elements of `D` grows, uniformly in `D`. |
| `UniverseBirth.birth_threshold` | Theorem B (1) | If the expansion is nearly linear at late times (Definition 1.3), then almost surely there is an order-invariant measure if and only if the birth blur, the integral of `ℓ² dv` over `v ≥ 0`, is finite, and in that case there is one for which every event is born. |
| `UniverseBirth.birth_of_horizon` | Theorem B (2) | If light travels only a finite comoving distance in the whole future (future horizon) and `V` tends to infinity, then almost surely there is an order-invariant measure for which every event is born. |

The proofs contain no `sorry` and use only the three standard axioms of Lean: `propext`, `Classical.choice` and
`Quot.sound`. The three `sorry` in `Challenge.lean` are deliberate: that file only states the theorems, and
`Solution.lean` proves them.

The library also proves that the random events exist (`exists_sprinkling`), and applies each theorem to an
expansion for which no hypothesis on `a` remains, always for `t > 0`: `a = 1` (`example_no_birth`, Theorem A) and `a = t`
(`example_threshold`, Theorem B (1), with an infinite birth blur) have almost surely no order-invariant
measure, and `a = e^t` (`example_birth`, Theorem B (2)) has almost surely one. So the theorems are not empty. No example with
a finite birth blur is formalized for Theorem B (1); on paper, `a = t log(e + t)` is one.

## What is not formalized

- The equivalent form of the hypothesis of Theorem B (1) in cosmic time, `|t a'/a - 1| ≤ C / log t` at late times.
- The criteria equivalent to a finite birth blur, such as the convergence of `∫ t dt / a²`.
- The other examples of the article, such as `a = t (log(e + t))^p`.
- All other results of the article, among them the volume theorem, every distribution of births, uniqueness,
  births in parallel, growing tori, uneven beginnings, bounded volume and scalar fields.
- The fact that the order used here is the causal order of the Lorentzian metric. The order is defined
  directly: `(t, x)` comes before `(t', x')` if `t ≤ t'` and `|x' - x| ≤ ∫ ds / a(s)` from `t` to `t'`.
  In the same way, the spacetime volume is defined as `a(t)^d dt dx`.

Several proofs differ from those of the article. For Theorem A and Theorem B (1), the article too follows the births
down under barriers. Here each step of this descent is proved directly, without the volume theorem of the article, and
Theorem B (1) needs no Brownian motion.

## How to read the statements

Read only [`Challenge.lean`](Challenge.lean): it contains all the definitions and the three
statements, and it uses Mathlib alone. [`Solution.lean`](Solution.lean) has the same statements with their proofs.
The library is in [`UniverseBirth/`](UniverseBirth):

| Folder | Content |
| --- | --- |
| `Basic` | definitions, Poisson processes, limits of uniform orders, examples |
| `OrderPolytope`, `LinearExtension` | volumes of order polytopes, contraction inequality for the first element |
| `Labeling`, `Volume` | increasing labelings of random events, volumes and concentration |
| `OneStep`, `Supersolution` | one step of the descent under a barrier, and the barriers |
| `NoFirstEvent` | Theorem A |
| `Horizon` | Theorem B (2) |
| `Threshold` | Theorem B (1): `Birth` for existence, `NoBirth` for nonexistence |

The outlines of the two long proofs are in `NoFirstEvent/Outline.lean` and `Threshold/Outline.lean`.

## How to verify

Install [elan](https://github.com/leanprover/elan), then run in this folder:

```text
lake exe cache get
lake build
```

`lake build` takes about 10 minutes on 4 cores, after the download of the Mathlib cache, on a machine with 16 GB
of memory. The versions are fixed: Lean 4.36.0, Mathlib v4.36.0, Tau Ceti
`d91980bdc255e6e50506be147ad9bcb88eb9fcc0`.

To check that the statements of `Solution.lean` are those of `Challenge.lean`, with the kernel of Lean and
two independent kernels (Linux, with `bubblewrap` installed):

```text
./scripts/verify-comparator.sh
```

This comparison passes, and the kernel of Lean, `nanoda` and `con-ron` accept the proofs. It takes about 8 minutes
and up to 8 GB of memory.

## Earlier work and credits

- **Order-invariant measures** come from G. Brightwell and M. Łuczak, *Order-invariant measures on causal sets*,
  Ann. Appl. Probab. 21 (2011), arXiv:0901.0240, and *Order-invariant measures on fixed causal sets*, Combin.
  Probab. Comput. 21 (2012), arXiv:0901.0242. The second article asks whether random events in a quadrant of the plane have
  one. For `d = 1` and `a(t) = t` the spacetime is this quadrant, up to a constant factor in the intensity, so
  Theorem A answers the question; it was first answered on paper in B. Vignali, *Who is
  born first? Limit shapes for uniform linear extensions of sprinkled causal sets* (2026),
  https://doi.org/10.5281/zenodo.25382129. The change of coordinates is not formalized here.
- **[Mathlib](https://github.com/leanprover-community/mathlib4)** provides the mathematics on which all this rests.
- **[Tau Ceti](https://github.com/TauCetiProject/tauceti)** (Apache 2.0) provides the existence of Poisson random
  measures, the Brunn–Minkowski inequality and McDiarmid's inequality. Other Lean
  libraries also prove the existence of Poisson processes.
- **Contraction inequality** (`UniverseBirth.contraction`): for finite orders, the inequality for the first element was also
  proved in Lean by I-Fei Chiang, *Proofs of the 1/3–2/3 Conjecture at Widths Three and Four* (13 December 2026),
  https://doi.org/10.5281/zenodo.25130210, in the dual form for the last element (`volume_filter_last`). That proof is by
  induction. The proof here is independent and uses the FKG inequality; no code was taken from that work.
- The scripts in `scripts/` and the workflow come from [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate).

To our knowledge, after a search dated 28 December 2026 (GitHub, arXiv, OpenAlex, Archive of Formal Proofs,
Mathlib), no other proof of these theorems has been checked by a proof assistant.

## Use of AI tools

The Lean code was written with an AI system (Claude Opus 5.6, Anthropic) under the direction and responsibility
of the author. The formal statements were compared with those of the article by separate sessions of the same
system. No human specialist has reviewed the formalization.

## How to cite

Please cite the article and this software (see [`CITATION.cff`](CITATION.cff)):

- B. Vignali, *How the expansion of space shapes order-invariant and Gibbs measures on sprinkled causal sets*,
  Zenodo (2026), https://doi.org/10.5281/zenodo.25733559.
- B. Vignali, *Lean 4 formalization of "How the expansion of space shapes order-invariant and Gibbs
  measures on sprinkled causal sets"*, version 1.0.1, Zenodo (2026),
  https://doi.org/10.5281/zenodo.25733561.

## Licence

Apache License 2.0, see [`LICENSE`](LICENSE).
