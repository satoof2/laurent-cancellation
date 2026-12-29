# From Group Rings to Laurent Cancellation

This Lean 4 library formalizes the common-coordinate theorem and its application to Laurent cancellation. Over an arbitrary base scheme $S$, write $T=\mathbb G_{m,S}$. Given an isomorphism $X \times_S T^2 \simeq Y \times_S T$, the construction produces a coordinate common to both presentations. Its fiber over $1$ gives $X \times_S T \simeq Y$. No affineness, reducedness or separation assumption on the schemes is required.

[Source repository](https://github.com/satoof2/laurent-cancellation)

## Build and use

Install Lean through elan. The project pins Lean and mathlib to v4.36.0. To build from a fresh clone, run

```sh
git clone https://github.com/satoof2/laurent-cancellation.git
cd laurent-cancellation
lake exe cache get
lake build LaurentCancellation
```

For the main results alone, import [Main](LaurentCancellation/Main.lean). The [root module](LaurentCancellation.lean) imports the full development, including the applications.

```lean
import LaurentCancellation.Main

open LaurentCancellation
#check common_coordinate
#check shortening_iff
```

## Guide to the proofs

The numbers follow the paper *From Group Rings to Laurent Cancellation*. Declaration names below are relative to the namespace `LaurentCancellation`.

| Paper | Lean entry points |
|---|---|
| Theorem 1.1 and Corollary 1.2 | [Main](LaurentCancellation/Main.lean) proves `common_coordinate`, `nonempty_iso_of_two_one` and `shortening_iff`. [BaseChange](LaurentCancellation/BaseChange.lean) treats base change with fixed choices of bases. |
| Lemma 2.1 and Proposition 2.2 | [Substitution](LaurentCancellation/Substitution.lean) and [NilLift](LaurentCancellation/NilLift.lean) handle nilpotents. [Affine](LaurentCancellation/Affine.lean) proves `laurentAlg_shortening_iff` via relative spectrum. |
| Lemmas 3.1 and 3.2 | [FiberDegree](LaurentCancellation/FiberDegree.lean) treats fiberwise degree. [ConnectedDescent](LaurentCancellation/ConnectedDescent.lean) proves `existsUnique_descend`. |
| Lemma 4.1 and Proposition 4.2 | [CrtMatrix](LaurentCancellation/CrtMatrix.lean) constructs a determinant-one matrix. [ArbitraryLines](LaurentCancellation/ArbitraryLines.lean) proves `proposition_4_2_arbitraryLines`. |
| Example 4.3 | [Degree35](LaurentCancellation/Degree35.lean) and [BundleIso](LaurentCancellation/BundleIso.lean) give the degree-35 calculation and explicit isomorphism. |
| Lemma 5.1 | [LogSystems](LaurentCancellation/LogSystems.lean) proves `trdeg_logRing`. [LogCanonical](LaurentCancellation/LogCanonical.lean) combines the dimension calculation and descent in `logCanonical_descent`. |
| Rank-one example in Section 5 | [RankOne](LaurentCancellation/RankOne.lean) proves stabilization. [RankOneObstruction](LaurentCancellation/RankOneObstruction.lean) proves `not_abstract_iso_of_not_congruent_pm_one` by an independent affine-cone argument for the specified twists. |

## Scope of the applications

**Proposition 4.2.** Given line bundles with the stated orders and power relations on their classes, Lean proves that the two products of punctured bundles are isomorphic over $U$. It also proves orbit equality after adjoining any number $s$ of zero entries, using $M \oplus I_s$. The calculation uses the units of the tensor monoid of line bundle classes. A class $x$ of finite order $m$ has inverse $x^{m-1}$. This proves both conclusions without computing the Picard group of $U$ or establishing existence of classes of prescribed orders.

**Lemma 5.1.** Smoothness of the hypersurface is expressed by the Jacobian condition away from the vertex of the affine cone. For the explicit smooth proper compactification with simple normal crossings boundary, the logarithmic canonical ring has transcendence degree $\kappa+1$ over $\mathbb C$. This gives logarithmic Kodaira dimension $\kappa$ for the pair. Independence of compactification is outside the formalization. The descent theorem starts with an isomorphism over $\mathbb C$ and proves compatibility with the projections via a projective automorphism preserving $U$. It includes the empty product.

## Verification

The recorded check covered 87 source modules and the root module. The axiom audit examined 5,260 constants and found only `propext`, `Classical.choice` and `Quot.sound`. Kernel replay passed for all 88 modules. These checks concern the Lean declarations. The table above identifies the corresponding statements in the paper.

To reproduce the full check on a Unix-like system with Python 3.11 or later, run `scripts/leanq final` once after fetching the dependencies. This builds the library, checks the root imports, runs the axiom audit and replays the modules. For a single proof, use a targeted build such as `lake build LaurentCancellation.ArbitraryLines`.
