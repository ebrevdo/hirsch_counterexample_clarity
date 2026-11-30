# The cleaned polynomial Hirsch manuscript in Lean

This package proves Theorem 1.1 of *A slightly simpler counterexample to the polynomial Hirsch conjecture.*. For every integer $k\ge1$ and every threshold $M$, it constructs a bounded convex polytope and an integer $N\ge M$ such that the polytope has at most $N^2$ facets and two vertices at edge distance at least $N^{k+1}$. The formal statement counts geometric facets and uses shortest-path distance in the graph of vertices and one-dimensional faces. [Journal manuscript](../pdf/a-self-contained-polynomial-hirsch-counterexample-journal.pdf) · [Formal statement](HirschJournal/MainStatement.lean) · [Proof](HirschJournal/Counterexample.lean)

The proof follows the journal manuscript's marking, scheduler, crossing, and capping arguments. All project proof sources are in this directory. Mathlib is the only direct dependency. The bibliography in the manuscript gives the provenance of the mathematical construction. [Dependency lock](lake-manifest.json)

The package also proves the two results in Appendix B. Theorem B.1 prescribes dimension and facet count and bounds every allowed face walk between sufficiently separated objective values. Corollary B.2 gives one family for a prescribed subpolynomial face dimension, uniformly in subsequent gap and cost exponents. [Statements](HirschJournal/PrescribedSizes.lean) · [Proofs](HirschJournal/SizeTheorem.lean)

## Verification

From this directory, with elan installed, run

```sh
lake exe cache get
./check.sh
```

The script builds with warnings treated as errors and checks the types of Theorem 1.1, Theorem B.1 and Corollary B.2 through the public import. It audits every local theorem's transitive axiom dependencies and the full module import graph. The permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`. The project declares no additional axioms. [Build script](check.sh) · [Audit](Audit.lean)

To use the theorem in Lean, write

```lean
import HirschJournal

example : HirschJournal.ManuscriptTheorem :=
  HirschJournal.polynomial_hirsch_counterexample
```

## Reading the proof

| Manuscript passage | Lean proof |
| --- | --- |
| §2, the floor and cap | A marked episode costs at least one break. Capping a system with $N$ disjoint episodes, each costing $D$ breaks, gives two vertices at distance at least $ND$. The cap needs at most three further facets. [Marked floor](HirschJournal/InitialFloor.lean) · [Geometric cap](HirschJournal/CapFromStages.lean) |
| §3, polygon crossings | The proof chooses the time bands, floors, polygon and scale. It identifies the actual window endpoints and charges a chord of the inner system to each participating outer segment. [Polygon construction](HirschJournal/GeometricStep.lean) · [Resource windows](HirschJournal/ResourceWindow.lean) · [Chord costs](HirschJournal/ProjectedCost.lean) |
| §4, the scheduler | The finite hierarchy installs child rows and affine outputs at each height. The completed scheduler serves the ordered probes with one driver. [Numerical hierarchy](HirschJournal/OrderedNumericTower.lean) · [Driver](HirschJournal/OrderedDriver.lean) · [Probe service](HirschJournal/TowerDriver.lean) |
| §5, numerical states | The common marking law supplies avoiding indices on the ordered grid. The numerical states and their label bounds are fixed before choosing the size of the recursive construction. [Ordered states](HirschJournal/NativeOrderedStates.lean) · [Uniform parameters](HirschJournal/AccuracyNumbers.lean) |
| Appendix A.1–A.4, gate probabilities | The structural survival estimate covers all merger rounds. For every structural history, the rank estimate applies to the two keys of the actual interior. [Coverage](HirschJournal/GateCoverage.lean) · [Survival](HirschJournal/GateSurvival.lean) · [Two-key estimate](HirschJournal/GateFinal.lean) |
| Appendix A.5, marking the terms | The descendant-first rule chooses bounded witness lists. At a good depth, paths in the finite table lift to the physical term with the same charges. The resulting marking has the required density, and its escape property holds at every depth. [Witnesses](HirschJournal/WitnessCompilation.lean) · [Lifting](HirschJournal/LiftNamedTest.lean) · [One-scale theorem](HirschJournal/SingleWindow.lean) |
| §6, counts and choice of scale | The proof counts the rows of the installed scheduler and bounds their ancestry. These estimates close the geometric recursion and give the facet and distance exponents of Theorem 1.1. [Row count](HirschJournal/OrderedRowCounts.lean) · [Geometric recursion](HirschJournal/GeometryFromTower.lean) · [Final bounds](HirschJournal/MainFromGeometry.lean) |
