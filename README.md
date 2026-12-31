# QPainleve

A Lean 4 library for q-Painlevé equations and transcendents.

We are working toward defining q-Painlevé transcendents via the Riemann–Hilbert
correspondence and studying their properties.

## Current goals

- Universal q-Painlevé transcendents
- The Riemann–Hilbert correspondence for toric q-connections
- q-Painlevé time evolution
- Moduli of stable filtered quantum torus modules

## Main results

- **Moduli of toric q-connections.** Stable ordered modules form a
  groupoid-valued pseudofunctor over the configuration stack. Arbitrary base
  change pulls back each filtration and flag step.
  [`stableFamily`](QPainleve/ToricQConnection/Moduli/Ordered/Stable.lean)
- **Toric models.** Every Looijenga pair admits a toric presentation.
  [`CyclePair.hasToricPresentation`](QPainleve/AlgebraicGeometry/LogCalabiYau/ToricModel/Induction.lean)
  ([`hasToricPresentation_of_anticanonical_cycle`](QPainleve/AlgebraicGeometry/LogCalabiYau/ToricModel/Induction.lean))
- **Torelli theorem.** For Looijenga pairs without internal (−2)-curves,
  an isometry of their Picard lattices is induced by an isomorphism of pairs
  if it matches the boundary classes, intertwines the signed boundary
  periods and sends an ample class to an ample class.
  For nef boundaries of square zero, the theorem holds without the ample-class hypothesis.
  [`CyclePair.exists_pairIso_of_root_free_signed_period`](QPainleve/AlgebraicGeometry/LogCalabiYau/Torelli/Basic.lean)
  and [`CyclePair.exists_pairIso_of_root_free_signed_period_of_nef`](QPainleve/AlgebraicGeometry/LogCalabiYau/Torelli/Basic.lean)
- **Cluster modular groups.** Let (Y, D) be a Looijenga pair whose boundary
  class is nef with self-intersection zero. If D has n components,
  the pair admits a toric seed with 12 − n vertices. The signed and unsigned
  cluster modular groups of this seed are anti-isomorphic to the signed boundary
  isometry group and the boundary rotation group of the Picard lattice of Y,
  respectively.
  [`CyclePair.exists_picardGroupEquivs`](QPainleve/SignedClusterModularGroup/Realization/Presentation/Anticanonical.lean)
  ([`exists_picardGroupEquivs_of_anticanonical_cycle`](QPainleve/SignedClusterModularGroup/Realization/Presentation/Anticanonical.lean))

## Relation to Tau Ceti

QPainleve tracks the `main` branch of [Tau Ceti](https://github.com/TauCetiProject/TauCeti)
and depends on Mathlib through Tau Ceti.

General theory that is not specific to q-Painlevé equations should preferably be
formalized in Tau Ceti.

## Building

```sh
lake exe cache get
lake build
```

## Development

[QPainleveRoadmap](https://github.com/q-painleve-lean/QPainleveRoadmap) tracks
what we plan to formalize. Each area's README is the mathematical specification
for that part of the library.

Open independent pull requests against `main`. For new mathematics, link to the
relevant roadmap section and explain how the change advances that work.

If you use an AI worker, you can give it the following prompt.

```text
/goal Keep submitting independent pull requests to QPainleve until the Lean
definition of q-Painlevé transcendents via the Riemann–Hilbert correspondence
is complete. Use the roadmap linked in README.md to choose the next step.
Follow the relevant area's README and link to the specific
roadmap section in each pull request. Each pull request will be reviewed.
Revise your work in response to feedback and push fixes to the same branch.
```

[tauceti.toml](tauceti.toml) lists the review rubrics under `[review]` and the
required CI checks under `[merge]`. Once every rubric approves the latest
commit and the required checks pass, the
[auto-merge workflow](.github/workflows/auto-merge.yml) adds eligible pull
requests to the merge queue. CI builds the combined changes before merging.

Changes to scripts, workflows, Lake configuration or repository instructions
require a manual merge. See [AGENTS.md](AGENTS.md) for local checks and
review guidelines.
