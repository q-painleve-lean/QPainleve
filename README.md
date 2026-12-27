# QPainleve

A Lean 4 library on q-Painlevé equations, built on
[Tau Ceti](https://github.com/TauCetiProject/TauCeti) and Mathlib.

QPainleve formalizes theory related to q-Painlevé equations. Its content follows the roadmaps in
[QPainleveRoadmap](https://github.com/q-painleve-lean/QPainleveRoadmap): each roadmap lays out a
cohesive body of mathematics related to q-Painlevé equations, and its README is the definitive
specification.

## Relation to Tau Ceti

QPainleve is downstream of Tau Ceti: it depends on Tau Ceti's `main` branch and follows its
updates. Mathlib comes in through Tau Ceti.

General theory that is not specific to q-Painlevé equations should preferably be formalized in
Tau Ceti. This is a guideline for writing QPainleve roadmaps.

## Main theorems

- **Toric models.** Every numbered anticanonical cycle on a smooth projective rational complex
  surface has a toric presentation:
  [`AlgebraicGeometry.Scheme.IdealSheafData.hasToricPresentation_of_anticanonical_cycle`](QPainleve/Geometry/Toric/Fan/Presentation/Induction.lean).
- **Torelli theorem.** For anticanonical pairs without internal (−2)-curves, a Picard isometry
  that matches the boundary components, intertwines the signed boundary periods and sends an
  ample class to an ample class is induced by an isomorphism of pairs:
  [`AlgebraicGeometry.Scheme.IdealSheafData.exists_pair_iso_of_root_free_signed_boundary_period`](QPainleve/AlgebraicGeometry/Curves/Node/Period/Torelli.lean)
  (and [`AlgebraicGeometry.Scheme.IdealSheafData.exists_pair_iso_of_root_free_signed_boundary_period_of_nef`](QPainleve/AlgebraicGeometry/Curves/Node/Period/Torelli.lean)
  for a nef boundary of square zero).
- **Cluster modular groups.** For a primitive, nef, square-zero anticanonical cycle of length n
  on a smooth projective rational complex surface, there is a toric seed on `Fin (12 - n)`
  whose signed and unsigned cluster modular groups (opposite groups) are isomorphic to the
  signed boundary isometries and the boundary rotations of the Picard lattice:
  [`QPainleve.SignedClusterModularGroup.exists_picardGroupEquivs_of_anticanonical_cycle`](QPainleve/SignedClusterModularGroup/Realization/Presentation/Anticanonical.lean).

## Building

```sh
lake exe cache get
lake build
```

## Merging

Workers submit independent PRs against `main`. See [AGENTS.md](AGENTS.md) for the
pre-push checks and review guidance. [tauceti.toml](tauceti.toml) lists the active review
rubrics under `[review]` and the required CI checks under `[merge]`.

Once every configured rubric approves the current head and CI passes,
[auto-merge.yml](.github/workflows/auto-merge.yml) enqueues eligible PRs. The merge queue
builds the combined commit before it lands. Changes outside `QPainleve/` (including workflows,
scripts, Lake configuration and repository instructions) require a human merge.
