# Working in QPainleve

Read [README.md](README.md) for the project layout and build instructions.

## Choose the work

- For new mathematics, read the relevant area README in
  [QPainleveRoadmap](https://github.com/q-painleve-lean/QPainleveRoadmap).
  It defines the target. Explain which target the PR advances, directly or as a
  prerequisite, and link it as
  `https://github.com/q-painleve-lean/QPainleveRoadmap/blob/main/QPainleveRoadmap/<Area>/README.md#<anchor>`.
- Refactoring, documenting or repairing existing code needs no new roadmap target.
  For a step in a larger refactor, explain the step and how it fits the plan.

## Keep PRs independent

- Start from current `origin/main` and target `main`. Keep one topic per PR.
  Separate mathematical changes from changes to tooling or repository policy.
- Never open a stacked PR, even as a draft or with a special label. If work
  depends on another PR, wait for that PR to land, then rebase or replay only
  the new work onto current `origin/main`. Targeting `main` while carrying
  another unmerged PR's commits or copied changes still counts as stacking.
- Before opening the PR, fetch `origin/main` and inspect both
  `git log --oneline origin/main..HEAD` and `git diff origin/main...HEAD`.
  Independent PRs may touch the same files or roadmap area.

## Check the mathematics

Use the active review rubrics in [tauceti.toml](tauceti.toml) under `[review]`.
Check each changed declaration before submitting finished work.

- **correctness** — Prove the full roadmap statement. Preserve the hypotheses
  and conclusions of `Suggested.lean` or prove a stronger result. No `sorry`
  or new axioms.
- **reuse** — Search QPainleve and the pinned Tau Ceti and Mathlib sources
  before adding a definition or lemma. Reuse existing results and APIs.
- **scope** — Keep the PR focused on one topic. Link new mathematics to a
  specific roadmap target and explain how it advances that target. Refactoring
  existing material needs no new target.
- **api-design** — Give reusable results clear public names and docstrings.
  Keep proof details private and avoid duplicate wrappers.
- **generality** — Use the natural assumptions for each result. Remove
  unnecessary restrictions introduced by a particular application.
- **placement** — Put declarations in the appropriate module and namespace
  under `QPainleve/`. Keep imports minimal.
- **naming** — Name theorems after their conclusions. Follow Mathlib terminology
  and nearby declarations. Keep new notation scoped and conventional.

## Before every push

Run from the repository root, including after review fixes or a rebase.

```sh
lake build --iofail && lake test && lake lint
```

Fix failures and rerun the checks. Keep the configured checks enabled.
If the scope guard flags intentional changes outside the library for human
merge, preserve those changes and report the guard result in the PR.
Do not claim that lint passed if the guard stopped it.

## Review and merge

- Address findings on the PR. If two findings conflict, link both and explain
  the conflict so the reviewers can resolve it.
- A worker's ability to review a branch grants no exception to the independent
  PR rule. For automatic queue admission, target `main` and wait for every
  configured rubric to approve the current head and the required CI checks
  in `[merge]` to pass. The CI `scope` check is separate from review rubrics.
- Changes to scripts, workflows, Lake configuration or repository instructions
  require human merge. Never bypass reviews or CI with an admin override.
