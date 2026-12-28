/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Step
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Joint separation on geometric fibres

The intersection is recomputed on the fibre. Separation of the
individual filtrations is a stronger condition when there is at least
one ray.
-/

public noncomputable section

open CategoryTheory QPainleve

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {Y T : Scheme.{u}} {I : Type*} {M : Y.Modules}

/-- All steps of all filtrations have zero common intersection on every
geometric fibre. -/
def JointlySeparated (P : I → ℤ → Subobject M) : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] (x : Spec (.of K) ⟶ Y),
    (⨅ i, ⨅ n, pulled x (P i n)) = ⊥

variable {P : I → ℤ → Subobject M}

theorem jointlySeparated_iff : JointlySeparated P ↔
    ∀ {K : Type u} [Field K] [IsAlgClosed K] (x : Spec (.of K) ⟶ Y),
      (⨅ i, ⨅ n, pulled x (P i n)) = ⊥ := by rfl

theorem JointlySeparated.baseChange (h : JointlySeparated P) (f : T ⟶ Y) :
    JointlySeparated (fun i n ↦ pulled f (P i n)) := by
  intro K _ _ x
  apply (Subobject.mapIsoToOrderIso ((pullbackComp x f).app M)).injective
  rw [OrderIso.map_iInf, OrderIso.map_bot, ← h (x ≫ f)]
  exact iInf_congr fun i ↦ pulled_comp_iInf x f (P i)

theorem JointlySeparated.mapIso {N : Y.Modules} (h : JointlySeparated P) (e : M ≅ N) :
    JointlySeparated (fun i n ↦ Subobject.mapIsoToOrderIso e (P i n)) := by
  intro K _ _ x
  simp only [pulled_mapIso, ← OrderIso.map_iInf, h x, map_bot]

theorem JointlySeparated.shift (h : JointlySeparated P) (a : I → ℤ) :
    JointlySeparated (shiftSteps a P) := by
  intro K _ _ x
  rw [← h x]
  refine iInf_congr fun i ↦ ?_
  simp only [shiftSteps_apply]
  exact Equiv.iInf_comp (g := fun n ↦ pulled x (P i n)) (Equiv.addRight (a i))

/-- Separation on a single ray at every geometric point suffices for
separation of the entire family. -/
theorem jointlySeparated_of_ray (i : I)
    (hi : ∀ {K : Type u} [Field K] [IsAlgClosed K] (x : Spec (.of K) ⟶ Y),
      (⨅ n, pulled x (P i n)) = ⊥) : JointlySeparated P := by
  intro K _ _ x
  exact bot_unique (iInf_le_of_le i (hi x).le)

/-- Individual universal separation implies joint geometric separation
for a nonempty family. -/
theorem StepConditions.jointlySeparated [Nonempty I] (h : StepConditions P) :
    JointlySeparated P := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact jointlySeparated_of_ray i (fun x ↦ h.separated x i)

end AlgebraicGeometry.Scheme.Modules.Filtration
