/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.RelationNorm.Roots
public import QPainleve.ToricQConnection.Configuration.Stack

/-!
# Configurations with the period exclusions

The configuration stack for a prescribed normal class uses all norm-two
relations. The geometric condition on the chart is expressed using the
signed inverse periods and requires no chosen basis in the definition.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Multiplicative TauCeti.SplitTorus
open QPainleve.CharacterTorus.Period QPainleve.Toric

namespace QPainleve.ToricQConnection

universe u w

variable {N I : Type u} [AddCommGroup N] [Fintype I] (v : I → N)
    (d : (Fintype.linearCombination ℤ v).ker)

/-- The periodic configuration stack for the normal class d. The construction
makes sense before imposing the radical and primitivity conditions on d. -/
abbrev periodicConfigurationStack (k : Type u) [CommRing k]
    [Nonempty (Module.Basis (Fin 2) ℤ N)] (o : Orientation ℤ N (Fin 2)) :=
  configurationStack k o v d (relationRoots v)

/-- Over any coefficient ring the conditions on the tuple are equivalent to
infinite order of q and avoidance of its powers by all roots at geometric points. -/
theorem admissible_relationRoots_iff {I N : Type*} [Fintype I] [AddCommGroup N]
    [Nonempty (Module.Basis (Fin 2) ℤ N)] (v : I → N)
    (d : (Fintype.linearCombination ℤ v).ker) {R : Type w} [CommRing R] (t : I → Rˣ) :
    Admissible d (relationRoots v) (periodMap v t) ↔
      ∀ (F : Type w) [Field F] [IsAlgClosed F] (f : R →+* F),
        let a := periodMap v (fun i ↦ Units.map f.toMonoidHom (t i))
        ¬ IsOfFinOrder (a (ofAdd d)) ∧
          ∀ α ∈ relationRoots v, a (ofAdd α) ∉ Subgroup.zpowers (a (ofAdd d)) := by
  rw [admissible_iff_geometric]
  refine forall_congr' fun F ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    forall_congr' fun f ↦ ?_
  rw [← periodMap_map, admissible_iff]
  rfl

end QPainleve.ToricQConnection
