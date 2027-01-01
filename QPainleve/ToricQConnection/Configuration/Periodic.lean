/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.Surface.RelationNorm.Roots
public import QPainleve.ToricQConnection.Configuration.Stack

/-!
# Configurations with the period exclusions

The configuration stack for a prescribed normal class uses all norm-two
relations. The geometric condition on the chart is expressed using the
signed inverse periods and requires no chosen basis in the definition.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry
open QPainleve.Toric

namespace QPainleve.ToricQConnection

universe u

variable {N I : Type u} [AddCommGroup N] [Fintype I] (v : I → N)
    (d : (Fintype.linearCombination ℤ v).ker)

/-- The periodic configuration stack for the normal class d. The construction
makes sense before imposing the radical and primitivity conditions on d. -/
abbrev periodicConfigurationStack (k : Type u) [CommRing k]
    [Nonempty (Module.Basis (Fin 2) ℤ N)] (o : Orientation ℤ N (Fin 2)) :=
  configurationStack k o v d (relationRoots v)

end QPainleve.ToricQConnection
