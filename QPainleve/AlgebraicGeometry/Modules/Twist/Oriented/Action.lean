/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Twist.Oriented.Basic
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Action.Commutation
import QPainleve.CategoryTheory.GradedObject.Total.Action

/-! # The boundary operator on modules over a twisted character algebra -/

public noncomputable section

open CategoryTheory MonoidalCategory Multiplicative AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Module Opposite
open AlgebraicGeometry.Scheme.Modules.Filtration
open TauCeti TauCeti.AlgebraicGeometry

universe u

namespace QPainleve.IntegralTorus

variable {N : Type} [AddCommGroup N] [Module.Free ℤ N] (o : Orientation ℤ N (Fin 2))
    (hN : finrank ℤ N = 2)
    {Y : Scheme.{u}} {J : GrothendieckTopology Scheme.{u}} {G : Sheaf (J.over Y) GrpCat.{u + 1}}
    (χ : WeightEvaluation G (Multiplicative (Dual ℤ N)))
    (hJ : J ≤ Scheme.fpqcTopology) (hZ : Scheme.zariskiTopology ≤ J) (q : Γ(Y, ⊤)ˣ)
    (P : Sheaf.Torsor G)

attribute [local instance] dualDecidableEq
local notation "W" => fun P ↦ Functor.onAdditiveWeights (WeightEvaluation.weightFunctor χ hJ hZ P)
local notation "a" => orientedFactor o hN q
local notation "ι" => ιTwistedTotal ((W) P) a
local notation "A" => Mon.X (twistedTotal ((W) P) a)

/-- Every character line acts invertibly on every module over the
integral torus algebra, independently of any boundary conditions. -/
theorem isIso_weightAction (Z : Mod Y.Modules A) (m : Dual ℤ N) :
    IsIso (Mod.weightAction Z (ι m)) := by
  rw [Mod.weightAction_def]
  exact (Scheme.Modules.twist ((W) P) a).isIso_ιTotalMon_smul Z
    (add_neg_cancel m) (neg_add_cancel m)

/-- The operator of any boundary section multiplies by the same power of `q`
across the entire weight line, even in the absence of a local frame. -/
theorem boundary_operator (Z : Mod Y.Modules A) (v : N)
    (e : 𝟙_ Y.Modules ⟶ χ.weightLine hJ hZ (ofAdd (o.intersectionForm v)) P)
    (m : Dual ℤ N) :
    let b := Mod.operator Z (e ≫ ι (o.intersectionForm v))
    let L := χ.weightLine hJ hZ (ofAdd m) P
    (L ⊗ Z.X).globalSectionsSmul ↑(q ^ m v) ≫ L ◁ b ≫ Mod.weightAction Z (ι m) =
      Mod.weightAction Z (ι m) ≫ b := by
  exact Action.weightAction_operator_of_family Z (ι m) e (ι (o.intersectionForm v)) _
    (boundary o hN χ hJ hZ q P v m)

end QPainleve.IntegralTorus
