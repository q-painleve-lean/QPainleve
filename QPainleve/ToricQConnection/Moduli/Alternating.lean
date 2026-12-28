/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Moduli.Sheaf
public import QPainleve.ToricQConnection.Filtration.Sheaf.Coboundary
public import QPainleve.AlgebraicGeometry.Modules.Twist.Oriented.Normalized

/-!
# Filtered actions in the alternating normalization

A square root of the period allows use of the alternating product.
The same period still acts on the graded quotients, so the boundary
sections must include the inverse parity power.
-/

public noncomputable section

open CategoryTheory MonoidalCategory Multiplicative TauCeti Module
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open QPainleve.IntegralTorus

namespace QPainleve.ToricQConnection.FilteredFibre

universe u

variable {Y : Scheme.{u}} {I : Type*}
    {N : Type} [AddCommGroup N] [Module.Free ℤ N] (o : Orientation ℤ N (Fin 2))
    (hN : finrank ℤ N = 2)
    {J : GrothendieckTopology Scheme.{u}} {G : Sheaf (J.over Y) GrpCat.{u + 1}}
    (χ : WeightEvaluation G (Multiplicative (Dual ℤ N)))
    (hJ : J ≤ Scheme.fpqcTopology) (hZ : Scheme.zariskiTopology ≤ J) (q u : Γ(Y, ⊤)ˣ)
    (hu : q = u ^ 2) (P : Sheaf.Torsor G)

attribute [local instance] QPainleve.IntegralTorus.dualDecidableEq

local notation "F" => Functor.onAdditiveWeights (WeightEvaluation.weightFunctor χ hJ hZ P)
local notation "a" => orientedFactor o hN q
local notation "b" => QuantumTorus.factorSet u (dualSkew o hN)
local notation "B" => alternatingSection o hN χ hJ hZ u P

variable [Fintype I] (v : I → N)
    (ev : ∀ i, χ.weightLine hJ hZ (ofAdd (o.intersectionForm (v i))) P ≅ 𝟙_ Y.Modules)
    (d : I → ℤ) (e : ℤ)

/-- The filtered fibre for the alternating multiplication, at the same period. -/
abbrev Alternating :=
  Filtration.Filtered (ιTwistedTotal F b) (fun m i ↦ m (v i)) q
    (fun i ↦ B (o.intersectionForm (v i)) (ev i)) d e

local notation "φ" => orientedSquareIso o hN F q u hu

/-- The alternating presentation gives exactly the groupoid of integral actions. -/
abbrev squareEquivalence :
    Alternating o hN χ hJ hZ q u P v ev d e ≌ FilteredFibre o hN χ hJ hZ q P v ev d e :=
  Filtration.Filtered.restrictEquivalence
    (show (twistedTotal F a).X ≅ (twistedTotal F b).X from
      ⟨(φ).hom.hom, (φ).inv.hom, congrArg Mon.Hom.hom (φ).hom_inv_id,
        congrArg Mon.Hom.hom (φ).inv_hom_id⟩)
    (fun m ↦ ((F).obj ⟨m⟩).globalSectionsSmul ↑(u ^ (-parity m)))
    (ι_orientedSquareIso_hom o hN F q u hu)
    (fun i ↦ normalized_orientedSquareIso o hN χ hJ hZ q u hu P _ (ev i))

end QPainleve.ToricQConnection.FilteredFibre
