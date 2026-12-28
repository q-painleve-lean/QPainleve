/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Twist.Oriented.Basic
public import QPainleve.AlgebraicGeometry.Modules.Twist.Oriented.ChangeRoot

/-! # The corrected alternating section on a torsor -/

public noncomputable section

open CategoryTheory MonoidalCategory Multiplicative TauCeti Module
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace QPainleve.IntegralTorus

universe u

variable {Y : Scheme.{u}}
    {N : Type} [AddCommGroup N] [Module.Free ℤ N] (o : Orientation ℤ N (Fin 2))
    (hN : finrank ℤ N = 2)
    {J : GrothendieckTopology Scheme.{u}} {G : Sheaf (J.over Y) GrpCat.{u + 1}}
    (χ : WeightEvaluation G (Multiplicative (Dual ℤ N)))
    (hJ : J ≤ Scheme.fpqcTopology) (hZ : Scheme.zariskiTopology ≤ J) (q u : Γ(Y, ⊤)ˣ)
    (hu : q = u ^ 2) (P : Sheaf.Torsor G)

attribute [local instance] QPainleve.IntegralTorus.dualDecidableEq

local notation "F" => Functor.onAdditiveWeights (WeightEvaluation.weightFunctor χ hJ hZ P)
local notation "b" => QuantumTorus.factorSet u (dualSkew o hN)
local notation "C" => normalized o hN χ hJ hZ q P

/-- The normalized boundary operator in the alternating algebra. -/
def alternatingSection (m : Dual ℤ N) (p : χ.weightLine hJ hZ (ofAdd m) P ≅ 𝟙_ Y.Modules) :
    𝟙_ Y.Modules ⟶ (twistedTotal F b).X :=
  globalSectionsSmul _ ↑(u ^ (-parity m)) ≫ p.inv ≫ ιTwistedTotal F b m

local notation "B" => alternatingSection o hN χ hJ hZ u P

/-- Explicit formula with the parity factor on the source of the section. -/
theorem alternatingSection_eq (m : Dual ℤ N)
    (p : χ.weightLine hJ hZ (ofAdd m) P ≅ 𝟙_ Y.Modules) :
    B m p = globalSectionsSmul _ ↑(u ^ (-parity m)) ≫ p.inv ≫ ιTwistedTotal F b m := by rfl

/-- Rescaling brings the integral section to the corrected alternating section. -/
@[reassoc (attr := simp)] theorem normalized_orientedSquareIso (m : Dual ℤ N)
    (p : χ.weightLine hJ hZ (ofAdd m) P ≅ 𝟙_ Y.Modules) :
    C m p ≫ (orientedSquareIso o hN F q u hu).hom.hom = B m p := by
  erw [alternatingSection_eq, normalized_def, Category.assoc, ι_orientedSquareIso_hom,
    globalSectionsSmul_naturality_assoc]
  rfl

/-- Changing the root carries the normalized boundary operator to the
normalized operator for the new root, including in characteristic two. -/
@[reassoc (attr := simp)] theorem alternatingSection_changeRoot (v : Γ(Y, ⊤)ˣ) (huv : u ^ 2 = v ^ 2)
    (m : Dual ℤ N) (p : χ.weightLine hJ hZ (ofAdd m) P ≅ 𝟙_ Y.Modules) :
    B m p ≫ (changeRoot o hN F huv).hom.hom = alternatingSection o hN χ hJ hZ v P m p := by
  have H := congrArg (fun e ↦ e.hom.hom) (orientedSquareIso_changeRoot o hN F huv _ rfl)
  erw [Iso.trans_hom, Mon.comp_hom] at H
  erw [← normalized_orientedSquareIso o hN χ hJ hZ _ u rfl, Category.assoc, H,
    normalized_orientedSquareIso]

/-- The inverse comparison recovers the integral section. -/
@[reassoc (attr := simp)] theorem alternatingSection_orientedSquareIso_inv (m : Dual ℤ N)
    (p : χ.weightLine hJ hZ (ofAdd m) P ≅ 𝟙_ Y.Modules) :
    B m p ≫ (orientedSquareIso o hN F q u hu).inv.hom = C m p := by
  rw [← normalized_orientedSquareIso o hN χ hJ hZ q u hu]
  let ψ := (Mon.forget _).mapIso (orientedSquareIso o hN F q u hu)
  exact (Category.assoc _ ψ.hom ψ.inv).trans
    ((congrArg (C m p ≫ ·) ψ.hom_inv_id).trans (Category.comp_id _))

/-- The inverse transition recovers the section for the preceding root. -/
@[reassoc (attr := simp)] theorem alternatingSection_changeRoot_inv (v : Γ(Y, ⊤)ˣ)
    (huv : u ^ 2 = v ^ 2) (m : Dual ℤ N)
    (p : χ.weightLine hJ hZ (ofAdd m) P ≅ 𝟙_ Y.Modules) :
    alternatingSection o hN χ hJ hZ v P m p ≫ (changeRoot o hN F huv).inv.hom = B m p := by
  rw [← Iso.symm_hom, changeRoot_symm, alternatingSection_changeRoot]

end QPainleve.IntegralTorus
