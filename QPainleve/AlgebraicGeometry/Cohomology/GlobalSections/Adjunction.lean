/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.GlobalSections.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.Tilde.Basic

/-! # The left adjoint to base-linear global sections -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]

/-- Pullback of the sheaf associated to a module on the affine base. -/
abbrev pullbackTilde : ModuleCat.{u} R ⥤ X.Modules :=
  tilde.functor (.of R) ⋙ pullback (X ↘ Spec (.of R))

local instance : (X ↘ Spec (.of R)).IsOver (Spec (.of R)) :=
    ⟨by rw [show (Spec (.of R) ↘ Spec (.of R)) = 𝟙 _ from Spec.map_id _, Category.comp_id]⟩

/-- Extension of scalars to the structure sheaf is left adjoint to global sections. -/
def pullbackTildeAdjunction : pullbackTilde R X ⊣ globalSectionsBaseFunctor R X :=
  (tilde.adjunction.comp (pullbackPushforwardAdjunction (X ↘ Spec (.of R)))).ofNatIsoRight
    (Functor.isoWhiskerLeft (pushforward (X ↘ Spec (.of R))) (globalSectionsBaseSpecIso R).symm ≪≫
      pushforwardCompGlobalSectionsBaseIso (R := R) (X ↘ Spec (.of R)))

/-- Compute the mate by the pullback and affine sheafification adjunctions. -/
theorem pullbackTildeAdjunction_homEquiv {M : ModuleCat.{u} R} {N : X.Modules}
    (f : (pullbackTilde R X).obj M ⟶ N) :
    (pullbackTildeAdjunction R X).homEquiv M N f =
      tilde.adjunction.homEquiv _ _
        ((pullbackPushforwardAdjunction (X ↘ Spec (.of R))).homEquiv _ _ f) ≫
        (globalSectionsBaseSpecIso R).inv.app _ ≫
        (pushforwardCompGlobalSectionsBaseIso (R := R) (X ↘ Spec (.of R))).hom.app N := by
  rw [pullbackTildeAdjunction, Adjunction.homEquiv_ofNatIsoRight_apply,
    Adjunction.comp_homEquiv]
  rfl

/-- The free module of rank one gives the structure sheaf. -/
def pullbackTildeSelfIso :
    (pullbackTilde R X).obj (ModuleCat.of R R) ≅ 𝟙_ X.Modules :=
  (pullback (X ↘ Spec (.of R))).mapIso (tildeSelf (R := .of R)) ≪≫
    pullbackObjUnitIso (X ↘ Spec (.of R))

@[reassoc]
lemma pullbackTildeSelfIso_hom :
    (pullbackTildeSelfIso R X).hom =
      (pullback (X ↘ Spec (.of R))).map (tildeSelf (R := .of R)).hom ≫
        (pullbackObjUnitIso (X ↘ Spec (.of R))).hom := by rfl

@[reassoc]
lemma pullbackTildeSelfIso_inv :
    (pullbackTildeSelfIso R X).inv =
      (pullbackObjUnitIso (X ↘ Spec (.of R))).inv ≫
        (pullback (X ↘ Spec (.of R))).map (tildeSelf (R := .of R)).inv := by rfl

end AlgebraicGeometry.Scheme.Modules
