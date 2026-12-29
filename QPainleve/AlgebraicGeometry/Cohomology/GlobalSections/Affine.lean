/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.GlobalSections.SingleDegree
import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Affine

/-! # Derived global sections on affine schemes and along affine sections -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits DerivedCategory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u v w

namespace AlgebraicGeometry.Scheme.Modules

variable (R : Type u) [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- On an affine scheme derived global sections preserve single degrees
of quasi-coherent modules. -/
def derivedGlobalSectionsSingleIsoOfIsAffine [IsAffine X]
    (M : X.Modules) [M.IsQuasicoherent] (n : ℤ) :
    (derivedGlobalSections R X).obj ((singleFunctor X.Modules n).obj M) ≅
      (singleFunctor (ModuleCat R) n).obj ((globalSectionsBaseFunctor R X).obj M) :=
  derivedGlobalSectionsSingleIsoOfAcyclic R M (subsingleton_cohomology_succ_of_isAffine M) n

/-- Naturality of the affine comparison for quasi-coherent modules. -/
@[reassoc (attr := simp)]
theorem derivedGlobalSectionsSingleIsoOfIsAffine_hom_naturality [IsAffine X]
    {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent] (n : ℤ) (f : M ⟶ N) :
    (derivedGlobalSections R X).map ((singleFunctor X.Modules n).map f) ≫
        (derivedGlobalSectionsSingleIsoOfIsAffine R N n).hom =
      (derivedGlobalSectionsSingleIsoOfIsAffine R M n).hom ≫
        (singleFunctor (ModuleCat R) n).map ((globalSectionsBaseFunctor R X).map f) :=
  derivedGlobalSectionsSingleIsoOfAcyclic_hom_naturality R
    (subsingleton_cohomology_succ_of_isAffine M) (subsingleton_cohomology_succ_of_isAffine N) n f

/-- On homology in degree `n`, the affine comparison recovers ordinary sections. -/
@[reassoc (attr := simp↓ low)]
theorem homologyFunctor_map_derivedGlobalSectionsSingleIsoOfIsAffine_hom
    [IsAffine X] (M : X.Modules) [M.IsQuasicoherent] (n : ℤ) :
    (homologyFunctor _ n).map (derivedGlobalSectionsSingleIsoOfIsAffine R M n).hom ≫
        (singleFunctorCompHomologyFunctorIso _ n).hom.app _ =
      ((globalSectionsBaseFunctor R X).rightDerivedFunctorSingleSelfIso n).hom.app M :=
  homologyFunctor_map_derivedGlobalSectionsSingleIsoOfAcyclic_hom R M
    (subsingleton_cohomology_succ_of_isAffine M) n

/-- In degree zero the comparison is the canonical identification with ordinary sections. -/
@[reassoc (attr := simp↓)]
theorem homologyFunctor_map_derivedGlobalSectionsSingleIsoOfIsAffine_zero_hom
    [IsAffine X] (M : X.Modules) [M.IsQuasicoherent] :
    (homologyFunctor _ 0).map (derivedGlobalSectionsSingleIsoOfIsAffine R M 0).hom ≫
        (singleFunctorCompHomologyFunctorIso _ 0).hom.app _ =
      (derivedGlobalSectionsHomologyIso R X 0).hom.app M ≫
        ((cohomologyZeroBaseLinearEquiv R X M).trans
          (globalSectionsLinearEquivSectionsBaseTop R M)).toModuleIso.hom :=
  homologyFunctor_map_derivedGlobalSectionsSingleIsoOfAcyclic_zero_hom R M
    (subsingleton_cohomology_succ_of_isAffine M)

/-- Derived global sections of a quasi-coherent module on the affine base,
pushed forward along an affine morphism over that base, in any degree. -/
def derivedGlobalSectionsSinglePushforwardIso
    (s : Spec (.of R) ⟶ X) [IsAffineHom s] [s.IsOver (Spec (.of R))]
    (M : (Spec (.of R)).Modules) [M.IsQuasicoherent] (n : ℤ) :
    (derivedGlobalSections R X).obj ((singleFunctor X.Modules n).obj ((pushforward s).obj M)) ≅
      (singleFunctor (ModuleCat R) n).obj ((moduleSpecΓFunctor (R := .of R)).obj M) := by
  refine derivedGlobalSectionsSingleIsoOfAcyclic R ((pushforward s).obj M) ?_ n ≪≫
    (singleFunctor (ModuleCat R) n).mapIso
      ((pushforwardCompGlobalSectionsBaseIso (R := R) s).app M ≪≫
        (globalSectionsBaseSpecIso R).app M)
  intro k
  have := subsingleton_cohomology_succ_of_isAffine M k
  exact (s.cohomologyPushforwardBaseLinearEquivOfIsAffineHom R M (k + 1)).injective.subsingleton

/-- Maps of coefficients on an affine section induce the corresponding module maps. -/
@[reassoc (attr := simp)]
theorem derivedGlobalSectionsSinglePushforwardIso_hom_naturality
    (s : Spec (.of R) ⟶ X) [IsAffineHom s] [s.IsOver (Spec (.of R))]
    {M N : (Spec (.of R)).Modules} [M.IsQuasicoherent] [N.IsQuasicoherent] (n : ℤ) (f : M ⟶ N) :
    (derivedGlobalSections R X).map ((singleFunctor X.Modules n).map ((pushforward s).map f)) ≫
        (derivedGlobalSectionsSinglePushforwardIso R s N n).hom =
      (derivedGlobalSectionsSinglePushforwardIso R s M n).hom ≫
        (singleFunctor (ModuleCat R) n).map ((moduleSpecΓFunctor (R := .of R)).map f) := by
  let e := pushforwardCompGlobalSectionsBaseIso (R := R) s ≪≫ globalSectionsBaseSpecIso R
  unfold derivedGlobalSectionsSinglePushforwardIso
  rw [Iso.trans_hom, Iso.trans_hom, derivedGlobalSectionsSingleIsoOfAcyclic_hom_naturality_assoc,
    Category.assoc]
  exact congrArg (_ ≫ ·) ((singleFunctor (ModuleCat R) n).map_commSq
    (CommSq.mk (e.hom.naturality f))).w

/-- In degree `n`, the pushforward comparison recovers sections on the affine base. -/
@[reassoc (attr := simp↓ low)]
theorem homologyFunctor_map_derivedGlobalSectionsSinglePushforwardIso_hom
    (s : Spec (.of R) ⟶ X) [IsAffineHom s] [s.IsOver (Spec (.of R))]
    (M : (Spec (.of R)).Modules) [M.IsQuasicoherent] (n : ℤ) :
    (homologyFunctor _ n).map (derivedGlobalSectionsSinglePushforwardIso R s M n).hom ≫
        (singleFunctorCompHomologyFunctorIso _ n).hom.app _ =
      ((globalSectionsBaseFunctor R X).rightDerivedFunctorSingleSelfIso n).hom.app
        ((pushforward s).obj M) ≫
        (pushforwardCompGlobalSectionsBaseIso (R := R) s).hom.app M ≫
        (globalSectionsBaseSpecIso R).hom.app M := by
  let e := (pushforwardCompGlobalSectionsBaseIso (R := R) s).app M ≪≫
    (globalSectionsBaseSpecIso R).app M
  have h := (singleFunctorCompHomologyFunctorIso (ModuleCat R) n).hom.naturality e.hom
  dsimp only [Functor.comp_map, Functor.id_map] at h
  unfold derivedGlobalSectionsSinglePushforwardIso
  rw [Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc, h]
  exact homologyFunctor_map_derivedGlobalSectionsSingleIsoOfAcyclic_hom_assoc R
    ((pushforward s).obj M) _ n e.hom

/-- In degree zero the pushforward comparison identifies sections over the base
through the pushforward and spectrum comparisons. -/
@[reassoc (attr := simp↓)]
theorem homologyFunctor_map_derivedGlobalSectionsSinglePushforwardIso_zero_hom
    (s : Spec (.of R) ⟶ X) [IsAffineHom s] [s.IsOver (Spec (.of R))]
    (M : (Spec (.of R)).Modules) [M.IsQuasicoherent] :
    (homologyFunctor _ 0).map (derivedGlobalSectionsSinglePushforwardIso R s M 0).hom ≫
        (singleFunctorCompHomologyFunctorIso _ 0).hom.app _ =
      (derivedGlobalSectionsHomologyIso R X 0).hom.app ((pushforward s).obj M) ≫
        ((cohomologyZeroBaseLinearEquiv R X ((pushforward s).obj M)).trans
          (globalSectionsLinearEquivSectionsBaseTop R ((pushforward s).obj M))).toModuleIso.hom ≫
        (pushforwardCompGlobalSectionsBaseIso (R := R) s).hom.app M ≫
        (globalSectionsBaseSpecIso R).hom.app M := by
  rw [homologyFunctor_map_derivedGlobalSectionsSinglePushforwardIso_hom,
    rightDerivedFunctorSingleSelfIso_zero_hom_app_globalSectionsBaseFunctor]
  exact Category.assoc _ _ _

end AlgebraicGeometry.Scheme.Modules
