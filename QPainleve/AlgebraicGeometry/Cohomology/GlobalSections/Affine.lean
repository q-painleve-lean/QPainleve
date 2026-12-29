/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Derived.GlobalSections
public import QPainleve.AlgebraicGeometry.Cohomology.GlobalSections.Basic
import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Affine
public import QPainleve.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Acyclic

/-! # Derived global sections of acyclic sheaves on affine schemes -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits DerivedCategory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u v w

namespace AlgebraicGeometry.Scheme.Modules

variable (R : Type u) [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]

private theorem isZero_rightDerived_globalSectionsBaseFunctor_succ (M : X.Modules)
    (h : ∀ k : ℕ, Subsingleton (Cohomology M (k + 1))) (k : ℕ) :
    IsZero (((globalSectionsBaseFunctor R X).rightDerived (k + 1)).obj M) := by
  refine IsZero.of_iso ?_ ((rightDerivedGlobalSectionsBaseFunctorIso R X (k + 1)).app M)
  exact ModuleCat.isZero_iff_subsingleton.mpr (h k)

variable [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- For a sheaf with vanishing higher cohomology, derived global sections
in any single degree are computed by ordinary global sections. -/
def derivedGlobalSectionsSingleIsoOfAcyclic (M : X.Modules)
    (h : ∀ k : ℕ, Subsingleton (Cohomology M (k + 1))) (n : ℤ) :
    (derivedGlobalSections R X).obj ((singleFunctor X.Modules n).obj M) ≅
      (singleFunctor (ModuleCat R) n).obj ((globalSectionsBaseFunctor R X).obj M) :=
  (globalSectionsBaseFunctor R X).rightDerivedFunctorSingleIsoOfAcyclic n M
    (isZero_rightDerived_globalSectionsBaseFunctor_succ R M h)

/-- The acyclic comparison carries derived maps to maps of ordinary sections. -/
@[reassoc (attr := simp)]
theorem derivedGlobalSectionsSingleIsoOfAcyclic_hom_naturality {M N : X.Modules}
    (hM : ∀ k : ℕ, Subsingleton (Cohomology M (k + 1)))
    (hN : ∀ k : ℕ, Subsingleton (Cohomology N (k + 1))) (n : ℤ) (f : M ⟶ N) :
    (derivedGlobalSections R X).map ((singleFunctor X.Modules n).map f) ≫
        (derivedGlobalSectionsSingleIsoOfAcyclic R N hN n).hom =
      (derivedGlobalSectionsSingleIsoOfAcyclic R M hM n).hom ≫
        (singleFunctor (ModuleCat R) n).map ((globalSectionsBaseFunctor R X).map f) :=
  (globalSectionsBaseFunctor R X).rightDerivedFunctorSingleIsoOfAcyclic_hom_naturality n
    (isZero_rightDerived_globalSectionsBaseFunctor_succ R M hM)
    (isZero_rightDerived_globalSectionsBaseFunctor_succ R N hN) f

-- Match before evaluation at ⊤ simplifies, giving the degree-zero formulas priority.
/-- On homology in degree `n`, the acyclic comparison recovers ordinary sections. -/
@[reassoc (attr := simp↓ low)]
theorem homologyFunctor_map_derivedGlobalSectionsSingleIsoOfAcyclic_hom (M : X.Modules)
    (h : ∀ k : ℕ, Subsingleton (Cohomology M (k + 1))) (n : ℤ) :
    (homologyFunctor _ n).map (derivedGlobalSectionsSingleIsoOfAcyclic R M h n).hom ≫
        (singleFunctorCompHomologyFunctorIso _ n).hom.app _ =
      ((globalSectionsBaseFunctor R X).rightDerivedFunctorSingleSelfIso n).hom.app M :=
  (globalSectionsBaseFunctor R X).homologyFunctor_map_rightDerivedFunctorSingleIsoOfAcyclic_hom
    n M (isZero_rightDerived_globalSectionsBaseFunctor_succ R M h)

private theorem rightDerivedFunctorSingleSelfIso_zero_hom_app_globalSectionsBaseFunctor
    (M : X.Modules) :
    ((globalSectionsBaseFunctor R X).rightDerivedFunctorSingleSelfIso 0).hom.app M =
      (derivedGlobalSectionsHomologyIso R X 0).hom.app M ≫
        ((cohomologyZeroBaseLinearEquiv R X M).trans
          (globalSectionsLinearEquivSectionsBaseTop R M)).toModuleIso.hom := by
  let F := globalSectionsBaseFunctor R X
  have he : derivedGlobalSectionsHomologyIso R X 0 =
      F.rightDerivedFunctorHomologyIso 0 ≪≫ rightDerivedGlobalSectionsBaseFunctorIso R X 0 :=
    derivedGlobalSectionsHomologyIso_natCast R X 0
  rw [Functor.rightDerivedFunctorSingleSelfIso_zero_hom_app, he, Iso.trans_hom,
    NatTrans.comp_app]
  erw [Category.assoc]
  congr 1
  apply (cancel_epi (F.toRightDerivedZero.app M)).mp
  rw [IsIso.hom_inv_id]
  ext x
  exact ((globalSectionsLinearEquivSectionsBaseTop_apply R M _).trans
    ((cohomologyZeroBaseLinearEquiv_apply R X M _).trans
      ((congrArg (cohomologyZeroEquiv M)
        (rightDerivedGlobalSectionsBaseFunctorIso_hom_app_toRightDerivedZero_app R X M x)).trans
          ((cohomologyZeroEquiv M).apply_symm_apply x)))).symm

/-- In degree zero the comparison is the canonical identification with ordinary sections. -/
@[reassoc (attr := simp↓)]
theorem homologyFunctor_map_derivedGlobalSectionsSingleIsoOfAcyclic_zero_hom (M : X.Modules)
    (h : ∀ k : ℕ, Subsingleton (Cohomology M (k + 1))) :
    (homologyFunctor _ 0).map (derivedGlobalSectionsSingleIsoOfAcyclic R M h 0).hom ≫
        (singleFunctorCompHomologyFunctorIso _ 0).hom.app _ =
      (derivedGlobalSectionsHomologyIso R X 0).hom.app M ≫
        ((cohomologyZeroBaseLinearEquiv R X M).trans
          (globalSectionsLinearEquivSectionsBaseTop R M)).toModuleIso.hom := by
  rw [homologyFunctor_map_derivedGlobalSectionsSingleIsoOfAcyclic_hom,
    rightDerivedFunctorSingleSelfIso_zero_hom_app_globalSectionsBaseFunctor]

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

/-- Recover any coefficient module on a section from the cohomology in its
presentation degree. No acyclicity or quasi-coherence is required. -/
def homologyDerivedGlobalSectionsIsoOfPushforward {K : DerivedCategory X.Modules}
    (s : Spec (.of R) ⟶ X) [s.IsOver (Spec (.of R))]
    (M : (Spec (.of R)).Modules) {n : ℤ}
    (e : K ≅ (singleFunctor X.Modules n).obj ((pushforward s).obj M)) :
    (homologyFunctor (ModuleCat R) n).obj ((derivedGlobalSections R X).obj K) ≅
      (moduleSpecΓFunctor (R := .of R)).obj M :=
  (homologyFunctor (ModuleCat R) n).mapIso ((derivedGlobalSections R X).mapIso e) ≪≫
    ((globalSectionsBaseFunctor R X).rightDerivedFunctorSingleSelfIso n).app _ ≪≫
    (pushforwardCompGlobalSectionsBaseIso (R := R) s).app M ≪≫
    (globalSectionsBaseSpecIso R).app M

/-- On the presented single object, recovery is the usual comparison with ordinary
sections followed by the pushforward and spectrum identifications. -/
@[reassoc (attr := simp)]
theorem homologyDerivedGlobalSectionsIsoOfPushforward_hom_comp
    {K : DerivedCategory X.Modules} (s : Spec (.of R) ⟶ X) [s.IsOver (Spec (.of R))]
    (M : (Spec (.of R)).Modules) {n : ℤ}
    (e : K ≅ (singleFunctor X.Modules n).obj ((pushforward s).obj M)) :
    (homologyFunctor _ n).map ((derivedGlobalSections R X).map e.inv) ≫
        (homologyDerivedGlobalSectionsIsoOfPushforward R s M e).hom =
      ((globalSectionsBaseFunctor R X).rightDerivedFunctorSingleSelfIso n).hom.app
        ((pushforward s).obj M) ≫
        (pushforwardCompGlobalSectionsBaseIso (R := R) s).hom.app M ≫
        (globalSectionsBaseSpecIso R).hom.app M := by
  simp [homologyDerivedGlobalSectionsIsoOfPushforward]

/-- A map respecting the presentations acts on recovered coefficients by global sections. -/
@[reassoc]
theorem homologyDerivedGlobalSectionsIsoOfPushforward_hom_naturality
    {K L : DerivedCategory X.Modules} (s : Spec (.of R) ⟶ X) [s.IsOver (Spec (.of R))]
    {M N : (Spec (.of R)).Modules} {n : ℤ}
    (e : K ≅ (singleFunctor X.Modules n).obj ((pushforward s).obj M))
    (e' : L ≅ (singleFunctor X.Modules n).obj ((pushforward s).obj N))
    (f : K ⟶ L) (g : M ⟶ N)
    (h : f ≫ e'.hom = e.hom ≫ (singleFunctor X.Modules n).map ((pushforward s).map g)) :
    (homologyFunctor _ n).map ((derivedGlobalSections R X).map f) ≫
        (homologyDerivedGlobalSectionsIsoOfPushforward R s N e').hom =
      (homologyDerivedGlobalSectionsIsoOfPushforward R s M e).hom ≫
        (moduleSpecΓFunctor (R := .of R)).map g := by
  let a := (globalSectionsBaseFunctor R X).rightDerivedFunctorSingleSelfIso n
  let b := pushforwardCompGlobalSectionsBaseIso (R := R) s ≪≫ globalSectionsBaseSpecIso R
  exact (((derivedGlobalSections R X ⋙ homologyFunctor _ n).map_commSq (CommSq.mk h)).vert_comp
    ((CommSq.mk (a.hom.naturality ((pushforward s).map g))).vert_comp
      (CommSq.mk (b.hom.naturality g)))).w

end AlgebraicGeometry.Scheme.Modules
