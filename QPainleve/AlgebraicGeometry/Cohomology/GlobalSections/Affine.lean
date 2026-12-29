/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Derived.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Affine
import TauCeti.Algebra.Homology.DerivedCategory.TStructure

/-! # Derived global sections of acyclic sheaves on affine schemes -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits DerivedCategory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u v w

namespace AlgebraicGeometry.Scheme.Modules

variable (R : Type u) [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]

/-- The two models for global sections on the spectrum agree over the base ring. -/
def globalSectionsBaseSpecIso :
    globalSectionsBaseFunctor R (Spec (.of R)) ≅ moduleSpecΓFunctor (R := .of R) :=
  NatIso.ofComponents (fun M ↦ ((globalSectionsLinearEquivSectionsBaseTop R M).symm.trans
    M.globalSectionsModuleSpecΓLinearEquiv).toModuleIso) fun {M N} f ↦ by
      ext x
      exact (congrArg N.globalSectionsModuleSpecΓLinearEquiv
        (globalSectionsLinearEquivSectionsBaseTop_symm_apply R N
          (((globalSectionsBaseFunctor R _).map f) x))).trans
        ((f.globalSectionsModuleSpecΓLinearEquiv_naturality x).trans
          (congrArg ((moduleSpecΓFunctor (R := .of R)).map f)
            (congrArg M.globalSectionsModuleSpecΓLinearEquiv
              (globalSectionsLinearEquivSectionsBaseTop_symm_apply R M x)).symm))

@[simp↓] theorem globalSectionsBaseSpecIso_hom_app_apply (M : (Spec (.of R)).Modules)
    (x : Γ(M, ⊤)) :
    (globalSectionsBaseSpecIso R).hom.app M x = M.globalSectionsModuleSpecΓLinearEquiv x := by
  exact congrArg M.globalSectionsModuleSpecΓLinearEquiv
    (globalSectionsLinearEquivSectionsBaseTop_symm_apply R M x)

@[simp↓] theorem globalSectionsBaseSpecIso_inv_app_apply (M : (Spec (.of R)).Modules)
    (x : (moduleSpecΓFunctor (R := .of R)).obj M) :
    (globalSectionsBaseSpecIso R).inv.app M x =
      (M.globalSectionsModuleSpecΓLinearEquiv.symm x : Γ(M, ⊤)) := by
  exact globalSectionsLinearEquivSectionsBaseTop_apply R M _

variable [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} (ModuleCat.{u} R)]

private theorem isLE_derivedGlobalSections_single_of_acyclic (M : X.Modules)
    (h : ∀ k : ℕ, Subsingleton (Cohomology M (k + 1))) :
    ((derivedGlobalSections R X).obj ((singleFunctor X.Modules 0).obj M)).IsLE 0 := by
  let A := (derivedGlobalSections R X).obj ((singleFunctor X.Modules 0).obj M)
  refine (isLE_iff A 0).mpr fun i hi ↦ ?_
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hi.le
  cases k with
  | zero => omega
  | succ k =>
    refine IsZero.of_iso ?_ ((derivedGlobalSectionsHomologyIso R X _).app M)
    exact ModuleCat.isZero_iff_subsingleton.mpr (h k)

/-- For a sheaf with vanishing higher cohomology, derived global sections
in any single degree are computed by ordinary global sections. -/
def derivedGlobalSectionsSingleIsoOfAcyclic (M : X.Modules)
    (h : ∀ k : ℕ, Subsingleton (Cohomology M (k + 1))) (n : ℤ) :
    (derivedGlobalSections R X).obj ((singleFunctor X.Modules n).obj M) ≅
      (singleFunctor (ModuleCat R) n).obj ((globalSectionsBaseFunctor R X).obj M) := by
  let F := derivedGlobalSections R X
  let A := F.obj ((singleFunctor X.Modules 0).obj M)
  have := isLE_derivedGlobalSections_single_of_acyclic R M h
  let a := isoSingleFunctorHomology A 0 ≪≫ (singleFunctor (ModuleCat R) 0).mapIso
    ((derivedGlobalSectionsHomologyIso R X 0).app M ≪≫
      ((cohomologyZeroBaseLinearEquiv R X M).trans
        (globalSectionsLinearEquivSectionsBaseTop R M)).toModuleIso)
  exact F.mapIso (((singleFunctors X.Modules).shiftIso (-n) n 0 (neg_add_cancel n)).app M).symm ≪≫
    (F.commShiftIso (-n)).app _ ≪≫ (shiftFunctor _ (-n)).mapIso a ≪≫
    ((singleFunctors (ModuleCat R)).shiftIso (-n) n 0 (neg_add_cancel n)).app _

/-- The acyclic comparison carries derived maps to maps of ordinary sections. -/
@[reassoc (attr := simp)]
theorem derivedGlobalSectionsSingleIsoOfAcyclic_hom_naturality {M N : X.Modules}
    (hM : ∀ k : ℕ, Subsingleton (Cohomology M (k + 1)))
    (hN : ∀ k : ℕ, Subsingleton (Cohomology N (k + 1))) (n : ℤ) (f : M ⟶ N) :
    (derivedGlobalSections R X).map ((singleFunctor X.Modules n).map f) ≫
        (derivedGlobalSectionsSingleIsoOfAcyclic R N hN n).hom =
      (derivedGlobalSectionsSingleIsoOfAcyclic R M hM n).hom ≫
        (singleFunctor (ModuleCat R) n).map ((globalSectionsBaseFunctor R X).map f) := by
  let F := derivedGlobalSections R X
  let G := globalSectionsBaseFunctor R X
  let a := (singleFunctor X.Modules 0).map f
  have := isLE_derivedGlobalSections_single_of_acyclic R M hM
  have := isLE_derivedGlobalSections_single_of_acyclic R N hN
  let e (P : X.Modules) := ((cohomologyZeroBaseLinearEquiv R X P).trans
    (globalSectionsLinearEquivSectionsBaseTop R P)).toModuleIso
  have h : CommSq ((integerCoherentCohomologyFunctor R X 0).map f)
      (e M).hom (e N).hom (G.map f) := by
    constructor
    ext x
    exact (globalSectionsLinearEquivSectionsBaseTop_apply R N
      (cohomologyZeroBaseLinearEquiv R X N (cohomologyMapBaseLinear R X f 0 x))).trans
      ((cohomologyZeroBaseLinearEquiv_naturality R X f x).trans
        (congrArg (G.map f) (globalSectionsLinearEquivSectionsBaseTop_apply R M
          (cohomologyZeroBaseLinearEquiv R X M x)).symm))
  have h₀ := (CommSq.mk ((derivedGlobalSectionsHomologyIso R X 0).hom.naturality f)).vert_comp h
  have h₁ := (CommSq.mk (isoSingleFunctorHomology_hom_naturality (q := 0) (F.map a))).vert_comp
    ((singleFunctor (ModuleCat R) 0).map_commSq h₀)
  let t := (singleFunctors X.Modules).shiftIso (-n) n 0 (neg_add_cancel n)
  let u := (singleFunctors (ModuleCat R)).shiftIso (-n) n 0 (neg_add_cancel n)
  exact ((F.map_commSq (CommSq.mk (t.inv.naturality f))).vert_comp
    ((CommSq.mk ((F.commShiftIso (-n)).hom.naturality a)).vert_comp
      (((shiftFunctor _ (-n)).map_commSq h₁).vert_comp
        (CommSq.mk (u.hom.naturality (G.map f)))))).w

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

/-- The coefficient module on any section is recovered from degree
zero of derived global sections. -/
theorem nonempty_homology_derivedGlobalSections_iso_of_pushforward
    {K : DerivedCategory X.Modules}
    (s : Spec (.of R) ⟶ X) [s.IsOver (Spec (.of R))]
    (M : (Spec (.of R)).Modules)
    (e : K ≅ (singleFunctor X.Modules 0).obj ((pushforward s).obj M)) :
    Nonempty ((homologyFunctor (ModuleCat R) 0).obj ((derivedGlobalSections R X).obj K) ≅
      (moduleSpecΓFunctor (R := .of R)).obj M) := by
  let N := (pushforward s).obj M
  exact ⟨(homologyFunctor (ModuleCat R) 0).mapIso ((derivedGlobalSections R X).mapIso e) ≪≫
    (derivedGlobalSectionsHomologyIso R X 0).app N ≪≫
    ((cohomologyZeroBaseLinearEquiv R X N).trans
      (globalSectionsLinearEquivSectionsBaseTop R N)).toModuleIso ≪≫
    (pushforwardCompGlobalSectionsBaseIso (R := R) s).app M ≪≫
    (globalSectionsBaseSpecIso R).app M⟩

end AlgebraicGeometry.Scheme.Modules
