/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Derived.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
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

/-- For a sheaf with vanishing higher cohomology, derived global sections
in any single degree are computed by ordinary global sections. -/
def derivedGlobalSectionsSingleIsoOfAcyclic (M : X.Modules)
    (h : ∀ k : ℕ, Subsingleton (Cohomology M (k + 1))) (n : ℤ) :
    (derivedGlobalSections R X).obj ((singleFunctor X.Modules n).obj M) ≅
      (singleFunctor (ModuleCat R) n).obj ((globalSectionsBaseFunctor R X).obj M) := by
  let F := derivedGlobalSections R X
  let A := F.obj ((singleFunctor X.Modules 0).obj M)
  have : A.IsLE 0 := by
    refine (isLE_iff A 0).mpr fun i hi ↦ ?_
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hi.le
    cases k with
    | zero => omega
    | succ k =>
      refine IsZero.of_iso ?_ ((derivedGlobalSectionsHomologyIso R X _).app M)
      exact ModuleCat.isZero_iff_subsingleton.mpr (h k)
  let a := isoSingleFunctorHomology A 0 ≪≫ (singleFunctor (ModuleCat R) 0).mapIso
    ((derivedGlobalSectionsHomologyIso R X 0).app M ≪≫
      ((cohomologyZeroBaseLinearEquiv R X M).trans
        (globalSectionsLinearEquivSectionsBaseTop R M)).toModuleIso)
  exact F.mapIso (((singleFunctors X.Modules).shiftIso (-n) n 0 (neg_add_cancel n)).app M).symm ≪≫
    (F.commShiftIso (-n)).app _ ≪≫ (shiftFunctor _ (-n)).mapIso a ≪≫
    ((singleFunctors (ModuleCat R)).shiftIso (-n) n 0 (neg_add_cancel n)).app _

/-- On an affine scheme derived global sections preserve single degrees
of quasi-coherent modules. -/
def derivedGlobalSectionsSingleIsoOfIsAffine [IsAffine X]
    (M : X.Modules) [M.IsQuasicoherent] (n : ℤ) :
    (derivedGlobalSections R X).obj ((singleFunctor X.Modules n).obj M) ≅
      (singleFunctor (ModuleCat R) n).obj ((globalSectionsBaseFunctor R X).obj M) :=
  derivedGlobalSectionsSingleIsoOfAcyclic R M (subsingleton_cohomology_succ_of_isAffine M) n

end AlgebraicGeometry.Scheme.Modules
