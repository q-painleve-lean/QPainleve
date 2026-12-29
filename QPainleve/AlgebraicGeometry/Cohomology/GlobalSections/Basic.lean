/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.Algebra.Homology.HomologicalComplex.Basic

/-! # Base-linear global sections and exactness of complexes of sections -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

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

/-- Base-linear global sections preserve finite limits, as checked on underlying sets. -/
instance : PreservesFiniteLimits (globalSectionsBaseFunctor R X) := by
  have : PreservesFiniteLimits (globalSectionsBaseFunctor R X ⋙ CategoryTheory.forget _) :=
    inferInstanceAs (PreservesFiniteLimits (sectionsFunctor (⊤ : X.Opens) ⋙
      CategoryTheory.forget _))
  exact preservesFiniteLimits_of_reflects_of_preserves _ (CategoryTheory.forget _)

/-- Passing from global functions to base scalars preserves and reflects exactness
of the complex of global sections. -/
theorem exactAt_map_globalSectionsBaseFunctor_iff {ι : Type*} {c : ComplexShape ι}
    (I : HomologicalComplex X.Modules c) (n : ι) :
    (((globalSectionsBaseFunctor R X).mapHomologicalComplex _).obj I).ExactAt n ↔
      (((sectionsFunctor (⊤ : X.Opens)).mapHomologicalComplex _).obj I).ExactAt n := by
  rw [Functor.mapHomologicalComplex_obj_exactAt_iff, Functor.mapHomologicalComplex_obj_exactAt_iff,
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact,
    ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
  rfl

end AlgebraicGeometry.Scheme.Modules
