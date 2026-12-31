/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.GlobalSections.Linear
import Mathlib.Algebra.Exact.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Exact
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels

/-! # Quotients on global sections over a base ring -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Modules.Hom

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {M N : X.Modules} (f : M ⟶ N)

variable (R) [IsAffine X] [M.IsQuasicoherent] [N.IsQuasicoherent]

/-- A surjection of quasi-coherent modules on an affine scheme remains
surjective on global sections over the base ring. -/
theorem globalSectionsMap_surjective [Epi f] : Function.Surjective (f.globalSectionsMap R) := by
  simpa only [Function.Surjective, globalSectionsMap_apply] using
    f.app_surjective_of_epi_of_isAffineOpen ⊤ (isAffineOpen_top X)

/-- On an affine scheme a cokernel presentation remains exact on sections
viewed as modules over the base ring. -/
theorem exact_globalSectionsMap_cokernel_π :
    Function.Exact (f.globalSectionsMap R) ((cokernel.π f).globalSectionsMap R) := by
  intro s
  simp only [Set.mem_range, globalSectionsMap_apply]
  exact exact_app_of_isAffineOpen (ShortComplex.exact_cokernel f) ⊤ (isAffineOpen_top X) s

/-- The cokernel map on global sections has kernel the range of the original map. -/
theorem ker_globalSectionsMap_cokernel_π :
    LinearMap.ker ((cokernel.π f).globalSectionsMap R) =
      LinearMap.range (f.globalSectionsMap R) :=
  (f.exact_globalSectionsMap_cokernel_π R).linearMap_ker_eq

/-- Sections of the cokernel computed as the quotient by the actual range over
the base ring, without assuming that the original map is injective. -/
def quotientRangeGlobalSectionsEquiv :
    (Γ(N, ⊤) ⧸ LinearMap.range (f.globalSectionsMap R)) ≃ₗ[R] Γ(cokernel f, ⊤) :=
  (f.exact_globalSectionsMap_cokernel_π R).linearEquivOfSurjective
    ((cokernel.π f).globalSectionsMap_surjective R)

@[simp] theorem quotientRangeGlobalSectionsEquiv_mk (s : Γ(N, ⊤)) :
    f.quotientRangeGlobalSectionsEquiv R (Submodule.Quotient.mk s) =
      (cokernel.π f).app ⊤ s := by
  rw [quotientRangeGlobalSectionsEquiv, Function.Exact.linearEquivOfSurjective_apply]
  exact (cokernel.π f).globalSectionsMap_apply (R := R) s

end AlgebraicGeometry.Scheme.Modules.Hom
