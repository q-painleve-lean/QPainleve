/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.GlobalSections.Linear
public import QPainleve.AlgebraicGeometry.Modules.Sections.Finite
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Pushforward
import QPainleve.AlgebraicGeometry.Modules.Pullback.Cokernel
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Exact
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels

/-! # Quotients on global sections over a base ring -/

public noncomputable section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits hiding pullback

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

open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (j : Y ⟶ X) {M N : X.Modules} (f : M ⟶ N)
    (R : Type u) [CommRing R] [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
    [j.IsOver (Spec (.of R))] [IsAffine Y]
    [((pullback j).obj M).IsQuasicoherent] [((pullback j).obj N).IsQuasicoherent]

local notation "η" => Adjunction.unit (pullbackPushforwardAdjunction j)

/-- Restricting to an affine scheme carrying the cokernel preserves the
finite presentation of the quotient of sections over the base ring. -/
theorem finitePresentation_quotient_range_restriction [IsIso ((η).app (cokernel f))]
    (h : ((pushforward (X ↘ Spec (.of R))).obj (cokernel f)).IsFinitePresentation) :
    Module.FinitePresentation R (Γ((pullback j).obj N, ⊤) ⧸
      LinearMap.range (((pullback j).map f).globalSectionsMap R)) := by
  have : ((pushforward (Y ↘ Spec (.of R))).obj
      (cokernel ((pullback j).map f))).IsFinitePresentation := by
    rw [← comp_over j (Spec (.of R))]
    exact (SheafOfModules.isFinitePresentation (Spec (.of R)).ringCatSheaf).prop_of_iso
      (j.pushforwardCokernelPullbackIso f _) h
  have := finitePresentation_globalSections_of_isFinitePresentation_pushforward R
    (cokernel ((pullback j).map f))
  exact Module.FinitePresentation.of_equiv
    (((pullback j).map f).quotientRangeGlobalSectionsEquiv R).symm

/-- If restriction recovers the cokernel and its direct image is finite locally free,
the quotient of restricted sections by the image is finite projective over the base. -/
theorem finite_projective_quotient_range_restriction [IsIso ((η).app (cokernel f))]
    (h : isFiniteLocallyFree (Spec (.of R))
      ((pushforward (X ↘ Spec (.of R))).obj (cokernel f))) :
    Module.Finite R (Γ((pullback j).obj N, ⊤) ⧸
      LinearMap.range (((pullback j).map f).globalSectionsMap R)) ∧
    Module.Projective R (Γ((pullback j).obj N, ⊤) ⧸
      LinearMap.range (((pullback j).map f).globalSectionsMap R)) := by
  obtain ⟨hf, hp⟩ := finite_projective_globalSections_of_isFiniteLocallyFree_pushforward
    (R := R) (cokernel ((pullback j).map f)) (by
      rw [← comp_over j (Spec (.of R))]
      exact (isFiniteLocallyFree _).prop_of_iso (j.pushforwardCokernelPullbackIso f _) h)
  let e := (((pullback j).map f).quotientRangeGlobalSectionsEquiv R).symm
  exact ⟨Module.Finite.equiv e, Module.Projective.of_equiv e⟩

end AlgebraicGeometry.Scheme.Hom
