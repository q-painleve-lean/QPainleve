/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.GlobalSections.Linear
public import TauCeti.AlgebraicGeometry.LineBundle.SectionLift
public import TauCeti.AlgebraicGeometry.Modules.Pullback.ClosedImmersion
import TauCeti.LinearAlgebra.LinearMap.Range

/-! # Pullback on global sections as a map over the base ring -/

public noncomputable section

open CategoryTheory AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (j : Y ⟶ X) (R : Type u) [CommRing R]
    [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))] [j.IsOver (Spec (.of R))]

/-- Pullback of global sections along a map over the base. -/
def pullbackGlobalSections (N : X.Modules) :
    Γ(N, ⊤) →ₗ[R] Γ((pullback j).obj N, ⊤) :=
  (j.isSectionLift_of_iso (Iso.refl ((pullback j).obj N))).linearMap R

@[simp] theorem pullbackGlobalSections_apply (N : X.Modules) (s : Γ(N, ⊤)) :
    j.pullbackGlobalSections R N s = j.pullbackSections N ⊤ s := by
  rw [pullbackGlobalSections, IsSectionLift.coe_linearMap, pullbackSectionsLE_top]
  rfl

/-- On an affine scheme restriction to a closed subscheme is surjective
on global sections of a quasi-coherent module. -/
theorem pullbackGlobalSections_surjective [IsClosedImmersion j] [IsAffine X]
    (N : X.Modules) [N.IsQuasicoherent] : Function.Surjective (j.pullbackGlobalSections R N) := by
  intro t
  obtain ⟨s, hs⟩ := j.pullbackSections_surjective_of_isClosedImmersion N (isAffineOpen_top X) t
  exact ⟨s, (j.pullbackGlobalSections_apply R N s).trans hs⟩

/-- Naturality over the base ring. -/
theorem pullbackGlobalSections_naturality {M N : X.Modules} (f : M ⟶ N) :
    ((pullback j).map f).globalSectionsMap R ∘ₗ j.pullbackGlobalSections R M =
      j.pullbackGlobalSections R N ∘ₗ f.globalSectionsMap R := by
  ext s
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Modules.Hom.globalSectionsMap_apply,
    Modules.Hom.globalSectionsMap_apply, pullbackGlobalSections_apply,
    pullbackGlobalSections_apply]
  exact j.pullbackSections_naturality M ⊤ f s

/-- Over an affine scheme, the range on sections of a restriction to a closed
subscheme is the image of the original range. Only the source must be
quasi-coherent. -/
theorem map_range_globalSectionsMap [IsClosedImmersion j] [IsAffine X]
    {M N : X.Modules} [M.IsQuasicoherent] (f : M ⟶ N) :
    (LinearMap.range (f.globalSectionsMap R)).map (j.pullbackGlobalSections R N) =
      LinearMap.range (((pullback j).map f).globalSectionsMap R) :=
  LinearMap.map_range_eq_range_of_comp_eq _ (j.pullbackGlobalSections_surjective R M)
    (j.pullbackGlobalSections_naturality R f)

variable {Z : Scheme.{u}} {p : X ⟶ Z} {q : Y ⟶ Z} (w : j ≫ p = q)

/-- Transition between the global sections of two restrictions to nested schemes.
The target uses the single restriction along `q`. -/
def pullbackGlobalSectionsOfEq (M : Z.Modules) :
    Γ((pullback p).obj M, ⊤) →ₗ[R] Γ((pullback q).obj M, ⊤) :=
  (j.isSectionLift_of_iso ((pullbackCompIsoOfEq w).app M)).linearMap R

theorem pullbackGlobalSectionsOfEq_apply (M : Z.Modules) (s : Γ((pullback p).obj M, ⊤)) :
    j.pullbackGlobalSectionsOfEq R w M s =
      ((pullbackCompIsoOfEq w).hom.app M).app ⊤
        (j.pullbackSections ((pullback p).obj M) ⊤ s) := by
  rw [pullbackGlobalSectionsOfEq, IsSectionLift.coe_linearMap, pullbackSectionsLE_top, Iso.app_hom]

/-- Pulling a section through a commutative triangle agrees with direct restriction. -/
@[simp] theorem pullbackGlobalSectionsOfEq_pullbackSections (M : Z.Modules) (s : Γ(M, ⊤)) :
    dsimp% only [Scheme.Hom.preimage_top]
      (j.pullbackGlobalSectionsOfEq R w M (p.pullbackSections M ⊤ s) =
        q.pullbackSections M ⊤ s) := by
  erw [pullbackGlobalSectionsOfEq_apply]
  have h := pullbackCompIsoOfEq_hom_app_pullbackSectionsLE w M ⊤ ⊤ (by simp) ⊤ (by simp) s
  erw [pullbackSectionsLE_top, pullbackSectionsLE_top, pullbackSectionsLE_top] at h
  exact h

private theorem pullbackGlobalSectionsOfEq_eq_comp (M : Z.Modules) :
    j.pullbackGlobalSectionsOfEq R w M =
      ((pullbackCompIsoOfEq w).hom.app M).globalSectionsMap R ∘ₗ
        j.pullbackGlobalSections R ((pullback p).obj M) := by
  ext s
  rw [pullbackGlobalSectionsOfEq_apply, LinearMap.comp_apply, Modules.Hom.globalSectionsMap_apply,
    pullbackGlobalSections_apply]

/-- The transition onto a closed subscheme of an affine scheme is surjective. -/
theorem pullbackGlobalSectionsOfEq_surjective [IsClosedImmersion j] [IsAffine X]
    (M : Z.Modules) [((pullback p).obj M).IsQuasicoherent] :
    Function.Surjective (j.pullbackGlobalSectionsOfEq R w M) := by
  rw [pullbackGlobalSectionsOfEq_eq_comp]
  exact ((pullbackCompIsoOfEq w).hom.app M).globalSectionsMap_bijective.surjective.comp
    (j.pullbackGlobalSections_surjective R _)

/-- Transition maps commute with the action of a morphism on the sections of
the two restrictions. -/
theorem pullbackGlobalSectionsOfEq_naturality {M N : Z.Modules} (f : M ⟶ N) :
    ((pullback q).map f).globalSectionsMap R ∘ₗ j.pullbackGlobalSectionsOfEq R w M =
      j.pullbackGlobalSectionsOfEq R w N ∘ₗ ((pullback p).map f).globalSectionsMap R := by
  rw [pullbackGlobalSectionsOfEq_eq_comp, pullbackGlobalSectionsOfEq_eq_comp,
    ← LinearMap.comp_assoc,
    ← Modules.Hom.globalSectionsMap_comp, ← (pullbackCompIsoOfEq w).hom.naturality,
    Functor.comp_map, Modules.Hom.globalSectionsMap_comp, LinearMap.comp_assoc,
    pullbackGlobalSections_naturality, LinearMap.comp_assoc]

end AlgebraicGeometry.Scheme.Hom
