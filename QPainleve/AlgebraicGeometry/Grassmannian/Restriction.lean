/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Grassmannian.AffineQuotient
public import QPainleve.AlgebraicGeometry.Modules.Sections.Pullback
import TauCeti.LinearAlgebra.LinearMap.Range

/-!
# Grassmannian points on a restriction carrying the quotient

For a map whose cokernel is supported scheme-theoretically on an affine
closed subscheme, restrict the map and take the range on sections. The rank
of the quotient is tested by the original direct image over the base.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Limits hiding pullback
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y S : Scheme.{u}} (j : Y ⟶ X) {M N : X.Modules} (f : M ⟶ N)

local notation "η" => Adjunction.unit (pullbackPushforwardAdjunction j)

/-- If restriction recovers the cokernel, then its rank condition over any
base can be tested using the restricted presentation. -/
theorem isVectorBundleOfRank_pushforward_cokernel_pullback_iff (p : X ⟶ S)
    [IsIso ((η).app (cokernel f))] (k : ℕ) :
    isVectorBundleOfRank S k ((pushforward (j ≫ p)).obj (cokernel ((pullback j).map f))) ↔
      isVectorBundleOfRank S k ((pushforward p).obj (cokernel f)) := by
  let e := asIso ((η).app (cokernel f)) ≪≫
    (pushforward j).mapIso (PreservesCokernel.iso (pullback j) f)
  exact ((isVectorBundleOfRank S k).prop_iff_of_iso
    ((pushforward p).mapIso e ≪≫ (pushforwardComp j p).app _)).symm

variable (R : Type u) [CommRing R] [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
    [j.IsOver (Spec (.of R))] [IsAffine Y]
    [((pullback j).obj M).IsQuasicoherent] [((pullback j).obj N).IsQuasicoherent]
    {k : ℕ}

/-- The Grassmannian point on an affine restriction carrying the quotient.
Only the restricted modules need to be quasi-coherent. -/
def restrictionGrassmannian [IsIso ((η).app (cokernel f))]
    (h : isVectorBundleOfRank (Spec (.of R)) k
      ((pushforward (X ↘ Spec (.of R))).obj (cokernel f))) :
    Module.Grassmannian R Γ((pullback j).obj N, ⊤) k :=
  ((pullback j).map f).rangeGrassmannian R (by
    rw [← comp_over j (Spec (.of R)), j.isVectorBundleOfRank_pushforward_cokernel_pullback_iff]
    exact h)

@[simp] theorem restrictionGrassmannian_toSubmodule [IsIso ((η).app (cokernel f))]
    (h : isVectorBundleOfRank (Spec (.of R)) k
      ((pushforward (X ↘ Spec (.of R))).obj (cokernel f))) :
    (j.restrictionGrassmannian f R h).toSubmodule =
      LinearMap.range (((pullback j).map f).globalSectionsMap R) := by
  rw [restrictionGrassmannian, Modules.Hom.rangeGrassmannian_toSubmodule]

section

variable [IsAffine X] [M.IsQuasicoherent] [N.IsQuasicoherent]

/-- If the quotient ranks agree and global sections of the ambient module lift,
the original point is the preimage of the restricted point. Lifting sections
of the source is unnecessary. -/
theorem rangeGrassmannian_eq_comap
    (hs : Function.Surjective (j.pullbackGlobalSections R N))
    (h : isVectorBundleOfRank (Spec (.of R)) k
      ((pushforward (X ↘ Spec (.of R))).obj (cokernel f)))
    (h' : isVectorBundleOfRank (Spec (.of R)) k
      ((pushforward (Y ↘ Spec (.of R))).obj (cokernel ((pullback j).map f)))) :
    f.rangeGrassmannian R h =
      (((pullback j).map f).rangeGrassmannian R h').comap (j.pullbackGlobalSections R N) hs := by
  apply Module.Grassmannian.eq_of_le
  rw [Module.Grassmannian.toSubmodule_comap, Modules.Hom.rangeGrassmannian_toSubmodule,
    Modules.Hom.rangeGrassmannian_toSubmodule]
  exact LinearMap.range_le_comap_range_of_comp_eq (j.pullbackGlobalSections_naturality R f).symm

/-- For a closed subscheme carrying the quotient, the point on the larger
affine scheme is recovered from the point on the closed subscheme. -/
theorem rangeGrassmannian_eq_comap_restrictionGrassmannian
    [IsClosedImmersion j] [IsIso ((η).app (cokernel f))]
    (h : isVectorBundleOfRank (Spec (.of R)) k
      ((pushforward (X ↘ Spec (.of R))).obj (cokernel f))) :
    f.rangeGrassmannian R h =
      (j.restrictionGrassmannian f R h).comap (j.pullbackGlobalSections R N)
        (j.pullbackGlobalSections_surjective R N) := by
  exact j.rangeGrassmannian_eq_comap f R _ h _

end

section Transition

variable {Z : Scheme.{u}} [Z.Over (Spec (.of R))] {i : Z ⟶ X}
    [i.IsOver (Spec (.of R))] [IsAffine Z]
    [((pullback i).obj M).IsQuasicoherent] [((pullback i).obj N).IsQuasicoherent]

/-- If two nested affine restrictions carry the same quotient, their Grassmannian
points are related by inverse image along the restriction of sections.
For instance one can increase the order of a jet without changing the quotient. -/
theorem restrictionGrassmannian_eq_comap (l : Z ⟶ Y)
    [l.IsOver (Spec (.of R))] [IsClosedImmersion l] (w : l ≫ j = i)
    [IsIso ((η).app (cokernel f))]
    [IsIso ((pullbackPushforwardAdjunction i).unit.app (cokernel f))]
    (h : isVectorBundleOfRank (Spec (.of R)) k
      ((pushforward (X ↘ Spec (.of R))).obj (cokernel f))) :
    j.restrictionGrassmannian f R h =
      (i.restrictionGrassmannian f R h).comap (l.pullbackGlobalSectionsOfEq R w N)
        (l.pullbackGlobalSectionsOfEq_surjective R w N) := by
  apply Module.Grassmannian.eq_of_le
  rw [Module.Grassmannian.toSubmodule_comap, restrictionGrassmannian_toSubmodule,
    restrictionGrassmannian_toSubmodule]
  exact LinearMap.range_le_comap_range_of_comp_eq
    (l.pullbackGlobalSectionsOfEq_naturality R w f).symm

end Transition

end AlgebraicGeometry.Scheme.Hom
