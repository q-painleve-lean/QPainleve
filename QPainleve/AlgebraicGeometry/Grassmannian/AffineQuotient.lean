/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Sections.Quotient
public import QPainleve.AlgebraicGeometry.VectorBundle.Affine
public import TauCeti.RingTheory.Grassmannian.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels

/-! # Grassmannian points from affine quotients -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (R : Type u) [CommRing R] [X.Over (Spec (.of R))]

local notation "π" => X ↘ Spec (CommRingCat.of R)

namespace Hom

variable [IsAffine X] {M N : X.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
    (f : M ⟶ N) {k : ℕ}

/-- The range of the map on global sections as a point of the Grassmannian of
rank-`k` quotients. The cokernel must have locally free direct image, but the
ambient module and the source need not be finite. -/
def rangeGrassmannian
    (h : isVectorBundleOfRank (Spec (.of R)) k ((pushforward π).obj (cokernel f))) :
    Module.Grassmannian R Γ(N, ⊤) k :=
  let hr := (isVectorBundleOfRank_pushforward_iff_globalSections R _ k).mp h
  letI := hr.1
  letI := hr.2.1
  Module.Grassmannian.ofSurjective ((cokernel.π f).globalSectionsMap R)
    ((cokernel.π f).globalSectionsMap_surjective R) hr.2.2

@[simp] theorem rangeGrassmannian_toSubmodule
    (h : isVectorBundleOfRank (Spec (.of R)) k ((pushforward π).obj (cokernel f))) :
    (f.rangeGrassmannian R h).toSubmodule = LinearMap.range (f.globalSectionsMap R) := by
  simp [rangeGrassmannian, ker_globalSectionsMap_cokernel_π]

/-- The direct image has rank `k` exactly when the range defines a point of
the Grassmannian with quotient rank `k`. -/
theorem isVectorBundleOfRank_pushforward_cokernel_iff_exists_grassmannian (k : ℕ) :
    isVectorBundleOfRank (Spec (.of R)) k ((pushforward π).obj (cokernel f)) ↔
      ∃ P : Module.Grassmannian R Γ(N, ⊤) k,
        P.toSubmodule = LinearMap.range (f.globalSectionsMap R) := by
  refine ⟨fun h ↦ ⟨f.rangeGrassmannian R h, f.rangeGrassmannian_toSubmodule R h⟩, ?_⟩
  rintro ⟨P, hP⟩
  let e := (Submodule.quotEquivOfEq _ _ hP).trans (f.quotientRangeGlobalSectionsEquiv R)
  rw [isVectorBundleOfRank_pushforward_iff_globalSections]
  exact ⟨Module.Finite.equiv e, Module.Projective.of_equiv e,
    fun p ↦ (congrFun (Module.rankAtStalk_eq_of_equiv e) p).symm.trans (P.rankAtStalk_eq p)⟩

end Hom

end AlgebraicGeometry.Scheme.Modules
