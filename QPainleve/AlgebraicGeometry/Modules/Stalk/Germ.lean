/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.BaseStalk

/-! # The germ of a global section over an affine base -/

public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (M : X.Modules) (k : Type u) [CommRing k] [X.Over (Spec (.of k))] (p : X)

/-- The germ of a global section, linear over the base ring. -/
def globalGerm : Γ(M, ⊤) →ₗ[k] M.presheaf.stalk p := by
  let x : (⊤ : X.Opens) := ⟨p, trivial⟩
  letI := M.moduleSectionStalk x
  letI : Algebra k Γ(X, ⊤) := X.algebraOfOver k ⊤
  have : IsScalarTower k Γ(X, ⊤) Γ(M, ⊤) :=
    IsScalarTower.of_algebraMap_smul fun c s ↦
      (base_smul_globalSections_eq_baseRingToStructurePresheaf_smul k X M c s).symm
  have := M.isScalarTower_base_section_moduleStalk k x
  exact (M.germₗ x).restrictScalars k

@[simp] theorem globalGerm_apply (s : Γ(M, ⊤)) :
    M.globalGerm k p s = M.presheaf.germ ⊤ p trivial s := by
  exact M.germₗ_apply (⟨p, trivial⟩ : (⊤ : X.Opens)) s

end AlgebraicGeometry.Scheme.Modules
