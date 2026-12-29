/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.BaseStalk
public import TauCeti.AlgebraicGeometry.Modules.Linear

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

variable {k} in
/-- Taking stalks sends scalar multiplication on sheaf maps to multiplication
by the image of the scalar in the local ring. -/
@[simp] theorem Hom.stalkₗ_smul {M N : X.Modules} (r : k) (f : M ⟶ N) (x : X) :
    (r • f).stalkₗ x = X.baseRingToStalk k x r • f.stalkₗ x := by
  ext m
  obtain ⟨U, hxU, m, rfl⟩ := M.presheaf.exists_germ_eq m
  rw [smul_eq_comp_globalSectionsSmul, Hom.stalkₗ_comp, LinearMap.comp_apply,
    LinearMap.smul_apply, Hom.stalkₗ_germ, Hom.stalkₗ_germ, globalSectionsSmul_app,
    smul_apply, germ_smul, Scheme.baseRingToStalk_apply, X.presheaf.germ_res_apply]

end AlgebraicGeometry.Scheme.Modules
