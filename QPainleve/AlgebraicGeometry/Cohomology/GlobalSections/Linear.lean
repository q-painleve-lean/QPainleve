/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.GlobalSections.Adjunction
public import TauCeti.CategoryTheory.Linear.FunctorCategory
public import TauCeti.AlgebraicGeometry.Modules.Linear
import TauCeti.CategoryTheory.Adjunction.Linear

/-! # Linearity of base sections and their left adjoint -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits

open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]

instance sectionsBasePresheafFunctor_additive :
    (sectionsBasePresheafFunctor R (X := X)).Additive where
  map_add {M N} f g := by
    ext U s
    rfl

instance sectionsBasePresheafFunctor_linear :
    (sectionsBasePresheafFunctor R (X := X)).Linear R where
  map_smul {M N} f r := by
    rw [smul_eq_comp_globalSectionsSmul, Functor.map_comp,
      sectionsBasePresheafFunctor_map_globalSectionsSmul, Linear.comp_smul, Category.comp_id]

instance pullbackTilde_linear : (pullbackTilde R X).Linear R :=
  (pullbackTildeAdjunction R X).left_adjoint_linear R

section

attribute [local instance] sectionsBaseModule

variable {X} {M N : X.Modules} (U : X.Opens)

/-- Taking sections over an open as a linear map on morphisms over the base ring. -/
def appBaseLinearMap : (M ⟶ N) →ₗ[R] Γ(M, U) →ₗ[R] Γ(N, U) :=
  let F := sectionsBasePresheafFunctor R (X := X)
  (ModuleCat.homLinearEquiv (S := R) (M := (F.obj M).obj (.op U))
    (N := (F.obj N).obj (.op U))).toLinearMap.comp
      ((NatTrans.appLinearMap (.op U)).comp (F.mapLinearMap R))

@[simp]
theorem appBaseLinearMap_apply (f : M ⟶ N) (s : Γ(M, U)) :
    appBaseLinearMap R U f s = f.app U s :=
  sectionsBasePresheafFunctor_map_app_hom_apply R f (.op U) s

end

open TauCeti.AlgebraicGeometry

/-- An isomorphism of modules induces a base-linear equivalence on global sections. -/
def globalSectionsBaseLinearEquiv (A : Type u) [CommRing A] {Y : Scheme.{u}}
    [Y.Over (Spec (.of A))] {M N : Y.Modules} (e : M ≅ N) :
    Γ(M, ⊤) ≃ₗ[A] Γ(N, ⊤) :=
  letI := LinearMap.CompatibleSMul.of_compHom (M := Γ(M, ⊤)) (N := Γ(N, ⊤))
    (σ := baseRingToGlobalSections A Y)
    (base_smul_globalSections A Y _) (base_smul_globalSections A Y _)
  (sectionsLinearEquiv e ⊤).restrictScalars A

@[simp]
theorem globalSectionsBaseLinearEquiv_apply (A : Type u) [CommRing A] {Y : Scheme.{u}}
    [Y.Over (Spec (.of A))] {M N : Y.Modules} (e : M ≅ N)
    (x : Γ(M, ⊤)) : globalSectionsBaseLinearEquiv A e x = e.hom.app ⊤ x := by
  exact sectionsLinearEquiv_apply e ⊤ x

@[simp]
theorem globalSectionsBaseLinearEquiv_symm_apply (A : Type u) [CommRing A] {Y : Scheme.{u}}
    [Y.Over (Spec (.of A))] {M N : Y.Modules} (e : M ≅ N)
    (x : Γ(N, ⊤)) : (globalSectionsBaseLinearEquiv A e).symm x = e.inv.app ⊤ x := by
  exact sectionsLinearEquiv_symm_apply e ⊤ x

end AlgebraicGeometry.Scheme.Modules
