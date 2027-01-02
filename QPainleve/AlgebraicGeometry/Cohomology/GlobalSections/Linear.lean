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

namespace Hom

open TauCeti.AlgebraicGeometry

variable {R X} {M N : X.Modules} (f : M ⟶ N)

/-- The map on global sections, linear over the ring of the base scheme. -/
def globalSectionsMap (R : Type u) [CommRing R] [X.Over (Spec (.of R))] :
    Γ(M, ⊤) →ₗ[R] Γ(N, ⊤) :=
  letI := LinearMap.CompatibleSMul.of_compHom (M := Γ(M, ⊤)) (N := Γ(N, ⊤))
    (σ := baseRingToGlobalSections R X)
    (base_smul_globalSections R X M) (base_smul_globalSections R X N)
  (f.appₗ ⊤).restrictScalars R

@[simp] theorem globalSectionsMap_apply (s : Γ(M, ⊤)) :
    f.globalSectionsMap R s = f.app ⊤ s :=
  f.appₗ_apply ⊤ s

@[simp] theorem globalSectionsMap_id :
    globalSectionsMap (𝟙 M) R = LinearMap.id := by
  ext
  simp

/-- Composition on global sections over the base ring. -/
theorem globalSectionsMap_comp {P : X.Modules} (g : N ⟶ P) :
    (f ≫ g).globalSectionsMap R = g.globalSectionsMap R ∘ₗ f.globalSectionsMap R := by
  ext
  simp [comp_app]

/-- An isomorphism induces a bijection on global sections. -/
theorem globalSectionsMap_bijective [IsIso f] : Function.Bijective (f.globalSectionsMap R) := by
  have he : ⇑(f.globalSectionsMap R) = ⇑(f.app ⊤) := funext f.globalSectionsMap_apply
  rw [he]
  exact ConcreteCategory.bijective_of_isIso _

end Hom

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

/-- Scalar multiplication on sheaf morphisms gives scalar multiplication
on sections over each open, through the structural action of the base.
The global sections rule takes precedence for the canonical action at the top open. -/
@[simp low] theorem Hom.smul_app_apply {R : Type u} [CommRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] {M N : X.Modules} (r : R) (φ : M ⟶ N) (U : X.Opens) (x : Γ(M, U)) :
    letI := sectionsBaseModule R N U
    (r • φ).app U x = r • φ.app U x := by
  let := sectionsBaseModule R M U
  let := sectionsBaseModule R N U
  rw [← appBaseLinearMap_apply R U, LinearMap.map_smul, LinearMap.smul_apply,
    appBaseLinearMap_apply]

open TauCeti.AlgebraicGeometry

/-- The global form uses the canonical action on global sections. -/
@[simp] theorem Hom.smul_app_top_apply {X : Scheme.{u}} {M N : X.Modules}
    (f : M ⟶ N) {R : Type u} [CommRing R] [X.Over (Spec (.of R))]
    (r : R) (x : Γ(M, ⊤)) :
    (r • f).app ⊤ x = r • f.app ⊤ x := by
  rw [base_smul_globalSections_eq_baseRingToStructurePresheaf_smul]
  exact Hom.smul_app_apply r f ⊤ x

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
