/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Stalk
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
import TauCeti.Algebra.Category.ModuleCat.Subobject
import QPainleve.CategoryTheory.Subobject.Inf
import TauCeti.CategoryTheory.Subobject.Limits
import QPainleve.CategoryTheory.Subobject.Sup
import QPainleve.Algebra.Category.ModuleCat.Sheaf.LinearStalk

/-! # Stalks of joins and finite intersections of subobjects -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M : X.Modules} (x : X) (U : Subobject M)

/-- The submodule of the stalk cut out by a subsheaf. -/
def stalkSubmodule : Submodule (X.presheaf.stalk x) (M.presheaf.stalk x) :=
  LinearMap.range (U.arrow.stalkₗ x)

theorem stalkSubmodule_eq_range : stalkSubmodule x U = LinearMap.range (U.arrow.stalkₗ x) := by rfl

/-- A germ belongs to the stage precisely when it lifts to the stalk of its source. -/
theorem mem_stalkSubmodule_iff {m : M.presheaf.stalk x} :
    m ∈ stalkSubmodule x U ↔ ∃ n, U.arrow.stalkₗ x n = m := by
  rw [stalkSubmodule_eq_range, LinearMap.mem_range]

@[simp] theorem stalkSubmodule_bot : stalkSubmodule x (⊥ : Subobject M) = ⊥ := by
  rw [stalkSubmodule_eq_range, Subobject.bot_arrow, Hom.stalkₗ_zero, LinearMap.range_zero]

@[simp] theorem stalkSubmodule_mk {N : X.Modules} (f : N ⟶ M) [Mono f] :
    stalkSubmodule x (Subobject.mk f) = LinearMap.range (f.stalkₗ x) := by
  rw [stalkSubmodule_eq_range, ← Subobject.underlyingIso_hom_comp_eq_mk, Hom.stalkₗ_comp,
    LinearMap.range_comp]
  rw [LinearMap.range_eq_top.mpr (Hom.stalkₗ_surjective_of_epi _ _), Submodule.map_top]

/-- Identify the stalk of a subsheaf with its image in the ambient stalk. -/
def stalkSubmoduleEquiv :
    (U : X.Modules).presheaf.stalk x ≃ₗ[X.presheaf.stalk x] stalkSubmodule x U :=
  LinearEquiv.ofInjective _ (U.arrow.stalkₗ_injective_of_mono x)

@[simp] theorem stalkSubmoduleEquiv_apply (m : (U : X.Modules).presheaf.stalk x) :
    (stalkSubmoduleEquiv x U m).val = U.arrow.stalkₗ x m := by rfl

private abbrev linearStalk (x : X) : X.Modules ⥤ ModuleCat.{u} (X.presheaf.stalk x) :=
  SheafOfModules.stalkFunctor X.sheaf x

local notation "F" => linearStalk x

private instance linearStalk_finite : PreservesFiniteLimits (linearStalk x) :=
  SheafOfModules.preservesFiniteLimits_stalkFunctor X.sheaf x

private instance linearStalk_colimits {J : Type*} [Category* J]
    [HasColimitsOfShape J AddCommGrpCat.{u}] : PreservesColimitsOfShape J (linearStalk x) :=
  SheafOfModules.preservesColimitsOfShape_stalkFunctor X.sheaf x

private theorem eq_image :
    stalkSubmodule x U = ModuleCat.subobjectModule ((F).obj M)
      (imageSubobject ((F).map U.arrow)) := by
  rw [imageSubobject_mono, ModuleCat.subobjectModule_mk, stalkSubmodule_eq_range,
    Hom.stalkₗ_eq_stalkMapCommRing]
  rfl

@[simp] theorem stalkSubmodule_top :
    stalkSubmodule x (⊤ : Subobject M) = ⊤ := by
  rw [stalkSubmodule_eq_range, LinearMap.range_eq_top]
  exact Hom.stalkₗ_surjective_of_epi _ _

theorem monotone_stalkSubmodule : Monotone (stalkSubmodule x (M := M)) := by
  intro U V h
  rw [stalkSubmodule_eq_range, stalkSubmodule_eq_range, ← Subobject.ofLE_arrow h, Hom.stalkₗ_comp]
  exact LinearMap.range_comp_le_range _ _

/-- Stalks detect inclusion, without quasi-coherence. -/
theorem le_iff_stalkSubmodule {U V : Subobject M} :
    U ≤ V ↔ ∀ x : X, stalkSubmodule x U ≤ stalkSubmodule x V := by
  refine ⟨fun h x ↦ monotone_stalkSubmodule x h, fun h ↦ ?_⟩
  suffices he : U.arrow ≫ cokernel.π V.arrow = 0 by
    simpa using le_kernelSubobject _ _ he
  apply hom_ext_of_stalkₗ
  intro x
  rw [Hom.stalkₗ_comp, Hom.stalkₗ_zero]
  ext m
  have hx := h x
  rw [stalkSubmodule_eq_range, stalkSubmodule_eq_range] at hx
  obtain ⟨n, hn⟩ := hx (LinearMap.mem_range_self (U.arrow.stalkₗ x) m)
  rw [LinearMap.comp_apply, ← hn, ← LinearMap.comp_apply, ← Hom.stalkₗ_comp, cokernel.condition,
    Hom.stalkₗ_zero, LinearMap.zero_apply, LinearMap.zero_apply]

variable {I : Type*} (P : I → Subobject M)

private theorem stalkSubmodule_iSup_small [Small.{u} I] :
    stalkSubmodule x (⨆ i, P i) = ⨆ i, stalkSubmodule x (P i) := by
  let : HasCoproductsOfShape I X.Modules := hasCoproductsOfShape_of_small _ _
  let : HasCoproductsOfShape I AddCommGrpCat.{u} := hasCoproductsOfShape_of_small _ _
  let : CompleteLattice (Subobject ((F).obj M)) := Subobject.instCompleteLattice.{u}
  rw [eq_image, CategoryTheory.Functor.imageSubobject_map_iSup_arrow.{u,u} (F) P,
    OrderIso.map_iSup]
  exact iSup_congr fun _ ↦ (eq_image _ _).symm

/-- The stalk of a sum of subsheaves is the sum of their stalks.
Reindexing by the range removes any size condition on the index type. -/
@[simp] theorem stalkSubmodule_iSup :
    stalkSubmodule x (⨆ i, P i) = ⨆ i, stalkSubmodule x (P i) := by
  have e : Function.Surjective (Set.rangeFactorization P) := Set.rangeFactorization_surjective
  have h := stalkSubmodule_iSup_small x (fun p : Set.range P ↦ p.val)
  rw [← e.iSup_comp (fun p : Set.range P ↦ p.val),
    ← e.iSup_comp (fun p : Set.range P ↦ stalkSubmodule x p.val)] at h
  exact h

/-- A finite intersection commutes with stalks. -/
@[simp] theorem stalkSubmodule_iInf [Finite I] :
    stalkSubmodule x (⨅ i, P i) = ⨅ i, stalkSubmodule x (P i) := by
  let : CompleteLattice (Subobject ((F).obj M)) := Subobject.instCompleteLattice.{u}
  rw [eq_image, CategoryTheory.Functor.imageSubobject_map_iInf_arrow.{u,u} (F) P,
    OrderIso.map_iInf]
  exact iInf_congr fun _ ↦ (eq_image _ _).symm

end AlgebraicGeometry.Scheme.Modules
