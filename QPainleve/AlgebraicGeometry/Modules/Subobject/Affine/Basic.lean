/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Quasicoherent.AffineCokernel
import QPainleve.CategoryTheory.Subobject.Sup
import TauCeti.Algebra.Category.ModuleCat.Subobject
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Images

/-! # Joins and exhaustion of quasi-coherent subobjects on an affine base -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Subobject
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

attribute [local instance 150] CategoryTheory.locallySmall_self

variable {R : CommRingCat.{u}} {M : (Spec R).Modules}
local notation "G" => moduleSpecΓFunctor (R := R)
local notation "S" U:arg =>
  LinearMap.range (ModuleCat.Hom.hom (CategoryTheory.Functor.map G (Subobject.arrow U)))

private theorem range_map_iSup_arrow_small [M.IsQuasicoherent] {I : Type*} [Small.{u} I]
    {P : I → Subobject M} (hP : ∀ i, (P i : (Spec R).Modules).IsQuasicoherent) :
    S (⨆ i, P i) = ⨆ i, S (P i) := by
  let : HasCoproductsOfShape I (Spec R).Modules := hasCoproductsOfShape_of_small _ _
  have : ∀ i : I, (P i : (Spec R).Modules).IsQuasicoherent := hP
  have : PreservesColimit (Discrete.functor fun i ↦ (P i : (Spec R).Modules)) G :=
    preservesColimit_moduleSpecΓFunctor fun i ↦ hP i.as
  have : (∐ fun i ↦ (P i : (Spec R).Modules)).IsQuasicoherent := inferInstance
  have : (imageSubobject (Sigma.desc fun i ↦ (P i).arrow) : (Spec R).Modules).IsQuasicoherent :=
    isQuasicoherent_of_epi_of_mono
      (factorThruImageSubobject (Sigma.desc fun i ↦ (P i).arrow))
      (imageSubobject (Sigma.desc fun i ↦ (P i).arrow)).arrow
  have : Epi ((G).map (factorThruImageSubobject (Sigma.desc fun i ↦ (P i).arrow))) :=
    (ModuleCat.epi_iff_surjective _).mpr
      (moduleSpecΓFunctor_map_surjective_of_epi_of_isQuasicoherent _)
  have him : imageSubobject ((G).map (⨆ i, P i).arrow) =
      ⨆ i, imageSubobject ((G).map (P i).arrow) :=
    Functor.imageSubobject_map_iSup_arrow G P
  let E := ModuleCat.subobjectModule ((G).obj M)
  have he := (congrArg E him).trans (E.map_iSup fun i ↦ imageSubobject ((G).map (P i).arrow))
  simpa only [E, ModuleCat.subobjectModule_imageSubobject] using he

/-- Global sections on an affine scheme preserve arbitrary joins of
quasi-coherent subobjects of a quasi-coherent module. -/
theorem sections_iSup_eq_iSup_sections [M.IsQuasicoherent] {I : Type*} {P : I → Subobject M}
    (hP : ∀ i, (P i : (Spec R).Modules).IsQuasicoherent) :
    S (⨆ i, P i) = ⨆ i, S (P i) := by
  have hrange : ∀ p : Set.range P, (p.val : (Spec R).Modules).IsQuasicoherent := by
    rintro ⟨_, i, rfl⟩
    exact hP i
  have h1 : (⨆ p : Set.range P, p.val) = ⨆ i, P i := iSup_range' (fun p ↦ p) P
  have h2 : (⨆ p : Set.range P, S p.val) = ⨆ i, S (P i) := iSup_range' (fun p ↦ S p) P
  rw [← h1, ← h2]
  exact range_map_iSup_arrow_small (P := fun p : Set.range P ↦ p.val) hrange

/-- A family of quasi-coherent subobjects exhausts a quasi-coherent module
precisely when their sections span. The family need not be directed or small. -/
theorem iSup_sections_eq_top_iff [M.IsQuasicoherent] {I : Type*} {P : I → Subobject M}
    (hP : ∀ i, (P i : (Spec R).Modules).IsQuasicoherent) :
    ⨆ i, S (P i) = ⊤ ↔ ⨆ i, P i = ⊤ := by
  rw [← sections_iSup_eq_iSup_sections hP]
  constructor
  · intro h
    have : Epi ((G).map (⨆ i, P i).arrow) :=
      (ModuleCat.epi_iff_surjective _).mpr (LinearMap.range_eq_top.mp h)
    have := epi_of_epi_moduleSpecΓFunctor_map (⨆ i, P i).arrow
    exact (isIso_arrow_iff_eq_top _).mp (isIso_of_mono_of_epi _)
  · intro h
    have : IsIso (⨆ i, P i).arrow := (isIso_arrow_iff_eq_top _).mpr h
    exact LinearMap.range_eq_top.mpr ((ModuleCat.epi_iff_surjective _).mp inferInstance)

end AlgebraicGeometry.Scheme.Modules
