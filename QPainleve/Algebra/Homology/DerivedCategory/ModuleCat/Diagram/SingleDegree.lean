/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Diagram.Gluing
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Fiber.Comparison
public import QPainleve.LinearAlgebra.Quotient.Diagonal.IntersectionKernel

/-! # The common intersection of an ordinary diagram via its gluing fibre -/

public section

open CategoryTheory DerivedCategory LinearMap Function TauCeti

universe u v v'

namespace CategoryTheory.Functor.IsGluingFiber

section

variable {J R : Type*} [Category* J] [Ring R]
    [HasDerivedCategory.{v} (J ⥤ ModuleCat.{u} R)] [HasDerivedCategory.{v'} (ModuleCat.{u} R)]
    {ι : Type u} {w : J} {j : ι → J} {p : ∀ i, j i ⟶ w}
    {X : J ⥤ ModuleCat.{u} R} {U : DerivedCategory (ModuleCat.{u} R)}
    (h : X.IsGluingFiber p U)

local notation "ev" => evaluation J (ModuleCat R)
local notation "Γ" => NatTrans.gluingDifference (fun i ↦ Functor.map (ev) (p i))
local notation "edge" => fun i ↦ ModuleCat.Hom.hom (Functor.map X (p i))
local notation "G" => gluingDifference (edge)
local notation "V" => ⨅ i, LinearMap.range ((edge) i)

include h

/-- Degree zero of any gluing fibre recovers the kernel of the gluing map. -/
theorem nonempty_homologyIsoKer :
    Nonempty ((homologyFunctor _ 0).obj U ≅ ModuleCat.of R (ker (G))) := by
  obtain ⟨_, _, hT⟩ := (X.isGluingFiber_iff p U).mp h
  have e := (Γ).homologyFiberMapDerivedCategoryAppIsoKer X 0 hT
  have he : ((Γ).app X).hom = (G) := NatTrans.gluingDifference_app_hom _ _
  rw [he] at e
  exact ⟨e⟩

/-- For injective edges, projection to the distinguished vertex identifies
degree zero of the fibre with the common intersection. -/
theorem nonempty_homologyIsoIInf (hp : ∀ i, Function.Injective (X.map (p i)).hom) :
    Nonempty ((homologyFunctor _ 0).obj U ≅ ModuleCat.of R ↥(V)) := by
  obtain ⟨e⟩ := h.nonempty_homologyIsoKer
  exact ⟨e ≪≫ (kerGluingDifferenceEquivIInf (edge) hp).toModuleIso⟩

end

variable {J : Type*} [Category* J] {R : Type u} [CommRing R]
    [HasDerivedCategory.{v} (J ⥤ ModuleCat.{u} R)] [HasDerivedCategory.{v'} (ModuleCat.{u} R)]
    {ι : Type u} {w : J} {j : ι → J} {p : ∀ i, j i ⟶ w}
    {X : J ⥤ ModuleCat.{u} R} {U : DerivedCategory (ModuleCat.{u} R)}
    (h : X.IsGluingFiber p U)

local notation "ev" => evaluation J (ModuleCat R)
local notation "Γ" => NatTrans.gluingDifference (fun i ↦ Functor.map (ev) (p i))
local notation "edge" => fun i ↦ ModuleCat.Hom.hom (Functor.map X (p i))
local notation "G" => gluingDifference (edge)
local notation "V" => ⨅ i, LinearMap.range ((edge) i)

include h

local notation "fp" r:arg =>
  Pseudofunctor.ObjectProperty.prop (CommAlgCat.finiteProjectiveOfRank R r)
    (LocallyDiscrete.mk (Opposite.op (Opposite.op (CommAlgCat.of R R))))
local notation "D" => LinearMap.pi fun i ↦ Submodule.mkQ (LinearMap.range ((edge) i))

/-- The gluing fibre has fixed rank in degree zero precisely for a surjective
diagonal with finite projective solution module of that rank. -/
theorem singleDegreeProperty_iff (r : ℕ) :
    singleDegreeProperty R 0 r U ↔ Surjective (D) ∧ (fp r) (ModuleCat.of R (ker (G))) := by
  obtain ⟨_, _, hT⟩ := (X.isGluingFiber_iff p U).mp h
  have he := (Γ).singleDegreeProperty_fiber_mapDerivedCategory_app_iff X 0 hT r
  have heq : ((Γ).app X).hom = (G) := NatTrans.gluingDifference_app_hom _ _
  rw [heq] at he
  exact he.trans (and_congr (surjective_gluingDifference_iff (edge)) Iff.rfl)

/-- For injective edges the rank condition concerns the common intersection. -/
theorem singleDegreeProperty_iff_of_injective (hp : ∀ i, Function.Injective (X.map (p i)).hom)
    (r : ℕ) :
    singleDegreeProperty R 0 r U ↔ Surjective (D) ∧ (fp r) (ModuleCat.of R ↥(V)) := by
  rw [h.singleDegreeProperty_iff]
  exact and_congr_right fun _ ↦ ObjectProperty.prop_iff_of_iso _
    (kerGluingDifferenceEquivIInf (edge) hp).toModuleIso

/-- In rank one the common intersection is an invertible module. -/
theorem singleDegreeProperty_one_iff_of_injective (hp : ∀ i, Function.Injective (X.map (p i)).hom) :
    singleDegreeProperty R 0 1 U ↔ Surjective (D) ∧ Module.Invertible R ↥(V) := by
  rw [h.singleDegreeProperty_iff_of_injective hp, CommAlgCat.finiteProjectiveOfRank_one_iff]

end CategoryTheory.Functor.IsGluingFiber
