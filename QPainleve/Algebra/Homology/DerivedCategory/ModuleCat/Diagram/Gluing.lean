/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.Diagram.Defects
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Fiber.Single

/-!
# The gluing fibre of a diagram concentrated in degree zero

Use the derived natural transformation on the diagram itself. The
calculation is independent of the distinguished triangle completing it.
-/

public section

open CategoryTheory CategoryTheory.Pretriangulated DerivedCategory
open TauCeti.DerivedDeRham LinearMap

universe u v v'

namespace CategoryTheory.Functor

variable {J R : Type*} [Category* J] [Ring R]
    [HasDerivedCategory.{v} (J ⥤ ModuleCat.{u} R)] [HasDerivedCategory.{v'} (ModuleCat.{u} R)]
    {ι : Type u} {w : J} {j : ι → J} (p : ∀ i, j i ⟶ w)
    (X : J ⥤ ModuleCat.{u} R) (U : DerivedCategory (ModuleCat.{u} R))

local notation "ev" => evaluation J (ModuleCat R)
local notation "Γ" => NatTrans.gluingDifference (fun i ↦ Functor.map (ev) (p i))
local notation "A" => Functor.obj (singleFunctor (J ⥤ ModuleCat R) 0) X
local notation "G" => gluingDifference fun i ↦ ModuleCat.Hom.hom (Functor.map X (p i))

/-- The object is a fibre of the derived gluing comparison at the given diagram. -/
def IsGluingFiber : Prop :=
  ∃ (f : U ⟶ _) (δ : _ ⟶ U⟦(1 : ℤ)⟧),
    Triangle.mk f ((Γ).mapDerivedCategory.app (A)) δ ∈ distTriang _

theorem isGluingFiber_iff :
    X.IsGluingFiber p U ↔ ∃ (f : U ⟶ _) (δ : _ ⟶ U⟦(1 : ℤ)⟧),
      Triangle.mk f ((Γ).mapDerivedCategory.app (A)) δ ∈ distTriang _ := Iff.rfl

theorem exists_isGluingFiber : ∃ U, X.IsGluingFiber p U :=
  distinguished_cocone_triangle₁ ((Γ).mapDerivedCategory.app (A))

variable {p X U} (h : X.IsGluingFiber p U)

include h

variable {V : DerivedCategory (ModuleCat.{u} R)}

/-- An object isomorphic to a gluing fibre is also a gluing fibre. -/
theorem IsGluingFiber.of_iso (e : U ≅ V) : X.IsGluingFiber p V := by
  obtain ⟨f, δ, hT⟩ := h
  refine ⟨e.inv ≫ f, δ ≫ e.hom⟦(1 : ℤ)⟧', isomorphic_distinguished _ hT _ ?_⟩
  refine Iso.symm (Triangle.isoMk _ _ e (Iso.refl _) (Iso.refl _) ?_ ?_ ?_) <;> simp

/-- Two fibres of the same gluing comparison are isomorphic. -/
theorem IsGluingFiber.nonempty_iso (h' : X.IsGluingFiber p V) : Nonempty (U ≅ V) := by
  obtain ⟨f, δ, hT⟩ := h
  obtain ⟨g, ε, hT'⟩ := h'
  let e := isoTriangleOfIso₁₂ _ _ (rot_of_distTriang _ hT) (rot_of_distTriang _ hT')
    (Iso.refl _) (Iso.refl _) (by simp)
  exact ⟨Triangle.π₁.mapIso ((rotate _).preimageIso e)⟩

theorem IsGluingFiber.homologyEulerChar_eq_index :
    homologyEulerChar U = (G).index := by
  obtain ⟨f, δ, hT⟩ := h
  simpa only [Int.negOnePow_zero, Units.val_one, one_mul, NatTrans.gluingDifference_app_hom]
    using! (Γ).homologyEulerChar_fiber_mapDerivedCategory_app X 0 hT

theorem IsGluingFiber.isPerfect_iff [IsSemisimpleRing R] :
    IsPerfect R U ↔ Module.Finite R (ker (G)) ∧ Module.Finite R ((ι → X.obj w) ⧸ range (G)) := by
  obtain ⟨f, δ, hT⟩ := h
  refine (ObjectProperty.trW_iff_of_distinguished' (IsPerfect R) _ hT).symm.trans ?_
  refine ((Γ).trW_isPerfect_mapDerivedCategory_app_singleFunctor_iff X 0).trans ?_
  rw [ModuleCat.isoModSerre_isFG_iff, NatTrans.gluingDifference_app_hom]
  rfl

theorem IsGluingFiber.isPerfect_of_finiteDiagramDefects [IsSemisimpleRing R]
    {I : Type*} {a b : I → J} {e : ∀ i, a i ⟶ b i} (hX : finiteDiagramDefects p e X) :
    IsPerfect R U :=
  h.isPerfect_iff.mpr ((finiteDiagramDefects_iff p e X).mp hX).1

end CategoryTheory.Functor
