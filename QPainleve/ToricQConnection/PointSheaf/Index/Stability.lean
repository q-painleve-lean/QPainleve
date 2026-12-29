/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.EulerCharacteristic.GlobalSections.Derived
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Diagram.Stability
public import QPainleve.ToricQConnection.PointSheaf.IntermediateHeart
import QPainleve.CategoryTheory.Functor.Monomorphism

/-! # Index stability in the intermediate heart -/

public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits DerivedCategory
open DerivedCategory.TStructure AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open TauCeti.AlgebraicGeometry.Coherent TauCeti.AlgebraicGeometry.Scheme.Modules
open LinearMap Submodule

universe u v₁ v₂ v₃

namespace QPainleve.ToricQConnection

variable {J : Type*} [Category* J] {k : Type u} [Field k]
    [HasDerivedCategory.{v₁} (J ⥤ ModuleCat.{u} k)] [HasDerivedCategory.{v₂} (ModuleCat.{u} k)]
    {ι : Type u} {w : J} {j : ι → J} (p : ∀ i, j i ⟶ w)
    {P : ObjectProperty (J ⥤ ModuleCat.{u} k)} [P.ι.PreservesMonomorphisms]
    (Y : P.FullSubcategory)
    {X : Scheme.{u}} [IsIntegral X] [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    [X.Over (Spec (.of k))] [HasDerivedCategory.{v₃} X.Modules]
    {D : ObjectProperty (DerivedCategory X.Modules)} [D.IsTriangulated]
    [D.HasInducedTStructure t] {v : Triangulated.TStructure D.FullSubcategory}
    (E : P.FullSubcategory ≌ v.heart.FullSubcategory)
    {H : LineBundleClass X} {d : ℤ}

local notation "K " A:arg => ObjectProperty.FullSubcategory.obj
  (ObjectProperty.FullSubcategory.obj (E.functor.obj A))
local notation "χ " A:arg => derivedLengthEulerChar k A
local notation "r " A:arg => derivedWeightedEulerChar k H d A
local notation "Steps" X:arg p:arg =>
  fun i ↦ LinearMap.range (ModuleCat.Hom.hom (CategoryTheory.Functor.map X (p i)))
local notation "Loops" X:arg w:arg =>
  fun g : w ⟶ w ↦ ModuleCat.Hom.hom (CategoryTheory.Functor.map X g)

variable (hq : ∀ i, Function.Injective (Y.obj.map (p i)).hom)
    (hp : ∀ i (f : j i ⟶ w), ∃ g : w ⟶ w, Y.obj.map f = Y.obj.map (p i) ≫ Y.obj.map g)

section

variable [IsProper (X ↘ Spec (.of k))]

include hq hp in
/-- The subobject Euler test in the geometric heart coincides with index
stability for a diagram when global sections compute the gluing fibre in
the open weight interval. -/
theorem isIndexStable_iff_passesEulerTest
    (h : Y.HasVertexIntersections w)
    {n : ℤ} (hI : v.IsIntermediate (D.tStructure t) n) (hD : D ≤ DCoh X)
    (hw : letI := isNoetherian_of_finiteType (X ↘ Spec (.of k))
          ∀ ⦃A : P.FullSubcategory⦄ (f : A ⟶ Y), Mono f →
            (r (K A) ∈ Set.Ioo 0 d ↔ range (f.hom.app w).hom ≠ ⊥ ∧ range (f.hom.app w).hom ≠ ⊤))
    (hG : letI := isNoetherian_of_finiteType (X ↘ Spec (.of k))
          ∀ ⦃A : P.FullSubcategory⦄ (f : A ⟶ Y), Mono f → r (K A) ∈ Set.Ioo 0 d →
            A.obj.IsGluingFiber p ((derivedGlobalSections k X).obj (K A))) :
    letI := isNoetherian_of_finiteType (X ↘ Spec (.of k))
    IsIndexStable (Loops Y.obj w) (Steps Y.obj p) ↔ passesEulerTest k H d (E.functor.obj Y) := by
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  rw [passesEulerTest_iff, ← E.functor.forall_mono_iff_of_isEquivalence Y
    (fun A ↦ r A.obj.obj ∈ Set.Ioo 0 d → χ A.obj.obj ≤ 0) (by
      intro A B e
      let i : A.obj.obj ≅ B.obj.obj := D.ι.mapIso (v.heart.ι.mapIso e)
      rw [derivedWeightedEulerChar_eq_of_iso k H d i, derivedLengthEulerChar_eq_of_iso k i]
      exact id)]
  refine Y.isIndexStable_iff_of_perfect_gluingFiber p hq hp h
    (fun A ↦ r (K A)) d (fun A ↦ χ (K A)) (fun _ f hf ha ↦ ((hw f hf).mp ha).2) ?_ ?_
  · intro S h₀ h₁
    let T := Y.invariantVertexEmbedding w h S
    apply (hw T.arrow inferInstance).mpr
    rw [← Y.vertexRange_apply T w, Y.vertexRange_invariantVertexEmbedding w h S]
    exact ⟨h₀, h₁⟩
  · intro A f hf ha
    have hc : DCohBounded X (K A) :=
      DCohBounded.mem_iff.mpr
        ⟨hD _ (E.functor.obj A).obj.property, hI.bounded_obj_obj (E.functor.obj A)⟩
    exact ⟨_, hG f hf ha, isPerfect_derivedGlobalSections_of_DCohBounded k hc,
      (homologyEulerChar_derivedGlobalSections k hc).symm⟩

end

end QPainleve.ToricQConnection
