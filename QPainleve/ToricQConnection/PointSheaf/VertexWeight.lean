/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.Intermediate
public import QPainleve.AlgebraicGeometry.Modules.TorsionDivisor.Derived.Heart
import QPainleve.Algebra.Homology.ShortComplex.ModuleCat.Weight
import QPainleve.CategoryTheory.Functor.Monomorphism
import QPainleve.CategoryTheory.ObjectProperty.Diagram.Zero

/-! # Weight comparisons at the distinguished vertex of a point-sheaf diagram -/

public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits DerivedCategory
open DerivedCategory.TStructure AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open LinearMap Submodule

universe u v₃

namespace CategoryTheory.ObjectProperty.FullSubcategory

variable {J : Type*} [Category* J] {k : Type u} [Field k]
    (w : J)
    {P : ObjectProperty (J ⥤ ModuleCat.{u} k)}
    (Y : P.FullSubcategory)
    {X : Scheme.{u}} [IsIntegral X] [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    [X.Over (Spec (.of k))] [HasDerivedCategory.{v₃} X.Modules]
    {D : ObjectProperty (DerivedCategory X.Modules)} [D.IsTriangulated]
    {v : Triangulated.TStructure D.FullSubcategory}
    (E : P.FullSubcategory ≌ v.heart.FullSubcategory)
    {H : LineBundleClass X} {d : ℤ}

local notation "K " A:arg => ObjectProperty.FullSubcategory.obj
  (ObjectProperty.FullSubcategory.obj (E.functor.obj A))
local notation "r " A:arg => derivedWeightedEulerChar k H d A

/-- Positivity on nonzero vertex values implies positivity on nonzero
subobjects of an object whose vertices all inject into that vertex. -/
theorem derivedWeightedEulerChar_pos_of_mono [P.ι.PreservesMonomorphisms] [IsNoetherian X]
    (hi : ∀ a : J, ∃ g : a ⟶ w, Mono (Y.obj.map g))
    (hw : ∀ A : P.FullSubcategory, ¬IsZero (A.obj.obj w) → 0 < r (K A)) :
    ∀ ⦃L : v.heart.FullSubcategory⦄ (f : L ⟶ E.functor.obj Y), Mono f →
      ¬IsZero L.obj.obj → 0 < r L.obj.obj := by
  refine (E.functor.forall_mono_iff_of_isEquivalence Y
    (fun L ↦ ¬IsZero L.obj.obj → 0 < r L.obj.obj) ?_).mp ?_
  · intro A B e ha hb
    let i : A.obj.obj ≅ B.obj.obj := D.ι.mapIso (v.heart.ι.mapIso e)
    rw [← derivedWeightedEulerChar_eq_of_iso k H d i]
    exact ha fun h ↦ hb (h.of_iso i.symm)
  · intro A f hf ha
    apply hw A
    intro hz
    have h := (ObjectProperty.FullSubcategory.isZero_iff_isZero_obj_of_mono f w hi).mpr hz
    exact ha ((E.functor ⋙ v.heart.ι ⋙ D.ι).map_isZero h)

variable [D.HasInducedTStructure t] [IsProper (X ↘ Spec (.of k))]

/-- At a vertex where evaluation is exact, positivity detecting nonzero
values turns the open weight interval into the nonzero proper image test.
The source and quotient may have zero value without being zero objects. -/
theorem derivedWeightedEulerChar_mem_Ioo_iff_range
    [PreservesFiniteLimits (P.ι ⋙ (evaluation J (ModuleCat k)).obj w)]
    [PreservesFiniteColimits (P.ι ⋙ (evaluation J (ModuleCat k)).obj w)]
    (hX : topologicalKrullDim X ≤ 2) {n : ℤ} (hI : v.IsIntermediate (D.tStructure t) n)
    (hD : ∀ A : P.FullSubcategory, homologyIn (coherentTorsion X) (K A))
    (hY : letI := isNoetherian_of_finiteType (X ↘ Spec (.of k))
          r (K Y) = d)
    (hw : letI := isNoetherian_of_finiteType (X ↘ Spec (.of k))
          ∀ A : P.FullSubcategory, 0 < r (K A) ↔ ¬IsZero (A.obj.obj w))
    {A : P.FullSubcategory} (f : A ⟶ Y) [Mono f] :
    letI := isNoetherian_of_finiteType (X ↘ Spec (.of k))
    r (K A) ∈ Set.Ioo 0 d ↔ range (f.hom.app w).hom ≠ ⊥ ∧ range (f.hom.app w).hom ≠ ⊤ := by
  have := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  let : HasFiniteProducts P.FullSubcategory :=
    ⟨fun _ ↦ Adjunction.hasLimitsOfShape_of_equivalence E.functor⟩
  let : Abelian P.FullSubcategory := abelianOfEquivalence E.functor
  let S := ShortComplex.cokernelSequence f
  have hs : S.ShortExact := TauCeti.cokernelSequence_shortExact f
  have he : r (K Y) = r (K A) + r (K S.X₃) :=
    derivedWeightedEulerChar_eq_add_of_shortExact k H d hX (hs.map_of_exact E.functor)
      (hD A) (hD S.X₃) (hI.bounded_obj_obj (E.functor.obj A))
      (hI.bounded_obj_obj (E.functor.obj S.X₃))
  exact (hs.map_of_exact (P.ι ⋙ (evaluation J (ModuleCat k)).obj w)).mem_Ioo_iff_range
    (hY.symm.trans he) (hw A) (hw S.X₃)

end CategoryTheory.ObjectProperty.FullSubcategory
