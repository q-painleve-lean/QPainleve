/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.TorsionDivisor.Derived.Heart
import QPainleve.Algebra.Homology.ShortComplex.ModuleCat.Weight

/-! # A test for strict inequalities of weights by evaluation at one vertex -/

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
    [D.HasInducedTStructure t] {v : Triangulated.TStructure D.FullSubcategory}
    (E : P.FullSubcategory ≌ v.heart.FullSubcategory)
    {H : LineBundleClass X} {d : ℤ}

local notation "K " A:arg => ObjectProperty.FullSubcategory.obj
  (ObjectProperty.FullSubcategory.obj (E.functor.obj A))
local notation "r " A:arg => derivedWeightedEulerChar k H d A

variable [IsNoetherian X] [IsProper (X ↘ Spec (.of k))]

/-- At a vertex where evaluation is exact, positivity detecting nonzero
values turns the open weight interval into the nonzero proper image test.
The source and quotient may have zero value without being zero objects. -/
theorem derivedWeightedEulerChar_mem_Ioo_iff_range
    [PreservesFiniteLimits (P.ι ⋙ (evaluation J (ModuleCat k)).obj w)]
    [PreservesFiniteColimits (P.ι ⋙ (evaluation J (ModuleCat k)).obj w)]
    (hX : topologicalKrullDim X ≤ 2) {n : ℤ} (hI : v.IsIntermediate (D.tStructure t) n)
    (hD : D ≤ homologyIn (coherentTorsion X)) (hY : r (K Y) = d)
    (hw : ∀ A : P.FullSubcategory, 0 < r (K A) ↔ ¬IsZero (A.obj.obj w))
    {A : P.FullSubcategory} (f : A ⟶ Y) [Mono f] :
    r (K A) ∈ Set.Ioo 0 d ↔ range (f.hom.app w).hom ≠ ⊥ ∧ range (f.hom.app w).hom ≠ ⊤ := by
  let : HasFiniteProducts P.FullSubcategory :=
    ⟨fun _ ↦ Adjunction.hasLimitsOfShape_of_equivalence E.functor⟩
  let : Abelian P.FullSubcategory := abelianOfEquivalence E.functor
  let S := ShortComplex.cokernelSequence f
  have hs : S.ShortExact := TauCeti.cokernelSequence_shortExact f
  have he : r (K Y) = r (K A) + r (K S.X₃) :=
    derivedWeightedEulerChar_eq_add_of_shortExact k H d hX hI (hs.map_of_exact E.functor)
      (hD _ (E.functor.obj A).obj.property) (hD _ (E.functor.obj S.X₃).obj.property)
  exact (hs.map_of_exact (P.ι ⋙ (evaluation J (ModuleCat k)).obj w)).mem_Ioo_iff_range
    (hY.symm.trans he) (hw A) (hw S.X₃)

end CategoryTheory.ObjectProperty.FullSubcategory
