/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.Intermediate
public import QPainleve.AlgebraicGeometry.Modules.TorsionDivisor.Derived.Weight

/-! # Additivity of the derived weight in an intermediate heart -/

public section

open CategoryTheory DerivedCategory DerivedCategory.TStructure
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

universe u v₃

namespace AlgebraicGeometry.Scheme.Modules

variable (k : Type u) [Field k]
    {X : Scheme.{u}} [IsIntegral X] [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    [X.Over (Spec (.of k))] [HasDerivedCategory.{v₃} X.Modules]
    {D : ObjectProperty (DerivedCategory X.Modules)} [D.IsTriangulated]
    [D.HasInducedTStructure t] {v : Triangulated.TStructure D.FullSubcategory}
    (H : LineBundleClass X) (d : ℤ)
    [IsProper (X ↘ Spec (.of k))]

local notation "r " A:arg => derivedWeightedEulerChar k H d A

/-- Weight is additive on short exact sequences of the intermediate heart
whose outer terms have coherent torsion cohomology. -/
theorem derivedWeightedEulerChar_eq_add_of_shortExact
    (hX : topologicalKrullDim X ≤ 2) {n : ℤ} (hI : v.IsIntermediate (D.tStructure t) n)
    {S : ShortComplex v.heart.FullSubcategory} (hS : S.ShortExact)
    (h₁ : homologyIn (coherentTorsion X) S.X₁.obj.obj)
    (h₃ : homologyIn (coherentTorsion X) S.X₃.obj.obj) :
    letI := isNoetherian_of_finiteType (X ↘ Spec (.of k))
    r S.X₂.obj.obj = r S.X₁.obj.obj + r S.X₃.obj.obj := by
  let := v.hasHeartFullSubcategory
  obtain ⟨_, hT⟩ := (v.shortExact_iff_exists_distTriang S).mp hS
  exact derivedWeightedEulerChar_eq_add_of_distTriang k H d hX (D.ι.map_distinguished _ hT)
    h₁ h₃ (hI.bounded_obj_obj S.X₁) (hI.bounded_obj_obj S.X₃)

end AlgebraicGeometry.Scheme.Modules
