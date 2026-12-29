/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Skyscraper.Heart

/-!
# Intermediate hearts from point lifts on smooth schemes of dimension at most two

The individual tests require a full functor commuting with shifts.
To compare the two hearts
we also require the functor to be triangulated, conservative and t-exact
for the ordinary structure.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules

universe u w

namespace CategoryTheory.Functor

open _root_.DerivedCategory TauCeti.AlgebraicGeometry

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ i : ℤ, (shiftFunctor C i).Additive] [Pretriangulated C]
  {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules] [IsIntegral X]
  (F : C ⥤ DerivedCategory X.Modules) [F.Full] [F.CommShift ℤ] (v : TStructure C)
  (k : Type u) [Field k] [X.Over (Spec (.of k))]
  [Smooth (X ↘ Spec (.of k))] [RelativeDimensionLE 2 (X ↘ Spec (.of k))]

local notation "P" x:arg =>
  (Functor.obj (singleFunctor X.Modules (0 : ℤ)) (skyscraperResidueField x))

include k

/-- Point lifts force the ordinary amplitude and exclude coherent
subsheaves of the lower cohomology supported on closed points. -/
theorem isGE_and_isLE_and_subsingleton_hom_of_heart_of_smooth_dim_le_two
    {Y : C} (hY : v.heart Y) (hK : isPerfect X (F.obj Y))
    (hsupp : IsCompact (cohomologySupport (F.obj Y)))
    (hs : ((homologyFunctor X.Modules (-2)).obj (F.obj Y)).stalkSupport ≠ Set.univ)
    (hp : ∀ x : X, IsClosed ({x} : Set X) → x ∈ cohomologySupport (F.obj Y) →
      ∃ Z, v.heart Z ∧ Nonempty (F.obj Z ≅ P x)) :
    (F.obj Y).IsGE (-1) ∧ (F.obj Y).IsLE 0 ∧
      ∀ (N : X.Modules) [N.IsQuasicoherent] [N.IsFiniteType],
        N.stalkSupport ⊆ closedPoints X →
          Subsingleton (N ⟶ (homologyFunctor X.Modules (-1)).obj (F.obj Y)) := by
  let f := X ↘ Spec (.of k)
  have := LocallyOfFiniteType.isLocallyNoetherian f
  exact F.isGE_and_isLE_and_subsingleton_hom_of_heart_of_isRegularLocalRing v hY hK hsupp
    (fun x _ _ ↦ f.isRegularLocalRing_stalk_and_ringKrullDim_le 2 x) hs hp

variable [F.ReflectsIsomorphisms] [F.IsTriangulated]
  (t : TStructure C) [F.TExact t DerivedCategory.TStructure.t]

/-- For a bounded heart with compactly supported perfect images and lifts of points, being
intermediate is equivalent to degree minus two missing some point for
each object. These points need not be the same for all objects. -/
theorem isIntermediate_iff_stalkSupport_ne_univ_of_smooth_dim_le_two
    (hv : ∀ Y, v.bounded Y)
    (hK : ∀ Y, v.heart Y → isPerfect X (F.obj Y))
    (hsupp : ∀ Y, v.heart Y → IsCompact (cohomologySupport (F.obj Y)))
    (hp : ∀ Y, v.heart Y → ∀ x : X, IsClosed ({x} : Set X) → x ∈ cohomologySupport (F.obj Y) →
      ∃ Z, v.heart Z ∧ Nonempty (F.obj Z ≅ P x)) :
    v.IsIntermediate t 0 ↔
      ∀ Y, v.heart Y →
        ((homologyFunctor X.Modules (-2)).obj (F.obj Y)).stalkSupport ≠ Set.univ := by
  let f := X ↘ Spec (.of k)
  have := LocallyOfFiniteType.isLocallyNoetherian f
  exact F.isIntermediate_iff_stalkSupport_ne_univ_of_isRegularLocalRing v t hv hK hsupp
    (fun _ _ x _ _ ↦ f.isRegularLocalRing_stalk_and_ringKrullDim_le 2 x) hp

/-- In particular, if every heart object has support missing at least
one point, the ordinary truncation gives the intermediate heart sequence. -/
theorem isIntermediate_of_smooth_dim_le_two
    (hv : ∀ Y, v.bounded Y)
    (hK : ∀ Y, v.heart Y → isPerfect X (F.obj Y))
    (hsupp : ∀ Y, v.heart Y → IsCompact (cohomologySupport (F.obj Y)))
    (hs : ∀ Y, v.heart Y → cohomologySupport (F.obj Y) ≠ Set.univ)
    (hp : ∀ Y, v.heart Y → ∀ x : X, IsClosed ({x} : Set X) → x ∈ cohomologySupport (F.obj Y) →
      ∃ Z, v.heart Z ∧ Nonempty (F.obj Z ≅ P x)) :
    v.IsIntermediate t 0 := by
  let f := X ↘ Spec (.of k)
  have := LocallyOfFiniteType.isLocallyNoetherian f
  exact F.isIntermediate_of_isRegularLocalRing v t hv hK hsupp
    (fun _ _ x _ _ ↦ f.isRegularLocalRing_stalk_and_ringKrullDim_le 2 x) hs hp

variable [CompactSpace X]

/-- For a heart object with perfect image, suppose degree minus two misses
a point and degree minus one is torsion. The object lies in the ordinary
heart exactly when the divisor of degree minus one vanishes. -/
theorem mem_heart_iff_torsionDivisorOrZero_eq_zero_of_smooth_dim_le_two
    {Y : C} (hY : v.heart Y) (hK : isPerfect X (F.obj Y))
    (hs : ((homologyFunctor X.Modules (-2)).obj (F.obj Y)).stalkSupport ≠ Set.univ)
    (ht : genericPoint X ∉ ((homologyFunctor X.Modules (-1)).obj (F.obj Y)).stalkSupport)
    (hp : ∀ x : X, IsClosed ({x} : Set X) → x ∈ cohomologySupport (F.obj Y) →
      ∃ Z, v.heart Z ∧ Nonempty (F.obj Z ≅ P x)) :
    letI := isNoetherian_of_finiteType (X ↘ Spec (.of k))
    t.heart Y ↔ ((homologyFunctor X.Modules (-1)).obj (F.obj Y)).torsionDivisorOrZero = 0 := by
  let f := X ↘ Spec (.of k)
  have := isNoetherian_of_finiteType f
  exact F.mem_heart_iff_torsionDivisorOrZero_eq_zero_of_isRegularLocalRing v t hY hK
    (fun x _ _ ↦ f.isRegularLocalRing_stalk_and_ringKrullDim_le 2 x) hs ht hp

end CategoryTheory.Functor
