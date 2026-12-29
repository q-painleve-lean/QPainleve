/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Skyscraper.Heart

/-!
# An intermediate heart on a smooth surface from lifts of points

Point duality is a theorem here. The functor need only be full and
commute with shifts for the individual tests. To compare the two hearts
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
  {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules] [CompactSpace X] [IsIntegral X]
  (F : C ⥤ DerivedCategory X.Modules) [F.Full] [F.CommShift ℤ] (v : TStructure C)
  (k : Type u) [Field k] [X.Over (Spec (.of k))]
  [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))]

local notation "P" x:arg =>
  (Functor.obj (singleFunctor X.Modules (0 : ℤ)) (skyscraperResidueField x))

include k

/-- Point lifts force the ordinary amplitude and exclude coherent
subsheaves of the lower cohomology supported on closed points. -/
theorem isGE_and_isLE_and_subsingleton_hom_of_heart_of_smooth_surface
    {Y : C} (hY : v.heart Y) (hK : isPerfect X (F.obj Y))
    (hs : ((homologyFunctor X.Modules (-2)).obj (F.obj Y)).stalkSupport ≠ Set.univ)
    (hp : ∀ x : X, IsClosed ({x} : Set X) → x ∈ cohomologySupport (F.obj Y) →
      ∃ Z, v.heart Z ∧ Nonempty (F.obj Z ≅ P x)) :
    (F.obj Y).IsGE (-1) ∧ (F.obj Y).IsLE 0 ∧
      ∀ (N : X.Modules) [N.IsQuasicoherent] [N.IsFiniteType],
        N.stalkSupport ⊆ closedPoints X →
          Subsingleton (N ⟶ (homologyFunctor X.Modules (-1)).obj (F.obj Y)) := by
  let f := X ↘ Spec (.of k)
  obtain ⟨hf, hd⟩ := (smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq f 2).mp inferInstance
  have := isNoetherian_of_finiteType f
  exact F.isGE_and_isLE_and_subsingleton_hom_of_heart_of_isRegularLocalRing v hY hK
    (fun x hx _ ↦ ⟨isRegularLocalRing_stalk_of_smooth f x, (hd x hx).le⟩) hs hp

variable [F.ReflectsIsomorphisms] [F.IsTriangulated]
  (t : TStructure C) [F.TExact t DerivedCategory.TStructure.t]

/-- For a bounded heart with perfect images and lifts of points, being
intermediate is equivalent to degree minus two missing some point for
each object. These points need not be the same for all objects. -/
theorem isIntermediate_iff_stalkSupport_ne_univ_of_smooth_surface
    (hv : ∀ Y, v.bounded Y)
    (hK : ∀ Y, v.heart Y → isPerfect X (F.obj Y))
    (hp : ∀ Y, v.heart Y → ∀ x : X, IsClosed ({x} : Set X) → x ∈ cohomologySupport (F.obj Y) →
      ∃ Z, v.heart Z ∧ Nonempty (F.obj Z ≅ P x)) :
    v.IsIntermediate t 0 ↔
      ∀ Y, v.heart Y →
        ((homologyFunctor X.Modules (-2)).obj (F.obj Y)).stalkSupport ≠ Set.univ := by
  let f := X ↘ Spec (.of k)
  obtain ⟨hf, hd⟩ := (smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq f 2).mp inferInstance
  have := isNoetherian_of_finiteType f
  exact F.isIntermediate_iff_stalkSupport_ne_univ_of_isRegularLocalRing v t hv hK
    (fun _ _ x hx _ ↦ ⟨isRegularLocalRing_stalk_of_smooth f x, (hd x hx).le⟩) hp

/-- In particular, if every heart object has support missing at least
one point, the ordinary truncation gives the intermediate heart sequence. -/
theorem isIntermediate_of_smooth_surface
    (hv : ∀ Y, v.bounded Y)
    (hK : ∀ Y, v.heart Y → isPerfect X (F.obj Y))
    (hs : ∀ Y, v.heart Y → cohomologySupport (F.obj Y) ≠ Set.univ)
    (hp : ∀ Y, v.heart Y → ∀ x : X, IsClosed ({x} : Set X) → x ∈ cohomologySupport (F.obj Y) →
      ∃ Z, v.heart Z ∧ Nonempty (F.obj Z ≅ P x)) :
    v.IsIntermediate t 0 := by
  let f := X ↘ Spec (.of k)
  obtain ⟨hf, hd⟩ := (smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq f 2).mp inferInstance
  have := isNoetherian_of_finiteType f
  exact F.isIntermediate_of_isRegularLocalRing v t hv hK
    (fun _ _ x hx _ ↦ ⟨isRegularLocalRing_stalk_of_smooth f x, (hd x hx).le⟩) hs hp

/-- For a heart object with perfect image, suppose degree minus two misses
a point and degree minus one is torsion. The object lies in the ordinary
heart exactly when the divisor of degree minus one vanishes. -/
theorem mem_heart_iff_torsionDivisorOrZero_eq_zero_of_smooth_surface
    {Y : C} (hY : v.heart Y) (hK : isPerfect X (F.obj Y))
    (hs : ((homologyFunctor X.Modules (-2)).obj (F.obj Y)).stalkSupport ≠ Set.univ)
    (ht : genericPoint X ∉ ((homologyFunctor X.Modules (-1)).obj (F.obj Y)).stalkSupport)
    (hp : ∀ x : X, IsClosed ({x} : Set X) → x ∈ cohomologySupport (F.obj Y) →
      ∃ Z, v.heart Z ∧ Nonempty (F.obj Z ≅ P x)) :
    letI := SmoothOfRelativeDimension.smooth 2 (X ↘ Spec (.of k))
    letI := isNoetherian_of_finiteType (X ↘ Spec (.of k))
    t.heart Y ↔ ((homologyFunctor X.Modules (-1)).obj (F.obj Y)).torsionDivisorOrZero = 0 := by
  let f := X ↘ Spec (.of k)
  obtain ⟨hf, hd⟩ := (smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq f 2).mp inferInstance
  have := isNoetherian_of_finiteType f
  have hdim := topologicalKrullDim_eq_of_smoothOfRelativeDimension f (n := 2)
  have hX (x : X) : Order.coheight x ≤ 2 :=
    WithBot.coe_le_coe.mp ((TauCeti.coheight_le_topologicalKrullDim x).trans hdim.le)
  exact F.mem_heart_iff_torsionDivisorOrZero_eq_zero_of_isRegularLocalRing v t hX hY hK
    (fun x hx _ ↦ ⟨isRegularLocalRing_stalk_of_smooth f x, (hd x hx).le⟩) hs ht hp

end CategoryTheory.Functor
