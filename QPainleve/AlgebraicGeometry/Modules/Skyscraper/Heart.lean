/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Skyscraper.Divisor
public import QPainleve.CategoryTheory.Triangulated.TStructure.PointDuality
public import QPainleve.CategoryTheory.Triangulated.TStructure.Intermediate.Detection

/-!
# Detecting an intermediate heart from lifts of regular closed points

Only closed stalks on the relevant supports need to be regular of dimension at most two.
The individual tests require a full functor that commutes with shifts.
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

local notation "P" x:arg =>
  (Functor.obj (singleFunctor X.Modules (0 : ℤ)) (skyscraperResidueField x))

/-- Point lifts force the ordinary amplitude and exclude coherent
subsheaves of the lower cohomology supported on closed points. -/
theorem isGE_and_isLE_and_subsingleton_hom_of_heart_of_isRegularLocalRing
    [IsLocallyNoetherian X] {Y : C} (hY : v.heart Y) (hK : isPerfect X (F.obj Y))
    (hsupp : IsCompact (cohomologySupport (F.obj Y)))
    (hd : ∀ x : X, IsClosed ({x} : Set X) → x ∈ cohomologySupport (F.obj Y) →
      IsRegularLocalRing (X.presheaf.stalk x) ∧ ringKrullDim (X.presheaf.stalk x) ≤ 2)
    (hs : ((homologyFunctor X.Modules (-2)).obj (F.obj Y)).stalkSupport ≠ Set.univ)
    (hp : ∀ x : X, IsClosed ({x} : Set X) → x ∈ cohomologySupport (F.obj Y) →
      ∃ Z, v.heart Z ∧ Nonempty (F.obj Z ≅ P x)) :
    (F.obj Y).IsGE (-1) ∧ (F.obj Y).IsLE 0 ∧
      ∀ (N : X.Modules) [N.IsQuasicoherent] [N.IsFiniteType],
        N.stalkSupport ⊆ closedPoints X →
          Subsingleton (N ⟶ (homologyFunctor X.Modules (-1)).obj (F.obj Y)) := by
  apply (forall_subsingleton_hom_shift_skyscraperResidueField_iff_of_isRegularLocalRing
    hK hsupp hd hs).mp
  exact fun x hx hxK ↦ F.subsingleton_hom_shift_of_heart v hY (hp x hx hxK)

variable [F.ReflectsIsomorphisms] [F.IsTriangulated]
  (t : TStructure C) [F.TExact t DerivedCategory.TStructure.t]

/-- For a bounded heart with compactly supported perfect images and lifts of points, being
intermediate is equivalent to degree minus two missing some point for
each object. These points need not be the same for all objects. -/
theorem isIntermediate_iff_stalkSupport_ne_univ_of_isRegularLocalRing
    [IsLocallyNoetherian X] (hv : ∀ Y, v.bounded Y)
    (hK : ∀ Y, v.heart Y → isPerfect X (F.obj Y))
    (hsupp : ∀ Y, v.heart Y → IsCompact (cohomologySupport (F.obj Y)))
    (hd : ∀ Y, v.heart Y → ∀ x : X, IsClosed ({x} : Set X) →
      x ∈ cohomologySupport (F.obj Y) →
      IsRegularLocalRing (X.presheaf.stalk x) ∧ ringKrullDim (X.presheaf.stalk x) ≤ 2)
    (hp : ∀ Y, v.heart Y → ∀ x : X, IsClosed ({x} : Set X) → x ∈ cohomologySupport (F.obj Y) →
      ∃ Z, v.heart Z ∧ Nonempty (F.obj Z ≅ P x)) :
    v.IsIntermediate t 0 ↔
      ∀ Y, v.heart Y →
        ((homologyFunctor X.Modules (-2)).obj (F.obj Y)).stalkSupport ≠ Set.univ := by
  rw [F.isIntermediate_iff_isGE_isLE_obj_heart v t DerivedCategory.TStructure.t hv 0]
  constructor
  · intro h Y hY
    have he := isGE_one_sub_iff_stalkSupport_ne_univ_of_isRegularLocalRing
      2 (hK Y hY) (hsupp Y hY) (hd Y hY)
      (fun x hx hxK n hn ↦
        (F.subsingleton_hom_shift_of_heart v hY (hp Y hY x hx hxK) n hn).2)
    exact he.mp (by simpa using (h Y hY).1)
  · intro h Y hY
    obtain ⟨hl, hu, -⟩ := F.isGE_and_isLE_and_subsingleton_hom_of_heart_of_isRegularLocalRing
      v hY (hK Y hY) (hsupp Y hY) (hd Y hY) (h Y hY) (hp Y hY)
    exact ⟨hl, hu⟩

/-- In particular, if every heart object has support missing at least
one point, the ordinary truncation gives the intermediate heart sequence. -/
theorem isIntermediate_of_isRegularLocalRing
    [IsLocallyNoetherian X] (hv : ∀ Y, v.bounded Y)
    (hK : ∀ Y, v.heart Y → isPerfect X (F.obj Y))
    (hsupp : ∀ Y, v.heart Y → IsCompact (cohomologySupport (F.obj Y)))
    (hd : ∀ Y, v.heart Y → ∀ x : X, IsClosed ({x} : Set X) →
      x ∈ cohomologySupport (F.obj Y) →
      IsRegularLocalRing (X.presheaf.stalk x) ∧ ringKrullDim (X.presheaf.stalk x) ≤ 2)
    (hs : ∀ Y, v.heart Y → cohomologySupport (F.obj Y) ≠ Set.univ)
    (hp : ∀ Y, v.heart Y → ∀ x : X, IsClosed ({x} : Set X) → x ∈ cohomologySupport (F.obj Y) →
      ∃ Z, v.heart Z ∧ Nonempty (F.obj Z ≅ P x)) :
    v.IsIntermediate t 0 := by
  apply (F.isIntermediate_iff_stalkSupport_ne_univ_of_isRegularLocalRing v t hv hK hsupp hd hp).mpr
  intro Y hY he
  exact hs Y hY (Set.eq_univ_of_forall fun x ↦ mem_cohomologySupport_iff.mpr
    ⟨-2, he.symm ▸ Set.mem_univ x⟩)

variable [IsNoetherian X]

/-- For a heart object with perfect image, suppose degree minus two misses
a point and degree minus one is torsion. The object lies in the ordinary
heart exactly when the divisor of degree minus one vanishes. -/
theorem mem_heart_iff_torsionDivisorOrZero_eq_zero_of_isRegularLocalRing
    {Y : C} (hY : v.heart Y) (hK : isPerfect X (F.obj Y))
    (hd : ∀ x : X, IsClosed ({x} : Set X) → x ∈ cohomologySupport (F.obj Y) →
      IsRegularLocalRing (X.presheaf.stalk x) ∧ ringKrullDim (X.presheaf.stalk x) ≤ 2)
    (hs : ((homologyFunctor X.Modules (-2)).obj (F.obj Y)).stalkSupport ≠ Set.univ)
    (ht : genericPoint X ∉ ((homologyFunctor X.Modules (-1)).obj (F.obj Y)).stalkSupport)
    (hp : ∀ x : X, IsClosed ({x} : Set X) → x ∈ cohomologySupport (F.obj Y) →
      ∃ Z, v.heart Z ∧ Nonempty (F.obj Z ≅ P x)) :
    t.heart Y ↔ ((homologyFunctor X.Modules (-1)).obj (F.obj Y)).torsionDivisorOrZero = 0 := by
  have h := fun x hx hxK ↦ F.subsingleton_hom_shift_of_heart v hY (hp x hx hxK)
  rw [t.mem_heart_iff, F.isLE_iff_isLE_obj t DerivedCategory.TStructure.t,
    F.isGE_iff_isGE_obj t DerivedCategory.TStructure.t,
    ← isGE_zero_iff_torsionDivisorOrZero_eq_zero_of_isRegularLocalRing hK hd hs ht
      (fun x hx hxK n hn ↦ (h x hx hxK n hn).2)]
  have hu := (isLE_iff_subsingleton_hom_skyscraperResidueField_shift
    hK (isClosed_cohomologySupport hK).isCompact 0).mpr
    (fun x hx hxK n hn ↦ (h x hx hxK n (by simpa using hn)).1)
  exact and_iff_right hu

end CategoryTheory.Functor
