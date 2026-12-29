/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Skyscraper.Amplitude
public import QPainleve.CategoryTheory.Triangulated.TStructure.PointDuality
public import QPainleve.CategoryTheory.Triangulated.TStructure.Intermediate.Detection

/-!
# An intermediate heart from point objects on a surface

Only the closed points in the support of the given object need to lift.
This allows the source category to describe complexes supported away
from a boundary. Duality is an input for those pairs, in shifts above two.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules

universe u w

namespace CategoryTheory.Functor

open _root_.DerivedCategory

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ i : ℤ, (shiftFunctor C i).Additive] [Pretriangulated C]
  {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules] [CompactSpace X] [IsIntegral X]
  (F : C ⥤ DerivedCategory X.Modules) [F.Full] [F.CommShift ℤ] (v : TStructure C)
  {k : Type*} [CommSemiring k] [CategoryTheory.Linear k (DerivedCategory X.Modules)]

local notation "P" x:arg =>
  (Functor.obj (singleFunctor X.Modules (0 : ℤ)) (skyscraperResidueField x))

/-- For a perfect image with support missing at least one point,
duality of degree `d` against point objects bounds cohomology in `[1-d,0]`. -/
theorem isGE_and_isLE_obj_of_heart_of_point_duality
    {Y : C} (hY : v.heart Y) (hK : isPerfect X (F.obj Y))
    (hs : cohomologySupport (F.obj Y) ≠ Set.univ)
    (hp : ∀ x : X, IsClosed ({x} : Set X) → x ∈ cohomologySupport (F.obj Y) →
      ∃ Z, v.heart Z ∧ Nonempty (F.obj Z ≅ P x))
    (d : ℤ)
    (e : ∀ x : X, IsClosed ({x} : Set X) → x ∈ cohomologySupport (F.obj Y) →
      ∀ n : ℤ, d < n →
        (F.obj Y ⟶ (P x)⟦n⟧) ≃ₗ[k] Module.Dual k (P x ⟶ (F.obj Y)⟦d - n⟧)) :
    (F.obj Y).IsGE (1 - d) ∧ (F.obj Y).IsLE 0 := by
  rw [sub_eq_neg_add]
  apply isGE_succ_and_isLE_of_stalkSupport_ne_univ_of_subsingleton_hom_skyscraperResidueField_shift
    hK (isClosed_cohomologySupport hK).isCompact
  · intro he
    exact hs (Set.eq_univ_of_forall fun x ↦ mem_cohomologySupport_iff.mpr
      ⟨-d, he.symm ▸ Set.mem_univ x⟩)
  · intro x hx hxK n hn
    exact F.subsingleton_hom_shift_of_heart_of_duality v hY (hp x hx hxK)
      (e x hx hxK) n (by simpa using hn)

variable [F.ReflectsIsomorphisms] [F.IsTriangulated]
  (t : TStructure C) [F.TExact t DerivedCategory.TStructure.t]

/-- Surface case of the point test. If the heart has perfect images supported
inside a fixed strict subset and the closed points there lift to the heart
and satisfy degree-two duality, the heart is intermediate. Consequently
its ordinary truncation gives the canonical short exact sequence. -/
theorem isIntermediate_of_point_duality
    (hv : ∀ Y, v.bounded Y) {S : Set X} (hS : S ≠ Set.univ)
    (hK : ∀ Y, v.heart Y → isPerfect X (F.obj Y))
    (hs : ∀ Y, v.heart Y → cohomologySupport (F.obj Y) ⊆ S)
    (hp : ∀ x : X, IsClosed ({x} : Set X) → x ∈ S →
      ∃ Z, v.heart Z ∧ Nonempty (F.obj Z ≅ P x))
    (e : ∀ Y, v.heart Y → ∀ x : X, IsClosed ({x} : Set X) → x ∈ cohomologySupport (F.obj Y) →
      ∀ n : ℤ, 2 < n →
        (F.obj Y ⟶ (P x)⟦n⟧) ≃ₗ[k] Module.Dual k (P x ⟶ (F.obj Y)⟦2 - n⟧)) :
    v.IsIntermediate t 0 := by
  apply (F.isIntermediate_iff_isGE_isLE_obj_heart v t DerivedCategory.TStructure.t hv 0).mpr
  intro Y hY
  have hn : cohomologySupport (F.obj Y) ≠ Set.univ :=
    fun he ↦ hS (Set.eq_univ_of_univ_subset (he ▸ hs Y hY))
  exact F.isGE_and_isLE_obj_of_heart_of_point_duality v hY (hK Y hY) hn
    (fun x hx hxK ↦ hp x hx (hs Y hY hxK)) 2 (e Y hY)

end CategoryTheory.Functor
