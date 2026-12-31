/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Centres.Basic
public import QPainleve.AlgebraicGeometry.Blowup.Tower.Exceptional.Tail
public import QPainleve.AlgebraicGeometry.IdealSheaf.Tensor.DivisorSum
public import Mathlib.CategoryTheory.Triangulated.Generators

/-! # The two exceptional collections generate the same suffixes -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open CategoryTheory.MonoidalCategory CategoryTheory.ObjectProperty
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules Scheme.Modules Scheme.IdealSheafData
open LineBundleClass

universe u v

namespace TauCeti.AlgebraicGeometry.BlowupTower

variable {X Y : Scheme.{u}} {n : ℕ} {T : BlowupTower X n Y}

variable [HasDerivedCategory.{v} Y.Modules]
local notation "F" => (singleFunctor Y.Modules (0 : ℤ))

/-- Modulo the later normal sheaves, the dual test and the normal sheaf at
the chosen stage belong to precisely the same triangulated classes. -/
theorem IsClosedPointTower.prop_single_tensor_exceptionalTail_iff
    (ht : IsClosedPointTower X T) (i : Fin n)
    {P : ObjectProperty (DerivedCategory Y.Modules)} [P.IsClosedUnderIsomorphisms]
    [P.IsTriangulatedClosed₁] [P.IsTriangulatedClosed₂] [P.IsTriangulatedClosed₃]
    (hg : ∀ j, i < j → P ((F).obj ((T.totalExceptional j).property.toInvertibleSheaf.dual.obj ⊗
      (T.totalExceptional j).val.pushforwardSubscheme)))
    (L : InvertibleSheaf Y) (hL : mk L = T.exceptionalTail i) :
    P ((F).obj (L.obj ⊗ (T.totalExceptional i).val.pushforwardSubscheme)) ↔
      P ((F).obj ((T.totalExceptional i).property.toInvertibleSheaf.dual.obj ⊗
        (T.totalExceptional i).val.pushforwardSubscheme)) := by
  have he {j k : Fin n} (hj : j < k) :
      LineBundleClass.pullback (T.totalExceptional k).val.subschemeι
        (mk (T.totalExceptional j).property.toInvertibleSheaf) = 1 := by
    have hc := ht.pullback_totalExceptional_exceptionalClass_eq_one hj
    rw [← mk_dual_totalExceptional, ← inv_mk, ← pullbackHom_apply, map_inv, inv_eq_one,
      pullbackHom_apply] at hc
    exact hc
  refine prop_single_tensor_pushforwardSubscheme_iff_of_prod _
    (fun j ↦ (T.totalExceptional j).val) (fun j ↦ (T.totalExceptional j).property)
    (Finset.Ioi i) (T.totalExceptional i).property (fun _ _ _ _ ↦ he)
    (fun j hj ↦ he (Finset.mem_Ioi.mp hj)) (fun j hj ↦ hg j (Finset.mem_Ioi.mp hj)) _ ?_ L ?_
  · intro j hj
    rw [mk_dual_totalExceptional]
    exact ht.pullback_totalExceptional_exceptionalClass_eq_one (Finset.mem_Ioi.mp hj)
  · rw [hL, exceptionalTail_def, ← Finset.insert_Ioi, Finset.prod_insert (by simp),
      mk_dual_totalExceptional]
    exact congrArg (T.exceptionalClass i * ·) (Finset.prod_congr rfl fun j _ ↦ by
      rw [inv_mk, mk_dual_totalExceptional])

/-- On any final segment the normal sheaves and the dual tests have equivalent
membership conditions in a triangulated class. -/
theorem IsClosedPointTower.forall_prop_single_tensor_exceptionalTail_iff
    (ht : IsClosedPointTower X T)
    (P : ObjectProperty (DerivedCategory Y.Modules)) [P.IsClosedUnderIsomorphisms]
    [P.IsTriangulatedClosed₁] [P.IsTriangulatedClosed₂] [P.IsTriangulatedClosed₃]
    (s : Set (Fin n)) (hs : IsUpperSet s)
    (L : Fin n → InvertibleSheaf Y) (hL : ∀ i ∈ s, mk (L i) = T.exceptionalTail i) :
    (∀ i ∈ s, P ((F).obj ((L i).obj ⊗ (T.totalExceptional i).val.pushforwardSubscheme))) ↔
      ∀ i ∈ s, P ((F).obj ((T.totalExceptional i).property.toInvertibleSheaf.dual.obj ⊗
        (T.totalExceptional i).val.pushforwardSubscheme)) := by
  constructor
  · intro h i
    induction i using WellFoundedGT.induction with
    | ind i ih =>
      intro hi
      refine (ht.prop_single_tensor_exceptionalTail_iff i ?_ (L i) (hL i hi)).mp (h i hi)
      exact fun j hj ↦ ih j hj (hs hj.le hi)
  · intro h i hi
    exact (ht.prop_single_tensor_exceptionalTail_iff i (fun j hj ↦ h j (hs hj.le hi)) (L i)
      (hL i hi)).mpr (h i hi)

/-- The normal sheaves and their dual tests generate the same thick subcategory
on every final segment, including the empty one. -/
theorem IsClosedPointTower.triangEnvelope_exceptionalTail_eq
    (ht : IsClosedPointTower X T)
    (s : Set (Fin n)) (hs : IsUpperSet s)
    (L : Fin n → InvertibleSheaf Y) (hL : ∀ i ∈ s, mk (L i) = T.exceptionalTail i) :
    (ofObj fun i : s ↦ (F).obj ((L i).obj ⊗
      (T.totalExceptional i).val.pushforwardSubscheme)).triangEnvelope =
    (ofObj fun i : s ↦ (F).obj ((T.totalExceptional i).property.toInvertibleSheaf.dual.obj ⊗
      (T.totalExceptional i).val.pushforwardSubscheme)).triangEnvelope := by
  rcases isEmpty_or_nonempty s with he | he
  · exact congrArg (fun a : s → DerivedCategory Y.Modules ↦ (ofObj a).triangEnvelope)
      (Subsingleton.elim _ _)
  have hmem (G : Fin n → DerivedCategory Y.Modules) (i : Fin n) (hi : i ∈ s) :
      (ofObj fun j : s ↦ G j).triangEnvelope (G i) :=
    (ofObj fun j : s ↦ G j).le_triangEnvelope _ (ofObj_apply _ (⟨i, hi⟩ : s))
  apply le_antisymm
  · rw [triangEnvelope_le_iff, ofObj_le_iff, Subtype.forall]
    refine (ht.forall_prop_single_tensor_exceptionalTail_iff _ s hs L hL).mpr ?_
    exact hmem (fun j ↦ (F).obj ((T.totalExceptional j).property.toInvertibleSheaf.dual.obj ⊗
      (T.totalExceptional j).val.pushforwardSubscheme))
  · rw [triangEnvelope_le_iff, ofObj_le_iff, Subtype.forall]
    refine (ht.forall_prop_single_tensor_exceptionalTail_iff _ s hs L hL).mp ?_
    exact hmem (fun j ↦ (F).obj ((L j).obj ⊗ (T.totalExceptional j).val.pushforwardSubscheme))

end TauCeti.AlgebraicGeometry.BlowupTower
