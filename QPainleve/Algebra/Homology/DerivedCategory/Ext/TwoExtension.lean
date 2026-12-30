/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.Single.Triangle
public import QPainleve.CategoryTheory.Triangulated.ShiftedComposite
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
import TauCeti.CategoryTheory.Triangulated.HomExact
import QPainleve.CategoryTheory.Triangulated.HomShift.Basic

/-!
# Lifting a map through a two-extension

For a triangle `L[1] → A → P → L[2]` classified by a Yoneda class `δ`, a map
`s : L → B` extends to `A → B[1]` exactly when it kills `δ`. If `s` is part of
a short exact sequence with quotient `D`, the fibre of such a lift is an
extension of `P` by `D`. Splicing it with the original sequence recovers `-δ`.
-/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Pretriangulated Limits

universe w v

namespace DerivedCategory

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w} C] [HasExt.{v} C]
  {L P B D : C} {A G : DerivedCategory C}

variable {i : ((singleFunctor C 0).obj L)⟦(1 : ℤ)⟧ ⟶ A} {p : A ⟶ (singleFunctor C 0).obj P}
  {δ : Ext.{v} P L 2} {s : L ⟶ B} {q : B ⟶ D} {hsq : s ≫ q = 0}
  {u : (singleFunctor C 0).obj B ⟶ G} {π : G ⟶ A} {a : A ⟶ ((singleFunctor C 0).obj B)⟦(1 : ℤ)⟧}

variable (hA : Triangle.mk i p (δ.hom ≫
  (shiftFunctorAdd' (DerivedCategory C) (1 : ℤ) 1 2 rfl).hom.app
    ((singleFunctor C 0).obj L)) ∈ distTriang _)

include hA

/-- The obstruction to lifting `s[1]` across the first map of the given triangle is
the pushforward of the two-extension along `s`. -/
theorem exists_comp_eq_shift_map_iff :
    (∃ a : A ⟶ ((singleFunctor C 0).obj B)⟦(1 : ℤ)⟧, i ≫ a = ((singleFunctor C 0).map s)⟦1⟧') ↔
      δ.comp (Ext.mk₀ s) (add_zero 2) = 0 := by
  have he := HomShift.exact_restriction_evaluation (k := ℤ) hA ((singleFunctor C 0).map s)
  rw [← Ext.homEquiv.injective.eq_iff]
  change _ ↔ (δ.comp _ _).hom = (0 : Ext.{v} P B 2).hom
  rw [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.comp_mk₀, Ext.zero_hom]
  have hn := (shiftFunctorAdd' (DerivedCategory C) (1 : ℤ) 1 2 rfl).hom.naturality
    ((singleFunctor C 0).map s)
  simp only [Functor.comp_map] at hn
  rw [HomShift.evaluation_apply, Category.assoc, Category.assoc, ← reassoc_of% hn,
    Iso.app_inv, Iso.hom_inv_id_app, Category.comp_id] at he
  change _ ↔ δ.hom ≫ ((singleFunctor C 0).map s)⟦(2 : ℤ)⟧' = 0
  rw [he]
  apply exists_congr
  intro f
  conv_rhs => rw [← (shiftFunctor _ (1 : ℤ)).map_injective.eq_iff,
    HomShift.shift_restriction]

/-- If the previous Ext group vanishes, a lift through the triangle is unique
whenever the obstruction vanishes. -/
theorem existsUnique_comp_eq_shift_map_iff [Subsingleton (Ext.{v} P B 1)] :
    (∃! a : A ⟶ ((singleFunctor C 0).obj B)⟦(1 : ℤ)⟧, i ≫ a = ((singleFunctor C 0).map s)⟦1⟧') ↔
      δ.comp (Ext.mk₀ s) (add_zero 2) = 0 := by
  rw [← exists_comp_eq_shift_map_iff hA]
  refine ⟨ExistsUnique.exists, ?_⟩
  rintro ⟨a, ha⟩
  refine ⟨a, ha, fun b hb ↦ Triangle.mor₁_comp_injective _ hA ?_ (hb.trans ha.symm)⟩
  have : Subsingleton (ShiftedHom ((singleFunctor C 0).obj P)
      ((singleFunctor C 0).obj B) ((1 : ℕ) : ℤ)) :=
    (Ext.homEquiv (X := P) (Y := B) (n := 1)).subsingleton_congr.mp inferInstance
  exact fun _ ↦ this.elim _ _

/-- The extension of `P` by `D` defined by the fibre of a lift. The two
commuting squares identify its maps, and the Yoneda product fixes its sign. -/
theorem exists_shortExact_of_comp_eq_shift_map
    (hG : Triangle.mk u π a ∈ distTriang _)
    (hD : (ShortComplex.mk s q hsq).ShortExact) (ha : i ≫ a = ((singleFunctor C 0).map s)⟦1⟧') :
    ∃ (M : C) (e : (singleFunctor C 0).obj M ≅ G) (f : D ⟶ M) (g : M ⟶ P)
      (w : f ≫ g = 0) (h : (ShortComplex.mk f g w).ShortExact),
      (singleFunctor C 0).map (q ≫ f) ≫ e.hom = u ∧
      e.hom ≫ π ≫ p = (singleFunctor C 0).map g ∧
      h.extClass.comp hD.extClass (show 1 + 1 = 2 from rfl) = -δ := by
  obtain ⟨j, t, hT, hj, ht⟩ := Triangulated.exists_distTriang_of_comp_eq_shift
    hA hG hD.singleTriangle_distinguished ha
  obtain ⟨M, e, f, g, w, h, hf, hg, he⟩ := exists_shortExact_of_distTriang_singleFunctor hT
  refine ⟨M, e, f, g, w, h, ?_, hg, ?_⟩
  · rw [Functor.map_comp, Category.assoc, hf]
    exact hj
  · apply Ext.ext
    rw [Ext.comp_hom, ShortComplex.ShortExact.extClass_hom,
      ShortComplex.ShortExact.extClass_hom, he, Ext.neg_hom]
    change t ≫ (hD.singleδ)⟦(1 : ℤ)⟧' ≫
      (shiftFunctorAdd' (DerivedCategory C) (1 : ℤ) 1 2 rfl).inv.app
        ((singleFunctor C 0).obj L) = -δ.hom
    rw [← Category.assoc, ht, Preadditive.neg_comp, Category.assoc, Iso.hom_inv_id_app]
    erw [Category.comp_id]

end DerivedCategory
