/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Orthogonal.Telescope
public import TauCeti.Algebra.Homology.DerivedCategory.Bounded.Generation
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.CategoryTheory.Abelian.Exact

/-! # Double orthogonality from successive epimorphisms -/

public section

open CategoryTheory Limits Pretriangulated

universe w v u

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

private theorem homologyFunctor_map_eq_zero_of_shift_single {M N : C} (i : ℕ)
    (f : ((singleFunctor C 0).obj M)⟦(i : ℤ)⟧ ⟶
      ((singleFunctor C 0).obj N)⟦((i + 1 : ℕ) : ℤ)⟧) (n : ℤ) :
    (homologyFunctor C n).map f = 0 := by
  by_cases hn : n < -(i : ℤ)
  · have := TStructure.t.isGE_shift ((singleFunctor C 0).obj M) 0 i (-i)
    exact (isZero_of_isGE _ (-i) n hn).eq_of_src _ _
  · have := TStructure.t.isLE_shift ((singleFunctor C 0).obj N) 0
      ((i + 1 : ℕ) : ℤ) (-((i + 1 : ℕ) : ℤ))
    exact (isZero_of_isLE _ (-((i + 1 : ℕ) : ℤ)) n (by lia)).eq_of_tgt _ _

/-- If every object of `D` admits an epimorphism from an object lying in `P` in degree
zero with kernel again in `D`, then all objects of `D` in degree zero belong to the
left orthogonal of the right orthogonal of `P`. -/
theorem leftOrthogonal_rightOrthogonal_singleFunctor_of_epi
    [HasColimitsOfShape (Discrete ℕ) (DerivedCategory C)]
    [∀ n, PreservesColimitsOfShape (Discrete ℕ) (homologyFunctor C n)]
    (D : ObjectProperty C) (P : ObjectProperty (DerivedCategory C)) [P.IsStableUnderShift ℤ]
    (h : ∀ M, D M → ∃ (B : C) (p : B ⟶ M),
      D (kernel p) ∧ Epi p ∧ P ((singleFunctor C 0).obj B))
    {M : C} (hM : D M) :
    P.rightOrthogonal.leftOrthogonal ((singleFunctor C 0).obj M) := by
  have step (X : Subtype D) : ∃ (K : Subtype D)
      (δ : (singleFunctor C 0).obj X.val ⟶ ((singleFunctor C 0).obj K.val)⟦(1 : ℤ)⟧),
      P.trW δ := by
    obtain ⟨B, p, hK, hp, hB⟩ := h X.val X.property
    have hs : (ShortComplex.mk _ _ (kernel.condition p)).ShortExact :=
      { exact := ShortComplex.exact_kernel p }
    exact ⟨⟨kernel p, hK⟩, hs.singleδ,
      ObjectProperty.trW.mk' P (rot_of_distTriang _ hs.singleTriangle_distinguished) hB⟩
  choose K δ hδ using step
  let X : ℕ → Subtype D := Nat.rec ⟨M, hM⟩ fun _ A ↦ K A
  let Y : ℕ → DerivedCategory C := fun i ↦ ((singleFunctor C 0).obj (X i).val)⟦(i : ℤ)⟧
  let f (i : ℕ) : Y i ⟶ Y (i + 1) :=
    (δ (X i))⟦(i : ℤ)⟧' ≫ (shiftFunctorAdd' _ (1 : ℤ) i ((i + 1 : ℕ) : ℤ) (by lia)).inv.app _
  have hf (i : ℕ) : P.trW (f i) :=
    MorphismProperty.RespectsIso.postcomp _ _ _ ((hδ (X i)).shift (i : ℤ))
  have hH : JointlyReflectIsomorphisms (homologyFunctor C) :=
    ⟨fun g hg ↦ (isIso_iff C g).mpr hg⟩
  apply P.rightOrthogonal.leftOrthogonal.prop_of_iso
    ((shiftFunctorZero (DerivedCategory C) ℤ).app _)
  exact P.leftOrthogonal_rightOrthogonal_of_map_eq_zero hH (Y := Y) f hf
    (fun n i ↦ homologyFunctor_map_eq_zero_of_shift_single i (f i) n)

/-- A class admitting resolutions by objects of a shift-stable class controls
all bounded complexes whose homology belongs to the resolved class. -/
theorem leftOrthogonal_rightOrthogonal_of_bounded_of_epi
    [HasColimitsOfShape (Discrete ℕ) (DerivedCategory C)]
    [∀ n, PreservesColimitsOfShape (Discrete ℕ) (homologyFunctor C n)]
    (D : ObjectProperty C) (P : ObjectProperty (DerivedCategory C)) [P.IsStableUnderShift ℤ]
    (h : ∀ M, D M → ∃ (B : C) (p : B ⟶ M),
      D (kernel p) ∧ Epi p ∧ P ((singleFunctor C 0).obj B))
    {K : DerivedCategory C} (hK : TStructure.t.bounded K)
    (hD : ∀ i, D ((homologyFunctor C i).obj K)) :
    P.rightOrthogonal.leftOrthogonal K := by
  apply P.rightOrthogonal.leftOrthogonal.prop_of_bounded_of_homology hK
  intro i
  apply P.rightOrthogonal.leftOrthogonal.prop_of_iso
    (((singleFunctors C).shiftIso (-i) i 0 (neg_add_cancel i)).app _)
  exact P.rightOrthogonal.leftOrthogonal.le_shift (-i) _
    (leftOrthogonal_rightOrthogonal_singleFunctor_of_epi D P h (hD i))

end DerivedCategory
