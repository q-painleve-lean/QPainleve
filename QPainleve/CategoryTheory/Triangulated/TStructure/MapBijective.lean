/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Triangulated.TStructure.TExact
import TauCeti.CategoryTheory.Triangulated.TStructure.Bounds

/-!
# Comparing morphisms after truncation

For a t-exact functor, bijectivity on morphisms from a bounded-above object to a
bounded-below object can be checked after truncating both to the common range.
-/

public section

open CategoryTheory Limits Triangulated Pretriangulated Function

namespace CategoryTheory

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

/-- A triangle with first term strictly below the target induces a bijection
on morphisms into that target by precomposition with its second map. -/
theorem Triangulated.TStructure.bijective_precomp_mor₂_of_isLE (v : TStructure C) {T : Triangle C}
    (hT : T ∈ distTriang C) (Y : C) (b : ℤ) (h : v.IsLE T.obj₁ (b - 1)) [v.IsGE Y b] :
    Bijective fun f : T.obj₃ ⟶ Y ↦ T.mor₂ ≫ f := by
  constructor
  · intro f g e
    obtain ⟨k, hk⟩ := Triangle.yoneda_exact₃ _ hT (f - g)
      (by rw [Preadditive.comp_sub, sub_eq_zero]; exact e)
    have := v.isLE_shift T.obj₁ (b - 1) 1 (b - 2) (by lia)
    rw [← sub_eq_zero, hk, v.zero_of_isLE_of_isGE k (b - 2) b (by lia) this inferInstance,
      comp_zero]
  · intro f
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ hT f
      (v.zero_of_isLE_of_isGE _ (b - 1) b (by lia) h inferInstance)
    exact ⟨g, hg.symm⟩

/-- A triangle with last term strictly above the source induces a bijection
on morphisms out of that source by postcomposition with its first map. -/
theorem Triangulated.TStructure.bijective_postcomp_mor₁_of_isGE (v : TStructure C) {T : Triangle C}
    (hT : T ∈ distTriang C) (X : C) (a : ℤ) (h : v.IsGE T.obj₃ (a + 1)) [v.IsLE X a] :
    Bijective fun f : X ⟶ T.obj₁ ↦ f ≫ T.mor₁ := by
  constructor
  · intro f g e
    obtain ⟨k, hk⟩ := Triangle.coyoneda_exact₂ _ (inv_rot_of_distTriang _ hT) (f - g)
      (by rw [Preadditive.sub_comp, sub_eq_zero]; exact e)
    have := v.isGE_shift T.obj₃ (a + 1) (-1) (a + 2) (by lia)
    rw [← sub_eq_zero, hk, v.zero_of_isLE_of_isGE k a (a + 2) (by lia) inferInstance this,
      zero_comp]
  · intro f
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ hT f
      (v.zero_of_isLE_of_isGE _ a (a + 1) (by lia) inferInstance h)
    exact ⟨g, hg.symm⟩

namespace Functor

variable (G : C ⥤ D) [G.CommShift ℤ] [G.IsTriangulated] (v : TStructure C) (t : TStructure D)
  (X Y : C)

/-- Truncate the source below a common lower bound for the target and its image. -/
theorem map_bijective_iff_truncGE (b : ℤ) [G.RightTExact v t] [v.IsGE Y b]
    [t.IsGE (G.obj Y) b] :
    Bijective (G.map : (X ⟶ Y) → _) ↔ Bijective (G.map : ((v.truncGE b).obj X ⟶ Y) → _) := by
  have h := v.triangleLTGE_distinguished b X
  have h₁ := v.bijective_precomp_mor₂_of_isLE h Y b (by dsimp; infer_instance)
  have h₂ := t.bijective_precomp_mor₂_of_isLE (G.map_distinguished _ h) (G.obj Y) b
    (G.isLE_obj v t ((v.truncLT b).obj X) (b - 1))
  rw [← h₁.of_comp_iff G.map, ← h₂.of_comp_iff' G.map]
  simp [Function.comp_def]

/-- Truncate the target above a common upper bound for the source and its image. -/
theorem map_bijective_iff_truncLT (a : ℤ) [G.LeftTExact v t] [v.IsLE X a]
    [t.IsLE (G.obj X) a] :
    Bijective (G.map : (X ⟶ Y) → _) ↔
      Bijective (G.map : (X ⟶ (v.truncLT (a + 1)).obj Y) → _) := by
  have h := v.triangleLTGE_distinguished (a + 1) Y
  have h₁ := v.bijective_postcomp_mor₁_of_isGE h X a (by dsimp; infer_instance)
  have h₂ := t.bijective_postcomp_mor₁_of_isGE (G.map_distinguished _ h) (G.obj X) a
    (G.isGE_obj v t ((v.truncGE (a + 1)).obj Y) (a + 1))
  rw [← h₁.of_comp_iff G.map, ← h₂.of_comp_iff' G.map]
  simp [Function.comp_def]

/-- For a t-exact functor, restrict the comparison of morphisms to the common range. -/
theorem map_bijective_iff_truncGE_truncLT (a b : ℤ) [G.TExact v t]
    [v.IsLE X a] [v.IsGE Y b] :
    Bijective (G.map : (X ⟶ Y) → _) ↔
      Bijective (G.map : ((v.truncGE b).obj X ⟶ (v.truncLT (a + 1)).obj Y) → _) := by
  have := G.isGE_obj v t Y b
  have := G.isLE_obj v t ((v.truncGE b).obj X) a
  exact (G.map_bijective_iff_truncGE v t X Y b).trans
    (G.map_bijective_iff_truncLT v t _ Y a)

end Functor

end CategoryTheory
