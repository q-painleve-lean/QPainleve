/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import TauCeti.CategoryTheory.Triangulated.TStructure.Bounds
import QPainleve.CategoryTheory.Triangulated.TStructure.MapBijective
import QPainleve.CategoryTheory.Shift.SingleFunctors

/-! # Maps into the bottom cohomology of a complex -/

public section

open CategoryTheory CategoryTheory.Limits

namespace DerivedCategory

universe w w' t t' v v' u u'

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{t} C]

/-- If the source is bounded above and the target bounded below at the same
degree, taking cohomology in that degree induces a bijection on morphisms. -/
theorem homologyFunctor_map_bijective_of_isLE_of_isGE (X K : DerivedCategory C)
    (a : ℤ) [X.IsLE a] [K.IsGE a] :
    Function.Bijective ((homologyFunctor C a).map : (X ⟶ K) → _) := by
  let L := (TStructure.t.truncLT (a + 1)).obj K
  have := TStructure.t.isGE_truncLT_obj K a (a + 1)
  have := TStructure.t.isLE_of_le L (a + 1 - 1) a
  have := isIso_homologyFunctor_map_truncLTι_app K (show a < a + 1 by lia)
  have hb := TStructure.t.bijective_postcomp_mor₁_of_isGE
    (TStructure.t.triangleLTGE_distinguished (a + 1) K) X a
    (by dsimp; infer_instance)
  rw [← hb.of_comp_iff (homologyFunctor C a).map]
  let e := (L.isoSingleFunctorHomology a).homToEquiv (Z := X)
  let i := asIso ((homologyFunctor C a).map ((TStructure.t.truncLTι (a + 1)).app K))
  convert! ((e.trans (homAddEquivOfIsLE (q := a) _).toEquiv).trans i.homToEquiv).bijective using 1
  funext f
  simp [e, i]

/-- Maps from a single object in the lowest possible degree of a complex
vanish exactly when maps to the cohomology in that degree vanish. -/
theorem subsingleton_hom_singleFunctor_iff_of_isGE (M : C) (K : DerivedCategory C)
    (a : ℤ) [K.IsGE a] :
    Subsingleton ((singleFunctor C a).obj M ⟶ K) ↔
      Subsingleton (M ⟶ (homologyFunctor C a).obj K) := by
  have hb := homologyFunctor_map_bijective_of_isLE_of_isGE ((singleFunctor C a).obj M) K a
  exact (Equiv.ofBijective _ hb).subsingleton_congr.trans
    ((singleFunctorCompHomologyFunctorIso C a).app M).homFromEquiv.subsingleton_congr

/-- A lower bound improves by one exactly when cohomology at the
bound vanishes. -/
theorem isGE_succ_iff_isZero_homology (K : DerivedCategory C) (a : ℤ) [K.IsGE a] :
    K.IsGE (a + 1) ↔ IsZero ((homologyFunctor C a).obj K) := by
  rw [isGE_iff]
  exact ⟨fun hz ↦ hz a (by lia), fun ha i hi ↦
    (Int.lt_add_one_iff.mp hi).eq_or_lt.elim (fun e ↦ e.symm ▸ ha)
      (fun e ↦ isZero_of_isGE K a i e)⟩

/-- If `K` has no cohomology below `a - 1`, vanishing of maps from `M` to
every shift of `K` by less than `a` is detected by `H^{a-1}(K)`. -/
theorem forall_subsingleton_hom_singleFunctor_shift_iff_of_isGE
    (M : C) (K : DerivedCategory C) (a : ℤ) [K.IsGE (a - 1)] :
    (∀ n < a, Subsingleton ((singleFunctor C 0).obj M ⟶ K⟦n⟧)) ↔
      Subsingleton (M ⟶ (homologyFunctor C (a - 1)).obj K) := by
  have hshift := (singleFunctors C).subsingleton_hom_shift_iff M K 0 (a - 1)
  rw [add_zero] at hshift
  rw [← subsingleton_hom_singleFunctor_iff_of_isGE, ← hshift]
  refine ⟨fun h ↦ h (a - 1) (by lia), fun h n hn ↦ ?_⟩
  obtain rfl | hlt := eq_or_lt_of_le (show n ≤ a - 1 by lia)
  · exact h
  · have := TStructure.t.isGE_shift K (a - 1) n (a - 1 - n)
    exact subsingleton_of_forall_eq 0 fun f ↦ TStructure.t.zero f 0 (a - 1 - n)

end DerivedCategory
