/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import TauCeti.CategoryTheory.Triangulated.TStructure.Bounds
import QPainleve.CategoryTheory.Triangulated.TStructure.MapBijective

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

/-- At the lowest possible degree of `K`, taking cohomology identifies
maps from `M[0]` to `K[a]` with maps from `M` to `H^a(K)`. -/
noncomputable def homSingleShiftAddEquivOfIsGE
    (M : C) (K : DerivedCategory C) (a : ℤ) [K.IsGE a] :
    ((singleFunctor C 0).obj M ⟶ K⟦a⟧) ≃+ (M ⟶ (homologyFunctor C a).obj K) := by
  have := TStructure.t.isGE_shift K a a 0
  exact (AddEquiv.ofBijective (homologyFunctor C 0).mapAddHom
    (homologyFunctor_map_bijective_of_isLE_of_isGE _ _ 0)).trans
      (Linear.homCongr ℤ ((singleFunctorCompHomologyFunctorIso C 0).app M)
        (((homologyFunctor C 0).isoShift a).app K)).toAddEquiv

@[simp]
theorem homSingleShiftAddEquivOfIsGE_apply (M : C) (K : DerivedCategory C) (a : ℤ)
    [K.IsGE a] (f : (singleFunctor C 0).obj M ⟶ K⟦a⟧) :
    homSingleShiftAddEquivOfIsGE M K a f =
      (singleFunctorCompHomologyFunctorIso C 0).inv.app M ≫
        (homologyFunctor C 0).map f ≫ ((homologyFunctor C 0).isoShift a).hom.app K := by
  exact Category.assoc _ _ _

/-- The comparison at the lowest degree is natural in both variables. -/
theorem homSingleShiftAddEquivOfIsGE_naturality {M N : C} {K L : DerivedCategory C}
    (a : ℤ) [K.IsGE a] [L.IsGE a] (u : M ⟶ N)
    (f : (singleFunctor C 0).obj N ⟶ K⟦a⟧) (v : K ⟶ L) :
    homSingleShiftAddEquivOfIsGE M L a ((singleFunctor C 0).map u ≫ f ≫ v⟦a⟧') =
      u ≫ homSingleShiftAddEquivOfIsGE N K a f ≫ (homologyFunctor C a).map v := by
  simp only [homSingleShiftAddEquivOfIsGE_apply, Functor.map_comp, Category.assoc]
  have h₁ := (singleFunctorCompHomologyFunctorIso C 0).inv.naturality u
  have h₂ := ((homologyFunctor C 0).isoShift a).hom.naturality v
  simp only [Functor.comp_map, Functor.id_map, shift_homologyFunctor] at h₁ h₂
  rw [← Category.assoc, ← h₁, h₂, Category.assoc]

/-- If `K` has no cohomology below `a - 1`, vanishing of maps from `M` to
every shift of `K` by less than `a` is detected by `H^{a-1}(K)`. -/
theorem forall_subsingleton_hom_singleFunctor_shift_iff_of_isGE
    (M : C) (K : DerivedCategory C) (a : ℤ) [K.IsGE (a - 1)] :
    (∀ n < a, Subsingleton ((singleFunctor C 0).obj M ⟶ K⟦n⟧)) ↔
      Subsingleton (M ⟶ (homologyFunctor C (a - 1)).obj K) := by
  rw [← (homSingleShiftAddEquivOfIsGE M K (a - 1)).toEquiv.subsingleton_congr]
  refine ⟨fun h ↦ h (a - 1) (by lia), fun h n hn ↦ ?_⟩
  obtain rfl | hlt := eq_or_lt_of_le (show n ≤ a - 1 by lia)
  · exact h
  · have := TStructure.t.isGE_shift K (a - 1) n (a - 1 - n)
    exact subsingleton_of_forall_eq 0 fun f ↦ TStructure.t.zero f 0 (a - 1 - n)

end DerivedCategory
