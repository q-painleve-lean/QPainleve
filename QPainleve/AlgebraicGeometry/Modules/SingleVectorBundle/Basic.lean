/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.VectorBundle.Rank.OpenCover
public import TauCeti.AlgebraicGeometry.Modules.Perfect.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
import QPainleve.AlgebraicGeometry.VectorBundle.Zero

/-! # A vector bundle placed in one degree -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open TauCeti.AlgebraicGeometry

universe u v w

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} [HasDerivedCategory.{v} X.Modules]

/-- Derived objects represented by a rank `r` vector bundle in degree `n`. -/
def isSingleVectorBundle (X : Scheme.{u}) [HasDerivedCategory.{v} X.Modules]
    (n : ℤ) (r : ℕ) : ObjectProperty (DerivedCategory X.Modules) :=
  (isVectorBundleOfRank X r).map (singleFunctor X.Modules n)

variable (X) in
theorem isSingleVectorBundle_def (n : ℤ) (r : ℕ) :
    isSingleVectorBundle X n r = (isVectorBundleOfRank X r).map (singleFunctor X.Modules n) :=
  (rfl)

variable (K : DerivedCategory X.Modules) (n : ℤ) (r : ℕ)

theorem _root_.DerivedCategory.isSingleVectorBundle_iff_exists_iso :
    isSingleVectorBundle X n r K ↔
      ∃ M, isVectorBundleOfRank X r M ∧ Nonempty (K ≅ (singleFunctor X.Modules n).obj M) :=
  (ObjectProperty.prop_map_iff _ _ _).trans
    (exists_congr fun _ ↦ and_congr_right fun _ ↦ Iso.nonempty_iso_symm _ _)

/-- Only the cohomology in degree `n` can survive, and it must have the prescribed rank. -/
theorem _root_.DerivedCategory.isSingleVectorBundle_iff :
    isSingleVectorBundle X n r K ↔
      (∀ i : ℤ, i ≠ n → IsZero ((homologyFunctor X.Modules i).obj K)) ∧
        isVectorBundleOfRank X r ((homologyFunctor X.Modules n).obj K) :=
  (K.isSingleVectorBundle_iff_exists_iso n r).trans (exists_iso_singleFunctor_iff _ _ _)

instance : (isSingleVectorBundle X n r).IsClosedUnderIsomorphisms := by
  rw [isSingleVectorBundle_def]
  infer_instance

/-- On an object already presented in the given degree, only the sheaf condition remains. -/
@[simp] theorem isSingleVectorBundle_singleFunctor_iff (M : X.Modules) :
    isSingleVectorBundle X n r ((singleFunctor X.Modules n).obj M) ↔
      isVectorBundleOfRank X r M := by
  refine ⟨?_, (isVectorBundleOfRank X r).prop_map_obj (singleFunctor X.Modules n)⟩
  rintro ⟨N, hN, ⟨e⟩⟩
  exact (isVectorBundleOfRank X r).prop_of_iso ((singleFunctor X.Modules n).preimageIso e) hN

/-- In rank zero the choice of degree is immaterial. -/
@[simp] theorem _root_.DerivedCategory.isSingleVectorBundle_zero_iff :
    isSingleVectorBundle X n 0 K ↔ IsZero K := by
  rw [isSingleVectorBundle_iff, isVectorBundleOfRank_zero,
    isZero_iff_forall_isZero_homologyFunctor_obj]
  exact ⟨fun ⟨h, hn⟩ i ↦ if hi : i = n then hi.symm ▸ hn else h i hi,
    fun h ↦ ⟨fun i _ ↦ h i, h n⟩⟩

/-- In rank one the coefficient module is a line on the original scheme. -/
theorem _root_.DerivedCategory.isSingleVectorBundle_one_iff :
    isSingleVectorBundle X n 1 K ↔
      ∃ L : InvertibleSheaf X, Nonempty (K ≅ (singleFunctor X.Modules n).obj L.obj) := by
  rw [isSingleVectorBundle_iff_exists_iso, isVectorBundleOfRank_one]
  exact ⟨fun ⟨M, h, e⟩ ↦ ⟨⟨M, h⟩, e⟩, fun ⟨L, e⟩ ↦ ⟨L.obj, L.property, e⟩⟩

/-- A vector bundle placed in one degree is perfect. -/
theorem isSingleVectorBundle.isPerfect {n : ℤ} {r : ℕ} {K : DerivedCategory X.Modules}
    (hK : isSingleVectorBundle X n r K) : isPerfect X K := by
  obtain ⟨M, hM, ⟨e⟩⟩ := (isSingleVectorBundle_iff_exists_iso _ _ _).mp hK
  obtain ⟨hf, _⟩ := isVectorBundleOfRank_iff.mp hM
  exact (AlgebraicGeometry.Scheme.Modules.isPerfect X).prop_of_iso e.symm
    (isPerfect_singleFunctor_obj hf n)

variable [HasDerivedCategory.{w} Y.Modules]

/-- Restriction is computed on the individual cohomology sheaves. -/
theorem _root_.DerivedCategory.isSingleVectorBundle_derivedRestrict_iff
    (j : Y ⟶ X) [IsOpenImmersion j] :
    isSingleVectorBundle Y n r (j.derivedRestrict.obj K) ↔
      (∀ i : ℤ, i ≠ n → IsZero (((homologyFunctor X.Modules i).obj K).restrict j)) ∧
        isVectorBundleOfRank Y r (((homologyFunctor X.Modules n).obj K).restrict j) := by
  rw [isSingleVectorBundle_iff]
  let e (i : ℤ) := ((restrictFunctor j).mapDerivedCategoryCompHomologyFunctorIso i).app K
  exact and_congr (forall_congr' fun i ↦ forall_congr' fun _ ↦ (e i).isZero_iff)
    ((isVectorBundleOfRank _ _).prop_iff_of_iso (e n))

/-- Flat pullback preserves a vector bundle in one degree and its rank. -/
theorem isSingleVectorBundle.mapDerivedCategory_pullback {n : ℤ} {r : ℕ}
    {K : DerivedCategory X.Modules} (hK : isSingleVectorBundle X n r K) (f : Y ⟶ X) [Flat f] :
    isSingleVectorBundle Y n r ((Scheme.Modules.pullback f).mapDerivedCategory.obj K) := by
  obtain ⟨M, hM, ⟨e⟩⟩ := (isSingleVectorBundle_iff_exists_iso _ _ _).mp hK
  let F := Scheme.Modules.pullback f
  exact (isSingleVectorBundle_iff_exists_iso _ _ _).mpr
    ⟨_, isVectorBundleOfRank_pullback f hM,
      ⟨F.mapDerivedCategory.mapIso e ≪≫ (F.mapDerivedCategorySingleFunctor n).app M⟩⟩

/-- Restricting a bundle in one degree preserves the degree and the rank. -/
theorem isSingleVectorBundle.derivedRestrict {n : ℤ} {r : ℕ} {K : DerivedCategory X.Modules}
    (hK : isSingleVectorBundle X n r K) (j : Y ⟶ X) [IsOpenImmersion j] :
    isSingleVectorBundle Y n r (j.derivedRestrict.obj K) := by
  exact (isSingleVectorBundle _ _ _).prop_of_iso
    ((NatIso.mapDerivedCategory (restrictFunctorIsoPullback j)).app K).symm
    (hK.mapDerivedCategory_pullback j)

/-- Concentration and rank descend without a chosen bundle or descent datum. -/
theorem _root_.DerivedCategory.isSingleVectorBundle_iff_of_iSup_eq_top {ι : Type*}
    (U : ι → X.Opens) (hU : iSup U = ⊤)
    [∀ i, HasDerivedCategory.{w} (U i).toScheme.Modules] :
    isSingleVectorBundle X n r K ↔ ∀ i,
      isSingleVectorBundle (U i).toScheme n r ((U i).ι.derivedRestrict.obj K) := by
  simp only [isSingleVectorBundle_derivedRestrict_iff]
  rw [isSingleVectorBundle_iff, isVectorBundleOfRank_iff_of_iSup_eq_top U hU]
  simp only [isZero_iff_of_iSup_eq_top U hU]
  exact ⟨fun h i ↦ ⟨fun j hj ↦ h.1 j hj i, h.2 i⟩,
    fun h ↦ ⟨fun j hj i ↦ (h i).1 j hj, fun i ↦ (h i).2⟩⟩

end AlgebraicGeometry.Scheme.Modules
