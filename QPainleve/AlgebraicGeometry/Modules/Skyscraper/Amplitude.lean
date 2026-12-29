/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Skyscraper.Gap
public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Torsion
public import QPainleve.AlgebraicGeometry.Modules.CohomologySupport.Perfect
import QPainleve.Algebra.Homology.DerivedCategory.Homology.Bottom

/-! # Closed-point tests for the ordinary cohomology of a perfect complex -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open TauCeti.AlgebraicGeometry.Coherent

universe u w

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules] {K : DerivedCategory X.Modules}
  (hK : isPerfect X K) (hsupp : IsCompact (cohomologySupport K))

local notation "P" x:arg =>
  (Functor.obj (singleFunctor X.Modules (0 : ℤ)) (skyscraperResidueField x))

include hK hsupp

/-- Testing a single shift at the closed points of the support suffices
to detect a gap in ordinary cohomology. -/
theorem isZero_homology_of_subsingleton_hom_skyscraperResidueField_shift
    (i : ℤ) (h : ∀ x : X, IsClosed ({x} : Set X) → x ∈ cohomologySupport K →
      Subsingleton (K ⟶ (P x)⟦-i⟧)) :
    IsZero ((homologyFunctor X.Modules i).obj K) := by
  have := DQCoh.mem_iff.mp (DQCoh.of_isPerfect hK) i
  apply (isZero_iff_forall_subsingleton_stalk_of_isCompact _ hsupp
    (isClosed_cohomologySupport hK) (fun _ hx ↦ mem_cohomologySupport_iff.mpr ⟨i, hx⟩)).mpr
  intro x hx
  apply subsingleton_stalk_homology_of_subsingleton_hom_skyscraperResidueField_shift x hK
  exact (subsingleton_hom_skyscraperResidueField_shift_iff_mem_cohomologySupport_imp x _).mpr
    (h x hx)

/-- On an integral scheme a gap one degree earlier makes vanishing
equivalent to having a zero stalk somewhere. -/
theorem isZero_homology_iff_stalkSupport_ne_univ_of_subsingleton_hom_skyscraperResidueField_shift
    [IsIntegral X] (i : ℤ)
    (h : ∀ x : X, IsClosed ({x} : Set X) → x ∈ cohomologySupport K →
      Subsingleton (K ⟶ (P x)⟦1 - i⟧)) :
    IsZero ((homologyFunctor X.Modules i).obj K) ↔
      ((homologyFunctor X.Modules i).obj K).stalkSupport ≠ Set.univ := by
  have := DQCoh.mem_iff.mp (DQCoh.of_isPerfect hK) i
  apply isZero_iff_stalkSupport_ne_univ_of_isTorsionFree _ hsupp
    (isClosed_cohomologySupport hK) (fun _ hx ↦ mem_cohomologySupport_iff.mpr ⟨i, hx⟩)
  intro x hx
  apply isTorsionFree_stalk_homology_of_subsingleton_hom_skyscraperResidueField_shift x hK
  exact (subsingleton_hom_skyscraperResidueField_shift_iff_mem_cohomologySupport_imp x _).mpr
    (h x hx)

/-- Maps to closed points in the support detect an upper bound on cohomology. -/
theorem isLE_iff_subsingleton_hom_skyscraperResidueField_shift (b : ℤ) :
    K.IsLE b ↔
      ∀ x : X, IsClosed ({x} : Set X) → x ∈ cohomologySupport K →
        ∀ n : ℤ, n < -b → Subsingleton (K ⟶ (P x)⟦n⟧) := by
  constructor
  · intro hb x _ _ n hn
    have := TStructure.t.isGE_shift (P x) 0 n (-n)
    exact subsingleton_of_forall_eq 0 fun f ↦ TStructure.t.zero f b (-n)
  · intro h
    exact (isLE_iff K b).mpr fun i hi ↦
      isZero_homology_of_subsingleton_hom_skyscraperResidueField_shift hK hsupp i
        fun x hx hxK ↦ h x hx hxK _ (by lia)

/-- Vanishing of maps to points above a cutoff bounds ordinary
cohomology from below, when the cohomology support is compact. -/
theorem isGE_of_subsingleton_hom_skyscraperResidueField_shift (a : ℤ)
    (h : ∀ x : X, IsClosed ({x} : Set X) → x ∈ cohomologySupport K →
      ∀ n : ℤ, -a < n → Subsingleton (K ⟶ (P x)⟦n⟧)) :
    K.IsGE a :=
  (isGE_iff K a).mpr fun i hi ↦
    isZero_homology_of_subsingleton_hom_skyscraperResidueField_shift hK hsupp i
      fun x hx hxK ↦ h x hx hxK _ (by lia)

/-- At the lower bound obtained from points the only obstruction
to improving the bound by one is full support in that degree. -/
theorem isGE_succ_iff_stalkSupport_ne_univ_of_subsingleton_hom_skyscraperResidueField_shift
    [IsIntegral X] (a : ℤ)
    (h : ∀ x : X, IsClosed ({x} : Set X) → x ∈ cohomologySupport K →
      ∀ n : ℤ, -a < n → Subsingleton (K ⟶ (P x)⟦n⟧)) :
    K.IsGE (a + 1) ↔ ((homologyFunctor X.Modules a).obj K).stalkSupport ≠ Set.univ := by
  rw [← isZero_homology_iff_stalkSupport_ne_univ_of_subsingleton_hom_skyscraperResidueField_shift
    hK hsupp a (fun x hx hxK ↦ h x hx hxK _ (by lia))]
  have := isGE_of_subsingleton_hom_skyscraperResidueField_shift hK hsupp a h
  exact isGE_succ_iff_isZero_homology K a

/-- If the lowest possible cohomology misses even one point, a shift interval for maps
to closed points gives a strictly shorter ordinary cohomology interval.
On a surface the shift interval from zero to two gives degrees minus one and zero. -/
theorem isGE_succ_and_isLE_of_stalkSupport_ne_univ_of_subsingleton_hom_skyscraperResidueField_shift
    [IsIntegral X] (a b : ℤ)
    (hs : ((homologyFunctor X.Modules a).obj K).stalkSupport ≠ Set.univ)
    (h : ∀ x : X, IsClosed ({x} : Set X) → x ∈ cohomologySupport K →
      ∀ n : ℤ, n < -b ∨ -a < n → Subsingleton (K ⟶ (P x)⟦n⟧)) :
    K.IsGE (a + 1) ∧ K.IsLE b := by
  exact ⟨(isGE_succ_iff_stalkSupport_ne_univ_of_subsingleton_hom_skyscraperResidueField_shift
      hK hsupp a (fun x hx hxK n hn ↦ h x hx hxK n (.inr hn))).mpr hs,
    (isLE_iff_subsingleton_hom_skyscraperResidueField_shift hK hsupp b).mpr
      fun x hx hxK n hn ↦ h x hx hxK n (.inl hn)⟩

end AlgebraicGeometry.Scheme.Modules
