/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Skyscraper.ClosedSupport
public import QPainleve.AlgebraicGeometry.Modules.Skyscraper.Smooth.Bounds

/-!
# Negative orthogonality to closed points on a surface

The support condition only concerns degree minus two. The criterion
characterizes the two ordinary degrees and the absence of a skyscraper
subobject in degree minus one. Residue fields need not equal the base field.
-/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Coherent

universe u w

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules] {K : DerivedCategory X.Modules}

local notation "P" x:arg =>
  (Functor.obj (singleFunctor X.Modules (0 : ℤ)) (skyscraperResidueField x))

variable [CompactSpace X]

section

variable [IsLocallyNoetherian X] [IsIntegral X] (hK : isPerfect X K)
    (hd : ∀ x : X, IsClosed ({x} : Set X) → x ∈ cohomologySupport K →
      IsRegularLocalRing (X.presheaf.stalk x) ∧ ringKrullDim (X.presheaf.stalk x) ≤ 2)

include hK hd

/-- For regular closed stalks of dimension at most two on the support,
if degree minus two misses a point, negative orthogonality from closed points
detects a lower bound and the absence of point-supported subsheaves in degree minus one. -/
theorem forall_subsingleton_hom_from_skyscraperResidueField_shift_iff_of_isRegularLocalRing
    (hs : ((homologyFunctor X.Modules (-2)).obj K).stalkSupport ≠ Set.univ) :
    (∀ x : X, IsClosed ({x} : Set X) → x ∈ cohomologySupport K →
      ∀ n : ℤ, n < 0 → Subsingleton (P x ⟶ K⟦n⟧)) ↔
      K.IsGE (-1) ∧
      ∀ (N : X.Modules) [N.IsQuasicoherent] [N.IsFiniteType],
        N.stalkSupport ⊆ closedPoints X →
          Subsingleton (N ⟶ (homologyFunctor X.Modules (-1)).obj K) := by
  have := DQCoh.mem_iff.mp (DQCoh.of_isPerfect hK) (0 - 1)
  constructor
  · intro h
    have hge : K.IsGE (0 - 1) := by
      simpa using
        (isGE_one_sub_iff_stalkSupport_ne_univ_of_isRegularLocalRing 2 hK hd h).mpr
          (by simpa using hs)
    exact ⟨hge,
      (forall_subsingleton_hom_from_skyscraperResidueField_shift_iff_of_stalkSupport
        0 (Set.Subset.refl (closedPoints X))).mp h⟩
  · rintro ⟨hge, hp⟩
    have : K.IsGE (0 - 1) := hge
    exact (forall_subsingleton_hom_from_skyscraperResidueField_shift_iff_of_stalkSupport
      (K := K) 0 (Set.Subset.refl (closedPoints X))).mpr hp

/-- For regular closed stalks of dimension at most two on the support,
excluding full support in degree minus two, the two point tests characterize
amplitude in degrees minus one and zero together with absence of point-supported
subsheaves in degree minus one. -/
theorem forall_subsingleton_hom_shift_skyscraperResidueField_iff_of_isRegularLocalRing
    (hs : ((homologyFunctor X.Modules (-2)).obj K).stalkSupport ≠ Set.univ) :
    (∀ x : X, IsClosed ({x} : Set X) → x ∈ cohomologySupport K →
      ∀ n : ℤ, n < 0 → Subsingleton (K ⟶ (P x)⟦n⟧) ∧ Subsingleton (P x ⟶ K⟦n⟧)) ↔
      K.IsGE (-1) ∧ K.IsLE 0 ∧
      ∀ (N : X.Modules) [N.IsQuasicoherent] [N.IsFiniteType],
        N.stalkSupport ⊆ closedPoints X →
          Subsingleton (N ⟶ (homologyFunctor X.Modules (-1)).obj K) := by
  have he := isLE_iff_subsingleton_hom_skyscraperResidueField_shift hK 0
  rw [neg_zero] at he
  have hf := forall_subsingleton_hom_from_skyscraperResidueField_shift_iff_of_isRegularLocalRing
    hK hd hs
  constructor
  · intro h
    obtain ⟨hge, hp⟩ := hf.mp (fun x hx hxK n hn ↦ (h x hx hxK n hn).2)
    exact ⟨hge, he.mpr (fun x hx hxK n hn ↦ (h x hx hxK n hn).1), hp⟩
  · rintro ⟨hge, hle, hp⟩ x hx hxK n hn
    exact ⟨he.mp hle x hx hxK n hn, hf.mpr ⟨hge, hp⟩ x hx hxK n hn⟩

end

variable (k : Type u) [Field k] [X.Over (Spec (.of k))]
    [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))] (hK : isPerfect X K)

include k hK

/-- On a smooth integral surface where degree minus two misses a point,
negative orthogonality from closed points detects a lower bound and the
absence of point-supported subsheaves in degree minus one. -/
theorem forall_subsingleton_hom_from_skyscraperResidueField_shift_iff_of_smooth_surface
    [IsIntegral X]
    (hs : ((homologyFunctor X.Modules (-2)).obj K).stalkSupport ≠ Set.univ) :
    (∀ x : X, IsClosed ({x} : Set X) → x ∈ cohomologySupport K →
      ∀ n : ℤ, n < 0 → Subsingleton (P x ⟶ K⟦n⟧)) ↔
      K.IsGE (-1) ∧
      ∀ (N : X.Modules) [N.IsQuasicoherent] [N.IsFiniteType],
        N.stalkSupport ⊆ closedPoints X →
          Subsingleton (N ⟶ (homologyFunctor X.Modules (-1)).obj K) := by
  let f := X ↘ Spec (.of k)
  obtain ⟨hf, hd⟩ := (smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq f 2).mp inferInstance
  have := LocallyOfFiniteType.isLocallyNoetherian f
  exact forall_subsingleton_hom_from_skyscraperResidueField_shift_iff_of_isRegularLocalRing
    hK (fun x hx _ ↦ ⟨isRegularLocalRing_stalk_of_smooth f x, (hd x hx).le⟩) hs

/-- On a smooth integral surface, excluding full support in degree minus
two, the two point tests characterize amplitude in degrees minus one and
zero together with absence of point-supported subsheaves in degree minus one. -/
theorem forall_subsingleton_hom_shift_skyscraperResidueField_iff_of_smooth_surface [IsIntegral X]
    (hs : ((homologyFunctor X.Modules (-2)).obj K).stalkSupport ≠ Set.univ) :
    (∀ x : X, IsClosed ({x} : Set X) → x ∈ cohomologySupport K →
      ∀ n : ℤ, n < 0 → Subsingleton (K ⟶ (P x)⟦n⟧) ∧ Subsingleton (P x ⟶ K⟦n⟧)) ↔
      K.IsGE (-1) ∧ K.IsLE 0 ∧
      ∀ (N : X.Modules) [N.IsQuasicoherent] [N.IsFiniteType],
        N.stalkSupport ⊆ closedPoints X →
          Subsingleton (N ⟶ (homologyFunctor X.Modules (-1)).obj K) := by
  let f := X ↘ Spec (.of k)
  obtain ⟨hf, hd⟩ := (smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq f 2).mp inferInstance
  have := LocallyOfFiniteType.isLocallyNoetherian f
  exact forall_subsingleton_hom_shift_skyscraperResidueField_iff_of_isRegularLocalRing
    hK (fun x hx _ ↦ ⟨isRegularLocalRing_stalk_of_smooth f x, (hd x hx).le⟩) hs

end AlgebraicGeometry.Scheme.Modules
