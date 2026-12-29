/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.SingleVectorBundle.Fiber
import QPainleve.AlgebraicGeometry.Modules.Pullback.Derived
public import QPainleve.AlgebraicGeometry.Modules.ResidueHomologyRank.Affine

/-! # Derived fibre criterion for a vector bundle in one degree -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open TauCeti TauCeti.AlgebraicGeometry TauCeti.DerivedDeRham

universe u v w v' w'

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} Y.Modules]
    {K : DerivedCategory X.Modules} (n : ℤ) (r : ℕ)

/-- Compute the bundle locus in affine coordinates. -/
theorem preimage_singleVectorBundleLocus_eq_of_tilde
    {R : CommRingCat.{u}} [HasDerivedCategory.{v'} (ModuleCat.{u} R)]
    [HasDerivedCategory.{w'} (Spec R).Modules] {i : Spec R ⟶ X} [IsOpenImmersion i]
    {P : DerivedCategory (ModuleCat.{u} R)} (hP : IsPerfect R P)
    (e : (tilde.functor R).mapDerivedCategory.obj P ≅ i.derivedRestrict.obj K) :
    (i ⁻¹ᵁ singleVectorBundleLocus K n r : Set (Spec R)) = P.singleDegreeHomologyRankLocus n r := by
  rw [← singleVectorBundleLocus_derivedRestrict,
    ← singleVectorBundleLocus_eq_of_iso _ n r e,
    singleVectorBundleLocus_mapDerivedCategory_tilde P hP]

/-- Membership in the bundle locus is a condition on the derived residue fibre. -/
theorem mem_singleVectorBundleLocus_iff_residueHomologyRank
    (hK : isPerfect X K) (x : X) :
    x ∈ singleVectorBundleLocus K n r ↔
      ∀ i, residueHomologyRank K x i = if i = n then (r : Cardinal) else 0 := by
  let := fun U : X.Opens ↦ HasDerivedCategory.standard U.toScheme.Modules
  obtain ⟨U, hU, hx, P, hP, ⟨e⟩⟩ := exists_isAffineOpen_of_isPerfect hK x
  let := HasDerivedCategory.standard (Spec Γ(X, U)).Modules
  let := HasDerivedCategory.standard (ModuleCat.{u} Γ(X, U))
  obtain ⟨M, hM, ⟨d⟩⟩ := hU.exists_isPerfect_iso_derivedRestrict_fromSpec hP e
  obtain ⟨(p : PrimeSpectrum Γ(X, U)), rfl⟩ : x ∈ Set.range hU.fromSpec := by
    rw [hU.range_fromSpec]
    exact hx
  let a := algebraMap Γ(X, U) p.asIdeal.ResidueField
  have hp : p.asIdeal = RingHom.ker a := p.asIdeal.ker_algebraMap_residueField.symm
  change p ∈ (hU.fromSpec ⁻¹ᵁ singleVectorBundleLocus K n r : Set (Spec Γ(X, U))) ↔ _
  rw [preimage_singleVectorBundleLocus_eq_of_tilde n r hM d]
  simp only [residueHomologyRank_eq_of_tilde d a hp]
  exact M.mem_singleDegreeHomologyRankLocus_iff a hp n r

/-- It suffices to know perfection near the point being tested. -/
theorem mem_singleVectorBundleLocus_iff_residueHomologyRank_of_isPerfect_derivedRestrict
    {U : X.Opens} [HasDerivedCategory.{w} U.toScheme.Modules] {x : X} (hx : x ∈ U)
    (hU : isPerfect U.toScheme (U.ι.derivedRestrict.obj K)) :
    x ∈ singleVectorBundleLocus K n r ↔
      ∀ i, residueHomologyRank K x i = if i = n then (r : Cardinal) else 0 := by
  have h := mem_singleVectorBundleLocus_iff_residueHomologyRank n r hU ⟨x, hx⟩
  simp only [singleVectorBundleLocus_derivedRestrict,
    residueHomologyRank_derivedRestrict (K := K) U.ι ⟨x, hx⟩] at h
  exact h

/-- A bundle presentation supplies both local perfection and the fibre ranks. -/
theorem mem_singleVectorBundleLocus_iff_exists_isPerfect_and_residueHomologyRank (x : X) :
    x ∈ singleVectorBundleLocus K n r ↔
      (∃ U : X.Opens, x ∈ U ∧
        letI := HasDerivedCategory.standard U.toScheme.Modules
        isPerfect U.toScheme (U.ι.derivedRestrict.obj K)) ∧
      ∀ i, residueHomologyRank K x i = if i = n then (r : Cardinal) else 0 := by
  constructor
  · intro h
    obtain ⟨U, hx, hU⟩ := (mem_singleVectorBundleLocus_iff K n r).mp h
    let := HasDerivedCategory.standard U.toScheme.Modules
    have hp := isSingleVectorBundle.isPerfect hU
    exact ⟨⟨U, hx, hp⟩,
      (mem_singleVectorBundleLocus_iff_residueHomologyRank_of_isPerfect_derivedRestrict
        n r hx hp).mp h⟩
  · rintro ⟨⟨U, hx, hp⟩, hr⟩
    let := HasDerivedCategory.standard U.toScheme.Modules
    exact (mem_singleVectorBundleLocus_iff_residueHomologyRank_of_isPerfect_derivedRestrict
      n r hx hp).mpr hr

/-- A local bundle presentation determines the ranks without global perfection. -/
theorem residueHomologyRank_of_mem_singleVectorBundleLocus {n : ℤ} {r : ℕ} {x : X}
    (h : x ∈ singleVectorBundleLocus K n r) (i : ℤ) :
    residueHomologyRank K x i = if i = n then (r : Cardinal) else 0 :=
  ((mem_singleVectorBundleLocus_iff_exists_isPerfect_and_residueHomologyRank n r x).mp h).2 i

/-- The rank-zero test is vanishing of the derived residue fibre. -/
theorem mem_singleVectorBundleLocus_zero_iff_exists_isPerfect_and_isZero (x : X)
    [HasDerivedCategory.{v'} (ModuleCat.{u} (IsLocalRing.ResidueField (X.presheaf.stalk x)))] :
    x ∈ singleVectorBundleLocus K n 0 ↔
      (∃ U : X.Opens, x ∈ U ∧
        letI := HasDerivedCategory.standard U.toScheme.Modules
        isPerfect U.toScheme (U.ι.derivedRestrict.obj K)) ∧
      letI := HasDerivedCategory.standard (ModuleCat.{u} (X.presheaf.stalk x))
      IsZero ((derivedExtendScalars (IsLocalRing.residue (X.presheaf.stalk x))).obj
        ((linearStalkFunctor x).mapDerivedCategory.obj K)) := by
  let := HasDerivedCategory.standard (ModuleCat.{u} (X.presheaf.stalk x))
  rw [mem_singleVectorBundleLocus_iff_exists_isPerfect_and_residueHomologyRank n 0]
  refine and_congr_right' ?_
  simp only [Nat.cast_zero, ite_self, residueHomologyRank_def,
    isZero_iff_forall_isZero_homologyFunctor_obj, ModuleCat.isZero_iff_subsingleton]
  exact forall_congr' fun i ↦ by rw [fieldHomologyRank_eq, rank_zero_iff]

/-- Flat pullback preserves bundle presentations locally, for any complex. -/
theorem preimage_singleVectorBundleLocus_le_mapDerivedCategory_pullback
    (f : Y ⟶ X) [Flat f] :
    f ⁻¹ᵁ singleVectorBundleLocus K n r ≤
      singleVectorBundleLocus ((Scheme.Modules.pullback f).mapDerivedCategory.obj K) n r := by
  intro y hy
  obtain ⟨U, hu, hU⟩ := (mem_singleVectorBundleLocus_iff K n r (x := f y)).mp hy
  let := HasDerivedCategory.standard U.toScheme.Modules
  let := HasDerivedCategory.standard (f ⁻¹ᵁ U).toScheme.Modules
  have sq : CommSq (f ⁻¹ᵁ U).ι (f ∣_ U) f U.ι := ⟨by simp⟩
  exact (mem_singleVectorBundleLocus_iff _ _ _).mpr ⟨f ⁻¹ᵁ U, hu,
    (isSingleVectorBundle _ _ _).prop_of_iso
      (sq.mapDerivedCategoryPullbackCompDerivedRestrictIso.app K).symm
      (isSingleVectorBundle.mapDerivedCategory_pullback hU (f ∣_ U))⟩

/-- Flat pullback commutes with the bundle locus when the complex is perfect
near each point of the image. -/
@[simp] theorem singleVectorBundleLocus_mapDerivedCategory_pullback
    (f : Y ⟶ X) [Flat f]
    (hK : ∀ y : Y, ∃ U : X.Opens, f y ∈ U ∧
      letI := HasDerivedCategory.standard U.toScheme.Modules
      isPerfect U.toScheme (U.ι.derivedRestrict.obj K)) :
    singleVectorBundleLocus ((Scheme.Modules.pullback f).mapDerivedCategory.obj K) n r =
      f ⁻¹ᵁ singleVectorBundleLocus K n r := by
  refine le_antisymm ?_ (preimage_singleVectorBundleLocus_le_mapDerivedCategory_pullback n r f)
  intro y hy
  refine (mem_singleVectorBundleLocus_iff_exists_isPerfect_and_residueHomologyRank
    n r (f y)).mpr ⟨hK y, fun i ↦ ?_⟩
  simpa only [residueHomologyRank_mapDerivedCategory_pullback] using
    residueHomologyRank_of_mem_singleVectorBundleLocus hy i

end AlgebraicGeometry.Scheme.Modules
