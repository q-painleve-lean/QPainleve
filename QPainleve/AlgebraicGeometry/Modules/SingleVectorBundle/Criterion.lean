/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.SingleVectorBundle.Fiber
public import QPainleve.AlgebraicGeometry.Modules.Perfect.FlatPullback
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

/-- Flat pullback preserves the entire bundle locus, in both directions. -/
@[simp] theorem singleVectorBundleLocus_mapDerivedCategory_pullback
    (hK : isPerfect X K) (f : Y ⟶ X) [Flat f] :
    singleVectorBundleLocus ((Scheme.Modules.pullback f).mapDerivedCategory.obj K) n r =
      f ⁻¹ᵁ singleVectorBundleLocus K n r := by
  refine SetLike.ext fun y ↦ ?_
  change _ ↔ f y ∈ singleVectorBundleLocus K n r
  simp only [
    mem_singleVectorBundleLocus_iff_residueHomologyRank n r
      (isPerfect_mapDerivedCategory_pullback hK f),
    mem_singleVectorBundleLocus_iff_residueHomologyRank n r hK,
    residueHomologyRank_mapDerivedCategory_pullback]

end AlgebraicGeometry.Scheme.Modules
