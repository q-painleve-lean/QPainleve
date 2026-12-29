/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived.Locus.AffineNeighborhood
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived.Locus.Fiber

/-! # Recognition of graph neighbourhoods one fiber at a time -/

public section

open TauCeti.AlgebraicGeometry
open CategoryTheory CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Coherent

universe u v v'

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{v'} S.Modules]
    (f : X ⟶ S) (n : ℤ) {K : DerivedCategory X.Modules}

variable (hK : DQCoh X K)
    (hf : IsClosedMap ((closure (cohomologySupport K)).domRestrict f)) {s : S}

include hK hf

/-- Only the supported fiber at the chosen point has to be small.
No bound on any nearby fiber and no global perfection hypothesis is required. -/
theorem mem_derivedGraphLineLocus_iff_subsingleton_and_mem_singleVectorBundleLocus :
    s ∈ f.derivedGraphLineLocus n (Core.mk K) ↔
      (f ⁻¹' {s} ∩ closure (cohomologySupport K)).Subsingleton ∧
        s ∈ singleVectorBundleLocus (f.totalDirectImage.obj K) n 1 := by
  constructor
  · intro hs
    obtain ⟨x, -, hx, -⟩ :=
      f.exists_singleton_and_isIso_residueFieldMap_of_mem_derivedGraphLineLocus n K hs
    rw [hx]
    rw [f.derivedGraphLineLocus_eq_inf_singleVectorBundleLocus n K hK] at hs
    exact ⟨Set.subsingleton_singleton, hs.2⟩
  · rintro ⟨hi, h⟩
    rw [f.derivedGraphLineLocus_eq_inf_singleVectorBundleLocus n K hK]
    exact ⟨f.mem_affineNeighborhoodLocus_of_subsingleton hf hi, h⟩

/-- Over the line-bundle locus of the total direct image, a supported fiber
fitting in one affine chart over an affine base chart is automatically a
singleton with unchanged residue field. -/
theorem exists_singleton_of_mem_singleVectorBundleLocus_of_isAffineOpen
    (hs : s ∈ singleVectorBundleLocus (f.totalDirectImage.obj K) n 1)
    {B : S.Opens} (hsB : s ∈ B) (hb : IsAffineOpen B)
    {W : X.Opens} (hw : IsAffineOpen W) (hle : W ≤ f ⁻¹ᵁ B)
    (hz : f ⁻¹' {s} ∩ closure (cohomologySupport K) ⊆ W) :
    ∃ x : X, x ∈ cohomologySupport K ∧
      f ⁻¹' {s} ∩ closure (cohomologySupport K) = {x} ∧ IsIso (f.residueFieldMap x) := by
  apply f.exists_singleton_and_isIso_residueFieldMap_of_mem_derivedGraphLineLocus n K
  rw [f.derivedGraphLineLocus_eq_inf_singleVectorBundleLocus n K hK]
  exact ⟨(f.mem_affineNeighborhoodLocus_iff_of_isClosedMap hf).mpr
    ⟨B, hsB, hb, W, hw, hle, hz⟩, hs⟩

/-- If the base has affine diagonal, one may test using an affine open
of the source alone. -/
theorem mem_derivedGraphLineLocus_iff_exists_isAffineOpen_and_mem_singleVectorBundleLocus
    [IsAffineHom (Limits.pullback.diagonal (Limits.terminal.from S))] :
    s ∈ f.derivedGraphLineLocus n (Core.mk K) ↔
      (∃ W : X.Opens, IsAffineOpen W ∧ f ⁻¹' {s} ∩ closure (cohomologySupport K) ⊆ W) ∧
        s ∈ singleVectorBundleLocus (f.totalDirectImage.obj K) n 1 := by
  rw [f.derivedGraphLineLocus_eq_inf_singleVectorBundleLocus n K hK,
    ← f.mem_affineNeighborhoodLocus_iff_exists_isAffineOpen hf]
  rfl

end AlgebraicGeometry.Scheme.Hom
