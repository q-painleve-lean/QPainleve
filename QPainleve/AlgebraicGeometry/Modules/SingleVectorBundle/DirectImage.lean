/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Derived.Affine.Supported
public import QPainleve.AlgebraicGeometry.Modules.SingleVectorBundle.Locus

/-! # The single-bundle condition on total direct images after base change -/

public section

open CategoryTheory DerivedCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Coherent

universe u v w v' w'

namespace CategoryTheory.IsPullback

/-- On the affine neighbourhood locus of the closed support, one can test
for a single vector bundle either before or after commuting direct image
with base change. The local comparison need not glue to a global one. -/
theorem mem_singleVectorBundleLocus_totalDirectImage_derivedPullback_iff
    {X S Y T : Scheme.{u}} {p : Y ⟶ X} {q : Y ⟶ T} {f : X ⟶ S} {g : T ⟶ S}
    [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} S.Modules]
    [HasDerivedCategory.{v'} Y.Modules] [HasDerivedCategory.{w'} T.Modules]
    (H : IsPullback p q f g) (n : ℤ) (r : ℕ) {K : DerivedCategory X.Modules}
    (h : Flat f ∨ Flat g) (hK : DQCoh X K) {t : T}
    (ht : g t ∈ f.affineNeighborhoodLocus (closure (cohomologySupport K))) :
    t ∈ singleVectorBundleLocus (q.totalDirectImage.obj (p.derivedPullback.obj K)) n r ↔
      t ∈ singleVectorBundleLocus (g.derivedPullback.obj (f.totalDirectImage.obj K)) n r := by
  obtain ⟨V, hv, -, -, ⟨e⟩⟩ :=
    H.exists_isAffineOpen_iso_derivedRestrict_totalDirectImage_derivedPullback h hK ht
      (TopologicalSpace.Opens.mem_top _)
  let := HasDerivedCategory.standard V.toScheme.Modules
  have he := singleVectorBundleLocus_eq_of_iso _ n r e
  rw [singleVectorBundleLocus_derivedRestrict, singleVectorBundleLocus_derivedRestrict] at he
  exact SetLike.ext_iff.mp he ⟨t, hv⟩

end CategoryTheory.IsPullback
