/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Curves.Node.Period.PairIso
public import QPainleve.SignedClusterModularGroup.Realization.Surface.Classes

/-!
# Lifting a signed Torelli isomorphism to a numbered pair

The closed boundary immersion identifies its source with the boundary subscheme.
The isomorphism on that subscheme determines the map on the original boundary.
-/

public section

open AlgebraicGeometry CategoryTheory DihedralGroup TauCeti.AlgebraicGeometry
open Scheme.IdealSheafData

namespace QPainleve.SignedClusterModularGroup

open SurfacePair (surfaceIso)

/-- A signed Torelli isomorphism of the boundary subschemes lifts to the original
numbered pairs with the same maps on the ambient surfaces and boundary images. -/
theorem NumberedSurfacePair.exists_pairIso_of_signedTorelli
    {K : Type*} [Field K] [IsSepClosed K] {n : ℕ} [NeZero n]
    {P₀ P₁ : NumberedSurfacePair K n}
    {G : LineBundleClass P₁.surface → LineBundleClass P₀.surface} {act : DihedralGroup n}
    (e : SignedTorelliPairIso (D := P₀.boundaryIdeal) (E := P₁.boundaryIdeal)
      P₀.imageCycle P₁.imageCycle G act) :
    ∃ f : P₀.pair ≅ P₁.pair,
      (surfaceIso f).hom = e.surfaceIso.hom ∧ SurfacePair.imagePairIso f = e.boundaryIso := by
  obtain ⟨f, hf⟩ := P₀.exists_pairIso_of_boundaryIdeal P₁.toSurfacePair e.surfaceIso
    (comp_over e.surfaceIso.hom (Spec (.of K))) e.comap_surfaceIso_hom
  refine ⟨f, hf, Iso.ext ((cancel_mono P₁.boundaryIdeal.subschemeι).mp ?_)⟩
  rw [SurfacePair.imagePairIso_hom_comp, e.boundaryIso_hom_comp, hf]

end QPainleve.SignedClusterModularGroup
