/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.MayerVietoris.Zero.Basic

/-! # Noetherian modules of sections extending across a two-open cover -/

public section

open CategoryTheory Function LinearMap AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.sectionsBaseModule

/-- If global sections are Noetherian, so is any module embedded in the overlap
whose values extend from both opens. Neither extension has to be unique. -/
theorem isNoetherian_of_injective_of_mem_range_sectionsRestrictionLinear
    {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {M : X.Modules} [IsNoetherian R (Cohomology M 0)] {U V : X.Opens} (hUV : U ⊔ V = ⊤)
    {W : Type*} [AddCommGroup W] [Module R W] (f : W →ₗ[R] Γ(M, U ⊓ V)) (hi : Injective f)
    (hl : ∀ w, f w ∈ range (sectionsRestrictionLinear M (homOfLE (inf_le_left : U ⊓ V ≤ U))))
    (hr : ∀ w, f w ∈ range (sectionsRestrictionLinear M (homOfLE (inf_le_right : U ⊓ V ≤ V)))) :
    IsNoetherian R W := by
  let e := LinearEquiv.refl R Γ(M, U ⊓ V)
  let g := f.codRestrict (range (cohomologyZeroRestriction e)) fun w ↦
    (mem_range_cohomologyZeroRestriction_iff hUV e _).mpr ⟨hl w, hr w⟩
  exact isNoetherian_of_injective g fun _ _ h ↦ hi (congrArg Subtype.val h)

end TauCeti.AlgebraicGeometry
