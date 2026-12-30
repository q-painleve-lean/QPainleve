/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange

/-!
# Kernel ideals on affine schemes

If a morphism from an affine scheme factors through an affine open, its kernel ideal
is computed by the ring map on that open.
-/

public section

open CategoryTheory Limits
open AlgebraicGeometry.Scheme.IdealSheafData

namespace AlgebraicGeometry.IsAffineOpen

/-- If `p` factors through an affine open `U` by `Spec.map ψ`, the kernel ideal of `p`
on `U` is the kernel of `ψ`. -/
theorem ideal_ker_eq_of_SpecMap_comp_fromSpec_eq {Y : Scheme} {U : Y.Opens} (hU : IsAffineOpen U)
    {R : CommRingCat} {ψ : Γ(Y, U) ⟶ R} {p : Spec R ⟶ Y} [QuasiCompact p]
    (hψ : Spec.map ψ ≫ hU.fromSpec = p) : p.ker.ideal ⟨U, hU⟩ = RingHom.ker ψ.hom := by
  have h := ker_eq_comap_of_isPullback_of_isOpenImmersion hU.fromSpec
    (IsPullback.of_vert_isIso_mono (snd := 𝟙 (Spec R)) ⟨by simpa using hψ⟩)
  rw [Scheme.Hom.ker_Spec_map, comap_fromSpec_eq_ofIdealTop] at h
  exact (ofIdealSpec_injective h).symm

end AlgebraicGeometry.IsAffineOpen
