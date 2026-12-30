/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Kernel ideals and supports on affine charts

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

namespace AlgebraicGeometry.Scheme.IdealSheafData

/-- On an affine chart the spectrum of the quotient maps onto the support
of the ideal sheaf inside that chart. -/
theorem image_range_comap_quotientMk {X : Scheme} (I : X.IdealSheafData)
    {W : X.Opens} (hW : IsAffineOpen W) :
    hW.fromSpec '' Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (I.ideal ⟨W, hW⟩))) =
      (I.support : Set X) ∩ W := by
  have hr : Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (I.ideal ⟨W, hW⟩))) =
      hW.fromSpec ⁻¹' (I.support : Set X) := by
    rw [I.fromSpec_preimage_support hW]
    exact PrimeSpectrum.range_comap_quotientMk_eq_zeroLocus _
  erw [hr, Set.image_preimage_eq_inter_range, hW.range_fromSpec]

end AlgebraicGeometry.Scheme.IdealSheafData
