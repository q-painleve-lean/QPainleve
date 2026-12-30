/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.FiniteProjectiveDimension.Locus
public import TauCeti.AlgebraicGeometry.Modules.Localization

/-! # Finite projective resolutions of sections on principal opens -/

public section

open AlgebraicGeometry TensorProduct

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- For a quasi-coherent module on a quasi-compact quasi-separated open `U`, the sections
on `D(s)` have a finite projective resolution of length at most `n` exactly when that bound
holds for the sections over `U` at each prime of its coordinate ring avoiding `s`. Coherence
and finite presentation are required only after inverting `s`. -/
theorem isFPD_sections_basicOpen_iff (M : X.Modules) [M.IsQuasicoherent]
    {U : X.Opens} (hc : IsCompact (U : Set X)) (hs : IsQuasiSeparated (U : Set X))
    (s : Γ(X, U))
    [Module.FinitePresentation Γ(X, X.basicOpen s) Γ(M, X.basicOpen s)]
    [TauCeti.IsCoherentRing Γ(X, X.basicOpen s)] (n : ℕ) :
    TauCeti.Module.IsFPD Γ(X, X.basicOpen s) Γ(M, X.basicOpen s) n ↔
      (PrimeSpectrum.basicOpen s : Set (PrimeSpectrum Γ(X, U))) ⊆
        TauCeti.Module.fpdLocus Γ(X, U) Γ(M, U) n := by
  have : IsLocalization.Away s Γ(X, X.basicOpen s) := isLocalization_basicOpen_of_qcqs hc hs s
  have hb := (isLocalizedModule_iff_isBaseChange (Submonoid.powers s)
    Γ(X, X.basicOpen s) _).mp (M.isLocalizedModule_basicOpenRestrict_of_qcqs hc hs s)
  have : Module.FinitePresentation Γ(X, X.basicOpen s) (Γ(X, X.basicOpen s) ⊗[Γ(X, U)] Γ(M, U)) :=
    .of_equiv hb.equiv.symm
  rw [← TauCeti.Module.isFPD_away_iff _ Γ(X, X.basicOpen s) s n]
  exact ⟨TauCeti.Module.IsFPD.of_equiv hb.equiv.symm, TauCeti.Module.IsFPD.of_equiv hb.equiv⟩

end AlgebraicGeometry.Scheme.Modules
