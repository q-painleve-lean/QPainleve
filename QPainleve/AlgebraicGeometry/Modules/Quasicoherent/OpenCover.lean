/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Restriction
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

/-! # Quasi-coherence on open charts -/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- Quasi-coherence can be checked on pullbacks along an open cover,
with arbitrary open immersions as charts. -/
theorem isQuasicoherent_iff_pullback_of_isOpenCover_opensRange
    {X : Scheme.{u}} (M : X.Modules) {I : Type*} {Y : I → Scheme.{u}} (p : ∀ i, Y i ⟶ X)
    [∀ i, IsOpenImmersion (p i)]
    (hp : TopologicalSpace.IsOpenCover fun i ↦ (p i).opensRange) :
    M.IsQuasicoherent ↔ ∀ i, ((pullback (p i)).obj M).IsQuasicoherent := by
  refine ⟨fun _ i ↦ inferInstance, fun h ↦ ?_⟩
  apply (M.isQuasicoherent_iff_of_iSup_eq_top _ hp).mpr
  intro i
  exact (SheafOfModules.isQuasicoherent (p i).opensRange.toScheme.ringCatSheaf).prop_of_iso
    ((restrictFunctorOpensRangeIsoPullback (p i)).app M).symm
    (show ((pullback (p i).isoOpensRange.inv).obj ((pullback (p i)).obj M)).IsQuasicoherent
      from inferInstance)

end AlgebraicGeometry.Scheme.Modules
