/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import QPainleve.AlgebraicGeometry.Modules.Restriction.BasicOpen
import QPainleve.AlgebraicGeometry.LineBundle.Frame.Basic

/-!
# Restriction where a line bundle section is nonvanishing

On an affine open with a frame, tensoring with the section acts in that frame by
multiplication by its coefficient. If this action is invertible, localizing at
the coefficient leaves the module of sections unchanged.
-/

public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent] {L : X.Modules}
  [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L]

/-- If tensoring a quasi-coherent module with a line bundle section is invertible, then
the module is the direct image of its restriction to the nonvanishing locus. -/
theorem isIso_restrictAdjunction_unit_app_of_isIso_tensorWithSection
    (s : Γ(L, ⊤)) [IsIso (M.tensorWithSection s)] :
    IsIso ((restrictAdjunction (L.nonvanishingLocus s).ι).unit.app M) := by
  let B := {U : X.Opens // IsAffineOpen U ∧ ∃ e : Γ(L, U), U ≤ L.nonvanishingLocus e}
  refine Hom.isIso_of_isBasis _ (B := fun U : B ↦ U.val) ?_ ?_
  · apply Opens.isBasis_iff_nbhd.mpr
    intro W x hx
    obtain ⟨U, hU, hxU, hUW⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hx
    obtain ⟨e, he⟩ := L.exists_mem_nonvanishingLocus_of_isAffineOpen hU hxU
    let j := homOfLE (L.nonvanishingLocus_le e)
    refine ⟨_, ⟨⟨_, hU.nonvanishingLocus e, L.presheaf.map j.op e, ?_⟩, rfl⟩, he,
      (L.nonvanishingLocus_le e).trans hUW⟩
    rw [nonvanishingLocus_map, inf_idem]
  · rintro ⟨U, hU, e, he⟩
    obtain ⟨r, hr⟩ := L.surjective_smul_of_le_nonvanishingLocus he (L.presheaf.map U.leTop.op s)
    have h : Function.Bijective fun x : Γ(M, U) ↦ r • x := by
      apply ((bijective_tmulRight_of_le_nonvanishingLocus M e he).of_comp_iff' _).mp
      convert ConcreteCategory.bijective_of_isIso ((M.tensorWithSection s).app U) using 1
      funext x
      simp only [Function.comp_apply, LinearMap.map_smul, tensorWithSection_app_apply, ← hr,
        tmulRight_smul]
    let j := (L.nonvanishingLocus s).ι
    have hj : j ''ᵁ j ⁻¹ᵁ U = X.basicOpen r := by
      rw [Hom.image_preimage_eq_opensRange_inf, Opens.opensRange_ι, inf_comm,
        L.basicOpen_eq_inf_nonvanishingLocus U.leTop s he hr]
    rw [restrictAdjunction_unit_app_app]
    exact M.isIso_map_basicOpen_of_bijective_smul hU.isCompact hU.isQuasiSeparated r h
      (j.image_preimage_le U) hj

end AlgebraicGeometry.Scheme.Modules
