/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Morphisms.AffineNeighborhood.Basic
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Excision
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Fpqc
public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Basic

/-! # Recognizing a graph line from local affine neighbourhoods of its support -/

public section

open CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- The graph criterion only needs relative affineness near the support,
locally on the base. Neither finite type nor separation is assumed. -/
theorem graphLineProperty_iff_isInvertible_pushforward_of_hasLocallyAffineNeighborhood
    (M : Core X.Modules) [M.of.IsQuasicoherent]
    (h : f.HasLocallyAffineNeighborhood (closure M.of.stalkSupport)) :
    f.graphLineProperty M ↔ SheafOfModules.isInvertible S ((pushforward f).obj M.of) := by
  refine ⟨fun h ↦ h.isInvertible_pushforward, fun hL ↦ ?_⟩
  obtain ⟨B, hb, U, V, hu⟩ := h.exists_cover isClosed_closure
  have hc := Scheme.zariskiTopology_le_fpqcTopology _
    (S.openCoverOfIsOpenCover B hb).mem_grothendieckTopology
  apply (f.graphLineProperty_iff_of_mem_fpqcTopology M
    (fun s ↦ (isPullback_morphismRestrict f (B s)).flip) hc).mpr
  intro s
  obtain ⟨hUV, hv, hd⟩ := hu s
  let j := (f ⁻¹ᵁ B s).ι
  let N := (Scheme.Modules.restrictFunctor j).obj M.of
  have hz : IsZero (N.restrict (U s).ι) := by
    rw [(U s).ι.isZero_restrict_iff_disjoint_stalkSupport, Scheme.Opens.range_ι,
      show N.stalkSupport = j ⁻¹' M.of.stalkSupport from stalkSupport_restrictFunctor j M.of]
    exact hd.mono_right (Set.preimage_mono subset_closure)
  refine (f ∣_ B s).graphLineProperty.prop_of_iso
    (Core.isoMk ((restrictFunctorIsoPullback j).app M.of)) ?_
  apply ((f ∣_ B s).graphLineProperty_iff_isInvertible_pushforward_of_isZero_restrict
    hUV (Core.mk N) hz).mpr
  exact (SheafOfModules.isInvertible _).prop_of_iso ((restrictPushforwardIso f (B s)).app M.of)
    (show SheafOfModules.isInvertible _ (((pushforward f).obj M.of).restrict (B s).ι)
      from inferInstance)

end AlgebraicGeometry.Scheme.Hom
