/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Restriction
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Affine.Submodule

/-! # Detecting inclusions on a neighbourhood of the quotient support -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData

variable {X : Scheme.{u}} {M : X.Modules} [M.IsQuasicoherent]
    (D E : M.AffineSubmoduleData)

/-- Membership in the subsheaf can be tested after restriction to a
neighbourhood of the part where the quotient may be nonzero. -/
theorem mem_sections_iff_map_mem_of_closure_stalkSupport_subset
    {U V W : X.Opens} (i : U ⟶ V) (hi : W ⊓ V ≤ U)
    (h : closure D.quotient.stalkSupport ⊆ W) (s : Γ(M, V)) :
    s ∈ D.sections V ↔ M.presheaf.map i.op s ∈ D.sections U := by
  refine ⟨D.map_mem_sections i, fun hs ↦ ?_⟩
  have := D.quotient.isIso_map_of_inf_le_of_closure_stalkSupport_subset i hi h
  rw [← D.π_app_eq_zero_iff] at hs ⊢
  apply (ConcreteCategory.bijective_of_isIso (D.quotient.presheaf.map i.op)).injective
  rw [map_zero]
  exact (D.π.mapPresheaf.naturality_apply i.op s).symm.trans hs

/-- Inclusion into a subsheaf with quotient supported inside an affine
open can be tested on that open. No support condition is needed on the
other quotient. -/
theorem forall_submodule_le_iff_of_closure_stalkSupport_subset (U : X.affineOpens)
    (h : closure E.quotient.stalkSupport ⊆ U.val) :
    (∀ W, D.submodule W ≤ E.submodule W) ↔ D.submodule U ≤ E.submodule U := by
  refine ⟨fun h ↦ h U, fun hU W s hs ↦ ?_⟩
  rw [← D.sections_eq] at hs
  rw [← E.sections_eq]
  let i := homOfLE (show U.val ⊓ W.val ≤ W.val from inf_le_right)
  rw [E.mem_sections_iff_map_mem_of_closure_stalkSupport_subset i le_rfl h,
    E.mem_sections_iff]
  intro V hV
  have hle : V.val ≤ U.val := hV.trans inf_le_left
  have hsub : D.submodule V ≤ E.submodule V := by
    rw [D.submodule_eq_span hle, E.submodule_eq_span hle]
    exact Submodule.span_mono (Set.image_mono hU)
  exact hsub ((D.mem_sections_iff.mp (D.map_mem_sections i hs)) V hV)

end AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData
