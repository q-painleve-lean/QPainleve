/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Basic
import QPainleve.AlgebraicGeometry.Modules.Restriction.Unit

/-! # Restriction and the support of a module -/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} {N M : X.Modules}

/-- A monomorphism restricts to an isomorphism exactly on opens missing
the stalk support of its cokernel. -/
theorem isIso_restrictFunctor_map_iff_disjoint_stalkSupport_cokernel
    (j : Y ⟶ X) [IsOpenImmersion j] (i : N ⟶ M) [Mono i] :
    IsIso ((restrictFunctor j).map i) ↔ Disjoint (Set.range j) (cokernel i).stalkSupport := by
  rw [← j.isZero_restrict_iff_disjoint_stalkSupport]
  rw [isIso_iff_mono_and_epi, and_iff_right (inferInstance : Mono ((restrictFunctor j).map i)),
    Preadditive.epi_iff_isZero_cokernel]
  exact (PreservesCokernel.iso (restrictFunctor j) i).isZero_iff.symm

variable (M) {U V : X.Opens}

/-- A module whose support has closure in an open is the direct image
of its restriction to that open. -/
theorem isIso_restrictAdjunction_unit_app_of_closure_stalkSupport_subset
    (h : closure M.stalkSupport ⊆ U) : IsIso ((restrictAdjunction U.ι).unit.app M) := by
  let W : X.Opens := ⟨(closure M.stalkSupport)ᶜ, isClosed_closure.isOpen_compl⟩
  have hw : W ⊔ U = ⊤ := by
    refine top_unique fun x _ ↦ or_iff_not_imp_left.mpr fun hx ↦ h ?_
    exact not_not.mp hx
  apply isIso_restrictAdjunction_unit_app_of_isZero hw
  rw [W.ι.isZero_restrict_iff_disjoint_stalkSupport, Scheme.Opens.range_ι]
  exact Set.disjoint_left.mpr fun _ hx hx' ↦ hx (subset_closure hx')

/-- Sections extend uniquely from any smaller open that contains the
portion of the larger open lying in the chosen neighbourhood of the support. -/
theorem isIso_map_of_inf_le_of_closure_stalkSupport_subset {W : X.Opens} (i : U ⟶ V)
    (hi : W ⊓ V ≤ U) (h : closure M.stalkSupport ⊆ W) : IsIso (M.presheaf.map i.op) := by
  have := M.isIso_restrictAdjunction_unit_app_of_closure_stalkSupport_subset h
  have e (A : X.Opens) : IsIso (M.presheaf.map
      (homOfLE (show W ⊓ A ≤ A from inf_le_right)).op) := by
    have hu : IsIso (((restrictAdjunction W.ι).unit.app M).app A) := by infer_instance
    rw [restrictAdjunction_unit_app_app] at hu
    have he : W.ι ''ᵁ (W.ι ⁻¹ᵁ A) = W ⊓ A := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    have he' : homOfLE (W.ι.image_preimage_le A) = eqToHom he ≫ homOfLE inf_le_right :=
      Subsingleton.elim _ _
    rw [he', op_comp, Functor.map_comp] at hu
    exact (isIso_comp_right_iff _ (M.presheaf.map (eqToHom he).op)).mp hu
  have he : W ⊓ V = W ⊓ U :=
    le_antisymm (le_inf inf_le_left hi) (inf_le_inf_left _ (leOfHom i))
  have hi' : IsIso (M.presheaf.map (homOfLE hi).op) := by
    have h' : homOfLE hi = eqToHom he ≫ homOfLE inf_le_right := Subsingleton.elim _ _
    rw [h', op_comp, Functor.map_comp]
    have := e U
    infer_instance
  apply (isIso_comp_right_iff _ (M.presheaf.map (homOfLE hi).op)).mp
  rw [← Functor.map_comp]
  exact e V

end AlgebraicGeometry.Scheme.Modules
