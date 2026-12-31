/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.AffineSubmodule.Support

/-! # Modification along an affine chart by a lattice of finite colength -/

public noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData

variable {X : Scheme.{u}} [JacobsonSpace X] {M : X.Modules} [M.IsQuasicoherent]
    (U : X.affineOpens) [QuasiCompact U.val.ι] (S : Submodule Γ(X, U) Γ(M, U))
    (hS : IsFiniteLength Γ(X, U) (Γ(M, U) ⧸ S))

/-- The subsheaf with sections `S` on `U` that agrees with `M` outside `U`. -/
def ofFiniteColength : M.AffineSubmoduleData :=
  (existsUnique_submodule_eq_and_stalkSupport_subset_of_isFiniteLength U S hS).choose

@[simp] theorem ofFiniteColength_submodule :
    (ofFiniteColength U S hS).submodule U = S :=
  (existsUnique_submodule_eq_and_stalkSupport_subset_of_isFiniteLength U S hS).choose_spec.1.1

/-- The support in the ambient scheme is exactly the image of the affine support. -/
theorem stalkSupport_quotient_ofFiniteColength :
    (ofFiniteColength U S hS).quotient.stalkSupport =
      U.property.fromSpec '' Module.support Γ(X, U) (Γ(M, U) ⧸ S) := by
  have h : (ofFiniteColength U S hS).quotient.stalkSupport ⊆ U.val :=
    (existsUnique_submodule_eq_and_stalkSupport_subset_of_isFiniteLength U S hS).choose_spec.1.2
  have e := (ofFiniteColength U S hS).inter_stalkSupport_quotient U
  rwa [ofFiniteColength_submodule, Set.inter_eq_self_of_subset_right h] at e

/-- A subsheaf is contained in the modification exactly when its sections
on the chart are contained in the chosen lattice. -/
theorem forall_submodule_le_ofFiniteColength_iff (D : M.AffineSubmoduleData) :
    (∀ W, D.submodule W ≤ (ofFiniteColength U S hS).submodule W) ↔ D.submodule U ≤ S := by
  have hc : closure (ofFiniteColength U S hS).quotient.stalkSupport ⊆ U.val := by
    rw [stalkSupport_quotient_ofFiniteColength,
      (U.property.isClosed_image_support_of_isFiniteLength hS).closure_eq]
    exact (Set.image_subset_range _ _).trans U.property.range_fromSpec.le
  rw [D.forall_submodule_le_iff_of_closure_stalkSupport_subset _ U hc, ofFiniteColength_submodule]

end AlgebraicGeometry.Scheme.Modules.AffineSubmoduleData
