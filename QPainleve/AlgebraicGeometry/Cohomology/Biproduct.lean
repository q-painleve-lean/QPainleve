/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Biproduct
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product

/-! # Cohomology of a tensor product with a binary biproduct -/

public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

open CategoryTheory.Limits MonoidalCategory

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryCoproducts

/-- Cohomology of tensoring with a biproduct, in the coordinates of the two summands. -/
def cohomologyTensorBiprodLinearEquiv (k : Type u) [CommRing k] [X.Over (Spec (.of k))]
    (E M N : X.Modules) (n : ℕ) :
    Cohomology (E ⊗ (M ⊞ N)) n ≃ₗ[k] Cohomology (E ⊗ M) n × Cohomology (E ⊗ N) n :=
  (cohomologyBaseLinearEquivOfIso k ((tensorLeft E).mapBiprod M N) n).trans
    (cohomologyBiprodLinearEquiv k _ _ n)

variable (k : Type u) [CommRing k] [X.Over (Spec (.of k))] (E M N : X.Modules) (n : ℕ)

local notation "T" => tensorLeft E

@[simp] theorem cohomologyTensorBiprodLinearEquiv_apply (x : Cohomology (E ⊗ (M ⊞ N)) n) :
    cohomologyTensorBiprodLinearEquiv k E M N n x =
      (cohomologyMapBaseLinear k X ((T).map biprod.fst) n x,
        cohomologyMapBaseLinear k X ((T).map biprod.snd) n x) := by
  erw [cohomologyTensorBiprodLinearEquiv, LinearEquiv.trans_apply,
    cohomologyBaseLinearEquivOfIso_apply, cohomologyBiprodLinearEquiv_apply,
    ← LinearMap.comp_apply, ← cohomologyMapBaseLinear_comp,
    ← LinearMap.comp_apply, ← cohomologyMapBaseLinear_comp,
    Functor.mapBiprod_hom, biprod.lift_fst, biprod.lift_snd]

@[simp] theorem cohomologyTensorBiprodLinearEquiv_symm_apply
    (v : Cohomology (E ⊗ M) n × Cohomology (E ⊗ N) n) :
    (cohomologyTensorBiprodLinearEquiv k E M N n).symm v =
      cohomologyMapBaseLinear k X ((T).map biprod.inl) n v.1 +
        cohomologyMapBaseLinear k X ((T).map biprod.inr) n v.2 := by
  erw [cohomologyTensorBiprodLinearEquiv, LinearEquiv.symm_trans_apply,
    cohomologyBaseLinearEquivOfIso_symm_apply, cohomologyBiprodLinearEquiv_symm_apply,
    map_add, ← LinearMap.comp_apply, ← cohomologyMapBaseLinear_comp,
    ← LinearMap.comp_apply, ← cohomologyMapBaseLinear_comp,
    Functor.mapBiprod_inv, biprod.inl_desc, biprod.inr_desc]

/-- The two coordinates of a lift after tensoring and taking cohomology. -/
theorem cohomologyTensorBiprodLinearEquiv_map_lift {P : X.Modules} (f : P ⟶ M) (g : P ⟶ N)
    (x : Cohomology (E ⊗ P) n) :
    cohomologyTensorBiprodLinearEquiv k E M N n
        (cohomologyMapBaseLinear k X ((T).map (biprod.lift f g)) n x) =
      (cohomologyMapBaseLinear k X ((T).map f) n x,
        cohomologyMapBaseLinear k X ((T).map g) n x) := by
  erw [cohomologyTensorBiprodLinearEquiv, LinearEquiv.trans_apply,
    cohomologyBaseLinearEquivOfIso_apply,
    ← LinearMap.comp_apply _ _ x, ← cohomologyMapBaseLinear_comp,
    biprod.map_lift_mapBiprod, cohomologyBiprodLinearEquiv_apply,
    ← LinearMap.comp_apply, ← cohomologyMapBaseLinear_comp,
    ← LinearMap.comp_apply, ← cohomologyMapBaseLinear_comp, biprod.lift_fst, biprod.lift_snd]

/-- A descent map on the biproduct adds the maps on the two coordinates. -/
theorem cohomologyMapBaseLinear_map_desc_tensorBiprodLinearEquiv_symm {P : X.Modules}
    (f : M ⟶ P) (g : N ⟶ P) (x : Cohomology (E ⊗ M) n) (y : Cohomology (E ⊗ N) n) :
    cohomologyMapBaseLinear k X ((T).map (biprod.desc f g)) n
        ((cohomologyTensorBiprodLinearEquiv k E M N n).symm (x, y)) =
      cohomologyMapBaseLinear k X ((T).map f) n x +
        cohomologyMapBaseLinear k X ((T).map g) n y := by
  erw [cohomologyTensorBiprodLinearEquiv, LinearEquiv.symm_trans_apply,
    cohomologyBaseLinearEquivOfIso_symm_apply,
    ← LinearMap.comp_apply, ← cohomologyMapBaseLinear_comp,
    biprod.mapBiprod_inv_map_desc, cohomologyBiprodLinearEquiv_symm_apply, map_add,
    ← LinearMap.comp_apply, ← cohomologyMapBaseLinear_comp,
    ← LinearMap.comp_apply, ← cohomologyMapBaseLinear_comp, biprod.inl_desc, biprod.inr_desc]

end AlgebraicGeometry.Scheme.Modules
