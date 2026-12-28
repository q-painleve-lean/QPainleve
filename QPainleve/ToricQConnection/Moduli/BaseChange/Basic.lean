/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.WeightAction.BaseChange
public import QPainleve.ToricQConnection.Moduli.WeightAction
import QPainleve.ToricQConnection.Filtration.ScalarExtension
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-! # Scalar extension of the groupoid of filtered modules in fixed origins -/

public noncomputable section

open Module TauCeti TensorProduct
open TwistedMonoidAlgebra (of)
open CategoryTheory QPainleve.IntegralTorus

universe w u

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {hN : finrank ℤ N = 2}

namespace QPainleve.ToricQConnection.FilteredModule

variable {ι R : Type*} [Fintype ι] [CommRing R] {v : ι → N} {d : ι → ℤ}
    {q : Rˣ} {t : ι → Rˣ}

variable {X Y : FilteredModule.{w, u} o hN v d q t}

variable (S : Type w) [CommRing S] [Algebra R S]

local notation "φ" => Units.map (algebraMap R S : R →* S)

/-- Extend the action, take images of the steps, and tensor the intertwiners.
This works for any coefficient algebra, including nonflat ones. -/
@[expose, implicit_reducible]
def baseChange : FilteredModule.{w, u} o hN v d q t ⥤
    FilteredModule.{w, max w u} o hN v d (φ q) (fun i ↦ φ (t i)) where
  obj X := {
    carrier := ModuleCat.of S (S ⊗[R] X.carrier)
    action := baseChangeAction X.action S
    step i n := (X.step i n).baseChange S
    filtration := by
      simp only [baseChangeAction_of]
      exact X.filtration.baseChange S }
  map {X Y} f := {
    equiv := LinearEquiv.baseChange R S _ _ f.equiv
    intertwine := intertwines_baseChangeAction X.action S Y.action f.equiv.toLinearMap f.intertwine
    map_step i n := by
      change ((X.step i n).baseChange S).map (f.equiv.toLinearMap.baseChange S) =
        (Y.step i n).baseChange S
      rw [← Submodule.baseChange_map, f.map_step] }
  map_id X := by exact Arrow.ext (LinearEquiv.baseChange_refl R S X.carrier)
  map_comp f g := by exact Arrow.ext (LinearEquiv.baseChange_trans R S _ _ f.equiv g.equiv)

/-- The underlying module of scalar extension is the tensor product. -/
@[simp] theorem baseChange_carrier (X : FilteredModule.{w, u} o hN v d q t) :
    ((baseChange S).obj X).carrier = ModuleCat.of S (S ⊗[R] X.carrier) := (rfl)

@[simp] theorem baseChange_action (X : FilteredModule.{w, u} o hN v d q t) :
    ((baseChange S).obj X).action = baseChangeAction X.action S := (rfl)

/-- Base change carries the normalized operator to the operator normalized
using the image of the centre coordinate. -/
@[simp] theorem baseChange_normalized (X : FilteredModule.{w, u} o hN v d q t) (i : ι) :
    ((baseChange S).obj X).normalized i = (X.normalized i).baseChange S := by
  rw [normalized_eq_smul, normalized_eq_smul, LinearMap.baseChange_smul, ← map_inv, Units.coe_map]
  change algebraMap R S ((t i)⁻¹ : Rˣ).val • baseChangeAction X.action S (of _) = _
  rw [baseChangeAction_of, algebraMap_smul]

/-- The scalar extension functor preserves all the labelled submodules. -/
@[simp] theorem baseChange_step (X : FilteredModule.{w, u} o hN v d q t) (i : ι) (n : ℤ) :
    ((baseChange S).obj X).step i n = (X.step i n).baseChange S := (rfl)

@[simp] theorem baseChange_map_equiv (f : X ⟶ Y) :
    ((baseChange S).map f).equiv = LinearEquiv.baseChange R S _ _ f.equiv := (rfl)

/-- A filtered arrow out of an extended module is determined on the original vectors. -/
theorem baseChange_hom_ext {Z : FilteredModule.{w, max w u} o hN v d (φ q) (φ ∘ t)}
    {f g : (baseChange S).obj X ⟶ Z}
    (h : ∀ x : X.carrier, f.equiv (1 ⊗ₜ[R] x) = g.equiv (1 ⊗ₜ[R] x)) : f = g := by
  apply Arrow.ext
  apply LinearEquiv.toLinearMap_injective
  exact LinearMap.ext_one_tmul h

end QPainleve.ToricQConnection.FilteredModule
