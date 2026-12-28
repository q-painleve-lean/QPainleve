/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Moduli.BaseChange.Parameters
import QPainleve.Algebra.MonoidAlgebra.Twisted.Intertwiner
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Scalar extension of filtered modules along the identity
-/

public noncomputable section

open Module TauCeti Multiplicative TensorProduct
open TwistedMonoidAlgebra (of)
open CategoryTheory QPainleve.IntegralTorus

universe w u

namespace QPainleve.ToricQConnection.FilteredModule

variable {N : Type*} [AddCommGroup N] [Free ℤ N]
    {ι : Type*} {R : Type w} [Fintype ι] [CommRing R]
    {o : Orientation ℤ N (Fin 2)} {hN : finrank ℤ N = 2}
    {v : ι → N} {d : ι → ℤ} {q : Rˣ} {t : ι → Rˣ}

/-- The tensor unit constraint is a natural filtered intertwiner. -/
def baseChangeId :
    baseChangeTo.{w, max w u} (q := q) (t := t) (o := o) (hN := hN) (v := v) (d := d)
      (p := q) (s := t) rfl rfl ≅ 𝟭 _ :=
  NatIso.ofComponents (fun X ↦ (Groupoid.isoEquivHom _ _).symm
    (show (baseChangeTo (p := q) (s := t) rfl rfl).obj X ⟶ X from
      ⟨TensorProduct.lid R X.carrier, by
        apply (TwistedMonoidAlgebra.semiconj_iff_of _ _
          (TensorProduct.lid R X.carrier).toLinearMap).mpr
        intro m
        erw [baseChangeTo_action_of]
        intro z
        obtain ⟨x, rfl⟩ := (TensorProduct.lid R X.carrier).symm.surjective z
        simp,
        fun i n ↦ by
          erw [baseChangeTo_step, Submodule.map_baseChange_self _ LinearMap.id (by simp),
            Submodule.map_id]⟩))
    (by
      intro X Y f
      apply hom_ext
      intro z
      change TensorProduct.lid R Y.carrier (f.equiv.toLinearMap.baseChange R z) =
        f.equiv (TensorProduct.lid R X.carrier z)
      obtain ⟨x, rfl⟩ := (TensorProduct.lid R X.carrier).symm.surjective z
      simp)

variable (X : FilteredModule.{w, max w u} o hN v d q t)

@[simp↓] theorem baseChangeId_hom_app_equiv_apply (z : R ⊗[R] X.carrier) :
    (baseChangeId.hom.app X).equiv z = TensorProduct.lid R X.carrier z := (rfl)

@[simp↓] theorem baseChangeId_inv_app_equiv_apply (x : X.carrier) :
    (baseChangeId.inv.app X).equiv x = (1 : R) ⊗ₜ[R] x := (rfl)

end QPainleve.ToricQConnection.FilteredModule
