/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.RayModule.ScalarExtension.Basic
import QPainleve.RingTheory.TensorProduct.IsBaseChange
import QPainleve.Algebra.QuantumTorus.Ray.BaseChange
import QPainleve.Algebra.QuantumTorus.Ray.Intertwiner

/-! # Detecting scalar extension with two operators and one step per ray -/

public section

open Module Submodule TauCeti Function Multiplicative
open TwistedMonoidAlgebra (of)

namespace QPainleve.IntegralTorus.RayModule

universe u w s t

variable {ι L : Type*} [AddCommGroup L] [Free ℤ L] {R : Type u} [CommRing R]
    {S : Type s} [CommRing S] [Algebra R S]
    {o : Orientation ℤ L (Fin 2)} {h : finrank ℤ L = 2} {q : Rˣ} {v : ι → L}

variable {q' : Sˣ} {X : RayModule.{u, w} o h q v} {Y : RayModule.{s, t} o h q' v}
    [Module R Y.carrier] [IsScalarTower R S Y.carrier]
    {f : X.carrier →ₗ[R] Y.carrier}

/-- With primitive rays, scalar extension can be tested using one
arbitrary step on each ray and the monomials of any adapted basis.
Neither finiteness of the set of rays nor a transverse direction is needed. -/
theorem isScalarExtension_iff_of_primitive (hu : ∀ i, IsPrimitive (v i))
    {u₀ : L} {m : Dual ℤ L} (hm : m u₀ = 1) (c : ι → ℤ) :
    IsScalarExtension X Y f ↔ algebraMap R S (q : R) = (q' : S) ∧
      IsBaseChange S f ∧
      Semiconj f (X.action (of (ofAdd m))) (Y.action (of (ofAdd m))) ∧
      Semiconj f (X.action (of (ofAdd (o.intersectionForm u₀))))
        (Y.action (of (ofAdd (o.intersectionForm u₀)))) ∧
      ∀ i, Y.step i (c i) = span S (f '' X.step i (c i)) := by
  refine ⟨fun H ↦ ⟨H.parameter, H.isBaseChange, H.intertwine _, H.intertwine _,
    fun i ↦ H.step_eq i _⟩, ?_⟩
  rintro ⟨hq, hf, hx, hb, hs⟩
  have hq' : Units.map (algebraMap R S : R →* S) q = q' := Units.ext hq
  subst hq'
  have test (n : Multiplicative (Dual ℤ L)) :
      Semiconj f (X.action (of n)) (Y.action (of n)) ↔
      Semiconj hf.equiv (baseChangeAction X.action S (of n)) (Y.action (of n)) := by
    have H := (TensorProduct.isBaseChange R X.carrier S).semiconj_comp_iff
      (a := X.action (of n)) (b := baseChangeAction X.action S (of n))
      (by intro x; simp [baseChangeAction_of]) hf.equiv.toLinearMap (Y.action (of n))
    simpa only [comp_def, LinearEquiv.coe_toLinearMap, TensorProduct.mk_apply,
      IsBaseChange.equiv_tmul, one_smul] using H
  have H := (intertwines_iff_ray (baseChangeAction X.action S) Y.action
    hf.equiv.toLinearMap hm).mpr ⟨(test _).mp hx, (test _).mp hb⟩
  refine ⟨rfl, hf, fun n ↦ (test n).mpr (H _), fun i n ↦ ?_⟩
  have hQ := ((X.equivariant i).baseChange X.action S).map H
  rw [hf.span_image_eq_map_baseChange]
  exact congrFun ((Y.equivariant i).eq_of_apply_eq (hu i) hQ
    ((hs i).trans (hf.span_image_eq_map_baseChange _))) n

end QPainleve.IntegralTorus.RayModule
