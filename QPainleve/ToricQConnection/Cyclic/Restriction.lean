/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Step
import TauCeti.Algebra.Group.Action.Pow
import TauCeti.LinearAlgebra.End.Basic
import QPainleve.LinearAlgebra.End.PowerFactorization

/-!
# The two operators on a cyclic lattice

The degree-zero turn restricts to an automorphism. The degree-one
parameter restricts to an injection whose full period has the same
image as multiplication by the local coordinate.
-/

public noncomputable section

open scoped Pointwise
open MonomialFiber LinearEquiv Submodule

namespace QPainleve.ToricQConnection.HasCyclicStep

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {p : Rˣ} {z F : M ≃ₗ[R] M} {m : ℕ} {a u v : ℤ} {L : Submodule R M}
    (c : HasCyclicStep z F m a u v L) (h : F * z = smulOfUnit p * z * F)

local notation "G" => z ^ (-a) * F ^ (m : ℤ)
local notation "T" => z ^ u * F ^ v

/-- The parameter acting on the lattice itself. -/
def parameterMap (c : HasCyclicStep z F m a u v L) : Module.End R L :=
  (T).toLinearMap.restrict (fun x hx ↦ c.step ⟨x, hx, rfl⟩)

/-- The turn on the lattice is invertible before completion. -/
def turnEquiv (c : HasCyclicStep z F m a u v L) : L ≃ₗ[R] L :=
  (G).ofSubmodules L L c.turn

@[simp] theorem coe_parameterMap (x : L) :
    (c.parameterMap x).val = (T) x.val := by rfl

@[simp] theorem coe_turnEquiv (x : L) :
    (c.turnEquiv x).val = (G) x.val := by rfl

@[simp] theorem coe_turnEquiv_symm (x : L) :
    (c.turnEquiv.symm x).val = (G).symm x.val := by
  apply (G).injective
  rw [← c.coe_turnEquiv, apply_symm_apply, apply_symm_apply]

@[simp] theorem coe_parameterMap_pow (k : ℕ) (x : L) :
    ((c.parameterMap ^ k) x).val = ((T) ^ k) x.val := by
  have he : L.subtype.comp c.parameterMap = (T).toLinearMap.comp L.subtype :=
    LinearMap.ext c.coe_parameterMap
  simpa only [FunLike.coe_pow_eq_iterate] using!
    (Module.End.pow_apply_of_comp_eq he k x).symm

theorem injective_parameterMap : Function.Injective c.parameterMap :=
  fun _ _ hxy ↦ Subtype.ext ((T).injective (congrArg Subtype.val hxy))

theorem mem_range_parameterMap_pow_iff (k : ℕ) (x : L) :
    x ∈ LinearMap.range (c.parameterMap ^ k) ↔ x.val ∈ (T) ^ k • L := by
  rw [parameterMap, Module.End.pow_restrict, LinearMap.range_restrict, mem_comap,
    Submodule.pointwise_smul_def]
  change _ ∈ Submodule.map _ _ ↔ x.val ∈ Submodule.map ((T) ^ k).toLinearMap L
  simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, FunLike.coe_pow_eq_iterate]
  rfl

theorem mem_range_parameterMap_iff (x : L) :
    x ∈ LinearMap.range c.parameterMap ↔ x.val ∈ (T) • L := by
  simpa only [pow_one] using c.mem_range_parameterMap_pow_iff 1 x

include h in
/-- Commutation on the lattice keeps exactly the original scalar. -/
theorem turnEquiv_parameterMap (x : L) :
    c.turnEquiv (c.parameterMap x) = (p : R) • c.parameterMap (c.turnEquiv x) :=
  Subtype.ext (DFunLike.congr_fun (turn_mul_parameter (smulOfUnit_commute p z)
    (smulOfUnit_commute p F) h c.bezout) x.val)

local notation "δ" => v * u * ((m : ℤ) * ((m : ℤ) - 1) / 2) +
  (m : ℤ) * a * (v * (v - 1) / 2)

section

variable {S : Type*} [SMul S L]
    {t : S} (ht : ∀ x : L, (t • x).val = z x.val)

include h ht

theorem parameterMap_smul (x : L) :
    c.parameterMap (t • x) = (↑(p ^ v) : R) • t • c.parameterMap x := by
  apply Subtype.ext
  rw [coe_parameterMap, ht, coe_smul, ht, coe_parameterMap]
  have he := (smulOfUnit_commute p z).ordered_smul_variable (smulOfUnit_commute p F) h u v x.val
  rw [smulOfUnit_zpow] at he
  exact he

theorem turnEquiv_smul (x : L) :
    c.turnEquiv (t • x) = (↑(p ^ (m : ℤ)) : R) • t • c.turnEquiv x := by
  apply Subtype.ext
  rw [coe_turnEquiv, ht, coe_smul, ht, coe_turnEquiv]
  have he := (smulOfUnit_commute p z).ordered_smul_variable (smulOfUnit_commute p F) h
    (-a) m x.val
  rw [smulOfUnit_zpow] at he
  exact he

/-- The full period on the lattice, including the scalar correction. -/
theorem parameterMap_pow_apply (x : L) :
    (c.parameterMap ^ m) x = (↑(p ^ δ) : R) • t • (c.turnEquiv ^ v) x := by
  have he := parameter_zpow (smulOfUnit_commute p z) (smulOfUnit_commute p F) h c.bezout
  rw [smulOfUnit_zpow, zpow_natCast] at he
  have hg : ((c.turnEquiv ^ v) x).val = ((z ^ (-a) * F ^ (m : ℤ)) ^ v) x.val :=
    TauCeti.apply_zpow_smul (f := L.subtype) (a := c.turnEquiv)
      (b := z ^ (-a) * F ^ (m : ℤ)) c.coe_turnEquiv v x
  apply Subtype.ext
  rw [coe_parameterMap_pow, Submodule.coe_smul, ht, hg]
  exact DFunLike.congr_fun he x.val

end

variable {S : Type*} [CommSemiring S] [Algebra R S] [Module S L] [IsScalarTower R S L]
    {t : S} (ht : ∀ x : L, (t • x).val = z x.val)

include h ht in
/-- A period of the restricted parameter has precisely the coordinate image. -/
theorem range_parameterMap_pow_eq :
    LinearMap.range (c.parameterMap ^ m) = LinearMap.range (Algebra.lsmul R R L t) := by
  apply Module.End.range_pow_eq_range_of_apply (smulOfUnit (p ^ δ) * c.turnEquiv ^ v)
  intro x
  rw [c.parameterMap_pow_apply h ht, Algebra.lsmul_apply, smul_comm (↑(p ^ δ) : R) t]
  rfl

end QPainleve.ToricQConnection.HasCyclicStep
