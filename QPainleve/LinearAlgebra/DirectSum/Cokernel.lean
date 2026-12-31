/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.DirectSum.Exact
public import TauCeti.LinearAlgebra.Exact

/-!
# Cokernels of componentwise maps on a direct sum

Restricting each source in a direct sum of relations gives a comparison of
the two presentations. Its kernel is the direct sum of the missing relations
modulo the residues of dependencies among the original relations.
-/

public noncomputable section

open LinearMap Submodule

namespace DirectSum

variable {ι R : Type*} [Ring R] {M N : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)] (f : ∀ i, M i →ₗ[R] N i)

local notation "Q" => (fun i ↦ N i ⧸ LinearMap.range (f i))
local notation "π" => (fun i ↦ Submodule.mkQ (LinearMap.range (f i)))

/-- Cokernels commute with arbitrary external direct sums of linear maps. -/
def cokerLmapEquiv : ((⨁ i, N i) ⧸ LinearMap.range (lmap f)) ≃ₗ[R] ⨁ i, Q i :=
  letI : ∀ i, AddCommGroup (M i) := fun i ↦ Module.addCommMonoidToAddCommGroup R (M := M i)
  (exact_lmap_iff.mpr (fun i ↦ exact_map_mkQ_range (f i))).linearEquivOfSurjective
    ((lmap_surjective _).mpr fun _ ↦ mkQ_surjective _)

@[simp] theorem cokerLmapEquiv_symm_lmap_mkQ (x : ⨁ i, N i) :
    (cokerLmapEquiv f).symm (lmap π x) = Submodule.Quotient.mk x :=
  letI : ∀ i, AddCommGroup (M i) := fun i ↦ Module.addCommMonoidToAddCommGroup R (M := M i)
  Function.Exact.linearEquivOfSurjective_symm_apply _ _ x

@[simp] theorem cokerLmapEquiv_mk (x : ⨁ i, N i) :
    cokerLmapEquiv f (Submodule.Quotient.mk x) = lmap π x := by rfl

@[simp] theorem cokerLmapEquiv_symm_lof_mk [DecidableEq ι] (i : ι) (x : N i) :
    (cokerLmapEquiv f).symm (lof R ι Q i (Submodule.Quotient.mk x)) =
      Submodule.Quotient.mk (lof R ι N i x) := by
  apply (cokerLmapEquiv f).symm_apply_eq.mpr
  rw [cokerLmapEquiv_mk, lmap_lof, mkQ_apply]

variable {B : Type*} [AddCommGroup B] [Module R B]
    {g : (⨁ i, N i) →ₗ[R] B}
    {p : Submodule R B} (hp : p = LinearMap.range (g.comp (lmap f)))

local notation "d" => LinearMap.comp (LinearMap.cokerToCokerComp (lmap f) g)
  (LinearEquiv.toLinearMap (LinearEquiv.symm (cokerLmapEquiv f)))

/-- The comparison kills precisely the classes of dependencies among
the original relations, taken modulo the new relations in each component. -/
private theorem ker_comparison (g : (⨁ i, N i) →ₗ[R] B) :
    ker ((LinearMap.cokerToCokerComp (lmap f) g).comp (cokerLmapEquiv f).symm.toLinearMap) =
      (ker g).map (lmap π) := by
  rw [ker_comp, ((lmap f).exact_kerToCoker_cokerToCokerComp g).linearMap_ker_eq,
    ← map_equiv_eq_comap_symm]
  have he : (lmap f).kerToCoker g = (LinearMap.range (lmap f)).mkQ.comp (ker g).subtype :=
    LinearMap.ext fun x ↦ kerToCoker_apply _ _ x
  rw [he, range_comp, range_subtype, ← Submodule.map_comp]
  rfl

/-- The direct sum of the missing relations, modulo the image of the
old dependencies, is the kernel on the presented modules. -/
def quotientCokerLmapEquivKerFactor :
    ((⨁ i, Q i) ⧸ (ker g).map (lmap π)) ≃ₗ[R] ker (factor (show p ≤ LinearMap.range g by
      rw [hp]; exact range_comp_le_range _ _)) := by
  subst p
  refine quotEquivOfEq _ _ (ker_comparison f g).symm ≪≫ₗ
    (d).quotKerEquivRange ≪≫ₗ LinearEquiv.ofEq _ _ ?_
  rw [range_comp_of_range_eq_top _ (range_eq_top.mpr (cokerLmapEquiv f).symm.surjective),
    ((lmap f).exact_cokerToCokerComp_factor g).linearMap_ker_eq]

@[simp] theorem coe_quotientCokerLmapEquivKerFactor_mk_lmap (x : ⨁ i, N i) :
    (quotientCokerLmapEquivKerFactor f hp (Submodule.Quotient.mk (lmap π x))).val =
      Submodule.Quotient.mk (g x) := by
  subst p
  rw [quotientCokerLmapEquivKerFactor, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    quotEquivOfEq_mk, LinearEquiv.coe_ofEq_apply, quotKerEquivRange_apply_mk,
    comp_apply, LinearEquiv.coe_toLinearMap, cokerLmapEquiv_symm_lmap_mkQ,
    cokerToCokerComp_mk]

end DirectSum
