/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Prod
import TauCeti.LinearAlgebra.Isomorphisms

/-!
# Quotient by the paired range of two linear maps

For a surjection `f : M → P` and a map `g : M → Q`, quotienting `P × Q` by
the pairs `(f x, g x)` eliminates the first summand. The remaining relations
are the images under `g` of the kernel of `f`.
-/

public section

namespace LinearMap

variable {R M P Q : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]

/-- The kernel of projection onto the quotient of the second factor is the
image of the denominator under the second inclusion. -/
theorem ker_prodMap_mkQ_eq_image {B : Type*} [AddCommMonoid B] [Module R B]
    {L : Submodule R M} :
    (ker ((id : B →ₗ[R] B).prodMap L.mkQ) : Set (B × M)) = (inr R B M) '' (L : Set M) := by
  rw [ker_prodMap, ker_id, Submodule.ker_mkQ, ← Submodule.map_inr]
  rfl

variable (f : M →ₗ[R] P) (g : M →ₗ[R] Q)

local notation "j" =>
  LinearMap.comp (Submodule.mkQ (LinearMap.range (LinearMap.prod f g))) (LinearMap.inr R P Q)

private theorem ker_mkQ_comp_inr_prod_range :
    (j).ker = (g.comp f.ker.subtype).range := by
  ext y
  simp only [mem_ker, comp_apply, inr_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    mem_range, prod_apply, Submodule.subtype_apply]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨⟨x, mem_ker.mpr (congrArg Prod.fst hx)⟩, congrArg Prod.snd hx⟩,
    fun ⟨x, hx⟩ ↦ ⟨x, Prod.ext (mem_ker.mp x.property) hx⟩⟩

private theorem surjective_mkQ_comp_inr_prod_range (hf : Function.Surjective f) :
    Function.Surjective j := by
  intro z
  obtain ⟨⟨p, q⟩, rfl⟩ := (f.prod g).range.mkQ_surjective z
  obtain ⟨x, rfl⟩ := hf p
  refine ⟨q - g x, ?_⟩
  have hpair : ((0 : P), q - g x) + (f x, g x) = (f x, q) := by
    simp
  have hz : (f.prod g).range.mkQ (f x, g x) = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact mem_range_self (f.prod g) x
  rw [comp_apply, inr_apply, ← hpair, map_add, hz, add_zero]

/-- If `f` is surjective, the second inclusion induces an equivalence between the quotient
of `Q` by `g(ker f)` and the quotient of `P × Q` by the range of `x ↦ (f x, g x)`. -/
noncomputable def quotientRangeProdEquiv (hf : Function.Surjective f) :
    (Q ⧸ (g.comp f.ker.subtype).range) ≃ₗ[R] ((P × Q) ⧸ (f.prod g).range) :=
  (Submodule.quotEquivOfEq _ _ (ker_mkQ_comp_inr_prod_range f g).symm).trans
    ((j).quotKerEquivOfSurjective (surjective_mkQ_comp_inr_prod_range f g hf))

@[simp]
theorem quotientRangeProdEquiv_apply_mk (hf : Function.Surjective f) (y : Q) :
    f.quotientRangeProdEquiv g hf (Submodule.Quotient.mk y) = Submodule.Quotient.mk (0, y) := by
  simp [quotientRangeProdEquiv]

end LinearMap

noncomputable section

open LinearMap

namespace Submodule

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (P Q : Submodule R M)

/-- The cokernel of the two projections is the quotient by the sum of
the two denominators. Read the second residue minus the first. -/
def cokernelProdMkQEquiv :
    (((M ⧸ P) × (M ⧸ Q)) ⧸ LinearMap.range (P.mkQ.prod Q.mkQ)) ≃ₗ[R] M ⧸ (P ⊔ Q) :=
  (P.mkQ.quotientRangeProdEquiv Q.mkQ P.mkQ_surjective).symm ≪≫ₗ
    quotEquivOfEq _ (P.map Q.mkQ) (by rw [range_comp, range_subtype, ker_mkQ]) ≪≫ₗ
    quotientQuotientEquivQuotientSup Q P ≪≫ₗ quotEquivOfEq _ _ (sup_comm Q P)

@[simp] theorem cokernelProdMkQEquiv_mk (x y : M) :
    cokernelProdMkQEquiv P Q (Quotient.mk (Quotient.mk x, Quotient.mk y)) =
      Quotient.mk (y - x) := by
  let D := P.mkQ.prod Q.mkQ
  have he : (LinearMap.range D).mkQ (P.mkQ x, Q.mkQ y) =
      (LinearMap.range D).mkQ (0, Q.mkQ (y - x)) := by
    rw [show (0, Q.mkQ (y - x)) = (P.mkQ x, Q.mkQ y) - D x by simp [D], map_sub,
      mkQ_apply D.range (D x), (Quotient.mk_eq_zero _).mpr (mem_range_self D x), sub_zero]
  simp only [mkQ_apply D.range] at he
  change cokernelProdMkQEquiv P Q (Quotient.mk (P.mkQ x, Q.mkQ y)) = _
  rw [he, cokernelProdMkQEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply,
    ← quotientRangeProdEquiv_apply_mk P.mkQ Q.mkQ P.mkQ_surjective, LinearEquiv.symm_apply_apply,
    quotEquivOfEq_mk, mkQ_apply,
    quotientQuotientEquivQuotientSup_mk_mk, quotEquivOfEq_mk]

@[simp] theorem cokernelProdMkQEquiv_symm_mk (x : M) :
    (cokernelProdMkQEquiv P Q).symm (Quotient.mk x) =
      Quotient.mk (0, Q.mkQ x) := by
  apply (cokernelProdMkQEquiv P Q).symm_apply_eq.mpr
  simpa only [mkQ_apply, Quotient.mk_zero, sub_zero] using
    (cokernelProdMkQEquiv_mk P Q 0 x).symm

/-- Two residues can be prescribed independently exactly when the submodules span. -/
theorem surjective_prod_mkQ_iff : Function.Surjective (P.mkQ.prod Q.mkQ) ↔ P ⊔ Q = ⊤ := by
  rw [← range_eq_top, ← Quotient.subsingleton_iff,
    (cokernelProdMkQEquiv P Q).toEquiv.subsingleton_congr, Quotient.subsingleton_iff]

end Submodule
