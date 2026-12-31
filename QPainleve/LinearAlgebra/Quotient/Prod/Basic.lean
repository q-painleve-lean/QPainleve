/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Prod.Kernel
public import TauCeti.Algebra.Module.SnakeLemma
import TauCeti.LinearAlgebra.Isomorphisms
import TauCeti.LinearAlgebra.LinearEquiv.Basic

/-!
# Quotient by the paired range of two linear maps

For any two maps the cokernel of the pair is an extension of the cokernel
of the first map by the cokernel of the second restricted to the kernel
of the first.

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

local notation "F" => f.prod g
local notation "G" => g.comp f.ker.subtype

/-- The second inclusion on the cokernel of the restricted second component. -/
def quotientRangeProdInr :
    (Q ⧸ (G).range) →ₗ[R] ((P × Q) ⧸ (F).range) :=
  (G).range.mapQ (F).range (inr R P Q) (range_le_comap_range_of_comp_eq
    (inr_comp_restrict_ker f g))

@[simp] theorem quotientRangeProdInr_mk (y : Q) :
    f.quotientRangeProdInr g (Submodule.Quotient.mk y) = Submodule.Quotient.mk (0, y) := by
  rfl

/-- Forget the second component of a class in the paired cokernel. -/
def quotientRangeProdFst : ((P × Q) ⧸ (F).range) →ₗ[R] (P ⧸ f.range) :=
  (F).cokerToCokerComp (fst R P Q)

@[simp] theorem quotientRangeProdFst_mk (z : P × Q) :
    f.quotientRangeProdFst g (Submodule.Quotient.mk z) = Submodule.Quotient.mk z.1 :=
  (F).cokerToCokerComp_mk (fst R P Q) z

theorem injective_quotientRangeProdInr :
    Function.Injective (f.quotientRangeProdInr g) := by
  apply (Submodule.mapQ_injective_iff ..).mpr
  rintro y ⟨x, hx⟩
  exact ⟨⟨x, mem_ker.mpr (congrArg Prod.fst hx)⟩, congrArg Prod.snd hx⟩

private theorem quotientRangeProdFst_eq_mapQ :
    f.quotientRangeProdFst g = (F).range.mapQ f.range (fst R P Q)
      (range_le_comap_range_of_comp_eq (show (fst R P Q).comp (F) = f.comp id from rfl)) := by
  apply LinearMap.ext
  rintro ⟨z⟩
  exact f.quotientRangeProdFst_mk g z

theorem surjective_quotientRangeProdFst :
    Function.Surjective (f.quotientRangeProdFst g) := by
  rw [quotientRangeProdFst_eq_mapQ]
  exact Submodule.mapQ_surjective _ _ _ _ fst_surjective

/-- The extra relations in the second coordinate are precisely those
arising from the kernel of the first component. -/
theorem exact_quotientRangeProdInr_quotientRangeProdFst :
    Function.Exact (f.quotientRangeProdInr g) (f.quotientRangeProdFst g) := by
  rw [quotientRangeProdFst_eq_mapQ]
  exact Function.Exact.inr_fst.mapQ_range (f₂ := LinearMap.id (M := M) (R := R))
    Function.surjective_id
    (inr_comp_restrict_ker f g)
    (show (fst R P Q).comp (F) = f.comp id from rfl)

/-- If `f` is surjective, the second inclusion induces an equivalence between the quotient
of `Q` by `g(ker f)` and the quotient of `P × Q` by the range of `x ↦ (f x, g x)`. -/
noncomputable def quotientRangeProdEquiv (hf : Function.Surjective f) :
    (Q ⧸ (G).range) ≃ₗ[R] ((P × Q) ⧸ (F).range) :=
  LinearEquiv.ofBijective (f.quotientRangeProdInr g)
    ⟨f.injective_quotientRangeProdInr g, by
      have : Subsingleton (P ⧸ f.range) :=
        Submodule.Quotient.subsingleton_iff.mpr (range_eq_top.mpr hf)
      exact fun z ↦ (f.exact_quotientRangeProdInr_quotientRangeProdFst g z).mp
        (Subsingleton.elim _ _)⟩

@[simp]
theorem quotientRangeProdEquiv_apply_mk (hf : Function.Surjective f) (y : Q) :
    f.quotientRangeProdEquiv g hf (Submodule.Quotient.mk y) = Submodule.Quotient.mk (0, y) :=
  quotientRangeProdInr_mk f g y

@[simp] theorem quotientRangeProdEquiv_symm_mk (hf : Function.Surjective f) (x : M) (y : Q) :
    (f.quotientRangeProdEquiv g hf).symm (Submodule.Quotient.mk (f x, y)) =
      Submodule.Quotient.mk (y - g x) := by
  apply (f.quotientRangeProdEquiv g hf).symm_apply_eq.mpr
  rw [quotientRangeProdEquiv_apply_mk]
  exact (Submodule.Quotient.eq _).mpr ⟨x, by simp [Prod.mk_sub_mk]⟩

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
  change cokernelProdMkQEquiv P Q (Quotient.mk (P.mkQ x, Q.mkQ y)) = _
  rw [cokernelProdMkQEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, quotientRangeProdEquiv_symm_mk, ← map_sub,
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

open Submodule Function

namespace LinearMap

variable {R M P Q : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    {f : M →ₗ[R] P} {g : M →ₗ[R] Q} (hf : Surjective f) (hg : Surjective g)

/-- For two surjections the common obstruction is the difference
of any two lifts, taken modulo the sum of the kernels. -/
noncomputable def cokernelProdEquivOfSurjective (f : M →ₗ[R] P) (g : M →ₗ[R] Q)
    (hf : Surjective f) (hg : Surjective g) :
    ((P × Q) ⧸ range (f.prod g)) ≃ₗ[R] M ⧸ (ker f ⊔ ker g) :=
  (cokerEquivOfComp (f := (ker f).mkQ.prod (ker g).mkQ) (g := f.prod g)
    (LinearEquiv.refl R M)
    ((f.quotKerEquivOfSurjective hf).prodCongr (g.quotKerEquivOfSurjective hg))
    rfl).symm ≪≫ₗ cokernelProdMkQEquiv (ker f) (ker g)

@[simp] theorem cokernelProdEquivOfSurjective_mk (x y : M) :
    f.cokernelProdEquivOfSurjective g hf hg (Submodule.Quotient.mk (f x, g y)) =
      Submodule.Quotient.mk (y - x) := by
  rw [cokernelProdEquivOfSurjective, LinearEquiv.trans_apply,
    cokerEquivOfComp_symm_mk (f := (ker f).mkQ.prod (ker g).mkQ) (g := f.prod g)
      (LinearEquiv.refl R M)
      ((f.quotKerEquivOfSurjective hf).prodCongr (g.quotKerEquivOfSurjective hg)) rfl (f x, g y)]
  simp only [LinearEquiv.prodCongr_symm, LinearEquiv.prodCongr_apply,
    quotKerEquivOfSurjective_symm_apply, cokernelProdMkQEquiv_mk]

@[simp] theorem cokernelProdEquivOfSurjective_symm_mk (x : M) :
    (f.cokernelProdEquivOfSurjective g hf hg).symm (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (0, g x) := by
  apply (f.cokernelProdEquivOfSurjective g hf hg).symm_apply_eq.mpr
  simpa only [map_zero, sub_zero] using (cokernelProdEquivOfSurjective_mk hf hg 0 x).symm

end LinearMap
