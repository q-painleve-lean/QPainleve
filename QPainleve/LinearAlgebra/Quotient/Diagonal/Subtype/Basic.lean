/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Prod.Subtype
import QPainleve.LinearAlgebra.Quotient.Pi.Basic
import TauCeti.LinearAlgebra.Submodule.Transversality
import TauCeti.LinearAlgebra.LinearEquiv.Basic

/-! # Solving part of a diagonal before passing to the remaining quotients -/

public section

open LinearMap Function

namespace Submodule

variable {ι R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (P : ι → Submodule R M) (p : ι → Prop)

local notation "J" => {i // ¬p i}
local notation "H" => (⨅ i : Subtype p, P (Subtype.val i))
local notation "D" => (LinearMap.pi fun i ↦ mkQ (P i))
local notation "A" => (LinearMap.pi fun i : Subtype p ↦ mkQ (P (Subtype.val i)))
local notation "B" => (fun i : J ↦ P (Subtype.val i))
local notation "Q" => (fun i : J ↦ comap (Submodule.subtype H) (P (Subtype.val i)))
local notation "E" => (LinearMap.pi fun i : J ↦ mkQ ((Q) i))

/-- The remaining conditions on the common intersection cut out
the original solution module, without any solvability assumptions. -/
theorem map_subtype_iInf_comap_compl :
    (⨅ i : J, (Q) i).map (H).subtype = ⨅ i, P i := by
  rw [← comap_iInf, map_comap_subtype, iInf_subtype, iInf_subtype, iInf_split P p]

/-- The residual kernel is the full kernel via the inclusion of the
selected intersection. Neither diagonal has to be surjective. -/
noncomputable def kerPiMkQEquivSubtype : ker E ≃ₗ[R] ker D :=
  (LinearEquiv.ofEq _ _ (by rw [ker_pi, iInf_congr fun i ↦ ker_mkQ ((Q) i)])) ≪≫ₗ
    equivSubtypeMap (H) (⨅ i : J, (Q) i) ≪≫ₗ
      LinearEquiv.ofEq _ _ (by rw [map_subtype_iInf_comap_compl, ker_pi,
        iInf_congr fun i ↦ ker_mkQ (P i)])

@[simp] theorem kerPiMkQEquivSubtype_apply (x : ker E) :
    (kerPiMkQEquivSubtype P p x).val = x.val.val := by rfl

@[simp] theorem kerPiMkQEquivSubtype_symm_apply (x : ker D) :
    ((kerPiMkQEquivSubtype P p).symm x).val.val = x.val := by
  rw [← kerPiMkQEquivSubtype_apply, LinearEquiv.apply_symm_apply]

/-- Simultaneous lifting separates into three conditions. Solve the selected
rows, reach every remaining quotient from their common intersection, then
solve the induced system inside that intersection. -/
theorem surjective_pi_mkQ_iff_subtype :
    Surjective D ↔ Surjective A ∧ (∀ i : J, (H) ⊔ P i.val = ⊤) ∧ Surjective E := by
  rw [surjective_pi_iff_subtype _ p, ker_pi,
    iInf_congr fun i : Subtype p ↦ ker_mkQ (P i.val)]
  refine and_congr_right fun _ ↦ ?_
  have ht : Surjective ((LinearMap.pi fun i : J ↦ (P i.val).mkQ) ∘ₗ (H).subtype) →
      ∀ i : J, (H) ⊔ P i.val = ⊤ := by
    intro hs i
    rw [sup_comm, ← codisjoint_iff, ← surjective_mkQ_comp_subtype_iff]
    exact (surjective_eval i).comp hs
  rw [← and_iff_right_of_imp ht]
  refine and_congr_right fun h ↦ ?_
  obtain ⟨e, he⟩ := exists_pi_mkQ_comap_equiv B (H).subtype (by simpa using h)
  rw [he]
  exact EquivLike.comp_surjective _ e

/-- In a diagonal with unconstrained rows, deleting those rows
does not change solvability. -/
@[simp] theorem surjective_pi_mkQ_ite_top_iff [DecidablePred p] :
    Surjective (LinearMap.pi fun i ↦ (if p i then P i else ⊤).mkQ) ↔ Surjective A := by
  let U i := if p i then P i else ⊤
  have he : (fun i : Subtype p ↦ U i.val) = fun i ↦ P i.val := by
    funext i
    exact ite_eq_left i.property
  have ht (i : J) : Subsingleton (M ⧸ U i.val) := by
    rw [show U i.val = ⊤ from ite_eq_right i.property]
    infer_instance
  rw [surjective_pi_iff_subtype (fun i ↦ (U i).mkQ) p]
  refine (and_iff_left (fun _ ↦ ⟨0, Subsingleton.elim _ _⟩)).trans ?_
  exact (congrArg (fun V : Subtype p → Submodule R M ↦
    Surjective (LinearMap.pi fun i ↦ (V i).mkQ)) he).to_iff

/-- If the selected equations are solvable and every remaining quotient
is reached from their intersection, taking the induced diagonal there
preserves the full obstruction module. -/
noncomputable def cokernelPiMkQEquivSubtype (ha : Surjective A)
    (ht : ∀ i : J, (H) ⊔ P i.val = ⊤) :
    ((∀ i, M ⧸ P i) ⧸ LinearMap.range D) ≃ₗ[R]
      ((∀ i : J, ↥(H) ⧸ (Q) i) ⧸ LinearMap.range E) :=
  quotientRangePiEquivSubtype (fun i ↦ (P i).mkQ) p ha ≪≫ₗ
    (quotEquivOfEq _ _ (by rw [ker_pi, iInf_congr fun i : Subtype p ↦ ker_mkQ (P i.val)])).symm ≪≫ₗ
    (cokerEquivOfComp (f := E) (g := (LinearMap.pi fun i : J ↦ (P i.val).mkQ) ∘ₗ (H).subtype)
      (LinearEquiv.refl R _) _
      (piQuotientComapEquiv_comp_pi_mkQ («Q» := B) (fun _ ↦ (H).subtype)
        (by simpa using ht))).symm

/-- After subtracting a lift of the selected residues, pull the remaining differences
back to the quotients of the common intersection. -/
theorem cokernelPiMkQEquivSubtype_mk_of_lift (ha : Surjective A)
    (ht : ∀ i : J, (H) ⊔ P i.val = ⊤) (y : ∀ i, M ⧸ P i) (x : M)
    (hx : ∀ i : Subtype p, (P i.val).mkQ x = y i.val) :
    cokernelPiMkQEquivSubtype P p ha ht (Quotient.mk y) =
      Quotient.mk (fun i : J ↦ (quotientComapEquivOfSupEqTop (H).subtype (P i.val)
        (by simpa using ht i)).symm (y i.val - (P i.val).mkQ x)) := by
  simp only [cokernelPiMkQEquivSubtype, LinearEquiv.trans_apply]
  rw [quotientRangePiEquivSubtype_mk_of_lift _ _ _ y x hx]
  erw [cokerEquivOfComp_symm_mk]
  refine congrArg Quotient.mk (funext fun i ↦ ?_)
  exact piQuotientComapEquiv_symm_apply _ _ _ i

/-- Compute the residual class directly on a representative split into two blocks. -/
@[simp] theorem cokernelPiMkQEquivSubtype_mk [DecidablePred p] (ha : Surjective A)
    (ht : ∀ i : J, (H) ⊔ P i.val = ⊤) (x : M) (y : ∀ i : J, M ⧸ P i.val) :
    cokernelPiMkQEquivSubtype P p ha ht (Quotient.mk
      ((LinearEquiv.piEquivPiSubtypeProd R p (fun i ↦ M ⧸ P i)).symm ((A) x, y))) =
      Quotient.mk (fun i : J ↦ (quotientComapEquivOfSupEqTop (H).subtype (P i.val)
        (by simpa using ht i)).symm (y i - (P i.val).mkQ x)) := by
  simp only [cokernelPiMkQEquivSubtype, LinearEquiv.trans_apply]
  rw [quotientRangePiEquivSubtype_mk]
  erw [cokerEquivOfComp_symm_mk]
  refine congrArg Quotient.mk (funext fun i ↦ ?_)
  exact piQuotientComapEquiv_symm_apply _ _ _ i

open scoped Classical in
/-- A residual class extends by zero on the selected coordinates and
by the quotient comparisons on the remaining ones. -/
@[simp] theorem cokernelPiMkQEquivSubtype_symm_mk (ha : Surjective A)
    (ht : ∀ i : J, (H) ⊔ P i.val = ⊤) (y : ∀ i : J, ↥(H) ⧸ (Q) i) :
    (cokernelPiMkQEquivSubtype P p ha ht).symm (Quotient.mk y) =
      Quotient.mk ((LinearEquiv.piEquivPiSubtypeProd R p (fun i ↦ M ⧸ P i)).symm
        (0, fun i : J ↦ quotientComapEquivOfSupEqTop (H).subtype (P i.val)
          (by simpa using ht i) (y i))) := by
  simp only [cokernelPiMkQEquivSubtype, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm]
  erw [cokerEquivOfComp_mk, quotEquivOfEq_mk]
  rw [quotientRangePiEquivSubtype_symm_mk]
  congr 3
  funext i
  exact piQuotientComapEquiv_apply _ _ _ i

/-- Eliminating a solvable group of rows preserves both defects and hence
the index if the remaining principal parts can be reached one at a time. -/
theorem finite_iff_and_index_pi_mkQ_comap_subtype (ha : Surjective A)
    (ht : ∀ i : J, (H) ⊔ P i.val = ⊤) :
    (Module.Finite R (ker D) ∧ Module.Finite R ((∀ i, M ⧸ P i) ⧸ LinearMap.range D) ↔
      Module.Finite R (ker E) ∧
        Module.Finite R ((∀ i : J, ↥(H) ⧸ (Q) i) ⧸ LinearMap.range E)) ∧
      (D).index = (E).index := by
  let e := cokernelPiMkQEquivSubtype P p ha ht
  let k := kerPiMkQEquivSubtype P p
  rw [index_eq_finrank_sub, index_eq_finrank_sub, e.finrank_eq, Module.Finite.equiv_iff e,
    k.finrank_eq, Module.Finite.equiv_iff k]
  exact ⟨Iff.rfl, rfl⟩

end Submodule
