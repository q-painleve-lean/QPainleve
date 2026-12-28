/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Pi.Map
public import QPainleve.LinearAlgebra.Quotient.Subquotient
import TauCeti.LinearAlgebra.Submodule.Quotient
import TauCeti.LinearAlgebra.Pi

/-!
# Products of quotients of left modules

We specialize `LinearMap.cokerPiMapEquiv` to the coordinate inclusions.
This extends Mathlib's `Submodule.quotientPi` to noncommutative rings
and arbitrary index types.
-/

public section

namespace Submodule

variable {R ι : Type*} [Ring R] {M : ι → Type*} [∀ i, AddCommGroup (M i)]
  [∀ i, Module R (M i)]

/-- Coordinatewise reduction identifies the quotient of a product by the product
of submodules with the product of the quotients, for arbitrary left modules. -/
noncomputable def quotientPiEquiv (p : ∀ i, Submodule R (M i)) :
    ((∀ i, M i) ⧸ Submodule.pi Set.univ p) ≃ₗ[R] ∀ i, M i ⧸ p i :=
  (Submodule.quotEquivOfEq _ _ (by
    simp only [LinearMap.range_piMap, Submodule.range_subtype])).trans
    ((LinearMap.cokerPiMapEquiv fun i ↦ (p i).subtype).trans
      (LinearEquiv.piCongrRight fun i ↦ Submodule.quotEquivOfEq _ _ (p i).range_subtype))

/-- Coordinatewise reduction on representatives. -/
@[simp] theorem quotientPiEquiv_mk (p : ∀ i, Submodule R (M i)) (x : ∀ i, M i) (j : ι) :
    quotientPiEquiv p (Submodule.Quotient.mk x) j = Submodule.Quotient.mk (x j) := by
  simp only [quotientPiEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.cokerPiMapEquiv_mk, LinearEquiv.piCongrRight_apply]

/-- The inverse assembles any family of representatives into its product class. -/
@[simp] theorem quotientPiEquiv_symm_apply (p : ∀ i, Submodule R (M i)) (x : ∀ i, M i) :
    (quotientPiEquiv p).symm (fun i ↦ Submodule.Quotient.mk (x i)) =
      Submodule.Quotient.mk x := by
  rw [LinearEquiv.symm_apply_eq]
  funext i
  rw [quotientPiEquiv_mk]

namespace Subquotient

variable (p q : ∀ i, Submodule R (M i))

/-- Taking the subquotient of two products reduces to the individual coordinates,
with no finiteness assumption or inclusion between the two families. -/
noncomputable def piEquiv :
    (Submodule.pi Set.univ p).Subquotient (Submodule.pi Set.univ q) ≃ₗ[R]
      ∀ i, (p i).Subquotient (q i) := by
  let v (i : ι) := (q i).comap (p i).subtype
  refine (Submodule.Quotient.equiv _ (Submodule.pi Set.univ v) (Submodule.piEquiv p) ?_).trans
    (Submodule.quotientPiEquiv v)
  rw [Submodule.map_equiv_eq_comap_symm]
  ext x
  simp only [Submodule.mem_comap, Submodule.mem_pi, Set.mem_univ, forall_true_left,
    LinearEquiv.coe_toLinearMap, Submodule.subtype_apply, Submodule.coe_piEquiv_symm_apply, v]

/-- A product class reduces to its coordinate classes. -/
@[simp↓] theorem piEquiv_mk (x : Submodule.pi Set.univ p) (i : ι) :
    piEquiv p q (Submodule.Quotient.mk x) i =
      Submodule.Quotient.mk
        (⟨x.val i, Submodule.mem_pi.mp x.property i (Set.mem_univ _)⟩ : p i) := by
  let v (i : ι) := (q i).comap (p i).subtype
  change Submodule.quotientPiEquiv v (Submodule.Quotient.mk (Submodule.piEquiv p x)) i = _
  rw [Submodule.quotientPiEquiv_mk]
  congr 1
  apply Subtype.ext
  rw [Submodule.coe_piEquiv_apply]

/-- The inverse assembles arbitrary representatives of the coordinate classes. -/
@[simp] theorem piEquiv_symm_apply (x : ∀ i, p i) :
    (piEquiv p q).symm (fun i ↦ Submodule.Quotient.mk (x i)) =
      Submodule.Quotient.mk
        (⟨fun i ↦ (x i).val, Submodule.mem_pi.mpr fun i _ ↦ (x i).property⟩ :
          Submodule.pi Set.univ p) := by
  rw [LinearEquiv.symm_apply_eq]
  funext i
  rw [piEquiv_mk]

section

open LinearMap

variable {V : Type*} [AddCommGroup V] [Module R V] (P Q : ι → Submodule R V)

/-- The kernel of the product of quotient projections consists of the
individual intervals. -/
noncomputable def kerPiFactorEquiv (h : Q ≤ P) :
    ↥(ker (LinearMap.piMap fun i ↦ factor (h i))) ≃ₗ[R] ∀ i, (P i).Subquotient (Q i) := by
  refine (kerPiMapEquiv _).trans (LinearEquiv.piCongrRight fun i ↦
    (LinearEquiv.ofEq _ _ ?_).trans ((P i).quotientComapSubtypeEquivMapMkQ (Q i)).symm)
  rw [factor, ker_mapQ, comap_id]

@[simp] theorem toQuotient_kerPiFactorEquiv (h : Q ≤ P)
    (x : ↥(ker (LinearMap.piMap fun i ↦ factor (h i)))) (i : ι) :
    toQuotient (P i) (Q i) (kerPiFactorEquiv P Q h x i) = x.val i := by
  let e := (P i).quotientComapSubtypeEquivMapMkQ (Q i)
  have he (z : (P i).Subquotient (Q i)) : toQuotient (P i) (Q i) z = (e z).val := by
    obtain ⟨y, rfl⟩ := Quotient.mk_surjective _ z
    rw [toQuotient_mk]
    exact (coe_quotientComapSubtypeEquivMapMkQ_mk _ _ y).symm
  rw [he]
  simp [kerPiFactorEquiv, e]

end

end Subquotient

end Submodule
