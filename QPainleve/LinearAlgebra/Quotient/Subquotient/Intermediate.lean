/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Quotient.Subquotient
import TauCeti.Algebra.Module.Submodule.Quotient.Basic

/-!
# Intermediate submodules of a subquotient

Read a submodule of P / Q as an intermediate submodule of the ambient
module. The expression is transparent so that the usual subquotient
equivalence applies directly to any two intermediate stages.
-/

public section

namespace Submodule.Subquotient

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {P Q : Submodule R M} {P' Q' : Submodule R N}

/-- The inverse image of a submodule of P / Q viewed inside the ambient module. -/
abbrev intermediate (P Q : Submodule R M) (A : Submodule R (P.Subquotient Q)) :
    Submodule R M :=
  (A.comap (Q.comap P.subtype).mkQ).map P.subtype

/-- An intermediate stage lies in the numerator. -/
theorem intermediate_le (A : Submodule R (P.Subquotient Q)) : intermediate P Q A ≤ P := by
  rintro _ ⟨x, _, rfl⟩
  exact x.property

/-- Membership of an element of the numerator is tested on its class. -/
theorem coe_mem_intermediate (A : Submodule R (P.Subquotient Q)) (x : P) :
    (x : M) ∈ intermediate P Q A ↔ Quotient.mk x ∈ A := by
  simp

@[simp] theorem intermediate_bot (P Q : Submodule R M) :
    intermediate P Q ⊥ = P ⊓ Q := by
  rw [intermediate, comap_bot, ker_mkQ, map_comap_subtype]

@[simp] theorem intermediate_top (P Q : Submodule R M) :
    intermediate P Q ⊤ = P := by
  rw [intermediate, comap_top, map_top, range_subtype]

/-- The order correspondence for nested endpoints. -/
noncomputable def intermediateOrderIso (h : Q ≤ P) :
    Submodule R (P.Subquotient Q) ≃o Set.Icc Q P :=
  (iccOrderIsoQuotientOfMapEq (Q.comap P.subtype)
    (by rw [map_comap_subtype, inf_eq_right.mpr h])).symm

@[simp] theorem coe_intermediateOrderIso (h : Q ≤ P) (A : Submodule R (P.Subquotient Q)) :
    (intermediateOrderIso h A).val = intermediate P Q A := by
  apply le_antisymm
  · intro x hx
    let y : P := ⟨x, (intermediateOrderIso h A).property.2 hx⟩
    exact (coe_mem_intermediate A y).mpr
      ((mem_iccOrderIsoQuotientOfMapEq_symm_apply_iff _ _ A y).mp hx)
  · intro x hx
    let y : P := ⟨x, intermediate_le A hx⟩
    exact (mem_iccOrderIsoQuotientOfMapEq_symm_apply_iff _ _ A y).mpr
      ((coe_mem_intermediate A y).mp hx)

/-- Testing compatibility of a linear map with two intermediate stages
amounts to testing its induced map on the two subquotients. -/
theorem intermediate_le_comap_iff (f : M →ₗ[R] N)
    (hp : P ≤ P'.comap f) (hq : Q ≤ Q'.comap f)
    (A : Submodule R (P.Subquotient Q)) (B : Submodule R (P'.Subquotient Q')) :
    intermediate P Q A ≤ (intermediate P' Q' B).comap f ↔ A ≤ B.comap (map f hp hq) := by
  constructor
  · intro h x hx
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ x
    rw [mem_comap, map_mk, ← coe_mem_intermediate]
    exact h ((coe_mem_intermediate A x).mpr hx)
  · intro h x hx
    let y : P := ⟨x, intermediate_le A hx⟩
    have H := h ((coe_mem_intermediate A y).mp hx)
    rw [mem_comap, map_mk, ← coe_mem_intermediate] at H
    exact H

/-- An isomorphism carries one intermediate submodule onto another
exactly when the induced isomorphism carries the specified stages onto
one another. -/
theorem map_intermediate_eq_iff (e : M ≃ₗ[R] N)
    (hp : P.map e.toLinearMap = P') (hq : Q.map e.toLinearMap = Q')
    (A : Submodule R (P.Subquotient Q)) (B : Submodule R (P'.Subquotient Q')) :
    (intermediate P Q A).map e.toLinearMap = intermediate P' Q' B ↔
      A.map (congr e hp hq).toLinearMap = B := by
  rw [le_antisymm_iff, le_antisymm_iff]
  apply and_congr
  · rw [map_le_iff_le_comap, map_le_iff_le_comap (f := (congr e hp hq).toLinearMap),
      coe_congr,
      intermediate_le_comap_iff e.toLinearMap (map_le_iff_le_comap.mp hp.le)
        (map_le_iff_le_comap.mp hq.le)]
  · rw [map_equiv_eq_comap_symm, map_equiv_eq_comap_symm, congr_symm, coe_congr,
      intermediate_le_comap_iff e.symm.toLinearMap
        (map_le_iff_le_comap.mp ((map_symm_eq_iff e).mpr hp).le)
        (map_le_iff_le_comap.mp ((map_symm_eq_iff e).mpr hq).le)]

/-- The scalar defect between two stages can be checked before passing
to the subquotient. The two stages may be arbitrary. -/
theorem scalar_intermediate_iff (T : Module.End R M)
    (hp : P ≤ P.comap T) (hq : Q ≤ Q.comap T) (c : R)
    (A B : Submodule R (P.Subquotient Q)) :
    (∀ x ∈ intermediate P Q B, T x - c • x ∈ intermediate P Q A) ↔
      ∀ y ∈ B, map T hp hq y - c • y ∈ A := by
  have he (x : P) : T x - c • (x : M) ∈ intermediate P Q A ↔
      map T hp hq (Quotient.mk x) - c • Quotient.mk x ∈ A := by
    rw [map_mk, ← Quotient.mk_smul, ← Quotient.mk_sub, ← coe_mem_intermediate]
    rfl
  constructor
  · intro h y hy
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ y
    exact (he x).mp (h x ((coe_mem_intermediate B x).mpr hy))
  · intro h x hx
    let y : P := ⟨x, intermediate_le B hx⟩
    exact (he y).mpr (h _ ((coe_mem_intermediate B y).mp hx))

end Submodule.Subquotient
