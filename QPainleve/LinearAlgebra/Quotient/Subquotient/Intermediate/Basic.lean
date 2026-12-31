/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Map
public import TauCeti.Algebra.Module.Submodule.Quotient.Basic

/-!
# Intermediate submodules of a subquotient

Read a submodule of P / Q as an intermediate submodule of the ambient
module. The graded pieces are identified by sending representatives
to their classes in the numerator modulo the denominator.
-/

public section

namespace Submodule.Subquotient

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {P Q : Submodule R M} {P' Q' : Submodule R N}

/-- The inverse image of a submodule of P / Q viewed inside the ambient module.
For successive quotients, rewrite with `intermediate_def` to apply
`Submodule.quotientSubquotientEquiv` and its rule on representatives. -/
def intermediate (P Q : Submodule R M) (A : Submodule R (P.Subquotient Q)) :
    Submodule R M :=
  (A.comap (Q.comap P.subtype).mkQ).map P.subtype

theorem intermediate_def (A : Submodule R (P.Subquotient Q)) :
    intermediate P Q A = (A.comap (Q.comap P.subtype).mkQ).map P.subtype := by rfl

/-- An ambient element belongs to the stage if it belongs to the numerator and its class
lies in the specified submodule. -/
theorem mem_intermediate_iff {x : M} {A : Submodule R (P.Subquotient Q)} :
    x ∈ intermediate P Q A ↔ ∃ hx : x ∈ P, Quotient.mk (⟨x, hx⟩ : P) ∈ A := by
  rw [intermediate_def, mem_map]
  exact ⟨fun ⟨y, hy, he⟩ ↦ he ▸ ⟨y.property, hy⟩, fun ⟨hx, h⟩ ↦ ⟨⟨x, hx⟩, h, rfl⟩⟩

/-- Membership of an element of the numerator is tested on its class. -/
@[simp] theorem coe_mem_intermediate (A : Submodule R (P.Subquotient Q)) (x : P) :
    (x : M) ∈ intermediate P Q A ↔ Quotient.mk x ∈ A := by
  simp [intermediate_def]

@[simp] theorem intermediate_bot (P Q : Submodule R M) :
    intermediate P Q ⊥ = P ⊓ Q := by
  rw [intermediate, comap_bot, ker_mkQ, map_comap_subtype]

@[simp] theorem intermediate_top (P Q : Submodule R M) :
    intermediate P Q ⊤ = P := by
  rw [intermediate, comap_top, map_top, range_subtype]

/-- The submodule corresponding to a quotient stage has the prescribed intermediate carrier. -/
@[simp] theorem coe_iccOrderIsoQuotientOfMapEq_symm (h : Q ≤ P)
    (A : Submodule R (P.Subquotient Q)) :
    ((iccOrderIsoQuotientOfMapEq (Q.comap P.subtype)
      (show (Q.comap P.subtype).map P.subtype = Q by
        rw [map_comap_subtype, inf_eq_right.mpr h])).symm A).val = intermediate P Q A := by
  let e := iccOrderIsoQuotientOfMapEq (Q.comap P.subtype)
    (show (Q.comap P.subtype).map P.subtype = Q by rw [map_comap_subtype, inf_eq_right.mpr h])
  rw [← inf_eq_right.mpr (e.symm A).property.2, ← map_comap_subtype, intermediate_def]
  congr 1
  ext x
  exact mem_iccOrderIsoQuotientOfMapEq_symm_apply_iff _ _ A x

/-- The order on intermediate submodules reflects the order on quotient stages,
even when the two ambient submodules are incomparable. -/
@[simp] theorem intermediate_le_intermediate_iff {A B : Submodule R (P.Subquotient Q)} :
    intermediate P Q A ≤ intermediate P Q B ↔ A ≤ B := by
  rw [intermediate_def, intermediate_def, map_le_map_iff_of_injective P.subtype_injective,
    comap_le_comap_iff_of_surjective (Q.comap P.subtype).mkQ_surjective]

/-- Every representative of a quotient stage belongs to its numerator. -/
theorem intermediate_le (A : Submodule R (P.Subquotient Q)) : intermediate P Q A ≤ P := by
  rw [intermediate_def]
  exact map_subtype_le P _

/-- Every intermediate submodule of a nested pair contains its denominator. -/
theorem le_intermediate (h : Q ≤ P) (A : Submodule R (P.Subquotient Q)) :
    Q ≤ intermediate P Q A := by
  have := intermediate_le_intermediate_iff.mpr (bot_le : ⊥ ≤ A)
  rwa [intermediate_bot, inf_eq_right.mpr h] at this

/-- Pulling a quotient stage back along a semilinear map of pairs restricts its ambient
preimage to the source numerator. -/
theorem intermediate_comap_mapₛₗ {S N : Type*} [Ring S] [AddCommGroup N] [Module S N]
    {σ : R →+* S} {P' Q' : Submodule S N} (f : M →ₛₗ[σ] N)
    (hp : P ≤ P'.comap f) (hq : Q ≤ Q'.comap f) (A : Submodule S (P'.Subquotient Q')) :
    intermediate P Q (A.comap (mapₛₗ f hp hq)) = P ⊓ (intermediate P' Q' A).comap f := by
  ext x
  simp only [mem_intermediate_iff, mem_comap, mapₛₗ_mk, mem_inf]
  exact ⟨fun ⟨hx, ha⟩ ↦ ⟨hx, hp hx, ha⟩, fun ⟨hx, _, ha⟩ ↦ ⟨hx, ha⟩⟩

/-- The linear specialization for `Subquotient.map`. -/
theorem intermediate_comap_map (f : M →ₗ[R] N)
    (hp : P ≤ P'.comap f) (hq : Q ≤ Q'.comap f) (A : Submodule R (P'.Subquotient Q')) :
    intermediate P Q (A.comap (map f hp hq)) = P ⊓ (intermediate P' Q' A).comap f := by
  simpa only [Subquotient.mapₛₗ_eq_map] using
    intermediate_comap_mapₛₗ f hp hq A

/-- Testing compatibility of a linear map with two intermediate stages
amounts to testing its induced map on the two subquotients. -/
theorem intermediate_le_comap_iff (f : M →ₗ[R] N)
    (hp : P ≤ P'.comap f) (hq : Q ≤ Q'.comap f)
    (A : Submodule R (P.Subquotient Q)) (B : Submodule R (P'.Subquotient Q')) :
    intermediate P Q A ≤ (intermediate P' Q' B).comap f ↔ A ≤ B.comap (map f hp hq) := by
  rw [← intermediate_le_intermediate_iff (A := A), intermediate_comap_map, le_inf_iff,
    and_iff_right (intermediate_le A)]

@[simp] theorem intermediate_inj {A B : Submodule R (P.Subquotient Q)} :
    intermediate P Q A = intermediate P Q B ↔ A = B := by
  rw [le_antisymm_iff, intermediate_le_intermediate_iff, intermediate_le_intermediate_iff,
    ← le_antisymm_iff]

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
theorem scalar_intermediate_iff {S : Type*} [SMul S R] [SMul S M] [IsScalarTower S R M]
    (T : Module.End R M)
    (hp : P ≤ P.comap T) (hq : Q ≤ Q.comap T) (c : S)
    (A B : Submodule R (P.Subquotient Q)) :
    (∀ x ∈ intermediate P Q B, T x - c • x ∈ intermediate P Q A) ↔
      ∀ y ∈ B, map T hp hq y - c • y ∈ A := by
  have he (x : P) : T x - c • (x : M) ∈ intermediate P Q A ↔
      map T hp hq (Quotient.mk x) - c • Quotient.mk x ∈ A := by
    rw [map_mk, ← Quotient.mk_smul, ← Quotient.mk_sub, ← coe_mem_intermediate]
    rfl
  change (∀ x ∈ (intermediate P Q B : Set M), T x - c • x ∈ intermediate P Q A) ↔ _
  rw [intermediate_def B, Submodule.map_coe, Set.forall_mem_image,
    (Q.comap P.subtype).mkQ_surjective.forall]
  exact forall_congr' fun x ↦ forall_congr' fun _ ↦ he x

end Submodule.Subquotient
