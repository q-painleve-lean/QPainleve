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
module. The graded pieces are identified by sending representatives
to their classes in the numerator modulo the denominator.
-/

public section

namespace Submodule.Subquotient

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {P Q : Submodule R M} {P' Q' : Submodule R N}

/-- The inverse image of a submodule of P / Q viewed inside the ambient module. -/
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

@[simp] theorem intermediate_le_intermediate_iff {A B : Submodule R (P.Subquotient Q)} :
    intermediate P Q A ≤ intermediate P Q B ↔ A ≤ B := by
  rw [intermediate_def, intermediate_def, map_le_map_iff_of_injective P.subtype_injective,
    comap_le_comap_iff_of_surjective (Q.comap P.subtype).mkQ_surjective]

theorem intermediate_injective (P Q : Submodule R M) : Function.Injective (intermediate P Q) :=
  fun _ _ he ↦ le_antisymm (intermediate_le_intermediate_iff.mp he.le)
    (intermediate_le_intermediate_iff.mp he.ge)

@[simp] theorem intermediate_bot (P Q : Submodule R M) :
    intermediate P Q ⊥ = P ⊓ Q := by
  rw [intermediate, comap_bot, ker_mkQ, map_comap_subtype]

@[simp] theorem intermediate_top (P Q : Submodule R M) :
    intermediate P Q ⊤ = P := by
  rw [intermediate, comap_top, map_top, range_subtype]

/-- The subquotient of two intermediate stages is the corresponding
subquotient of the original stages in the quotient. -/
noncomputable def intermediateSubquotientEquiv (A B : Submodule R (P.Subquotient Q)) :
    (intermediate P Q B).Subquotient (intermediate P Q A) ≃ₗ[R] B.Subquotient A :=
  quotientSubquotientEquiv A B

@[simp] theorem intermediateSubquotientEquiv_mk (A B : Submodule R (P.Subquotient Q))
    (x : P) (hx : Quotient.mk x ∈ B) :
    intermediateSubquotientEquiv A B
      (Quotient.mk ⟨x, (coe_mem_intermediate B x).mpr hx⟩) =
        Quotient.mk (⟨Quotient.mk x, hx⟩ : B) :=
  quotientSubquotientEquiv_mk A B ⟨x, hx⟩

/-- The order correspondence for nested endpoints. -/
noncomputable def intermediateOrderIso (h : Q ≤ P) :
    Submodule R (P.Subquotient Q) ≃o Set.Icc Q P :=
  (iccOrderIsoQuotientOfMapEq (Q.comap P.subtype)
    (by rw [map_comap_subtype, inf_eq_right.mpr h])).symm

@[simp] theorem coe_intermediateOrderIso (h : Q ≤ P) (A : Submodule R (P.Subquotient Q)) :
    (intermediateOrderIso h A).val = intermediate P Q A := by
  rw [← inf_eq_right.mpr (intermediateOrderIso h A).property.2, ← map_comap_subtype]
  rw [intermediate_def]
  congr 1
  ext x
  exact mem_iccOrderIsoQuotientOfMapEq_symm_apply_iff _ _ A x

@[simp] theorem mk_mem_intermediateOrderIso_symm_iff (h : Q ≤ P) (L : Set.Icc Q P) (x : P) :
    Quotient.mk x ∈ (intermediateOrderIso h).symm L ↔ (x : M) ∈ L.val := by
  rw [← coe_mem_intermediate, ← coe_intermediateOrderIso h, OrderIso.apply_symm_apply]

/-- Testing compatibility of a linear map with two intermediate stages
amounts to testing its induced map on the two subquotients. -/
theorem intermediate_le_comap_iff (f : M →ₗ[R] N)
    (hp : P ≤ P'.comap f) (hq : Q ≤ Q'.comap f)
    (A : Submodule R (P.Subquotient Q)) (B : Submodule R (P'.Subquotient Q')) :
    intermediate P Q A ≤ (intermediate P' Q' B).comap f ↔ A ≤ B.comap (map f hp hq) := by
  have he : f ∘ₗ P.subtype = P'.subtype ∘ₗ f.restrict hp := by rfl
  rw [intermediate_def, map_le_iff_le_comap, ← comap_comp, he, comap_comp, intermediate_def,
    comap_map_eq_of_injective P'.subtype_injective,
    ← comap_le_comap_iff_of_surjective (Q.comap P.subtype).mkQ_surjective,
    ← comap_comp, ← comap_comp]
  have hm : (Q'.comap P'.subtype).mkQ ∘ₗ f.restrict hp = map f hp hq ∘ₗ
      (Q.comap P.subtype).mkQ := by
    ext x
    exact (map_mk f hp hq x).symm
  rw [hm]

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
  change (∀ x ∈ (intermediate P Q B : Set M), T x - c • x ∈ intermediate P Q A) ↔ _
  rw [intermediate_def B, Submodule.map_coe, Set.forall_mem_image,
    (Q.comap P.subtype).mkQ_surjective.forall]
  exact forall_congr' fun x ↦ forall_congr' fun _ ↦ he x

end Submodule.Subquotient
