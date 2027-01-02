/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Quotient.Subquotient
public import TauCeti.Algebra.Module.Submodule.Quotient.Basic
public import TauCeti.LinearAlgebra.Exact
public import TauCeti.LinearAlgebra.Submodule.Quotient
public import TauCeti.RingTheory.Flat.Extensions
import QPainleve.Order.Sequence
import TauCeti.LinearAlgebra.Quotient.Basic

/-!
# Scalar maps, finiteness, projectivity and flatness of successive subquotients

A nested pair gives a short exact sequence that splits over the ground ring
when its last term is projective. Scalar actions on the quotient can be
checked on representatives.
-/

public section

namespace Submodule

open Subquotient

@[simp] theorem subquotientEquivOfEq_refl {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] {P Q : Submodule R M} :
    subquotientEquivOfEq Q P Q P rfl rfl = LinearEquiv.refl R _ := by
  ext x
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ x
  simp

/-- A scalar identity on a subquotient can be checked on its representatives. -/
theorem Subquotient.map_eq_smul_id_iff {R M S : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [Semiring S] [SMul S R] [Module S M] [IsScalarTower S R M]
    [SMulCommClass R S M]
    {T : Module.End R M} {P Q : Submodule R M}
    (hp : P ≤ P.comap T) (hq : Q ≤ Q.comap T) (a : S) :
    Subquotient.map T hp hq = a • (LinearMap.id : Module.End R (P.Subquotient Q)) ↔
      ∀ x ∈ P, T x - a • x ∈ Q := by
  rw [LinearMap.ext_iff, (Q.comap P.subtype).mkQ_surjective.forall]
  simp only [mkQ_apply, Subquotient.map_mk, LinearMap.smul_apply, LinearMap.id_apply,
    ← Quotient.mk_smul, Subquotient.mk_eq_mk_iff, Submodule.coe_smul_of_tower, Subtype.forall]

variable {A M : Type*} [Ring A] [AddCommGroup M] [Module A M] {L N : Submodule A M}

namespace Subquotient

/-- Pulling both submodules back along any linear map preserves a Noetherian
subquotient, since the induced map of subquotients is injective. -/
theorem isNoetherian_comap {L : Type*} [AddCommGroup L] [Module A L]
    (P Q : Submodule A M) [IsNoetherian A (P.Subquotient Q)] (f : L →ₗ[A] M) :
    IsNoetherian A ((P.comap f).Subquotient (Q.comap f)) :=
  isNoetherian_of_injective _ ((map_injective_iff f
    (p' := P) (q' := Q) le_rfl le_rfl).mpr inf_le_right)

/-- View the class of an element of P modulo Q inside M / Q. -/
noncomputable def toQuotient (P Q : Submodule A M) : P.Subquotient Q →ₗ[A] M ⧸ Q :=
  mapQ _ _ P.subtype le_rfl

@[simp] theorem toQuotient_mk (P Q : Submodule A M) (x : P) :
    toQuotient P Q (Quotient.mk x) = Quotient.mk x.val := by rfl

/-- The ambient projection is the underlying value of the equivalence with the residue image. -/
theorem toQuotient_eq_coe_quotientComapSubtypeEquivMapMkQ (P Q : Submodule A M)
    (x : P.Subquotient Q) :
    toQuotient P Q x = (P.quotientComapSubtypeEquivMapMkQ Q x).val := by
  obtain ⟨y, rfl⟩ := Quotient.mk_surjective _ x
  rw [toQuotient_mk]
  exact (coe_quotientComapSubtypeEquivMapMkQ_mk _ _ y).symm

theorem toQuotient_injective (P Q : Submodule A M) : Function.Injective (toQuotient P Q) :=
  (mapQ_injective_iff _ Q P.subtype le_rfl).mpr le_rfl

/-- A linear map surjective from a submodule `U ≤ P₀` onto `V` induces a
surjection on `P₀ / P₁ → Q₀ / Q₁` whenever `V` covers `Q₀` modulo `Q₁`. -/
theorem surjective_map_of_surjOn {N : Type*} [AddCommGroup N] [Module A N]
    (f : M →ₗ[A] N) {P₀ P₁ : Submodule A M} {Q₀ Q₁ : Submodule A N}
    {U : Submodule A M} {V : Submodule A N}
    (hU : U ≤ P₀) (hQ : Q₀ ≤ V ⊔ Q₁) (hs : Set.SurjOn f U V)
    (hc : P₀ ≤ Q₀.comap f) (hd : P₁ ≤ Q₁.comap f) :
    Function.Surjective (Subquotient.map f hc hd) := by
  rw [Subquotient.map_surjective_iff]
  exact hQ.trans (sup_le_sup (Set.Subset.trans hs (Set.image_mono hU)) le_rfl)

end Subquotient

/-- For a chain `N ≤ L ≤ U`, the canonical maps `L/N → U/N → U/L` form a short
exact sequence after restriction of scalars. -/
theorem Subquotient.shortExact_restrictScalars (R : Type*) [Semiring R] [SMul R A] [Module R M]
    [IsScalarTower R A M] {U : Submodule A M} (h : L ≤ U) (hn : N ≤ L) :
    let f := (Subquotient.map (p := L) (q := N) (p' := U) (q' := N)
      LinearMap.id h le_rfl).restrictScalars R
    let g := (Subquotient.map (p := U) (q := N) (p' := U) (q' := L)
      LinearMap.id le_rfl hn).restrictScalars R
    Function.Exact f g ∧ Function.Injective f ∧ Function.Surjective g :=
  ⟨exact_map_id_map_id h hn, (map_injective_iff ..).2 (by simp),
    (map_surjective_iff ..).2 (by simp)⟩

variable {R : Type*} [Ring R] [SMul R A] [Module R M] [IsScalarTower R A M]

/-- Finiteness of two consecutive subquotients gives finiteness of the total quotient. -/
theorem finite_subquotient_trans {U : Submodule A M} (h : L ≤ U) (hn : N ≤ L)
    [Module.Finite R (U ⧸ L.comap U.subtype)] [Module.Finite R (L ⧸ N.comap L.subtype)] :
    Module.Finite R (U ⧸ N.comap U.subtype) := by
  obtain ⟨he, -, hs⟩ := shortExact_restrictScalars R h hn
  exact Module.Finite.of_exact he hs

/-- Two consecutive projective subquotients give a projective total quotient
by splitting the sequence over the ground ring. -/
theorem projective_subquotient_trans {R : Type*} [Semiring R] [SMul R A] [Module R M]
    [IsScalarTower R A M] {U : Submodule A M} (h : L ≤ U) (hn : N ≤ L)
    [Module.Projective R (U ⧸ L.comap U.subtype)]
    [Module.Projective R (L ⧸ N.comap L.subtype)] :
    Module.Projective R (U ⧸ N.comap U.subtype) := by
  obtain ⟨he, hi, hs⟩ := shortExact_restrictScalars R h hn
  obtain ⟨e, _, _⟩ := he.exists_linearEquiv_prod_of_projective hi hs
  exact Module.Projective.of_equiv e.symm

/-- If the successive quotients of a descending flag are finitely generated over the base,
then so is the total quotient. -/
theorem finite_subquotient_flag (L : ℕ → Submodule A M) (d : ℕ)
    (hle : ∀ i < d, L (i + 1) ≤ L i)
    (hp : ∀ i < d, Module.Finite R (L i ⧸ (L (i + 1)).comap (L i).subtype)) :
    L d ≤ L 0 ∧ Module.Finite R (L 0 ⧸ (L d).comap (L 0).subtype) :=
  QPainleve.descending_flag_induction (α := Submodule A M)
    (P := fun U N ↦ Module.Finite R (U ⧸ N.comap U.subtype))
    (fun U ↦ by rw [comap_subtype_self]; infer_instance)
    (fun h hn _ _ ↦ finite_subquotient_trans h hn) L d hle hp

/-- If the successive quotients of a descending flag are projective over the base,
then so is the total quotient. -/
theorem projective_subquotient_flag {R : Type*} [Semiring R] [SMul R A] [Module R M]
    [IsScalarTower R A M] (L : ℕ → Submodule A M) (d : ℕ)
    (hle : ∀ i < d, L (i + 1) ≤ L i)
    (hp : ∀ i < d, Module.Projective R (L i ⧸ (L (i + 1)).comap (L i).subtype)) :
    L d ≤ L 0 ∧ Module.Projective R (L 0 ⧸ (L d).comap (L 0).subtype) :=
  QPainleve.descending_flag_induction (α := Submodule A M)
    (P := fun U N ↦ Module.Projective R (U ⧸ N.comap U.subtype))
    (fun U ↦ by rw [comap_subtype_self]; infer_instance)
    (fun h hn _ _ ↦ projective_subquotient_trans h hn) L d hle hp

section Flat

variable {R : Type*} [CommRing R] [SMul R A] [Module R M] [IsScalarTower R A M]

/-- Two consecutive flat subquotients give a flat total quotient over the base. -/
theorem flat_subquotient_trans {U : Submodule A M} (h : L ≤ U) (hn : N ≤ L)
    [Module.Flat R (U ⧸ L.comap U.subtype)] [Module.Flat R (L ⧸ N.comap L.subtype)] :
    Module.Flat R (U ⧸ N.comap U.subtype) := by
  obtain ⟨he, hi, hs⟩ := shortExact_restrictScalars R h hn
  exact he.flat_of_injective_of_surjective hi hs

/-- If the successive quotients of a descending flag are flat over the base,
then so is the total quotient. -/
theorem flat_subquotient_flag (L : ℕ → Submodule A M) (d : ℕ)
    (hle : ∀ i < d, L (i + 1) ≤ L i)
    (hp : ∀ i < d, Module.Flat R (L i ⧸ (L (i + 1)).comap (L i).subtype)) :
    L d ≤ L 0 ∧ Module.Flat R (L 0 ⧸ (L d).comap (L 0).subtype) :=
  QPainleve.descending_flag_induction (α := Submodule A M)
    (P := fun U N ↦ Module.Flat R (U ⧸ N.comap U.subtype))
    (fun U ↦ by rw [comap_subtype_self]; infer_instance)
    (fun h hn _ _ ↦ flat_subquotient_trans h hn) L d hle hp

end Flat

end Submodule

open Submodule

namespace Monotone

variable {A M : Type*} [Ring A] [AddCommGroup M] [Module A M] {n : ℕ}
    {F : Fin (n + 1) → Submodule A M} (hm : Monotone F) {R : Type*}

include hm

/-- Finite generation propagates up the flag from the first stage
when all successive quotients are finite over the base ring. -/
theorem finite_of_flag [Ring R] [SMul R A] [Module R M] [IsScalarTower R A M]
    (h₀ : Module.Finite R (F 0))
    (hf : ∀ i : Fin n, Module.Finite R ((F i.succ).Subquotient (F i.castSucc)))
    (j : Fin (n + 1)) : Module.Finite R (F j) := by
  induction j using Fin.induction with
  | zero => exact h₀
  | succ i ih =>
    let L := (F i.castSucc).comap (F i.succ).subtype
    have : Module.Finite R (L.restrictScalars R) :=
      .equiv ((comapSubtypeEquivOfLe (hm i.castSucc_le_succ)).symm.restrictScalars R)
    have : Module.Finite R ((F i.succ) ⧸ L.restrictScalars R) := hf i
    exact .of_submodule_quotient (L.restrictScalars R)

/-- Projectivity of the quotient by the last stage propagates down a flag
with projective successive quotients, without any finiteness hypothesis. -/
theorem projective_quotient_of_flag [Semiring R] [SMul R A] [Module R M] [IsScalarTower R A M]
    (hl : Module.Projective R (M ⧸ F (Fin.last n)))
    (hp : ∀ i : Fin n, Module.Projective R ((F i.succ).Subquotient (F i.castSucc)))
    (j : Fin (n + 1)) : Module.Projective R (M ⧸ F j) := by
  induction j using Fin.reverseInduction with
  | last => exact hl
  | cast i ih =>
    have : Module.Projective R ((⊤ : Submodule A M).Subquotient (F i.succ)) :=
      .of_equiv ((subquotientEquivOfEqTop _ rfl).symm.restrictScalars R)
    have := hp i
    have := projective_subquotient_trans (R := R) le_top (hm i.castSucc_le_succ)
    exact .of_equiv ((subquotientEquivOfEqTop _ rfl).restrictScalars R)

end Monotone
