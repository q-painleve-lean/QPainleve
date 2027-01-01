/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Patching.TorsionQuotient
public import TauCeti.Algebra.Module.Submodule.Pointwise

/-! # Finite jets under extension of scalars along a formal patch -/

public noncomputable section

open Submodule
open scoped Pointwise

/-- A scalar multiple of the entire module extends to the corresponding
multiple of the target module. -/
theorem IsBaseChange.span_image_smul_top {R S M N : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    [Module S N] [IsScalarTower R S N] {f : M →ₗ[R] N} (hf : IsBaseChange S f) (z : R) :
    span S (f '' (z • (⊤ : Submodule R M) : Submodule R M)) =
      algebraMap R S z • (⊤ : Submodule S N) := by
  rw [coe_pointwise_smul, show (↑(⊤ : Submodule R M) : Set M) = Set.univ from rfl,
    ← hf.span_range_eq_top, ← span_smul, ← Set.image_univ]
  congr 1
  exact Set.image_comm (g := (z • ·)) (g' := (algebraMap R S z • ·))
    (fun x ↦ by rw [map_smul, IsScalarTower.algebraMap_smul])

variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N]
    [IsScalarTower R S N] {f : M →ₗ[R] N} {z : R} {w : S}

namespace Submodule

/-- A condition containing one power of the parameter has power-torsion quotient. -/
theorem isTorsion'_quotient_of_pow_smul_top_le {P : Submodule R M} {n : ℕ}
    (h : z ^ n • (⊤ : Submodule R M) ≤ P) :
    Module.IsTorsion' (M ⧸ P) (Submonoid.powers z) :=
  (isTorsion'_quotient_iff _ _).mpr fun x ↦
    ⟨z ^ n, ⟨n, rfl⟩, h ((mem_smul_pointwise_iff_exists _ _ _).mpr ⟨x, mem_top, rfl⟩)⟩

end Submodule

namespace IsBaseChange

variable (hf : IsBaseChange S f)
    (hq : ∀ n : ℕ, Function.Bijective (Ideal.quotientMap
      ((Ideal.span {z ^ n}).map (algebraMap R S)) (algebraMap R S) Ideal.le_comap_map))
    (hw : algebraMap R S z = w)

local notation "V(" n ")" => ((z ^ n) • (⊤ : Submodule R M))
local notation "W(" n ")" => ((w ^ n) • (⊤ : Submodule S N))

include hf hw in
/-- The order-`n` vanishing submodule extends to the order-`n` one. -/
theorem span_image_pow_smul_top (n : ℕ) :
    span S (f '' (V(n) : Submodule R M)) = W(n) := by
  rw [hf.span_image_smul_top, map_pow, hw]

include hf hq hw in
/-- Vanishing to a given order is detected after extension. -/
theorem comap_pow_smul_top (n : ℕ) :
    (W(n).restrictScalars R).comap f = V(n) := by
  rw [← hf.span_image_pow_smul_top hw n]
  exact hf.comap_span_image_eq_of_isTorsion' hq (isTorsion'_quotient_of_pow_smul_top_le le_rfl)

/-- The two modules have canonically isomorphic finite jets. We allow
the target parameter to be specified independently of its presentation. -/
def jetEquiv (n : ℕ) : (M ⧸ V(n)) ≃ₗ[R] (N ⧸ W(n)) :=
  hf.torsionQuotientEquiv hq (isTorsion'_quotient_of_pow_smul_top_le le_rfl)
    (hf.span_image_pow_smul_top hw n)

@[simp] theorem jetEquiv_mk (n : ℕ) (x : M) :
    hf.jetEquiv hq hw n (Submodule.Quotient.mk x) = Submodule.Quotient.mk (f x) :=
  hf.torsionQuotientEquiv_mk hq _ _ x

@[simp] theorem jetEquiv_symm_mk (n : ℕ) (x : M) :
    (hf.jetEquiv hq hw n).symm (Submodule.Quotient.mk (f x)) = Submodule.Quotient.mk x :=
  (hf.jetEquiv hq hw n).symm_apply_eq.mpr (by simp)

/-- Comparison commutes with truncating jets. -/
theorem jetEquiv_factor {m n : ℕ} (h : m ≤ n) (x : M ⧸ V(n)) :
    hf.jetEquiv hq hw m (factor (smul_top_le_smul_top_of_dvd (pow_dvd_pow z h)) x) =
      factor (smul_top_le_smul_top_of_dvd (pow_dvd_pow w h)) (hf.jetEquiv hq hw n x) :=
  hf.torsionQuotientEquiv_factor hq (isTorsion'_quotient_of_pow_smul_top_le le_rfl)
    (hf.span_image_pow_smul_top hw n) (isTorsion'_quotient_of_pow_smul_top_le le_rfl)
    (hf.span_image_pow_smul_top hw m) _ _ x

/-- Original and extended conditions cut out the very same submodule
of jets. No bound on `P` is necessary, since taking jets adds the
order-`n` vanishing condition to the kernel. -/
theorem map_jetEquiv_map_mkQ (n : ℕ) (P : Submodule R M) :
    (P.map V(n).mkQ).map (hf.jetEquiv hq hw n).toLinearMap =
      ((span S (f '' P)).map W(n).mkQ).restrictScalars R := by
  let e := hf.jetEquiv hq hw n
  have he : span S (f '' (V(n) ⊔ P : Submodule R M)) =
      W(n) ⊔ span S (f '' P) := by
    rw [← hf.span_image_pow_smul_top hw n]
    simp only [hf.span_image_eq_map_baseChange, baseChange_sup, Submodule.map_sup]
  have hc : ((W(n) ⊔ span S (f '' P)).restrictScalars R).comap f = V(n) ⊔ P := by
    rw [← he]
    exact hf.comap_span_image_eq_of_isTorsion' hq
      (isTorsion'_quotient_of_pow_smul_top_le (n := n) le_sup_left)
  ext y
  obtain ⟨a, rfl⟩ := e.surjective y
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  change e (Submodule.Quotient.mk x) ∈ (P.map V(n).mkQ).map e.toLinearMap ↔
    e (Submodule.Quotient.mk x) ∈ (span S (f '' P)).map W(n).mkQ
  rw [mem_map_equiv, LinearEquiv.symm_apply_apply,
    show e (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (f x) from hf.jetEquiv_mk hq hw n x]
  change x ∈ (P.map V(n).mkQ).comap V(n).mkQ ↔
    f x ∈ ((span S (f '' P)).map W(n).mkQ).comap W(n).mkQ
  rw [comap_map_mkQ, comap_map_mkQ, ← hc]
  rfl

end IsBaseChange
