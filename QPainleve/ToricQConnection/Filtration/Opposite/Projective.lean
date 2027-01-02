/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Opposite.Bundle
public import QPainleve.ToricQConnection.Filtration.Opposite.Family
import QPainleve.Algebra.QuantumTorus.Ray.Diagonal.Projective
import QPainleve.Algebra.QuantumTorus.Ray.PrincipalParts.Flat
import QPainleve.Order.CompleteLattice
import TauCeti.LinearAlgebra.TensorProduct.Subquotient
import TauCeti.RingTheory.Spectrum.Prime.FreeLocus

/-! # Laurent bundles on the two sides of a vertical modification -/

public section

open Module Multiplicative TauCeti TwistedMonoidAlgebra Function Submodule LaurentPolynomial

universe u

namespace QPainleve.IntegralTorus

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R : Type u} [CommRing R] {M : Type*} {q : Rˣ}
    [AddCommGroup M] [Module R M] {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {v : ι → N} {P : ι → ℤ → Submodule R M} {x : Dual ℤ N} {w : N}
    (hv : Injective v) (hw : x w = 1) (hu : ∀ i, IsPrimitive (v i))
    (ha : ∀ i, Antitone (P i)) (hex : ∀ i, ⨆ j, P i j = ⊤)
    (he : ∀ i, IsRayEquivariant a (v i) (P i))
    [Module R[T;T⁻¹] M] [IsScalarTower R R[T;T⁻¹] M]
    (hx : Algebra.lsmul R R M (T 1 : R[T;T⁻¹]) = a (of (ofAdd x)))
    (hf : ∀ i, Module.Finite R ((P i 0).Subquotient (P i 1)))
    (hp : ∀ i, Projective R ((P i 0).Subquotient (P i 1)))
    {d : ι → ℕ} (hd : ∀ i, ∀ p : PrimeSpectrum R,
      rankAtStalk ((P i 0).Subquotient (P i 1)) p = d i)
    {c : ι → ℤ} {t : ℕ} (H : HasDiagonalRank (fun i ↦ P i (c i)) t)
    {r s : ℤ} [Fintype ι] {e : ℤ} (hr : (t : ℤ) = e - ∑ i, c i * (d i : ℤ))
    (hi : 0 < e) (hle : r + s ≤ 1)

local notation "z" => o.transverse h x
local notation "L" => laurentOfMapEq (map_lsmul_inf_opposite he hx (o.apply_transverse h x) r s)

include hv hw hu ha hex he hx hf hp hd H hr hi hle

/-- Both the shoulders (sum zero) and the valleys (sum one) are
finite projective Laurent modules, pure over the base, in a stable
positive-index family with a moving row of positive rank.
No finiteness of the Laurent intersections is assumed. -/
theorem finite_projective_inf_opposite_of_geometrically_stable
    (hs : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K],
      IsIndexStable (fun c ↦ baseChangeAction a K c) (fun i ↦ (P i 0).baseChange K))
    (hmove : ∃ i, x (v i) ≠ 0 ∧ 0 < d i)
    (hlo : 0 ≤ r + s) :
    Module.Finite R[T;T⁻¹] L ∧ Projective R[T;T⁻¹] L ∧ ((L).restrictScalars R).subtype.IsPure := by
  have hsum' (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K] :=
    sup_opposite_baseChange_eq_top_of_isIndexStable hv ha he hex
      (fun i ↦ isPrimitive_def.mp (hu i)) hf hd H hr hi hle
      (fun i ↦ by have := hp i; infer_instance) z K (hs K)
  obtain ⟨hfp, hflat, hpure⟩ := finitePresentation_and_flat_inf_opposite_of_sup
    hv hw hu ha hex he hx hf hp hd H hsum'
  refine ⟨inferInstance, ?_, hpure⟩
  have hmoving (K : Type u) [Field K] [Algebra R K] :
      ∃ i, x (v i) ≠ 0 ∧ ∃ n, (P i n).baseChange K ≠ ⊤ := by
    obtain ⟨i, hne, hpos⟩ := hmove
    refine ⟨i, hne, 1, fun ht ↦ ?_⟩
    have := hf i
    have := hp i
    have := (he i).flat_quotient (ha i) (hex i) (isPrimitive_def.mp (hu i)) 0
    let E := baseChangeSubquotientEquiv
      ((isPure_subtype_restrictScalars_of_flat_quotient (R := R) (P i 0)).lTensor_injective K)
      (Or.inl (ha i (show (0 : ℤ) ≤ 1 by decide)))
    have hrank : finrank K (((P i 0).baseChange K).Subquotient ((P i 1).baseChange K)) = d i :=
      E.finrank_eq.symm.trans (TauCeti.Module.finrank_tensorProduct_eq_of_rankAtStalk_eq
        (funext (hd i)))
    have : Subsingleton (((P i 0).baseChange K).Subquotient ((P i 1).baseChange K)) :=
      Subquotient.subsingleton_iff.mpr (le_top.trans ht.ge)
    exact hpos.ne (finrank_zero_of_subsingleton.symm.trans hrank)
  refine projective_of_le_inf_opposite he hv ha hw (fun i _ ↦ hu i) (fun i _ ↦ hex i)
    hs (fun K _ _ _ ↦ hmoving K) r (fun y _ ↦ DFunLike.congr_fun hx y)
    (fun K _ _ _ ↦ hpure.lTensor_injective K) ?_
  rw [restrictScalars_laurentOfMapEq]
  exact inf_le_inf le_rfl ((antitone_and_iSup_eq_top_extend v ha hex (-z)).1 (by omega))

end QPainleve.IntegralTorus
