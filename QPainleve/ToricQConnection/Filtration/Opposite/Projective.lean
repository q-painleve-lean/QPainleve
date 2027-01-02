/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Opposite.Bundle
import QPainleve.Algebra.QuantumTorus.Ray.Diagonal.Vertical
public import QPainleve.ToricQConnection.Filtration.Opposite.Family
import QPainleve.Algebra.QuantumTorus.Ray.PrincipalParts.Flat
import QPainleve.Order.CompleteLattice
import TauCeti.RingTheory.Flat.Pi
import TauCeti.LinearAlgebra.TensorProduct.Subquotient
import TauCeti.RingTheory.Spectrum.Prime.FreeLocus
import TauCeti.RingTheory.Ideal.Operations
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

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

local notation "F" => Function.extend v P (fun _ ↦ ⊤)
local notation "I" => {i // x (v i) = 0}
local notation "z" => o.transverse h x

include hv hw in
/-- The fixed rows at a primitive projection are precisely the two
opposite vertical cuts. A missing ray contributes the full module. -/
theorem inf_opposite_eq_iInf_vertical (hprim : ∀ i, x (v i) = 0 → IsPrimitive (v i))
    {l : ι → ℤ} {r s : ℤ}
    (hr : ∀ i, v i = z → l i = r) (hs : ∀ i, v i = -z → l i = s) :
    F z r ⊓ F (-z) s = ⨅ i : I, P i.val (l i.val) := by
  have ht := o.apply_transverse h x
  have hle (y : N) (hy : x y = 0) (k : ℤ) (hk : ∀ i, v i = y → l i = k) :
      (⨅ i : I, P i.val (l i.val)) ≤ F y k := by
    by_cases hmem : ∃ i, v i = y
    · obtain ⟨i, rfl⟩ := hmem
      rw [hv.extend_apply, ← hk i rfl]
      exact iInf_le (fun j : I ↦ P j.val (l j.val)) ⟨i, hy⟩
    rw [extend_apply' _ _ _ hmem, Pi.top_apply]
    exact le_top
  refine le_antisymm (le_iInf fun i ↦ ?_) (le_inf (hle _ ht _ hr)
    (hle _ (by rw [map_neg, ht, neg_zero]) _ hs))
  rcases o.eq_transverse_or_neg_of_apply_eq_zero h hw (hprim i i.property) i.property with e | e
  · rw [hr i e, ← e, hv.extend_apply]
    exact inf_le_left
  · rw [hs i e, ← e, hv.extend_apply]
    exact inf_le_right

variable (ha : ∀ i, Antitone (P i)) (hex : ∀ i, ⨆ j, P i j = ⊤)
    (he : ∀ i, IsRayEquivariant a (v i) (P i))
    [Module R[T;T⁻¹] M] [IsScalarTower R R[T;T⁻¹] M]
    (hx : Algebra.lsmul R R M (T 1 : R[T;T⁻¹]) = a (of (ofAdd x)))
    (hf : ∀ i, Module.Finite R ((P i 0).Subquotient (P i 1)))
    (hp : ∀ i, Projective R ((P i 0).Subquotient (P i 1)))
    {d : ι → ℕ} (hd : ∀ i, ∀ p : PrimeSpectrum R,
      rankAtStalk ((P i 0).Subquotient (P i 1)) p = d i)
    {c : ι → ℤ} {t : ℕ} (H : HasDiagonalRank (fun i ↦ P i (c i)) t)
    {r s : ℤ}

local notation "L" => laurentOfMapEq (map_lsmul_inf_opposite he hx (o.apply_transverse h x) r s)

local notation "B(" K ")" => Function.extend v
  (fun i j ↦ Submodule.baseChange K (P i j)) (fun _ ↦ ⊤)

include hv hw hu ha hex he hx hf hp hd H

/-- Spanning on the geometric fibres suffices for finite presentation
on the punctured line, flatness over the base and purity. The cuts
and the index can be arbitrary. -/
theorem finitePresentation_and_flat_inf_opposite_of_sup [Finite ι]
    (hsum : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K],
      B(K) z r ⊔ B(K) (-z) s = ⊤) :
    FinitePresentation R[T;T⁻¹] L ∧ Flat R L ∧ ((L).restrictScalars R).subtype.IsPure := by
  classical
  rcases subsingleton_or_nontrivial R with hR | hR
  · have := Module.subsingleton R M
    exact ⟨inferInstance, inferInstance, LinearMap.isPure_of_subsingleton _⟩
  let := Fintype.ofFinite ι
  let l (i : ι) := if v i = z then r else s
  have hb (i : ι) (h0 : x (v i) = 0) :
      (v i = z ∧ l i ≤ r) ∨ (v i = -z ∧ l i ≤ s) := by
    by_cases h' : v i = z
    · exact .inl ⟨h', by simp [l, h']⟩
    exact .inr ⟨(o.eq_transverse_or_neg_of_apply_eq_zero h hw (hu i) h0).resolve_left h',
      by simp [l, h']⟩
  have hm i := isPrimitive_def.mp (hu i)
  have hclosed (m : Ideal R) (hm : m.IsMaximal) :
      ∃ (K : Type u) (_ : Field K) (_ : Algebra R K),
        m • (⊤ : Submodule R K) ≠ ⊤ ∧
        B(K) z r ⊔ B(K) (-z) s = ⊤ := by
    let K := AlgebraicClosure m.ResidueField
    refine ⟨K, inferInstance, inferInstance, Ideal.smul_top_ne_top_of_le_ker_algebraMap ?_, hsum K⟩
    rw [IsScalarTower.algebraMap_eq R m.ResidueField K,
      RingHom.ker_comp_of_injective _ (algebraMap m.ResidueField K).injective,
      m.ker_algebraMap_residueField]
  obtain ⟨n, hn⟩ := exists_forall_hasDiagonalRank_of_sup_opposite.{_, _, _, _, _, 0}
    hv ha he hex hm hf hp hd H (eq_sub_of_add_eq rfl) hclosed hb
  let b (i : ι) := if x (v i) = 0 then l i else c i - (n : ℤ)
  obtain ⟨k, hk, -⟩ := hn b (fun i h ↦ ite_eq_left h) (fun i h ↦ (ite_eq_right h).le)
  have heq : (L).restrictScalars R = ⨅ i : I, P i.val (b i.val) := by
    rw [restrictScalars_laurentOfMapEq]
    refine inf_opposite_eq_iInf_vertical hv hw (o := o) (h := h) (fun i _ ↦ hu i) ?_ ?_
    · intro i h'
      simp only [b, l, h', o.apply_transverse, ite_true]
    · intro i h'
      have hn : v i ≠ z := by
        intro h''
        obtain ⟨m, hm⟩ := hm i
        rw [← h''] at h'
        have hh := congrArg m h'
        rw [map_neg, hm] at hh
        omega
      have h0 : x (v i) = 0 := by rw [h', map_neg, o.apply_transverse, neg_zero]
      exact (ite_eq_left h0).trans (ite_eq_right hn)
  obtain ⟨hfp, hflat⟩ := finitePresentation_and_flat_of_vertical he hx
    (fun i _ ↦ ha i) (fun i _ ↦ hex i) (fun i _ ↦ hm i)
    (fun i _ ↦ hf i) (fun i _ ↦ hp i) hk L heq
  refine ⟨hfp, hflat, ?_⟩
  rw [heq]
  have hq (i : I) : Flat R (M ⧸ P i.val (b i.val)) := by
    have := hp i
    exact (he i).flat_quotient (ha i) (hex i) (hm i) _
  exact isPure_iInf_of_surjective_pi_mkQ
    ((hasDiagonalRank_iff_subtype _ (fun i ↦ x (v i) = 0) _).mp hk).1

/-- If the opposite cuts span on geometric fibres and their intersection
avoids the locally finite part of the coordinate there, the Laurent
intersection is finite projective and pure in the ambient module. -/
theorem finite_projective_inf_opposite_of_sup_of_disjoint [Finite ι]
    (hsum : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K],
      B(K) z r ⊔ B(K) (-z) s = ⊤)
    (hfree : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K],
      Disjoint (B(K) z r ⊓ B(K) (-z) s)
        (Module.End.locallyFiniteSubmodule ((a (of (ofAdd x))).baseChange K))) :
    Module.Finite R[T;T⁻¹] L ∧ Projective R[T;T⁻¹] L ∧ ((L).restrictScalars R).subtype.IsPure := by
  obtain ⟨hfp, hflat, hpure⟩ := finitePresentation_and_flat_inf_opposite_of_sup
    hv hw hu ha hex he hx hf hp hd H hsum
  refine ⟨inferInstance, ?_, hpure⟩
  exact projective_of_le_inf_extend_of_disjoint
    (fun y _ ↦ DFunLike.congr_fun hx y) (fun K _ _ _ ↦ hpure.lTensor_injective K)
    (restrictScalars_laurentOfMapEq _).le hfree

variable [Fintype ι] {e : ℤ} (hr : (t : ℤ) = e - ∑ i, c i * (d i : ℤ)) (hi : 0 < e)
    (hle : r + s ≤ 1)

include hr hi hle in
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
      (fun i ↦ isPrimitive_def.mp (hu i)) hf hp hd H hr hi hle z K (hs K)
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
