/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Diagonal.Vertical
public import QPainleve.Algebra.Polynomial.Laurent.Projective
public import QPainleve.Algebra.Polynomial.Laurent.Submodule
public import QPainleve.LinearAlgebra.Quotient.Diagonal.Rank
public import QPainleve.RingTheory.Pure.Basic
import QPainleve.Algebra.QuantumTorus.Ray.Diagonal.Span
import QPainleve.Algebra.QuantumTorus.Ray.PrincipalParts.Flat
import QPainleve.LinearAlgebra.Orientation.Primitive
import TauCeti.RingTheory.Flat.Pi
import TauCeti.RingTheory.Ideal.Operations
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Finite presentation and projectivity at opposite vertical cuts -/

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
    {r s : ℤ}

local notation "I" => {i // x (v i) = 0}
local notation "z" => o.transverse h x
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
  have hk' := hk
  rw [hasDiagonalRank_iff, ← intersectionStep_def, ← filtrationDiagonal_def] at hk'
  obtain ⟨hsur, hfin, hproj, -⟩ := hk'
  obtain ⟨hfp, hflat⟩ := finitePresentation_and_flat_of_vertical he hx
    (fun i _ ↦ ha i) (fun i _ ↦ hex i) (fun i _ ↦ hm i)
    (fun i _ ↦ hf i) (fun i _ ↦ hp i) hsur L heq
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

end QPainleve.IntegralTorus
