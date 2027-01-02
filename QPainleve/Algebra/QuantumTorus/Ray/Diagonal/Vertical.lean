/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Equivariant
public import QPainleve.Algebra.Module.Filtration.Diagonal.Basic
public import QPainleve.LinearAlgebra.Orientation.RayBasis
public import TauCeti.Algebra.Polynomial.Laurent.Polynomial
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.Flat.Basic
import QPainleve.Algebra.Module.Filtration.Polynomial.Fixed
import QPainleve.Algebra.Module.Filtration.Grade.Lattice
import QPainleve.Algebra.QuantumTorus.Ray.Opposite
import QPainleve.LinearAlgebra.Orientation.Primitive

/-! # Vertical rows and opposite cuts of an equivariant ray family -/

public section

open Module Multiplicative TauCeti TwistedMonoidAlgebra Function Submodule LaurentPolynomial

namespace QPainleve.IntegralTorus

section

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R M : Type*} [CommSemiring R] {q : Rˣ}
    [AddCommMonoid M] [Module R M] {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {v : ι → N} {P : ι → ℤ → Submodule R M}
    (he : ∀ i, IsRayEquivariant a (v i) (P i))
    [Module R[T;T⁻¹] M] [IsScalarTower R R[T;T⁻¹] M] {x : Dual ℤ N}
    (hx : Algebra.lsmul R R M (T 1 : R[T;T⁻¹]) = a (of (ofAdd x)))

local notation "F" => Function.extend v P (fun _ ↦ ⊤)
local notation "X" => Algebra.lsmul R R M (T 1 : R[T;T⁻¹])

include he hx in
/-- The horizontal coordinate acts onto the intersection at any two
vertical bounds. An absent row contributes the whole module. -/
theorem map_lsmul_inf_opposite {z : N} (hz : x z = 0) (r s : ℤ) :
    (F z r ⊓ F (-z) s).map X = F z r ⊓ F (-z) s := by
  rw [hx]
  simpa only [hz, add_zero, sub_zero] using! smul_inf_opposite he z x r s

end

section

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R M : Type*} [Semiring R]
    [AddCommMonoid M] [Module R M] {v : ι → N} {P : ι → ℤ → Submodule R M}
    {x : Dual ℤ N} {w : N} (hv : Injective v) (hw : x w = 1)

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

end

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R M : Type*} [CommRing R] {q : Rˣ}
    [AddCommGroup M] [Module R M] {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {v : ι → N} {P : ι → ℤ → Submodule R M}
    (he : ∀ i, IsRayEquivariant a (v i) (P i))
    [Module R[T;T⁻¹] M] [IsScalarTower R R[T;T⁻¹] M] {x : Dual ℤ N}
    (hx : Algebra.lsmul R R M (T 1 : R[T;T⁻¹]) = a (of (ofAdd x)))

local notation "I" => {i // x (v i) = 0}

variable [Finite {i // x (v i) ≠ 0}]
    (ha : ∀ i, x (v i) ≠ 0 → Antitone (P i))
    (hex : ∀ i, x (v i) ≠ 0 → ⨆ j, P i j = ⊤)
    (hu : ∀ i, 0 < x (v i) → ∃ m : Dual ℤ N, m (v i) = 1)
    (hf : ∀ i, 0 < x (v i) → Module.Finite R ((P i 0).Subquotient (P i 1)))
    (hp : ∀ i, 0 < x (v i) → Projective R ((P i 0).Subquotient (P i 1)))
    {c : ι → ℤ} (hD : Surjective (filtrationDiagonal P c))
    [Module.Finite R (intersectionStep P c)] [Projective R (intersectionStep P c)]

include he hx ha hex hu hf hp hD in
/-- The intersection on all zero-weight rows is finitely presented over
the Laurent ring and flat over the base. Only the moving rows need to be
exhaustive and decreasing. Neither stability nor distinct labels are needed. -/
theorem finitePresentation_and_flat_of_vertical
    (L : Submodule R[T;T⁻¹] M) (hL : L.restrictScalars R = ⨅ i : I, P i.val (c i.val)) :
    FinitePresentation R[T;T⁻¹] L ∧ Flat R L := by
  let := Module.compHom ↥L (algebraMap (Polynomial R) R[T;T⁻¹])
  have := IsScalarTower.of_compHom (Polynomial R) R[T;T⁻¹] ↥L
  have := IsScalarTower.to₁₂₄ R (Polynomial R) R[T;T⁻¹] ↥L
  let f : L →ₗ[R] M := L.subtype.restrictScalars R
  have hr : LinearMap.range f = ⨅ i : I, P i.val (c i.val) := by
    rw [← hL]
    exact (L.restrictScalars R).range_subtype
  have hshift i (m : Dual ℤ N) := (exists_ray_shift he m).imp fun _ h ↦ h.1 i
  refine f.finitePresentation_and_flat_of_fixed_diagonal (p := fun i ↦ x (v i) = 0)
    (b := fun i ↦ x (v i.val)) (fun _ _ h ↦ Subtype.ext h) hr hD
    (fun i ↦ ha i i.property) (fun i ↦ hex i i.property)
    (fun i ↦ i.property) ?_ ?_ ?_ R[T;T⁻¹]
  · intro i n y
    rw [← IsScalarTower.algebraMap_smul R[T;T⁻¹], algebraMap_eq_toLaurent, Polynomial.toLaurent_X]
    change Algebra.lsmul R R M (T 1 : R[T;T⁻¹]) y.val ∈ _ ↔ _
    rw [hx]
    exact (he i).smul_mem_iff x n y.val
  · intro i hi j _ _
    have := hf i hi
    exact finite_grade_of_lattice_shifts (F := P i) (hshift i) (hu i hi) j
  · intro i hi j _ _
    have := hp i hi
    exact projective_grade_of_lattice_shifts (F := P i) (hshift i) (hu i hi) j

end QPainleve.IntegralTorus
