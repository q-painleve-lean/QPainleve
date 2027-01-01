/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.DiagonalGluing.Recovery
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.Comparison
import QPainleve.LinearAlgebra.TensorProduct.Quotient.Diagonal.Span
import QPainleve.RingTheory.Pure.Basic
import TauCeti.LinearAlgebra.TensorProduct.Directed

/-!
# Comparing all cuts after a change of coefficients

For a fixed end and cut, the chart intersection commutes with the chosen
coefficient extension if tensoring preserves the diagonal range inclusion.
As a result the comparison of the bundles for every cut is
equivalent to scalar extension on the individual visible rows.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules LaurentPolynomial Submodule

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine.PolynomialLattices.IsDiagonal

local notation "I(" b "," j ")" => {i // ite (j = (0 : Fin 2)) (0 < b i) (b i < 0)}

section

variable {ι R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module R[T;T⁻¹] M]
    [AddCommMonoid N] [Module R N] [Module S N] [IsScalarTower R S N]
    {P : ι → ℤ → Submodule R M} {b : ι → ℤ}
    {L : (ι → ℤ) → PolynomialLattices R M} (hL : IsDiagonal L P b)
    {f : M →ₗ[R] N} (hf : IsBaseChange S f)

include hL hf in
/-- For one chart we only test the diagonal range inclusion at this cut.
The opposite end can be arbitrary. -/
theorem span_image_chart (c : ι → ℤ) (j : Fin 2) [Finite I(b,j)]
    (hi : Function.Injective ((LinearMap.range (LinearMap.pi fun i : I(b,j) ↦
      (P i.val (c i.val)).mkQ)).subtype.lTensor S)) :
    span S (f '' ((L c).chart j : Set M)) =
      ⨅ i : I(b,j), span S (f '' (P i.val (c i.val) : Set M)) := by
  rw [← hf.span_image_iInf_of_injective_lTensor_range_pi_mkQ
    (fun i : I(b,j) ↦ P i.val (c i.val)) hi]
  have h : ((L c).chart j : Set M) =
      ((⨅ i : I(b,j), P i.val (c i.val) : Submodule R M) : Set M) := by
    ext x
    simp only [SetLike.mem_coe, hL.mem_chart_iff, mem_iInf, Subtype.forall]
  rw [h]

include hL hf in
/-- A flat diagonal cokernel at this chart and cut suffices over every algebra. -/
theorem span_image_chart_of_flat_cokernel (c : ι → ℤ) (j : Fin 2) [Finite I(b,j)]
    [Module.Flat R ((∀ i : I(b,j), M ⧸ P i.val (c i.val)) ⧸
      LinearMap.range (LinearMap.pi fun i : I(b,j) ↦ (P i.val (c i.val)).mkQ))] :
    span S (f '' ((L c).chart j : Set M)) =
      ⨅ i : I(b,j), span S (f '' (P i.val (c i.val) : Set M)) := by
  apply hL.span_image_chart hf c j
  exact (isPure_subtype_restrictScalars_of_flat_quotient (R := R)
    (LinearMap.range (LinearMap.pi fun i : I(b,j) ↦ (P i.val (c i.val)).mkQ))).lTensor_injective S

end

variable {ι : Type*} {R S M N : Type u} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [Module R[T;T⁻¹] M] [IsScalarTower R R[T;T⁻¹] M]
    [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
    [Module S[T;T⁻¹] N] [IsScalarTower S S[T;T⁻¹] N]
    {P : ι → ℤ → Submodule R M} {Q : ι → ℤ → Submodule S N} {b : ι → ℤ}
    {L : (ι → ℤ) → PolynomialLattices R M} {K : (ι → ℤ) → PolynomialLattices S N}
    (hL : IsDiagonal L P b) (hK : IsDiagonal K Q b)
    {f : M →ₗ[R] N} (hf : IsBaseChange S f)
    (ht : ∀ x, f ((T 1 : R[T;T⁻¹]) • x) = (T 1 : S[T;T⁻¹]) • f x)
    (hc : ∀ (c : ι → ℤ) (j : Fin 2),
      Function.Injective ((LinearMap.range (LinearMap.pi fun i : I(b,j) ↦
        (P i.val (c i.val)).mkQ)).subtype.lTensor S))

include hL hc in
/-- Scalar extension of the two polynomial lattices is again diagonal
for the image spans of the steps. -/
theorem baseChange [∀ j, Finite I(b,j)] :
    IsDiagonal (fun c ↦ (L c).baseChange S hf ht)
      (fun i n ↦ span S (f '' (P i n : Set M))) b := by
  intro c j
  rw [coe_baseChange_chart, hL.span_image_chart hf c j (hc c j)]
  ext x
  rw [SetLike.mem_coe, mem_iInf, Subtype.forall]
  split <;> rfl

local notation "D(" A "," i ")" =>
  Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule A (Fin 2 → A)) (coord A i)
local notation "U(" A ")" => D(A, 0) ⊓ D(A, 1)
local notation "E(" A ")" => ObjectProperty.FullSubcategory.obj (bundle A)
local notation "V(" c ")" => Functor.obj (pullback (baseChangeProjection R S)) E(L c)

attribute [local instance] Scheme.algebraOfOver

open scoped TorusAtZero

include hL hK ht in
/-- A map on the original Laurent modules induces a unique map on every
pulled-back gluing precisely when it preserves the visible rows. -/
theorem forall_existsUnique_app_pullbackLaurent_iff
    (hex : ∀ i, b i ≠ 0 → ∀ s, ∃ n, s ∈ P i n) :
    (∀ c, ∃! φ : V(c) ⟶ E(K c), ∀ x,
      (K c).gluedLaurentEquiv (φ.app U(S) ((L c).pullbackLaurent S x)) = f x) ↔
      ∀ i, b i ≠ 0 → ∀ n, Set.MapsTo f (P i n) (Q i n) := by
  rw [← hL.mapsTo_chart_iff hK hex]
  exact forall_congr' fun c ↦ (L c).existsUnique_app_pullbackLaurent_iff S ht (K c)

variable [∀ j, Finite I(b,j)] (ha : ∀ i, b i ≠ 0 → Directed (· ≤ ·) (P i))
    (hex : ∀ i, b i ≠ 0 → ⨆ n, P i n = ⊤)

include hL hK hc ha hex in
/-- Checking equality of the extended lattice families at every cut
recovers precisely the coefficient extension on each visible row. -/
theorem baseChange_eq_iff :
    (fun c ↦ (L c).baseChange S hf ht) = K ↔
      ∀ i, b i ≠ 0 → ∀ n, span S (f '' (P i n : Set M)) = Q i n := by
  have he (i) (hi : b i ≠ 0) : ∀ s, ∃ n, s ∈ span S (f '' (P i n : Set M)) := by
    intro s
    obtain ⟨n, w, hw⟩ := TensorProduct.exists_mem_range_lTensor_subtype_of_directed
      (P i) (ha i hi) (hex i hi) (hf.equiv.symm s)
    refine ⟨n, ?_⟩
    rw [hf.span_image_eq_map_baseChange]
    exact ⟨_, ⟨w, hw⟩, hf.equiv.apply_symm_apply _⟩
  rw [(hL.baseChange hf ht hc).eq_iff hK he]
  exact forall_congr' fun i ↦ forall_congr' fun _ ↦ funext_iff

include hL hK hf ht hc ha hex in
/-- The extension map on the original common module induces a unique
pullback isomorphism for every cut precisely when all visible steps
of the target are generated by the original steps. -/
theorem forall_existsUnique_iso_pullbackLaurent_iff :
    (∀ c, ∃! φ : V(c) ≅ E(K c), ∀ x,
      (K c).gluedLaurentEquiv (φ.hom.app U(S) ((L c).pullbackLaurent S x)) = f x) ↔
      ∀ i, b i ≠ 0 → ∀ n, span S (f '' (P i n : Set M)) = Q i n := by
  rw [← hL.baseChange_eq_iff hK hf ht hc ha hex, funext_iff]
  refine forall_congr' fun c ↦ ?_
  rw [(L c).existsUnique_iso_pullbackLaurent_iff S hf ht (K c)]
  simp only [← coe_baseChange_chart S _ hf ht]
  exact ⟨fun h ↦ PolynomialLattices.ext fun j ↦ SetLike.coe_injective (h j),
    fun h j ↦ by rw [h]⟩

end TauCeti.AlgebraicGeometry.projectiveLine.PolynomialLattices.IsDiagonal
