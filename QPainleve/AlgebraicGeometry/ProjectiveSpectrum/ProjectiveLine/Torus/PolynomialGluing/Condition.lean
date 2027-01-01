/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.Jet

/-!
# Recovering shifted end conditions on the common open

A power-torsion quotient of the polynomial lattice defines a condition
on Laurent sections by embedding the submodule into the common module.
Expanding into the Laurent series module tests this condition exactly,
including after any integral shift in the local parameter.
-/

public noncomputable section

open CategoryTheory LaurentPolynomial
open scoped PowerSeries LaurentSeries Pointwise

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine.PolynomialLattices

variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R[T;T⁻¹] M]
    (L : PolynomialLattices R M) (i : Fin 2)

local notation "E" => ObjectProperty.FullSubcategory.obj (bundle L)

open scoped TorusAtZero

local notation "F" => formalChart R E i
local notation "j" => L.formalExpansion i

open TauCeti.LaurentSeries

local notation "expAt(" x ")" => torusExpansion R E i (L.gluedLaurentEquiv.symm x)
local notation "varUnit" => (unitX : R⸨X⸩ˣ)

/-- A formal condition pulls back to its contraction inside the polynomial lattice. -/
theorem torusExpansion_mem_map_subtype_iff (Q : Submodule R⟦X⟧ F) (x : M) :
    letI := chartPolynomialModule R M i
    expAt(x) ∈ Q.map (Submodule.subtype F) ↔
      x ∈ ((Q.restrictScalars (Polynomial R)).comap j).map (L.chart i).subtype := by
  let := chartPolynomialModule R M i
  constructor
  · rintro ⟨y, hy, he⟩
    have hx : x ∈ L.chart i :=
      (L.torusExpansion_gluedLaurentEquiv_symm_mem_formalChart_iff i x).mp (he ▸ y.property)
    refine ⟨⟨x, hx⟩, ?_, rfl⟩
    change j ⟨x, hx⟩ ∈ Q
    have eq : j ⟨x, hx⟩ = y := Subtype.ext (by rw [coe_formalExpansion]; exact he.symm)
    rwa [eq]
  · rintro ⟨y, hy, rfl⟩
    exact ⟨j y, hy, L.coe_formalExpansion i y⟩

/-- An integral shift of a formal condition pulls back by the opposite monomial. -/
theorem torusExpansion_mem_zpow_smul_map_subtype_iff (Q : Submodule R⟦X⟧ F) (n : ℤ) (x : M) :
    letI := chartPolynomialModule R M i
    expAt(x) ∈ varUnit ^ n • Q.map (Submodule.subtype F) ↔
      (T (if i = 0 then -n else n) : R[T;T⁻¹]) • x ∈
        ((Q.restrictScalars (Polynomial R)).comap j).map (L.chart i).subtype := by
  let := chartPolynomialModule R M i
  refine (Submodule.mem_pointwise_smul_iff_inv_smul_mem
    (N := Q.map (Submodule.subtype F)) (g := varUnit ^ n) (x := expAt(x))).trans ?_
  rw [← zpow_neg, ← L.torusExpansion_gluedLaurentEquiv_symm_T_smul i (-n) x, neg_neg]
  exact L.torusExpansion_mem_map_subtype_iff i Q _

variable {P : Submodule (Polynomial R) (L.chart i)}
    (hp : Module.IsTorsion' (L.chart i ⧸ P) (Submonoid.powers (Polynomial.X : Polynomial R)))

include hp in
private theorem comap_span_formalExpansion :
    ((Submodule.span R⟦X⟧ (j '' P)).restrictScalars (Polynomial R)).comap j = P := by
  ext x
  exact L.formalExpansion_mem_span_iff i hp x

local notation "extended" =>
  Submodule.map (Submodule.subtype F) (Submodule.span R⟦X⟧ (j '' P))

include hp in
/-- The extension of a polynomial condition to the formal chart
contracts precisely to the original condition on the common open. -/
theorem torusExpansion_mem_map_span_formalExpansion_iff (x : M) :
    letI := chartPolynomialModule R M i
    expAt(x) ∈ extended ↔ x ∈ P.map (L.chart i).subtype := by
  rw [torusExpansion_mem_map_subtype_iff, L.comap_span_formalExpansion i hp]

include hp in
/-- An arbitrary integral shift of the extended condition is tested by the
opposite monomial on Laurent sections. The sign of this monomial reverses
between zero and infinity. -/
theorem torusExpansion_mem_zpow_smul_map_span_formalExpansion_iff (n : ℤ) (x : M) :
    letI := chartPolynomialModule R M i
    expAt(x) ∈ varUnit ^ n • extended ↔
      (T (if i = 0 then -n else n) : R[T;T⁻¹]) • x ∈ P.map (L.chart i).subtype := by
  rw [torusExpansion_mem_zpow_smul_map_subtype_iff, L.comap_span_formalExpansion i hp]

end TauCeti.AlgebraicGeometry.projectiveLine.PolynomialLattices
