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

variable {P : Submodule (Polynomial R) (L.chart i)}
    (hp : Module.IsTorsion' (L.chart i ⧸ P) (Submonoid.powers (Polynomial.X : Polynomial R)))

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
