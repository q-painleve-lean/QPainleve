/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.Formal
public import QPainleve.RingTheory.Patching.Jet
import TauCeti.RingTheory.Patching.Polynomial

/-!
# Jets of a glued polynomial lattice

Expansion identifies the entire tower of polynomial jets with the tower
on the formal chart, preserving the images of submodules. Conditions with
power-torsion quotient can also be recovered directly by contraction. Use
`open scoped FormalChartQuotient` to write the target quotients.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry LaurentPolynomial
open scoped PowerSeries Pointwise

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine.FormalChartQuotient

/-- Use the additive group of the formal chart with the same monoid projection
as its power series module. This keeps quotient inference from unfolding the
tensor product of Laurent series and torus sections. -/
scoped instance addCommGroup (R : Type u) [CommRing R] (V : (projectiveLine R).Modules)
    (i : Fin 2) : AddCommGroup (formalChart R V i) :=
  { (inferInstance : AddCommGroup (formalChart R V i)) with
    toAddCommMonoid := inferInstance }

end TauCeti.AlgebraicGeometry.projectiveLine.FormalChartQuotient

namespace TauCeti.AlgebraicGeometry.projectiveLine.PolynomialLattices

variable {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R[T;T⁻¹] M]
    (L : PolynomialLattices R M) (i : Fin 2)

local notation "E" => ObjectProperty.FullSubcategory.obj (bundle L)

open scoped FormalChartQuotient

local notation "F" => formalChart R E i
local notation "j" => L.formalExpansion i

local notation "p" => (Polynomial.X : Polynomial R)
local notation "t" => (PowerSeries.X : R⟦X⟧)
local notation "V(" n ")" => (p ^ n • (⊤ : Submodule (Polynomial R) (L.chart i)))
local notation "W(" n ")" => (t ^ n • (⊤ : Submodule R⟦X⟧ F))

private theorem parameter_eq : algebraMap (Polynomial R) R⟦X⟧ p = t := by
  exact Polynomial.coe_X

/-- At each end, the quotient by the `n`th power of the polynomial parameter
is the corresponding quotient in the formal chart. -/
def formalJetEquiv (n : ℕ) : (L.chart i ⧸ V(n)) ≃ₗ[Polynomial R] (F ⧸ W(n)) :=
  (L.isBaseChange_formalExpansion i).jetEquiv
    (glueingPair_powerSeries_X R).quotientMap_bijective parameter_eq n

@[simp] theorem formalJetEquiv_mk (n : ℕ) (x : L.chart i) :
    L.formalJetEquiv i n (Submodule.Quotient.mk x) = Submodule.Quotient.mk (j x) :=
  (L.isBaseChange_formalExpansion i).jetEquiv_mk
    (glueingPair_powerSeries_X R).quotientMap_bijective parameter_eq n x

@[simp] theorem formalJetEquiv_symm_mk (n : ℕ) (x : L.chart i) :
    (L.formalJetEquiv i n).symm (Submodule.Quotient.mk (j x)) = Submodule.Quotient.mk x :=
  (L.formalJetEquiv i n).symm_apply_eq.mpr (by simp)

open _root_.Submodule in
/-- Expanding commutes with the transition maps of the jet tower. -/
theorem formalJetEquiv_factor {m n : ℕ} (h : m ≤ n) (x : L.chart i ⧸ V(n)) :
    L.formalJetEquiv i m (factor (smul_top_le_smul_top_of_dvd (pow_dvd_pow p h)) x) =
      factor (smul_top_le_smul_top_of_dvd (pow_dvd_pow t h)) (L.formalJetEquiv i n x) :=
  (L.isBaseChange_formalExpansion i).jetEquiv_factor
    (glueingPair_powerSeries_X R).quotientMap_bijective parameter_eq h x

/-- Jets of extended submodules, including every step in a flag,
are the images under the same comparison. -/
theorem map_formalJetEquiv_map_mkQ (n : ℕ) (P : Submodule (Polynomial R) (L.chart i)) :
    (P.map V(n).mkQ).map (L.formalJetEquiv i n).toLinearMap =
      ((Submodule.span R⟦X⟧ (j '' P)).map W(n).mkQ).restrictScalars (Polynomial R) :=
  (L.isBaseChange_formalExpansion i).map_jetEquiv_map_mkQ
    (glueingPair_powerSeries_X R).quotientMap_bijective parameter_eq n P

/-- A formal section admits a polynomial approximation to every order. -/
theorem exists_formalExpansion_sub_mem (n : ℕ) (y : F) :
    ∃ x : L.chart i, j x - y ∈ W(n) := by
  have hf := L.isBaseChange_formalExpansion i
  rw [← hf.span_image_pow_smul_top parameter_eq n]
  exact hf.exists_sub_mem_span_image (glueingPair_powerSeries_X R).quotientMap_bijective
    (Submodule.isTorsion'_quotient_of_pow_smul_top_le le_rfl) y

/-- Formal expansion detects membership in a polynomial condition
with parameter-power-torsion quotient. -/
theorem formalExpansion_mem_span_iff {P : Submodule (Polynomial R) (L.chart i)}
    (hp : Module.IsTorsion' (L.chart i ⧸ P) (Submonoid.powers p)) (x : L.chart i) :
    j x ∈ Submodule.span R⟦X⟧ (j '' P) ↔ x ∈ P := by
  change x ∈ ((Submodule.span R⟦X⟧ (j '' P)).restrictScalars (Polynomial R)).comap j ↔ _
  rw [(L.isBaseChange_formalExpansion i).comap_span_image_eq_of_isTorsion'
    (glueingPair_powerSeries_X R).quotientMap_bijective hp]

/-- Every formal condition with power-torsion quotient is recovered
from the polynomial sections that satisfy it. -/
theorem span_formalExpansion_comap {Q : Submodule R⟦X⟧ F}
    (ht : Module.IsTorsion' (F ⧸ Q) (Submonoid.powers t)) :
    Submodule.span R⟦X⟧ (j '' ((Q.restrictScalars (Polynomial R)).comap j)) = Q := by
  rw [← parameter_eq] at ht
  exact (L.isBaseChange_formalExpansion i).span_image_comap_eq_of_isTorsion'
    (glueingPair_powerSeries_X R).quotientMap_bijective ht

end TauCeti.AlgebraicGeometry.projectiveLine.PolynomialLattices
