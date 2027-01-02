/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Transverse.Chart.Shift.Laurent
import QPainleve.Algebra.QuantumTorus.Projection.Intertwiner
import QPainleve.Algebra.Module.Filtration.Polynomial.Expansion.BoundedMap
import TauCeti.Algebra.Module.LinearMap.CompHom

/-! # Completing a bounded torus intertwiner on one ray -/

public section

open scoped PowerSeries LaurentSeries Polynomial LaurentPolynomial
open Module Submodule LaurentPolynomial TauCeti
open TauCeti.AlgebraicGeometry.projectiveLine

attribute [local instance] Polynomial.powerSeriesModuleAdicCompletion
  Polynomial.isScalarTower_powerSeriesModuleAdicCompletion

namespace QPainleve.IntegralTorus

variable {ι κ : Type*} {R M M' : Type*} [CommRing R] [AddCommGroup M] [Module R M] {q : Rˣ}
    [AddCommGroup M'] [Module R M'] {N : Type*} [AddCommGroup N] [Free ℤ N]
    {o : Orientation ℤ N (Fin 2)} {h : finrank ℤ N = 2}
    {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {b : OrientedTorus o h q →ₐ[R] Module.End R M'}
    {v : ι → N} {v' : κ → N} {x y : Dual ℤ N}
    {P : ι → ℤ → Submodule R M} {Q : κ → ℤ → Submodule R M'}
    (he : ∀ i, IsRayEquivariant a (v i) (P i)) (he' : ∀ i, IsRayEquivariant b (v' i) (Q i))
    (hy : y (o.transverse h x) = 1) (j : Fin 2)
    (i : {i // 0 < (if j = 0 then 1 else -1) * x (v i)})
    (i' : {i // 0 < (if j = 0 then 1 else -1) * x (v' i)})
    (ha : ∀ k, 0 < (if j = 0 then 1 else -1) * x (v k) → Antitone (P k))
    (ha' : ∀ k, 0 < (if j = 0 then 1 else -1) * x (v' k) → Antitone (Q k))
    (hex : ⨆ k, P i k = ⊤) (hex' : ⨆ k, Q i' k = ⊤)

local notation "X₀(" f ")" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom f))
  (Orientation.projectionX o h q x)
local notation "act(" f "," V ")" => Module.compHom V
  (AlgHom.toRingHom (laurentEval (R := R) X₀(f)))
local notation "tower(" f "," V ")" => AlgHom.isScalarTower_compHom
  (laurentEval (R := R) X₀(f)) (M := V)
local notation "ε" => ite (j = 0) (1 : ℤ) (-1)
local notation "hs(" e ")" => fun k _ ↦ chart_X_smul_mem_iff x j (e k)
local notation "row(" e "," A "," w "," l ")" =>
  positiveStep (b := fun k ↦ ε * x (w k)) A hs(e) l
local notation "exp(" e "," A "," l "," H "," c ")" =>
  transverseRayExpansion (x := x) j l e A H c

/-- At either end, a torus intertwiner bounded on one pair of steps extends
uniquely to a Laurent-linear intertwiner of the completed shifts. It detects
all pairs of bounds. The two rows may come from different families at
the same end. Only the source expansion is required to span. -/
theorem existsUnique_comp_transverseRayExpansion (n m : ℤ) (g : M →ₗ[R] M')
    (hg : ∀ z, Function.Semiconj g (a z) (b z))
    {u w : ℤ} (hb : Set.MapsTo g (P i u) (Q i' w)) :
    letI := act(a,M)
    letI := act(b,M')
    letI := tower(a,M)
    letI := tower(b,M')
    letI := chartPolynomialModule R M j
    letI := chartPolynomialModule R M' j
    letI := isScalarTower_chartPolynomialModule R M j
    letI := isScalarTower_chartPolynomialModule R M' j
    span R⸨X⸩ (Set.range (exp(he,ha,i,hex,n))) = ⊤ →
    ∃! p : puncturedCompletion R ↥(row(he,ha,v,i) n) →ₗ[R⸨X⸩]
        puncturedCompletion R ↥(row(he',ha',v',i') m),
      (∀ z, p (exp(he,ha,i,hex,n) z) = exp(he',ha',i',hex',m) (g z)) ∧
      Function.Semiconj p (transverseRayShift he j ha hy i n)
        (transverseRayShift he' j ha' hy i' m) ∧
      ∀ l k, Set.MapsTo g (P i l) (Q i' k) ↔
        Set.MapsTo p (span R⟦X⟧ (exp(he,ha,i,hex,n) '' (P i l : Set M)))
          (span R⟦X⟧ (exp(he',ha',i',hex',m) '' (Q i' k : Set M'))) := by
  let := act(a,M)
  let := act(b,M')
  have := tower(a,M)
  have := tower(b,M')
  let := chartPolynomialModule R M j
  let := chartPolynomialModule R M' j
  have := isScalarTower_chartPolynomialModule R M j
  have := isScalarTower_chartPolynomialModule R M' j
  intro hsp
  rw [transverseRayExpansion_def] at hsp
  simp_rw [transverseRayExpansion_def]
  obtain ⟨hl, hf⟩ := (AlgHom.semiconj_iff_projectionShift a b hy g).mp hg
  let gL : M →ₗ[R[T;T⁻¹]] M' := { g with map_smul' := hl }
  have : LinearMap.CompatibleSMul M M' R[X] R[T;T⁻¹] :=
    LinearMap.CompatibleSMul.of_compHom (chartPolynomialModule_smul R M j)
      (chartPolynomialModule_smul R M' j)
  let f : M →ₗ[R[X]] M' := gL.restrictScalars R[X]
  obtain ⟨p, ⟨hp, ht⟩, huniq⟩ := existsUnique_comp_positiveStepLaurentExpansion
    (b := fun k ↦ ε * x (v k)) (c := fun k ↦ ε * x (v' k))
    ha hs(he) (bijective_chartPolynomialModule_X_smul R M j) i hex n
    ha' hs(he') (bijective_chartPolynomialModule_X_smul R M' j) i' hex' m
    f (u := u) (v := w) hb hsp
  refine ⟨p, ⟨hp, ?_, ht⟩, fun p' h' ↦ huniq p' ⟨h'.1, h'.2.2⟩⟩
  intro z
  rw [transverseRayShift_apply, transverseRayShift_apply]
  refine (semiconj_positiveStepLaurentShift_iff
    ha hs(he) (bijective_chartPolynomialModule_X_smul R M j) i hex n
    ha' hs(he') (bijective_chartPolynomialModule_X_smul R M' j) i' hex' m
    (bijOn_projectionShift_row he j ha hy i n).mapsTo
    (bijOn_projectionShift_row he' j ha' hy i' m).mapsTo
    hsp (g := g) hp).mpr ?_ z
  intro z l
  rw [chartPolynomialRescaleMap_apply, chartPolynomialRescaleMap_apply, hf z, sub_self]
  exact zero_mem _

end QPainleve.IntegralTorus
