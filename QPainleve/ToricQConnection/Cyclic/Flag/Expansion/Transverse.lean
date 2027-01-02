/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Signed
public import QPainleve.ToricQConnection.Filtration.Transverse.Chart.Shift.Laurent
import QPainleve.Algebra.QuantumTorus.Laurent.Projection

/-!
# The cyclic flag of a completed transverse row

The reference cut for completion is arbitrary. The starting lattice for
the flag lies at global degree zero on the positive chart and at minus
one period on the negative chart. Each lattice of the flag is generated
by the corresponding algebraic stage of the refinement.
-/

public noncomputable section

open scoped PowerSeries LaurentSeries Polynomial LaurentPolynomial Pointwise
open Module Submodule LaurentPolynomial TauCeti TauCeti.LaurentSeries
open TauCeti.AlgebraicGeometry.projectiveLine

attribute [local instance] QPainleve.LaurentSeries.isScalarTower_of_powerSeries

open QPainleve.ToricQConnection QPainleve.LaurentSeries

namespace QPainleve.IntegralTorus

variable {ι : Type*} {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {q : Rˣ}
    {P : ι → ℤ → Submodule R M} {N : Type*} [AddCommGroup N] [Free ℤ N]
    {o : Orientation ℤ N (Fin 2)} {h : finrank ℤ N = 2}
    {a : OrientedTorus o h q →ₐ[R] Module.End R M} {v : ι → N} {x y : Dual ℤ N}
    (he : ∀ i, IsRayEquivariant a (v i) (P i)) (j : Fin 2)
    (ha : ∀ i, Antitone (P i))
    (hy : y (o.transverse h x) = 1) (i : {i // 0 < (if j = 0 then 1 else -1) * x (v i)}) (n : ℤ)

local notation "X₀" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom a))
  (Orientation.projectionX o h q x)
local notation "act" => Module.compHom M (AlgHom.toRingHom (laurentEval (R := R) X₀))
local notation "tower" => AlgHom.isScalarTower_compHom (laurentEval (R := R) X₀) (M := M)
local notation "ε" => ite (j = 0) (1 : ℤ) (-1)
local notation "p" => ite (j = 0) q q⁻¹
local notation "hs" => fun k _ ↦ chart_X_smul_mem_iff x j (he k)
local notation "ha₀" => fun k _ ↦ ha k
local notation "hz" => bijective_chartPolynomialModule_X_smul R M j
local notation "row" => positiveStep (b := fun k ↦ ε * x (v k)) ha₀ hs i
local notation "V" => puncturedCompletion R (row n)

variable (hex : ⨆ k, P i k = ⊤) (hu : IsPrimitive (v i))
    [Module.Finite R ((P i 0).Subquotient (P i 1))]
    [Projective R ((P i 0).Subquotient (P i 1))] {m r : ℕ}

local notation "Λ" => transverseRayLattice (x := x) j i he ha hex n hu
local notation "f" => LinearMap.restrictScalars R
  (positiveStepLaurentExpansion (b := fun k ↦ ε * x (v k)) ha₀ hs hz i hex n)
local notation "F" => transverseRayShift he j ha₀ hy i n
local notation "offset" => ite (j = 0) (0 : ℤ) (m : ℤ)
local notation "cut(" l ")" => Submodule.restrictScalars R
  (ProjectiveLattice.toSubmodule (Λ l))

private theorem comap_start (hm : ε * x (v i) = m) :
    letI := act
    letI := tower
    letI := chartPolynomialModule R M j
    letI := isScalarTower_chartPolynomialModule R M j
    letI := IsScalarTower.to₁₂₄ R R[X] R⟦X⟧ V
    (if j = 0 then cut(-offset) else coordinate R V • cut(-offset)).comap f = P i 0 := by
  let := act
  have := tower
  let := chartPolynomialModule R M j
  have := isScalarTower_chartPolynomialModule R M j
  let := IsScalarTower.to₁₂₄ R R[X] R⟦X⟧ V
  suffices (if j = 0 then cut(-offset) else coordinate R V • cut(-offset)) = cut(0) by
    rw [this]
    exact Submodule.ext (mem_transverseRayLattice_iff j i he ha hex n hu 0)
  split
  · rw [neg_zero]
  · have e := map_smulOfUnit_transverseRayLattice j i he ha hex n hu (-(m : ℤ)) 1
    rw [zpow_one, one_smul, hm, neg_add_cancel] at e
    rw [← e, ProjectiveLattice.toSubmodule_map]
    apply SetLike.coe_injective
    rw [coe_coordinate_smul, coe_restrictScalars, coe_restrictScalars, map_coe, ← Set.image_smul]
    rfl

/-- For either end, the original boundary flag is equivalent to a unique
cyclic flag in the punctured row. Expansion recovers every stage, and
its power series span recovers the corresponding projective lattice. -/
theorem isRayScalarFlag_iff_existsUnique_transverseRayFlag
    (hm : ε * x (v i) = m) (t : Fin r → Rˣ) (d : Fin r → ℕ)
    (C : ℤ → Fin (r + 1) → Submodule R M) :
    letI := act
    letI := tower
    letI := chartPolynomialModule R M j
    letI := isScalarTower_chartPolynomialModule R M j
    letI := IsScalarTower.to₁₂₄ R R[X] R⟦X⟧ V
    IsRayScalarFlag a (v i) (P i) (fun l ↦ ↑(t l)) d C ↔
      ∃! D : CyclicEndFlag p F m (y (v i)) (fun l ↦ ↑(t l ^ ε)) d (Λ (-offset)),
        (fun k ↦ D.expansionStep f (k + offset)) = C ∧
          ∀ k l, (D.lattice (k + offset) l).toSubmodule =
            span R⟦X⟧ (f '' (C k l : Set M)) := by
  let := act
  have := tower
  let := chartPolynomialModule R M j
  have := isScalarTower_chartPolynomialModule R M j
  let := IsScalarTower.to₁₂₄ R R[X] R⟦X⟧ V
  have hsp := span_range_transverseRayExpansion he j i n hex ha hu
  have hf := transverseRayExpansion_mem_intertwiners he j ha₀ hy i n hex
  have hX := Operators.unitX_smul_range_of_mem_intertwiners hf (by split <;> decide)
  obtain ⟨w, hw, hw'⟩ := o.exists_apply_eq_one_and_intersectionForm_eq h hy
  let b := o.rayBasis h hw
  have hb : b.orientation = o := o.rayBasis_orientation h hw
  let B := Operators.ofLaurentShift (a.bijective_projectionShift hy)
  have ha' : B.lift.comp (coordinateEquiv o h q hb).toAlgHom = a := by
    rw [show B = _ from Operators.ofLaurentShift_projectionShift a hy hw hw']
    apply AlgHom.ext
    intro u
    exact (rayOperatorEquiv_symm_apply o h q hw _ u).symm.trans
      (DFunLike.congr_fun ((rayOperatorEquiv o h q hw).symm_apply_apply a) u)
  have hc := Basis.characterCoordinates_boundary hb (v i)
  rw [Basis.characterCoordinates_apply, show b 0 = w from o.rayBasis_zero h hw,
    show b 1 = _ from o.rayBasis_one h hw, o.intersectionForm_transverse,
    o.intersectionForm_swap w (v i), hw', Prod.mk.injEq, neg_inj] at hc
  have hx : b.repr (v i) 0 = (m : ℤ) * ε := by
    rw [← hc.2, ← hm, mul_comm ε, mul_assoc, show ε * ε = 1 by split <;> decide, mul_one]
  have hm' : 0 < m := by exact_mod_cast (hm ▸ i.property : (0 : ℤ) < m)
  have hP : IsRayEquivariant (B.lift.comp (coordinateEquiv o h q hb).toAlgHom) (v i) (P i) :=
    ha'.symm ▸ he i
  have H := CyclicEndFlag.isRayScalarFlag_iff_existsUnique_expansionStep hu hm' hc.1.symm hP
    (ha i zero_le_one) hsp j hx (transverseRayShift_smul he j ha₀ hy i n) hf
    (comap_start he j ha i n hex hu hm) t d C
  rw [ha'] at H
  rw [H]
  apply existsUnique_congr
  intro D
  refine ⟨fun hC ↦ ⟨hC, fun k l ↦ ?_⟩, And.left⟩
  rw [← hC]
  exact (D.span_image_expansionStep hX hsp (k + offset) l).symm

end QPainleve.IntegralTorus
