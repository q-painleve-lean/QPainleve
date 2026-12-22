/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.BaseChange.InvariantDivisor

/-!
# Boundary points of toric schemes

Over a Noetherian domain the generic points of the ray divisors are codimension-one points of
the fan scheme. Their closures cover the complement of the zero-cone chart.
-/

public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace TauCeti.Toric.Fan

universe u

variable {N R : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} [CommRing R] (Φ : Fan i)

variable (R) in
/-- At a point of an affine chart off the zero-cone chart, some ray ideal vanishes. -/
theorem exists_rayChartIdeal_le_of_notMem_range (hbot : (⊥ : PointedCone ℝ V) ∈ Φ.cones)
    {σ : Φ.cones} {y : affineChart R Φ.lattice σ.val}
    (hy : Φ.affineChartι R σ y ∉ Set.range (Φ.affineChartι R ⟨⊥, hbot⟩)) :
    ∃ ρ : ToricRay σ.val,
      rayChartIdeal Φ.lattice (Φ.isToricCone σ.property) R ρ ≤ y.asIdeal := by
  let hσ := Φ.isToricCone σ.property
  have hface := hσ.salient.bot_isFaceOf
  obtain ⟨m, hm, he⟩ := hσ.rational.exists_mem_dualSemigroup_inf_ker_eq Φ.lattice hface
  have hy' : y ∉ Set.range (faceAffineChartMap R Φ.lattice hface) := by
    rintro ⟨a, rfl⟩
    exact hy ⟨a, by rw [← Φ.faceAffineChartMap_comp_affineChartι R (τ := ⟨⊥, hbot⟩) hface,
      Scheme.Hom.comp_apply]⟩
  rw [range_faceAffineChartMap R Φ.lattice hσ.fg hface ⟨m, hm⟩ he] at hy'
  have := y.isPrime
  exact exists_rayChartIdeal_le_of_single_mem Φ.lattice hσ R y.asIdeal ⟨m, hm⟩ (not_not.mp hy')

variable [IsDomain R] [IsNoetherianRing R]

/-- In any chart containing a fan ray, the generic point of the ray divisor is the ray prime. -/
theorem coe_rayGenericPoint_ofToricRay (σ : Φ.cones) (ρ : ToricRay σ.val) :
    (Φ.rayGenericPoint R (Ray.ofToricRay Φ σ ρ)).val = Φ.affineChartι R σ
      ⟨rayChartIdeal Φ.lattice (Φ.isToricCone σ.property) R ρ, inferInstance⟩ := by
  have h : (Ray.ofToricRay Φ σ ρ).toToricRay Φ σ (Ray.toCone_ofToricRay_le Φ σ ρ) = ρ := by
    simp
  rw [coe_rayGenericPoint_eq_affineChartι R _ σ (Ray.toCone_ofToricRay_le Φ σ ρ)]
  simp only [h]

/-- Every point off the zero-cone chart is a specialization of a ray point. -/
theorem exists_rayGenericPoint_specializes (hbot : (⊥ : PointedCone ℝ V) ∈ Φ.cones)
    {x : Φ.finiteFanScheme R} (hx : x ∉ Set.range (Φ.affineChartι R ⟨⊥, hbot⟩)) :
    ∃ ρ : Φ.Ray, (Φ.rayGenericPoint R ρ).val ⤳ x := by
  obtain ⟨σ, y, rfl⟩ := Φ.exists_affineChartι_apply_eq R x
  obtain ⟨ρ, hρ⟩ := Φ.exists_rayChartIdeal_le_of_notMem_range R hbot hx
  refine ⟨Ray.ofToricRay Φ σ ρ, ?_⟩
  rw [coe_rayGenericPoint_ofToricRay]
  exact Specializes.map ((PrimeSpectrum.le_iff_specializes _ y).mp hρ)
    (Φ.affineChartι R σ).continuous

/-- The complement of the zero chart is the union of the closures of the ray points. -/
theorem compl_range_zeroChart_eq_iUnion_closure (hbot : (⊥ : PointedCone ℝ V) ∈ Φ.cones) :
    (Set.range (Φ.affineChartι R ⟨⊥, hbot⟩))ᶜ =
      ⋃ ρ : Φ.Ray, closure {(Φ.rayGenericPoint R ρ).val} :=
  Set.Subset.antisymm (fun _ hx ↦ Set.mem_iUnion.mpr
      ((Φ.exists_rayGenericPoint_specializes hbot hx).imp fun _ ↦ specializes_iff_mem_closure.mp))
    (Set.iUnion_subset fun ρ ↦ closure_minimal (Set.singleton_subset_iff.mpr
      (rayGenericPoint_notMem_range_affineChartι_bot R ρ hbot))
      (Φ.affineChartι R ⟨⊥, hbot⟩).isOpenEmbedding.isOpen_range.isClosed_compl)

end TauCeti.Toric.Fan
