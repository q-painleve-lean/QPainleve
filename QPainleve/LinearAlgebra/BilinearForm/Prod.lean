/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Prod

/-!
# Perfectness of a product of bilinear forms

Perfectness descends to both orthogonal factors. The comparison uses Mathlib's
`Module.dualProdDualEquivDual` for the dual of a product.
-/

public section

namespace LinearMap.BilinForm

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- A block-diagonal product pairing is perfect exactly when both factors are perfect. -/
@[simp]
theorem isPerfPair_prod_iff {B : LinearMap.BilinForm R M} {C : LinearMap.BilinForm R N} :
    (B.prod C).IsPerfPair ↔ B.IsPerfPair ∧ C.IsPerfPair := by
  have factors (B' : LinearMap.BilinForm R M) (C' : LinearMap.BilinForm R N)
      (h : Function.Bijective (B'.prod C')) :
      Function.Bijective B' ∧ Function.Bijective C' := by
    let e := Module.dualProdDualEquivDual R M N
    have heq : e.symm ∘ (B'.prod C') = Prod.map B' C' := by
      funext x
      apply e.injective
      simp only [Function.comp_apply, LinearEquiv.apply_symm_apply]
      ext y <;> simp [e]
    exact Prod.map_bijective.mp (heq ▸ e.symm.bijective.comp h)
  refine ⟨fun h ↦ ?_, fun ⟨hB, hC⟩ ↦ inferInstance⟩
  obtain ⟨hB, hC⟩ := factors B C h.bijective_left
  obtain ⟨hB', hC'⟩ := factors B.flip C.flip (flip_prod B C ▸ h.bijective_right)
  exact ⟨⟨hB, hB'⟩, ⟨hC, hC'⟩⟩

end LinearMap.BilinForm

namespace Submodule

open LinearMap

variable {R : Type*} [CommSemiring R] {ι : Type*} [Fintype ι]
    {V : ι → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)]
    (L : ∀ i, Submodule R (V i)) (C : ∀ i, LinearMap.BilinForm R (V i))

/-- If each component represents functionals killing its test lattice, their
orthogonal sum represents every functional killing the product lattice. -/
theorem dualAnnihilator_pi_le_range_flip
    (h : ∀ i, (L i).dualAnnihilator ≤ (C i).flip.range) :
    (pi Set.univ L).dualAnnihilator ≤ (LinearMap.BilinForm.pi C).flip.range := by
  classical
  intro φ hφ
  have he (i : ι) : φ.comp (LinearMap.single R V i) ∈ (L i).dualAnnihilator := by
    refine (mem_dualAnnihilator _).mpr fun x hx ↦ (mem_dualAnnihilator φ).mp hφ _ ?_
    exact le_comap_single_pi L hx
  choose Y hY using fun i ↦ show ∃ y, (C i).flip y = φ.comp (LinearMap.single R V i) from
    h i (he i)
  refine ⟨Y, LinearMap.ext fun X ↦ ?_⟩
  change LinearMap.BilinForm.pi C X Y = φ X
  rw [LinearMap.BilinForm.pi_apply]
  have hxy (i : ι) : C i (X i) (Y i) = φ (Pi.single i (X i)) :=
    LinearMap.congr_fun (hY i) (X i)
  simp_rw [hxy]
  rw [← map_sum, LinearMap.sum_single_apply]

end Submodule
