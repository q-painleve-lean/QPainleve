/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.SesquilinearForm.Orthogonal
public import TauCeti.LinearAlgebra.BilinearForm.Prod

/-!
# Duality for quotients with representable annihilator

Right separation and representability of just the annihilator suffice for
the orthogonal to identify the dual of the quotient. In particular this
works for finite families of local tests coupled by additional equations.
-/

public noncomputable section

open LinearMap Module

namespace Submodule

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (S : Submodule R M) (B : M →ₗ[R] N →ₗ[R] R)

/-- Every scalar functional on a quotient is represented by the second entry
of the pairing exactly when every functional killing the relations is represented. -/
theorem surjective_flip_quotientPairing_iff :
    Function.Surjective (S.quotientPairing B).flip ↔ S.dualAnnihilator ≤ B.flip.range := by
  constructor
  · intro hs φ hφ
    obtain ⟨y, hy⟩ := hs (S.dualQuotEquivDualAnnihilator.symm ⟨φ, hφ⟩)
    refine ⟨y.val, LinearMap.ext fun x ↦ ?_⟩
    have he := LinearMap.congr_fun hy (Quotient.mk x)
    rw [flip_apply, quotientPairing_mk_apply, dualQuotEquivDualAnnihilator_symm_apply_mk] at he
    exact he
  intro h φ
  obtain ⟨y, hy⟩ := h (S.dualQuotEquivDualAnnihilator φ).property
  have hm : y ∈ S.orthogonalBilin B := by
    rw [← comap_dualAnnihilator_eq_orthogonalBilin, mem_comap, hy]
    exact (S.dualQuotEquivDualAnnihilator φ).property
  refine ⟨⟨y, hm⟩, LinearMap.ext fun x ↦ ?_⟩
  obtain ⟨z, rfl⟩ := S.mkQ_surjective x
  rw [flip_apply, mkQ_apply, quotientPairing_mk_apply]
  exact LinearMap.congr_fun hy z

/-- A right-separating pairing identifies the orthogonal with the dual of
the quotient if the pairing represents the annihilator. -/
def orthogonalBilinEquivDualQuotient (hi : B.SeparatingRight)
    (hs : S.dualAnnihilator ≤ B.flip.range) :
    S.orthogonalBilin B ≃ₗ[R] Dual R (M ⧸ S) :=
  LinearEquiv.ofBijective _ ⟨S.injective_flip_quotientPairing hi.flip_injective,
    (S.surjective_flip_quotientPairing_iff B).mpr hs⟩

@[simp] theorem orthogonalBilinEquivDualQuotient_apply_mk (hi : B.SeparatingRight)
    (hs : S.dualAnnihilator ≤ B.flip.range) (y : S.orthogonalBilin B) (x : M) :
    S.orthogonalBilinEquivDualQuotient B hi hs y (Quotient.mk x) = B x y :=
  quotientPairing_mk_apply S B x y

/-- A representative of the inverse is determined by evaluation on all classes. -/
theorem orthogonalBilinEquivDualQuotient_symm_apply_eq_iff (hi : B.SeparatingRight)
    (hs : S.dualAnnihilator ≤ B.flip.range) (φ : Dual R (M ⧸ S)) (y : S.orthogonalBilin B) :
    (S.orthogonalBilinEquivDualQuotient B hi hs).symm φ = y ↔
      ∀ x : M, B x y = φ (Quotient.mk x) := by
  rw [LinearEquiv.symm_apply_eq, eq_comm, LinearMap.ext_iff]
  constructor
  · intro h x
    rw [← orthogonalBilinEquivDualQuotient_apply_mk S B hi hs, h]
  intro h y
  obtain ⟨x, rfl⟩ := S.mkQ_surjective y
  rw [mkQ_apply, orthogonalBilinEquivDualQuotient_apply_mk, h]

section Pi

variable {ι : Type*} [Fintype ι] {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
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

end Pi

end Submodule
