/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Equivariant
public import QPainleve.Algebra.Module.Filtration.Diagonal.Index.Fiber
import QPainleve.Algebra.Module.Filtration.PrincipalParts.Flat
import QPainleve.Algebra.BigOperators.Finset.Int

/-! # Weighted indices of equivariant ray filtrations at field-valued points -/

public section

open Module Submodule

namespace QPainleve.IntegralTorus

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R : Type*} [CommRing R] {M : Type*} {q : Rˣ}
    [AddCommGroup M] [Module R M] {A : OrientedTorus o h q →ₐ[R] Module.End R M}
    {v : ι → N} {P : ι → ℤ → Submodule R M} [Fintype ι]
    (ha : ∀ i, Antitone (P i))
    (he : ∀ i, IsRayEquivariant A (v i) (P i))
    (hx : ∀ i, ⨆ j, P i j = ⊤)
    (hu : ∀ i, ∃ d : Dual ℤ N, d (v i) = 1)
    (hf : ∀ i, Module.Finite R ((P i 0).Subquotient (P i 1)))
    (hp : ∀ i, Module.Flat R ((P i 0).Subquotient (P i 1)))
    {d : ι → ℕ} (hd : ∀ i, ∀ z : PrimeSpectrum R,
      rankAtStalk ((P i 0).Subquotient (P i 1)) z = d i)
    {c : ι → ℤ} {t : ℕ} (H : HasDiagonalRank (fun i ↦ P i (c i)) t)
    {e : ℤ} (hr : (t : ℤ) = e - ∑ i, c i * (d i : ℤ))

attribute [local instance] Submodule.extendedGroup

include ha he hx hu hf hp hd H hr in
/-- At every field-valued point, the diagonal of primitive equivariant rays has
finite kernel and cokernel at any cut. Each step subtracts the rank of the
corresponding initial grade from the index. -/
theorem finite_and_index_filtrationDiagonal_baseChange_of_isRayEquivariant
    (a : ι → ℤ) (K : Type*) [Field K] [Algebra R K] :
    let G i j := (P i j).baseChange K
    Module.Finite K (intersectionStep G a) ∧
      Module.Finite K ((∀ i, TensorProduct R K M ⧸ G i (a i)) ⧸
        LinearMap.range (filtrationDiagonal G a)) ∧
      (filtrationDiagonal G a).index = e - ∑ i, a i * (d i : ℤ) := by
  have hshift i (m : Dual ℤ N) := (exists_ray_shift he m).imp fun _ h ↦ h.1 i
  obtain ⟨hk, hq, hidx⟩ := H.finite_and_index_filtrationDiagonal_baseChange a
    (d := fun i _ ↦ d i) (fun i ↦ (ha i).antitoneOn _)
    (fun i ↦ flat_quotient_of_lattice_shifts (ha i) (hx i) (hshift i) (hu i))
    (fun i j _ ↦ finite_grade_of_lattice_shifts (hshift i) (hu i) j)
    (fun i j _ ↦ by
      obtain ⟨E⟩ := nonempty_gradeEquiv_of_lattice_shifts (F := P i) (hshift i) (hu i) j
      exact Module.Flat.of_linearEquiv E.symm)
    (fun i j _ ↦ by
      rw [rankAtStalk_grade_of_lattice_shifts (F := P i) (hshift i) (hu i) j]
      exact hd i) K
  exact ⟨hk, hq, hidx.trans (Finset.index_eq_of_constant_grades (c := c) (d := d) hr a)⟩

end QPainleve.IntegralTorus
