/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.BilinearForm.Quotient.Pairing
public import QPainleve.LinearAlgebra.BilinearForm.Prod
public import QPainleve.RingTheory.LaurentSeries.Matrix.ResidueFunctional

/-!
# Trace duality for quotients of local Laurent matrix spaces

At a finite family of punctures, allow any linear relations between local
principal parts. If the relations contain one lattice at each puncture, the
whole algebraic dual of the quotient is represented by Laurent matrices
orthogonal to the relations. A separate weight at each puncture permits the
opposite signs of the logarithmic residues at zero and infinity.
-/

public noncomputable section

open scoped LaurentSeries
open LinearMap Module Submodule Matrix HahnSeries

namespace TauCeti.LaurentSeries

variable {ι : Type*} [Fintype ι]
    {n : ι → Type*} [∀ i, Fintype (n i)]

/-- A sum of local trace residues detects the second argument when each weight
acts injectively. -/
theorem separatingRight_pi_of_trace {R : Type*} [CommSemiring R] (w : ι → R⸨X⸩)
    (hw : ∀ i, Function.Injective (w i * ·))
    (B : ∀ i, LinearMap.BilinForm R (Matrix (n i) (n i) R⸨X⸩))
    (hB : ∀ i F G, B i F G = (w i * (F * G).trace).coeff (-1)) :
    (LinearMap.BilinForm.pi B).SeparatingRight := by
  apply LinearMap.BilinForm.separatingRight_pi_iff.mpr
  intro i G hG
  classical
  refine Matrix.ext fun j k ↦ ?_
  refine hw i ?_
  simp only [Matrix.zero_apply, mul_zero]
  apply residueForm_nondegenerate.1
  intro x
  rw [← coeff_trace_single_mul, ← hB]
  exact hG _

/-- Orthogonality to the test lattices bounds the weighted entries, even if a
weight is zero or a zero divisor. -/
theorem mem_lattice_of_mem_traceOrthogonal {R : Type*} [CommSemiring R] (w : ι → R⸨X⸩)
    (B : ∀ i, LinearMap.BilinForm R (Matrix (n i) (n i) R⸨X⸩))
    (hB : ∀ i F G, B i F G = (w i * (F * G).trace).coeff (-1))
    (S : Submodule R (∀ i, Matrix (n i) (n i) R⸨X⸩))
    {a : ι → ℤ}
    (hS : Submodule.pi Set.univ (fun i ↦ (lattice R R (a i)).matrix) ≤ S)
    (G : S.orthogonalBilin (LinearMap.BilinForm.pi B)) (i : ι) (j k : n i) :
    w i * G.val i j k ∈ lattice R R (-(a i)) := by
  classical
  rw [← residueForm_orthogonal_lattice, LinearMap.BilinForm.mem_orthogonal_iff]
  intro x hx
  have he := G.property (Pi.single i (Matrix.single k j x)) (hS (by
    apply le_comap_single_pi (fun i ↦ (lattice R R (a i)).matrix)
    exact (Matrix.single_mem_matrix (S := (lattice R R (a i) : Set R⸨X⸩)) (zero_mem _)).mpr hx))
  rw [LinearMap.BilinForm.pi_apply_single_left, hB, coeff_trace_single_mul,
    residueForm_isSymm.eq] at he
  exact he

variable {R : Type*} [CommRing R]
    (w : ι → R⸨X⸩ˣ)
    (B : ∀ i, LinearMap.BilinForm R (Matrix (n i) (n i) R⸨X⸩))
    (hB : ∀ i F G, B i F G = ((w i).val * (F * G).trace).coeff (-1))
    (S : Submodule R (∀ i, Matrix (n i) (n i) R⸨X⸩))
    {a : ι → ℤ}
    (hS : Submodule.pi Set.univ (fun i ↦ (lattice R R (a i)).matrix) ≤ S)

include hB hS

/-- Every functional killing the local relations is represented in the second
slot of the sum of weighted trace residues. -/
theorem dualAnnihilator_le_range_flip_pi_of_trace :
    S.dualAnnihilator ≤ (LinearMap.flip (LinearMap.BilinForm.pi B)).range := by
  refine (dualAnnihilator_anti hS).trans (dualAnnihilator_pi_le_range_flip _ B ?_)
  intro i φ hφ
  obtain ⟨G, hG, _⟩ := existsUnique_coeff_trace_mul_eq_of_matrix_le_ker
    (a := a i) (w i) φ (fun _ hx ↦ LinearMap.mem_ker.mpr ((mem_dualAnnihilator φ).mp hφ _ hx))
  exact ⟨G, LinearMap.ext fun F ↦ (hB i F G).trans (hG F)⟩

/-- Inverse trace-residue representation of the algebraic quotient dual, for instance
the dual obstruction module obtained after the local lattice comparison. -/
def traceOrthogonalEquivDualQuotient :
    S.orthogonalBilin (LinearMap.BilinForm.pi B) ≃ₗ[R]
      Module.Dual R ((∀ i, Matrix (n i) (n i) R⸨X⸩) ⧸ S) :=
  S.orthogonalBilinEquivDualQuotient (LinearMap.BilinForm.pi B)
    (separatingRight_pi_of_trace (fun i ↦ (w i).val) (fun i ↦ (w i).isUnit.mul_right_injective)
      B hB)
    (dualAnnihilator_le_range_flip_pi_of_trace w B hB S hS)

@[simp] theorem traceOrthogonalEquivDualQuotient_apply_mk
    (G : S.orthogonalBilin (LinearMap.BilinForm.pi B))
    (F : ∀ i, Matrix (n i) (n i) R⸨X⸩) :
    traceOrthogonalEquivDualQuotient w B hB S hS G (Submodule.Quotient.mk F) =
      ∑ i, ((w i).val * (F i * G.val i).trace).coeff (-1) := by
  rw [traceOrthogonalEquivDualQuotient, orthogonalBilinEquivDualQuotient_apply_mk,
    LinearMap.BilinForm.pi_apply]
  exact Finset.sum_congr rfl fun i _ ↦ hB i _ _

/-- Matrix-unit tests recover every coefficient of the inverse representative,
including the weight of the chosen differential. -/
theorem coeff_traceOrthogonalEquivDualQuotient_symm [DecidableEq ι]
    [∀ i, DecidableEq (n i)]
    (φ : Module.Dual R ((∀ i, Matrix (n i) (n i) R⸨X⸩) ⧸ S))
    (i : ι) (j k : n i) (d : ℤ) :
    let G := (traceOrthogonalEquivDualQuotient w B hB S hS).symm φ
    ((w i).val * G.val i j k).coeff d =
      φ (Submodule.Quotient.mk (Pi.single i (Matrix.single k j (single (-1 - d) 1)))) := by
  intro G
  have he := (S.orthogonalBilinEquivDualQuotient_symm_apply_eq_iff _ _ _ φ G).mp rfl
    (Pi.single i (Matrix.single k j (single (-1 - d) 1)))
  rw [LinearMap.BilinForm.pi_apply_single_left, hB, coeff_trace_single_mul,
    residueForm_single_right, sub_sub_cancel, mul_one] at he
  exact he

end TauCeti.LaurentSeries
