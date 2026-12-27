/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.Matrix.BoundaryDual
public import Mathlib.LinearAlgebra.Prod

/-!
# The dual of a difference obstruction module

A chart variable contributes a coupled family of local Laurent matrices.
The other contribution to the last differential is a local operator whose
image contains a deep lattice at each puncture, such as a difference on
a non-resonant cyclic normal form. Its adjoint supplies the horizontal equation.
-/

public noncomputable section

open scoped LaurentSeries
open LinearMap Module Submodule

namespace TauCeti.LaurentSeries

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    {n : ι → Type*} [∀ i, Fintype (n i)]
    (w : ι → R⸨X⸩ˣ)
    (B : ∀ i, LinearMap.BilinForm R (Matrix (n i) (n i) R⸨X⸩))
    (hB : ∀ i F G, B i F G = ((w i).val * (F * G).trace).coeff (-1))

variable {A : Type*} [AddCommGroup A] [Module R A]
    (f : A →ₗ[R] (∀ i, Matrix (n i) (n i) R⸨X⸩))
    (d d' : (∀ i, Matrix (n i) (n i) R⸨X⸩) →ₗ[R] (∀ i, Matrix (n i) (n i) R⸨X⸩))
    (hd : ∀ X Y, (LinearMap.BilinForm.pi B) (d X) Y = (LinearMap.BilinForm.pi B) X (d' Y))
    {a : ι → ℤ}
    (hL : Submodule.pi Set.univ (fun i ↦ (lattice R R (a i)).matrix) ≤ range d)

include hB hd

/-- The orthogonal equations for the last differential separate into the chart
condition and the adjoint local equation. -/
theorem orthogonalBilin_range_coprod_eq_inf_ker_of_trace :
    (range (f.coprod d)).orthogonalBilin (LinearMap.BilinForm.pi B) =
      (range f).orthogonalBilin (LinearMap.BilinForm.pi B) ⊓ ker d' := by
  have hi := separatingRight_pi_of_trace w B hB
  rw [range_coprod, orthogonalBilin_sup, ← Submodule.map_top d,
    orthogonalBilin_map_eq_comap_orthogonalBilin hd, orthogonalBilin_top_eq_ker,
    ker_eq_bot.mpr hi.flip_injective, comap_bot]

include hL

/-- The adjoint solutions satisfying the chart relations identify the full dual
of the cokernel of `(x,u) ↦ f x + d u`. In the difference complex `d = T - 1`. -/
def traceKernelEquivDualCokernel :
    ((range f).orthogonalBilin (LinearMap.BilinForm.pi B) ⊓ ker d' :
      Submodule R (∀ i, Matrix (n i) (n i) R⸨X⸩)) ≃ₗ[R]
      Module.Dual R ((∀ i, Matrix (n i) (n i) R⸨X⸩) ⧸ range (f.coprod d)) :=
  (LinearEquiv.ofEq _ _ (orthogonalBilin_range_coprod_eq_inf_ker_of_trace
    w B hB f d d' hd).symm).trans <|
    traceOrthogonalEquivDualQuotient w B hB _ (hL.trans (by rw [range_coprod]; exact le_sup_right))

@[simp] theorem traceKernelEquivDualCokernel_apply_mk
    (G : ((range f).orthogonalBilin (LinearMap.BilinForm.pi B) ⊓ ker d' :
      Submodule R (∀ i, Matrix (n i) (n i) R⸨X⸩)))
    (F : (∀ i, Matrix (n i) (n i) R⸨X⸩)) :
    traceKernelEquivDualCokernel w B hB f d d' hd hL G (Submodule.Quotient.mk F) =
      ∑ i, ((w i).val * (F i * G.val i).trace).coeff (-1) := by
  rw [traceKernelEquivDualCokernel, LinearEquiv.trans_apply,
    traceOrthogonalEquivDualQuotient_apply_mk]
  rfl

end TauCeti.LaurentSeries
