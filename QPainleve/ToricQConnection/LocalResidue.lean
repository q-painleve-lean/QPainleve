/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.Matrix.TraceResidue
public import TauCeti.RingTheory.LaurentSeries.Rescale
import QPainleve.LinearAlgebra.BilinearForm.Fixed

/-!
# Local annihilators in the toric tangent complex

At each finite site the allowed variations form the sum of the two regular
lattices in the two frames. Its annihilator imposes regularity in both frames.
At either endpoint of the multiplicative chart the logarithmic differential
pairs by the constant coefficient. The adjoint difference equation is the
fixed-point condition for transport, with the opposite lattice cut at depth
`1 - a` when the end is tested modulo depth `a`.
-/

public noncomputable section

open scoped LaurentSeries
open Matrix HahnSeries TauCeti.LaurentSeries

namespace QPainleve.ToricQConnection

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- At a finite site, a weight and its inverse are regular. A matrix annihilates
all admissible finite-site variations precisely when it is regular on both sides
of the modification. No choice of Smith bases is necessary. -/
theorem mem_finite_tangent_annihilator_iff {w : R⸨X⸩ˣ}
    (hw : w.val ∈ lattice R R 0) (hinv : (↑w⁻¹ : R⸨X⸩) ∈ lattice R R 0)
    (A : (Matrix n n R⸨X⸩)ˣ) (G : Matrix n n R⸨X⸩) :
    G ∈ (traceResidue w.val n).orthogonal
      ((lattice R R 0).matrix ⊔ ((lattice R R 0).matrix).map
        (LinearMap.mulLeftRight R (↑(A⁻¹), ↑A))) ↔
      (∀ i j, G i j ∈ lattice R R 0) ∧
        ∀ i j, (A.val * G * (A⁻¹).val) i j ∈ lattice R R 0 := by
  simpa using mem_traceResidue_orthogonal_lattice_sup_map hw
    (by simpa using hinv) 0 0 (A⁻¹).val A.val G

/-- Adjoint transport on local endomorphisms, with the variable
scaled by `q` and the frame changed by `A`. -/
def localAdjointTransport (q : Rˣ) (A : (Matrix n n R⸨X⸩)ˣ) :
    Module.End R (Matrix n n R⸨X⸩) :=
  (LinearMap.mulLeftRight R (↑(A⁻¹), ↑A)).comp (rescale q).mapMatrix.toLinearMap

theorem localAdjointTransport_apply (q : Rˣ) (A : (Matrix n n R⸨X⸩)ˣ)
    (F : Matrix n n R⸨X⸩) :
    localAdjointTransport q A F = (A⁻¹).val * F.map (rescale q) * A.val := by rfl

/-- At a logarithmic puncture, the trace residue form is preserved by the
combined change of coordinate and change of frame. -/
theorem traceResidue_localAdjointTransport (q : Rˣ) (A : (Matrix n n R⸨X⸩)ˣ)
    (F G : Matrix n n R⸨X⸩) :
    traceResidue ((unitX : R⸨X⸩ˣ)⁻¹).val n
        (localAdjointTransport q A F) (localAdjointTransport q A G) =
      traceResidue ((unitX : R⸨X⸩ˣ)⁻¹).val n F G := by
  rw [val_inv_unitX, traceResidue_single_neg_one, traceResidue_single_neg_one,
    localAdjointTransport_apply,
    localAdjointTransport_apply, mul_assoc _ A.val,
    ← mul_assoc A.val, ← mul_assoc A.val, Units.mul_inv, one_mul, Matrix.trace_mul_cycle,
    Units.mul_inv_cancel_right, Matrix.trace_mul_comm]
  have e : F.map (rescale q) * G.map (rescale q) = (F * G).map (rescale q) :=
    (map_mul (rescale q).mapMatrix F G).symm
  rw [e, ← AddMonoidHom.map_trace, coeff_rescale]
  simp

/-- At an endpoint, annihilating the formal differences and the test lattice
amounts to horizontality and the complementary degree bound. -/
theorem mem_endpoint_annihilator_iff (q : Rˣ) (A : (Matrix n n R⸨X⸩)ˣ)
    (a : ℤ) (G : Matrix n n R⸨X⸩) :
    G ∈ (traceResidue ((unitX : R⸨X⸩ˣ)⁻¹).val n).orthogonal
      ((LinearMap.id - localAdjointTransport q A).range ⊔ (lattice R R a).matrix) ↔
        (A⁻¹).val * G.map (rescale q) * A.val = G ∧
          ∀ i j, G i j ∈ lattice R R (1 - a) := by
  have hs : Function.Surjective (localAdjointTransport q A) := by
    intro Y
    obtain ⟨X, hX⟩ := (rescale q).mapMatrix.surjective (A.val * Y * (A⁻¹).val)
    refine ⟨X, ?_⟩
    rw [localAdjointTransport_apply, ← AlgEquiv.mapMatrix_apply, hX, ← mul_assoc,
      ← mul_assoc, Units.inv_mul, one_mul, Units.inv_mul_cancel_right]
  have h := traceResidue_nondegenerate (unitX : R⸨X⸩ˣ)⁻¹ n
  have hw : ((unitX : R⸨X⸩ˣ)⁻¹).val ∈ lattice R R (-1) := by
    rw [← zpow_neg_one unitX, val_unitX_zpow]
    exact single_mem_lattice le_rfl _
  have hinv : (((unitX : R⸨X⸩ˣ)⁻¹)⁻¹).val ∈ lattice R R (-(-1)) := by
    rw [inv_inv, val_unitX]
    exact single_mem_lattice (by decide) _
  rw [LinearMap.BilinForm.orthogonal, Submodule.orthogonalBilin_sup, Submodule.mem_inf]
  change G ∈ (traceResidue _ n).orthogonal (LinearMap.range _) ∧
    G ∈ (traceResidue _ n).orthogonal _ ↔ _
  rw [LinearMap.BilinForm.mem_orthogonal_range_id_sub_iff h.2 hs
    (traceResidue_localAdjointTransport q A), localAdjointTransport_apply,
    traceResidue_orthogonal_matrix_lattice _ hw hinv, show -a - -1 = 1 - a by omega]
  rfl

end QPainleve.ToricQConnection
