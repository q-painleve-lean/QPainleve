/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.Matrix.TraceResidue
import QPainleve.LinearAlgebra.SesquilinearForm.Fixed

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

variable {R n : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]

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

variable {R : Type*} [CommRing R]

/-- At an endpoint, annihilating the formal differences and the test lattice
amounts to horizontality and the complementary degree bound. -/
theorem mem_endpoint_annihilator_iff (q : Rˣ) (A : (Matrix n n R⸨X⸩)ˣ)
    (a : ℤ) (G : Matrix n n R⸨X⸩) :
    G ∈ (traceResidue ((unitX : R⸨X⸩ˣ)⁻¹).val n).orthogonal
      ((LinearMap.id - (localAdjointTransport q A).toLinearMap).range ⊔ (lattice R R a).matrix) ↔
        (A⁻¹).val * G.map (rescale q) * A.val = G ∧
          ∀ i j, G i j ∈ lattice R R (1 - a) := by
  have h := traceResidue_nondegenerate (unitX : R⸨X⸩ˣ)⁻¹ n
  have hw : ((unitX : R⸨X⸩ˣ)⁻¹).val ∈ lattice R R (-1) := by
    rw [← _root_.zpow_neg_one unitX, val_unitX_zpow]
    exact single_mem_lattice le_rfl _
  have hinv : (((unitX : R⸨X⸩ˣ)⁻¹)⁻¹).val ∈ lattice R R (-(-1)) := by
    rw [inv_inv, val_unitX]
    exact single_mem_lattice (by decide) _
  rw [LinearMap.BilinForm.orthogonal, Submodule.orthogonalBilin_sup, Submodule.mem_inf]
  rw [Submodule.mem_orthogonalBilin_range_id_sub_iff h.2
    (localAdjointTransport q A).surjective (traceResidue_localAdjointTransport q A)]
  change localAdjointTransport q A G = G ∧ G ∈ (traceResidue _ n).orthogonal _ ↔ _
  rw [localAdjointTransport_apply, traceResidue_orthogonal_matrix_lattice _ hw hinv,
    show -a - -1 = 1 - a by omega]
  rfl

end QPainleve.ToricQConnection
