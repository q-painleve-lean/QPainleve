/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.Matrix.Lattice
import Mathlib.LinearAlgebra.Matrix.Bilinear
import TauCeti.Data.Matrix.Mul
import QPainleve.Data.Matrix.Twisted

/-!
# Laurent gauge differences

We write A and B for the inverses of the two connection matrices.
The difference operator on regular matrices loses at most the larger of
their pole bounds. The inverse equation only requires regularity of the inverse
and an order bound on the residual of the forward equation.
-/

public noncomputable section

open scoped LaurentSeries
open Matrix Submodule

namespace TauCeti.LaurentSeries

variable {R m n l : Type*} [CommRing R]
variable [Fintype m] [Fintype n] (q : Rˣ) (A : Matrix m m R⸨X⸩) (B : Matrix n n R⸨X⸩)

/-- The linear operator whose kernel gives gauges in inverse coordinates. -/
def gaugeDifference : Module.End R (Matrix m n R⸨X⸩) :=
  (mulLeftLinearMap n R A).comp (rescale q).toLinearMap.mapMatrix - mulRightLinearMap m R B

@[simp] theorem gaugeDifference_apply (G : Matrix m n R⸨X⸩) :
    gaugeDifference q A B G = A * G.map (rescale q) - G * B := by rfl

section

variable {S : Type*} [CommRing S] (f : R →+* S)

local notation "φ" => (HahnSeries.mapRingHom f : R⸨X⸩ →+* S⸨X⸩)
local notation "ψ" => Units.map f.toMonoidHom

/-- Extension of coefficients commutes with the rectangular gauge operator. -/
@[simp↓] theorem mapRingHom_gaugeDifference {m n : Type*} [Fintype m] [Fintype n] (q : Rˣ)
    (A : Matrix m m R⸨X⸩) (B : Matrix n n R⸨X⸩) (G : Matrix m n R⸨X⸩) :
    (gaugeDifference q A B G).map φ =
      gaugeDifference (ψ q) (A.map φ) (B.map φ) (G.map φ) := by
  have he : (G.map (rescale q)).map φ = (G.map φ).map (rescale (ψ q)) :=
    Matrix.ext fun _ _ ↦ mapRingHom_rescale f q _
  rw [gaugeDifference_apply, gaugeDifference_apply, Matrix.map_sub _ (map_sub _),
    Matrix.map_mul, Matrix.map_mul, he]

end

variable {A B} {N M : ℤ}

/-- Computing the gauge equation to precision N requires only N + M
coefficients of a regular matrix when both pole orders are at most M. -/
theorem gaugeDifference_mem_of_mem (ha : A ∈ (lattice R R (-M)).matrix)
    (hb : B ∈ (lattice R R (-M)).matrix) {G : Matrix m n R⸨X⸩}
    (hg : G ∈ (lattice R R (N + M)).matrix) :
    gaugeDifference q A B G ∈ (lattice R R N).matrix := by
  rw [gaugeDifference_apply]
  apply Submodule.sub_mem
  · simpa only [show -M + (N + M) = N by omega] using
      mul_mem_matrix_lattice ha ((map_rescale_mem_matrix_lattice_iff q G).mpr hg)
  · simpa only [add_neg_cancel_right] using mul_mem_matrix_lattice hg hb

/-- Regular matrices solving the equation through orders strictly below N. -/
def gaugeSolutions (A : Matrix m m R⸨X⸩) (B : Matrix n n R⸨X⸩) (N : ℤ) :
    Submodule R (Matrix m n R⸨X⸩) :=
  (lattice R R 0).matrix ⊓ (lattice R R N).matrix.comap (gaugeDifference q A B)

theorem gaugeSolutions_def (A : Matrix m m R⸨X⸩) (B : Matrix n n R⸨X⸩) (N : ℤ) :
    gaugeSolutions q A B N =
      (lattice R R 0).matrix ⊓ (lattice R R N).matrix.comap (gaugeDifference q A B) := (rfl)

@[simp] theorem mem_gaugeSolutions_iff (G : Matrix m n R⸨X⸩) :
    G ∈ gaugeSolutions q A B N ↔ G ∈ (lattice R R 0).matrix ∧
      gaugeDifference q A B G ∈ (lattice R R N).matrix := by rfl

variable {q} {G : Matrix m n R⸨X⸩} [Fintype l] {C : Matrix l l R⸨X⸩}

/-- The twisted Leibniz rule for the inverse-coordinate equation. -/
theorem gaugeDifference_mul (q : Rˣ) (A : Matrix m m R⸨X⸩) (B : Matrix n n R⸨X⸩)
    (C : Matrix l l R⸨X⸩) (G : Matrix m n R⸨X⸩) (H : Matrix n l R⸨X⸩) :
    gaugeDifference q A C (G * H) =
      gaugeDifference q A B G * H.map (rescale q) + G * gaugeDifference q B C H := by
  exact Matrix.twisted_sub_mul (rescale q).toRingHom A B C G H

/-- Approximate solutions compose without loss of precision. -/
theorem mul_mem_gaugeSolutions {H : Matrix n l R⸨X⸩}
    (hg : G ∈ gaugeSolutions q A B N) (hh : H ∈ gaugeSolutions q B C N) :
    G * H ∈ gaugeSolutions q A C N := by
  rw [mem_gaugeSolutions_iff] at hg hh ⊢
  rw [gaugeDifference_mul q A B C]
  refine ⟨mul_mem_matrix_lattice hg.1 hh.1, Submodule.add_mem _ ?_ ?_⟩
  · simpa only [add_zero] using
      mul_mem_matrix_lattice hg.2 ((map_rescale_mem_matrix_lattice_iff q H).mpr hh.1)
  · simpa only [zero_add] using mul_mem_matrix_lattice hg.1 hh.2

variable [DecidableEq m] [DecidableEq n] {H : Matrix n m R⸨X⸩}

/-- A regular inverse is a solution of the reverse equation to the same precision. -/
theorem inverse_mem_gaugeSolutions (hg : gaugeDifference q A B G ∈ (lattice R R N).matrix)
    (hh : H ∈ (lattice R R 0).matrix) (gh : G * H = 1) (hg' : H * G = 1) :
    H ∈ gaugeSolutions q B A N := by
  rw [mem_gaugeSolutions_iff]
  refine ⟨hh, ?_⟩
  have he : gaugeDifference q B A H = -(H * gaugeDifference q A B G * H.map (rescale q)) := by
    rw [gaugeDifference_apply, gaugeDifference_apply, Matrix.mul_sub, ← Matrix.mul_assoc H A,
      ← Matrix.mul_assoc H G, hg', Matrix.one_mul]
    rw [← neg_sub]
    exact congrArg Neg.neg ((rescale q).toRingHom.mul_map_sub_mul_map_cancel gh (H * A) B).symm
  rw [he]
  apply Submodule.neg_mem
  simpa only [zero_add, add_zero] using mul_mem_matrix_lattice
    (mul_mem_matrix_lattice hh hg) ((map_rescale_mem_matrix_lattice_iff q H).mpr hh)

omit [DecidableEq m] in
/-- After changing frame by G, the multiplicative error has lost only
the pole bound of the original source matrix U. -/
theorem gauge_error_mem (hg : gaugeDifference q A B G ∈ (lattice R R N).matrix)
    (hh : H ∈ (lattice R R 0).matrix) (hg' : H * G = 1)
    {U : Matrix n n R⸨X⸩} (hu : U ∈ (lattice R R (-M)).matrix) (bu : B * U = 1) :
    H * A * G.map (rescale q) * U - 1 ∈ (lattice R R (N - M)).matrix := by
  have he := mul_mem_matrix_lattice
    (mul_mem_matrix_lattice hh hg) hu
  rw [zero_add, ← sub_eq_add_neg, gaugeDifference_apply, Matrix.mul_sub, Matrix.sub_mul,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc H G, hg', Matrix.one_mul, bu] at he
  exact he

end TauCeti.LaurentSeries
