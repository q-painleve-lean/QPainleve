/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.DifferenceEquation.Gauge.Basic
public import TauCeti.RingTheory.LaurentSeries.DifferenceEquation.CyclicBlock

/-! # Changing coefficients of the gauge equation -/

public section

open scoped LaurentSeries
open Matrix HahnSeries

namespace TauCeti.LaurentSeries

variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)

local notation "φ" => (HahnSeries.mapRingHom f : R⸨X⸩ →+* S⸨X⸩)
local notation "ψ" => Units.map f.toMonoidHom

/-- Scalar extension acts entrywise on the units of a cyclic block. -/
@[simp] theorem mapRingHom_cyclicMonomialMatrix {m : ℕ} [NeZero m] (a : ℤ)
    (u : ZMod m → Rˣ) :
    (cyclicMonomialMatrix a u).map φ = cyclicMonomialMatrix a (fun i ↦ ψ (u i)) := by
  apply Matrix.ext
  intro i j
  rw [map_apply, cyclicMonomialMatrix_apply, cyclicMonomialMatrix_apply]
  split
  · rw [mapRingHom_apply]
    exact HahnSeries.map_single f.toZeroHom
  · exact map_zero _

/-- Extension of coefficients commutes with the rectangular gauge operator. -/
theorem mapRingHom_gaugeDifference {m n : Type*} [Fintype m] [Fintype n] (q : Rˣ)
    (A : Matrix m m R⸨X⸩) (B : Matrix n n R⸨X⸩) (G : Matrix m n R⸨X⸩) :
    (gaugeDifference q A B G).map φ =
      gaugeDifference (ψ q) (A.map φ) (B.map φ) (G.map φ) := by
  have he : (G.map (rescale q)).map φ = (G.map φ).map (rescale (ψ q)) :=
    Matrix.ext fun _ _ ↦ mapRingHom_rescale f q _
  rw [gaugeDifference_apply, gaugeDifference_apply, Matrix.map_sub _ (map_sub _),
    Matrix.map_mul, Matrix.map_mul, he]

end TauCeti.LaurentSeries
