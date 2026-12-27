/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.Matrix.Window
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Kernel
public import QPainleve.RingTheory.LaurentSeries.DifferenceEquation.Gauge
import TauCeti.Algebra.Module.Submodule.Quotient.Basic
import Mathlib.LinearAlgebra.Matrix.Bilinear

/-!
# Finite precision horizontal matrices

We write A and B for the inverses of the two connection matrices.
The difference operator on regular matrices loses at most the larger of
their pole bounds. A regular invertible approximate solution identifies
the truncated solution modules by multiplication.
-/

public noncomputable section

open scoped LaurentSeries
open Matrix Submodule

namespace TauCeti.LaurentSeries

variable {R m n l : Type*} [CommRing R]
variable [Fintype m] [Fintype n] (q : Rˣ) (A : Matrix m m R⸨X⸩) (B : Matrix n n R⸨X⸩)

variable {A B} {N M : ℤ}
variable {q} {G : Matrix m n R⸨X⸩} [Fintype l] {C : Matrix l l R⸨X⸩}
variable [DecidableEq m] [DecidableEq n] {H : Matrix n m R⸨X⸩}

/-- Left multiplication by an invertible solution identifies solution jets
for the two targets, with arbitrary source system C and truncation D. -/
def gaugeJetEquiv (C : Matrix l l R⸨X⸩) (D : ℤ)
    (hg : G ∈ gaugeSolutions q A B N) (hh : H ∈ (lattice R R 0).matrix)
    (gh : G * H = 1) (hg' : H * G = 1) :
    (gaugeSolutions q B C N).Subquotient (lattice R R D).matrix ≃ₗ[R]
      (gaugeSolutions q A C N).Subquotient (lattice R R D).matrix := by
  let e : Matrix n l R⸨X⸩ ≃ₗ[R] Matrix m l R⸨X⸩ :=
    LinearEquiv.ofLinearMap (mulLeftLinearMap l R G) (mulLeftLinearMap l R H)
      (by ext X : 1; simp [← Matrix.mul_assoc, gh])
      (by ext X : 1; simp [← Matrix.mul_assoc, hg'])
  refine Subquotient.congr e (le_antisymm ?_ ?_) (le_antisymm ?_ ?_)
  · exact map_le_iff_le_comap.mpr fun _ hy ↦ mul_mem_gaugeSolutions hg hy
  · rw [map_equiv_eq_comap_symm]
    exact fun _ hy ↦ mul_mem_gaugeSolutions (inverse_mem_gaugeSolutions
      ((mem_gaugeSolutions_iff q G).mp hg).2 hh gh hg') hy
  · apply map_le_iff_le_comap.mpr
    intro Y hy
    change G * Y ∈ (lattice R R D).matrix
    simpa only [zero_add] using mul_mem_matrix_lattice ((mem_gaugeSolutions_iff q G).mp hg).1 hy
  · rw [map_equiv_eq_comap_symm]
    intro Y hy
    change H * Y ∈ (lattice R R D).matrix
    simpa only [zero_add] using mul_mem_matrix_lattice hh hy

@[simp] theorem gaugeJetEquiv_mk (D : ℤ)
    (hg : G ∈ gaugeSolutions q A B N) (hh : H ∈ (lattice R R 0).matrix)
    (gh : G * H = 1) (hg' : H * G = 1) (X : gaugeSolutions q B C N) :
    gaugeJetEquiv C D hg hh gh hg' (Submodule.Quotient.mk X) =
      Submodule.Quotient.mk (⟨G * X.val, mul_mem_gaugeSolutions hg X.property⟩ :
        gaugeSolutions q A C N) := by
  unfold gaugeJetEquiv
  rw [Subquotient.congr_mk]
  rfl

section Truncation

omit [DecidableEq m] [DecidableEq n]

variable (q) (ha : A ∈ (lattice R R (-M)).matrix) (hb : B ∈ (lattice R R (-M)).matrix)

/-- The finite linear system between the windows [0, N + M) and [-M, N). -/
def gaugeJetMap (N : ℤ) (ha : A ∈ (lattice R R (-M)).matrix)
    (hb : B ∈ (lattice R R (-M)).matrix) :
    ((lattice R R 0).matrix (m := m) (n := n)).Subquotient (lattice R R (N + M)).matrix →ₗ[R]
      ((lattice R R (-M)).matrix (m := m) (n := n)).Subquotient (lattice R R N).matrix :=
  Subquotient.map (gaugeDifference q A B)
    (fun _ hx ↦ gaugeDifference_mem_of_mem q ha hb (by simpa using hx))
    (fun _ hx ↦ gaugeDifference_mem_of_mem q ha hb hx)

@[simp] theorem gaugeJetMap_mk (X : (lattice R R 0).matrix (m := m) (n := n)) :
    gaugeJetMap q N ha hb (Submodule.Quotient.mk X) =
      Submodule.Quotient.mk (⟨gaugeDifference q A B X,
        gaugeDifference_mem_of_mem q ha hb (by simp)⟩ :
        (lattice R R (-M)).matrix (m := m) (n := n)) := by
  rw [gaugeJetMap, Subquotient.map_mk]

/-- Kernel of the finite system expressed as classes of regular solutions. -/
def gaugeJetKerEquiv (N : ℤ) (ha : A ∈ (lattice R R (-M)).matrix)
    (hb : B ∈ (lattice R R (-M)).matrix) :
    (gaugeSolutions q A B N).Subquotient (lattice R R (N + M)).matrix ≃ₗ[R]
      LinearMap.ker (gaugeJetMap q N ha hb) := by
  unfold gaugeJetMap
  exact (subquotientEquivOfEq _ _ _ _ rfl (gaugeSolutions_eq q N)).trans
    (Subquotient.kerMapEquiv ..)

@[simp] theorem gaugeJetKerEquiv_mk (X : gaugeSolutions q A B N) :
    (gaugeJetKerEquiv q N ha hb (Submodule.Quotient.mk X)).val =
      Submodule.Quotient.mk (⟨X.val, ((mem_gaugeSolutions_iff q X.val).mp X.property).1⟩ :
        (lattice R R 0).matrix (m := m) (n := n)) := by
  unfold gaugeJetKerEquiv gaugeJetMap
  rw [id_eq, LinearEquiv.trans_apply, subquotientEquivOfEq_mk, Subquotient.kerMapEquiv_mk]

end Truncation

/-- An invertible jet solution identifies the kernel of the model system
with that of the given system. The source and its pole bound are fixed. -/
def gaugeKernelEquiv (hg : G ∈ gaugeSolutions q A B N)
    (hh : H ∈ (lattice R R 0).matrix) (gh : G * H = 1) (hg' : H * G = 1)
    (ha : A ∈ (lattice R R (-M)).matrix) (hb : B ∈ (lattice R R (-M)).matrix)
    (hc : C ∈ (lattice R R (-M)).matrix) :
    LinearMap.ker (gaugeJetMap q N hb hc) ≃ₗ[R] LinearMap.ker (gaugeJetMap q N ha hc) :=
  (gaugeJetKerEquiv q N hb hc).symm.trans <|
    (gaugeJetEquiv C (N + M) hg hh gh hg').trans (gaugeJetKerEquiv q N ha hc)

/-- On representatives, transport of the finite kernel is multiplication by the gauge. -/
@[simp] theorem gaugeKernelEquiv_mk (hg : G ∈ gaugeSolutions q A B N)
    (hh : H ∈ (lattice R R 0).matrix) (gh : G * H = 1) (hg' : H * G = 1)
    (ha : A ∈ (lattice R R (-M)).matrix) (hb : B ∈ (lattice R R (-M)).matrix)
    (hc : C ∈ (lattice R R (-M)).matrix) (X : gaugeSolutions q B C N) :
    (gaugeKernelEquiv hg hh gh hg' ha hb hc
      (gaugeJetKerEquiv q N hb hc (Submodule.Quotient.mk X))).val =
      Submodule.Quotient.mk (⟨G * X.val,
        ((mem_gaugeSolutions_iff q _).mp (mul_mem_gaugeSolutions hg X.property)).1⟩ :
        (lattice R R 0).matrix (m := m) (n := l)) := by
  simp only [gaugeKernelEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    gaugeJetEquiv_mk, gaugeJetKerEquiv_mk]

end TauCeti.LaurentSeries
