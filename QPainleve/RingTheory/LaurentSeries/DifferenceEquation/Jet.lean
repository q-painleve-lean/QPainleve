/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.Matrix.Window
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Kernel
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

/-- The linear operator whose kernel gives gauges in inverse coordinates. -/
def gaugeDifference : Module.End R (Matrix m n R⸨X⸩) where
  toFun G := A * G.map (rescale q) - G * B
  map_add' X Y := by
    rw [Matrix.map_add _ (map_add _), Matrix.mul_add, Matrix.add_mul, add_sub_add_comm]
  map_smul' c X := by
    rw [Matrix.map_smul _ _ (map_smul _ _), Matrix.mul_smul, Matrix.smul_mul,
      RingHom.id_apply, smul_sub]

theorem gaugeDifference_apply (G : Matrix m n R⸨X⸩) :
    gaugeDifference q A B G = A * G.map (rescale q) - G * B := by rfl

variable {A B} {N M : ℤ}

/-- Computing the gauge equation to precision N requires only N + M
coefficients of a regular matrix when both pole orders are at most M. -/
theorem gaugeDifference_mem_of_mem (ha : A ∈ (lattice R R (-M)).matrix)
    (hb : B ∈ (lattice R R (-M)).matrix) {G : Matrix m n R⸨X⸩}
    (hg : G ∈ (lattice R R (N + M)).matrix) :
    gaugeDifference q A B G ∈ (lattice R R N).matrix := by
  apply Submodule.sub_mem
  · simpa only [show -M + (N + M) = N by omega] using
      mul_mem_matrix_lattice ha ((map_rescale_mem_matrix_lattice_iff q G).mpr hg)
  · simpa only [add_neg_cancel_right] using mul_mem_matrix_lattice hg hb

/-- Regular matrices solving the equation through orders strictly below N. -/
@[expose] def gaugeSolutions (A : Matrix m m R⸨X⸩) (B : Matrix n n R⸨X⸩) (N : ℤ) :
    Submodule R (Matrix m n R⸨X⸩) :=
  (lattice R R 0).matrix ⊓ (lattice R R N).matrix.comap (gaugeDifference q A B)

theorem mem_gaugeSolutions_iff (G : Matrix m n R⸨X⸩) :
    G ∈ gaugeSolutions q A B N ↔ G ∈ (lattice R R 0).matrix ∧
      gaugeDifference q A B G ∈ (lattice R R N).matrix := by rfl

variable {q} {G : Matrix m n R⸨X⸩} [Fintype l] {C : Matrix l l R⸨X⸩}

/-- The twisted Leibniz rule for the inverse-coordinate equation. -/
theorem gaugeDifference_mul (q : Rˣ) (A : Matrix m m R⸨X⸩) (B : Matrix n n R⸨X⸩)
    (C : Matrix l l R⸨X⸩) (G : Matrix m n R⸨X⸩) (H : Matrix n l R⸨X⸩) :
    gaugeDifference q A C (G * H) =
      gaugeDifference q A B G * H.map (rescale q) + G * gaugeDifference q B C H := by
  simp only [gaugeDifference_apply, Matrix.map_mul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.mul_assoc, sub_add_sub_cancel]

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
theorem inverse_mem_gaugeSolutions (hg : G ∈ gaugeSolutions q A B N)
    (hh : H ∈ (lattice R R 0).matrix) (gh : G * H = 1) (hg' : H * G = 1) :
    H ∈ gaugeSolutions q B A N := by
  rw [mem_gaugeSolutions_iff] at hg ⊢
  refine ⟨hh, ?_⟩
  have he : gaugeDifference q B A H = -(H * gaugeDifference q A B G * H.map (rescale q)) := by
    rw [gaugeDifference_apply, gaugeDifference_apply, Matrix.mul_sub, Matrix.sub_mul,
      ← Matrix.mul_assoc H G, hg', Matrix.one_mul, Matrix.mul_assoc H (A * _),
      Matrix.mul_assoc A, ← Matrix.map_mul, gh, Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.mul_one, neg_sub]
  rw [he]
  apply Submodule.neg_mem
  simpa only [zero_add, add_zero] using mul_mem_matrix_lattice
    (mul_mem_matrix_lattice hh hg.2) ((map_rescale_mem_matrix_lattice_iff q H).mpr hh)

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
    exact fun _ hy ↦ mul_mem_gaugeSolutions (inverse_mem_gaugeSolutions hg hh gh hg') hy
  · apply map_le_iff_le_comap.mpr
    intro Y hy
    change G * Y ∈ (lattice R R D).matrix
    simpa only [zero_add] using mul_mem_matrix_lattice ((mem_gaugeSolutions_iff q G).mp hg).1 hy
  · rw [map_equiv_eq_comap_symm]
    intro Y hy
    change H * Y ∈ (lattice R R D).matrix
    simpa only [zero_add] using mul_mem_matrix_lattice hh hy

theorem gaugeJetEquiv_mk (D : ℤ)
    (hg : G ∈ gaugeSolutions q A B N) (hh : H ∈ (lattice R R 0).matrix)
    (gh : G * H = 1) (hg' : H * G = 1) (X : gaugeSolutions q B C N) :
    gaugeJetEquiv C D hg hh gh hg' (Submodule.Quotient.mk X) =
      Submodule.Quotient.mk (⟨G * X.val, mul_mem_gaugeSolutions hg X.property⟩ :
        gaugeSolutions q A C N) := by
  unfold gaugeJetEquiv
  rw [Subquotient.congr_mk]
  rfl

omit [DecidableEq m] in
/-- After changing frame by G, the multiplicative error has lost only
the pole bound of the original source matrix U. -/
theorem gauge_error_mem (hg : G ∈ gaugeSolutions q A B N)
    (hh : H ∈ (lattice R R 0).matrix) (hg' : H * G = 1)
    {U : Matrix n n R⸨X⸩} (hu : U ∈ (lattice R R (-M)).matrix) (bu : B * U = 1) :
    H * A * G.map (rescale q) * U - 1 ∈ (lattice R R (N - M)).matrix := by
  have he := mul_mem_matrix_lattice
    (mul_mem_matrix_lattice hh ((mem_gaugeSolutions_iff q G).mp hg).2) hu
  rw [zero_add, ← sub_eq_add_neg, gaugeDifference_apply, Matrix.mul_sub, Matrix.sub_mul,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc H G, hg', Matrix.one_mul, bu] at he
  exact he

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

theorem gaugeJetMap_mk (X : (lattice R R 0).matrix (m := m) (n := n)) :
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
  exact Subquotient.kerMapEquiv ..

theorem gaugeJetKerEquiv_mk (X : gaugeSolutions q A B N) :
    (gaugeJetKerEquiv q N ha hb (Submodule.Quotient.mk X)).val =
      Submodule.Quotient.mk (⟨X.val, X.property.1⟩ :
        (lattice R R 0).matrix (m := m) (n := n)) := by
  unfold gaugeJetKerEquiv gaugeJetMap gaugeSolutions at *
  simp only [id_eq, Subquotient.kerMapEquiv_mk]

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

end TauCeti.LaurentSeries
