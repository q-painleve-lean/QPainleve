/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.TensorProduct.Graph
public import Mathlib.RingTheory.Flat.Tensor

/-! # Flatness via the kernels of single rows and the intersections of graphs -/

public section

open LinearMap

namespace Module.Flat

variable (R A : Type*) [CommRing R] [Ring A] [Algebra R A]

/-- Flatness is detected by exactness at the source of every single row. -/
theorem iff_exact_lTensor_ker_row (M : Type*) [AddCommGroup M] [Module R M] :
    Flat R M ↔ ∀ (n : ℕ) (f : (Fin n → R) →ₗ[R] R),
      Function.Exact ((ker f).subtype.lTensor M) (f.lTensor M) := by
  constructor
  · intro h n f
    exact Module.Flat.lTensor_exact M (exact_subtype_ker_map f)
  · intro h
    apply iff_lTensor_injective.mpr
    intro I hI
    let _ : Module.Finite R I := Module.Finite.iff_fg.mpr hI
    obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' R I
    rw [← ker_eq_bot, eq_bot_iff]
    intro x hx
    obtain ⟨y, rfl⟩ := lTensor_surjective M hp x
    have hh := h n (I.subtype ∘ₗ p)
    rw [ker_comp, Submodule.ker_subtype, Submodule.comap_bot, lTensor_comp] at hh
    exact ((_root_.lTensor_exact M (exact_subtype_ker_map p) hp y).mpr ((hh y).mp hx))

/-- It suffices to test kernels of single rows of all finite lengths for
flatness of an algebra. Present a finitely generated ideal by such a row. -/
theorem iff_baseChange_ker_row :
    Flat R A ↔ ∀ (n : ℕ) (f : (Fin n → R) →ₗ[R] R),
      (ker f).baseChange A = ker (f.baseChange A) := by
  rw [iff_exact_lTensor_ker_row]
  refine forall_congr' fun n ↦ forall_congr' fun f ↦ ?_
  rw [← Submodule.range_subtype (ker f), ← range_baseChange, Submodule.range_subtype]
  simp only [LinearMap.exact_iff, SetLike.ext_iff, LinearMap.mem_ker, LinearMap.mem_range,
    baseChange_eq_lTensor]
  exact forall_congr' fun _ ↦ Iff.comm

/-- Flatness can be tested on pairs of split submodules of finite free modules,
even when both are graphs with a common complement and one is horizontal. -/
theorem iff_baseChange_inf_graph :
    Flat R A ↔ ∀ (n : ℕ) (f : (Fin n → R) →ₗ[R] R),
      (f.graph ⊓ (0 : (Fin n → R) →ₗ[R] R).graph).baseChange A =
        f.graph.baseChange A ⊓ (0 : (Fin n → R) →ₗ[R] R).graph.baseChange A := by
  simp only [baseChange_inf_graph_iff, eqLocus_eq_ker_sub, ← baseChange_sub, sub_zero,
    iff_baseChange_ker_row]

end Module.Flat
