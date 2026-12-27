/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Prod.Graph
public import TauCeti.LinearAlgebra.TensorProduct.Kernel
import Mathlib.RingTheory.Flat.EquationalCriterion
import TauCeti.LinearAlgebra.TensorProduct.Range
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Scalar extension of intersections of graphs

Two graphs in a product have a common complement, so both inclusions
remain injective under every scalar extension. Their intersection changes
by the same obstruction as the kernel of the difference of the two maps.
-/

public section

open LinearMap

namespace LinearMap

variable {R : Type*} [CommSemiring R] {M : Type*} [AddCommMonoid M] [Module R M]

/-- A graph with source the scalar ring is a line with a normalized generator. -/
theorem graph_eq_span_one (f : R →ₗ[R] M) : f.graph = R ∙ ((1 : R), f 1) := by
  ext ⟨x, y⟩
  rw [mem_graph_iff, Submodule.mem_span_singleton]
  constructor
  · intro h
    exact ⟨x, Prod.ext (mul_one x) (by simpa [← map_smul] using h.symm)⟩
  · rintro ⟨a, h⟩
    rw [← h]
    simp [← map_smul]

end LinearMap

namespace LinearMap

variable {R M N : Type*} (A : Type*) [CommRing R] [Ring A] [Algebra R A]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- The intersection is the graph restricted to the kernel of the difference. -/
theorem graph_inf_graph (f g : M →ₗ[R] N) :
    f.graph ⊓ g.graph = (ker (f - g)).map (LinearMap.id.prod f) := by
  ext ⟨x, y⟩
  simp only [Submodule.mem_inf, mem_graph_iff, Submodule.mem_map, mem_ker, LinearMap.sub_apply,
    sub_eq_zero, LinearMap.prod_apply]
  exact ⟨fun h ↦ ⟨x, h.1.symm.trans h.2, Prod.ext rfl h.1.symm⟩, by
    rintro ⟨z, hz, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨rfl, hz⟩⟩

private theorem fst_baseChange_prod_id (f : M →ₗ[R] N) :
    (fst R M N).baseChange A ∘ₗ (LinearMap.id.prod f).baseChange A = LinearMap.id := by
  rw [← baseChange_comp, LinearMap.fst_comp_prod, baseChange_id]

/-- Recomputing the intersection after extension uses the kernel over the
new ring, even if the scalar extension fails to preserve the old kernel. -/
theorem baseChange_graph_inf_baseChange_graph (f g : M →ₗ[R] N) :
    f.graph.baseChange A ⊓ g.graph.baseChange A =
      (ker ((f - g).baseChange A)).map ((LinearMap.id.prod f).baseChange A) := by
  rw [graph_eq_range_prod, graph_eq_range_prod, ← range_baseChange, ← range_baseChange]
  ext z
  have he (x) : (LinearMap.id.prod f).baseChange A x = (LinearMap.id.prod g).baseChange A x ↔
      x ∈ ker ((f - g).baseChange A) := by
    rw [mem_ker, baseChange_sub, LinearMap.sub_apply, sub_eq_zero]
    constructor
    · intro h
      have hh := congrArg ((snd R M N).baseChange A) h
      rwa [← comp_apply, ← comp_apply, ← baseChange_comp, ← baseChange_comp,
        LinearMap.snd_comp_prod, LinearMap.snd_comp_prod] at hh
    · intro h
      have he : LinearMap.id.prod f - LinearMap.id.prod g =
          inr R M N ∘ₗ (f - g) := by ext <;> simp
      rw [← sub_eq_zero, ← LinearMap.sub_apply, ← baseChange_sub, he, baseChange_comp, comp_apply,
        baseChange_sub, LinearMap.sub_apply, h, sub_self, map_zero]
  constructor
  · rintro ⟨⟨x, rfl⟩, y, hy⟩
    have hh := congrArg ((fst R M N).baseChange A) hy
    rw [← comp_apply, ← comp_apply, fst_baseChange_prod_id, fst_baseChange_prod_id,
      LinearMap.id_apply, LinearMap.id_apply] at hh
    subst y
    exact ⟨x, (he x).mp hy.symm, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, rfl⟩, x, ((he x).mpr hx).symm⟩

/-- Scalar extension commutes with the intersection of two graphs exactly
when it preserves the kernel of their difference as a submodule. -/
theorem baseChange_inf_graph_iff (f g : M →ₗ[R] N) :
    (f.graph ⊓ g.graph).baseChange A = f.graph.baseChange A ⊓ g.graph.baseChange A ↔
      (ker (f - g)).baseChange A = ker ((f - g).baseChange A) := by
  rw [baseChange_graph_inf_baseChange_graph, graph_inf_graph, Submodule.baseChange_map]
  apply (Submodule.map_injective_of_injective _).eq_iff
  exact Function.LeftInverse.injective (g := (fst R M N).baseChange A) fun x ↦
    DFunLike.congr_fun (fst_baseChange_prod_id A f) x

end LinearMap

namespace Module.Flat

variable (R A : Type*) [CommRing R] [Ring A] [Algebra R A]

/-- It suffices to test kernels of single rows of all finite lengths for
flatness of an algebra. Present a finitely generated ideal by such a row. -/
theorem iff_baseChange_ker_row :
    Flat R A ↔ ∀ (n : ℕ) (f : (Fin n → R) →ₗ[R] R),
      (ker f).baseChange A = ker (f.baseChange A) := by
  constructor
  · intro h n f
    exact (ker_baseChange_of_flat A f).symm
  · intro h
    apply iff_lTensor_injective.mpr
    intro I hI
    let _ : Module.Finite R I := Module.Finite.iff_fg.mpr hI
    obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' R I
    rw [← baseChange_eq_lTensor, ← ker_eq_bot, eq_bot_iff]
    intro x hx
    obtain ⟨y, rfl⟩ := baseChange_surjective A hp x
    have hh := h n (I.subtype ∘ₗ p)
    rw [ker_comp, Submodule.ker_subtype, Submodule.comap_bot, ← ker_baseChange_of_surjective A p hp,
      baseChange_comp] at hh
    exact mem_ker.mp (hh.ge hx)

/-- Flatness can be tested on pairs of split submodules of finite free modules,
even when both are graphs with a common complement and one is horizontal. -/
theorem iff_baseChange_inf_graph :
    Flat R A ↔ ∀ (n : ℕ) (f : (Fin n → R) →ₗ[R] R),
      (f.graph ⊓ (0 : (Fin n → R) →ₗ[R] R).graph).baseChange A =
        f.graph.baseChange A ⊓ (0 : (Fin n → R) →ₗ[R] R).graph.baseChange A := by
  simp only [baseChange_inf_graph_iff, sub_zero, iff_baseChange_ker_row]

end Module.Flat

namespace LinearMap

/-- Scalar extension leaves a graph inclusion injective, since it is split. -/
theorem injective_baseChange_graph_subtype {R M N : Type*} (A : Type*) [CommRing R]
    [Semiring A] [Algebra R A] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) : Function.Injective (f.graph.subtype.baseChange A) :=
  f.graph.baseChange_subtype_injective_of_isComplemented ⟨_, f.isCompl_graph_ker_fst⟩

/-- Over any division ring of specialization the graph of a map on a rank-one
free module is still a line. Its normalized generator has nonzero first coordinate. -/
theorem finrank_baseChange_graph_one {R M : Type*} (K : Type*) [CommSemiring R]
    [DivisionRing K] [Algebra R K] [AddCommMonoid M] [Module R M] (f : R →ₗ[R] M) :
    Module.finrank K (f.graph.baseChange K) = 1 := by
  rw [graph_eq_span_one, Submodule.baseChange_span, Set.image_singleton]
  apply finrank_span_singleton
  intro h
  have he := congrArg ((TensorProduct.AlgebraTensorModule.rid R K K).toLinearMap ∘ₗ
    (fst R R M).baseChange K) h
  simp at he

end LinearMap
