/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Prod.Graph
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.LinearAlgebra.Prod.Graph
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.LinearAlgebra.TensorProduct.Prod

/-!
# Scalar extension of intersections of graphs

First projection retracts each graph inclusion. Scalar extension preserves this left
inverse, so the inclusions remain injective even over semirings. For modules over
rings the graphs also have the common complement given by the second factor.
The intersection changes by the same obstruction as the equalizer of the two maps.
-/

public section

open LinearMap

open scoped TensorProduct

section

variable {R M N : Type*} (A : Type*) [CommSemiring R] [Semiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

private theorem prodRight_comp_baseChange_graphMap (f : M →ₗ[R] N) :
    (TensorProduct.prodRight R A A M N).toLinearMap ∘ₗ ((LinearMap.id.prod f).baseChange A) =
      LinearMap.id.prod (f.baseChange A) := by
  apply LinearMap.ext
  intro x
  simp [baseChange_eq_lTensor, TensorProduct.prodRight_lTensor_prod]

/-- Under the tensor-product comparison for products, the extended graph
is the graph of the extended map. -/
theorem LinearMap.map_prodRight_baseChange_graph (f : M →ₗ[R] N) :
    (f.graph.baseChange A).map (TensorProduct.prodRight R A A M N).toLinearMap =
      (f.baseChange A).graph := by
  rw [graph_eq_range_prod, ← range_baseChange, ← range_comp,
    prodRight_comp_baseChange_graphMap, graph_eq_range_prod]

/-- A graph has the same rank as the source after any change of scalars. -/
theorem LinearMap.finrank_baseChange_graph (f : M →ₗ[R] N) :
    Module.finrank A (f.graph.baseChange A) = Module.finrank A (A ⊗[R] M) := by
  rw [← LinearEquiv.finrank_map_eq (TensorProduct.prodRight R A A M N),
    map_prodRight_baseChange_graph, finrank_graph]

/-- Equality of the extended graphs detects equality of the extended maps,
without a flatness assumption. -/
theorem LinearMap.baseChange_graph_eq_iff {f g : M →ₗ[R] N} :
    f.graph.baseChange A = g.graph.baseChange A ↔ f.baseChange A = g.baseChange A := by
  rw [← (Submodule.map_injective_of_injective
    (TensorProduct.prodRight R A A M N).injective).eq_iff,
    map_prodRight_baseChange_graph, map_prodRight_baseChange_graph]
  refine ⟨fun h ↦ ?_, fun h ↦ congrArg LinearMap.graph h⟩
  apply LinearMap.ext
  intro x
  exact ((g.baseChange A).mem_graph_iff (x, f.baseChange A x)).mp
    (h ▸ ((f.baseChange A).mem_graph_iff _).mpr rfl)

/-- Lines with slopes that agree after scalar extension have the same image. -/
theorem Submodule.baseChange_line_eq {s t : R} (h : algebraMap R A s = algebraMap R A t) :
    (R ∙ ((1 : R), s)).baseChange A = (R ∙ ((1 : R), t)).baseChange A := by
  rw [← graph_toSpanSingleton, ← graph_toSpanSingleton, baseChange_graph_eq_iff]
  ext
  apply (TensorProduct.AlgebraTensorModule.rid R A A).injective
  simpa [Algebra.smul_def] using h

end

namespace LinearMap

variable {R M N : Type*} (A : Type*) [CommSemiring R] [Semiring A] [Algebra R A]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- Recomputing the intersection after extension uses the equalizer over the
new semiring, even if the scalar extension fails to preserve the old equalizer. -/
theorem baseChange_graph_inf_baseChange_graph (f g : M →ₗ[R] N) :
    f.graph.baseChange A ⊓ g.graph.baseChange A =
      (eqLocus (f.baseChange A) (g.baseChange A)).map ((LinearMap.id.prod f).baseChange A) := by
  let e := TensorProduct.prodRight R A A M N
  apply Submodule.map_injective_of_injective e.injective
  rw [Submodule.map_inf _ e.injective, map_prodRight_baseChange_graph,
    map_prodRight_baseChange_graph, graph_inf_graph, ← Submodule.map_comp,
    prodRight_comp_baseChange_graphMap]

/-- Scalar extension commutes with the intersection of two graphs exactly
when it preserves the equalizer as a submodule. -/
theorem baseChange_inf_graph_iff (f g : M →ₗ[R] N) :
    (f.graph ⊓ g.graph).baseChange A = f.graph.baseChange A ⊓ g.graph.baseChange A ↔
      (eqLocus f g).baseChange A = eqLocus (f.baseChange A) (g.baseChange A) := by
  rw [baseChange_graph_inf_baseChange_graph, graph_inf_graph, Submodule.baseChange_map]
  apply (Submodule.map_injective_of_injective _).eq_iff
  exact (baseChange_leftInverse (LinearMap.fst_comp_prod LinearMap.id f)).injective

end LinearMap
