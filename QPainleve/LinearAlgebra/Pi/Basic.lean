/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Pi
import QPainleve.Algebra.Module.Submodule.Directed.Basic
import QPainleve.Data.Set.Function
import TauCeti.LinearAlgebra.Span.Basic
import TauCeti.LinearAlgebra.Submodule.Pi.Coordinate

/-!
# Products of modules, coordinatewise equivalences and increasing unions
-/

public section

namespace LinearEquiv

variable {I R : Type*} [Semiring R] {V W : I → Type*}
  [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)]
  [∀ i, AddCommMonoid (W i)] [∀ i, Module R (W i)]

/-- Coordinatewise equivalences preserve and reflect vanishing on the prescribed
set of indices. This includes the tails corresponding to regular lattices and their shifts. -/
theorem bijOn_piCongrRight_zero (e : ∀ i, V i ≃ₗ[R] W i) (s : Set I) :
    Set.BijOn (LinearEquiv.piCongrRight e) {x | ∀ i ∈ s, x i = 0} {y | ∀ i ∈ s, y i = 0} := by
  apply Equiv.bijOn_piCongrRight (fun i ↦ (e i).toEquiv) s (fun _ ↦ {0}) (fun _ ↦ {0})
  intro i _
  exact (e i).toEquiv.bijOn fun x ↦ by simp

end LinearEquiv

namespace Submodule

/-- Equality of product submodules is detected on the constrained coordinates. -/
@[simp] theorem pi_eq_pi_iff {ι R : Type*} [Semiring R] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    {I : Set ι} {P Q : ∀ i, Submodule R (M i)} :
    pi I P = pi I Q ↔ ∀ i ∈ I, P i = Q i := by
  classical
  refine ⟨fun h i hi ↦ ?_, fun h ↦ ?_⟩
  · rw [← comap_single_pi P hi, h, comap_single_pi Q hi]
  · ext x
    simp only [mem_pi]
    exact forall_congr' fun i ↦ forall_congr' fun hi ↦ by rw [h i hi]

/-- A product constraint pulls back to the intersection of its coordinate tests. -/
theorem comap_pi_eq_iInf {ι R W : Type*} [Semiring R] [AddCommMonoid W] [Module R W]
    {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    (f : W →ₗ[R] ∀ i, M i) (P : ∀ i, Submodule R (M i)) :
    (Submodule.pi Set.univ P).comap f = ⨅ i, (P i).comap ((LinearMap.proj i).comp f) := by
  rw [← Submodule.iInf_comap_proj, Submodule.comap_iInf]
  rfl

/-- Finite products commute with increasing unions of submodules, including
the empty product. -/
theorem iSup_pi_of_monotone {ι R : Type*} [Finite ι] [Semiring R]
    {J : Type*} [Preorder J] [IsDirectedOrder J] [Nonempty J]
    {V : ι → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)]
    (G : ∀ i, J → Submodule R (V i)) (hm : ∀ i, Monotone (G i)) :
    (⨆ j, Submodule.pi Set.univ fun i ↦ G i j) =
      Submodule.pi Set.univ fun i ↦ ⨆ j, G i j := by
  simp only [← iInf_comap_proj, comap_iSup_of_directed _ (hm _).directed_le]
  exact iSup_iInf_eq_iInf_iSup_of_monotone
    (P := fun j i ↦ (G i j).comap (LinearMap.proj i)) fun _ _ h i ↦ comap_mono (hm i h)

/-- If the combined map into a product spans the product over any scalar
semiring, every coordinate map spans its factor. -/
theorem span_range_of_span_range_pi {ι R S W : Type*} [Semiring R] [Semiring S]
    [AddCommMonoid W] [Module R W] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] [∀ i, Module S (M i)]
    {f : ∀ i, W →ₗ[R] M i} (h : span S (Set.range (LinearMap.pi f)) = ⊤) (i : ι) :
    span S (Set.range (f i)) = ⊤ := by
  classical
  have hs := span_image_eq_top_of_surjective h (LinearMap.proj_surjective (R := S) i)
  rwa [← Set.range_comp] at hs

end Submodule
