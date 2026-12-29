/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Index

/-!
# Gluing along a common module

The degree-zero sections of a family of maps into a common target consist
of a value in the intersection of their images and a lift at every vertex.
Projection to the common value exhibits the ambiguity of these lifts as
the product of the kernels.
-/

public section

open Function Module Submodule

namespace LinearMap

variable {ι R W : Type*} [Ring R] [AddCommGroup W] [Module R W]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (p : ∀ i, M i →ₗ[R] W)

/-- The difference between the common value and the restrictions of the local values. -/
def gluingDifference : W × (∀ i, M i) →ₗ[R] (ι → W) :=
  (LinearMap.pi fun _ ↦ LinearMap.id).coprod (-LinearMap.piMap p)

@[simp] theorem gluingDifference_apply (x : W × (∀ i, M i)) (i : ι) :
    gluingDifference p x i = x.1 - p i (x.2 i) := by
  simp [gluingDifference, sub_eq_add_neg]

/-- A tuple represents a global section exactly when the restrictions agree with
the specified common value. -/
@[simp↓] theorem mem_ker_gluingDifference {x : W × (∀ i, M i)} :
    x ∈ ker (gluingDifference p) ↔ ∀ i, x.1 = p i (x.2 i) := by
  simp [mem_ker, funext_iff, sub_eq_zero]

/-- The possible common values are exactly the intersection of the images. -/
theorem range_fst_ker_gluingDifference :
    range ((fst R W _).domRestrict (ker (gluingDifference p))) = ⨅ i, range (p i) := by
  ext w
  rw [mem_iInf]
  constructor
  · rintro ⟨⟨⟨w, x⟩, hx⟩, rfl⟩ i
    exact ⟨x i, ((mem_ker_gluingDifference p).mp hx i).symm⟩
  · intro h
    choose x hx using show ∀ i, ∃ y, p i y = w from h
    exact ⟨⟨(w, x), (mem_ker_gluingDifference p).mpr fun i ↦ (hx i).symm⟩, rfl⟩

/-- Each local kernel embeds into the space of global sections by extension by zero. -/
theorem finite_ker_of_gluingDifference [IsNoetherian R (ker (gluingDifference p))] (i : ι) :
    Module.Finite R (ker (p i)) := by
  classical
  let f := (inr R W _ ∘ₗ single R M i).domRestrict (ker (p i))
  have hf (x : ker (p i)) : f x ∈ ker (gluingDifference p) := by
    rw [mem_ker_gluingDifference]
    intro j
    by_cases h : j = i
    · subst j
      simp [f, mem_ker.mp x.property]
    · simp [f, Pi.single_eq_of_ne h]
  apply Module.Finite.of_injective (f.codRestrict _ hf)
  apply (LinearMap.injective_codRestrict_iff hf).2
  exact LinearMap.inr_injective.comp ((Pi.single_injective i).comp (ker (p i)).injective_subtype)

/-- Surjective restrictions make the common module a quotient of global sections. -/
theorem finite_of_surjective_of_gluingDifference [Module.Finite R (ker (gluingDifference p))]
    (hp : ∀ i, Surjective (p i)) : Module.Finite R W := by
  apply Module.Finite.of_surjective ((fst R W _).domRestrict (ker (gluingDifference p)))
  rw [← range_eq_top, range_fst_ker_gluingDifference]
  simp [fun i ↦ range_eq_top.mpr (hp i)]

/-- With Noetherian common module and Noetherian global sections, each local
module is finite, by the exact sequence of its restriction map. -/
theorem finite_vertex_of_gluingDifference [IsNoetherian R W]
    [IsNoetherian R (ker (gluingDifference p))] (i : ι) : Module.Finite R (M i) := by
  have : Module.Finite R (ker (p i).rangeRestrict) := by
    rw [ker_rangeRestrict]
    exact finite_ker_of_gluingDifference p i
  exact Module.Finite.of_exact (exact_subtype_ker_map (p i).rangeRestrict)
    (p i).surjective_rangeRestrict

variable {K : Type*} [DivisionRing K] [Module K W] [∀ i, Module K (M i)]
    (q : ∀ i, M i →ₗ[K] W)

/-- If the common module vanishes, the Euler characteristic is the sum of
the vertex dimensions. -/
theorem index_gluingDifference_of_subsingleton [Fintype ι] [Subsingleton W]
    [Module.Finite K (ker (gluingDifference q))] :
    (gluingDifference q).index = ∑ i, (finrank K (M i) : ℤ) := by
  have : ∀ i, Module.Finite K (M i) := finite_vertex_of_gluingDifference q
  rw [index_eq_of_finiteDimensional, finrank_prod, finrank_pi_fintype]
  simp [finrank_zero_of_subsingleton]

/-- For vanishing common module, zero Euler characteristic forces all local
modules to vanish, including when there are no vertices. -/
theorem index_gluingDifference_eq_zero_iff [Subsingleton W]
    [Module.Finite K (ker (gluingDifference q))] :
    (gluingDifference q).index = 0 ↔ ∀ i, Subsingleton (M i) := by
  have hs : Surjective (gluingDifference q) := fun y ↦ ⟨0, Subsingleton.elim _ y⟩
  rw [index_of_surjective hs, Nat.cast_eq_zero, finrank_zero_iff,
    ker_eq_top.mpr (Subsingleton.elim (gluingDifference q) 0)]
  rw [Submodule.topEquiv.toEquiv.subsingleton_congr]
  exact ⟨fun _ i ↦ ((surjective_eval (β := M) i).comp (Prod.snd_surjective (α := W))).subsingleton,
    fun _ ↦ inferInstance⟩

end LinearMap
