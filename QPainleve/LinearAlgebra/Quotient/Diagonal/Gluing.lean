/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Index
public import TauCeti.Algebra.Module.LinearMap.Pullback
import TauCeti.Algebra.Module.Submodule.Finite
import TauCeti.LinearAlgebra.Pi.Map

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

local notation "Δ" => (LinearMap.pi fun _ : ι ↦ LinearMap.id : W →ₗ[R] (ι → W))

/-- The difference between the common value and the restrictions of the local values. -/
def gluingDifference : W × (∀ i, M i) →ₗ[R] (ι → W) :=
  Δ ∘ₗ fst R W _ - piMap p ∘ₗ snd R W _

@[simp] theorem gluingDifference_apply (x : W × (∀ i, M i)) (i : ι) :
    gluingDifference p x i = x.1 - p i (x.2 i) := by
  rfl

/-- Global sections form the pullback of the diagonal and the coordinatewise restriction. -/
theorem ker_gluingDifference :
    ker (gluingDifference p) = (Δ).pullback (piMap p) :=
  (pullback_eq_ker_sub _ _).symm

/-- A tuple represents a global section exactly when the restrictions agree with
the specified common value. -/
@[simp↓] theorem mem_ker_gluingDifference {x : W × (∀ i, M i)} :
    x ∈ ker (gluingDifference p) ↔ ∀ i, x.1 = p i (x.2 i) := by
  rw [ker_gluingDifference, mem_pullback_iff, funext_iff]
  rfl

/-- The possible common values are exactly the intersection of the images. -/
theorem range_fst_ker_gluingDifference :
    range ((fst R W _).domRestrict (ker (gluingDifference p))) = ⨅ i, range (p i) := by
  rw [ker_gluingDifference]
  ext w
  have hw : w ∈ ⨅ i, range (p i) ↔ Δ w ∈ range (piMap p) := by
    rw [range_piMap]
    simp [Submodule.mem_pi]
  rw [hw]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.val.2, (mem_pullback_iff.mp x.property).symm⟩
  · rintro ⟨x, hx⟩
    exact ⟨⟨(w, x), mem_pullback_iff.mpr hx.symm⟩, rfl⟩

/-- Each local kernel embeds into the space of global sections by extension by zero. -/
theorem finite_ker_of_gluingDifference [hg : IsNoetherian R (ker (gluingDifference p))] (i : ι) :
    Module.Finite R (ker (p i)) := by
  classical
  rw [ker_gluingDifference] at hg
  let b := single R M i ∘ₗ (ker (p i)).subtype
  have hb : Δ ∘ₗ (0 : ker (p i) →ₗ[R] W) = piMap p ∘ₗ b := by
    ext x j
    simpa [b, mem_ker.mp x.property] using (LinearMap.apply_single p i j x.val).symm
  apply Module.Finite.of_injective ((Δ).pullbackLift (piMap p) 0 b hb)
  rw [← ker_eq_bot, ker_pullbackLift, ker_zero, top_inf_eq, ker_eq_bot]
  exact (Pi.single_injective i).comp (ker (p i)).injective_subtype

/-- Surjective restrictions make the common module a quotient of global sections. -/
theorem finite_of_surjective_of_gluingDifference [hg : Module.Finite R (ker (gluingDifference p))]
    (hp : ∀ i, Surjective (p i)) : Module.Finite R W := by
  rw [ker_gluingDifference] at hg
  exact Module.Finite.of_surjective _
    (surjective_pullbackFst_of_surjective (f := Δ) (g := piMap p)
      (Function.Surjective.piMap hp))

/-- With Noetherian common module and Noetherian global sections, each local
module is finite, by the exact sequence of its restriction map. -/
theorem finite_vertex_of_gluingDifference [IsNoetherian R W]
    [IsNoetherian R (ker (gluingDifference p))] (i : ι) : Module.Finite R (M i) :=
  Module.Finite.of_fg_range_of_fg_ker (p i) (isNoetherian_def.mp inferInstance _)
    (Module.Finite.iff_fg.mp (finite_ker_of_gluingDifference p i))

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
