/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Index
public import TauCeti.Algebra.Module.LinearMap.Pullback
import TauCeti.LinearAlgebra.Pi.Map

/-!
# Gluing along a common module

The degree-zero sections of a family of maps into a common target consist
of a value in the intersection of their images and a lift in each module.
Projection to the common value exhibits the ambiguity of these lifts as
the product of the kernels.
-/

public section

open Function Module Submodule

namespace LinearMap

section

variable {ι R W : Type*} [Semiring R] [AddCommGroup W] [Module R W]
    {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    (p : ∀ i, M i →ₗ[R] W)

local notation "Δ" => (LinearMap.const : W →ₗ[R] (ι → W))

/-- The difference between the common value and the restrictions of the local values. -/
def gluingDifference : W × (∀ i, M i) →ₗ[R] (ι → W) :=
  Δ ∘ₗ fst R W _ - piMap p ∘ₗ snd R W _

@[simp] theorem gluingDifference_apply (x : W × (∀ i, M i)) (i : ι) :
    gluingDifference p x i = x.1 - p i (x.2 i) := by
  rfl

/-- The gluing difference as a coproduct with the negative of the local maps. -/
theorem gluingDifference_eq_coprod : gluingDifference p = (Δ).coprod (-(piMap p)) := by
  apply LinearMap.ext
  intro x
  funext i
  exact sub_eq_add_neg _ _

/-- A morphism of gluing data induces a commutative square of gluing differences. -/
theorem gluingDifference_comp_prodMap
    {ι R W V : Type*} [Semiring R] [AddCommGroup W] [Module R W] [AddCommGroup V] [Module R V]
    {M N : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
    {p : ∀ i, M i →ₗ[R] V} {q : ∀ i, N i →ₗ[R] W}
    {f : V →ₗ[R] W} {m : ∀ i, M i →ₗ[R] N i}
    (hc : ∀ i, f ∘ₗ p i = q i ∘ₗ m i) :
    gluingDifference q ∘ₗ f.prodMap (piMap m) =
      piMap (fun _ : ι ↦ f) ∘ₗ gluingDifference p := by
  apply LinearMap.ext
  intro x
  funext i
  simp only [coe_comp, Function.comp_apply, prodMap_apply, coe_piMap, gluingDifference_apply,
    Pi.map_apply, map_sub, sub_right_inj]
  exact LinearMap.congr_fun (hc i).symm _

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

/-- A tuple of local kernels defines a section with common value zero. -/
def gluingKerInclusion : (∀ i, ker (p i)) →ₗ[R] ker (gluingDifference p) :=
  ((0 : (∀ i, ker (p i)) →ₗ[R] W).prod
    (piMap fun i ↦ (ker (p i)).subtype)).codRestrict _ fun x ↦
      (mem_ker_gluingDifference p).mpr fun i ↦ (mem_ker.mp (x i).property).symm

@[simp] theorem coe_gluingKerInclusion (x : ∀ i, ker (p i)) :
    (gluingKerInclusion p x).val = (0, fun i ↦ (x i).val) := by rfl

theorem injective_gluingKerInclusion : Injective (gluingKerInclusion p) := by
  apply Injective.of_comp (f := fun z : ker (gluingDifference p) ↦ z.val.2)
  exact Injective.piMap fun i ↦ (ker (p i)).injective_subtype

/-- Each local kernel is a quotient of the submodule of sections with common value zero. -/
theorem isNoetherian_ker_of_gluingDifference
    [IsNoetherian R (ker (gluingDifference p))] (i : ι) :
    IsNoetherian R (ker (p i)) := by
  have := isNoetherian_of_injective (gluingKerInclusion p) (injective_gluingKerInclusion p)
  let pr : (∀ j, ker (p j)) →ₗ[R] ker (p i) := proj i
  exact isNoetherian_of_surjective pr (range_eq_top.mpr (Function.surjective_eval i))

/-- Surjective restrictions make the common module a quotient of global sections. -/
theorem finite_of_surjective_of_gluingDifference [hg : Module.Finite R (ker (gluingDifference p))]
    (hp : ∀ i, Surjective (p i)) : Module.Finite R W := by
  rw [ker_gluingDifference] at hg
  exact Module.Finite.of_surjective _
    (surjective_pullbackFst_of_surjective (f := Δ) (g := piMap p)
      (Function.Surjective.piMap hp))

end

variable {ι R W : Type*} [Ring R] [AddCommGroup W] [Module R W]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (p : ∀ i, M i →ₗ[R] W)

/-- Noetherian global sections and a Noetherian image of one restriction
suffice for the corresponding local module to be Noetherian. -/
theorem isNoetherian_of_gluingDifference [IsNoetherian R (ker (gluingDifference p))]
    (i : ι) [IsNoetherian R (range (p i))] : IsNoetherian R (M i) := by
  have := isNoetherian_ker_of_gluingDifference p i
  exact isNoetherian_of_range_eq_ker (ker (p i)).subtype (p i).rangeRestrict
    (by rw [range_subtype, ker_rangeRestrict])

variable {K : Type*} [DivisionRing K] [Module K W] [∀ i, Module K (M i)]
    (q : ∀ i, M i →ₗ[K] W)

/-- If the common module vanishes, the Euler characteristic is the sum of
the dimensions of the local modules. -/
theorem index_gluingDifference_of_subsingleton [Fintype ι] [Subsingleton W]
    [Module.Finite K (ker (gluingDifference q))] :
    (gluingDifference q).index = ∑ i, (finrank K (M i) : ℤ) := by
  have : ∀ i, IsNoetherian K (M i) := fun i ↦ isNoetherian_of_gluingDifference q i
  rw [index_eq_of_finiteDimensional, finrank_prod, finrank_pi_fintype]
  simp [finrank_zero_of_subsingleton]

/-- For vanishing common module, zero Euler characteristic forces all local
modules to vanish, including for an empty family. -/
theorem index_gluingDifference_eq_zero_iff_of_subsingleton [Subsingleton W]
    [Module.Finite K (ker (gluingDifference q))] :
    (gluingDifference q).index = 0 ↔ ∀ i, Subsingleton (M i) := by
  have hs : Surjective (gluingDifference q) := fun y ↦ ⟨0, Subsingleton.elim _ y⟩
  rw [index_of_surjective hs, Nat.cast_eq_zero, finrank_zero_iff,
    ker_eq_top.mpr (Subsingleton.elim (gluingDifference q) 0)]
  rw [Submodule.topEquiv.toEquiv.subsingleton_congr]
  exact ⟨fun _ i ↦ ((surjective_eval (β := M) i).comp (Prod.snd_surjective (α := W))).subsingleton,
    fun _ ↦ inferInstance⟩

end LinearMap
