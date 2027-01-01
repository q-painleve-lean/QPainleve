/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Joint
public import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Tensor
import QPainleve.LinearAlgebra.TensorProduct.Intersection.Finite

/-! # Base change of simultaneous cyclic flag bounds -/

public noncomputable section

open scoped PowerSeries LaurentSeries Pointwise TensorProduct
open TauCeti TauCeti.LaurentSeries Submodule Module

namespace QPainleve.ToricQConnection.CyclicEndFlag

variable {R ι : Type*} [CommRing R]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, Module R⟦X⟧ (M i)] [∀ i, Module R⸨X⸩ (M i)]
    [∀ i, IsScalarTower R⟦X⟧ R⸨X⸩ (M i)] [∀ i, IsScalarTower R R⟦X⟧ (M i)]
    {p : ι → Rˣ} {F : ∀ i, M i ≃ₗ[R] M i} {m r : ι → ℕ} {a : ι → ℤ}
    {t : ∀ i, Fin (r i) → R} {d : ∀ i, Fin (r i) → ℕ}
    {L : ∀ i, ProjectiveLattice R⟦X⟧ R⸨X⸩ (M i)}
    (D : ∀ i, CyclicEndFlag (p i) (F i) (m i) (a i) (t i) (d i) (L i))

local notation "lat(" i "," k "," j ")" => ProjectiveLattice.toSubmodule
  (lattice (D i) (k i) (j i))
local notation "step(" i "," k "," j ")" => Submodule.restrictScalars R lat(i,k,j)

open QPainleve.LaurentSeries

variable {W : Type*} [AddCommGroup W] [Module R W] {f : W →ₗ[R] ∀ i, M i} [Finite ι]
    (hz : (unitX : R⸨X⸩ˣ) • Set.range f = Set.range f)
    (hf : span R⸨X⸩ (Set.range f) = ⊤)
    (k : ι → ℤ) (j : ∀ i, Fin (r i + 1))

local notation "row(" i "," k "," j ")" => Submodule.comap
  (LinearMap.comp (LinearMap.proj i) f) step(i,k,j)

local notation "sp" => fun i ↦ ProjectiveLattice.span_eq_top (lattice (D i) (k i) (j i))

include hz hf

/-- All the local classes can be prescribed by one section. -/
theorem surjective_local_reduction :
    Function.Surjective (LinearMap.pi fun i ↦ Submodule.mkQ step(i,k,j) ∘ₗ
      (LinearMap.proj i ∘ₗ f)) :=
  LinearMap.surjective_pi_mkQ_comp_proj_of_span_eq_top hz hf sp

/-- The simultaneous cyclic cut is pure in the section module. -/
theorem isPure_subtype_jointPreimage : (jointPreimage D f k j).subtype.IsPure := by
  rw [jointPreimage_def]
  exact isPure_subtype_comap_pi_restrictScalars hz hf sp

/-- Arbitrary tensor factors preserve the intersection as an image. -/
theorem range_lTensor_jointPreimage (V : Type*) [AddCommMonoid V] [Module R V] :
    LinearMap.range ((jointPreimage D f k j).subtype.lTensor V) =
      ⨅ i, LinearMap.range ((row(i,k,j)).subtype.lTensor V) := by
  rw [jointPreimage_def]
  exact range_lTensor_comap_pi_restrictScalars hz hf sp V

variable (S : Type*) [Ring S] [Algebra R S]

/-- Scalar extension commutes with the intersection of the tests. -/
theorem baseChange_jointPreimage :
    (jointPreimage D f k j).baseChange S = ⨅ i, (row(i,k,j)).baseChange S :=
  baseChange_eq_iInf_of_range_lTensor_eq_iInf (range_lTensor_jointPreimage D hz hf k j S)

/-- The original intersection tensored with any algebra identifies with
the recomputed intersection of the images, via the canonical tensor map. -/
def jointPreimageBaseChangeEquiv
    (hz : (unitX : R⸨X⸩ˣ) • Set.range f = Set.range f)
    (hf : span R⸨X⸩ (Set.range f) = ⊤) :
    S ⊗[R] ↥(jointPreimage D f k j) ≃ₗ[S] ↥(⨅ i, (row(i,k,j)).baseChange S) :=
  (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl S S)
    (LinearEquiv.ofEq _ _ (jointPreimage_def D f k j))).trans
    (comapPiBaseChangeEquiv S hz hf (fun i ↦ ((D i).lattice (k i) (j i)).span_eq_top))

/-- On the ambient tensor module the comparison is just extension
of the original inclusion. -/
theorem subtype_comp_jointPreimageBaseChangeEquiv :
    (⨅ i, (row(i,k,j)).baseChange S).subtype ∘ₗ
      (jointPreimageBaseChangeEquiv D k j S hz hf).toLinearMap =
        (jointPreimage D f k j).subtype.baseChange S := by
  ext x
  simp [jointPreimageBaseChangeEquiv]

@[simp] theorem jointPreimageBaseChangeEquiv_apply_val (x : S ⊗[R] ↥(jointPreimage D f k j)) :
    (jointPreimageBaseChangeEquiv D k j S hz hf x).val =
      (jointPreimage D f k j).subtype.baseChange S x :=
  DFunLike.congr_fun (subtype_comp_jointPreimageBaseChangeEquiv D hz hf k j S) x

@[simp] theorem subtype_baseChange_jointPreimageBaseChangeEquiv_symm
    (y : ↥(⨅ i, (row(i,k,j)).baseChange S)) :
    (jointPreimage D f k j).subtype.baseChange S
      ((jointPreimageBaseChangeEquiv D k j S hz hf).symm y) = y.val := by
  rw [← jointPreimageBaseChangeEquiv_apply_val D hz hf, LinearEquiv.apply_symm_apply]

end QPainleve.ToricQConnection.CyclicEndFlag
