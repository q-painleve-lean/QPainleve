/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Joint
public import QPainleve.RingTheory.Pure.Basic
import TauCeti.LinearAlgebra.Span.Basic
import TauCeti.LinearAlgebra.TensorProduct.Submodule.Basic
import QPainleve.LinearAlgebra.Quotient.Pi.Preimage
import QPainleve.LinearAlgebra.TensorProduct.Intersection.Finite
import QPainleve.LinearAlgebra.TensorProduct.Quotient.Diagonal.Basic
import QPainleve.LinearAlgebra.TensorProduct.Preimage
import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Simultaneous

/-!
# Universal simultaneous cuts on Laurent sections

Each local quotient of sections agrees with the corresponding module
of principal parts. The separate tests have a split diagonal. The joint
cut remains embedded after arbitrary tensor products and is then the
intersection of the individual tests.
-/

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

variable {W : Type*}

section

variable [AddCommMonoid W] [Module R W] {f : W →ₗ[R] ∀ i, M i}

variable (f) in
/-- The simultaneous bound is the intersection of the individual tests. -/
theorem jointPreimage_eq_iInf
    (k : ι → ℤ) (j : ∀ i, Fin (r i + 1)) :
    jointPreimage D f k j = ⨅ i, (step(i,k,j)).comap ((LinearMap.proj i).comp f) := by
  rw [jointPreimage_def, ← Submodule.iInf_comap_proj, Submodule.comap_iInf]
  rfl

end

variable [AddCommGroup W] [Module R W] {f : W →ₗ[R] ∀ i, M i} [Finite ι]
    (hz : (unitX : R⸨X⸩ˣ) • Set.range f = Set.range f)
    (hf : span R⸨X⸩ (Set.range f) = ⊤)
    (k : ι → ℤ) (j : ∀ i, Fin (r i + 1))

local notation "row(" i "," k "," j ")" => Submodule.comap
  (LinearMap.comp (LinearMap.proj i) f) step(i,k,j)
local notation "Δ(" k "," j ")" => (LinearMap.pi fun i ↦ Submodule.mkQ row(i,k,j))

include hz hf

private theorem surjective_local_reduction :
    Function.Surjective (LinearMap.pi fun i ↦ Submodule.mkQ step(i,k,j) ∘ₗ
      (LinearMap.proj i ∘ₗ f)) :=
  LinearMap.surjective_pi_mkQ_comp_proj_of_span_eq_top hz hf
    (fun i ↦ ((D i).lattice (k i) (j i)).span_eq_top)

omit [Finite ι] in
private theorem range_proj_comp_sup_lattice (i : ι) :
    LinearMap.range ((LinearMap.proj i).comp f) ⊔ step(i,k,j) = ⊤ := by
  let p := (LinearMap.proj i : (∀ a, M a) →ₗ[R⸨X⸩] M i)
  have he : Set.range ((LinearMap.proj i).comp f) = p '' Set.range f := Set.range_comp p f
  apply LinearMap.range_sup_restrictScalars_eq_top_of_span_eq_top _ _
    ((D i).lattice (k i) (j i)).span_eq_top
  · rw [he, ← Set.image_smul_comm p _ _ (fun x ↦ p.map_smul_of_tower _ x), hz]
  · rw [he]
    exact Submodule.span_image_eq_top_of_surjective hf (LinearMap.proj_surjective i)

omit [Finite ι] in
/-- The quotients by the individual tests are projective over the
coefficient ring, including when principal parts have infinite rank. -/
theorem projective_quotient_comap_lattice (i : ι) : Projective R (W ⧸ row(i,k,j)) := by
  have : Projective R (M i ⧸ step(i,k,j)) :=
    projective_quotient_restrictScalars ((D i).lattice (k i) (j i)).span_eq_top
  exact Projective.of_equiv (LinearMap.quotientComapEquivOfSupEqTop _ _
    (range_proj_comp_sup_lattice D hz hf k j i)).symm

/-- All individual classes of sections lift to one common section. -/
theorem surjective_pi_mkQ_comap_lattice : Function.Surjective Δ(k,j) :=
  LinearMap.surjective_pi_mkQ_comap_proj_comp f (surjective_local_reduction D hz hf k j)

/-- Representatives for tuples of individual classes may be chosen
linearly, without choosing bases for the graded pieces. -/
theorem exists_rightInverse_pi_mkQ_comap_lattice :
    ∃ s : (∀ i, W ⧸ row(i,k,j)) →ₗ[R] W, Δ(k,j) ∘ₗ s = LinearMap.id := by
  have (i : ι) := projective_quotient_comap_lattice D hz hf k j i
  exact (Δ(k,j)).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (surjective_pi_mkQ_comap_lattice D hz hf k j))

/-- Tensoring with any coefficient module preserves the inclusion of
the joint bound. -/
theorem isPure_subtype_jointPreimage : (jointPreimage D f k j).subtype.IsPure := by
  have (i : ι) := projective_quotient_comap_lattice D hz hf k j i
  rw [jointPreimage_eq_iInf]
  exact isPure_iInf_of_surjective_pi_mkQ (surjective_pi_mkQ_comap_lattice D hz hf k j)

/-- Tensoring the simultaneous bound gives exactly the simultaneous
bounds in the tensor product, with arbitrary module coefficients. -/
theorem range_lTensor_jointPreimage (V : Type*) [AddCommGroup V] [Module R V] :
    LinearMap.range ((jointPreimage D f k j).subtype.lTensor V) =
      ⨅ i, LinearMap.range ((row(i,k,j)).subtype.lTensor V) := by
  rw [jointPreimage_eq_iInf]
  exact range_lTensor_iInf_of_surjective_pi_mkQ V (surjective_pi_mkQ_comap_lattice D hz hf k j)

variable (S : Type*) [Ring S] [Algebra R S]

omit [Finite ι] in
/-- The extended test on each row can be computed by extending its
denominator and testing the extended expansion. -/
theorem baseChange_comap_lattice (i : ι) :
    (row(i,k,j)).baseChange S = ((step(i,k,j)).baseChange S).comap
      (((LinearMap.proj i).comp f).baseChange S) := by
  apply baseChange_comap_of_surjective_mkQ_comp
  rw [← LinearMap.range_eq_top, LinearMap.range_comp,
    LinearMap.map_eq_top_iff (LinearMap.range_eq_top.mpr (mkQ_surjective _)), ker_mkQ]
  exact range_proj_comp_sup_lattice D hz hf k j i

/-- The same diagonal remains surjective after arbitrary change of coefficients. -/
theorem surjective_pi_mkQ_baseChange_comap_lattice :
    Function.Surjective (LinearMap.pi fun i ↦ ((row(i,k,j)).baseChange S).mkQ) :=
  surjective_pi_mkQ_baseChange S _ (surjective_pi_mkQ_comap_lattice D hz hf k j)

/-- Scalar extension commutes with the intersection of the tests. -/
theorem baseChange_jointPreimage :
    (jointPreimage D f k j).baseChange S = ⨅ i, (row(i,k,j)).baseChange S := by
  rw [jointPreimage_eq_iInf]
  exact baseChange_iInf_of_surjective_pi_mkQ S _ (surjective_pi_mkQ_comap_lattice D hz hf k j)

/-- The original intersection tensored with any algebra identifies with
the recomputed intersection of the images, via the canonical tensor map. -/
def jointPreimageBaseChangeEquiv
    (hz : (unitX : R⸨X⸩ˣ) • Set.range f = Set.range f)
    (hf : span R⸨X⸩ (Set.range f) = ⊤) :
    S ⊗[R] ↥(jointPreimage D f k j) ≃ₗ[S] ↥(⨅ i, (row(i,k,j)).baseChange S) :=
  ((jointPreimage D f k j).baseChangeEquivOfInjective
    ((isPure_subtype_jointPreimage D hz hf k j).lTensor_injective S)).trans
      (LinearEquiv.ofEq _ _ (baseChange_jointPreimage D hz hf k j S))

@[simp] theorem jointPreimageBaseChangeEquiv_tmul (s : S) (x : jointPreimage D f k j) :
    (jointPreimageBaseChangeEquiv D k j S hz hf (s ⊗ₜ[R] x)).val = s ⊗ₜ[R] x.val := by
  simp [jointPreimageBaseChangeEquiv]

/-- On the ambient tensor module the comparison is just extension
of the original inclusion. -/
theorem subtype_comp_jointPreimageBaseChangeEquiv :
    (⨅ i, (row(i,k,j)).baseChange S).subtype ∘ₗ
      (jointPreimageBaseChangeEquiv D k j S hz hf).toLinearMap =
        (jointPreimage D f k j).subtype.baseChange S := by
  ext x
  simp

end QPainleve.ToricQConnection.CyclicEndFlag
