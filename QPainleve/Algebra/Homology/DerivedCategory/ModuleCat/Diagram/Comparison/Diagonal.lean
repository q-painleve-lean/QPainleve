/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Subobject
public import QPainleve.Algebra.Category.ModuleCat.Pure
public import QPainleve.CategoryTheory.Subobject.Diagonal.Comparison
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Diagram.Comparison.Basic

public import QPainleve.LinearAlgebra.TensorProduct.Quotient.Diagonal.Sequence
import QPainleve.Algebra.Category.ModuleCat.Functor.Diagonal.Exact
import TauCeti.RingTheory.Flat.Pi
import TauCeti.CategoryTheory.Triangulated.ExtensionClosed

/-!
# Global sections and the simultaneous quotient at the initial vertices

The comparison triangle has two prescribed restrictions. The vertices map
componentwise into the torus, and the torus maps by the negative diagonal.
In the supporting degree the resulting short exact sequence has flat last
term. Thus the comparison is still short exact after any extension of scalars.
The same is true of the simultaneous quotient sequence, with the subobjects
and the intersection computed over the new base.
-/

public section

open CategoryTheory Limits Pretriangulated DerivedCategory

universe w u v t

namespace DerivedCategory

/-- Use the carrier universe for the subobject lattice even when the ring is larger. -/
noncomputable local instance moduleSubobjectCompleteLattice
    {R : Type u} [CommRing R] {X : ModuleCat.{v} R} :
    CompleteLattice (Subobject X) := Subobject.instCompleteLattice.{v}

variable {ι : Type*} [Finite ι] {R : Type u} [CommRing R] {d : ℤ}
    [HasDerivedCategory.{w} (ModuleCat.{v} R)]
    {Γ W : DerivedCategory (ModuleCat.{v} R)}

local notation "H" => homologyFunctor (ModuleCat R) d

variable {M : ι → DerivedCategory (ModuleCat.{v} R)} {ρ : ∀ i, M i ⟶ W}
    {α : Γ ⟶ (⨁ M) ⊞ W} {Δ : (⨁ M) ⊞ W ⟶ ⨁ fun _ : ι ↦ W}
    {δ : (⨁ fun _ : ι ↦ W) ⟶ Γ⟦(1 : ℤ)⟧}
    (hT : Triangle.mk α Δ δ ∈ distTriang _)
    (hl : biprod.inl ≫ Δ = biproduct.map ρ)
    (hr : ∀ i, biprod.inr ≫ Δ ≫ biproduct.π _ i = -𝟙 W)
    (hΓ : flatInDegree R d Γ) (hρ : ∀ i, (flatInDegree R d).trW (ρ i))

local notation "U" => fun i ↦ imageSubobject (CategoryTheory.Functor.map H (ρ i))

include hT hl hr hΓ hρ

/-- A comparison triangle with flat defects identifies global sections
with the kernel of the simultaneous quotient and makes that quotient epic. -/
theorem shortExact_quotientDiagonal_of_comparison :
    ∃ z, (ShortComplex.mk ((H).map (α ≫ biprod.snd))
      (Subobject.quotientDiagonal (U)) z).ShortExact := by
  obtain ⟨_, _, hs⟩ := flatInDegree_torus_of_comparison hT hl hΓ hρ
  have hm (i : ι) : Mono ((H).map (ρ i)) :=
    flatInDegree.mono_homologyMap (hρ i) d (by lia)
  rw [Functor.map_comp]
  exact (H).shortExact_quotientDiagonal_of_comparison hl hr hs

/-- The intersection of the images in a derived comparison triangle. -/
noncomputable def sectionsIsoIntersectionOfComparison :
    (H).obj Γ ≅ Subobject.underlying.obj (⨅ i, (U) i) :=
  have hs := (shortExact_quotientDiagonal_of_comparison hT hl hr hΓ hρ).choose_spec
  hs.fIsKernel.iInfIsoOfQuotientDiagonal.{v}

@[reassoc (attr := simp)]
theorem sectionsIsoIntersectionOfComparison_hom_arrow :
    (sectionsIsoIntersectionOfComparison hT hl hr hΓ hρ).hom ≫ (⨅ i, (U) i).arrow =
      (H).map (α ≫ biprod.snd) := by
  simp [sectionsIsoIntersectionOfComparison]

section Extension

variable {S : Type t} [CommRing S] (f : R →+* S)

local notation "B" => ModuleCat.extendScalars f
local notation "V" =>
  fun i ↦ imageSubobject (CategoryTheory.Functor.map B (CategoryTheory.Functor.map H (ρ i)))

/-- Purity preserves the comparison sequence and all component images
under arbitrary extension of scalars. -/
theorem shortExact_quotientDiagonal_extendScalars_of_comparison :
    ∃ z, (ShortComplex.mk ((B).map ((H).map (α ≫ biprod.snd)))
      (Subobject.quotientDiagonal (V)) z).ShortExact := by
  obtain ⟨hw, hm₀, hs⟩ := flatInDegree_torus_of_comparison hT hl hΓ hρ
  have hy : flatInDegree R d (⨁ fun _ : ι ↦ W) :=
    (flatInDegree R d).prop_of_isLimit_fan (biproduct.isLimit _) (fun _ ↦ hw)
  have ha := flatInDegree.isPure_homology hT hy (hΓ.isZero_homology _ (by lia))
  have hm (i : ι) : Mono (((H) ⋙ B).map (ρ i)) :=
    f.mono_extendScalars_of_isPure
      (flatInDegree.isPure_homologyMap (hρ i) ((hm₀ i).isZero_homology _ (by lia)))
  rw [Functor.map_comp, Functor.map_comp]
  refine ((H) ⋙ B).shortExact_quotientDiagonal_of_comparison hl hr (a := ((H) ⋙ B).map α)
    (w := by rw [← Functor.map_comp, show α ≫ Δ = 0 from comp_distTriang_mor_zero₁₂ _ hT,
      Functor.map_zero]) ?_
  exact hs.extendScalars_of_isPure f ha

/-- Recompute the intersection in the target of an arbitrary ring map. -/
noncomputable def extendScalarsSectionsIsoIntersectionOfComparison :
    (B).obj ((H).obj Γ) ≅ Subobject.underlying.obj (⨅ i, (V) i) :=
  have hs := (shortExact_quotientDiagonal_extendScalars_of_comparison hT hl hr hΓ hρ f).choose_spec
  hs.fIsKernel.iInfIsoOfQuotientDiagonal.{max v t}

@[reassoc (attr := simp)]
theorem extendScalarsSectionsIsoIntersectionOfComparison_hom_arrow :
    (extendScalarsSectionsIsoIntersectionOfComparison hT hl hr hΓ hρ f).hom ≫ (⨅ i, (V) i).arrow =
      (B).map ((H).map (α ≫ biprod.snd)) := by
  simp [extendScalarsSectionsIsoIntersectionOfComparison]

end Extension

open LinearMap TensorProduct

local notation "P" i:arg =>
  LinearMap.range (ModuleCat.Hom.hom (CategoryTheory.Functor.map (H) (ρ i)))
local notation "D" => LinearMap.pi fun i ↦ Submodule.mkQ (P i)
local notation "v₀" => ModuleCat.Hom.hom (CategoryTheory.Functor.map (H) (α ≫ biprod.snd))

/-- The diagonal is surjective, its kernel is the image of the projection
from global sections, and every local quotient is flat and the projection is pure. -/
theorem isPure_projection_and_exact_quotientDiagonal_of_comparison :
    (v₀).IsPure ∧ Function.Exact (v₀) (D) ∧ Function.Surjective (D) ∧
      ∀ i, Module.Flat R ((H).obj W ⧸ P i) := by
  obtain ⟨hw, hm, -⟩ := flatInDegree_torus_of_comparison hT hl hΓ hρ
  have := hw.flat_homology
  have hp (i : ι) := flatInDegree.isPure_homologyMap (hρ i)
    ((hm i).isZero_homology _ (by lia))
  have hq (i : ι) : Module.Flat R ((H).obj W ⧸ P i) :=
    (hp i).flat_of_exact (exact_map_mkQ_range _) (P i).mkQ_surjective
  have hs := (shortExact_quotientDiagonal_of_comparison hT hl hr hΓ hρ).choose_spec
  obtain ⟨he, ht⟩ :=
    hs.exact.exact_and_surjective_pi_mkQ hs.epi_g
  exact ⟨isPure_of_exact_of_flat hs.moduleCat_injective_f he ht, he, ht, hq⟩

variable (S : Type*) [Ring S] [Algebra R S]

local notation "Dₛ" => LinearMap.pi fun i ↦ Submodule.mkQ (Submodule.baseChange S (P i))

/-- The diagonal kernel over the new base is canonically the scalar
extension of global sections in the supporting degree. -/
noncomputable def diagonalKernelEquiv :
    S ⊗[R] (H).obj Γ ≃ₗ[S] ker (Dₛ) :=
  let h := isPure_projection_and_exact_quotientDiagonal_of_comparison hT hl hr hΓ hρ
  have : Module.Flat R ((∀ i, (H).obj W ⧸ P i) ⧸ LinearMap.range (D)) := by
    rw [range_eq_top.mpr h.2.2.1]
    infer_instance
  h.2.1.piMkQKerBaseChangeEquiv S (h.1.lTensor_injective S)

@[simp] theorem coe_diagonalKernelEquiv_apply (x : S ⊗[R] (H).obj Γ) :
    (diagonalKernelEquiv hT hl hr hΓ hρ S x).val = (v₀).baseChange S x := by
  simp [diagonalKernelEquiv]

@[simp↓] theorem baseChange_diagonalKernelEquiv_symm (x : ker (Dₛ)) :
    (v₀).baseChange S ((diagonalKernelEquiv hT hl hr hΓ hρ S).symm x) = x.val := by
  simp [diagonalKernelEquiv]

end DerivedCategory
