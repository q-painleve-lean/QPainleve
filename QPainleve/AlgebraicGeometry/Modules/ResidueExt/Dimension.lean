/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.ResidueExt.Cartier
public import QPainleve.AlgebraicGeometry.Modules.ResidueExt.ClosedSubscheme
public import QPainleve.AlgebraicGeometry.Modules.ResidueExt.Tensor
public import QPainleve.AlgebraicGeometry.ResidueDegree
import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# Rank of point evaluation on a closed subscheme

At a rational regular point where the subscheme is Cartier and the restricted
line bundle is generated, the preceding Ext group accounts for the dimension
lost by the kernel of evaluation.
-/

public section

open CategoryTheory CategoryTheory.Abelian IsLocalRing ModuleCat MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} {k : Type u} [Field k] [X.Over (Spec (.of k))] {p : X}

local notation "R" => (X.presheaf.stalk p)
local notation "κ" => (of R (R ⧸ maximalIdeal R))
local notation "S" => Spec (CommRingCat.of k)

namespace IdealSheafData

variable {I : X.IdealSheafData} {L : InvertibleSheaf X} {n d : ℕ}

local notation "M" => (L.obj ⊗ I.pushforwardSubscheme)

open scoped Classical in
/-- At a rational regular point, evaluation is onto and top local Ext has
dimension one on the closed subscheme and zero elsewhere. -/
theorem surjective_residueExtEvaluation_and_finrank
    (hL : ∀ y : I.subscheme, I.subschemeι y = p →
      ∃ s : Γ(((InvertibleSheaf.pullback I.subschemeι).obj L).obj, ⊤),
        y ∈ ((InvertibleSheaf.pullback I.subschemeι).obj L).obj.nonvanishingLocus s)
    [IsRegularLocalRing R] (hd : ringKrullDim R = d) (hr : (X ↘ S).residueDegree p = 1)
    {η : Ext.{u} κ (of R R) d} (hη : η ≠ 0) :
    Function.Surjective (residueExtEvaluation k p M η) ∧
    Module.finrank k (residueExt k p M d) = (if p ∈ I.support then 1 else 0) := by
  have hκ := (finrank_residueField_stalk_eq_residueDegree k p).trans hr
  have hv : Function.Surjective (X.Γevaluation p) := by
    intro x
    obtain ⟨c, rfl⟩ := (X.algebraMap_residueField_surjective_iff k p).mpr
      (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hκ).surjective x
    exact ⟨baseRingToGlobalSections k X c, (X.algebraMap_residueField_apply k p c).symm⟩
  have hs := surjective_residueExtEvaluation_tensor_pushforwardSubscheme k L p hd hη hv hL
  refine ⟨hs, ?_⟩
  by_cases hp : p ∈ I.support
  · obtain ⟨e⟩ := nonempty_residueExt_tensor_pushforwardSubscheme_equiv_residueField
      k p L.obj hd hp ((nonempty_linearEquiv_stalk_of_isInvertible L.obj p).map LinearEquiv.symm)
    rw [ite_eq_left hp, e.finrank_eq, hκ]
  · have := subsingleton_residueExt_tensor_pushforwardSubscheme_of_notMem k p L.obj hp d
    rw [ite_eq_right hp, Module.finrank_zero_of_subsingleton]

open scoped Classical in
/-- Tensor evaluation at a rational regular point is onto and has rank one
on the closed subscheme and zero elsewhere. -/
theorem surjective_residueExtTensorEvaluation_and_finrank_range
    (hL : ∀ y : I.subscheme, I.subschemeι y = p →
      ∃ s : Γ(((InvertibleSheaf.pullback I.subschemeι).obj L).obj, ⊤),
        y ∈ ((InvertibleSheaf.pullback I.subschemeι).obj L).obj.nonvanishingLocus s)
    [IsRegularLocalRing R] (hd : ringKrullDim R = d) (hr : (X ↘ S).residueDegree p = 1)
    (D : X.Modules) (hD : Nonempty (D.presheaf.stalk p ≃ₗ[R] R))
    {η : Ext.{u} κ (of R (D.presheaf.stalk p)) d} (hη : η ≠ 0) :
    Function.Surjective (residueExtTensorEvaluation k p D M η) ∧
    Module.finrank k (LinearMap.range (residueExtTensorEvaluation k p D M η)) =
      (if p ∈ I.support then 1 else 0) := by
  obtain ⟨e⟩ := hD
  let a := TauCeti.extLinearEquivOfIso.{u} R (Iso.refl κ) e.toModuleIso d
  obtain ⟨hs, hrank⟩ := surjective_residueExtEvaluation_and_finrank hL hd hr
    ((map_ne_zero_iff a a.injective).mpr hη)
  let t := residueExtEquivOfStalkEquiv k p (tensorStalkEquivOfLeft p D M e) d
  have hf := (EquivLike.comp_surjective (residueExtTensorEvaluation k p D M η) t).mp
    (by simpa only [Function.comp_def,
      residueExtEquivOfStalkEquiv_residueExtTensorEvaluation, t] using hs)
  exact ⟨hf, by rw [LinearMap.range_eq_top.mpr hf, finrank_top, t.finrank_eq, hrank]⟩

/-- A regular local equation makes the preceding and top Ext dimensions equal. -/
theorem finrank_residueExt_eq_finrank_residueExt_succ_of_stalkIdeal_eq_span_singleton
    (k : Type u) [CommRing k] [X.Over (Spec (.of k))]
    (hI : p ∈ I.support → ∃ x : R, IsSMulRegular R x ∧ I.stalkIdeal p = Ideal.span {x})
    [IsRegularLocalRing R] (hd : ringKrullDim R = ↑(n + 1 : ℕ))
    (N : X.Modules) (hN : Nonempty (N.presheaf.stalk p ≃ₗ[R] R)) :
    Module.finrank k (residueExt k p (N ⊗ I.pushforwardSubscheme) n) =
      Module.finrank k (residueExt k p (N ⊗ I.pushforwardSubscheme) (n + 1)) := by
  by_cases hp : p ∈ I.support
  · obtain ⟨x, hx, he⟩ := hI hp
    obtain ⟨⟨a⟩, ⟨b⟩, -⟩ :=
      residueExt_tensor_pushforwardSubscheme_of_stalkIdeal_eq_span_singleton k N p hx he hd hp hN
    rw [a.finrank_eq, b.finrank_eq]
  · have := subsingleton_residueExt_tensor_pushforwardSubscheme_of_notMem k p N hp n
    have := subsingleton_residueExt_tensor_pushforwardSubscheme_of_notMem k p N hp (n + 1)
    have : Nontrivial k := (X.baseRingToStalk k p).domain_nontrivial
    rw [Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton]

open scoped Classical in
/-- Evaluation loses one dimension precisely on the closed subscheme. -/
theorem surjective_residueExtEvaluation_and_finrank_ker
    [Module.Finite k Γ(M, ⊤)]
    (hL : ∀ y : I.subscheme, I.subschemeι y = p →
      ∃ s : Γ(((InvertibleSheaf.pullback I.subschemeι).obj L).obj, ⊤),
        y ∈ ((InvertibleSheaf.pullback I.subschemeι).obj L).obj.nonvanishingLocus s)
    [IsRegularLocalRing R] (hd : ringKrullDim R = d) (hr : (X ↘ S).residueDegree p = 1)
    {η : Ext.{u} κ (of R R) d} (hη : η ≠ 0) :
    Function.Surjective (residueExtEvaluation k p M η) ∧
    Module.finrank k (residueExt k p M d) = (if p ∈ I.support then 1 else 0) ∧
    Module.finrank k (LinearMap.ker (residueExtEvaluation k p M η)) =
      Module.finrank k Γ(M, ⊤) - (if p ∈ I.support then 1 else 0) := by
  obtain ⟨hs, hrank⟩ := surjective_residueExtEvaluation_and_finrank hL hd hr hη
  exact ⟨hs, hrank, by rw [LinearMap.finrank_ker_eq_sub_of_surjective _ hs, hrank]⟩

open scoped Classical in
/-- Tensor evaluation has the same kernel dimension loss for a free rank-one stalk. -/
theorem surjective_residueExtTensorEvaluation_and_finrank_ker
    [Module.Finite k Γ(M, ⊤)]
    (hL : ∀ y : I.subscheme, I.subschemeι y = p →
      ∃ s : Γ(((InvertibleSheaf.pullback I.subschemeι).obj L).obj, ⊤),
        y ∈ ((InvertibleSheaf.pullback I.subschemeι).obj L).obj.nonvanishingLocus s)
    [IsRegularLocalRing R] (hd : ringKrullDim R = d) (hr : (X ↘ S).residueDegree p = 1)
    (D : X.Modules) (hD : Nonempty (D.presheaf.stalk p ≃ₗ[R] R))
    {η : Ext.{u} κ (of R (D.presheaf.stalk p)) d} (hη : η ≠ 0) :
    Function.Surjective (residueExtTensorEvaluation k p D M η) ∧
    Module.finrank k (LinearMap.range (residueExtTensorEvaluation k p D M η)) =
      (if p ∈ I.support then 1 else 0) ∧
    Module.finrank k (LinearMap.ker (residueExtTensorEvaluation k p D M η)) =
      Module.finrank k Γ(M, ⊤) - (if p ∈ I.support then 1 else 0) := by
  obtain ⟨hs, hrank⟩ := surjective_residueExtTensorEvaluation_and_finrank_range hL hd hr D hD hη
  refine ⟨hs, hrank, ?_⟩
  rw [LinearMap.range_eq_top.mpr hs, finrank_top] at hrank
  rw [LinearMap.finrank_ker_eq_sub_of_surjective _ hs, hrank]

/-- For any surjection onto top Ext, a regular local equation identifies the
codimension of its kernel with the dimension of the preceding Ext group. -/
theorem finrank_ker_add_finrank_residueExt_of_surjective
    (hI : p ∈ I.support → ∃ x : R, IsSMulRegular R x ∧ I.stalkIdeal p = Ideal.span {x})
    [IsRegularLocalRing R] (hd : ringKrullDim R = ↑(n + 1 : ℕ))
    (N : X.Modules) (hN : Nonempty (N.presheaf.stalk p ≃ₗ[R] R))
    {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
    {f : V →ₗ[k] residueExt k p (N ⊗ I.pushforwardSubscheme) (n + 1)}
    (hf : Function.Surjective f) :
    Module.finrank k (LinearMap.ker f) +
      Module.finrank k (residueExt k p (N ⊗ I.pushforwardSubscheme) n) = Module.finrank k V := by
  have h := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hf, finrank_top] at h
  rw [finrank_residueExt_eq_finrank_residueExt_succ_of_stalkIdeal_eq_span_singleton k hI hd N hN,
    add_comm, h]

/-- A rank-one tensor factor at the point preserves the preceding Ext correction. -/
theorem finrank_ker_add_finrank_residueExt_of_surjective_tensor
    (hI : p ∈ I.support → ∃ x : R, IsSMulRegular R x ∧ I.stalkIdeal p = Ideal.span {x})
    [IsRegularLocalRing R] (hd : ringKrullDim R = ↑(n + 1 : ℕ))
    (N D : X.Modules) (hN : Nonempty (N.presheaf.stalk p ≃ₗ[R] R))
    (hD : Nonempty (D.presheaf.stalk p ≃ₗ[R] R))
    {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
    {f : V →ₗ[k] residueExt k p (D ⊗ (N ⊗ I.pushforwardSubscheme)) (n + 1)}
    (hf : Function.Surjective f) :
    Module.finrank k (LinearMap.ker f) +
      Module.finrank k (residueExt k p (D ⊗ (N ⊗ I.pushforwardSubscheme)) n) =
        Module.finrank k V := by
  obtain ⟨e⟩ := hD
  let t := tensorStalkEquivOfLeft p D (N ⊗ I.pushforwardSubscheme) e
  let a := residueExtEquivOfStalkEquiv k p t (n + 1)
  have h := finrank_ker_add_finrank_residueExt_of_surjective hI hd N hN
    (f := a.toLinearMap.comp f) (a.surjective.comp hf)
  rw [LinearEquiv.ker_comp] at h
  rw [(residueExtEquivOfStalkEquiv k p t n).finrank_eq, h]

end IdealSheafData

end AlgebraicGeometry.Scheme
