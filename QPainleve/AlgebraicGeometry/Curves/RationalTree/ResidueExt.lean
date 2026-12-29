/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.ResidueExt.Dimension
import QPainleve.AlgebraicGeometry.Modules.ResidueExt.Cartier
public import QPainleve.AlgebraicGeometry.Curves.RationalTree.Basic
import TauCeti.AlgebraicGeometry.RationalPoint.AlgClosed

/-!
# Point evaluation on a tree of projective lines

On a smooth surface the degree-two evaluation has rank one on a tree that is Cartier
at the point, including at the nodes, and rank zero away from it. Its kernel and
the degree-one local Ext group together have dimension one more than
the total degree.
-/

public section

open CategoryTheory CategoryTheory.Abelian IsLocalRing ModuleCat MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} {k : Type u} [Field k] [X.Over (Spec (.of k))] {p : X}

local notation "R" => (X.presheaf.stalk p)
local notation "κ" => (of R (R ⧸ maximalIdeal R))
local notation "S" => Spec (CommRingCat.of k)

namespace IdealSheafData.HasNonnegativeTreeDegree

variable {I : X.IdealSheafData} {L : InvertibleSheaf X} {d n : ℕ}

local notation "M" => (L.obj ⊗ I.pushforwardSubscheme)

open scoped Classical in
private theorem evaluation_dimensions (h : HasNonnegativeTreeDegree k L I d)
    {V : Type u} [AddCommGroup V] [Module k V] (f : Γ(M, ⊤) →ₗ[k] V) {r : ℕ}
    (he : ∀ [Module.Finite k Γ(M, ⊤)], Function.Surjective f ∧
      r = (if p ∈ I.support then 1 else 0) ∧
      Module.finrank k (LinearMap.ker f) =
        Module.finrank k Γ(M, ⊤) - (if p ∈ I.support then 1 else 0)) :
    Function.Surjective f ∧
    r = (if p ∈ I.support then 1 else 0) ∧
    Module.finrank k (LinearMap.ker f) = (if p ∈ I.support then d else d + 1) := by
  have hdim := h.finrank_cohomology_zero
  rw [finrank_cohomology_zero_eq_finrank_globalSections] at hdim
  have := Module.finite_of_finrank_eq_succ hdim
  obtain ⟨hs, hr, hk⟩ := he
  refine ⟨hs, hr, ?_⟩
  rw [hk, hdim]
  by_cases hp : p ∈ I.support <;> simp [hp]

open scoped Classical in
/-- The kernel drops by one precisely on the tree in every local dimension. -/
theorem surjective_residueExtEvaluation_and_finrank_ker
    (h : HasNonnegativeTreeDegree k L I d)
    [IsRegularLocalRing R] (hd : ringKrullDim R = n) (hr : (X ↘ S).residueDegree p = 1)
    {η : Ext.{u} κ (of R R) n} (hη : η ≠ 0) :
    Function.Surjective (residueExtEvaluation k p M η) ∧
    Module.finrank k (LinearMap.ker (residueExtEvaluation k p M η)) =
      (if p ∈ I.support then d else d + 1) := by
  have he := h.evaluation_dimensions (p := p) (residueExtEvaluation k p M η)
    (r := Module.finrank k (residueExt k p M n)) fun [_] ↦
      IdealSheafData.surjective_residueExtEvaluation_and_finrank_ker (I := I) (L := L)
        (fun y _ ↦ InvertibleSheaf.isGloballyGenerated_iff.mp h.isGloballyGenerated y) hd hr hη
  exact ⟨he.1, he.2.2⟩

open scoped Classical in
/-- Tensor evaluation drops one dimension on the tree and none off it. -/
theorem surjective_residueExtTensorEvaluation_and_finrank_ker
    (h : HasNonnegativeTreeDegree k L I d)
    [IsRegularLocalRing R] (hd : ringKrullDim R = n) (hr : (X ↘ S).residueDegree p = 1)
    (D : X.Modules) (hD : Nonempty (D.presheaf.stalk p ≃ₗ[R] R))
    {η : Ext.{u} κ (of R (D.presheaf.stalk p)) n} (hη : η ≠ 0) :
    Function.Surjective (residueExtTensorEvaluation k p D M η) ∧
    Module.finrank k (LinearMap.range (residueExtTensorEvaluation k p D M η)) =
      (if p ∈ I.support then 1 else 0) ∧
    Module.finrank k (LinearMap.ker (residueExtTensorEvaluation k p D M η)) =
      (if p ∈ I.support then d else d + 1) := by
  apply h.evaluation_dimensions
  intro
  exact IdealSheafData.surjective_residueExtTensorEvaluation_and_finrank_ker (I := I) (L := L)
    (fun y _ ↦ InvertibleSheaf.isGloballyGenerated_iff.mp h.isGloballyGenerated y) hd hr D hD hη

open scoped Classical in
/-- On a smooth variety over an algebraically closed field, composition
with any nonzero top class into a line bundle is onto at every closed point.
Its rank is one along the tree, even at a node, and zero off the tree.
The kernel and the preceding Ext group together have dimension `d + 1`. -/
theorem surjective_residueExtTensorEvaluation_and_finrank
    [IsAlgClosed k] [SmoothOfRelativeDimension (n + 1) (X ↘ S)]
    (h : HasNonnegativeTreeDegree k L I d)
    (hI : p ∈ I.support → ∃ x : R, IsSMulRegular R x ∧ I.stalkIdeal p = Ideal.span {x})
    (hp : IsClosed {p}) (D : InvertibleSheaf X)
    {η : Ext.{u} κ (of R (D.obj.presheaf.stalk p)) (n + 1)} (hη : η ≠ 0) :
    Function.Surjective (residueExtTensorEvaluation k p D.obj M η) ∧
    Module.finrank k (LinearMap.range (residueExtTensorEvaluation k p D.obj M η)) =
      (if p ∈ I.support then 1 else 0) ∧
    Module.finrank k (LinearMap.ker (residueExtTensorEvaluation k p D.obj M η)) =
      (if p ∈ I.support then d else d + 1) ∧
    Module.finrank k (LinearMap.ker (residueExtTensorEvaluation k p D.obj M η)) +
      Module.finrank k (residueExt k p (D.obj ⊗ M) n) = d + 1 := by
  let f := X ↘ S
  have : Smooth f := SmoothOfRelativeDimension.smooth (n + 1) f
  have := isRegularLocalRing_stalk_of_smooth f p
  have hd := ((smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq f (n + 1)).mp
    inferInstance).2 p hp
  have hD := (nonempty_linearEquiv_stalk_of_isInvertible D.obj p).map LinearEquiv.symm
  obtain ⟨hs, hr, hk⟩ := h.surjective_residueExtTensorEvaluation_and_finrank_ker hd
    (f.residueDegree_eq_one_of_isClosed hp) D.obj hD hη
  have hdim := h.finrank_cohomology_zero
  rw [finrank_cohomology_zero_eq_finrank_globalSections] at hdim
  have := Module.finite_of_finrank_eq_succ hdim
  exact ⟨hs, hr, hk, (finrank_ker_add_finrank_residueExt_of_surjective_tensor
    hI hd L.obj D.obj
    ((nonempty_linearEquiv_stalk_of_isInvertible L.obj p).map LinearEquiv.symm) hD hs).trans hdim⟩

end IdealSheafData.HasNonnegativeTreeDegree

end AlgebraicGeometry.Scheme
