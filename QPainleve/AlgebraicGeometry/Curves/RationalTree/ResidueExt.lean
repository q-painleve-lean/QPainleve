/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.ResidueExt.Cartier
public import QPainleve.AlgebraicGeometry.Modules.ResidueExt.Tensor
public import QPainleve.AlgebraicGeometry.Curves.RationalTree
import TauCeti.LinearAlgebra.Dimension.Submodule
import TauCeti.AlgebraicGeometry.RationalPoint.AlgClosed

/-!
# Point evaluation on a tree of projective lines

On a smooth surface the degree-two evaluation has rank one on a Cartier
tree, including at the nodes, and rank zero away from it. Its kernel and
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
/-- For any nonzero top class at a rational regular point, evaluation is
onto. The kernel loses one dimension precisely on the tree. The local Ext
group one degree below the top accounts for exactly this loss. -/
theorem surjective_residueExtEvaluation_and_finrank_ker
    (h : HasNonnegativeTreeDegree k L I d) (hI : I.IsEffectiveCartier)
    [IsRegularLocalRing R] (hd : ringKrullDim R = ↑(n + 1 : ℕ)) (hr : (X ↘ S).residueDegree p = 1)
    {η : Ext.{u} κ (of R R) (n + 1)} (hη : η ≠ 0) :
    Function.Surjective (residueExtEvaluation k p M η) ∧
    Module.finrank k (LinearMap.ker (residueExtEvaluation k p M η)) =
      (if p ∈ I.support then d else d + 1) ∧
    Module.finrank k (LinearMap.ker (residueExtEvaluation k p M η)) +
      Module.finrank k (residueExt k p M n) = d + 1 := by
  let f := X ↘ S
  have hs := surjective_residueExtEvaluation_tensor_pushforwardSubscheme k L p hd hη
    (by
      intro x
      obtain ⟨a, rfl⟩ := ((f.residueDegree_eq_one_iff p).mp hr).surjective x
      obtain ⟨b, rfl⟩ :=
        (ConcreteCategory.bijective_of_isIso ((Spec (.of k)).Γevaluation (f p))).surjective a
      exact ⟨f.appTop b, (Γevaluation_naturality_apply f p b).symm⟩) h.isGloballyGenerated
  have hdim := h.finrank_cohomology_zero
  rw [finrank_cohomology_zero_eq_finrank_globalSections] at hdim
  have := Module.finite_of_finrank_eq_succ hdim
  refine ⟨hs, ?_⟩
  rw [LinearMap.finrank_ker_eq_sub_of_surjective _ hs, hdim]
  by_cases hp : p ∈ I.support
  · have hκ : Module.finrank k (ResidueField R) = 1 :=
      (f.finrank_residueField_stalk p (by
        ext c
        simp only [algebraMap_stalk_eq_baseRingToStalk, baseRingToStalk_apply, RingHom.comp_apply,
          baseRingToGlobalSections_apply, f, CommRingCat.hom_comp])).trans hr
    obtain ⟨⟨a⟩, ⟨b⟩, -⟩ := hI.residueExt_tensor_pushforwardSubscheme k L p hd hp
    rw [ite_eq_left hp, a.finrank_eq, b.finrank_eq, hκ, Nat.add_sub_cancel]
    exact ⟨rfl, rfl⟩
  · have := subsingleton_residueExt_tensor_pushforwardSubscheme_of_notMem k L p hp n
    have := subsingleton_residueExt_tensor_pushforwardSubscheme_of_notMem k L p hp (n + 1)
    simp only [ite_eq_right hp, Module.finrank_zero_of_subsingleton, tsub_zero, add_zero, and_self]

open scoped Classical in
/-- At a rational regular point, tensor evaluation is onto and has rank one
on the tree and zero elsewhere. The preceding Ext group accounts for the
dimension lost by the kernel on the tree. -/
theorem surjective_residueExtTensorEvaluation_and_finrank_of_residueDegree_eq_one
    (h : HasNonnegativeTreeDegree k L I d) (hI : I.IsEffectiveCartier)
    [IsRegularLocalRing R] (hd : ringKrullDim R = ↑(n + 1 : ℕ)) (hr : (X ↘ S).residueDegree p = 1)
    (D : InvertibleSheaf X)
    {η : Ext.{u} κ (of R (D.obj.presheaf.stalk p)) (n + 1)} (hη : η ≠ 0) :
    Function.Surjective (residueExtTensorEvaluation k p D.obj M η) ∧
    Module.finrank k (LinearMap.range (residueExtTensorEvaluation k p D.obj M η)) =
      (if p ∈ I.support then 1 else 0) ∧
    Module.finrank k (LinearMap.ker (residueExtTensorEvaluation k p D.obj M η)) =
      (if p ∈ I.support then d else d + 1) ∧
    Module.finrank k (LinearMap.ker (residueExtTensorEvaluation k p D.obj M η)) +
      Module.finrank k (residueExt k p (D.obj ⊗ M) n) = d + 1 := by
  obtain ⟨e⟩ := nonempty_linearEquiv_stalk_of_isInvertible D.obj p
  let a := TauCeti.extLinearEquivOfIso.{u} R (Iso.refl κ) e.symm.toModuleIso (n + 1)
  let t (i : ℕ) := residueExtEquivOfStalkEquiv k p (tensorStalkEquivOfLeft p D.obj M e.symm) i
  have ht (s : Γ(M, ⊤)) : t (n + 1) (residueExtTensorEvaluation k p D.obj M η s) =
      residueExtEvaluation k p M (a η) s :=
    residueExtEquivOfStalkEquiv_residueExtTensorEvaluation k p D.obj M η e.symm s
  obtain ⟨hs, hk, ha⟩ := h.surjective_residueExtEvaluation_and_finrank_ker hI hd hr
    ((map_ne_zero_iff a a.injective).mpr hη)
  have he : LinearMap.ker (residueExtTensorEvaluation k p D.obj M η) =
      LinearMap.ker (residueExtEvaluation k p M (a η)) := by
    ext s
    rw [LinearMap.mem_ker, LinearMap.mem_ker, ← ht,
      map_eq_zero_iff (t (n + 1)) (t (n + 1)).injective]
  refine ⟨?_, ?_, he ▸ hk, ?_⟩
  · intro y
    obtain ⟨s, hs⟩ := hs (t (n + 1) y)
    exact ⟨s, (t (n + 1)).injective ((ht s).trans hs)⟩
  · have hdim := h.finrank_cohomology_zero
    rw [finrank_cohomology_zero_eq_finrank_globalSections] at hdim
    have := Module.finite_of_finrank_eq_succ hdim
    have hr := (residueExtTensorEvaluation k p D.obj M η).finrank_range_add_finrank_ker
    rw [he, hk, hdim] at hr
    split_ifs at hr ⊢ <;> omega
  · rw [he, (t n).finrank_eq]
    exact ha

open scoped Classical in
/-- On a smooth variety over an algebraically closed field, composition
with any nonzero top class into a line bundle is onto at every closed point.
Its rank is one along the tree, even at a node, and zero off the tree.
The kernel and the preceding Ext group together have dimension `d + 1`. -/
theorem surjective_residueExtTensorEvaluation_and_finrank
    [IsAlgClosed k] [SmoothOfRelativeDimension (n + 1) (X ↘ S)]
    (h : HasNonnegativeTreeDegree k L I d) (hI : I.IsEffectiveCartier)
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
  exact h.surjective_residueExtTensorEvaluation_and_finrank_of_residueDegree_eq_one hI hd
    (f.residueDegree_eq_one_of_isClosed hp) D hη

end IdealSheafData.HasNonnegativeTreeDegree

end AlgebraicGeometry.Scheme
