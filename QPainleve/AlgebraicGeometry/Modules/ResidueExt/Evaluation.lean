/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.ResidueExt.Basic
public import QPainleve.AlgebraicGeometry.Modules.Stalk.Germ
import Mathlib.RingTheory.LocalRing.Module
import TauCeti.LinearAlgebra.Span.Basic
import TauCeti.Algebra.Category.ModuleCat.SpanSingleton
import QPainleve.Algebra.Category.ModuleCat.RestrictScalars

/-!
# Evaluating a point Ext class on global sections

At a regular point of local dimension `d`, a nonzero class of degree `d`
from the residue field to the local ring identifies evaluation with
taking the germ modulo the maximal ideal.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Abelian IsLocalRing ModuleCat
open AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (k : Type u) [CommRing k] [X.Over (Spec (.of k))]
    (p : X) (M : X.Modules) {d : ℕ}

local notation "R" => (X.presheaf.stalk p)
local notation "κ" => (of R (R ⧸ maximalIdeal R))
local notation "V" => (of R (M.presheaf.stalk p))

variable (η : Ext.{u}
  (of (X.presheaf.stalk p) (X.presheaf.stalk p ⧸ maximalIdeal (X.presheaf.stalk p)))
  (of (X.presheaf.stalk p) (X.presheaf.stalk p)) d)

/-- Evaluation is linear in the extension class as well as in the section. -/
def residueExtEvaluationLinear (d : ℕ) :
    (restrictScalars (X.baseRingToStalk k p)).obj (of R (Ext.{u} κ (of R R) d)) →ₗ[k]
      Γ(M, ⊤) →ₗ[k] residueExt k p M d := by
  let e : V ≃ₗ[R] Ext.{u} (of R R) V 0 :=
    (homSelfLinearEquiv R V).symm.trans Ext.linearEquiv₀.symm
  let b := Ext.bilinearCompOfLinear R κ (of R R) V d 0 d (add_zero d)
  exact LinearMap.lcomp k _ (M.globalGerm k p) ∘ₗ
    restrictScalarsBilinear (X.baseRingToStalk k p) (b.compl₂ e.toLinearMap)

/-- Push a local extension class along the germ of a global section. -/
def residueExtEvaluation : Γ(M, ⊤) →ₗ[k] residueExt k p M d :=
  residueExtEvaluationLinear k p M d η

theorem residueExtEvaluation_apply (s : Γ(M, ⊤)) :
    residueExtEvaluation k p M η s =
      η.extSectionMap V (M.presheaf.germ ⊤ p trivial s) := by
  let e : V ≃ₗ[R] Ext.{u} (of R R) V 0 :=
    (homSelfLinearEquiv R V).symm.trans Ext.linearEquiv₀.symm
  unfold residueExtEvaluation residueExtEvaluationLinear
  dsimp only [LinearMap.comp_apply, LinearMap.lcomp_apply]
  erw [restrictScalarsBilinear_apply]
  change η.comp (e (M.globalGerm k p s)) (add_zero d) = _
  unfold e
  erw [LinearEquiv.trans_apply, Ext.linearEquiv₀_symm_apply, homSelfLinearEquiv_symm_apply,
    M.globalGerm_apply, Ext.extSectionMap_apply]

@[simp] theorem residueExtEvaluationLinear_apply :
    residueExtEvaluationLinear k p M d η = residueExtEvaluation k p M η := by rfl

variable [IsRegularLocalRing (X.presheaf.stalk p)]
  (hd : ringKrullDim (X.presheaf.stalk p) = d) (hη : η ≠ 0)

include hd hη

/-- The nonzero top class identifies the fiber of the stalk with top local Ext. -/
def fiberEquivResidueExt (hd : ringKrullDim R = d) (hη : η ≠ 0) :
    (V ⧸ (maximalIdeal R • ⊤ : Submodule R V)) ≃ₗ[R] Ext.{u} κ V d :=
  IsRegularLocalRing.fiberEquivExt hd hη V

@[simp] theorem fiberEquivResidueExt_mk (x : M.presheaf.stalk p) :
    fiberEquivResidueExt p M η hd hη (Submodule.Quotient.mk x) = η.extSectionMap V x :=
  IsRegularLocalRing.fiberEquivExt_mk hd hη V x

/-- The inverse comparison recovers the fiber coordinate of a pushed class. -/
@[simp↓] theorem fiberEquivResidueExt_symm_extSectionMap (x : M.presheaf.stalk p) :
    (fiberEquivResidueExt p M η hd hη).symm (η.extSectionMap V x) =
      Submodule.Quotient.mk x :=
  (LinearEquiv.symm_apply_eq _).mpr (fiberEquivResidueExt_mk p M η hd hη x).symm

/-- Evaluation factors through the class of the germ in the fiber. -/
theorem residueExtEvaluation_eq_fiberEquivResidueExt (s : Γ(M, ⊤)) :
    residueExtEvaluation k p M η s =
      fiberEquivResidueExt p M η hd hη
        (Submodule.Quotient.mk (M.presheaf.germ ⊤ p trivial s)) := by
  rw [residueExtEvaluation_apply, fiberEquivResidueExt_mk]

/-- The kernel consists exactly of sections whose germ vanishes in the fiber. -/
@[simp↓] theorem mem_ker_residueExtEvaluation_iff (s : Γ(M, ⊤)) :
    s ∈ LinearMap.ker (residueExtEvaluation k p M η) ↔
      M.presheaf.germ ⊤ p trivial s ∈
        (maximalIdeal R • (⊤ : Submodule R (M.presheaf.stalk p))) := by
  rw [LinearMap.mem_ker, residueExtEvaluation_apply]
  change η.extSectionMap V (M.presheaf.germ ⊤ p trivial s) = (0 : Ext.{u} κ V d) ↔ _
  erw [← LinearMap.mem_ker, (IsRegularLocalRing.surjective_extSectionMap_and_ker_eq hd hη V).2]

/-- If global functions realize every residue value and the germs of global
sections span the fiber, evaluation onto top local Ext is surjective. -/
theorem surjective_residueExtEvaluation
    (hv : Function.Surjective (X.Γevaluation p))
    (hs : (Submodule.span R (Set.range (M.presheaf.germ ⊤ p trivial))).map
      (Submodule.mkQ (maximalIdeal R • ⊤ : Submodule R (M.presheaf.stalk p))) = ⊤) :
    Function.Surjective (residueExtEvaluation k p M η) := by
  obtain ⟨-, hker⟩ := IsRegularLocalRing.surjective_extSectionMap_and_ker_eq hd hη V
  let F := η.extSectionMap V
  let g := M.presheaf.germ ⊤ p trivial
  let f := F.toAddMonoidHom.comp g.hom
  have hspan : Submodule.span R (Set.range f) = ⊤ := by
    rw [Submodule.map_span, ← Set.range_comp] at hs
    let e := fiberEquivResidueExt p M η hd hη
    have h := Submodule.span_range_eq_span_range_comp_of_span_eq_top (S := R) hs e.toLinearMap
    rw [Set.range_eq_univ.mpr (show Function.Surjective e.toLinearMap from
      e.surjective), Submodule.span_univ] at h
    have he : ⇑f = e.toLinearMap ∘
        (Submodule.mkQ (maximalIdeal R • ⊤ : Submodule R (M.presheaf.stalk p)) ∘ g) :=
      funext fun s ↦ (fiberEquivResidueExt_mk p M η hd hη (g s)).symm
    rw [he]
    exact h.symm
  have hclosed : ∀ r : R, ∀ x ∈ Set.range f, r • x ∈ Set.range f := by
    rintro r _ ⟨s, rfl⟩
    obtain ⟨a, ha⟩ := hv (X.residue p r)
    have hm : X.presheaf.germ ⊤ p trivial a - r ∈ maximalIdeal R := by
      rw [← residue_eq_zero_iff, map_sub, sub_eq_zero]
      exact ha
    refine ⟨a • s, ?_⟩
    change F (g (a • s)) = r • F (g s)
    dsimp only [g, F]
    erw [germ_smul M p ⊤ trivial, ← _root_.map_smul (η.extSectionMap V) r, ← sub_eq_zero,
      ← map_sub, ← sub_smul, ← LinearMap.mem_ker, hker]
    exact Submodule.smul_mem_smul hm Submodule.mem_top
  have h := Submodule.span_eq_addSubgroupClosure_of_smul_mem hclosed
  rw [hspan, ← AddMonoidHom.coe_range, AddSubgroup.closure_eq] at h
  have hf : Function.Surjective f := AddMonoidHom.range_eq_top.mp h.symm
  intro y
  obtain ⟨s, hs⟩ := hf y
  exact ⟨s, (residueExtEvaluation_apply k p M η s).trans hs⟩

/-- At a finite stalk, surjectivity detects generation by global sections. -/
theorem span_germ_eq_top_of_surjective_residueExtEvaluation
    [Module.Finite R (M.presheaf.stalk p)]
    (hs : Function.Surjective (residueExtEvaluation k p M η)) :
    Submodule.span R (Set.range (M.presheaf.germ ⊤ p trivial)) = ⊤ := by
  rw [← IsLocalRing.map_mkQ_eq_top, Submodule.map_span]
  apply top_unique
  intro q _
  obtain ⟨s, hs⟩ := hs (fiberEquivResidueExt p M η hd hη q)
  refine Submodule.subset_span ⟨_, Set.mem_range_self s, ?_⟩
  apply (fiberEquivResidueExt p M η hd hη).injective
  rw [residueExtEvaluation_eq_fiberEquivResidueExt k p M η hd hη] at hs
  exact hs

end AlgebraicGeometry.Scheme.Modules
