/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.Ext.RegularLocalRing.Basic
public import TauCeti.AlgebraicGeometry.Modules.BaseStalk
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

/-- At a regular point where the coefficient stalk is free of rank one, the top local
Ext is simple, so nonzero classes for tensor evaluation exist. All the
other local Ext groups vanish. -/
theorem isSimpleModule_ext_residueField_stalk_of_isFreeRankOne (D : X.Modules)
    (hD : Nonempty (D.presheaf.stalk p ≃ₗ[R] R))
    [IsRegularLocalRing R] (hd : ringKrullDim R = d) :
    IsSimpleModule R (Ext.{u} κ (of R (D.presheaf.stalk p)) d) ∧
    ∀ i : ℕ, i ≠ d → Subsingleton (Ext.{u} κ (of R (D.presheaf.stalk p)) i) := by
  obtain ⟨e⟩ := hD
  let a (i : ℕ) := TauCeti.extLinearEquivOfIso.{u} R (Iso.refl κ) e.toModuleIso i
  refine ⟨(a d).isSimpleModule_iff.mpr
    (IsRegularLocalRing.isSimpleModule_ext_residueField hd), fun i hi ↦ ?_⟩
  have := IsRegularLocalRing.subsingleton_ext_residueField_of_ne hd hi
  exact (a i).injective.subsingleton

/-- Ext from the residue field into the stalk of a sheaf, viewed as a
module over the base via the structure morphism. -/
abbrev residueExt (d : ℕ) : ModuleCat.{u} k :=
  (restrictScalars (X.baseRingToStalk k p)).obj (of R (Ext.{u} κ V d))

/-- Transport local Ext along an isomorphism of coefficient stalks. -/
def residueExtEquivOfStalkEquiv {A B : X.Modules}
    (e : A.presheaf.stalk p ≃ₗ[R] B.presheaf.stalk p) (i : ℕ) :
    residueExt k p A i ≃ₗ[k] residueExt k p B i :=
  ((restrictScalars (X.baseRingToStalk k p)).mapIso
    (TauCeti.extLinearEquivOfIso.{u} R (Iso.refl κ) e.toModuleIso i).toModuleIso).toLinearEquiv

theorem residueExtEquivOfStalkEquiv_apply {A B : X.Modules}
    (e : A.presheaf.stalk p ≃ₗ[R] B.presheaf.stalk p) (i : ℕ) (x : residueExt k p A i) :
    residueExtEquivOfStalkEquiv k p e i x =
      TauCeti.extLinearEquivOfIso R (Iso.refl κ) e.toModuleIso i x := by rfl

@[simp] theorem residueExtEquivOfStalkEquiv_refl (i : ℕ) :
    residueExtEquivOfStalkEquiv k p (A := M) (B := M) (LinearEquiv.refl R _) i =
      LinearEquiv.refl k _ := by
  ext x
  suffices ∀ z : Ext.{u} κ V i, TauCeti.extLinearEquivOfIso R (Iso.refl κ) (Iso.refl V) i z = z
    from this x
  simp

@[simp] theorem residueExtEquivOfStalkEquiv_trans {A B C : X.Modules}
    (e : A.presheaf.stalk p ≃ₗ[R] B.presheaf.stalk p)
    (f : B.presheaf.stalk p ≃ₗ[R] C.presheaf.stalk p) (i : ℕ) :
    (residueExtEquivOfStalkEquiv k p e i).trans (residueExtEquivOfStalkEquiv k p f i) =
      residueExtEquivOfStalkEquiv k p (e.trans f) i := by
  ext x
  suffices ∀ z : Ext.{u} κ (of R (A.presheaf.stalk p)) i,
      TauCeti.extLinearEquivOfIso R (Iso.refl κ) f.toModuleIso i
        (TauCeti.extLinearEquivOfIso R (Iso.refl κ) e.toModuleIso i z) =
      TauCeti.extLinearEquivOfIso R (Iso.refl κ) (e.trans f).toModuleIso i z from this x
  intro z
  simp only [TauCeti.extLinearEquivOfIso_apply, Iso.refl_inv, Ext.mk₀_id_comp,
    Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀]
  rfl

@[simp] theorem residueExtEquivOfStalkEquiv_apply_apply {A B C : X.Modules}
    (e : A.presheaf.stalk p ≃ₗ[R] B.presheaf.stalk p)
    (f : B.presheaf.stalk p ≃ₗ[R] C.presheaf.stalk p) (i : ℕ) (x : residueExt k p A i) :
    residueExtEquivOfStalkEquiv k p f i (residueExtEquivOfStalkEquiv k p e i x) =
      residueExtEquivOfStalkEquiv k p (e.trans f) i x :=
  DFunLike.congr_fun (residueExtEquivOfStalkEquiv_trans k p e f i) x

@[simp] theorem residueExtEquivOfStalkEquiv_symm {A B : X.Modules}
    (e : A.presheaf.stalk p ≃ₗ[R] B.presheaf.stalk p) (i : ℕ) :
    residueExtEquivOfStalkEquiv k p e.symm i = (residueExtEquivOfStalkEquiv k p e i).symm := by
  ext x
  apply (residueExtEquivOfStalkEquiv k p e i).injective
  rw [LinearEquiv.apply_symm_apply, residueExtEquivOfStalkEquiv_apply_apply,
    LinearEquiv.symm_trans_self, residueExtEquivOfStalkEquiv_refl, LinearEquiv.refl_apply]

variable (η : Ext.{u}
  (of (X.presheaf.stalk p) (X.presheaf.stalk p ⧸ maximalIdeal (X.presheaf.stalk p)))
  (of (X.presheaf.stalk p) (X.presheaf.stalk p)) d)

/-- Evaluation is linear in the extension class as well as in the section. -/
def residueExtEvaluationLinear (d : ℕ) :
    (restrictScalars (X.baseRingToStalk k p)).obj (of R (Ext.{u} κ (of R R) d)) →ₗ[k]
      Γ(M, ⊤) →ₗ[k] residueExt k p M d := by
  let x : (⊤ : X.Opens) := ⟨p, trivial⟩
  letI := M.moduleSectionStalk x
  letI : Algebra k Γ(X, ⊤) := X.algebraOfOver k ⊤
  have : IsScalarTower k Γ(X, ⊤) Γ(M, ⊤) :=
    IsScalarTower.of_algebraMap_smul fun c s ↦
      (base_smul_globalSections_eq_baseRingToStructurePresheaf_smul k X M c s).symm
  have := M.isScalarTower_base_section_moduleStalk k x
  let e : V ≃ₗ[R] Ext.{u} (of R R) V 0 :=
    (homSelfLinearEquiv R V).symm.trans Ext.linearEquiv₀.symm
  let b := Ext.bilinearCompOfLinear R κ (of R R) V d 0 d (add_zero d)
  exact LinearMap.lcomp k _ ((M.germₗ x).restrictScalars k) ∘ₗ
    restrictScalarsBilinear (X.baseRingToStalk k p) (b.compl₂ e.toLinearMap)

/-- Push a local extension class along the germ of a global section. -/
def residueExtEvaluation : Γ(M, ⊤) →ₗ[k] residueExt k p M d :=
  residueExtEvaluationLinear k p M d η

theorem residueExtEvaluation_apply (s : Γ(M, ⊤)) :
    residueExtEvaluation k p M η s =
      η.extSectionMap V (M.presheaf.germ ⊤ p trivial s) := by
  let x : (⊤ : X.Opens) := ⟨p, trivial⟩
  let e : V ≃ₗ[R] Ext.{u} (of R R) V 0 :=
    (homSelfLinearEquiv R V).symm.trans Ext.linearEquiv₀.symm
  unfold residueExtEvaluation residueExtEvaluationLinear
  dsimp only [LinearMap.comp_apply, LinearMap.lcomp_apply]
  erw [restrictScalarsBilinear_apply]
  change η.comp (e (M.germₗ x s)) (add_zero d) = _
  unfold e
  erw [LinearEquiv.trans_apply, Ext.linearEquiv₀_symm_apply, homSelfLinearEquiv_symm_apply,
    M.germₗ_apply, Ext.extSectionMap_apply]

@[simp] theorem residueExtEvaluationLinear_apply :
    residueExtEvaluationLinear k p M d η = residueExtEvaluation k p M η := by rfl

variable [IsRegularLocalRing (X.presheaf.stalk p)]
  (hd : ringKrullDim (X.presheaf.stalk p) = d) (hη : η ≠ 0)

include hd hη

/-- The nonzero top class identifies the fiber of the stalk with top local Ext. -/
def fiberEquivResidueExt (hd : ringKrullDim R = d) (hη : η ≠ 0) :
    (V ⧸ (maximalIdeal R • ⊤ : Submodule R V)) ≃ₗ[R] Ext.{u} κ V d :=
  (IsRegularLocalRing.exists_fiberEquivExt hd hη V).choose

@[simp] theorem fiberEquivResidueExt_mk (x : M.presheaf.stalk p) :
    fiberEquivResidueExt p M η hd hη (Submodule.Quotient.mk x) = η.extSectionMap V x :=
  (IsRegularLocalRing.exists_fiberEquivExt hd hη V).choose_spec x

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
theorem mem_ker_residueExtEvaluation_iff (s : Γ(M, ⊤)) :
    s ∈ LinearMap.ker (residueExtEvaluation k p M η) ↔
      M.presheaf.germ ⊤ p trivial s ∈
        (maximalIdeal R • (⊤ : Submodule R (M.presheaf.stalk p))) := by
  rw [LinearMap.mem_ker, residueExtEvaluation_apply]
  change η.extSectionMap V (M.presheaf.germ ⊤ p trivial s) = (0 : Ext.{u} κ V d) ↔ _
  erw [← LinearMap.mem_ker, (IsRegularLocalRing.surjective_extSectionMap_and_ker_eq hd hη V).2]

/-- If global functions realize every residue value and the germs of global
sections span the stalk, evaluation onto top local Ext is surjective. -/
theorem surjective_residueExtEvaluation
    (hv : Function.Surjective (X.Γevaluation p))
    (hs : Submodule.span R (Set.range (M.presheaf.germ ⊤ p trivial)) = ⊤) :
    Function.Surjective (residueExtEvaluation k p M η) := by
  obtain ⟨hsurj, hker⟩ := IsRegularLocalRing.surjective_extSectionMap_and_ker_eq hd hη V
  let F := η.extSectionMap V
  let g := M.presheaf.germ ⊤ p trivial
  let f := F.toAddMonoidHom.comp g.hom
  have hspan : Submodule.span R (Set.range f) = ⊤ := by
    have h := Submodule.span_range_eq_span_range_comp_of_span_eq_top (S := R) hs F
    rw [Set.range_eq_univ.mpr hsurj, Submodule.span_univ] at h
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
