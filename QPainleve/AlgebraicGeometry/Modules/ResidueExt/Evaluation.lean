/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.Ext.RegularLocalRing
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import TauCeti.AlgebraicGeometry.Modules.Stalk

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

variable (η : Ext.{u}
  (of (X.presheaf.stalk p) (X.presheaf.stalk p ⧸ maximalIdeal (X.presheaf.stalk p)))
  (of (X.presheaf.stalk p) (X.presheaf.stalk p)) d)

/-- Push a local extension class along the germ of a global section. -/
def residueExtEvaluation : Γ(M, ⊤) →ₗ[k] residueExt k p M d where
  toFun s := η.extSectionMap V (M.presheaf.germ ⊤ p trivial s)
  map_add' s t := by simp only [map_add]; rfl
  map_smul' c s := by
    erw [base_smul_globalSections, germ_smul M p ⊤ trivial, _root_.map_smul]
    erw [← Scheme.baseRingToStalk_apply k X p c]
    rfl

theorem residueExtEvaluation_apply (s : Γ(M, ⊤)) :
    residueExtEvaluation k p M η s =
      η.extSectionMap V (M.presheaf.germ ⊤ p trivial s) := by rfl

variable [IsRegularLocalRing (X.presheaf.stalk p)]
  (hd : ringKrullDim (X.presheaf.stalk p) = d) (hη : η ≠ 0)

include hd hη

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
  intro y
  obtain ⟨x, hx⟩ := (IsRegularLocalRing.surjective_extSectionMap_and_ker_eq hd hη V).1
    (show Ext.{u} κ V d from y)
  suffices ∃ s : Γ(M, ⊤), η.extSectionMap V (M.presheaf.germ ⊤ p trivial s) =
      η.extSectionMap V x from by
    obtain ⟨s, hs⟩ := this
    exact ⟨s, hs.trans hx⟩
  have hx' : x ∈ Submodule.span R (Set.range (M.presheaf.germ ⊤ p trivial)) := by
    rw [hs]; exact Submodule.mem_top
  clear hx
  induction hx' using Submodule.span_induction with
  | mem x hx => obtain ⟨s, rfl⟩ := hx; exact ⟨s, rfl⟩
  | zero => exact ⟨0, by rw [map_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    exact ⟨s + t, by erw [map_add, map_add, hs, ht, map_add]⟩
  | smul r x _ hx =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨a, ha⟩ := hv (X.residue p r)
    have hm : X.presheaf.germ ⊤ p trivial a - r ∈ maximalIdeal R := by
      rw [← residue_eq_zero_iff, map_sub, sub_eq_zero]
      exact ha
    refine ⟨a • s, ?_⟩
    erw [germ_smul M p ⊤ trivial, _root_.map_smul, hs, ← _root_.map_smul,
      ← sub_eq_zero, ← map_sub, ← sub_smul, ← LinearMap.mem_ker,
      (IsRegularLocalRing.surjective_extSectionMap_and_ker_eq hd hη V).2]
    exact Submodule.smul_mem_smul hm Submodule.mem_top

/-- At a finite stalk, surjectivity detects generation by global sections. -/
theorem span_germ_eq_top_of_surjective_residueExtEvaluation
    [Module.Finite R (M.presheaf.stalk p)]
    (hs : Function.Surjective (residueExtEvaluation k p M η)) :
    Submodule.span R (Set.range (M.presheaf.germ ⊤ p trivial)) = ⊤ := by
  apply top_unique
  apply Submodule.le_of_le_smul_of_le_jacobson Module.Finite.fg_top
    (I := maximalIdeal R) (ringJacobson_eq_maximalIdeal R).ge
  intro x _
  obtain ⟨s, hs⟩ := hs (η.extSectionMap V x)
  refine Submodule.mem_sup.mpr ⟨_, Submodule.subset_span (Set.mem_range_self s),
    x - M.presheaf.germ ⊤ p trivial s, ?_, add_sub_cancel _ _⟩
  erw [← (IsRegularLocalRing.surjective_extSectionMap_and_ker_eq hd hη V).2,
    LinearMap.mem_ker, map_sub, sub_eq_zero]
  exact hs.symm

end AlgebraicGeometry.Scheme.Modules
