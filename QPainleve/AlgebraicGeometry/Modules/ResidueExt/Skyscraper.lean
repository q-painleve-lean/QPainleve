/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

import QPainleve.Algebra.Category.ModuleCat.Ext.ScalarTower
import QPainleve.Algebra.Homology.DerivedCategory.Ext.Transport
public import QPainleve.AlgebraicGeometry.Modules.Ext.Skyscraper
public import QPainleve.AlgebraicGeometry.Modules.ResidueExt.Basic
public import QPainleve.AlgebraicGeometry.Modules.Stalk.Scalar

/-! # Base linearity of the closed point Ext comparison -/

public noncomputable section

open CategoryTheory CategoryTheory.Abelian

universe u

namespace AlgebraicGeometry.Scheme.Modules

open scoped ModuleCat.Algebra

variable {X : Scheme.{u}} (k : Type u) [CommRing k] [X.Over (Spec (.of k))]

variable [IsLocallyNoetherian X] {x : X} (hx : IsClosed ({x} : Set X))
  (M : X.Modules) [M.IsQuasicoherent]

/-- The comparison of Ext from a closed point with local residue field Ext
is linear over the base ring. -/
def skyscraperResidueFieldExtLinearEquiv (n : ℕ) :
    Ext.{u} (skyscraperResidueField x) M n ≃ₗ[k] residueExt k x M n where
  __ := skyscraperResidueFieldExtAddEquiv hx M n
  map_smul' r a := by
    change skyscraperResidueFieldExtAddEquiv hx M n (r • a) =
      X.baseRingToStalk k x r • skyscraperResidueFieldExtAddEquiv hx M n a
    let e := (skyscraperResidueFieldStalkLinearEquiv x).toModuleIso
    let V := (linearStalkFunctor x).obj M
    have := Ext.isScalarTower_moduleCat.{u, u, u} k (M := V)
      (N := ModuleCat.of (X.presheaf.stalk x) (IsLocalRing.ResidueField (X.presheaf.stalk x))) n
    have he := TauCeti.extAddEquivOfIso_smul e (Iso.refl V) n r
      (a.mapExactFunctor (linearStalkFunctor x))
    erw [← IsScalarTower.algebraMap_smul (X.presheaf.stalk x) r
      (TauCeti.extAddEquivOfIso e (Iso.refl V) n _), algebraMap_stalk_eq_baseRingToStalk] at he
    erw [TauCeti.extAddEquivOfIso_apply, TauCeti.extAddEquivOfIso_apply, Iso.refl_hom,
      Ext.comp_mk₀_id, Ext.comp_mk₀_id] at he
    rw [skyscraperResidueFieldExtAddEquiv_apply, skyscraperResidueFieldExtAddEquiv_apply,
      Functor.mapExactFunctor_smul]
    exact he

/-- The linear comparison has the same underlying map as the additive comparison. -/
@[simp] theorem skyscraperResidueFieldExtLinearEquiv_apply (n : ℕ)
    (a : Ext.{u} (skyscraperResidueField x) M n) :
    skyscraperResidueFieldExtLinearEquiv k hx M n a =
      skyscraperResidueFieldExtAddEquiv hx M n a := by rfl

section Derived

open DerivedCategory

universe v

variable [HasDerivedCategory.{v} X.Modules] {p : X} (hp : IsClosed {p})
  (N : X.Modules) [N.IsQuasicoherent]

local notation "F" => (singleFunctor X.Modules (0 : ℤ))
local notation "P" => (Functor.obj F (skyscraperResidueField p))

/-- The derived morphism space out of a closed point is computed on its stalk. -/
noncomputable def skyscraperResidueFieldHomShiftLinearEquiv (i : ℕ) :
    (P ⟶ ((F).obj N)⟦(i : ℤ)⟧) ≃ₗ[k] residueExt k p N i :=
  Ext.homLinearEquiv.symm.trans (skyscraperResidueFieldExtLinearEquiv k hp N i)

@[simp] theorem skyscraperResidueFieldHomShiftLinearEquiv_hom {i : ℕ}
    (a : Ext.{u} (skyscraperResidueField p) N i) :
    skyscraperResidueFieldHomShiftLinearEquiv k hp N i a.hom =
      skyscraperResidueFieldExtLinearEquiv k hp N i a := by
  exact congrArg (skyscraperResidueFieldExtLinearEquiv k hp N i)
    ((Ext.homLinearEquiv.{v, u} (R := k)).symm_apply_apply a)

end Derived

end AlgebraicGeometry.Scheme.Modules
