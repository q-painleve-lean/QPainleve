/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Skyscraper.Ext.Target
public import QPainleve.AlgebraicGeometry.Modules.Stalk.Scalar
public import QPainleve.Algebra.Category.ModuleCat.Ext.ScalarTower
public import QPainleve.Algebra.Homology.DerivedCategory.Ext.Transport

/-! # Self-extensions of a point and of its residue field -/

public noncomputable section

open CategoryTheory CategoryTheory.Abelian

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (p : X)

local notation "R" => (X.presheaf.stalk p)
local notation "κ" => (IsLocalRing.ResidueField R)
local notation "P" => (skyscraperResidueField p)

open scoped ModuleCat.Algebra

local notation "K" => (ModuleCat.of R κ)

local notation "e" => (LinearEquiv.toModuleIso (skyscraperResidueFieldStalkLinearEquiv p))

/-- The stalk identifies the self-extensions of a point with those of its residue field. -/
def skyscraperResidueFieldSelfExtAddEquiv (n : ℕ) :
    Ext.{u} P P n ≃+ Ext.{u} K K n :=
  (AddEquiv.ofBijective _
    (mapExt_linearStalkFunctor_bijective_to_skyscraperResidueField p P n)).trans
      (TauCeti.extAddEquivOfIso e e n)

/-- The comparison takes the stalk and conjugates by the identification of the
skyscraper stalk with the residue field. -/
theorem skyscraperResidueFieldSelfExtAddEquiv_apply (n : ℕ) (a : Ext.{u} P P n) :
    skyscraperResidueFieldSelfExtAddEquiv p n a =
      (Ext.mk₀ (e).inv).comp
        ((a.mapExactFunctor (linearStalkFunctor p)).comp (Ext.mk₀ (e).hom) (add_zero n))
        (zero_add n) :=
  TauCeti.extAddEquivOfIso_apply e e n _

/-- Taking the stalk preserves the Yoneda product, including composition with
degree-zero endomorphisms on either side. -/
@[simp] theorem skyscraperResidueFieldSelfExtAddEquiv_comp {i j n : ℕ}
    (a : Ext.{u} P P i) (b : Ext.{u} P P j) (h : i + j = n) :
    skyscraperResidueFieldSelfExtAddEquiv p n (a.comp b h) =
      (skyscraperResidueFieldSelfExtAddEquiv p i a).comp
        (skyscraperResidueFieldSelfExtAddEquiv p j b) h := by
  change TauCeti.extAddEquivOfIso e e n
    ((a.comp b h).mapExactFunctor (linearStalkFunctor p)) = _
  rw [Ext.mapExactFunctor_comp]
  exact TauCeti.extAddEquivOfIso_comp e e e _ _ h

@[simp] theorem skyscraperResidueFieldSelfExtAddEquiv_mk₀_id :
    skyscraperResidueFieldSelfExtAddEquiv p 0 (Ext.mk₀ (𝟙 P)) = Ext.mk₀ (𝟙 K) := by
  erw [skyscraperResidueFieldSelfExtAddEquiv_apply, Ext.mapExactFunctor_mk₀,
    CategoryTheory.Functor.map_id, Ext.mk₀_id_comp, Ext.mk₀_comp_mk₀, Iso.inv_hom_id]

variable (k : Type u) [CommRing k] [X.Over (Spec (.of k))]

/-- The comparison on self-extensions is linear over the base ring. -/
def skyscraperResidueFieldSelfExtEquiv (n : ℕ) :
    Ext.{u} P P n ≃ₗ[k] Ext.{u} K K n := by
  let iso := (skyscraperResidueFieldStalkLinearEquiv p).toModuleIso
  refine (show Ext.{u} P P n ≃ₗ[k] Ext.{u} ((linearStalkFunctor p).obj P)
    ((linearStalkFunctor p).obj P) n from ?_).trans (TauCeti.extLinearEquivOfIso k iso iso n)
  refine { AddEquiv.ofBijective _
    (mapExt_linearStalkFunctor_bijective_to_skyscraperResidueField p P n) with
    map_smul' := ?_ }
  intro r a
  change (r • a).mapExactFunctor (linearStalkFunctor p) =
    r • a.mapExactFunctor (linearStalkFunctor p)
  rw [Ext.smul_eq_comp_mk₀, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.smul_eq_comp_mk₀]
  congr 2
  apply ModuleCat.hom_ext
  rw [linearStalkFunctor_map_hom, Hom.stalkₗ_smul, Hom.stalkₗ_id]
  rfl

@[simp] theorem skyscraperResidueFieldSelfExtEquiv_apply (n : ℕ) (a : Ext.{u} P P n) :
    skyscraperResidueFieldSelfExtEquiv p k n a = skyscraperResidueFieldSelfExtAddEquiv p n a := by
  rw [skyscraperResidueFieldSelfExtAddEquiv_apply]
  exact TauCeti.extLinearEquivOfIso_apply k e e n _

end AlgebraicGeometry.Scheme.Modules
