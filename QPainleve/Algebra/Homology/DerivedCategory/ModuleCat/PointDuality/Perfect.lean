/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.TraceDuality.Shift
public import QPainleve.CategoryTheory.Triangulated.TraceDuality.Thick
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.PointDuality.Generator
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Perfect.Generation
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Point duality over a regular local ring

Let `P` be the residue field in degree zero over a regular local ring of
dimension `d`. A nonzero residue-valued trace on its top self-Ext gives a
natural duality in complementary degrees. For finite residue extensions
there is also a duality over the base field. Neither a base field nor a
choice of trace occurs in the vanishing criterion.
-/

public section

open CategoryTheory CategoryTheory.Abelian IsLocalRing ModuleCat DerivedCategory
open CategoryTheory.Linear TauCeti.DerivedDeRham
open scoped ModuleCat.Algebra

universe u w

namespace IsRegularLocalRing

variable {R : Type u} [CommRing R] [IsRegularLocalRing R]
  {k : Type*} [Field k] [Algebra k R]
  [HasDerivedCategory.{w} (ModuleCat.{u} R)] {d : ℕ}

local notation "κ" => ResidueField R
local notation "P" => (Functor.obj (singleFunctor (ModuleCat R) 0) (of R κ))

variable (hd : ringKrullDim R = d)
include hd

/-- A nonzero trace exists without a rationality or separability hypothesis. -/
theorem exists_trace_ne_zero (k : Type*) [Field k] [Algebra k R] :
    ∃ τ : Module.Dual k (P ⟶ (P)⟦(d : ℤ)⟧), τ ≠ 0 := by
  obtain ⟨e⟩ := nonempty_linearEquiv_ext_residueField_quotient hd le_rfl
  have : Nontrivial (Ext.{u} (of R κ) (of R κ) d) := e.toEquiv.nontrivial
  have := (Ext.homEquiv.{w, u} (X := of R κ) (Y := of R κ) (n := d)).symm.nontrivial
  exact exists_ne 0

variable {K : DerivedCategory (ModuleCat.{u} R)}

/-- Every nonzero trace induces a perfect pairing on perfect complexes. -/
theorem hasTraceDuality_of_isPerfect [Module.Finite k κ]
    {τ : Module.Dual k (P ⟶ (P)⟦(d : ℤ)⟧)} (hτ : τ ≠ 0) (hK : IsPerfect R K) :
    hasTraceDuality τ K :=
  (hasTraceDuality τ).prop_of_isPerfect (hasTraceDuality_regularModule hd hτ) hK

omit hd in
private theorem maximalIdeal_smul_hom_eq_zero (X : DerivedCategory (ModuleCat.{u} R))
    (r : R) (hr : r ∈ maximalIdeal R) (f : P ⟶ X) : r • f = 0 := by
  have he : r • 𝟙 (of R κ) = 0 := by
    ext x
    change r • (x : κ) = 0
    rw [Algebra.smul_def]
    change residue R r * x = 0
    rw [(residue_eq_zero_iff r).mpr hr, zero_mul]
  have hid : r • 𝟙 P = 0 := by
    simpa using congrArg (singleFunctor (ModuleCat R) 0).map he
  rw [← Category.id_comp f, ← Linear.smul_comp, hid, Limits.zero_comp]

/-- Every nonzero residue-valued trace induces duality, including in mixed characteristic. -/
theorem hasTraceDuality_residueField_of_isPerfect
    {τ : (P ⟶ (P)⟦(d : ℤ)⟧) →ₗ[R] κ} (hτ : τ ≠ 0) (hK : IsPerfect R K) :
    hasTraceDuality τ K := by
  have : ∀ X : DerivedCategory (ModuleCat.{u} R), IsSemisimpleModule R (P ⟶ X) :=
    fun X ↦ isSemisimpleModule_of_maximalIdeal_smul_eq_zero (maximalIdeal_smul_hom_eq_zero X)
  exact (hasTraceDuality τ).prop_of_isPerfect (hasTraceDuality_regularModule_residueField hd hτ) hK

/-- Vanishing in complementary degrees over an arbitrary regular local ring. -/
theorem subsingleton_hom_shift_residueField_iff (hK : IsPerfect R K) (n : ℤ) :
    Subsingleton (K ⟶ (P)⟦n⟧) ↔ Subsingleton (P ⟶ K⟦(d : ℤ) - n⟧) := by
  obtain ⟨e⟩ := nonempty_linearEquiv_ext_residueField_quotient hd le_rfl
  let t : (P ⟶ (P)⟦(d : ℤ)⟧) ≃ₗ[R] κ := Ext.homLinearEquiv.symm.trans e
  have ht : t.toLinearMap ≠ 0 := by
    intro h
    obtain ⟨x, hx⟩ := t.surjective 1
    exact zero_ne_one ((LinearMap.congr_fun h x).symm.trans hx)
  let a := (hasTraceDuality_residueField_of_isPerfect hd ht hK).homShiftEquivDual n
  exact a.toEquiv.subsingleton_congr.trans
    (subsingleton_linearMap_residueField_iff (maximalIdeal_smul_hom_eq_zero _))

end IsRegularLocalRing
