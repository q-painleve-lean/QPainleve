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
dimension `d`. Any nonzero functional on its top self-Ext gives a natural
duality between maps into `P[n]` and maps from `P` into the complementary
shift of a perfect complex. The vanishing test needs no choice of functional.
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

/-- Vanishing of maps to the point is equivalent to vanishing of maps
from the point in complementary degree. -/
theorem subsingleton_hom_shift_residueField_iff (k : Type*) [Field k] [Algebra k R]
    [Module.Finite k κ] (hK : IsPerfect R K) (n : ℤ) :
    Subsingleton (K ⟶ (P)⟦n⟧) ↔ Subsingleton (P ⟶ K⟦(d : ℤ) - n⟧) := by
  obtain ⟨τ, hτ⟩ := exists_trace_ne_zero hd k
  let e := (hasTraceDuality_of_isPerfect hd hτ hK).homShiftEquivDual n
  exact e.toEquiv.subsingleton_congr.trans (Module.subsingleton_dual_iff k)

end IsRegularLocalRing
