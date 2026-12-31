/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Action.Basic
public import Mathlib.AlgebraicGeometry.Modules.Tilde
import QPainleve.AlgebraicGeometry.LineBundle.LocalRing
import QPainleve.AlgebraicGeometry.Modules.Filtration.Action.Product
import QPainleve.Algebra.Category.ModuleCat.Subobject
import TauCeti.Algebra.Module.Submodule.Map

/-! # Transport of subobjects by a trivialized weight -/

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open CategoryTheory.Mod (operator weightAction)
open scoped CategoryTheory.Obj
open CategoryTheory.Subobject
open TauCeti TauCeti.AlgebraicGeometry

universe u v

namespace AlgebraicGeometry.Scheme.Modules.Filtration.Action

section

variable {Y : Scheme.{u}} {R : Type*} [Ring R] (G : Y.Modules ⥤ ModuleCat.{v} R)
    {A L : Y.Modules} [MonObj A] (W : Mod Y.Modules A) (j : L ⟶ A)
    [IsIso (weightAction (Mod.regular A) j)]

local notation "V" U:arg => LinearMap.range (ModuleCat.Hom.hom (CategoryTheory.Functor.map G
  (Subobject.arrow U)))

/-- A trivialization of the weight yields one automorphism carrying every
subobject range to its action image and preserving every invariant submodule. -/
theorem exists_equiv_actionImage (e : 𝟙_ Y.Modules ≅ L) :
    ∃ T : G.obj W.X ≃ₗ[R] G.obj W.X,
      (∀ U : Subobject W.X, (V U).map T.toLinearMap = V (actionImage W j U)) ∧
      ∀ S : Submodule R (G.obj W.X),
        (∀ a, S ∈ Module.End.invtSubmodule (G.map (operator W a)).hom) →
          S.map T.toLinearMap = S := by
  let c := e.hom ≫ j
  have : IsIso (operator (Mod.regular A) c) := CategoryTheory.Mod.isIso_operator_of_weight _ j e.hom
  have : IsIso (operator W c) := CategoryTheory.Mod.isIso_operator_of_regular _ c
  obtain ⟨z, hz⟩ := CategoryTheory.Mod.exists_inverse_section c
  let a := asIso (operator W c)
  let T := (G.mapIso a).toLinearEquiv
  refine ⟨T, ?_, ?_⟩
  · intro U
    have he : Subobject.mapIsoToOrderIso a U = actionImage W j U := by
      rw [Subobject.mapIsoToOrderIso_apply, ← Subobject.exists_iso_map]
      change (Subobject.exists (operator W c)).obj _ = _
      rw [← actionImage_section]
      exact actionImage_congr _ (imageSubobject_comp_eq_of_epi e.hom j) _
    rw [← he, CategoryTheory.Functor.range_map_mapIsoToOrderIso]
    rfl
  · intro S hs
    refine le_antisymm (Submodule.map_le_iff_le_comap.mpr (hs c)) ?_
    intro x hx
    refine ⟨_, hs z hx, ?_⟩
    change (G.map (operator W z) ≫ G.map (operator W c)) x = x
    rw [← CategoryTheory.Functor.map_comp, (hz W).1, CategoryTheory.Functor.map_id]
    rfl

/-- The same transport restricts to any invariant submodule. -/
theorem exists_equiv_actionImage_of_invariant (e : 𝟙_ Y.Modules ≅ L)
    {S : Submodule R (G.obj W.X)}
    (hs : ∀ a, S ∈ Module.End.invtSubmodule (G.map (operator W a)).hom) :
    ∃ T : S ≃ₗ[R] S, ∀ U : Subobject W.X,
      ((V U).comap S.subtype).map T.toLinearMap = (V (actionImage W j U)).comap S.subtype := by
  obtain ⟨T, ht, hS⟩ := exists_equiv_actionImage G W j e
  exact ⟨T.ofSubmodules S S (hS S hs), fun U ↦
    T.map_comap_subtype_ofSubmodules (hS S hs) (ht U)⟩

end

variable {K : Type u} [CommRing K] [IsLocalRing K] {I : Type*}

local notation "Y₀" => Spec (CommRingCat.of K)
local notation "G" => moduleSpecΓFunctor (R := CommRingCat.of K)

variable {A L : (Spec (.of K)).Modules} [MonObj A] (W : Mod (Spec (.of K)).Modules A)
    (j : L ⟶ A) {F : I → ℤ → Subobject W.X} {w : I → ℤ}
    (h : ∀ i k, actionImage W j (F i k) = F i (k + w i))

local notation "Fₛ" => fun i k ↦
  LinearMap.range (ModuleCat.Hom.hom (CategoryTheory.Functor.map G (Subobject.arrow (F i k))))

include h

/-- Over a local ring each weight line gives a simultaneous shift preserving every
invariant submodule. Only the regular action is required to be invertible. -/
theorem exists_shift
    [SheafOfModules.isInvertible (Y₀) L] [IsIso (weightAction (Mod.regular A) j)] :
    ∃ T : (G).obj W.X ≃ₗ[K] (G).obj W.X,
      (∀ i k, ((Fₛ) i k).map T.toLinearMap = (Fₛ) i (k + w i)) ∧
      ∀ S : Submodule K ((G).obj W.X),
        (∀ a, S ∈ Module.End.invtSubmodule ((G).map (operator W a)).hom) →
          S.map T.toLinearMap = S := by
  obtain ⟨e⟩ := nonempty_iso_unit_of_isInvertible L
  obtain ⟨T, ht, hS⟩ := exists_equiv_actionImage (G) W j e.symm
  refine ⟨T, ?_, hS⟩
  intro i k
  dsimp only
  rw [← h i k]
  exact ht (F i k)

/-- A single shift works simultaneously on all rays of the induced filtration. -/
theorem exists_shift_of_invariant
    {S : Submodule K ((G).obj W.X)}
    (hs : ∀ a, S ∈ Module.End.invtSubmodule ((G).map (operator W a)).hom)
    [SheafOfModules.isInvertible (Y₀) L]
    [IsIso (weightAction (Mod.regular A) j)] :
    ∃ T : S ≃ₗ[K] S, ∀ i k, (((Fₛ) i k).comap S.subtype).map T.toLinearMap =
      ((Fₛ) i (k + w i)).comap S.subtype := by
  obtain ⟨e⟩ := nonempty_iso_unit_of_isInvertible L
  obtain ⟨T, ht⟩ := exists_equiv_actionImage_of_invariant (G) W j e.symm hs
  refine ⟨T, ?_⟩
  intro i k
  dsimp only
  rw [← h i k]
  exact ht (F i k)

end AlgebraicGeometry.Scheme.Modules.Filtration.Action
