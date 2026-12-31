/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Action.Basic
public import QPainleve.AlgebraicGeometry.Modules.Point
import QPainleve.AlgebraicGeometry.LineBundle.Field
import QPainleve.AlgebraicGeometry.Modules.Filtration.Action.Product
import QPainleve.Algebra.Category.ModuleCat.Subobject
import TauCeti.Algebra.Module.Submodule.Map

/-! # Shifts of homogeneous filtrations at a field point -/

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open CategoryTheory.Mod (operator weightAction)
open scoped CategoryTheory.Obj
open CategoryTheory.Subobject
open TauCeti TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

open Action

variable {K : Type u} [Field K] {I : Type*}

local notation "Y₀" => Spec (CommRingCat.of K)
local notation "G" => moduleSpecΓFunctor (R := CommRingCat.of K)

variable {A L : (Spec (.of K)).Modules} [MonObj A] (W : Mod (Spec (.of K)).Modules A)
    (j : L ⟶ A) {F : I → ℤ → Subobject W.X} {w : I → ℤ}
    (h : ∀ i k, actionImage W j (F i k) = F i (k + w i))

local notation "Fₛ" => fun i k ↦
  LinearMap.range (ModuleCat.Hom.hom (CategoryTheory.Functor.map G (Subobject.arrow (F i k))))

include h

/-- Each weight line gives a simultaneous shift preserving every invariant
subspace. Only the regular action is required to be invertible. -/
theorem exists_shift
    [SheafOfModules.isInvertible (Y₀) L] [IsIso (weightAction (Mod.regular A) j)] :
    ∃ T : (G).obj W.X ≃ₗ[K] (G).obj W.X,
      (∀ i k, ((Fₛ) i k).map T.toLinearMap = (Fₛ) i (k + w i)) ∧
      ∀ S : Submodule K ((G).obj W.X),
        (∀ a, S ∈ Module.End.invtSubmodule ((G).map (operator W a)).hom) →
          S.map T.toLinearMap = S := by
  obtain ⟨f⟩ := nonempty_iso_unit_of_isInvertible L
  let e := f.symm
  let c := e.hom ≫ j
  have : IsIso (operator (Mod.regular A) c) := CategoryTheory.Mod.isIso_operator_of_weight _ j e
  have : IsIso (operator W c) := CategoryTheory.Mod.isIso_operator_of_regular _ c
  obtain ⟨z, hz⟩ := CategoryTheory.Mod.exists_inverse_section c
  let a := asIso (operator W c)
  let T := ((G).mapIso a).toLinearEquiv
  refine ⟨T, ?_, ?_⟩
  · intro i k
    have he : Subobject.mapIsoToOrderIso a (F i k) = F i (k + w i) := by
      rw [Subobject.mapIsoToOrderIso_apply, ← Subobject.exists_iso_map, ← h]
      change (Subobject.exists (operator W c)).obj _ = _
      rw [← actionImage_section]
      exact actionImage_congr _ (imageSubobject_comp_eq_of_epi e.hom j) _
    dsimp only
    rw [← he, CategoryTheory.Functor.range_map_mapIsoToOrderIso]
    rfl
  · intro S hs
    refine le_antisymm (Submodule.map_le_iff_le_comap.mpr (hs c)) ?_
    intro x hx
    refine ⟨_, hs z hx, ?_⟩
    change ((G).map (operator W z) ≫ (G).map (operator W c)) x = x
    rw [← CategoryTheory.Functor.map_comp, (hz W).1, CategoryTheory.Functor.map_id]
    rfl

/-- A single shift works simultaneously on all rays of the induced filtration. -/
theorem exists_shift_of_invariant
    {S : Submodule K ((G).obj W.X)}
    (hs : ∀ a, S ∈ Module.End.invtSubmodule ((G).map (operator W a)).hom)
    [SheafOfModules.isInvertible (Y₀) L]
    [IsIso (weightAction (Mod.regular A) j)] :
    ∃ T : S ≃ₗ[K] S, ∀ i k, (((Fₛ) i k).comap S.subtype).map T.toLinearMap =
      ((Fₛ) i (k + w i)).comap S.subtype := by
  obtain ⟨T, ht, hS⟩ := exists_shift W j h
  exact ⟨T.ofSubmodules S S (hS S hs), fun i k ↦
    T.map_comap_subtype_ofSubmodules (hS S hs) (ht i k)⟩

end AlgebraicGeometry.Scheme.Modules.Filtration
