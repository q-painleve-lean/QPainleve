/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Subobject.Diagonal.ProductMap
public import QPainleve.AlgebraicGeometry.Modules.Subobject.Diagonal.BaseChange

/-! # Naturality of interval comparisons under pullback -/

public noncomputable section

open CategoryTheory
open CategoryTheory.Subobject hiding pullback
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y T : Scheme.{u}} {M : Y.Modules} (g : T ⟶ Y)

variable {I : Type*} [Finite I] {U V U' V' : I → Subobject M}
    (h : U ≤ V) (h' : U' ≤ V') (u : U ≤ U') (v : V ≤ V')
    (hv : ∀ i, Mono ((pullback g).map (V i).arrow))
    (hv' : ∀ i, Mono ((pullback g).map (V' i).arrow))

/-- The transition on the target of an interval computation is the
transition between the recomputed finite products. -/
@[reassoc (attr := simp)]
theorem map_intervalProductMap :
    (pullback g).map (intervalProductMap h h' u v) ≫ (pulledIntervalProductIso g h' hv').hom =
      (pulledIntervalProductIso g h hv).hom ≫
        intervalProductMap (U := fun i ↦ pulled g (U i)) (V := fun i ↦ pulled g (V i))
          (U' := fun i ↦ pulled g (U' i)) (V' := fun i ↦ pulled g (V' i))
          (fun i ↦ pulled_mono g (h i)) (fun i ↦ pulled_mono g (h' i))
          (fun i ↦ pulled_mono g (u i)) (fun i ↦ pulled_mono g (v i)) := by
  apply Pi.hom_ext
  intro i
  rw [Category.assoc, pulledIntervalProductIso_hom_π, ← Category.assoc, ← Functor.map_comp,
    intervalProductMap_π, Functor.map_comp, Category.assoc,
    map_intervalMap g _ _ _ _ (hv i) (hv' i)]
  simp

end AlgebraicGeometry.Scheme.Modules
