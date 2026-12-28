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

section

variable {S L S' L' : Subobject M} (h : S ≤ L) (h' : S' ≤ L') (u : S ≤ S') (v : L ≤ L')
    (hl : Mono ((pullback g).map L.arrow)) (hl' : Mono ((pullback g).map L'.arrow))

@[reassoc (attr := simp)]
theorem map_ofLE_pulledIso_hom :
    (pullback g).map (ofLE _ _ v) ≫ (pulledIso g L' hl').hom =
      (pulledIso g L hl).hom ≫ ofLE _ _ (pulled_mono g v) := by
  rw [← cancel_mono (pulled g L').arrow, Category.assoc, pulledIso_hom_arrow,
    ← Functor.map_comp, ofLE_arrow, Category.assoc, ofLE_arrow, pulledIso_hom_arrow]

/-- Pullback of a map on subquotients. No monicity is needed for either denominator. -/
@[reassoc (attr := simp)]
theorem map_intervalMap :
    (pullback g).map (intervalMap h h' u v) ≫ (pulledCokernelIso g h' hl').hom =
      (pulledCokernelIso g h hl).hom ≫ intervalMap (pulled_mono g h) (pulled_mono g h')
        (pulled_mono g u) (pulled_mono g v) := by
  rw [← cancel_epi ((pullback g).map (cokernel.π (ofLE _ _ h))), ← Category.assoc,
    ← Functor.map_comp, π_intervalMap, Functor.map_comp, Category.assoc,
    map_π_pulledCokernelIso_hom, map_ofLE_pulledIso_hom_assoc g v hl hl']
  simp

end

variable {I : Type*} [Finite I] {U V U' V' : I → Subobject M}
    (h : U ≤ V) (h' : U' ≤ V') (u : U ≤ U') (v : V ≤ V')
    (hv : ∀ i, Mono ((pullback g).map (V i).arrow))
    (hv' : ∀ i, Mono ((pullback g).map (V' i).arrow))

/-- The transition on the target of an interval computation is the
transition between the recomputed finite products. -/
@[reassoc]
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
