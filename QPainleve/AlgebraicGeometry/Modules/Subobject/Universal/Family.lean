/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Subobject.Descent
import QPainleve.CategoryTheory.Subobject.Image
import QPainleve.CategoryTheory.Sites.UniversalTest

/-!
# Detecting universal intersections and exhaustion on a cover

The candidate for an intersection is part of the test. This avoids
requiring any of the functors to preserve arbitrary meets.
-/

public noncomputable section

open CategoryTheory
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules

local notation "img(" f ", " U ")" =>
  imageSubobject (CategoryTheory.Functor.map (pullback f) (Subobject.arrow U))

variable {Y : Scheme.{u}} {J : Type*} {T : J → Scheme.{u}}
    (f : ∀ j, T j ⟶ Y) (hf : Sieve.ofArrows T f ∈ Scheme.fpqcTopology Y)
    {M : Y.Modules} {I : Type*} (U : I → Subobject M)

include hf

private theorem forall_pullback_family_iff
    (P : ∀ {S : Scheme.{u}} {N : S.Modules}, (I → Subobject N) → Prop)
    (iso : ∀ {S : Scheme.{u}} {N N' : S.Modules} (e : N ≅ N') (A : I → Subobject N),
      P (fun i ↦ Subobject.mapIsoToOrderIso e (A i)) ↔ P A)
    (locality : ∀ {S : Scheme.{u}} {N : S.Modules} (A : I → Subobject N)
      {L : J → Scheme.{u}} (p : ∀ j, L j ⟶ S),
      Sieve.ofArrows L p ∈ Scheme.fpqcTopology S → (∀ j, P (fun i ↦ img(p j, A i))) → P A) :
    (∀ {S : Scheme.{u}} (g : S ⟶ Y), P (fun i ↦ img(g, U i))) ↔
      ∀ j {Z : Scheme.{u}} (b : Z ⟶ T j), P (fun i ↦ img(b, img(f j, U i))) := by
  have comp {S Z : Scheme.{u}} (g : S ⟶ Y) (b : Z ⟶ S) :
      P (fun i ↦ img(b ≫ g, U i)) ↔ P (fun i ↦ img(b, img(g, U i))) := by
    simpa only [Functor.imageSubobject_map_comp_of_iso] using
      iso ((pullbackComp b g).app M) (fun i ↦ img(b, img(g, U i)))
  refine (Scheme.fpqcTopology.forall_iff_forall_comp_of_local f hf
    (fun g ↦ P (fun i ↦ img(g, U i))) ?_).trans ?_
  · intro S g hc h
    exact locality _ _ hc fun j ↦ (comp g _).mp (h j)
  · exact forall_congr' fun j ↦ forall_congr' fun _ ↦ forall_congr' fun b ↦ comp (f j) b

/-- An arbitrary family is exhaustive after every base change exactly when
its images on a cover have this property. -/
theorem forall_iSup_pullback_eq_top_iff :
    (∀ {S : Scheme.{u}} (g : S ⟶ Y), (⨆ i, img(g, U i)) = ⊤) ↔
      ∀ j {Z : Scheme.{u}} (b : Z ⟶ T j), (⨆ i, img(b, img(f j, U i))) = ⊤ := by
  refine forall_pullback_family_iff f hf U (fun A ↦ (⨆ i, A i) = ⊤) ?_ ?_
  · intro S N N' e A
    rw [← OrderIso.map_iSup, ← OrderIso.map_top (Subobject.mapIsoToOrderIso e)]
    exact (Subobject.mapIsoToOrderIso e).injective.eq_iff
  · intro S N A L p hp
    exact iSup_eq_top_of_pulled_eq_top p hp A

/-- A specified subobject computes the intersection after every base change if
and only if it does so on each member of the cover. No flatness assumption
is needed here, even for an infinite family. -/
theorem forall_pullback_eq_iInf_iff (V : Subobject M) :
    (∀ {S : Scheme.{u}} (g : S ⟶ Y), img(g, V) = ⨅ i, img(g, U i)) ↔
      ∀ j {Z : Scheme.{u}} (b : Z ⟶ T j),
        img(b, img(f j, V)) = ⨅ i, img(b, img(f j, U i)) := by
  let A : Option I → Subobject M := fun i ↦ i.elim V U
  refine forall_pullback_family_iff f hf A
    (fun B ↦ B none = ⨅ i, B (some i)) ?_ ?_
  · intro S N N' e B
    rw [← OrderIso.map_iInf]
    exact (Subobject.mapIsoToOrderIso e).injective.eq_iff
  · intro S N B L p hp
    exact eq_iInf_of_pulled_eq_iInf p hp (fun i ↦ B (some i)) (B none)

/-- An arbitrary family is separated after every base change exactly when
its images on a cover have this property. -/
theorem forall_iInf_pullback_eq_bot_iff :
    (∀ {S : Scheme.{u}} (g : S ⟶ Y), (⨅ i, img(g, U i)) = ⊥) ↔
      ∀ j {Z : Scheme.{u}} (b : Z ⟶ T j), (⨅ i, img(b, img(f j, U i))) = ⊥ := by
  simpa only [Functor.imageSubobject_map_imageSubobject_arrow, Subobject.bot_arrow,
    Functor.map_zero, imageSubobject_zero, eq_comm] using
    forall_pullback_eq_iInf_iff f hf U ⊥

end AlgebraicGeometry.Scheme.Modules
