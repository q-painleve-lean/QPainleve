/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Fpqc
public import QPainleve.CategoryTheory.Subobject.Image
import QPainleve.CategoryTheory.Sites.UniversalTest

/-!
# Universal monicity over fpqc covering families

The test for arbitrary maps requires no flatness of individual members.
To use the image inclusion as a local representative we need the original
inclusion to stay monic on the members of the cover.
-/

public noncomputable section

open CategoryTheory
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules

local notation "img" f:arg U:arg =>
  imageSubobject (CategoryTheory.Functor.map (pullback f) (Subobject.arrow U))

variable {Y : Scheme.{u}} {J : Type*} {T : J → Scheme.{u}}
    (f : ∀ j, T j ⟶ Y) (hf : Sieve.ofArrows T f ∈ Scheme.fpqcTopology Y)
    {M N : Y.Modules}

include hf

/-- All base changes of a map are monomorphisms exactly when this holds over the cover. -/
theorem forall_mono_pullback_iff (m : M ⟶ N) :
    (∀ {S : Scheme.{u}} (g : S ⟶ Y), Mono ((pullback g).map m)) ↔
      ∀ j {Z : Scheme.{u}} (b : Z ⟶ T j), Mono ((pullback b).map ((pullback (f j)).map m)) := by
  refine (Scheme.fpqcTopology.forall_iff_forall_comp_of_local f hf
    (fun g ↦ Mono ((pullback g).map m)) ?_).trans ?_
  · intro S g hc h
    have hmono (j : J) : Mono ((pullback (Limits.pullback.fst g (f j))).map
        ((pullback g).map m)) := by
      have := h j
      exact mono_of_mono_fac ((pullbackComp (Limits.pullback.fst g (f j)) g).hom.naturality m)
    exact (jointlyFaithful_pullback_of_mem_fpqcTopology _
      hc).jointlyReflectMonomorphisms.mono _
  · refine forall_congr' fun j ↦ forall_congr' fun Z ↦ forall_congr' fun b ↦ ?_
    constructor
    · intro hm
      exact mono_of_mono_fac ((pullbackComp b (f j)).hom.naturality m)
    · intro hm
      have : Mono ((pullback (f j) ⋙ pullback b).map m) := hm
      exact mono_of_mono_fac ((pullbackComp b (f j)).inv.naturality m)

/-- Detect a universally injective step on its local images. -/
theorem forall_mono_pullback_arrow_iff (U : Subobject M)
    [∀ j, Mono ((pullback (f j)).map U.arrow)] :
    (∀ {S : Scheme.{u}} (g : S ⟶ Y), Mono ((pullback g).map U.arrow)) ↔
      ∀ j {Z : Scheme.{u}} (b : Z ⟶ T j), Mono ((pullback b).map (img (f j) U).arrow) := by
  rw [forall_mono_pullback_iff f hf]
  exact forall_congr' fun j ↦ forall_congr' fun Z ↦ forall_congr' fun b ↦
    ((pullback b).mono_map_imageSubobject_arrow_iff _).symm

end AlgebraicGeometry.Scheme.Modules
