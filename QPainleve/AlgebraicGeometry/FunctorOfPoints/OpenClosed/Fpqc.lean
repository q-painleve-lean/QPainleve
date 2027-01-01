/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.Fpqc
public import QPainleve.CategoryTheory.Subfunctor.SieveOfSection

/-! # Fpqc closedness of the sieve of a section -/

public section

open CategoryTheory Opposite

universe u

namespace TauCeti.FunctorOfPoints

open TauCeti.CommAlgCat

variable {R : Type u} [CommRing R] {A : CommAlgCat.{u} R}

/-- The sieve on which a section belongs to a closed subfunctor
is closed for the fpqc topology. -/
theorem IsClosedSubfunctor.isClosed_sieveOfSection
    {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type*} {G : Subfunctor F}
    (hG : IsClosedSubfunctor G) (x : F.obj (op (op A))) :
    (fpqcTopology R).IsClosed (G.sieveOfSection x) := by
  intro B f hf
  apply hG.mem_of_sieveOfSection_mem_fpqcTopology (x := F.map f.op x)
  rw [GrothendieckTopology.covers_iff] at hf
  rw [← G.pullback_sieveOfSection]
  exact hf

end TauCeti.FunctorOfPoints
