/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fpqc.Basic
import QPainleve.RingTheory.Flat.FaithfullyFlat.Family

/-! # Finite generation of an ideal on an fpqc cover -/

public section

open CategoryTheory Opposite

universe u

namespace TauCeti.FunctorOfPoints

open TauCeti.CommAlgCat

variable {R : Type u} [CommRing R] {A : CommAlgCat.{u} R} {T : Sieve (op A)}

/-- Finite generation can be checked on the members of any fpqc covering sieve. -/
theorem fg_iff_forall_map_of_mem_fpqcTopology (hT : T ∈ fpqcTopology R (op A)) (I : Ideal A) :
    I.FG ↔ ∀ ⦃D : CommAlgCat.{u} R⦄ (g : A ⟶ D), T g.op → (I.map g.hom.toRingHom).FG := by
  refine ⟨fun h _ _ _ ↦ h.map _, fun h ↦ ?_⟩
  obtain ⟨n, D, g, hg, ht⟩ := mem_fpqcTopology_iff.mp hT
  let (j : Fin n) : Algebra A (D j) := (g j).hom.toRingHom.toAlgebra
  have : Module.FaithfullyFlat A (∀ i, D i) := hg
  exact (Ideal.fg_iff_forall_map_of_faithfullyFlat_pi (fun i ↦ D i) I).mpr
    fun i ↦ h (g i) (ht i)

end TauCeti.FunctorOfPoints
