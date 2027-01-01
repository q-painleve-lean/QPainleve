/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.Algebra.Group.Pi.Units
import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fpqc.StructureSheaf

/-! # Gluing compatible scalars and units on an affine fpqc cover -/

public section

open CategoryTheory Opposite

universe u

namespace TauCeti.CommAlgCat

variable {R : Type u} [CommRing R] {ι : Type*}
    (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)]

/-- Elements of a finite affine fpqc cover come from a unique base
element if they agree at every common test algebra. -/
theorem existsUnique_algebraMap_eq_of_compatible [Finite ι] [Module.FaithfullyFlat R (∀ i, A i)]
    (a : ∀ i, A i)
    (h : ∀ i j (B : Type u) [CommRing B] [Algebra R B]
      (f : A i →ₐ[R] B) (g : A j →ₐ[R] B), f (a i) = g (a j)) :
    ∃! c : R, ∀ i, algebraMap R (A i) c = a i := by
  let f (i : ι) : CommAlgCat.of R R ⟶ CommAlgCat.of R (A i) :=
    CommAlgCat.ofHom (Algebra.ofId R (A i))
  have hf := generate_ofArrows_mem_fpqcTopology f
    (RingHom.faithfullyFlat_algebraMap_iff.mpr (inferInstance : Module.FaithfullyFlat R (∀ i, A i)))
  obtain ⟨g, hg, hu⟩ := (isSheaf_forget_fpqcTopology R).existsUnique_amalgamation_ofArrows
    (fun i ↦ (f i).op) hf (fun i ↦ homOfElement (a i))
    (fun {Z i j} k l _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
      h i j Z.unop k.unop.hom l.unop.hom)
  refine ⟨g PUnit.unit, fun i ↦ ConcreteCategory.congr_hom (hg i) PUnit.unit, fun c hc ↦ ?_⟩
  exact ConcreteCategory.congr_hom
    (hu (homOfElement c) fun i ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ hc i) PUnit.unit

/-- Compatible units glue to a unit. Faithful flatness detects invertibility. -/
theorem existsUnique_unitsMap_eq_of_compatible [Finite ι] [Module.FaithfullyFlat R (∀ i, A i)]
    (a : ∀ i, (A i)ˣ)
    (h : ∀ i j (B : Type u) [CommRing B] [Algebra R B]
      (f : A i →ₐ[R] B) (g : A j →ₐ[R] B),
      (a i).map f.toRingHom.toMonoidHom = (a j).map g.toRingHom.toMonoidHom) :
    ∃! c : Rˣ, ∀ i, c.map (algebraMap R (A i)).toMonoidHom = a i := by
  obtain ⟨c, hc, hcu⟩ := existsUnique_algebraMap_eq_of_compatible A (fun i ↦ (a i : A i))
    fun i j B _ _ f g ↦ congrArg Units.val (h i j B f g)
  have hu : IsUnit c := by
    rw [← isUnit_map_iff (algebraMap R (∀ i, A i)), Pi.isUnit_iff]
    intro i
    change IsUnit (algebraMap R (A i) c)
    rw [hc]
    exact (a i).isUnit
  refine ⟨hu.unit, fun i ↦ Units.ext (hc i), fun u hu ↦ ?_⟩
  exact Units.ext (hcu u.val fun i ↦ congrArg Units.val (hu i))

end TauCeti.CommAlgCat
