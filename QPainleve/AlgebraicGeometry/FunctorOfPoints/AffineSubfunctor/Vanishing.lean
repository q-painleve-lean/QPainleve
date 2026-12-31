/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.OpenClosed.Fpqc
public import QPainleve.CategoryTheory.Subfunctor.SieveOfSection

/-! # The sieve of algebra maps killing an ideal -/

public section

open CategoryTheory Opposite

universe u

namespace TauCeti.FunctorOfPoints

open TauCeti.CommAlgCat

variable {R : Type u} [CommRing R] {A B : CommAlgCat.{u} R} {I : Ideal A}

/-- The arrows into the affine test object which factor through its closed subscheme. -/
def vanishingSieve (A : CommAlgCat.{u} R) (I : Ideal A) : Sieve (op A) :=
  (closedSubfunctor A I).sieveOfSection (U := op (op A)) (𝟙 A).op

/-- A subfunctor defines the closed subscheme exactly when membership of
the universal point is cut out by the ideal. -/
theorem eq_closedSubfunctor_iff_sieveOfSection {V : Subfunctor (yoneda.obj (op A))} :
    V = closedSubfunctor A I ↔
      V.sieveOfSection (U := op (op A)) (𝟙 A).op = vanishingSieve A I :=
  (Subfunctor.sieveOfSection_id_injective (op A)).eq_iff.symm

/-- Membership tests the entire ideal, including its nilpotent elements. -/
theorem mem_vanishingSieve_iff (f : A ⟶ B) :
    vanishingSieve A I f.op ↔ I ≤ RingHom.ker f.hom.toRingHom := by
  rw [vanishingSieve, Subfunctor.mem_sieveOfSection_op_iff, Category.id_comp]
  exact mem_closedSubfunctor_iff_le_ker f

/-- Pulling back a closed subscheme extends the ideal. -/
@[simp] theorem pullback_vanishingSieve (f : A ⟶ B) :
    (vanishingSieve A I).pullback f.op = vanishingSieve B (I.map f.hom.toRingHom) := by
  ext C g
  change vanishingSieve A I (f ≫ g.unop).op ↔
    vanishingSieve B (I.map f.hom.toRingHom) g.unop.op
  rw [mem_vanishingSieve_iff, mem_vanishingSieve_iff, Ideal.map_le_iff_le_comap,
    RingHom.comap_ker]
  rfl

/-- The sieve uniquely determines its defining ideal. -/
theorem vanishingSieve_injective (A : CommAlgCat.{u} R) :
    Function.Injective (vanishingSieve A) :=
  (Subfunctor.sieveOfSection_id_injective (op A)).comp closedSubfunctor_injective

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

/-- Vanishing of an ideal is local for the fpqc topology. -/
theorem isClosed_vanishingSieve (A : CommAlgCat.{u} R) (I : Ideal A) :
    (fpqcTopology R).IsClosed (vanishingSieve A I) :=
  (isClosedSubfunctor_closedSubfunctor A I).isClosed_sieveOfSection (A := A) (𝟙 A).op

end TauCeti.FunctorOfPoints
