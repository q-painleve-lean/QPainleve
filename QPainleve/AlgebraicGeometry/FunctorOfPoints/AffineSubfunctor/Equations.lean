/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Flat.FaithfullyFlat.Family
import TauCeti.AlgebraicGeometry.FunctorOfPoints.AffineSubfunctor.Basic
import TauCeti.RingTheory.Flat.Pi

/-! # Local equations on test algebras

A condition on test algebras may be defined by an ideal only after extending
the base ring. Two such presentations agree on any common extension by
testing on quotient rings, including nonreduced ones. A finite flat family
then gives equations over the base for the simultaneous test on its members.
-/

public section

open scoped TensorProduct
open Algebra.TensorProduct

universe u

namespace Ideal

variable {R : Type u} [CommRing R] {A B : Type u} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B]

/-- On algebras over `A`, the ideal `I` cuts out a condition on the underlying
`R`-algebra. The test ranges over every possible structure map out of `A`. -/
def CutsOutOn (I : Ideal A) (P : ∀ (T : Type u) [CommRing T] [Algebra R T], Prop) : Prop :=
  ∀ ⦃T : Type u⦄ [CommRing T] [Algebra R T] (f : A →ₐ[R] T), P T ↔ I ≤ RingHom.ker f.toRingHom

namespace CutsOutOn

variable {P : ∀ (T : Type u) [CommRing T] [Algebra R T], Prop} {I J : Ideal A}

/-- The sum of defining ideals cuts out the simultaneous conditions. -/
theorem iSup {ι : Type*} {K : ι → Ideal A}
    {Q : ι → ∀ (T : Type u) [CommRing T] [Algebra R T], Prop}
    (h : ∀ i, (K i).CutsOutOn (Q i)) :
    (⨆ i, K i).CutsOutOn (R := R) (fun T _ _ ↦ ∀ i, Q i T) := by
  intro T _ _ f
  rw [iSup_le_iff]
  exact forall_congr' fun i ↦ h i f

/-- It suffices to test on scalar towers. -/
theorem of_isScalarTower (h : ∀ (T : Type u) [CommRing T] [Algebra A T] [Algebra R T]
    [IsScalarTower R A T], P T ↔ I ≤ RingHom.ker (algebraMap A T)) : I.CutsOutOn P := by
  intro T _ _ f
  let : Algebra A T := f.toRingHom.toAlgebra
  have : IsScalarTower R A T := IsScalarTower.of_algHom f
  exact h T

/-- The criterion can be evaluated at any structure map. -/
theorem iff_le_ker (h : I.CutsOutOn P) {T : Type u} [CommRing T] [Algebra R T]
    (f : A →ₐ[R] T) : P T ↔ I ≤ RingHom.ker f.toRingHom :=
  h f

/-- On the base itself there is only one possible structure map. -/
theorem self_iff {L : Ideal R} :
    L.CutsOutOn P ↔ ∀ (T : Type u) [CommRing T] [Algebra R T],
      P T ↔ L ≤ RingHom.ker (algebraMap R T) := by
  refine ⟨fun h T _ _ ↦ h (Algebra.ofId R T), ?_⟩
  intro h T _ _ f
  rw [Algebra.ext_id T f (Algebra.ofId R T)]
  exact h T

/-- The extension of a defining ideal cuts out the same condition. -/
theorem map (h : I.CutsOutOn P) (f : A →ₐ[R] B) :
    (I.map f.toRingHom).CutsOutOn P := by
  intro T _ _ g
  rw [h (g.comp f), map_le_iff_le_comap, RingHom.comap_ker]
  rfl

open CategoryTheory TauCeti.FunctorOfPoints

/-- A quotient algebra satisfies the condition exactly when its kernel
contains the given ideal. -/
theorem le_iff (h : I.CutsOutOn P) (K : Ideal A) : I ≤ K ↔ P (A ⧸ K) := by
  rw [← quotientMk_mem_closedSubfunctor_iff (A := CommAlgCat.of R A) (I := I) (K := K),
    mem_closedSubfunctor_iff_le_ker, CommAlgCat.hom_quotientMk]
  exact (h (Ideal.Quotient.mkₐ R K)).symm

/-- Conditions on all test algebras determine the defining ideal uniquely. -/
theorem unique (h : I.CutsOutOn P) (h' : J.CutsOutOn P) : I = J :=
  closedSubfunctor_injective (A := CommAlgCat.of R A) <|
    Subfunctor.eq_iff_forall_op_mem.mpr fun B φ ↦ by
      rw [mem_closedSubfunctor_iff_le_ker, mem_closedSubfunctor_iff_le_ker]
      exact (h φ.hom).symm.trans (h' φ.hom)

variable {ι : Type*} [Finite ι] {C : ι → Type u}
    [∀ i, CommRing (C i)] [∀ i, Algebra R (C i)] {K : ∀ i, Ideal (C i)}

/-- Local equations of the same condition agree on the overlaps. Hence the
intersection of their contractions recovers the equations at each flat member. -/
theorem map_iInf_comap_eq (h : ∀ i, (K i).CutsOutOn P) (i : ι) [Module.Flat R (C i)] :
    (⨅ j, (K j).comap (algebraMap R (C j))).map (algebraMap R (C i)) = K i := by
  apply map_iInf_comap_eq_of_map_includeLeft_le K i
  intro j
  let f : C i →ₐ[R] C i ⊗[R] C j := includeLeft
  let g : C j →ₐ[R] C i ⊗[R] C j := includeRight
  have he := ((h i).map f).unique ((h j).map g)
  exact he.le

/-- The simultaneous test after base change to the family is defined by a
single ideal. It is finitely generated exactly when all the local ones are. -/
theorem exists_ideal_le_ker_iff_forall_tensorProduct
    [Module.FaithfullyFlat R (∀ i, C i)] (h : ∀ i, (K i).CutsOutOn P) :
    ∃ L : Ideal R, (∀ i, L.map (algebraMap R (C i)) = K i) ∧
      (L.FG ↔ ∀ i, (K i).FG) ∧ ∀ (T : Type u) [CommRing T] [Algebra R T],
        L ≤ RingHom.ker (algebraMap R T) ↔ ∀ i, P (T ⊗[R] C i) := by
  have (i : ι) : Module.Flat R (C i) := Module.Flat.of_pi (M := C) i
  let L := ⨅ j, (K j).comap (algebraMap R (C j))
  have hl (i : ι) : L.map (algebraMap R (C i)) = K i := map_iInf_comap_eq h i
  refine ⟨L, hl, ?_, ?_⟩
  · rw [fg_iff_forall_map_of_faithfullyFlat_pi C]
    simp only [hl]
  intro T _ _
  rw [le_ker_algebraMap_iff_forall_tensorProduct C]
  refine forall_congr' fun i ↦ ?_
  let f : C i →ₐ[R] T ⊗[R] C i := includeRight
  rw [h i f, ← hl i, map_le_iff_le_comap, RingHom.comap_ker]
  rw [show f.toRingHom.comp (algebraMap R (C i)) = algebraMap R (T ⊗[R] C i) from
    AlgHom.comp_algebraMap f]

end CutsOutOn

end Ideal
