/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.FunctorOfPoints.FppfLocus.AffineOpen
public import QPainleve.AlgebraicGeometry.FunctorOfPoints.FppfLocus.Site
public import Mathlib.CategoryTheory.Sites.Closed

/-! # Closed locus where an affine sieve is covering

Suppose a sieve records the existence of solutions to a problem over
test algebras. On an affine open assume there are equations for fppf local
solvability. By `Ideal.CutsOutOn.fppfLocally`, equations for a single fppf
witness suffice. If these charts cover the base, the locus where
the sieve is covering is defined by a unique ideal of finite type.
The sieve itself need not admit solutions over products of test rings.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.FunctorOfPoints

universe u

namespace TauCeti.CommAlgCat

variable {R : Type u} [CommRing R]
    (Q : ∀ (T : Type u) [CommRing T] [Algebra R T], Prop)

/-- The fppf closure of the sieve of solutions on the base is cut out by
a finitely generated ideal. The universal test is on all algebras, so it
recovers the scheme structure even over a nonreduced base. -/
theorem existsUnique_fg_fppfTopologyAlgebraic_close_iff_le_ker
    {S : Sieve (op (CommAlgCat.of R R))}
    (hS : ∀ ⦃A : CommAlgCat.{u} R⦄ (f : CommAlgCat.of R R ⟶ A), S f.op ↔ Q A)
    (hj : ∀ x : Spec (.of R), ∃ U : (Spec (.of R)).Opens, x ∈ U ∧ ∃ hu : IsAffineOpen U,
      let B := Γ(Spec (.of R), U)
      let : Algebra R B := (Spec.preimage hu.fromSpec).hom.toAlgebra
      ∃ J : Ideal B, J.FG ∧ J.CutsOutOn (FppfLocally Q)) :
    ∃! I : Ideal R, I.FG ∧ ∀ ⦃A : CommAlgCat.{u} R⦄ (f : CommAlgCat.of R R ⟶ A),
      (fppfTopologyAlgebraic R).close S f.op ↔ I ≤ RingHom.ker (algebraMap R A) := by
  have ht (T : Type u) [CommRing T] [Algebra R T] (B : Type u) [CommRing B]
      [Algebra T B] [Algebra R B] [IsScalarTower R T B] (h : Q T) : Q B := by
    let f := CommAlgCat.ofHom (Algebra.ofId R T)
    let g := CommAlgCat.ofHom (IsScalarTower.toAlgHom R T B)
    exact (hS (f ≫ g)).mp (S.downward_closed ((hS f).mpr h) g.op)
  obtain ⟨I, hfg, hi⟩ := exists_fg_fppfLocally_iff_le_ker_of_isAffineOpen Q ht hj
  have he (A : CommAlgCat.{u} R) (f : CommAlgCat.of R R ⟶ A) :
      S.pullback f.op ∈ fppfTopologyAlgebraic R (op A) ↔ I ≤ RingHom.ker (algebraMap R A) :=
    (mem_fppfTopologyAlgebraic_iff_fppfLocally (Q := Q)
      (fun _ g ↦ hS (f ≫ g))).trans (hi A)
  refine ⟨I, ⟨hfg, he⟩, ?_⟩
  rintro J ⟨_, hJ⟩
  apply Ideal.CutsOutOn.unique _ (Ideal.CutsOutOn.self_iff.mpr hi)
  apply Ideal.CutsOutOn.self_iff.mpr
  intro T _ _
  let f := CommAlgCat.ofHom (Algebra.ofId R T)
  exact (hi T).trans ((he _ f).symm.trans (hJ f))

end TauCeti.CommAlgCat
