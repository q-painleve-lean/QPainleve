/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.FunctorOfPoints.AffineSubfunctor.Equations
public import QPainleve.AlgebraicGeometry.FunctorOfPoints.AffineSubfunctor.Vanishing
public import QPainleve.AlgebraicGeometry.FunctorOfPoints.FppfLocus.Site

/-! # Equations on the test algebra and the closure of a sieve -/

public section

open CategoryTheory Opposite

universe u

namespace TauCeti.CommAlgCat

open TauCeti.FunctorOfPoints

variable {R : Type u} [CommRing R] {A : CommAlgCat.{u} R}
    {Q : ∀ (T : Type u) [CommRing T] [Algebra A T], Prop} {S : Sieve (op A)}
    (hS : ∀ ⦃B : CommAlgCat.{u} R⦄ (f : A ⟶ B), S f.op ↔ @Q B _ f.hom.toRingHom.toAlgebra)

section

include hS

/-- The pullback of a sieve on `A` along `f` covers precisely when the
corresponding condition on `A`-algebras is locally satisfied over `f`. -/
theorem mem_close_iff_fppfLocally {B : CommAlgCat.{u} R} (f : A ⟶ B) :
    (fppfTopologyAlgebraic R).close S f.op ↔
      @FppfLocally A _ Q B _ f.hom.toRingHom.toAlgebra := by
  let : Algebra A B := f.hom.toRingHom.toAlgebra
  exact mem_fppfTopologyAlgebraic_iff_fppfLocally_of_comp (S := S.pullback f.op)
    (P := Q) fun _ g ↦ hS (f ≫ g)

/-- Evaluate local membership at an algebra with a compatible ground
structure, without changing its given algebra instance. -/
theorem mem_close_ofHom_iff_fppfLocally (B : Type u) [CommRing B]
    [Algebra A B] [Algebra R B] [IsScalarTower R A B] :
    let f : A ⟶ CommAlgCat.of R B := CommAlgCat.ofHom (IsScalarTower.toAlgHom R A B)
    (fppfTopologyAlgebraic R).close S f.op ↔ FppfLocally Q B := by
  intro f
  have he := mem_close_iff_fppfLocally hS f
  change _ ↔ @FppfLocally A _ Q B _ (algebraMap A B).toAlgebra at he
  rwa [toAlgebra_algebraMap] at he

/-- Identifying the equations for local solutions on `A`-algebras is
equivalent to identifying the entire closed sieve on the ambient site. -/
theorem close_eq_vanishingSieve_iff_cutsOutOn (I : Ideal A) :
    (fppfTopologyAlgebraic R).close S = vanishingSieve A I ↔ I.CutsOutOn (FppfLocally Q) := by
  constructor
  · intro h
    apply Ideal.CutsOutOn.self_iff.mpr
    intro T _ _
    let : Algebra R T := ((algebraMap A T).comp (algebraMap R A)).toAlgebra
    have : IsScalarTower R A T := .of_algebraMap_eq' rfl
    have he := mem_close_ofHom_iff_fppfLocally hS T
    dsimp only at he
    rw [h, mem_vanishingSieve_iff] at he
    exact he.symm
  · intro h
    ext B f
    change (fppfTopologyAlgebraic R).close S f.unop.op ↔ vanishingSieve A I f.unop.op
    rw [mem_close_iff_fppfLocally hS, mem_vanishingSieve_iff]
    let : Algebra A B.unop := f.unop.hom.toRingHom.toAlgebra
    exact Ideal.CutsOutOn.self_iff.mp h B.unop

end

/-- The equations for local solutions identify the sheafified subfunctor
of the affine test object with the corresponding closed subscheme. -/
theorem sheafify_eq_closedSubfunctor_iff_cutsOutOn
    {V : Subfunctor (yoneda.obj (op A))}
    (hV : ∀ ⦃B : CommAlgCat.{u} R⦄ (f : A ⟶ B),
      f.op ∈ V.obj (op (op B)) ↔ @Q B _ f.hom.toRingHom.toAlgebra) (I : Ideal A) :
    V.sheafify (fppfTopologyAlgebraic R) = closedSubfunctor A I ↔
      I.CutsOutOn (FppfLocally Q) := by
  let S := V.sieveOfSection (U := op (op A)) (𝟙 A).op
  have hv : ∀ ⦃B : CommAlgCat.{u} R⦄ (f : A ⟶ B), S f.op ↔ @Q B _ f.hom.toRingHom.toAlgebra := by
    intro B f
    dsimp only [S]
    rw [Subfunctor.mem_sieveOfSection_op_iff, Category.id_comp, hV]
  rw [← close_eq_vanishingSieve_iff_cutsOutOn hv I]
  dsimp only [S]
  rw [← (Subfunctor.sieveOfSection_id_injective (op A)).eq_iff,
    Subfunctor.sieveOfSection_sheafify]
  rfl

end TauCeti.CommAlgCat
