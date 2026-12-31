/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.FunctorOfPoints.AgreementIdeal.Finite
public import QPainleve.AlgebraicGeometry.FunctorOfPoints.AgreementIdeal.Equations
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fppf

/-! # Closed diagonal from locally presented isomorphisms

The affine test functor can have points for which no single set of
equations is given over the test ring. After an fppf cover depending on
the pair, suppose agreement is presented by linear equations for
isomorphisms. A geometric test on the solutions suffices to descend the
closed locus of agreement, including its nonreduced structure.
-/

public section

open CategoryTheory Opposite

universe u v

namespace TauCeti.FunctorOfPoints

variable {R : Type u} [CommRing R] {F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type v}

local notation "U" => forget₂ (CommAlgCat R) CommRingCat
local notation "G" => opOp (CommAlgCat R) ⋙ F

/-- On an fppf separated presheaf, local equations for isomorphisms give
a closed diagonal with finitely generated agreement ideals. -/
theorem exists_isSeparated_and_fg_agreementIdeal_of_isomorphismEquations
    (hF : Presieve.IsSeparated (CommAlgCat.fppfTopologyAlgebraic R) F)
    (h : ∀ ⦃A : CommAlgCat.{u} R⦄ (x y : F.obj (op (op A))),
      ∃ (B : CommAlgCat.{u} R) (f : A ⟶ B), f.hom.toRingHom.FaithfullyFlat ∧
        f.hom.toRingHom.FinitePresentation ∧
        (G).HasIsomorphismEquations (F.map f.op.op x) (F.map f.op.op y)) :
    ∃ hs : (G).IsSeparated U, ∀ ⦃A : CommAlgCat.{u} R⦄ (x y : F.obj (op (op A))),
      (hs.agreementIdeal x y).FG := by
  refine exists_isSeparated_and_fg_agreementIdeal hF fun A x y ↦ ?_
  obtain ⟨B, f, hf, hp, he⟩ := h x y
  exact ⟨B, f, hf, CommAlgCat.generate_singleton_op_mem_fppfTopologyAlgebraic f hf hp,
    he.exists_isAgreementIdeal_fg⟩

end TauCeti.FunctorOfPoints
