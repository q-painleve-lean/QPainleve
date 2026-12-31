/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.FunctorOfPoints.Comparison.Fppf.Diagonal
public import QPainleve.AlgebraicGeometry.FunctorOfPoints.Comparison.Fppf.Presentation
public import TauCeti.CategoryTheory.Sites.Descent.Moduli
import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective

/-! # Affine diagonal of the moduli sheaf on the big fppf site -/

public section

open CategoryTheory Opposite

open Bicategory AlgebraicGeometry TauCeti.FunctorOfPoints TauCeti.CommAlgCat

universe u v w

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {R : Type u} [CommRing R]
    {F G : LocallyDiscrete (Over (Spec (CommRingCat.of R)))ᵒᵖ ⥤ᵖ Cat.{v, w}}
    (η : F ⟶ G)

local notation "Jbig" => Scheme.fppfTopology.over (Spec (CommRingCat.of R))
local notation "Sp" => algSpec (CommRingCat.of R)
local notation "U" => forget₂ (CommAlgCat R) CommRingCat

local notation "M" => G.moduliSheaf Jbig

/-- A map locally injective on classes preserves and reflects local
isomorphism after every extension of the test algebra. -/
theorem fppfLocally_isomorphicOver_iff
    [Presheaf.IsLocallyInjective Jbig η.moduliFunctorMap]
    {A : CommAlgCat.{u} R} (x y : F.obj (.mk (op ((Sp).obj (op A)))))
    (B : Type u) [CommRing B] [Algebra A B] :
    FppfLocally (G.IsomorphicOver (Sp) ((η.app _).toFunctor.obj x)
      ((η.app _).toFunctor.obj y)) B ↔ FppfLocally (F.IsomorphicOver (Sp) x y) B := by
  let : Algebra R B := ((algebraMap A B).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A B := .of_algebraMap_eq' rfl
  let q := Functor.whiskerLeft (Sp).op η.moduliFunctorMap
  have : Presheaf.IsLocallyInjective (fppfTopologyAlgebraic R) q := by
    rw [fppfTopologyAlgebraic_eq_fppfTopology]
    exact Presheaf.isLocallyInjective_whisker _ Jbig _ η.moduliFunctorMap
  have he := Presheaf.close_equalizerSieve_app (J := fppfTopologyAlgebraic R)
    (X := op (op A)) q (F.moduliClass x) (F.moduliClass y)
  have hm (a : F.obj (.mk (op ((Sp).obj (op A))))) :
      q.app (op (op A)) (F.moduliClass a) =
        G.moduliClass ((η.app _).toFunctor.obj a) :=
    η.moduliFunctorMap_app_moduliClass a
  erw [hm x, hm y] at he
  have hG := mem_close_ofHom_iff_fppfLocally
    (fun _ f ↦ G.equalizerSieve_moduliClass_iff_isomorphicOver (Sp)
      ((η.app _).toFunctor.obj x) ((η.app _).toFunctor.obj y) f) B
  have hF := mem_close_ofHom_iff_fppfLocally
    (fun _ f ↦ F.equalizerSieve_moduliClass_iff_isomorphicOver (Sp) x y f) B
  refine hG.symm.trans (Iff.trans ?_ hF)
  exact iff_of_eq (congrArg (fun S : Sieve (op A) ↦
    S (CommAlgCat.ofHom (IsScalarTower.toAlgHom R A B)).op) he)

/-- A map locally bijective on classes, such as a relative gerbe, lets us
test the affine diagonal of the target moduli sheaf by local isomorphism
in the source. The identity gives a criterion on any presentation itself. -/
theorem exists_isSeparated_and_fg_agreementIdeal_moduliSheaf_iff
    [Presheaf.IsLocallyInjective Jbig η.moduliFunctorMap]
    [Presheaf.IsLocallySurjective Jbig η.moduliFunctorMap]
    [HasWeakSheafify Jbig (Type w)] [(Jbig).WEqualsLocallyBijective (Type w)] :
    (∃ hs : (opOp (CommAlgCat R) ⋙ (Sp).op ⋙ (M).obj).IsSeparated U, ∀ ⦃A : CommAlgCat.{u} R⦄
      (x y : (M).obj.obj (op ((Sp).obj (op A)))), (hs.agreementIdeal x y).FG) ↔
    ∀ ⦃A : CommAlgCat.{u} R⦄ (x y : F.obj (.mk (op ((Sp).obj (op A))))),
      ∃ I : Ideal A, I.FG ∧ I.CutsOutOn (FppfLocally (F.IsomorphicOver (Sp) x y)) := by
  let p := η.moduliFunctorMap ≫ toSheafify Jbig G.moduliFunctor
  let q := Functor.whiskerLeft (Sp).op p
  have : Presheaf.IsLocallyInjective (fppfTopologyAlgebraic R) q := by
    rw [fppfTopologyAlgebraic_eq_fppfTopology]
    exact Presheaf.isLocallyInjective_whisker _ Jbig _ p
  have : Presheaf.IsLocallySurjective (fppfTopologyAlgebraic R) q := by
    rw [fppfTopologyAlgebraic_eq_fppfTopology]
    exact Presheaf.isLocallySurjective_whisker _ Jbig _ p
  have hM : Presieve.IsSheaf Jbig (M).obj :=
    (isSheaf_iff_isSheaf_of_type Jbig _).mp (G.moduliSheaf Jbig).property
  exact F.exists_isSeparated_and_fg_agreementIdeal_iff_isomorphicOver (Sp) q
    (isSeparated_algSpec_fppfTopologyAlgebraic hM.isSeparated)

end CategoryTheory.Pseudofunctor.StrongTrans
