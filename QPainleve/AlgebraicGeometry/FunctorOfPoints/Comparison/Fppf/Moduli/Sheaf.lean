/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.FunctorOfPoints.AgreementIdeal.Moduli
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
  let q := Functor.whiskerLeft (Sp).op η.moduliFunctorMap
  have : Presheaf.IsLocallyInjective (fppfTopologyAlgebraic R) q := by
    rw [fppfTopologyAlgebraic_eq_fppfTopology]
    exact Presheaf.isLocallyInjective_whisker _ Jbig _ η.moduliFunctorMap
  exact η.fppfLocally_isomorphicOver_iff_of_whisker (Sp) x y B

private theorem moduliSheaf_presentation
    [HasWeakSheafify Jbig (Type w)] (p : F.moduliFunctor ⟶ (M).obj)
    [Presheaf.IsLocallyInjective Jbig p] [Presheaf.IsLocallySurjective Jbig p] :
    let q := Functor.whiskerLeft (Sp).op p
    Presheaf.IsLocallyInjective (fppfTopologyAlgebraic R) q ∧
    Presheaf.IsLocallySurjective (fppfTopologyAlgebraic R) q ∧
    Presieve.IsSeparated (fppfTopologyAlgebraic R) ((Sp).op ⋙ (M).obj) := by
  intro q
  have hi : Presheaf.IsLocallyInjective (fppfTopologyAlgebraic R) q := by
    rw [fppfTopologyAlgebraic_eq_fppfTopology]
    exact Presheaf.isLocallyInjective_whisker _ Jbig _ p
  have hs : Presheaf.IsLocallySurjective (fppfTopologyAlgebraic R) q := by
    rw [fppfTopologyAlgebraic_eq_fppfTopology]
    exact Presheaf.isLocallySurjective_whisker _ Jbig _ p
  have hM : Presieve.IsSheaf Jbig (M).obj :=
    (isSheaf_iff_isSheaf_of_type Jbig _).mp (G.moduliSheaf Jbig).property
  exact ⟨hi, hs, isSeparated_algSpec_fppfTopologyAlgebraic hM.isSeparated⟩

/-- The moduli sheaf has closed affine diagonal exactly when local
isomorphism in the source is cut out by ideals on affine tests. -/
theorem isSeparated_moduliSheaf_iff
    [Presheaf.IsLocallyInjective Jbig η.moduliFunctorMap]
    [Presheaf.IsLocallySurjective Jbig η.moduliFunctorMap]
    [HasWeakSheafify Jbig (Type w)] [(Jbig).WEqualsLocallyBijective (Type w)] :
    (opOp (CommAlgCat R) ⋙ (Sp).op ⋙ (M).obj).IsSeparated U ↔
    ∀ ⦃A : CommAlgCat.{u} R⦄ (x y : F.obj (.mk (op ((Sp).obj (op A))))),
      ∃ I : Ideal A, I.CutsOutOn (FppfLocally (F.IsomorphicOver (Sp) x y)) := by
  let p := η.moduliFunctorMap ≫ toSheafify Jbig G.moduliFunctor
  let q := Functor.whiskerLeft (Sp).op p
  obtain ⟨hi, hs, hM⟩ := moduliSheaf_presentation (F := F) (G := G) p
  exact F.isSeparated_iff_isomorphicOver (Sp) q hM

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
  obtain ⟨hi, hs, hM⟩ := moduliSheaf_presentation (F := F) (G := G) p
  exact F.exists_isSeparated_and_fg_agreementIdeal_iff_isomorphicOver (Sp) q hM

end CategoryTheory.Pseudofunctor.StrongTrans
