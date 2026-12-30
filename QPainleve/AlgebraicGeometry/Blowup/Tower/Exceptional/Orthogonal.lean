/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Exceptional.Sheaf
public import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Unit
import QPainleve.AlgebraicGeometry.Blowup.Exceptional.Derived.Normal
import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.LineBundle
import QPainleve.AlgebraicGeometry.EffectiveCartierDivisor.Normal.Derived
import TauCeti.AlgebraicGeometry.IdealSheaf.ResidueField
import TauCeti.Algebra.Homology.DerivedCategory.Grothendieck
import QPainleve.CategoryTheory.Triangulated.Orthogonal.Adjunction

/-! # Direct images and semiorthogonality of total exceptional sheaves -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.Pretriangulated CategoryTheory.MonoidalCategory DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData

universe u v w

namespace TauCeti.AlgebraicGeometry.BlowupTower

variable {X Y : Scheme.{u}} {n : ℕ} (T : BlowupTower X n Y)
    [HasDerivedCategory.{v} Y.Modules] (I : Y.IdealSheafData)
    [HasDerivedCategory.{w} I.blowup.Modules]

/-- Under the structure sheaf direct image hypotheses, direct image along the last
blowup recovers every earlier total exceptional sheaf. -/
theorem nonempty_iso_totalDirectImage_exceptionalSheaf_snoc_castSucc
    (hf : ∀ U, IsIso (I.blowupToBase.app U))
    (h : ∀ q : ℕ, IsZero ((I.blowupToBase.higherDirectImage (q + 1)).obj (𝟙_ I.blowup.Modules)))
    (j : Fin n) :
    Nonempty ((singleFunctor _ 0).obj (T.exceptionalSheaf j) ≅
      I.blowupToBase.totalDirectImage.obj
        ((singleFunctor _ 0).obj ((T.snoc I).exceptionalSheaf j.castSucc))) := by
  let V (M : FiniteLocallyFreeSheaf Y) := (singleFunctor _ 0).obj M.obj
  have hk : (ofObj V).triangEnvelope ((singleFunctor _ 0).obj (T.exceptionalSheaf j)) := by
    rw [T.exceptionalSheaf_def]
    refine (T.totalExceptional j).property.prop_normalPushforward ?_ ?_
    · exact le_triangEnvelope _ _ (ofObj_apply V
        ⟨_, Y.isInvertible_le_isFiniteLocallyFree _ (SheafOfModules.isInvertible_unit _)⟩)
    · exact le_triangEnvelope _ _ (ofObj_apply V
        ((InvertibleSheaf.toFiniteLocallyFree Y).obj
          (T.totalExceptional j).property.toInvertibleSheaf.dual))
  have hu :=
    I.blowupToBase.triangEnvelope_vectorBundle_le_isoLocus_derivedPullbackAdj_unit hf h _ hk
  have hi := (NatTrans.isoLocus_iff _ _).mp hu
  exact ⟨asIso (I.blowupToBase.derivedPullbackAdj.unit.app
      ((singleFunctor _ 0).obj (T.exceptionalSheaf j))) ≪≫
    I.blowupToBase.totalDirectImage.mapIso (T.derivedPullbackExceptionalSheafIso I j 0)⟩

end TauCeti.AlgebraicGeometry.BlowupTower

namespace TauCeti.AlgebraicGeometry.BlowupTower.IsRegularPointTower

variable {X Y : Scheme.{u}} {n : ℕ} {T : BlowupTower X n Y}
    [IsLocallyNoetherian X]
    (hT : IsRegularPointTower X T)

local notation "S[" Z "]" => singleFunctor (Scheme.Modules Z) 0
local notation "B[" f ", " L "]" => ObjectProperty.FullSubcategory.obj
  (Functor.obj (InvertibleSheaf.pullback f) L)
local notation "P[" Z ", " f "]" => ObjectProperty.triangEnvelope (ofObj fun L ↦
  Functor.obj (S[Z]) (B[f, L]))

include hT in
/-- Each total exceptional sheaf is right orthogonal to the pullback block.
For earlier exceptional sheaves this follows by adjunction and the unit isomorphism. -/
theorem rightOrthogonal_pullback_exceptionalSheaf :
    ∀ [HasDerivedCategory.{u} Y.Modules] (j : Fin n),
      (P[Y, T.toBase]).rightOrthogonal ((S[Y]).obj (T.exceptionalSheaf j)) := by
  induction hT with
  | nil => intro _ j; exact Fin.elim0 j
  | @snoc n Y T hT p hp hreg hdim ih =>
    intro _ j
    let := IsGrothendieckAbelian.hasDerivedCategory Y.Modules
    have := T.isLocallyNoetherian
    let I : Y.IdealSheafData := vanishingIdeal ⟨closure {p}, isClosed_closure⟩
    let f := I.blowupToBase
    let A (M : InvertibleSheaf X) := (S[Y]).obj (B[T.toBase, M])
    let D (M : InvertibleSheaf X) := (S[I.blowup]).obj (B[(T.snoc I).toBase, M])
    have e (M : InvertibleSheaf X) : Nonempty (f.derivedPullback.obj (A M) ≅ D M) :=
      Scheme.Hom.nonempty_iso_derivedPullback_singleFunctor_pullback_of_comp
        (T.toBase_snoc I).symm M 0
    refine (f.derivedPullbackAdj.rightOrthogonal_triangEnvelope_ofObj_iff A D e _).mpr ?_
    induction j using Fin.lastCases with
    | last =>
      rw [exceptionalSheaf_snoc_last]
      exact fun _ g _ ↦ (isZero_totalDirectImage_normalPushforward_point hp hdim).eq_of_tgt g 0
    | cast j =>
      obtain ⟨a⟩ := T.nonempty_iso_totalDirectImage_exceptionalSheaf_snoc_castSucc I
        (isIso_app_blowupToBase_vanishingIdeal_closure_singleton hp hdim)
        (isZero_higherDirectImage_blowupToBase_vanishingIdeal_closure_singleton hp hdim) j
      exact (ofObj A).triangEnvelope.rightOrthogonal.prop_of_iso a (ih j)

include hT in
/-- There are no maps in any degree from an earlier total exceptional sheaf to a
later one. Thus the exceptional sheaves are semiorthogonal in reverse blowup order. -/
theorem rightOrthogonal_exceptionalSheaf_of_lt :
    ∀ [HasDerivedCategory.{u} Y.Modules] {i j : Fin n}, i < j →
      (singleton ((S[Y]).obj (T.exceptionalSheaf i))).triangEnvelope.rightOrthogonal
        ((S[Y]).obj (T.exceptionalSheaf j)) := by
  induction hT with
  | nil => intro _ i; exact Fin.elim0 i
  | @snoc n Y T hT p hp hreg hdim ih =>
    intro _ i j hij
    let := IsGrothendieckAbelian.hasDerivedCategory Y.Modules
    have := T.isLocallyNoetherian
    let I : Y.IdealSheafData := vanishingIdeal ⟨closure {p}, isClosed_closure⟩
    let f := I.blowupToBase
    induction i using Fin.lastCases with
    | last => exact False.elim (not_lt_of_ge (Fin.le_last _) hij)
    | cast i =>
      let A (_ : Unit) := (S[Y]).obj (T.exceptionalSheaf i)
      let D (_ : Unit) := (S[I.blowup]).obj ((T.snoc I).exceptionalSheaf i.castSucc)
      refine (f.derivedPullbackAdj.rightOrthogonal_triangEnvelope_ofObj_iff A D
        (fun _ ↦ ⟨T.derivedPullbackExceptionalSheafIso I i 0⟩) _).mpr ?_
      induction j using Fin.lastCases with
      | last =>
        rw [exceptionalSheaf_snoc_last]
        exact fun _ g _ ↦ (isZero_totalDirectImage_normalPushforward_point hp hdim).eq_of_tgt g 0
      | cast j =>
        obtain ⟨a⟩ := T.nonempty_iso_totalDirectImage_exceptionalSheaf_snoc_castSucc I
          (isIso_app_blowupToBase_vanishingIdeal_closure_singleton hp hdim)
          (isZero_higherDirectImage_blowupToBase_vanishingIdeal_closure_singleton hp hdim) j
        exact (ofObj A).triangEnvelope.rightOrthogonal.prop_of_iso a
          (ih (Fin.castSucc_lt_castSucc_iff.mp hij))

end TauCeti.AlgebraicGeometry.BlowupTower.IsRegularPointTower
