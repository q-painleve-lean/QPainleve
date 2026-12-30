/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Exceptional.Sheaf
public import QPainleve.AlgebraicGeometry.Blowup.Derived.Normal
import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.LineBundle
import QPainleve.AlgebraicGeometry.Modules.Perfect.Ample
import QPainleve.AlgebraicGeometry.Modules.Perfect.ChangeModel
import QPainleve.AlgebraicGeometry.Blowup.Tower.Ample.Existence
import QPainleve.AlgebraicGeometry.IdealSheaf.RegularPair
import TauCeti.AlgebraicGeometry.IdealSheaf.ResidueField
import TauCeti.Algebra.Homology.DerivedCategory.Grothendieck

/-! # Generation by pullbacks and total exceptional sheaves -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.Pretriangulated CategoryTheory.MonoidalCategory DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData
open TauCeti.AlgebraicGeometry.LineBundleClass

universe u v

namespace TauCeti.AlgebraicGeometry.BlowupTower.IsRegularPointTower

variable {X Y : Scheme.{u}} {n : ℕ} {T : BlowupTower X n Y}
    [IsLocallyNoetherian X] {H : InvertibleSheaf X} (hH : (LineBundleClass.mk H).IsAmple)
    (hT : IsRegularPointTower X T)

local notation "S[" Z "]" => singleFunctor (Scheme.Modules Z) 0
local notation "B[" f ", " L "]" => ObjectProperty.FullSubcategory.obj
  (Functor.obj (InvertibleSheaf.pullback f) L)
include hH hT in
private theorem isPerfect_le_of_pullback_of_exceptionalSheaf_small :
    ∀ [HasDerivedCategory.{u} Y.Modules]
    (P : ObjectProperty (DerivedCategory Y.Modules)) [P.IsTriangulated] [P.IsStableUnderRetracts]
    (_ : ∀ L, P ((S[Y]).obj (B[T.toBase, L])))
    (_ : ∀ j, P ((S[Y]).obj (T.exceptionalSheaf j))),
    isPerfect Y ≤ P := by
  induction hT with
  | nil =>
    intro _ P _ _ hp he
    rw [← triangEnvelope_invertibleSheaf_eq_isPerfect hH, triangEnvelope_le_iff, ofObj_le_iff]
    intro L
    rw [toBase_nil] at hp
    exact P.prop_of_iso ((S[X]).mapIso ((SheafOfModules.isInvertible X).ι.mapIso
      ((InvertibleSheaf.pullbackId X).app L))) (hp L)
  | @snoc n Y T hT p hpc hreg hdim ih =>
    intro _ P _ _ hp he
    let := IsGrothendieckAbelian.hasDerivedCategory Y.Modules
    have := T.isLocallyNoetherian
    let I : Y.IdealSheafData := vanishingIdeal ⟨closure {p}, isClosed_closure⟩
    let f := I.blowupToBase
    obtain ⟨L, hL⟩ := T.exists_isAmple_top hH
    have : CompactSpace Y := hL.compactSpace
    have hprev : isPerfect Y ≤ P.inverseImage f.derivedPullback := by
      refine ih (P.inverseImage f.derivedPullback) ?_ ?_
      · intro M
        obtain ⟨e⟩ := Scheme.Hom.nonempty_iso_derivedPullback_singleFunctor_pullback_of_comp
          (T.toBase_snoc I).symm M 0
        exact P.prop_of_iso e.symm (hp M)
      · intro j
        exact P.prop_of_iso (T.derivedPullbackExceptionalSheafIso I j 0).symm (he j.castSucc)
    let s : Set ℕ := Set.univ
    let A (i : s) := (TauCeti.tensorPow L i.val).dual
    have hs : ∃ᶠ n in Filter.atTop, n ∈ s := Filter.Frequently.of_forall fun _ ↦ Set.mem_univ _
    refine I.isPerfect_le_of_pullback_of_normalPushforward ?_ A
      (triangEnvelope_tensorPow_dual_eq_isPerfect hL hs) ?_ ?_ ?_
    · intro x hx
      have heq : x = p := by
        change x ∈ (I.support : Set Y) at hx
        simpa only [I, coe_support_vanishingIdeal, TopologicalSpace.Closeds.coe_mk,
          hpc.closure_eq, Set.mem_singleton_iff] using hx
      subst x
      obtain ⟨U, hU, -, a, b, hab, -⟩ :=
        exists_mem_le_span_pair_vanishingIdeal_closure_singleton hdim
          (TopologicalSpace.Opens.mem_top p)
      exact ⟨U, hU, a, b, hab⟩
    · have : IsClosedImmersion (Y.fromSpecResidueField p) :=
        isClosed_singleton_iff_isClosedImmersion.mp hpc
      have : Subsingleton (LineBundleClass I.subscheme) := by
        unfold I
        rw [← Y.ker_fromSpecResidueField_eq_vanishingIdeal]
        exact (pullbackEquiv (asIso (Y.fromSpecResidueField p).toImage)).injective.subsingleton
      exact fun _ ↦ Subsingleton.elim _ _
    · intro i
      obtain ⟨e⟩ := f.nonempty_iso_derivedPullback_singleFunctor_invertibleSheaf (A i) 0
      exact P.prop_of_iso e (hprev _ (isPerfect_singleFunctor_obj
        (Y.isInvertible_le_isFiniteLocallyFree _ (A i).property) 0))
    · simpa only [exceptionalSheaf_snoc_last] using he (Fin.last n)

include hH hT in
/-- A thick subcategory containing pullbacks of line bundles from the base and all
total exceptional sheaves contains every perfect complex on the top of the tower. -/
theorem isPerfect_le_of_pullback_of_exceptionalSheaf :
    ∀ [HasDerivedCategory.{v} Y.Modules]
    (P : ObjectProperty (DerivedCategory Y.Modules)) [P.IsTriangulated] [P.IsStableUnderRetracts]
    (_ : ∀ L, P ((S[Y]).obj (B[T.toBase, L])))
    (_ : ∀ j, P ((S[Y]).obj (T.exceptionalSheaf j))),
    isPerfect Y ≤ P := by
  intro _ P _ _ hp he
  apply isPerfect_le_of_changeModel
  intro _ W _ _ h
  exact hT.isPerfect_le_of_pullback_of_exceptionalSheaf_small hH W
    (fun L ↦ h _ (hp L)) (fun j ↦ h _ (he j))

end TauCeti.AlgebraicGeometry.BlowupTower.IsRegularPointTower
