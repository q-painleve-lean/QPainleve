/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Exceptional.Flag.Duality
public import QPainleve.CategoryTheory.Triangulated.Filtration.SingleDegree

/-! # Testing the normal factors of an exceptional flag -/

public section

open CategoryTheory.Abelian DerivedCategory CategoryTheory.ObjectProperty
open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory TauCeti.AlgebraicGeometry
open LineBundleClass
open AlgebraicGeometry.Scheme.IdealSheafData AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules CategoryTheory.MonoidalCategory
open CategoryTheory.Pretriangulated

universe u v

namespace TauCeti.AlgebraicGeometry.BlowupTower.IsExceptionalFlag

variable {X Y : Scheme.{u}} {n m : ℕ} {T : BlowupTower X n Y}
    {σ : Fin (m + 1) ↪o Fin n} {J : Fin n → Y.IdealSheafData}
    (h : T.IsExceptionalFlag σ (J ∘ σ)) (k : Type u) [Field k]
    [Y.Over (Spec (.of k))] [X.Over (Spec (.of k))]
    [T.toBase.IsOver (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (ht : IsRegularPointTower X T)
    (i : Fin (m + 1)) (hJ : ∀ j, (J j).IsEffectiveCartier)
    (hc : ∀ j, (LineBundleClass.mk (hJ j).toInvertibleSheaf)⁻¹ = T.exceptionalClass j)
    [HasDerivedCategory.{u} Y.Modules] [HasDerivedCategory.{v} (ModuleCat.{u} k)]
local notation "F" => (singleFunctor Y.Modules (0 : ℤ))
local notation "G " j:arg => (Functor.obj F
  (ObjectProperty.FullSubcategory.obj (InvertibleSheaf.dual
    (IsEffectiveCartier.toInvertibleSheaf (hJ j))) ⊗ pushforwardSubscheme (J j)))

include h ht hc

/-- A dual line on the total exceptional divisor detects the multiplicity
and degree of the selected normal factor in the filtration. -/
theorem singleDegreeProperty_iff_nonempty_iso_normal
    (he : ∀ j, i ≤ j → ∃ e : projectiveLine k ≅
      (residualFactors (J ∘ σ) j).subscheme, e.hom.IsOver (Spec (.of k)))
    (L : InvertibleSheaf (J (σ i)).subscheme)
    (hL : LineBundleClass.mk L =
      LineBundleClass.pullback (J (σ i)).subschemeι (T.exceptionalTail (σ i)))
    {M : ComposableArrows (DerivedCategory Y.Modules) n}
    (S : M.DistinguishedFactors)
    (hS : ∀ j, (ObjectProperty.singleton (G j)).triangEnvelope (S.obj j))
    (htor : (ofObj fun B : InvertibleSheaf X ↦
      (F).obj ((InvertibleSheaf.pullback T.toBase).obj B).obj).triangEnvelope M.left)
    (d t : ℤ) (r : ℕ) :
    singleDegreeProperty k t r
      ((coevaluationCoefficients k
        ((F).obj ((pushforward (J (σ i)).subschemeι).obj L.obj)) d).obj M.right) ↔
      Nonempty (S.obj (σ i) ≅ ⨁ fun _ : Fin r ↦ (G (σ i))⟦d - t⟧) := by
  obtain ⟨N, hN⟩ := mk_surjective (T.exceptionalTail (σ i))
  let I := J (σ i)
  obtain ⟨e⟩ := mk_eq_mk_iff.mp
    (show LineBundleClass.mk ((InvertibleSheaf.pullback I.subschemeι).obj N) =
        LineBundleClass.mk L by rw [← pullback_mk, hN, hL])
  let B := (InvertibleSheaf.toFiniteLocallyFree Y).obj N
  let u := (F).mapIso (I.tensorPushforwardSubschemeIso B ≪≫ (pushforward I.subschemeι).mapIso
    (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj I.subschemeι B) ≪≫
      (eqToIso (InvertibleSheaf.pullback_obj_obj I.subschemeι N)).symm ≪≫ e))
  have pair (j : Fin n) := (h.hasHomInDegreeZero_exceptionalTail k ht i he N hN
    (hJ j) j (hc j)).of_iso (Iso.refl _) u
  have diag := pair (σ i)
  rw [ite_eq_left rfl] at diag
  obtain ⟨endo, vanish⟩ := h.bijective_algebraMap_and_subsingleton_hom_shift_normal k ht i he
  refine S.singleDegreeProperty_iff_nonempty_iso_biproduct_shift (σ i)
    (fun n ↦ ?_) (fun j hj ↦ ?_) (hS _) vanish endo.2 diag d t r
  · let e := Linear.homCongr k (Iso.refl M.left) ((shiftFunctor _ n).mapIso u)
    exact e.toEquiv.subsingleton_congr.mp
      (h.subsingleton_hom_shift_exceptionalTail_of_mem_triangEnvelope k ht i he N hN htor n)
  · have off := pair j
    rw [ite_eq_right (Ne.symm hj)] at off
    exact triangEnvelope_le_leftOrthogonal_of_subsingleton off.subsingleton _ (hS j)

end TauCeti.AlgebraicGeometry.BlowupTower.IsExceptionalFlag
