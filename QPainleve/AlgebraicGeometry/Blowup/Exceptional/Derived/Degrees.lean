/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Exceptional.Derived.Filtration
import QPainleve.Logic.Predicate

/-! # The surviving degree of an exceptional quotient -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

open CategoryTheory.MonoidalCategory TopologicalSpace

open AlgebraicGeometry.Scheme.IdealSheafData

namespace IsClosed

variable {X : Scheme.{u}} {p : X}

local notation "Iₚ" => Scheme.Hom.ker (Scheme.fromSpecResidueField X p)
local notation "Y" => blowup Iₚ
local notation "π" => blowupToBase Iₚ
local notation "E" => comap Iₚ π

/-- For a closed point of local dimension two with regular local ring,
vanishing in degree `q` of the corresponding projective-line cohomology
gives vanishing in degree `q` of the direct image of the Cartier quotient. -/
private theorem isZero_higherDirectImage_pointBlowup_exceptional_quotient_of_subsingleton
    (hp : IsClosed ({p} : Set X)) [IsRegularLocalRing (X.presheaf.stalk p)]
    (hdim : ringKrullDim (X.presheaf.stalk p) = 2)
    (a : LineBundleClass X) (m : ℤ) (M : InvertibleSheaf Y)
    (hM : LineBundleClass.mk M = LineBundleClass.pullback π a * (Iₚ).blowupExceptionalClass ^ m)
    (q : ℕ) (hq : Subsingleton (Cohomology (Proj.twistingSheaf
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule (X.residueField p)
        (Fin 2 → X.residueField p)) (-m)) q)) :
    IsZero (((π).higherDirectImage q).obj (M.obj ⊗ (E).pushforwardSubscheme)) := by
  obtain ⟨e⟩ := nonempty_cohomologyAddEquiv_pointBlowup_exceptional_quotient hp hdim a m M hM q
  exact (π).isZero_higherDirectImage_of_closure_stalkSupport_subset_fiber _
    (closure_stalkSupport_tensor_exceptional_subset_fiber hp M.obj) q
    (Function.Injective.subsingleton e.injective)

/-- For the restriction quotient of the twist by `mE`, degree zero survives
exactly for `m ≤ 0` and degree one exactly for `2 ≤ m`. All other higher direct
images vanish. -/
theorem isZero_higherDirectImage_pointBlowup_exceptional_quotient_iff
    (hp : IsClosed ({p} : Set X)) [IsRegularLocalRing (X.presheaf.stalk p)]
    (hdim : ringKrullDim (X.presheaf.stalk p) = 2)
    (a : LineBundleClass X) (m : ℤ) (M : InvertibleSheaf Y)
    (hM : LineBundleClass.mk M = LineBundleClass.pullback π a * (Iₚ).blowupExceptionalClass ^ m)
    (q : ℕ) :
    IsZero (((π).higherDirectImage q).obj (M.obj ⊗ (E).pushforwardSubscheme)) ↔
      (q = 0 → 0 < m) ∧ (q = 1 → m ≤ 1) := by
  refine QPainleve.iff_of_forall_of_unique_exception
    (P := fun n ↦ IsZero (((π).higherDirectImage n).obj (M.obj ⊗ (E).pushforwardSubscheme)))
    (Q := fun n ↦ (n = 0 → 0 < m) ∧ (n = 1 → m ≤ 1)) ?_ ?_ (by intros; omega) q
  · let := HasDerivedCategory.standard X.Modules
    let := HasDerivedCategory.standard (Y).Modules
    intro hall n
    have := (isZero_totalDirectImage_pointBlowup_exceptional_quotient_iff hp hdim a m M hM).mp
      (((pushforward π).isZero_rightDerivedFunctor_singleFunctor_obj_iff _).mpr hall)
    omega
  rintro n ⟨h₀, h₁⟩
  let b := Pi.basisFun (X.residueField p) (Fin 2)
  refine isZero_higherDirectImage_pointBlowup_exceptional_quotient_of_subsingleton
    hp hdim a m M hM n ?_
  match n with
  | 0 =>
    exact TauCeti.SymmetricAlgebra.subsingleton_cohomology_zero_twistingSheaf_of_neg
      (neg_lt_zero.mpr (h₀ rfl)) b
  | 1 =>
    exact b.subsingleton_cohomology_twistingSheaf_of_neg_card_lt (m := -m) (q := 1)
      (by rw [Fintype.card_fin]; omega) (by decide)
  | n + 2 =>
    exact b.subsingleton_cohomology_proj_of_card_le _ (n + 2) (by rw [Fintype.card_fin]; omega)

end IsClosed
