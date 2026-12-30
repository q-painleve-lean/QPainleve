/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Generation.Interval
public import QPainleve.AlgebraicGeometry.Modules.Derived.Twist.Generation
public import QPainleve.AlgebraicGeometry.Modules.Ext.TensorOrthogonal
import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Pushforward

/-! # Sharp generation for multiplicative sequences of line bundles -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open DerivedCategory TauCeti.AlgebraicGeometry CategoryTheory.MonoidalCategory
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u w

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]
    (M : ℤ → X.Modules)
    (e : ∀ a b, M a ⊗ M b ≅ M (a + b))
    {ι : Type*} [Fintype ι]

local notation "O" => fun m : ℤ ↦ (Functor.obj (singleFunctor X.Modules (0 : ℤ)) (M m))

include e in
/-- When all intermediate negative twists are acyclic the number of frames
is the sharp threshold for a consecutive interval of generators. -/
theorem triangEnvelope_singleFunctor_Ico_eq_iff [Nonempty X]
    (s : ι → (𝟙_ X.Modules ⟶ M 1)) (hs : ∀ x : X, ∃ i, IsIso ((linearStalkFunctor x).map (s i)))
    (hv : ∀ m : ℤ, -(Fintype.card ι : ℤ) < m → m < 0 →
      ∀ q : ℕ, Subsingleton (Cohomology (M m) q)) (a b : ℤ)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (M b)] :
    (ObjectProperty.ofObj (fun i : Set.Ico a b ↦ (O) i.val)).triangEnvelope =
      (ObjectProperty.ofObj (O)).triangEnvelope ↔ a + Fintype.card ι ≤ b := by
  obtain ⟨N, ⟨u⟩, -⟩ := MonoidalCategory.IsInvertible.exists_tensorIso (M b)
  let v : M 1 ⊗ (M (b - 1) ⊗ N) ≅ 𝟙_ X.Modules :=
    (α_ _ _ _).symm ≪≫ whiskerRightIso (e 1 (b - 1) ≪≫
      eqToIso (congrArg M (show 1 + (b - 1) = b by lia))) N ≪≫ u
  have : MonoidalCategory.IsInvertible (M 1) := .of_tensorIso v (β_ _ _ ≪≫ v)
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨i, -⟩ := hs x
  have : Nonempty ι := ⟨i⟩
  refine ObjectProperty.triangEnvelope_ofObj_Ico_eq_iff (O) a b (Fintype.card ι) Fintype.card_pos
    (fun P _ _ ↦ P.prop_singleFunctor_of_tensor_add M e s hs 0 a) ?_ ?_
  · intro _
    rw [← cohomologySupport_eq_empty_iff, cohomologySupport_singleFunctor,
      stalkSupport_eq_univ_of_isInvertible]
    exact Set.univ_nonempty.ne_empty
  · intro hlt j
    obtain ⟨ha, hb⟩ := j.property
    exact subsingleton_hom_shift_of_tensor_add M e (hv _ (by lia) (by lia))

end AlgebraicGeometry.Scheme.Modules
