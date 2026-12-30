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
/-- For a multiplicative family it suffices to cover the scheme by frames of
the degree-one term and test membership over one interval of that length. -/
theorem prop_singleFunctor_of_tensor_add [PreservesFiniteLimits (tensorLeft (M 1))]
    (s : ι → (𝟙_ X.Modules ⟶ M 1)) (hs : ∀ x : X, ∃ i, IsIso ((linearStalkFunctor x).map (s i)))
    (P : ObjectProperty (DerivedCategory X.Modules))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (a : ℤ) (h : ∀ m : ℤ, a ≤ m → m < a + Fintype.card ι → P ((O) m)) (b : ℤ) :
    P ((O) b) :=
  prop_singleFunctor_of_consecutive_twists P (M 1) s M
    (fun m ↦ e 1 m ≪≫ eqToIso (congrArg M (add_comm 1 m)))
    (fun _ x _ ↦ hs x) 0 a h b

variable [∀ n, TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X (M n)]

include e in
/-- Acyclicity of the difference twist implies graded orthogonality. -/
theorem subsingleton_hom_shift_of_tensor_add {a b : ℤ}
    (h : ∀ q : ℕ, Subsingleton (Cohomology (M (a - b)) q)) (j : ℤ) :
    Subsingleton ((O) b ⟶ ((O) a)⟦j⟧) := by
  let L : InvertibleSheaf X := ⟨M b, inferInstance⟩
  let u : L.obj ⊗ M (a - b) ≅ M a :=
    e b (a - b) ≪≫ eqToIso (congrArg M (by lia : b + (a - b) = a))
  exact (subsingleton_hom_singleFunctor_shift_iff_of_tensorIso L _ _ u.symm).mpr h j

include e in
/-- When all intermediate negative twists are acyclic the number of frames
is the sharp threshold for a consecutive interval of generators. -/
theorem triangEnvelope_singleFunctor_Ico_eq_iff [Nonempty X] [Nonempty ι]
    (s : ι → (𝟙_ X.Modules ⟶ M 1)) (hs : ∀ x : X, ∃ i, IsIso ((linearStalkFunctor x).map (s i)))
    (hv : ∀ m : ℤ, -(Fintype.card ι : ℤ) < m → m < 0 →
      ∀ q : ℕ, Subsingleton (Cohomology (M m) q)) (a b : ℤ) :
    (ObjectProperty.ofObj (fun i : Set.Ico a b ↦ (O) i.val)).triangEnvelope =
      (ObjectProperty.ofObj (O)).triangEnvelope ↔ a + Fintype.card ι ≤ b := by
  refine ObjectProperty.triangEnvelope_ofObj_Ico_eq_iff (O) (Fintype.card ι) Fintype.card_pos
    (fun P _ _ ↦ prop_singleFunctor_of_tensor_add M e s hs P) ?_ ?_ a b
  · intro j
    rw [← cohomologySupport_eq_empty_iff, cohomologySupport_singleFunctor,
      stalkSupport_eq_univ_of_isInvertible]
    exact Set.univ_nonempty.ne_empty
  · intro x y hxy hy
    exact subsingleton_hom_shift_of_tensor_add M e (hv _ (by lia) (by lia))

end AlgebraicGeometry.Scheme.Modules
