/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Generators.Orbit
public import QPainleve.AlgebraicGeometry.Modules.CohomologySupport.Twist
import QPainleve.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Flat

/-! # Generation of consecutive twists on the cohomology support -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open DerivedCategory CategoryTheory.MonoidalCategory

universe u w

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace CategoryTheory.ObjectProperty

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]
    (P : ObjectProperty (DerivedCategory X.Modules))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (N : X.Modules) [PreservesFiniteLimits (tensorRight N)]
    {ι : Type*} [Fintype ι] (s : ι → (𝟙_ X.Modules ⟶ N))

/-- If the sections cover the cohomology supports of a family of successive
twists, as many consecutive twists as there are sections generate all the others.
The complexes need not be bounded, perfect or quasicoherent. -/
theorem prop_of_consecutive_twists (K : ℤ → DerivedCategory X.Modules)
    (e : ∀ m : ℤ, (tensorRight N).mapDerivedCategory.obj (K m) ≅ K (m + 1))
    (hs : ∀ m, ∀ x ∈ cohomologySupport (K m), ∃ i, IsIso ((linearStalkFunctor x).map (s i)))
    (a : ℤ) (h : ∀ m : ℤ, a ≤ m → m < a + Fintype.card ι → P (K m)) (b : ℤ) :
    P (K b) := by
  refine P.prop_of_consecutive_of_support_subset (tensorRight N).mapDerivedCategory K e
    cohomologySupport (fun i ↦ {x | IsIso ((linearStalkFunctor x).map (s i))})
    (fun Y ↦ (cohomologySupport_eq_empty_iff Y).mp)
    Finset.univ (fun i _ Y ↦ ?_) ?_ a h b
  · refine ⟨(derivedTensorWithSection N (N.unitHomEquivTop (s i))).app Y, fun _ _ hT ↦ ?_⟩
    have hZ :=
      cohomologySupport_obj₃_subset_of_derivedTensorWithSection N (N.unitHomEquivTop (s i)) Y hT
    erw [N.unitHomEquivTop.symm_apply_apply] at hZ
    exact hZ
  intro m x hx
  obtain ⟨i, hi⟩ := hs m x hx
  exact ⟨i, Finset.mem_univ _, hi⟩

/-- For individual sheaves, the same test uses only stalk supports. -/
theorem prop_singleFunctor_of_consecutive_twists (M : ℤ → X.Modules)
    (e : ∀ m : ℤ, M m ⊗ N ≅ M (m + 1))
    (hs : ∀ m, ∀ x ∈ (M m).stalkSupport, ∃ i, IsIso ((linearStalkFunctor x).map (s i)))
    (j a : ℤ) (h : ∀ m : ℤ, a ≤ m → m < a + Fintype.card ι →
      P ((singleFunctor _ j).obj (M m))) (b : ℤ) :
    P ((singleFunctor _ j).obj (M b)) := by
  refine P.prop_of_consecutive_twists N s (fun m ↦ (singleFunctor _ j).obj (M m))
    (fun m ↦ ((tensorRight N).mapDerivedCategorySingleFunctor j).app (M m) ≪≫
      (singleFunctor _ j).mapIso (e m)) ?_ a h b
  simpa only [cohomologySupport_singleFunctor] using hs

omit [PreservesFiniteLimits (tensorRight N)] in
/-- A cover by frames of the twisting sheaf gives generation for any family
of successive twists, including twists of a fixed coefficient sheaf. -/
theorem prop_singleFunctor_of_frame_cover (M : ℤ → X.Modules)
    (e : ∀ m : ℤ, M m ⊗ N ≅ M (m + 1))
    (hs : ∀ x : X, ∃ i, IsIso ((linearStalkFunctor x).map (s i)))
    (j a : ℤ) (h : ∀ m : ℤ, a ≤ m → m < a + Fintype.card ι →
      P ((singleFunctor _ j).obj (M m))) (b : ℤ) :
    P ((singleFunctor _ j).obj (M b)) := by
  have : PreservesFiniteLimits (tensorLeft N) := by
    refine (SheafOfModules.preservesFiniteLimits_tensorLeft_iff_flat_stalk
      (R := X.sheaf) N).mpr ?_
    intro x
    obtain ⟨i, hi⟩ := hs x
    have hflat := Module.Flat.of_linearEquiv ((unitStalkLinearEquiv x).trans
      (asIso ((linearStalkFunctor x).map (s i))).toLinearEquiv).symm
    exact hflat
  have := preservesFiniteLimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight N)
  exact P.prop_singleFunctor_of_consecutive_twists N s M e (fun _ x _ ↦ hs x) j a h b

end CategoryTheory.ObjectProperty
