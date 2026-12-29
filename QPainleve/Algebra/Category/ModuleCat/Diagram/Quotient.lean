/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.Diagram.Stability
import QPainleve.Algebra.Category.ModuleCat.Diagram.Edge
import QPainleve.Algebra.Homology.ShortComplex.ModuleCat.Index
import Mathlib.CategoryTheory.Abelian.FunctorCategory

/-!
# Testing index stability on quotient diagrams

Quotients need not have monic arrows to the common module. The gluing
difference retains the kernels of these arrows in its index.
-/

public section

open CategoryTheory.Limits
open LinearMap Submodule Function

universe u

namespace CategoryTheory.Functor

variable {J K ι : Type*} [Category* J] [Field K] {w : J} {j : ι → J}
    (X : J ⥤ ModuleCat.{u} K) (p : ∀ i, j i ⟶ w)

local notation "A" => (fun g : w ⟶ w ↦ ModuleCat.Hom.hom (Functor.map X g))
local notation "P" => (fun i ↦ LinearMap.range (ModuleCat.Hom.hom (Functor.map X (p i))))
local notation "G" Y:arg => (gluingDifference fun i ↦ ModuleCat.Hom.hom (Functor.map Y (p i)))

private theorem quotient_test (D : MorphismProperty J)
    [hker : FiniteDimensional K (ker (G X))]
    [hcok : FiniteDimensional K ((ι → X.obj w) ⧸ range (G X))]
    {Y Z : J ⥤ ModuleCat.{u} K} {i : Y ⟶ X} {π : X ⟶ Z}
    {h : i ≫ π = 0} (hs : (ShortComplex.mk i π h).ShortExact) :
    (¬ Surjective (i.app w).hom →
      (∀ ⦃k l : J⦄ (a : k ⟶ l), D a →
          range (i.app k).hom = (range (i.app l).hom).comap (X.map a).hom) →
      FiniteDimensional K ((ι → Y.obj w) ⧸ range (G Y)) → (G Y).index ≤ 0) ↔
    (¬ IsZero (Z.obj w) →
        (∀ ⦃k l : J⦄ (a : k ⟶ l), D a → Function.Injective (Z.map a).hom) →
        FiniteDimensional K (ker (G Z)) → (G X).index ≤ (G Z).index) := by
  let E := evaluation J (ModuleCat.{u} K)
  have he (k : J) := hs.map_of_exact (E.obj k)
  have hw : IsZero (Z.obj w) ↔ Surjective (i.app w).hom := by
    change IsZero ((ShortComplex.mk i π h).map (E.obj w)).X₃ ↔ _
    rw [← (he w).isIso_f_iff, isIso_iff_mono_and_epi, and_iff_right (he w).mono_f,
      ModuleCat.epi_iff_surjective]
    rfl
  obtain ⟨-, -, hf, ha⟩ :=
    ShortComplex.finiteDimensional_and_index_gluingDifference_of_shortExact
      (M := fun l ↦ E.obj (j l)) (W := E.obj w) (fun l ↦ E.map (p l))
      (ShortComplex.mk i π h) (he w) (fun l ↦ he (j l)) hker hcok
  rw [hw]
  have hd : (∀ ⦃k l : J⦄ (a : k ⟶ l), D a → Function.Injective (Z.map a).hom) ↔
      (∀ ⦃k l : J⦄ (a : k ⟶ l), D a →
          range (i.app k).hom = (range (i.app l).hom).comap (X.map a).hom) := by
    exact ⟨fun h k l a ha ↦ (hs.injective_map_iff_range_app_eq_comap a).mp (h a ha),
      fun h k l a ha ↦ (hs.injective_map_iff_range_app_eq_comap a).mpr (h a ha)⟩
  rw [hd]
  refine imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  constructor
  · intro hn hk
    have hc := hf.mpr hk
    exact (ha hc).trans_le (add_le_of_nonpos_left (hn hc))
  · intro hn hc
    exact add_le_iff_nonpos_left.mp ((ha hc).symm.trans_le (hn (hf.mp hc)))

/-- For finite ambient gluing defects, stability bounds the gluing
index of quotients nonzero on the common vertex and injective
on the selected edges from below by the ambient index. At index one
this amounts to strict positivity. -/
theorem isIndexStable_iff_forall_epi
    [FiniteDimensional K (ker (G X))] [FiniteDimensional K ((ι → X.obj w) ⧸ range (G X))]
    (D : MorphismProperty J)
    (hd : ∀ ⦃k l : J⦄ (a : k ⟶ l), D a → ∀ b : k ⟶ w, ∃ c : l ⟶ w,
      X.map b = X.map a ≫ X.map c)
    (hq : ∀ i, Injective (X.map (p i)).hom)
    (hp : ∀ i (a : j i ⟶ w), ∃ g : w ⟶ w, X.map a = X.map (p i) ≫ X.map g) :
    IsIndexStable A P ↔ HasFiniteDiagonalDefects A P ∧
      ∀ (Z : J ⥤ ModuleCat.{u} K) (π : X ⟶ Z), Epi π → ¬ IsZero (Z.obj w) →
        (∀ ⦃k l : J⦄ (a : k ⟶ l), D a → Function.Injective (Z.map a).hom) →
        FiniteDimensional K (ker (G Z)) → (G X).index ≤ (G Z).index := by
  rw [X.isIndexStable_iff_forall_mono p D hd hq hp]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro hn Z π he
    have hs : (ShortComplex.mk _ π (kernel.condition π)).ShortExact :=
      { exact := ShortComplex.exact_kernel π }
    exact (X.quotient_test p D hs).mp (hn _ _ hs.mono_f)
  · intro hn Y i hm
    have hs : (ShortComplex.mk i _ (cokernel.condition i)).ShortExact :=
      { exact := ShortComplex.exact_cokernel i }
    exact (X.quotient_test p D hs).mpr (hn _ _ hs.epi_g)

end CategoryTheory.Functor
