/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.FittingIdeal.GeneratorLocus
public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Containment
import QPainleve.AlgebraicGeometry.Scheme.GeometricPoint

/-!
# Relative generator bounds
For a family of finite type modules, the locus in the base on which
the fibre has at most n generators locally is open when the support is
closed over the base. This does not require the ambient morphism to be proper.
-/

public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X S Y T Z : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]
    (f : X ⟶ S) (n : ℕ)

/-- The base points over which the generator bound holds everywhere. -/
def relativeGeneratorLocus : Set S := M.supportInside f (M.fiberRankLELocus n)

/-- Express the relative bound as containment of the support in the generator locus. -/
theorem relativeGeneratorLocus_def :
    M.relativeGeneratorLocus f n = M.supportInside f (M.fiberRankLELocus n) := by rfl

/-- Equivalently, the bound holds at every point of the entire fibre. -/
theorem subset_relativeGeneratorLocus_iff (V : Set S) :
    V ⊆ M.relativeGeneratorLocus f n ↔ f ⁻¹' V ⊆ M.fiberRankLELocus n := by
  rw [relativeGeneratorLocus_def, subset_supportInside_iff]
  refine ⟨fun h x hx ↦ ?_, fun h _ hx ↦ h hx.1⟩
  by_contra hn
  exact hn (h ⟨hx, M.mem_stalkSupport_of_notMem_fiberRankLELocus hn⟩)

@[simp] theorem mem_relativeGeneratorLocus {s : S} :
    s ∈ M.relativeGeneratorLocus f n ↔ f ⁻¹' {s} ⊆ M.fiberRankLELocus n := by
  rw [← Set.singleton_subset_iff, subset_relativeGeneratorLocus_iff]

/-- Openness only requires a closed model over the base whose image
contains the points where the generator bound fails. -/
theorem isOpen_relativeGeneratorLocus (i : Z ⟶ X)
    (h : ∀ x, x ∉ M.fiberRankLELocus n → x ∈ Set.range i)
    (hi : IsClosedMap (i ≫ f)) : IsOpen (M.relativeGeneratorLocus f n) := by
  apply M.isOpen_supportInside f i _ _ hi
  exact Set.Subset.antisymm
    (fun _ hx ↦ ⟨M.mem_stalkSupport_of_notMem_fiberRankLELocus hx.2, hx.2⟩)
    (fun x hx ↦ ⟨h x hx.2, hx.2⟩)

variable {p : Y ⟶ X} {q : Y ⟶ T} {g : T ⟶ S} (H : IsPullback p q f g)

include H in
/-- The relative generator locus commutes with arbitrary base change. -/
theorem relativeGeneratorLocus_of_isPullback :
    ((pullback p).obj M).relativeGeneratorLocus q n = g ⁻¹' M.relativeGeneratorLocus f n := by
  rw [relativeGeneratorLocus_def, relativeGeneratorLocus_def, fiberRankLELocus_pullback,
    M.supportInside_of_isPullback f H]

include H in
/-- Pullback along a test family detects factorization through the locus. -/
theorem range_subset_relativeGeneratorLocus_iff :
    Set.range g ⊆ M.relativeGeneratorLocus f n ↔
      ((pullback p).obj M).fiberRankLELocus n = ⊤ := by
  rw [← Set.preimage_eq_univ_iff, ← M.relativeGeneratorLocus_of_isPullback f n H,
    ← Set.univ_subset_iff, subset_relativeGeneratorLocus_iff, Set.preimage_univ,
    Set.univ_subset_iff, TopologicalSpace.Opens.coe_eq_univ]

/-- A global bound is equivalent to the same bound on all geometric fibres
of any given morphism. -/
theorem fiberRankLELocus_eq_top_iff_geometric_fibers :
    M.fiberRankLELocus n = ⊤ ↔
      ∀ (K : Type u) [Field K] [IsAlgClosed K] (x : Spec (.of K) ⟶ S),
        ((pullback (Limits.pullback.fst f x)).obj M).fiberRankLELocus n = ⊤ := by
  refine ⟨fun h K _ _ x ↦ ?_, fun h ↦ ?_⟩
  · rw [fiberRankLELocus_pullback, h, Hom.preimage_top]
  · apply (Scheme.Opens.eq_top_iff_forall_geometric _).mpr
    intro K _ _ x
    have hc := (M.range_subset_relativeGeneratorLocus_iff f n
      (IsPullback.of_hasPullback f (x ≫ f))).mpr (h K _)
    exact fun _ ⟨y, hy⟩ ↦ (M.subset_relativeGeneratorLocus_iff f n _).mp hc
      (hy ▸ Set.mem_range_self (f := ⇑(x ≫ f)) y)

end AlgebraicGeometry.Scheme.Modules
