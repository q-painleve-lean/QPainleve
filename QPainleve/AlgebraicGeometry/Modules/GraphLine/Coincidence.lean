/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.BaseChange.Equivalence
public import QPainleve.AlgebraicGeometry.IdealSheaf.SectionIntersection

/-! # The coincidence ideal of two graph sheaves -/

public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {S X : Scheme.{u}} (f : X ⟶ S)

/-- The ideal cutting out coincidence of the two points in the base.
Project the scheme-theoretic intersection of the supports. -/
def graphCoincidenceIdeal (M N : f.graphLineProperty.FullSubcategory) : S.IdealSheafData :=
  (f.graphLineIdeal M ⊔ f.graphLineIdeal N).map f

theorem graphCoincidenceIdeal_def (M N : f.graphLineProperty.FullSubcategory) :
    f.graphCoincidenceIdeal M N = (f.graphLineIdeal M ⊔ f.graphLineIdeal N).map f := by rfl

theorem graphCoincidenceIdeal_comm (M N : f.graphLineProperty.FullSubcategory) :
    f.graphCoincidenceIdeal M N = f.graphCoincidenceIdeal N M := by
  rw [graphCoincidenceIdeal_def, graphCoincidenceIdeal_def, sup_comm]

@[simp] theorem graphCoincidenceIdeal_self (M : f.graphLineProperty.FullSubcategory) :
    f.graphCoincidenceIdeal M M = ⊥ := by
  obtain ⟨s, hs, he⟩ := f.exists_closed_section_graphLineIdeal M
  rw [graphCoincidenceIdeal_def, he, sup_idem, ← Scheme.IdealSheafData.map_bot,
    ← Scheme.IdealSheafData.map_comp, s.id, Scheme.IdealSheafData.map_id]

open Scheme.IdealSheafData

variable (M N : f.graphLineProperty.FullSubcategory)

/-- The coincidence ideal vanishes exactly when the two annihilator ideals agree. -/
theorem graphCoincidenceIdeal_eq_bot_iff :
    f.graphCoincidenceIdeal M N = ⊥ ↔ f.graphLineIdeal M = f.graphLineIdeal N := by
  obtain ⟨s, hs, he⟩ := f.exists_closed_section_graphLineIdeal M
  obtain ⟨t, ht, he'⟩ := f.exists_closed_section_graphLineIdeal N
  rw [graphCoincidenceIdeal_def, he, he', t.map_sup_ker, ← le_bot_iff, ← le_map_iff_comap_le,
    map_bot, ker_le_ker_iff_of_comp_eq_id _ _ s.id t.id]
  exact ⟨fun h ↦ congrArg Scheme.Hom.ker h,
    fun h ↦ (ker_le_ker_iff_of_comp_eq_id _ _ s.id t.id).mp h.le⟩

/-- Coincidence at a base point means that the point of either graph
above it belongs to the support of the other. -/
theorem mem_support_graphCoincidenceIdeal_iff (s : SplitEpi f)
    (he : f.graphLineIdeal N = s.section_.ker) (x : S) :
    x ∈ (f.graphCoincidenceIdeal M N).support ↔ s.section_ x ∈ (f.graphLineIdeal M).support := by
  obtain ⟨t, ht, ht'⟩ := f.exists_closed_section_graphLineIdeal N
  have h := (ker_le_ker_iff_of_comp_eq_id _ _ t.id s.id).mp (ht'.symm.trans he).le
  have : IsClosedImmersion s.section_ := h ▸ ht
  rw [graphCoincidenceIdeal_def, he, s.map_sup_ker, support_comap]
  rfl

/-- The coincidence locus has full support exactly when the underlying
closed sets of the two graph ideals agree. -/
theorem support_graphCoincidenceIdeal_eq_top_iff :
    (f.graphCoincidenceIdeal M N).support = ⊤ ↔
      (f.graphLineIdeal M).support = (f.graphLineIdeal N).support := by
  suffices h : ∀ M N : f.graphLineProperty.FullSubcategory,
      (f.graphCoincidenceIdeal M N).support = ⊤ ↔
        (f.graphLineIdeal N).support ≤ (f.graphLineIdeal M).support by
    refine ⟨fun he ↦ le_antisymm ((h N M).mp ?_) ((h M N).mp he),
      fun he ↦ (h M N).mpr he.ge⟩
    rwa [graphCoincidenceIdeal_comm]
  intro P Q
  obtain ⟨s, hs, he⟩ := f.exists_closed_section_graphLineIdeal Q
  rw [← top_le_iff]
  change (∀ ⦃x : S⦄, x ∈ (⊤ : TopologicalSpace.Closeds S) →
    x ∈ (f.graphCoincidenceIdeal P Q).support) ↔
    (↑(f.graphLineIdeal Q).support : Set X) ⊆ (f.graphLineIdeal P).support
  rw [he, support_ker, s.section_.isClosedEmbedding.isClosed_range.closure_eq, Set.range_subset_iff]
  simp only [mem_support_graphCoincidenceIdeal_iff f P Q s he]
  exact ⟨fun h x ↦ h (x := x) trivial, fun h x _ ↦ h x⟩

end AlgebraicGeometry.Scheme.Hom

namespace CategoryTheory.IsPullback

variable {S T X Y : Scheme.{u}} {f : X ⟶ S} {g : T ⟶ S} {p : Y ⟶ X} {q : Y ⟶ T}
    (H : IsPullback p q f g) (M N : f.graphLineProperty.FullSubcategory)

/-- The closed coincidence locus, including its nilpotent structure, is
universal even though scheme-theoretic images need not commute with pullback. -/
@[simp] theorem graphCoincidenceIdeal_pullback :
    q.graphCoincidenceIdeal (H.graphLinePullback.obj M) (H.graphLinePullback.obj N) =
      (f.graphCoincidenceIdeal M N).comap g := by
  obtain ⟨t, ht, he⟩ := f.exists_closed_section_graphLineIdeal N
  rw [q.graphCoincidenceIdeal_def, f.graphCoincidenceIdeal_def, graphLineIdeal_pullback,
    graphLineIdeal_pullback, he, ← H.ker_eq_comap_of_comp_eq_id t.id (H.baseChangeSection t).id
      (H.baseChangeSection_fst t)]
  exact t.map_sup_ker_baseChange H _

end CategoryTheory.IsPullback
