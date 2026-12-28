/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import TauCeti.AlgebraicGeometry.Morphisms.Finite.TargetLocal

/-! # The finite locus of a proper morphism -/

public noncomputable section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y S T : Scheme.{u}} (f : X ⟶ S)

/-- A fibre of a Cartesian square maps onto the corresponding fibre, so
finiteness descends at each point, without assumptions on the maps. -/
theorem finite_preimage_singleton_of_isPullback {p : Y ⟶ X} {q : Y ⟶ T}
    {g : T ⟶ S} (h : IsPullback p q f g) (t : T) (ht : (q ⁻¹' {t}).Finite) :
    (f ⁻¹' {g t}).Finite := by
  simpa only [Scheme.image_preimage_eq_of_isPullback h.flip, Set.image_singleton] using
    ht.image p

/-- A finite restriction contains only points with finite fibres. -/
theorem finite_preimage_singleton_of_isFinite_morphismRestrict (V : S.Opens)
    [IsFinite (f ∣_ V)] {s : S} (hs : s ∈ V) : (f ⁻¹' {s}).Finite :=
  f.finite_preimage_singleton_of_isPullback (isPullback_morphismRestrict f V).flip
    ⟨s, hs⟩ ((f ∣_ V).finite_preimage_singleton _)

variable [IsProper f]

/-- Points over which a proper morphism is finite in a neighbourhood. -/
def finiteLocus : S.Opens where
  carrier := {s | (f ⁻¹' {s}).Finite}
  is_open' := by
    refine isOpen_iff_forall_mem_open.mpr fun s hs ↦ ?_
    obtain ⟨V, hV, h⟩ := exists_isFinite_morphismRestrict_of_finite_preimage_singleton f s hs
    exact ⟨V, fun _ ↦ f.finite_preimage_singleton_of_isFinite_morphismRestrict V, V.isOpen, hV⟩

@[simp] theorem mem_finiteLocus {s : S} : s ∈ f.finiteLocus ↔ (f ⁻¹' {s}).Finite := .rfl

/-- The open is maximal among those on which the morphism is finite. -/
theorem le_finiteLocus_iff (V : S.Opens) : V ≤ f.finiteLocus ↔ IsFinite (f ∣_ V) := by
  refine ⟨fun h ↦ ?_, fun _ _ ↦ f.finite_preimage_singleton_of_isFinite_morphismRestrict V⟩
  rw [IsFinite.iff_isProper_and_locallyQuasiFinite,
    and_iff_right (inferInstance : IsProper (f ∣_ V)),
    locallyQuasiFinite_iff_finite_preimage_singleton]
  intro s
  have hfin : (f ⁻¹' {V.ι s}).Finite := h s.property
  refine Set.Finite.of_finite_image (f := (f ⁻¹ᵁ V).ι) ?_
    (f ⁻¹ᵁ V).ι.isOpenEmbedding.injective.injOn
  rwa [Scheme.image_preimage_eq_of_isPullback (isPullback_morphismRestrict f V),
    Set.image_singleton]

theorem finiteLocus_eq_top_iff : f.finiteLocus = ⊤ ↔ IsFinite f := by
  rw [eq_top_iff, le_finiteLocus_iff]
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  exact IsZariskiLocalAtTarget.of_iSup_eq_top (fun _ : Unit ↦ ⊤) (by simp) fun _ ↦ h

/-- Finiteness of a proper fibre is unchanged by any extension of the base. -/
theorem finiteLocus_of_isPullback {p : Y ⟶ X} {q : Y ⟶ T}
    {g : T ⟶ S} (h : IsPullback p q f g) [IsProper q] :
    q.finiteLocus = g ⁻¹ᵁ f.finiteLocus := by
  apply le_antisymm
  · exact fun t ht ↦ f.finite_preimage_singleton_of_isPullback h t ht
  rw [le_finiteLocus_iff]
  let V := f.finiteLocus
  have H := isPullback_resLE h (US := V) (UT := g ⁻¹ᵁ V) (UX := f ⁻¹ᵁ V)
    (UY := q ⁻¹ᵁ g ⁻¹ᵁ V) le_rfl le_rfl (by rw [← comp_preimage, ← comp_preimage, h.w, inf_idem])
  simp only [resLE_eq_morphismRestrict] at H
  exact MorphismProperty.of_isPullback (P := @IsFinite) H ((f.le_finiteLocus_iff V).mp le_rfl)

end AlgebraicGeometry.Scheme.Hom
