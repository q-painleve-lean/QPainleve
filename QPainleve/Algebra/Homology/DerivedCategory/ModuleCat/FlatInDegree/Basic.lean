/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import QPainleve.CategoryTheory.Triangulated.ExtensionSummand
public import TauCeti.Algebra.Homology.DerivedCategory.TStructure
public import TauCeti.RingTheory.Pure.Basic
import TauCeti.CategoryTheory.Triangulated.HomologyShortExactSequence

/-!
# Flat modules in one degree and extensions in the derived category

Fix a commutative base ring and a degree `d`. An arrow with flat cofiber in degree
`d` is injective on cohomology away from `d + 1` and surjective away from `d`.
When the source has vanishing cohomology in degree `d + 1`, the map in degree
`d` is universally injective. For arrows between modules in degree `d` with
flat target this describes exactly the condition on the cofiber.

Such arrows are closed under composition, so a sequence of elementary extensions
can be treated as a single step.
-/

public section

open CategoryTheory Limits Pretriangulated ZeroObject

namespace DerivedCategory

universe w v u

variable {R : Type u} [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{v} R)]

local notation "H" => homologyFunctor (ModuleCat R)

/-- The objects concentrated in degree `d` with a flat cohomology module there. -/
def flatInDegree (R : Type u) [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{v} R)]
    (d : ℤ) : ObjectProperty (DerivedCategory (ModuleCat.{v} R)) :=
  fun X ↦ (∀ i : ℤ, i ≠ d → IsZero ((homologyFunctor (ModuleCat R) i).obj X)) ∧
    Module.Flat R ((homologyFunctor (ModuleCat R) d).obj X)

namespace flatInDegree

variable {d : ℤ} {X Y : DerivedCategory (ModuleCat.{v} R)}

/-- Recognize a flat object in one degree by its cohomology. -/
theorem iff : flatInDegree R d X ↔
    (∀ i : ℤ, i ≠ d → IsZero ((H i).obj X)) ∧ Module.Flat R ((H d).obj X) :=
  Iff.rfl

/-- Cohomology vanishes outside the supporting degree. -/
theorem isZero_homology (h : flatInDegree R d X) (i : ℤ) (hi : i ≠ d) :
    IsZero ((H i).obj X) :=
  (iff.mp h).1 i hi

/-- Cohomology in the supporting degree is flat. -/
theorem flat_homology (h : flatInDegree R d X) : Module.Flat R ((H d).obj X) :=
  (iff.mp h).2

/-- An object satisfies `flatInDegree R d` exactly when it is a flat module
placed in degree `d`. -/
theorem iff_exists_iso_singleFunctor :
    flatInDegree R d X ↔ ∃ M : ModuleCat.{v} R, Module.Flat R M ∧
      Nonempty (X ≅ (singleFunctor (ModuleCat R) d).obj M) := by
  let P : ObjectProperty (ModuleCat.{v} R) := fun M ↦ Module.Flat R M
  have : P.IsClosedUnderIsomorphisms := by
    refine ⟨?_⟩
    intro A B e h
    have : Module.Flat R _ := h
    exact Module.Flat.of_linearEquiv e.symm.toLinearEquiv
  exact iff.trans (exists_iso_singleFunctor_iff P X d).symm

/-- A module placed in the specified degree satisfies the condition exactly when it is flat. -/
@[simp] theorem singleFunctor_obj_iff (d : ℤ) (M : ModuleCat.{v} R) :
    flatInDegree R d ((singleFunctor (ModuleCat R) d).obj M) ↔ Module.Flat R M := by
  constructor
  · intro h
    have : Module.Flat R ((singleFunctor (ModuleCat R) d ⋙ H d).obj M) := h.flat_homology
    exact Module.Flat.of_linearEquiv
      ((singleFunctorCompHomologyFunctorIso _ d).app M).symm.toLinearEquiv
  · exact fun h ↦ iff_exists_iso_singleFunctor.mpr ⟨M, h, ⟨Iso.refl _⟩⟩

instance (d : ℤ) : (flatInDegree.{w, v, u} R d).IsStableUnderRetracts where
  of_retract r h := by
    refine iff.mpr ⟨fun i hi ↦ IsZero.of_mono (r.map (H i)).i (h.isZero_homology i hi), ?_⟩
    have := h.flat_homology
    exact Module.Flat.of_retract (r.map (H d)).i.hom (r.map (H d)).r.hom (by
      rw [← ModuleCat.hom_comp, Retract.retract, ModuleCat.hom_id])

instance (d : ℤ) : (flatInDegree.{w, v, u} R d).ContainsZero where
  exists_zero := by
    refine ⟨0, isZero_zero _, iff.mpr ⟨fun i _ ↦ (H i).map_isZero (isZero_zero _), ?_⟩⟩
    have := ModuleCat.isZero_iff_subsingleton.mp ((H d).map_isZero (isZero_zero _))
    infer_instance

section Triangle

variable {T : Triangle (DerivedCategory (ModuleCat.{v} R))} (hT : T ∈ distTriang _)
  (h₃ : flatInDegree R d T.obj₃)

include hT h₃

/-- An elementary extension gives a short exact sequence in its supporting degree
provided the next cohomology of the source vanishes. -/
theorem shortExact_homology (hz : IsZero ((H (d + 1)).obj T.obj₁)) :
    (ShortComplex.mk ((H d).map T.mor₁) ((H d).map T.mor₂)
      (by rw [← Functor.map_comp, comp_distTriang_mor_zero₁₂ _ hT, Functor.map_zero])).ShortExact :=
  ((H 0).homologySequence_shortExact_iff T hT (d - 1) d (d + 1) (by lia) rfl).2
    ⟨(h₃.isZero_homology (d - 1) (by lia)).eq_of_src _ _, hz.eq_of_tgt _ _⟩

/-- The extension inclusion remains injective after tensoring with any module. -/
theorem isPure_homology (hz : IsZero ((H (d + 1)).obj T.obj₁)) :
    ((H d).map T.mor₁).hom.IsPure := by
  have hs := shortExact_homology hT h₃ hz
  have := h₃.flat_homology
  exact LinearMap.isPure_of_exact_of_flat hs.moduleCat_injective_f
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hs.exact)
    hs.moduleCat_surjective_g

end Triangle

instance (d : ℤ) : (flatInDegree.{w, v, u} R d).IsTriangulatedClosed₂ :=
  .mk' fun T hT h₁ h₃ ↦ by
    refine iff.mpr ⟨fun i hi ↦ (HomologySequence.exact₂ T hT i).isZero_of_both_zeros
      ((h₁.isZero_homology i hi).eq_of_src _ _) ((h₃.isZero_homology i hi).eq_of_tgt _ _), ?_⟩
    have hs := shortExact_homology hT h₃ (h₁.isZero_homology _ (by lia))
    have := h₁.flat_homology
    have := h₃.flat_homology
    exact ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hs.exact)
      |>.flat_of_injective_of_surjective hs.moduleCat_injective_f hs.moduleCat_surjective_g

section Arrow

variable {f : X ⟶ Y} (hf : (flatInDegree R d).trW f)

include hf

/-- Cohomology is injective outside the degree following the cofiber. -/
theorem mono_homologyMap (i : ℤ) (hi : i ≠ d + 1) : Mono ((H i).map f) := by
  obtain ⟨_, _, _, hT, hZ⟩ := hf
  exact (HomologySequence.mono_homologyMap_mor₁_iff _ hT (i - 1) i).2
    ((hZ.isZero_homology _ (by lia)).eq_of_src _ _)

/-- Cohomology is surjective outside the supporting degree of the cofiber. -/
theorem epi_homologyMap (i : ℤ) (hi : i ≠ d) : Epi ((H i).map f) := by
  obtain ⟨_, _, _, hT, hZ⟩ := hf
  exact (HomologySequence.epi_homologyMap_mor₁_iff _ hT i).2
    ((hZ.isZero_homology i hi).eq_of_tgt _ _)

/-- The supporting cohomology map is pure once the connecting map has zero target. -/
theorem isPure_homologyMap (hz : IsZero ((H (d + 1)).obj X)) : ((H d).map f).hom.IsPure := by
  obtain ⟨_, _, _, hT, hZ⟩ := hf
  exact isPure_homology hT hZ hz

/-- Flatness and concentration pass from the source to the target of an extension. -/
theorem of_source (hX : flatInDegree R d X) : flatInDegree R d Y := by
  obtain ⟨_, _, _, hT, hZ⟩ := hf
  exact (flatInDegree R d).ext_of_isTriangulatedClosed₂ _ hT hX hZ

/-- For an arrow with flat target and cofiber in degree `d`, a single
vanishing in the next degree gives flatness at the source and purity in degree `d`. -/
theorem of_target (hY : flatInDegree R d Y) (hz : IsZero ((H (d + 1)).obj X)) :
    flatInDegree R d X ∧ ((H d).map f).hom.IsPure := by
  have := hY.flat_homology
  have hp := isPure_homologyMap hf hz
  refine ⟨iff.mpr ⟨fun i hi ↦ ?_, hp.flat_of_flat⟩, hp⟩
  by_cases h : i = d + 1
  · exact h.symm ▸ hz
  have := mono_homologyMap hf i h
  exact IsZero.of_mono ((H i).map f) (hY.isZero_homology i hi)

end Arrow

/-- For a map to a flat module in degree `d` from any module in the same degree,
the cofiber is a flat module in degree `d` exactly when the map is pure. -/
theorem trW_iff_isPure (f : X ⟶ Y) (hX : ∀ i : ℤ, i ≠ d → IsZero ((H i).obj X))
    (hY : flatInDegree R d Y) :
    (flatInDegree R d).trW f ↔ ((H d).map f).hom.IsPure := by
  refine ⟨fun hf ↦ isPure_homologyMap hf (hX _ (by lia)), fun hp ↦ ?_⟩
  obtain ⟨Z, g, δ, hT⟩ := distinguished_cocone_triangle f
  have hm : Mono ((H d).map f) := (ModuleCat.mono_iff_injective _).mpr hp.injective
  refine ⟨Z, g, δ, hT, iff.mpr ⟨fun i hi ↦ ?_, ?_⟩⟩
  · apply (HomologySequence.exact₃ _ hT i (i + 1)).isZero_of_both_zeros
      ((hY.isZero_homology i hi).eq_of_src _ _)
    by_cases h : i + 1 = d
    · subst d
      exact (HomologySequence.mono_homologyMap_mor₁_iff _ hT i (i + 1)).mp hm
    · exact (hX _ h).eq_of_tgt _ _
  · have := hY.flat_homology
    have hg : Epi ((H d).map g) :=
      (HomologySequence.epi_homologyMap_mor₂_iff _ hT d (d + 1)).mpr
        ((hX _ (by lia)).eq_of_tgt _ _)
    exact hp.flat_of_exact ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (HomologySequence.exact₂ _ hT d)) ((ModuleCat.epi_iff_surjective _).mp hg)

end flatInDegree

end DerivedCategory
