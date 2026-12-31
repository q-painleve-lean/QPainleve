/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Sites.EffectiveEpimorphic
public import QPainleve.CategoryTheory.Sites.Descent.EssentialImage
public import QPainleve.CategoryTheory.Sites.Descent.LocalImage
import QPainleve.CategoryTheory.Bicategory.NaturalTransformation.Equivalence
import QPainleve.CategoryTheory.Sites.Sieves.Closed
import TauCeti.CategoryTheory.Sites.Subcanonical

/-! # Descent via closed local-image sieves -/

public section

open CategoryTheory Opposite Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe v' u' v u

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {C : Type u} [Category.{v} C] {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
    (η : F ⟶ G) (J : GrothendieckTopology C)

/-- Lifting is local exactly when a covering sieve of lifts suffices to lift
the original object. This criterion does not require full faithfulness. -/
theorem isLocal_essImage_iff_mem_essImage_of_localImageSieve_mem :
    η.essImageObjectProperty.IsLocal J ↔
      ∀ {U : C} (x : G.obj (.mk (op U))), η.localImageSieve x ∈ J U →
        (η.app (.mk (op U))).toFunctor.essImage x := by
  constructor
  · intro h U x hx
    have hh := h.prop_of_covering (M := x) hx
    simp only [essImageObjectProperty_prop] at hh
    apply hh
    intro V f hf
    exact (η.mem_localImageSieve_iff x f).mp hf
  · intro h
    constructor
    intro U x R hR hx
    simp only [essImageObjectProperty_prop] at hx ⊢
    exact h x (J.superset_covering (fun _ f hf ↦ (η.mem_localImageSieve_iff x f).mpr
      (hx f hf)) hR)

/-- Locality of the essential image means precisely that all sieves of
arrows admitting lifts are closed for the topology. -/
theorem isLocal_essImage_iff_isClosed_localImageSieve :
    η.essImageObjectProperty.IsLocal J ↔
      ∀ {U : C} (x : G.obj (.mk (op U))), J.IsClosed (η.localImageSieve x) := by
  rw [η.isLocal_essImage_iff_mem_essImage_of_localImageSieve_mem J]
  constructor
  · intro h U x V f hf
    rw [η.mem_localImageSieve_iff]
    apply h
    rwa [η.localImageSieve_map]
  · intro h U x hx
    apply (η.id_mem_localImageSieve_iff x).mp
    apply h x
    rwa [J.covers_iff, Sieve.pullback_id]

/-- Locality of membership says exactly that the arrows admitting
a lift form a sheaf on each representable. -/
theorem isLocal_essImage_iff_forall_isSheaf_localImageSieve [J.Subcanonical] :
    η.essImageObjectProperty.IsLocal J ↔
      ∀ {U : C} (x : G.obj (.mk (op U))), Presieve.IsSheaf J (η.localImageSieve x).functor := by
  rw [η.isLocal_essImage_iff_isClosed_localImageSieve]
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦
    J.isClosed_iff_isSheaf_functor _
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)

/-- On a subcanonical site, an essential image represented over each test
by a monomorphism is local. A covering representative is an isomorphism. -/
theorem isLocal_essImage_of_mono [J.Subcanonical]
    (h : ∀ {U : C} (x : G.obj (.mk (op U))), ∃ (V : C) (i : V ⟶ U), Mono i ∧
      η.localImageSieve x = Sieve.generateSingleton i) :
    η.essImageObjectProperty.IsLocal J := by
  rw [η.isLocal_essImage_iff_mem_essImage_of_localImageSieve_mem J]
  intro U x hx
  obtain ⟨V, i, hi, he⟩ := h x
  rw [he, ← Sieve.generateSingleton_eq] at hx
  have := J.effectiveEpi_of_generate_singleton_mem i hx
  have := isIso_of_mono_of_strongEpi i
  apply (η.id_mem_localImageSieve_iff x).mp
  rw [he]
  exact ⟨inv i, IsIso.inv_hom_id i⟩

/-- Inside a stack, a fully faithful family is a stack if and only if its
local-image sieves are closed. -/
theorem isStack_iff_isClosed_localImageSieve [G.IsStack J]
    (ff : ∀ X : C, (η.app ⟨op X⟩).toFunctor.FullyFaithful) :
    F.IsStack J ↔ ∀ {U : C} (x : G.obj (.mk (op U))), J.IsClosed (η.localImageSieve x) := by
  rw [← η.isLocal_essImage_iff_isClosed_localImageSieve J]
  refine ⟨fun h ↦ ?_, fun h ↦ η.isStack_of_isLocal_essImage J ff h⟩
  have : ∀ i, (η.app i).toFunctor.Full := fun i ↦ (ff i.as.unop).full
  have : ∀ i, (η.app i).toFunctor.Faithful := fun i ↦ (ff i.as.unop).faithful
  infer_instance

/-- For a local essential image there is no distinction between local
essential surjectivity and essential surjectivity over every test. -/
theorem isLocallyEssSurj_iff_forall_essSurj_of_isLocal
    (h : η.essImageObjectProperty.IsLocal J) :
    η.IsLocallyEssSurj J ↔ ∀ U : C, (η.app (.mk (op U))).toFunctor.EssSurj := by
  refine ⟨fun hη U ↦ ⟨fun x ↦ ?_⟩, η.isLocallyEssSurj_of_essSurj⟩
  exact (η.isLocal_essImage_iff_mem_essImage_of_localImageSieve_mem J).mp h x
    (η.localImageSieve_mem J x)

/-- A fully faithful inclusion with local image is an equivalence precisely
when all objects lift locally. Neither family has to be a stack. -/
theorem exists_equivalence_iff_isLocallyEssSurj_of_isLocal
    [∀ i, (η.app i).toFunctor.Full] [∀ i, (η.app i).toFunctor.Faithful]
    (h : η.essImageObjectProperty.IsLocal J) :
    (∃ e : Bicategory.Equivalence F G, e.hom = η) ↔ η.IsLocallyEssSurj J := by
  rw [η.exists_equivalence_iff_forall_essSurj, η.isLocallyEssSurj_iff_forall_essSurj_of_isLocal J h]
  exact ⟨fun hs U ↦ hs ⟨op U⟩, fun hs i ↦ hs i.as.unop⟩

end CategoryTheory.Pseudofunctor.StrongTrans
