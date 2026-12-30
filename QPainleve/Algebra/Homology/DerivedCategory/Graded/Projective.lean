/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import TauCeti.Algebra.Homology.Split

/-! # The derived category when every object is projective -/

public section

open CategoryTheory

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- When all objects are projective, every acyclic complex contracts, so every
unbounded cochain complex is K-projective. -/
theorem CochainComplex.isKProjective_of_forall_projective
    (h : ∀ X : C, Projective X) (K : CochainComplex C ℤ) : K.IsKProjective where
  nonempty_homotopy_zero {L} f hL := by
    obtain ⟨H⟩ := hL.nonempty_homotopy_id_zero_of_projective_cycles (fun i ↦ h (L.cycles i))
    exact ⟨by simpa using H.compLeft f⟩

namespace DerivedCategory

/-- If every object of an abelian category is projective, localization of the homotopy
category at quasi-isomorphisms is an equivalence. -/
theorem isEquivalence_Qh_of_forall_projective [HasDerivedCategory.{w} C]
    (h : ∀ X : C, Projective X) : (Qh (C := C)).IsEquivalence := by
  have hb (K L : HomotopyCategory C (.up ℤ)) :
      Function.Bijective (Qh.map : (K ⟶ L) → _) := by
    obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
    have := CochainComplex.isKProjective_of_forall_projective h K
    exact CochainComplex.IsKProjective.Qh_map_bijective K L
  exact { faithful := ⟨fun h ↦ (hb _ _).injective h⟩
          full := ⟨(hb _ _).surjective⟩ }

end DerivedCategory
