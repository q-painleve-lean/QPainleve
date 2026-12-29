/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.RingTheory.LocalRing.ResidueField.Quotient

/-! # Maps from the residue field detect Artinian modules -/

public section

open CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

namespace ModuleCat

variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- Every nonzero Artinian module over a local ring contains a copy
of its residue field. -/
theorem exists_mono_residueField_of_isArtinian (M : ModuleCat.{u} R)
    [IsArtinian R M] [Nontrivial M] :
    ∃ f : ModuleCat.of R (ResidueField R) ⟶ M, Mono f := by
  obtain ⟨S, hS⟩ := IsAtomic.exists_atom (Submodule R M)
  obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp (isSimpleModule_iff_isAtom.mpr hS)
  let i := e.trans (TauCeti.quotientEquivResidueField hI)
  exact ⟨ModuleCat.ofHom (S.subtype.comp i.symm.toLinearMap),
    (ModuleCat.mono_iff_injective _).mpr (S.injective_subtype.comp i.symm.injective)⟩

/-- The residue field detects zero objects among Artinian modules. -/
theorem isZero_iff_subsingleton_hom_residueField (M : ModuleCat.{u} R)
    [IsArtinian R M] :
    IsZero M ↔ Subsingleton (ModuleCat.of R (ResidueField R) ⟶ M) := by
  refine ⟨fun h ↦ ⟨h.eq_of_tgt⟩, fun h ↦ ?_⟩
  rw [ModuleCat.isZero_iff_subsingleton]
  by_contra! hM
  obtain ⟨f, hf⟩ := exists_mono_residueField_of_isArtinian M
  have h₀ : f = 0 := Subsingleton.elim _ _
  have hi := (ModuleCat.mono_iff_injective f).mp hf
  exact one_ne_zero (show (1 : ResidueField R) = 0 from hi (by simp [h₀]))

end ModuleCat
