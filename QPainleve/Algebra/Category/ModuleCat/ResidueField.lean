/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Artinian.Module
import TauCeti.RingTheory.LocalRing.ResidueField.Quotient

/-! # Maps from the residue field detect modules with atomic submodule lattices -/

public section

open CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

namespace ModuleCat

variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- Over a local ring, every nonzero module with an atomic submodule lattice
contains a copy of the residue field. -/
theorem exists_mono_residueField_of_isAtomic (M : ModuleCat.{u} R)
    [IsAtomic (Submodule R M)] [Nontrivial M] :
    ∃ f : ModuleCat.of R (ResidueField R) ⟶ M, Mono f := by
  obtain ⟨S, hS⟩ := IsAtomic.exists_atom (Submodule R M)
  obtain ⟨I, hI, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp (isSimpleModule_iff_isAtom.mpr hS)
  let i := e.trans (TauCeti.quotientEquivResidueField hI)
  exact ⟨ModuleCat.ofHom (S.subtype.comp i.symm.toLinearMap),
    (ModuleCat.mono_iff_injective _).mpr (S.injective_subtype.comp i.symm.injective)⟩

/-- The residue field detects zero objects among modules with atomic submodule lattices. -/
theorem isZero_iff_subsingleton_hom_residueField (M : ModuleCat.{u} R)
    [IsAtomic (Submodule R M)] :
    IsZero M ↔ Subsingleton (ModuleCat.of R (ResidueField R) ⟶ M) := by
  refine ⟨fun h ↦ ⟨h.eq_of_tgt⟩, fun h ↦ ?_⟩
  rw [ModuleCat.isZero_iff_subsingleton]
  by_contra! hM
  obtain ⟨f, hf⟩ := exists_mono_residueField_of_isAtomic M
  have h₀ : f = 0 := Subsingleton.elim _ _
  have hi := (ModuleCat.mono_iff_injective f).mp hf
  exact one_ne_zero (show (1 : ResidueField R) = 0 from hi (by simp [h₀]))

/-- If a module over a local ring receives no nonzero maps from the residue field,
it receives no nonzero maps from any Artinian module. -/
theorem subsingleton_hom_of_isArtinian_of_subsingleton_hom_residueField
    (N : ModuleCat.{u} R) [IsArtinian R N] {M : ModuleCat.{u} R}
    (h : Subsingleton (ModuleCat.of R (ResidueField R) ⟶ M)) :
    Subsingleton (N ⟶ M) := by
  refine subsingleton_of_forall_eq 0 fun f ↦ ?_
  let S := LinearMap.range f.hom
  let i : ModuleCat.of R S ⟶ M := ModuleCat.ofHom S.subtype
  have : Mono i := (mono_iff_injective _).mpr S.injective_subtype
  have hz := (isZero_iff_subsingleton_hom_residueField (ModuleCat.of R S)).mpr
    ⟨fun g k ↦ (cancel_mono i).mp (Subsingleton.elim _ _)⟩
  change ModuleCat.ofHom f.hom.rangeRestrict ≫ i = 0
  rw [hz.eq_zero_of_src i, Limits.comp_zero]

end ModuleCat
