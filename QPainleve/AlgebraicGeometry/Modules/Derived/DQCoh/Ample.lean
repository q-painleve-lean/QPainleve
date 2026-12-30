/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Perfect.Ample
public import QPainleve.CategoryTheory.Triangulated.Orthogonal.Cone
public import TauCeti.AlgebraicGeometry.Modules.Perfect.Generator

/-! # Detecting unbounded complexes by negative twists -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open DerivedCategory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Coherent
open CategoryTheory.ObjectProperty

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{u} X.Modules]

/-- A complex with quasi-coherent cohomology is zero if it receives
only zero morphisms from perfect objects. -/
theorem isZero_iff_rightOrthogonal_isPerfect [CompactSpace X] [QuasiSeparatedSpace X]
    {K : DerivedCategory X.Modules} (hK : DQCoh X K) :
    IsZero K ↔ (isPerfect X).rightOrthogonal K := by
  obtain ⟨G, hG, hgen⟩ := exists_isPerfect_isZero_of_forall_shift_hom_eq_zero X
  exact ⟨fun hz _ g _ ↦ hz.eq_of_tgt g 0, fun h ↦
    hgen K hK fun n g ↦ h g ((isPerfect X).le_shift n _ hG)⟩

/-- Any family generating the perfect complexes detects zero throughout the
unbounded derived category with quasi-coherent cohomology. -/
theorem isZero_iff_of_triangEnvelope_eq_isPerfect [CompactSpace X] [QuasiSeparatedSpace X]
    {ι : Type*} (B : ι → DerivedCategory X.Modules)
    (hB : (ofObj B).triangEnvelope = isPerfect X)
    {K : DerivedCategory X.Modules} (hK : DQCoh X K) :
    IsZero K ↔ ∀ i (n : ℤ), Subsingleton (B i ⟶ K⟦n⟧) := by
  rw [isZero_iff_rightOrthogonal_isPerfect hK, ← hB,
    rightOrthogonal_triangEnvelope, rightOrthogonal_shiftClosure_iff]
  constructor
  · intro h i n
    exact ⟨fun a b ↦ (h _ (ofObj_apply B i) n a).trans (h _ (ofObj_apply B i) n b).symm⟩
  · rintro h _ ⟨i⟩ n a
    exact (h i n).elim a 0

open Filter

/-- Graded orthogonality to an unbounded sequence of negative twists
detects zero, without any boundedness or coherence restriction on the complex. -/
theorem isZero_iff_of_isAmple [IsLocallyNoetherian X] {L : InvertibleSheaf X}
    (hL : (LineBundleClass.mk L).IsAmple) {K : DerivedCategory X.Modules} (hK : DQCoh X K) :
    IsZero K ↔ ∃ᶠ n in atTop, ∀ j : ℤ,
      Subsingleton ((singleFunctor _ 0).obj (TauCeti.tensorPow L n).dual.obj ⟶ K⟦j⟧) := by
  constructor
  · exact fun hz ↦ Frequently.of_forall fun _ j ↦ ⟨((shiftFunctor _ j).map_isZero hz).eq_of_tgt⟩
  · intro h
    have : CompactSpace X := hL.compactSpace
    let s := {n : ℕ | ∀ j : ℤ,
      Subsingleton ((singleFunctor _ 0).obj (TauCeti.tensorPow L n).dual.obj ⟶ K⟦j⟧)}
    exact (isZero_iff_of_triangEnvelope_eq_isPerfect _
      (triangEnvelope_tensorPow_dual_eq_isPerfect hL (s := s) h) hK).mpr fun i ↦ i.property

/-- An isomorphism test for maps of unbounded complexes with quasi-coherent
cohomology, using any family generating the perfect complexes. -/
theorem isIso_iff_of_triangEnvelope_eq_isPerfect [CompactSpace X] [QuasiSeparatedSpace X]
    {ι : Type*} (B : ι → DerivedCategory X.Modules)
    (hB : (ofObj B).triangEnvelope = isPerfect X)
    {K N : DerivedCategory X.Modules} (f : K ⟶ N) (hK : DQCoh X K) (hN : DQCoh X N) :
    IsIso f ↔ ∀ i (n : ℤ), Function.Bijective (fun g : (B i)⟦n⟧ ⟶ K ↦ g ≫ f) := by
  obtain ⟨Z, g, δ, hT⟩ := distinguished_cocone_triangle f
  have hZ : DQCoh X Z := (DQCoh X).ext_of_isTriangulatedClosed₃ _ hT hK hN
  refine (Triangle.isZero₃_iff_isIso₁ _ hT).symm.trans ?_
  refine (isZero_iff_rightOrthogonal_isPerfect hZ).trans ?_
  rw [← hB]
  exact rightOrthogonal_triangEnvelope_ofObj_obj₃_iff B hT

/-- To detect isomorphisms it suffices to test all shifts of arbitrarily
negative powers of an ample line bundle. -/
theorem isIso_iff_of_isAmple [IsLocallyNoetherian X] {L : InvertibleSheaf X}
    (hL : (LineBundleClass.mk L).IsAmple) {K N : DerivedCategory X.Modules}
    (f : K ⟶ N) (hK : DQCoh X K) (hN : DQCoh X N) :
    IsIso f ↔ ∃ᶠ n in atTop, ∀ j : ℤ, Function.Bijective
      (fun g : ((singleFunctor _ 0).obj (TauCeti.tensorPow L n).dual.obj)⟦j⟧ ⟶ K ↦ g ≫ f) := by
  constructor
  · intro hf
    exact Frequently.of_forall fun _ _ ↦ isColocal_of_isIso ⊤ f _ trivial
  · intro h
    have : CompactSpace X := hL.compactSpace
    let s := {n : ℕ | ∀ j : ℤ, Function.Bijective
      (fun g : ((singleFunctor _ 0).obj (TauCeti.tensorPow L n).dual.obj)⟦j⟧ ⟶ K ↦ g ≫ f)}
    exact (isIso_iff_of_triangEnvelope_eq_isPerfect _
      (triangEnvelope_tensorPow_dual_eq_isPerfect hL (s := s) h) f hK hN).mpr fun i ↦ i.property

end AlgebraicGeometry.Scheme.Modules
