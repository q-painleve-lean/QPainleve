/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Orthogonal.Cone
public import TauCeti.AlgebraicGeometry.Modules.Perfect.Generator

/-! # Detecting unbounded complexes by generators of the perfect complexes -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open DerivedCategory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Coherent
open CategoryTheory.ObjectProperty

universe u w

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]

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

end AlgebraicGeometry.Scheme.Modules
