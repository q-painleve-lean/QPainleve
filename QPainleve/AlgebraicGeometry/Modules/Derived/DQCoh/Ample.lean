/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Perfect.Ample
public import QPainleve.AlgebraicGeometry.Modules.Derived.DQCoh.Generator.Basic

/-! # Detecting unbounded complexes by negative twists -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open DerivedCategory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Coherent
open CategoryTheory.ObjectProperty

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{u} X.Modules]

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
