/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Skyscraper.Duality
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import QPainleve.AlgebraicGeometry.Scheme.ClosedPoint

/-! # Pointwise vanishing on a smooth scheme over a field -/

public section

open CategoryTheory DerivedCategory TauCeti.AlgebraicGeometry

universe u w

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]
  {K : DerivedCategory X.Modules} {x : X}

local notation "P" =>
  (Functor.obj (singleFunctor X.Modules (0 : ℤ)) (skyscraperResidueField x))

/-- For a bounded-below perfect complex on a smooth scheme of pure relative
dimension `d` over a field, closed points exchange degrees `n` and `d - n`.
The point need not be rational. -/
theorem subsingleton_hom_to_iff_from_skyscraperResidueField_shift_of_smooth
    (k : Type u) [Field k] [X.Over (Spec (.of k))] (d : ℕ)
    [SmoothOfRelativeDimension d (X ↘ Spec (.of k))]
    (hx : IsClosed ({x} : Set X)) (hK : isPerfect X K) (hbounded : TStructure.t.plus K)
    (n : ℤ) :
    Subsingleton (K ⟶ (P)⟦n⟧) ↔ Subsingleton (P ⟶ K⟦(d : ℤ) - n⟧) := by
  let f := X ↘ Spec (.of k)
  obtain ⟨hf, hd⟩ := (smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq f d).mp inferInstance
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have := isRegularLocalRing_stalk_of_smooth f x
  have : Module.Finite k (IsLocalRing.ResidueField (X.presheaf.stalk x)) :=
    X.moduleFinite_residueField_of_isClosed (k := k) hx
  exact subsingleton_hom_to_iff_from_skyscraperResidueField_shift k hx (hd x hx) hK hbounded n

end AlgebraicGeometry.Scheme.Modules
