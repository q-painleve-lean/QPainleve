/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.AlgebraicGeometry.IdealSheaf.Regular
import Mathlib.RingTheory.Regular.Flat
import TauCeti.RingTheory.Regular.RegularSequence
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal.Regular

/-!
# Regular pairs for point ideals

A point whose local ring is regular of dimension two has a basis of affine neighborhoods
on which its reduced closure is cut out by a pair regular in both orders. This supplies the center
equations used in the affine charts of its blowup.
-/

public section

open RingTheory.Sequence TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} {p : X}

variable {I : X.IdealSheafData}

/-- A regular immersion of codimension two has locally two-generated ideal. -/
theorem IsLocallyRegular.exists_span_pair (hI : I.IsLocallyRegular 2) (x : X) (hx : x ∈ I.support) :
    ∃ U : X.affineOpens, x ∈ U.val ∧ ∃ a b : Γ(X, U), Ideal.span {a, b} = I.ideal U := by
  obtain ⟨U, hxU, rs, hl, -, he⟩ := isLocallyRegular_iff.mp hI x hx
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hl
  exact ⟨U, hxU, a, b, (Ideal.ofList_pair a b).symm.trans he.symm⟩

local notation "Iₚ" =>
  vanishingIdeal (Closeds.mk (closure (Set.singleton p)) isClosed_closure)

/-- Every open neighborhood of a point with a two-dimensional regular local ring contains
an affine neighborhood on which the reduced closure of that point has a generating pair
weakly regular in both orders. -/
theorem exists_mem_le_span_pair_vanishingIdeal_closure_singleton
    [IsLocallyNoetherian X] [IsRegularLocalRing (X.presheaf.stalk p)]
    (hdim : ringKrullDim (X.presheaf.stalk p) = 2) {W : X.Opens} (hp : p ∈ W) :
    ∃ (U : X.affineOpens), p ∈ U.val ∧ U.val ≤ W ∧ ∃ a b : Γ(X, U),
      Ideal.span {a, b} = (Iₚ).ideal U ∧
        IsWeaklyRegular Γ(X, U) [a, b] ∧ IsWeaklyRegular Γ(X, U) [b, a] := by
  obtain ⟨U, hpU, s, hs, hreg⟩ :=
    exists_affineOpen_vanishingIdeal_closure_singleton_and_isWeaklyRegular_cons_succAbove
      (ξ := p) (m := 1) hdim
  obtain ⟨r, hrW, hpr⟩ := U.property.exists_basicOpen_le ⟨p, hp⟩ hpU
  have := U.property.isLocalization_basicOpen r
  have : Module.Flat Γ(X, U) Γ(X, X.basicOpen r) := IsLocalization.flat _ (Submonoid.powers r)
  let φ := algebraMap Γ(X, U) Γ(X, X.basicOpen r)
  refine ⟨X.affineBasicOpen (U := U) r, hpr, hrW, φ (s 0), φ (s 1), ?_,
    (hreg 0).of_flat (S := Γ(X, X.basicOpen r)),
    (hreg 1).of_flat (S := Γ(X, X.basicOpen r))⟩
  rw [← (Iₚ).map_ideal_basicOpen U r]
  have h : Ideal.ofList (List.ofFn s) = Ideal.span {s 0, s 1} :=
    congrArg Ideal.span (Set.ext fun _ ↦ by simp)
  refine Eq.trans ?_ (congrArg (Ideal.map φ) (h.symm.trans hs))
  rw [Ideal.map_span, Set.image_pair]
  rfl

end AlgebraicGeometry.Scheme.IdealSheafData
