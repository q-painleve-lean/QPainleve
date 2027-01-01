/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.DifferenceConnection.Functoriality
public import QPainleve.AlgebraicGeometry.DifferenceConnection.Intertwiner
public import TauCeti.AlgebraicGeometry.DifferenceConnection.Relative.Rational

/-! # Invariant degrees under iterated equivariant pullback -/

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.RelativeDifferenceConnection
variable {X Y Z : Scheme.{u}} [IsIntegral Z] {σ : X ⟶ X} {τ : Y ⟶ Y} {υ υ' : Z ≅ Z}
    {I : X.IdealSheafData}
    (p : Y ⟶ X) (q : Z ⟶ Y) {r : Z ⟶ X}
    (hp : p ≫ σ = τ ≫ p) (hq : q ≫ τ = υ.hom ≫ q)
    (hυ : υ = υ') (hr : r ≫ σ = υ'.hom ≫ r) (w : q ≫ p = r)
    (E : RelativeDifferenceConnection σ I)
    [Nonempty ((I.comap p).comap q).support.compl]
    [Nonempty (I.comap r).support.compl]

include hυ w in
/-- The invariant degree condition on the final curve is independent of whether the
connection is pulled back in one or two steps. The intermediate schemes need not
be curves or integral. -/
theorem hasNonpositiveInvariantDegrees_pullback_pullback_iff
    (k : Type u) [Field k] [Z.Over (Spec (.of k))]
    [IsLocallyNoetherian Z] [IsNormalScheme Z] (hZ : topologicalKrullDim Z ≤ 1) :
    ((toRational υ _).obj ((pullback q hq (I.comap p)).obj
      ((pullback p hp I).obj E))).HasNonpositiveInvariantDegrees k hZ ↔
      ((toRational υ' _).obj ((pullback r hr I).obj E)).HasNonpositiveInvariantDegrees k hZ := by
  subst υ' r
  let i := enlargeToRationalIso υ ((I.comap p).comap q)
    (J := I.comap (q ≫ p)) (by rw [Scheme.IdealSheafData.comap_comp])
  exact RationalDifferenceConnection.hasNonpositiveInvariantDegrees_iff_of_iso k hZ
    ((i.app _).symm ≪≫ (toRational υ _).mapIso ((pullbackComp p q hp hq I).app E))

end TauCeti.AlgebraicGeometry.RelativeDifferenceConnection
