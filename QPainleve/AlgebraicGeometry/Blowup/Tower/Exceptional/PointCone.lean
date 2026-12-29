/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StrictlyPerfect.PointCone
public import QPainleve.AlgebraicGeometry.Blowup.Tower.Exceptional.Complex
public import QPainleve.AlgebraicGeometry.Blowup.Tower.Intersection

/-! # The exceptional indices of a point cone -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

universe u

open CategoryTheory.MonoidalCategory CochainComplex Order

namespace TauCeti.AlgebraicGeometry.BlowupTower.IsRegularPointTower

universe w

variable {X Y : Scheme.{u}} {n : ℕ} {T : BlowupTower X n Y}
    (k : Type u) [Field k] [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    [Y.Over (Spec (.of k))] [T.toBase.IsOver (Spec (.of k))]
    [IsIntegral Y] [IsNoetherian Y] [∀ y : Y, UniqueFactorizationMonoid (Y.presheaf.stalk y)]
    [HasDerivedCategory.{w} Y.Modules] {A P : CochainComplex Y.Modules ℤ}

/-- For a point cone with coefficient rank one and trivial coefficient
determinant, the exceptional index is the negative exceptional coordinate
of the twist, weighted by the centre's residue degree. This computes the
sign for the line on the total transform and allows nonrational centres. -/
theorem neg_eulerPairingBelow_exceptionalTail_of_mappingCone_iso_skyscraperResidueField
    (hT : IsRegularPointTower X T)
    {I : Y.IdealSheafData} (hI : I.IsEffectiveCartier) (hd : topologicalKrullDim I.subscheme ≤ 1)
    {i j : Fin n} (hij : i ≤ j) (hj : (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ =
      T.exceptionalClass j) (L : InvertibleSheaf I.subscheme)
    (hL : LineBundleClass.mk L = LineBundleClass.pullback I.subschemeι (T.exceptionalTail i))
    (hA : isStrictlyPerfect Y A) (hP : isStrictlyPerfect Y P)
    (δ : InvertibleSheaf Y) (a : Additive (LineBundleClass X) × (Fin n → ℤ))
    (hδ : LineBundleClass.mk δ = (T.picardHom a).toMul)
    (g : P⟦(1 : ℤ)⟧ ⟶ ((tensorRight δ.obj).mapHomologicalComplex (.up ℤ)).obj A)
    {x : Y} (hx : 2 ≤ coheight x) {m : ℤ}
    (e : DerivedCategory.Q.obj (mappingCone g) ≅
      (DerivedCategory.singleFunctor Y.Modules m).obj (Scheme.skyscraperResidueField x))
    (hr : hP.virtualRank x = 1) (hp : hP.determinantClass = 1) :
    -hA.eulerPairingBelow k ((pushforward I.subschemeι).obj L.obj) 2 =
      -(hT.centreResidueDegree k j : ℤ) * a.2 j := by
  obtain ⟨hrank, hdet⟩ :=
    hA.virtualRank_and_determinantClass_of_mappingCone_iso_skyscraperResidueField hP δ g hx e hr hp
  rw [hT.neg_eulerPairingBelow_exceptionalTail k hI hd hij hj L hL hA
    (fun c d ↦ (hrank _).trans (hrank _).symm), hdet, hδ,
    hT.classIntersectionNumber_picardHom_exceptionalClass k]

end TauCeti.AlgebraicGeometry.BlowupTower.IsRegularPointTower
