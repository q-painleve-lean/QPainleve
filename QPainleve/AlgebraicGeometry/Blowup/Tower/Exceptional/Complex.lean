/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StrictlyPerfect.EulerPairing
public import QPainleve.AlgebraicGeometry.Modules.StrictlyPerfect.Cone
public import QPainleve.AlgebraicGeometry.Blowup.Tower.Exceptional.Tail
public import QPainleve.AlgebraicGeometry.Blowup.Tower.Centres
import QPainleve.AlgebraicGeometry.IntersectionNumber.Hom

/-!
# The exceptional contribution of a strictly perfect complex

The twisted line on the total transform at a blowup centre has Euler
characteristic zero. Its pairing with the complex before twisting computes
the exceptional contribution after the cone construction of §4.6.
-/

public section

open CategoryTheory MonoidalCategory CochainComplex AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry LineBundleClass

universe u

namespace TauCeti.AlgebraicGeometry.BlowupTower.IsRegularPointTower

variable {X Y : Scheme.{u}} {n : ℕ} {T : BlowupTower X n Y}
  (k : Type u) [Field k] [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
  [Y.Over (Spec (.of k))] [T.toBase.IsOver (Spec (.of k))]
  (hT : IsRegularPointTower X T)
  {I : Y.IdealSheafData} (hI : I.IsEffectiveCartier)
  (hd : topologicalKrullDim I.subscheme ≤ 1) {i j : Fin n} (hij : i ≤ j)
  (hj : (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ = T.exceptionalClass j)
  (L : InvertibleSheaf I.subscheme)
  (hL : LineBundleClass.mk L = LineBundleClass.pullback I.subschemeι (T.exceptionalTail i))

include hT hd hij hj hL

variable {A : CochainComplex Y.Modules ℤ}

/-- The exceptional line on a total transform pairs with a strictly
perfect complex of constant virtual rank along the divisor by the negative
intersection with its determinant. -/
theorem neg_eulerPairingBelow_exceptionalTail
    (hA : isStrictlyPerfect Y A)
    (hc : ∀ c d : I.subscheme,
      hA.virtualRank (I.subschemeι c) = hA.virtualRank (I.subschemeι d)) :
    -hA.eulerPairingBelow k ((pushforward I.subschemeι).obj L.obj) 2 =
      Chow.classIntersectionNumber k Y hA.determinantClass (T.exceptionalClass j) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have : IsProper (Y ↘ Spec (.of k)) := by
    rw [← comp_over T.toBase (Spec (.of k))]
    infer_instance
  rw [hA.neg_eulerPairingBelow_pushforward_eq_classIntersectionNumber k hI hd hc L, hj]
  rw [← eulerCharBelow_mk, hL]
  exact hT.eulerCharBelow_pullback_exceptionalTail k hI (hd.trans_lt (by decide)) hij hj

/-- For a cone acyclic on a nonempty test scheme, the exceptional pairing
is the intersection of its determinant with the total class, corrected by
the twist times the virtual rank of the coefficient complex. -/
theorem neg_eulerPairingBelow_exceptionalTail_of_acyclic_pullback_mappingCone
    [PreconnectedSpace Y] {S : Scheme.{u}} [Subsingleton (LineBundleClass S)]
    {V : CochainComplex S.Modules ℤ} (hA : isStrictlyPerfect Y A)
    (hV : isStrictlyPerfect S V) (π : Y ⟶ S) (δ : InvertibleSheaf Y)
    (g : (((Scheme.Modules.pullback π).mapHomologicalComplex (.up ℤ)).obj V)⟦(1 : ℤ)⟧ ⟶
      ((tensorRight δ.obj).mapHomologicalComplex (.up ℤ)).obj A)
    {B : Scheme.{u}} [Nonempty B] (b : B ⟶ Y)
    (hb : (((Scheme.Modules.pullback b).mapHomologicalComplex (.up ℤ)).obj (mappingCone g)).Acyclic)
    (y : Y) :
    let hc := (isStrictlyPerfect Y).prop_mappingCone g
      ((isStrictlyPerfect Y).le_shift (1 : ℤ) _ (hV.map_pullback π))
      (hA.map_tensorRight ((InvertibleSheaf.toFiniteLocallyFree Y).obj δ))
    let χ := hV.virtualRank (π y)
    (-hA.eulerPairingBelow k ((pushforward I.subschemeι).obj L.obj) 2) =
      Chow.classIntersectionNumber k Y hc.determinantClass (T.exceptionalClass j) +
        χ * Chow.classIntersectionNumber k Y (LineBundleClass.mk δ) (T.exceptionalClass j) := by
  intro hc χ
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have : IsProper (Y ↘ Spec (.of k)) := by
    rw [← comp_over T.toBase (Spec (.of k))]
    infer_instance
  have he := hA.virtualRank_and_determinantClass_of_acyclic_pullback_mappingCone hV
    π δ g b hb y
  rw [hT.neg_eulerPairingBelow_exceptionalTail k hI hd hij hj L hL
    hA (fun _ _ ↦ hA.isLocallyConstant_virtualRank.apply_eq_of_preconnectedSpace _ _),
    he.2, ← hj]
  simp only [Chow.classIntersectionNumber_eq_intersectionNumber_of_isEffectiveCartier k hI hd]
  have h := map_add (intersectionNumberHomOfDimLEOne k hd I.subschemeι)
    (Additive.ofMul hc.determinantClass) (χ • Additive.ofMul (LineBundleClass.mk δ))
  simpa only [map_zsmul, intersectionNumberHomOfDimLEOne_apply, toMul_add, toMul_zsmul,
    toMul_ofMul, smul_eq_mul] using h

end TauCeti.AlgebraicGeometry.BlowupTower.IsRegularPointTower

namespace TauCeti.AlgebraicGeometry.BlowupTower.IsClosedPointTower

variable {X Y : Scheme.{u}} {n : ℕ} {T : BlowupTower X n Y}
  (k : Type u) [Field k] [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] [IsIntegral X]
  [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))] [PerfectField k]

local notation "S" => Spec (CommRingCat.of k)

/-- Each centre admits a twisted total exceptional divisor which computes
the numerical contribution of every cone supported away from a nonempty
boundary. The Euler pairing is taken with the complex before twisting.
Its negative equals the intersection of the cone determinant, corrected
by the Euler characteristic of the coefficient complex, with the total class. -/
theorem exists_exceptional_neg_eulerPairingBelow_eq_classIntersectionNumber_add
    (hT : IsClosedPointTower X T) (j : Fin n) :
    letI : Y.Over S := ⟨T.toBase ≫ (X ↘ S)⟩
    ∃ (I : Y.IdealSheafData) (hI : I.IsEffectiveCartier) (L : InvertibleSheaf I.subscheme),
      (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ = T.exceptionalClass j ∧
      (∀ D : X.IdealSheafData, hT.baseCenter j ∈ D.support → D.comap T.toBase ≤ I) ∧
      LineBundleClass.mk L = LineBundleClass.pullback I.subschemeι (T.exceptionalTail j) ∧
      ∀ {A : CochainComplex Y.Modules ℤ} {V : CochainComplex (S).Modules ℤ}
        (hA : isStrictlyPerfect Y A) (hV : isStrictlyPerfect S V)
        (δ : InvertibleSheaf Y)
        (g : (((Scheme.Modules.pullback (Y ↘ S)).mapHomologicalComplex (.up ℤ)).obj V)⟦(1 : ℤ)⟧ ⟶
          ((tensorRight δ.obj).mapHomologicalComplex (.up ℤ)).obj A)
        {B : Scheme.{u}} [Nonempty B] (b : B ⟶ Y),
        (((Scheme.Modules.pullback b).mapHomologicalComplex (.up ℤ)).obj (mappingCone g)).Acyclic →
        ∀ y : Y,
          let hc := (isStrictlyPerfect Y).prop_mappingCone g
            ((isStrictlyPerfect Y).le_shift (1 : ℤ) _ (hV.map_pullback (Y ↘ S)))
            (hA.map_tensorRight ((InvertibleSheaf.toFiniteLocallyFree Y).obj δ))
          let χ := hV.virtualRank ((Y ↘ S) y)
          (-hA.eulerPairingBelow k ((pushforward I.subschemeι).obj L.obj) 2) =
            Chow.classIntersectionNumber k Y hc.determinantClass (T.exceptionalClass j) +
              χ * Chow.classIntersectionNumber k Y (LineBundleClass.mk δ)
                (T.exceptionalClass j) := by
  let f := X ↘ S
  let : Y.Over S := ⟨T.toBase ≫ f⟩
  let : T.toBase.IsOver S := ⟨rfl⟩
  have : IsNoetherian X := isNoetherian_of_finiteType f
  have : IsProper (Y ↘ Spec (.of k)) := by
    rw [← comp_over T.toBase (Spec (.of k))]
    infer_instance
  have : IsIntegral Y := hT.isIntegral f
  obtain ⟨I, hI, hi, hbase, hd⟩ := hT.exists_isEffectiveCartier_exceptionalClass_dim_le_one f j
  obtain ⟨L, hL⟩ := mk_surjective (LineBundleClass.pullback I.subschemeι (T.exceptionalTail j))
  refine ⟨I, hI, L, hi, hbase, hL, ?_⟩
  intro A V hA hV δ g B _ b hb y
  have h := hT.isRegularPointTower f
  exact h.neg_eulerPairingBelow_exceptionalTail_of_acyclic_pullback_mappingCone
    k hI hd le_rfl hi L hL hA hV (Y ↘ S) δ g b hb y

end TauCeti.AlgebraicGeometry.BlowupTower.IsClosedPointTower
