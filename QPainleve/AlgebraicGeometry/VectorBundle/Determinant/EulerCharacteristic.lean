/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.LocallyConstantRank
import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Affine
import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Degree
import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Pullback

/-!
# Euler characteristics of twisted vector bundles on curves

On a proper scheme of dimension at most one, the Euler characteristic of a vector bundle
twisted by a line bundle is determined by the determinant degree, the rank and the Euler
characteristic of the line bundle.
-/

public section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open Scheme.Modules LineBundleClass

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsProper (X ↘ Spec (.of k))]

/-- Twisting a constant rank bundle by a line bundle gives
`χ(E ⊗ L) = deg(det E) + rk(E) χ(L)`. -/
theorem eulerCharBelow_tensor_eq_eulerDegree_det_add (hX : topologicalKrullDim X ≤ 1)
    (E : FiniteLocallyFreeSheaf X) {r : ℕ} (hE : ∀ x, E.rank x = r) (L : InvertibleSheaf X) :
    eulerCharBelow k X (E.obj ⊗ L.obj) 2 =
      LineBundleClass.eulerDegree k (mk E.det) + r * eulerCharBelow k X L.obj 2 := by
  let V : FixedRank X r := ⟨E, (isConstantRank_iff _ r).2 hE⟩
  have h := FixedRank.vectorBundleDegree_twist k hX V L
  rw [FixedRank.vectorBundleDegree_def, FixedRank.twist_obj_obj,
    FixedRank.vectorBundleDegree_eq_eulerDegree_determinant_obj_of_topologicalKrullDim_le_one k hX,
    InvertibleSheaf.eulerDegree_def k L] at h
  rw [eulerDegree_mk, InvertibleSheaf.eulerDegree_congr k
    ((SheafOfModules.isInvertible X).ι.mapIso (detIsoDeterminant V))]
  linear_combination h

/-- For a bundle of rank `r` along `i`, the determinant contribution to the twisted Euler
characteristic of its pullback is the intersection number of its determinant with `i`. -/
theorem eulerCharBelow_pullback_tensor_eq_intersectionNumber_det_add
    (hX : topologicalKrullDim X ≤ 1) {Y : Scheme.{u}} (i : X ⟶ Y)
    (E : FiniteLocallyFreeSheaf Y) {r : ℕ} (hE : ∀ x, E.rank (i x) = r) (L : InvertibleSheaf X) :
    eulerCharBelow k X ((Scheme.Modules.pullback i).obj E.obj ⊗ L.obj) 2 =
      intersectionNumber k i (mk E.det) + r * eulerCharBelow k X L.obj 2 := by
  rw [← FiniteLocallyFreeSheaf.pullback_obj_obj i E, intersectionNumber_mk,
    InvertibleSheaf.eulerDegree_congr k
    ((SheafOfModules.isInvertible X).ι.mapIso (pullbackDetIso i E)), ← eulerDegree_mk]
  exact eulerCharBelow_tensor_eq_eulerDegree_det_add k hX ((pullback i).obj E)
    (fun x ↦ (rank_pullback_apply i E x).trans (hE x)) L

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

namespace AlgebraicGeometry.Scheme.Modules

open TauCeti.AlgebraicGeometry LineBundleClass

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  {C : Scheme.{u}} [C.Over (Spec (.of k))] [IsProper (C ↘ Spec (.of k))]
  (hC : topologicalKrullDim C ≤ 1) (i : C ⟶ X) [IsAffineHom i] [i.IsOver (Spec (.of k))]

include hC in
/-- The projection formula for a line on a curve, expressed as an Euler
characteristic on the ambient scheme. The rank need only be constant along `i`. -/
theorem eulerCharBelow_tensor_pushforward_eq_intersectionNumber_det_add
    (E : FiniteLocallyFreeSheaf X) {r : ℕ} (hE : ∀ c, E.rank (i c) = r)
    (L : InvertibleSheaf C) :
    eulerCharBelow k X (E.obj ⊗ (pushforward i).obj L.obj) 2 =
      intersectionNumber k i (LineBundleClass.mk E.det) + r * eulerCharBelow k C L.obj 2 := by
  let e : E.obj ⊗ (pushforward i).obj L.obj ≅
      (pushforward i).obj ((pullback i).obj E.obj ⊗ L.obj) :=
    (FiniteLocallyFreeSheaf.pushforwardTensorLeftIso i E).app L.obj ≪≫
      (pushforward i).mapIso (whiskerRightIso
        ((FiniteLocallyFreeSheaf.pullbackCompιIso i).app E) L.obj)
  rw [eulerCharBelow_congr k e, i.eulerCharBelow_pushforward_of_isAffineHom,
    E.eulerCharBelow_pullback_tensor_eq_intersectionNumber_det_add k hC i hE]

end AlgebraicGeometry.Scheme.Modules
