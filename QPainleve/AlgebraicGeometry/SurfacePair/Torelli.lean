/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Chow.Isomorphism
public import QPainleve.AlgebraicGeometry.SurfacePair.Boundary

/-!
# Picard and branch actions of isomorphisms of surface pairs

The signed Torelli problem asks for a point of the fiber over a prescribed Picard
isometry and dihedral element. Different isomorphisms may have the same actions.
The order on branches distinguishes the two orientations even in lengths one and two.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open Scheme (NodalCycleNumbering)
open LinearMap

namespace QPainleve

universe u

variable {k : Type u} [Field k] [IsSepClosed k] {n : ℕ} [NeZero n]

local notation "S(" k ")" => Spec (CommRingCat.of k)

namespace SurfacePair

variable {M N P : SurfacePair k}
  [PrestableFamily (M.boundary ↘ S(k))] [PrestableFamily (N.boundary ↘ S(k))]
  [PrestableFamily (P.boundary ↘ S(k))]
  {α β γ : Type*}
  {p : α → (M.boundary ↘ S(k)).smoothLocus} {q : β → (N.boundary ↘ S(k)).smoothLocus}
  {r : γ → (P.boundary ↘ S(k)).smoothLocus}
  (A : NodalCycleNumbering p n) (B : NodalCycleNumbering q n)
  (C : NodalCycleNumbering r n)

/-- An isomorphism pulls back the Picard lattice and sends ordered branches forward. -/
@[expose, simps]
def torelliAction (e : M.pair ≅ N.pair) :
    (Chow.intersectionBilinForm k N.surface).IsometryEquiv
      (Chow.intersectionBilinForm k M.surface) × DihedralGroup n :=
  (Chow.picardPullbackIsometry k (surfaceIso e), (boundaryIso e).boundaryCycleAction A B)

@[simp]
theorem torelliAction_refl :
    torelliAction A A (Iso.refl M.pair) = (BilinForm.IsometryEquiv.refl _, 1) := by
  refine Prod.ext (DFunLike.ext _ _ fun x ↦ ?_) ?_
  · simp only [torelliAction, Chow.picardPullbackIsometry_apply, surfaceIso_refl,
      Iso.refl_hom, LineBundleClass.pullback_id, ofMul_toMul, BilinForm.IsometryEquiv.refl_apply]
  · have : (Iso.refl M.boundary).hom.IsOver S(k) := by rw [Iso.refl_hom]; infer_instance
    exact ((boundaryIso (Iso.refl M.pair)).boundaryCycleAction_congr A A _
      boundaryIso_refl).trans (Iso.boundaryCycleAction_refl A)

/-- For a composite, Picard pullback acts in reverse order and the branch permutation
in forward order. -/
theorem torelliAction_trans (e : M.pair ≅ N.pair) (f : N.pair ≅ P.pair) :
    torelliAction A C (e ≪≫ f) =
      ((torelliAction B C f).1.trans (torelliAction A B e).1,
       (torelliAction B C f).2 * (torelliAction A B e).2) := by
  refine Prod.ext (DFunLike.ext _ _ fun x ↦ ?_) ?_
  · simp only [torelliAction, BilinForm.IsometryEquiv.trans_apply,
      Chow.picardPullbackIsometry_apply,
      surfaceIso_trans, Iso.trans_hom, toMul_ofMul, LineBundleClass.pullback_comp]
  · have : (boundaryIso e ≪≫ boundaryIso f).hom.IsOver S(k) := by rw [Iso.trans_hom]; infer_instance
    exact ((boundaryIso (e ≪≫ f)).boundaryCycleAction_congr A C _
      (boundaryIso_trans e f)).trans (Iso.boundaryCycleAction_trans _ A B _ C)

@[simp]
theorem torelliAction_symm (e : M.pair ≅ N.pair) :
    torelliAction B A e.symm =
      ((torelliAction A B e).1.symm, (torelliAction A B e).2⁻¹) := by
  have h := torelliAction_trans A B A e e.symm
  rw [Iso.self_symm_id, torelliAction_refl] at h
  refine Prod.ext (DFunLike.ext _ _ fun x ↦ ?_)
    (eq_inv_of_mul_eq_one_left (congrArg Prod.snd h.symm))
  have hx := DFunLike.congr_fun (congrArg Prod.fst h.symm) x
  simp only [BilinForm.IsometryEquiv.trans_apply, BilinForm.IsometryEquiv.refl_apply] at hx
  exact (BilinForm.IsometryEquiv.symm_apply_apply (torelliAction A B e).1 _).symm.trans
    (congrArg (torelliAction A B e).1.symm hx)

/-- The fiber of the action on the Picard lattice and numbered branches over the prescribed
isometry and dihedral element. -/
abbrev SignedTorelliPairIso
    (G : (Chow.intersectionBilinForm k N.surface).IsometryEquiv
      (Chow.intersectionBilinForm k M.surface)) (act : DihedralGroup n) :=
  {e // torelliAction A B e = (G, act)}

end SurfacePair

open SurfacePair IsClosedImmersion

namespace NumberedSurfacePair

variable {M N : NumberedSurfacePair k n}

/-- Passing to the scheme-theoretic images of both boundaries preserves the full action. -/
@[simp]
theorem torelliAction_mapImageArrowIso (e : M.pair ≅ N.pair) :
    torelliAction (M := .ofBoundary M.boundaryIdeal) (N := .ofBoundary N.boundaryIdeal)
      M.imageCycle N.imageCycle (mapImageArrowIso e) = torelliAction M.cycle N.cycle e := by
  refine Prod.ext (DFunLike.ext _ _ fun x ↦ ?_) ?_
  · erw [torelliAction_fst, torelliAction_fst, Chow.picardPullbackIsometry_apply,
      Chow.picardPullbackIsometry_apply, surfaceIso_hom, surfaceIso_hom, mapImageArrowIso_hom_right]
  · erw [torelliAction_snd, torelliAction_snd, ← imagePairIso_boundaryAction]
    congr 1
    exact Iso.ext (boundaryIso_hom (M := .ofBoundary M.boundaryIdeal)
      (N := .ofBoundary N.boundaryIdeal) (mapImageArrowIso e))

/-- Taking image boundaries gives a bijection on isomorphisms realizing fixed actions. -/
@[expose, simps! apply_coe symm_apply_coe]
def signedTorelliPairIsoEquivImage (M N : NumberedSurfacePair k n)
    (G : (Chow.intersectionBilinForm k N.surface).IsometryEquiv
      (Chow.intersectionBilinForm k M.surface)) (act : DihedralGroup n) :
    SignedTorelliPairIso M.cycle N.cycle G act ≃
      SignedTorelliPairIso (M := .ofBoundary M.boundaryIdeal) (N := .ofBoundary N.boundaryIdeal)
        M.imageCycle N.imageCycle G act :=
  mapImageArrowIso.subtypeEquiv fun e ↦ by
    rw [torelliAction_mapImageArrowIso]
    exact Iff.rfl

end NumberedSurfacePair

end QPainleve
