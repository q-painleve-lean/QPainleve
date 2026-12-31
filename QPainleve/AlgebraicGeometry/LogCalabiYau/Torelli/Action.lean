/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Chow.Isomorphism
public import QPainleve.AlgebraicGeometry.LogCalabiYau.CyclePair

/-!
# Picard and branch actions of isomorphisms of surface pairs

The signed Torelli problem asks for a point of the fiber over a prescribed Picard
isometry and dihedral element. The order on branches distinguishes the two orientations
even in lengths one and two.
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
def torelliAction (e : M.pair ≅ N.pair) :
    (Chow.intersectionBilinForm k N.surface).IsometryEquiv
      (Chow.intersectionBilinForm k M.surface) × DihedralGroup n :=
  (Chow.picardPullbackIsometry k (surfaceIso e), (boundaryIso e).boundaryCycleAction A B)

@[simp]
theorem torelliAction_fst (e : M.pair ≅ N.pair) :
    (torelliAction A B e).1 = Chow.picardPullbackIsometry k (surfaceIso e) := (rfl)

@[simp]
theorem torelliAction_snd (e : M.pair ≅ N.pair) :
    (torelliAction A B e).2 = (boundaryIso e).boundaryCycleAction A B := (rfl)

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

variable (G : (Chow.intersectionBilinForm k N.surface).IsometryEquiv
  (Chow.intersectionBilinForm k M.surface)) (act : DihedralGroup n)

/-- An isomorphism realizes the specified data precisely when it induces each action. -/
theorem torelliAction_eq_iff (e : M.pair ≅ N.pair) :
    torelliAction A B e = (G, act) ↔
      Chow.picardPullbackIsometry k (surfaceIso e) = G ∧
        (boundaryIso e).boundaryCycleAction A B = act := by
  rw [torelliAction, Prod.mk.injEq]

/-- The fiber of the action on the Picard lattice and numbered branches over the prescribed
isometry and dihedral element. -/
abbrev SignedTorelliPairIso := {e // torelliAction A B e = (G, act)}

namespace SignedTorelliPairIso

variable {A B G act} (e : SignedTorelliPairIso A B G act)

/-- The induced Picard isometry is the one prescribed in the fiber. -/
@[simp]
theorem picardPullbackIsometry_eq :
    Chow.picardPullbackIsometry k (surfaceIso e.val) = G :=
  ((torelliAction_eq_iff A B G act e.val).mp e.property).1

/-- Evaluate the prescribed isometry on a line bundle class. -/
@[simp]
theorem pullback_eq (L : LineBundleClass N.surface) :
    LineBundleClass.pullback (surfaceIso e.val).hom L = (G (Additive.ofMul L)).toMul := by
  simpa only [Chow.picardPullbackIsometry_apply, toMul_ofMul] using
    congrArg Additive.toMul (DFunLike.congr_fun e.picardPullbackIsometry_eq (Additive.ofMul L))

/-- The induced permutation of ordered branches is the prescribed dihedral element. -/
@[simp]
theorem boundaryCycleAction_eq :
    (boundaryIso e.val).boundaryCycleAction A B = act :=
  ((torelliAction_eq_iff A B G act e.val).mp e.property).2

/-- The identity pair isomorphism realizes the identity Picard isometry and trivial dihedral
action. -/
def refl (A : NodalCycleNumbering p n) :
    SignedTorelliPairIso A A (BilinForm.IsometryEquiv.refl _) 1 :=
  ⟨Iso.refl M.pair, torelliAction_refl A⟩

@[simp]
theorem refl_val (A : NodalCycleNumbering p n) : (refl A).val = Iso.refl M.pair := (rfl)

/-- Inverting a signed Torelli isomorphism inverts both its Picard isometry and its dihedral
action. -/
def symm : SignedTorelliPairIso B A G.symm act⁻¹ :=
  ⟨e.val.symm, by rw [torelliAction_symm, e.property]⟩

@[simp]
theorem symm_val : e.symm.val = e.val.symm := (rfl)

/-- Composing signed Torelli isomorphisms composes their Picard isometries contravariantly and
their dihedral actions covariantly. -/
def trans {C : NodalCycleNumbering r n}
    {H : (Chow.intersectionBilinForm k P.surface).IsometryEquiv
      (Chow.intersectionBilinForm k N.surface)} {act' : DihedralGroup n}
    (f : SignedTorelliPairIso B C H act') :
    SignedTorelliPairIso A C (H.trans G) (act' * act) :=
  ⟨e.val ≪≫ f.val, by rw [torelliAction_trans, e.property, f.property]⟩

@[simp]
theorem trans_val {C : NodalCycleNumbering r n}
    {H : (Chow.intersectionBilinForm k P.surface).IsometryEquiv
      (Chow.intersectionBilinForm k N.surface)} {act' : DihedralGroup n}
    (f : SignedTorelliPairIso B C H act') :
    (e.trans f).val = e.val ≪≫ f.val := (rfl)

end SignedTorelliPairIso

end SurfacePair

namespace NumberedSurfacePair

variable (P Q : NumberedSurfacePair k n)

/-- The Picard pullback isometry and forward dihedral branch action induced by a pair
isomorphism between numbered surface pairs. -/
abbrev torelliAction (e : P.pair ≅ Q.pair) :
    (Chow.intersectionBilinForm k Q.surface).IsometryEquiv
      (Chow.intersectionBilinForm k P.surface) × DihedralGroup n :=
  SurfacePair.torelliAction P.cycle Q.cycle e

/-- Pair isomorphisms between two numbered surface pairs realizing a prescribed Picard pullback
isometry and dihedral action on the ordered boundary branches. -/
abbrev SignedTorelliPairIso
    (G : (Chow.intersectionBilinForm k Q.surface).IsometryEquiv
      (Chow.intersectionBilinForm k P.surface))
    (act : DihedralGroup n) :=
  SurfacePair.SignedTorelliPairIso P.cycle Q.cycle G act

end NumberedSurfacePair

end QPainleve
