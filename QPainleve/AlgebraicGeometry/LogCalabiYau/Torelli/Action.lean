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

## Main declarations

* `QPainleve.SurfacePair.torelliAction`: Picard pullback isometry and forward dihedral branch
  action of a pair isomorphism.
* `QPainleve.SurfacePair.SignedTorelliPairIso` /
  `QPainleve.NumberedSurfacePair.SignedTorelliPairIso`: pair isomorphisms realizing a prescribed
  Picard isometry and dihedral branch action.
* `QPainleve.NumberedSurfacePair.signedTorelliPairIsoReindexEquiv`: dihedral reduction identifying
  a signed Torelli isomorphism realizing `act` with an orientation-preserving one into
  `Q.reindex act`.
* `QPainleve.NumberedSurfacePair.pairIsoBoundaryOrthogonalIsometry` and
  `QPainleve.NumberedSurfacePair.finrank_boundaryOrthogonal_eq_of_pairIso`: functorial isometry
  and rank invariance on `D^⊥` induced by a pair isomorphism.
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

/-- Reindexing the source boundary cycle by `g` multiplies the dihedral Torelli action on the right
by `g`. -/
@[simp]
theorem torelliAction_reindex_left (g : DihedralGroup n) (e : M.pair ≅ N.pair) :
    torelliAction (A.reindex g) B e =
      ((torelliAction A B e).1, (torelliAction A B e).2 * g) := by
  refine Prod.ext rfl ?_
  have h := torelliAction_trans (A.reindex g) A B (Iso.refl M.pair) e
  rw [Iso.refl_trans] at h
  have hsnd := congrArg Prod.snd h
  simp only [torelliAction_snd] at hsnd ⊢
  have hrefl : (boundaryIso (Iso.refl M.pair)).boundaryCycleAction (A.reindex g) A = g := by
    have : (Iso.refl M.boundary).hom.IsOver S(k) := by rw [Iso.refl_hom]; infer_instance
    exact ((boundaryIso (Iso.refl M.pair)).boundaryCycleAction_congr (A.reindex g) A _
      boundaryIso_refl).trans (A.boundaryCycleAction_refl_reindex g)
  rwa [hrefl] at hsnd

/-- Reindexing the target boundary cycle by `g` multiplies the dihedral Torelli action on the left
by `g⁻¹`. -/
@[simp]
theorem torelliAction_reindex_right (g : DihedralGroup n) (e : M.pair ≅ N.pair) :
    torelliAction A (B.reindex g) e =
      ((torelliAction A B e).1, g⁻¹ * (torelliAction A B e).2) := by
  refine Prod.ext rfl ?_
  have h := torelliAction_trans A B (B.reindex g) e (Iso.refl N.pair)
  rw [Iso.trans_refl] at h
  have hsnd := congrArg Prod.snd h
  simp only [torelliAction_snd] at hsnd ⊢
  have hrefl : (boundaryIso (Iso.refl N.pair)).boundaryCycleAction B (B.reindex g) = g⁻¹ := by
    have hinv := torelliAction_symm (B.reindex g) B (Iso.refl N.pair)
    have h1 := congrArg Prod.snd hinv
    simp only [Iso.refl_symm, torelliAction_snd] at h1
    have h2 : (boundaryIso (Iso.refl N.pair)).boundaryCycleAction (B.reindex g) B = g := by
      have : (Iso.refl N.boundary).hom.IsOver S(k) := by rw [Iso.refl_hom]; infer_instance
      exact ((boundaryIso (Iso.refl N.pair)).boundaryCycleAction_congr (B.reindex g) B _
        boundaryIso_refl).trans (B.boundaryCycleAction_refl_reindex g)
    rwa [h2] at h1
  rwa [hrefl] at hsnd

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

/-- **Dihedral reduction.** Realizing a dihedral action `act` between `A` and `B` is equivalent to
realizing the identity action `1` between `A` and the reindexed target cycle `B.reindex act`. -/
def reindexRightEquiv :
    SignedTorelliPairIso A B G act ≃ SignedTorelliPairIso A (B.reindex act) G 1 where
  toFun e := ⟨e.val, by rw [torelliAction_reindex_right, e.property, inv_mul_cancel]⟩
  invFun e := ⟨e.val, by
    have h := e.property
    rw [torelliAction_reindex_right, Prod.mk.injEq] at h
    exact Prod.ext h.1 (by simpa only [mul_one] using (inv_mul_eq_iff_eq_mul.mp h.2))⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem reindexRightEquiv_apply_val : (reindexRightEquiv e).val = e.val := (rfl)

@[simp]
theorem reindexRightEquiv_symm_apply_val (f : SignedTorelliPairIso A (B.reindex act) G 1) :
    ((reindexRightEquiv (A := A) (B := B) (G := G) (act := act)).symm f).val = f.val := (rfl)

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

/-- **Dihedral reduction on `NumberedSurfacePair`.** A signed Torelli isomorphism realizing `act`
from `P` to `Q` is canonically equivalent to an orientation-preserving Torelli isomorphism from
`P` to `Q.reindex act`. -/
def signedTorelliPairIsoReindexEquiv
    (G : (Chow.intersectionBilinForm k Q.surface).IsometryEquiv
      (Chow.intersectionBilinForm k P.surface))
    (act : DihedralGroup n) :
    P.SignedTorelliPairIso Q G act ≃ P.SignedTorelliPairIso (Q.reindex act) G 1 :=
  SurfacePair.SignedTorelliPairIso.reindexRightEquiv

@[simp]
theorem signedTorelliPairIsoReindexEquiv_apply_val
    (G : (Chow.intersectionBilinForm k Q.surface).IsometryEquiv
      (Chow.intersectionBilinForm k P.surface))
    (act : DihedralGroup n) (e : P.SignedTorelliPairIso Q G act) :
    (P.signedTorelliPairIsoReindexEquiv Q G act e).val = e.val :=
  (rfl)

@[simp]
theorem signedTorelliPairIsoReindexEquiv_symm_apply_val
    (G : (Chow.intersectionBilinForm k Q.surface).IsometryEquiv
      (Chow.intersectionBilinForm k P.surface))
    (act : DihedralGroup n) (e : P.SignedTorelliPairIso (Q.reindex act) G 1) :
    ((P.signedTorelliPairIsoReindexEquiv Q G act).symm e).val = e.val :=
  (rfl)

/-- **Dihedral reduction on existence.** A Picard isometry realizes a dihedral action `act`
between `P` and `Q` iff it realizes the identity action `1` between `P` and `Q.reindex act`. -/
theorem nonempty_signedTorelliPairIso_iff_reindex
    (G : (Chow.intersectionBilinForm k Q.surface).IsometryEquiv
      (Chow.intersectionBilinForm k P.surface))
    (act : DihedralGroup n) :
    Nonempty (P.SignedTorelliPairIso Q G act) ↔
      Nonempty (P.SignedTorelliPairIso (Q.reindex act) G 1) :=
  (P.signedTorelliPairIsoReindexEquiv Q G act).nonempty_congr

/-- A pair isomorphism `e : P.pair ≅ Q.pair` induces an isometry between the restricted
intersection pairings on the boundary orthogonal complements `Q.boundaryOrthogonal` and
`P.boundaryOrthogonal` via Picard pullback. -/
def pairIsoBoundaryOrthogonalIsometry (e : P.pair ≅ Q.pair) :
    ((Chow.intersectionBilinForm k Q.surface).restrict Q.boundaryOrthogonal).IsometryEquiv
      ((Chow.intersectionBilinForm k P.surface).restrict P.boundaryOrthogonal) :=
  let act := (SurfacePair.boundaryIso e).boundaryCycleAction P.cycle Q.cycle
  Q.boundaryOrthogonalIsometry P (DihedralGroup.cycleVertexPerm act).symm
    (Chow.picardPullbackIsometry k (SurfacePair.surfaceIso e)) fun j ↦ by
      have hmap := P.map_boundaryPrime e ((DihedralGroup.cycleVertexPerm act).symm j)
      rw [Equiv.apply_symm_apply] at hmap
      have hpull := LineBundleClass.pullback_primeDivisorClass_mapOfIsOpenImmersion
        (SurfacePair.surfaceIso e).hom
        (P.boundaryPrime ((DihedralGroup.cycleVertexPerm act).symm j))
      rw [hmap] at hpull
      simpa only [Chow.picardPullbackIsometry_apply, toMul_ofMul] using
        congrArg Additive.ofMul hpull

/-- Evaluation of `pairIsoBoundaryOrthogonalIsometry`: it acts by Picard pullback along
`(surfaceIso e).hom`. -/
@[simp]
theorem coe_pairIsoBoundaryOrthogonalIsometry_apply (e : P.pair ≅ Q.pair)
    (x : Q.boundaryOrthogonal) :
    (P.pairIsoBoundaryOrthogonalIsometry Q e x : Additive (LineBundleClass P.surface)) =
      Additive.ofMul (LineBundleClass.pullback (SurfacePair.surfaceIso e).hom x.val.toMul) := by
  rw [pairIsoBoundaryOrthogonalIsometry, coe_boundaryOrthogonalIsometry_apply,
    Chow.picardPullbackIsometry_apply]

/-- The identity pair isomorphism induces the identity isometry on `D^⊥`. -/
@[simp]
theorem pairIsoBoundaryOrthogonalIsometry_refl :
    P.pairIsoBoundaryOrthogonalIsometry P (Iso.refl P.pair) =
      BilinForm.IsometryEquiv.refl _ :=
  DFunLike.ext _ _ fun x ↦ Subtype.ext (by simp)

/-- Composing pair isomorphisms composes their induced `D^⊥` isometries contravariantly. -/
theorem pairIsoBoundaryOrthogonalIsometry_trans {R : NumberedSurfacePair k n}
    (e : P.pair ≅ Q.pair) (f : Q.pair ≅ R.pair) :
    P.pairIsoBoundaryOrthogonalIsometry R (e ≪≫ f) =
      (Q.pairIsoBoundaryOrthogonalIsometry R f).trans
        (P.pairIsoBoundaryOrthogonalIsometry Q e) :=
  DFunLike.ext _ _ fun x ↦ Subtype.ext (by
    simp [SurfacePair.surfaceIso_trans, LineBundleClass.pullback_comp])

/-- Inverting a pair isomorphism inverts its induced `D^⊥` isometry. -/
@[simp]
theorem pairIsoBoundaryOrthogonalIsometry_symm (e : P.pair ≅ Q.pair) :
    Q.pairIsoBoundaryOrthogonalIsometry P e.symm =
      (P.pairIsoBoundaryOrthogonalIsometry Q e).symm := by
  refine DFunLike.ext _ _ fun x ↦ ?_
  have h := DFunLike.congr_fun
    (P.pairIsoBoundaryOrthogonalIsometry_trans Q e e.symm) x
  rw [Iso.self_symm_id, pairIsoBoundaryOrthogonalIsometry_refl,
    BilinForm.IsometryEquiv.refl_apply, BilinForm.IsometryEquiv.trans_apply] at h
  exact (BilinForm.IsometryEquiv.symm_apply_apply
    (P.pairIsoBoundaryOrthogonalIsometry Q e) _).symm.trans
    (congrArg (P.pairIsoBoundaryOrthogonalIsometry Q e).symm h.symm)

/-- The rank of the boundary orthogonal complement `D^⊥` is invariant under pair isomorphisms. -/
theorem finrank_boundaryOrthogonal_eq_of_pairIso (e : P.pair ≅ Q.pair) :
    Module.finrank ℤ P.boundaryOrthogonal = Module.finrank ℤ Q.boundaryOrthogonal :=
  (P.pairIsoBoundaryOrthogonalIsometry Q e).toLinearEquiv.finrank_eq.symm

end NumberedSurfacePair

end QPainleve
