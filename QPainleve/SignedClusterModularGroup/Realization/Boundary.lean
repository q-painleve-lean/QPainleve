/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.Surface.Picard.WeightedBoundary
public import QPainleve.SignedClusterModularGroup.Boundary.Isometry
public import QPainleve.SignedClusterModularGroup.Realization.Agreement
public import QPainleve.SignedClusterModularGroup.Realization.Basic
public import QPainleve.AlgebraicGeometry.LogCalabiYau.Marked

/-!
# Boundary classes of geometric realizations

The generic points of a numbered nodal Cartier boundary give prime divisor classes
in the marked Picard lattice. A pair isomorphism acts forward on those points and
pulls their classes back along the inverse permutation. Thus a geometric realization
between fibers of a fixed boundary marking gives a dihedral boundary isometry.
Forgetting the rotation gives its signed action.

The pullback calculation uses `LineBundleClass.pullback_primeDivisorClass_mapOfIsOpenImmersion`
on the ambient surface isomorphism. The pullback along a toric contraction gives
the total boundary class in terms of its multiplicities along the strict toric rays.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory DihedralGroup Order TauCeti.AlgebraicGeometry
open Scheme Scheme.IdealSheafData

universe u v₀ v₁

namespace QPainleve.SignedClusterModularGroup

variable {k : Type u} [Field k]

variable [IsSepClosed k] {n : ℕ} [NeZero n]

variable {L₀ : Type v₀} [AddCommGroup L₀] {B₀ : LinearMap.BilinForm ℤ L₀}
variable {L₁ : Type v₁} [AddCommGroup L₁] {B₁ : LinearMap.BilinForm ℤ L₁}
  {X₀ X₁ : Scheme.{u}} {M : MarkedSurface k n B₀ X₀} {N : MarkedSurface k n B₁ X₁}

namespace FiberRealization

variable [IsIntegral X₀] [X₀.IsSeparated] [X₁.IsSeparated]
  {F : X₀ ⤏ X₁} {I : B₁.IsometryEquiv B₀} {g : DihedralGroup n}

/-- Picard pullback along a fiber realization sends a numbered boundary class to the
class at the inverse image of its component under the forward dihedral action. -/
theorem picard_boundaryClass (R : FiberRealization M N F I g)
    (j : ZMod n) :
    I (N.boundaryClass j) = M.boundaryClass (cycleVertexPerm g⁻¹ j) := by
  have h := M.toMarkedPair.picard_boundaryClass (N := N.toMarkedPair) R.iso j
  rw [← R.picard_eq, LinearEquiv.symm_apply_apply, R.boundaryAction_eq] at h
  exact h

end FiberRealization

namespace GeometricRealization

variable [IsIntegral X₀] [X₀.IsSeparated] [X₁.IsSeparated]
  {T₀ T₁ : Over (Spec (CommRingCat.of k))}
  [Nonempty T₀.left] [Smooth T₀.hom]
  {P₀ : Point T₀ → MarkedSurface k n B₀ X₀} {P₁ : Point T₁ → MarkedSurface k n B₁ X₁}
  {C : T₀.left.PartialMap T₁.left} [IsDominant C.hom] [C.IsOver T₀.hom T₁.hom]
  {F : X₀ ⤏ X₁} [F.IsDominant] (R : GeometricRealization P₀ P₁ C F)

/-- The constant Picard pullback takes the target boundary classes to the source classes
indexed by the inverse dihedral action. The classes can be read at any center in the domain. -/
theorem picard_boundaryClass (c : CenterPoint C)
    (j : ZMod n) :
    R.picard ((P₁ (c ≫ C.domainTarget)).boundaryClass j) =
      (P₀ (c ≫ C.domainSource)).boundaryClass (cycleVertexPerm R.boundaryAction⁻¹ j) :=
  (R.fiber c).picard_boundaryClass j

section BoundaryOrthogonal

variable {d₀ : ZMod n → L₀} {d₁ : ZMod n → L₁}
  (hd₀ : ∀ c j, (P₀ c).boundaryClass j = d₀ j)
  (hd₁ : ∀ c j, (P₁ c).boundaryClass j = d₁ j)

local notation "K₀" => B₀.orthogonal (Submodule.span ℤ (Set.range d₀))
local notation "K₁" => B₁.orthogonal (Submodule.span ℤ (Set.range d₁))

/-- Marked Picard pullback restricts to an equivalence between the target and source
boundary orthogonals. -/
def boundaryOrthogonalEquiv : K₁ ≃ₗ[ℤ] K₀ := by
  have hspan : (Submodule.span ℤ (Set.range d₁)).map R.picard.toLinearEquiv.toLinearMap =
      Submodule.span ℤ (Set.range d₀) := by
    obtain ⟨c⟩ := nonempty_centerPoint C
    have h (j : ZMod n) : R.picard (d₁ j) = d₀ (cycleVertexPerm R.boundaryAction⁻¹ j) := by
      simpa only [hd₀, hd₁] using R.picard_boundaryClass c j
    simp only [Submodule.map_span, LinearEquiv.coe_toLinearMap,
      LinearMap.BilinForm.IsometryEquiv.coe_toLinearEquiv, ← Set.range_comp', funext h]
    exact congrArg (Submodule.span ℤ) (EquivLike.range_comp d₀ (cycleVertexPerm R.boundaryAction⁻¹))
  exact R.picard.toLinearEquiv.ofSubmodules K₁ K₀
    ((R.picard.map_orthogonal _).trans (congrArg B₀.orthogonal hspan))

/-- The restricted Picard pullback has the same ambient action. -/
@[simp]
theorem coe_boundaryOrthogonalEquiv_apply (x : K₁) :
    (R.boundaryOrthogonalEquiv hd₀ hd₁ x : L₀) = R.picard x := by
  simp [boundaryOrthogonalEquiv]

end BoundaryOrthogonal

variable {P : Point T₀ → MarkedSurface k n B₀ X₀}
  {C₀ : T₀.left.PartialMap T₀.left} [IsDominant C₀.hom] [C₀.IsOver T₀.hom T₀.hom]
  {F₀ : X₀ ⤏ X₀} [F₀.IsDominant] (A : GeometricRealization P P C₀ F₀)
  (D : ZMod n → L₀)
  (hmark : ∀ c j, (P c).boundaryClass j = D j)

include hmark in
/-- Pullback in the common marking subtracts the forward boundary shift before
applying the branch sign to the index. -/
theorem picard_apply_boundaryClass (j : ZMod n) :
    A.picard (D j) = D (A.orientation • (j - A.boundaryPerm 0)) := by
  obtain ⟨c⟩ := nonempty_centerPoint C₀
  have h := A.picard_boundaryClass c j
  rwa [hmark, hmark, cycleVertexPerm_inv_apply, ← A.orientation_def, ← A.boundaryPerm_def] at h

open MulOpposite DihedralBoundaryIsometryGroup

include hmark in
/-- The full action of a self-realization keeps the permutation of ordered branches
even when distinct components have the same marked class. -/
def toDihedralBoundaryIsometry : dihedralBoundaryIsometryGroup B₀ D := by
  refine ⟨(op (B₀.isometryGroupEquivIsometryEquiv.symm A.picard), A.boundaryAction),
    (mem_dihedralBoundaryIsometryGroup_iff B₀ D).mpr fun j ↦ ?_⟩
  have h := A.picard_apply_boundaryClass D hmark (cycleVertexPerm A.boundaryAction j)
  rw [A.orientation_def, A.boundaryPerm_def, ← cycleVertexPerm_inv_apply,
    ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply] at h
  simpa only [unop_op, LinearMap.BilinForm.coe_isometryGroupEquivIsometryEquiv_symm] using h

@[simp]
theorem coe_toDihedralBoundaryIsometry :
    (A.toDihedralBoundaryIsometry D hmark).val =
      (op (B₀.isometryGroupEquivIsometryEquiv.symm A.picard), A.boundaryAction) := (rfl)

include hmark in
/-- Forgetting the rotation recovers the signed Picard action of a self-realization. -/
def toSignedBoundaryIsometry : signedBoundaryIsometryGroup B₀ D :=
  (toSigned B₀ D (A.toDihedralBoundaryIsometry D hmark)).unop

/-- The signed action is the image of the numbered action under the orientation character. -/
theorem op_toSignedBoundaryIsometry :
    op (A.toSignedBoundaryIsometry D hmark) =
      toSigned B₀ D (A.toDihedralBoundaryIsometry D hmark) := (rfl)

@[simp]
theorem coe_toSignedBoundaryIsometry :
    (↑(A.toSignedBoundaryIsometry D hmark) : B₀.isometryGroup × ℤˣ) =
      (B₀.isometryGroupEquivIsometryEquiv.symm A.picard, A.orientation) := by
  rw [toSignedBoundaryIsometry, coe_toSigned, coe_toDihedralBoundaryIsometry, A.orientation_def]
  rfl

include hmark in
/-- An orientation-preserving geometric self-realization of a fixed marked boundary
acts by a boundary rotation on the Picard lattice. -/
theorem picard_mem_boundaryRotationGroup (hpos : A.orientation = 1) :
    B₀.isometryGroupEquivIsometryEquiv.symm A.picard ∈ boundaryRotationGroup B₀ D := by
  have h := (A.toSignedBoundaryIsometry D hmark).property
  rw [coe_toSignedBoundaryIsometry, hpos] at h
  simpa only [mem_boundaryRotationGroup_iff, mem_signedBoundaryIsometryGroup_iff, one_smul] using h

include hmark in
@[simp]
theorem toDihedralBoundaryIsometry_refl :
    (GeometricRealization.refl P).toDihedralBoundaryIsometry D hmark = 1 := by
  apply Subtype.ext
  rw [coe_toDihedralBoundaryIsometry, Subgroup.coe_one]
  refine Prod.ext (unop_injective ?_) (refl_boundaryAction P)
  apply Subtype.ext
  refine LinearEquiv.ext fun a ↦ ?_
  simp only [unop_op, refl_picard, LinearMap.BilinForm.coe_isometryGroupEquivIsometryEquiv_symm]
  rfl

include hmark in
@[simp]
theorem toSignedBoundaryIsometry_refl :
    (GeometricRealization.refl P).toSignedBoundaryIsometry D hmark = 1 := by
  rw [toSignedBoundaryIsometry, toDihedralBoundaryIsometry_refl, map_one, unop_one]

variable [PreirreducibleSpace T₀.left]
  {C₁ : T₀.left.PartialMap T₀.left} [IsDominant C₁.hom] [C₁.IsOver T₀.hom T₀.hom]
  {F₁ : X₀ ⤏ X₀} [F₁.IsDominant]

include hmark in
/-- Dihedral actions compose in the order of the forward maps. -/
@[simp]
theorem toDihedralBoundaryIsometry_comp (A' : GeometricRealization P P C₁ F₁) :
    (A.comp A').toDihedralBoundaryIsometry D hmark =
      A'.toDihedralBoundaryIsometry D hmark * A.toDihedralBoundaryIsometry D hmark := by
  apply Subtype.ext
  simp only [coe_toDihedralBoundaryIsometry, Subgroup.coe_mul, Prod.mk_mul_mk]
  refine Prod.ext (unop_injective ?_) (A.comp_boundaryAction A')
  apply Subtype.ext
  refine LinearEquiv.ext fun a ↦ ?_
  simp only [unop_mul, unop_op, comp_picard, Subgroup.coe_mul, mul_apply_eq_comp,
    LinearMap.BilinForm.coe_isometryGroupEquivIsometryEquiv_symm]
  rfl

include hmark in
/-- Signed Picard actions compose by pullback, with the first geometric map's action
on the left of the product. -/
@[simp]
theorem toSignedBoundaryIsometry_comp (A' : GeometricRealization P P C₁ F₁) :
    (A.comp A').toSignedBoundaryIsometry D hmark =
      A.toSignedBoundaryIsometry D hmark * A'.toSignedBoundaryIsometry D hmark := by
  simp only [toSignedBoundaryIsometry, toDihedralBoundaryIsometry_comp, map_mul, unop_mul]

end GeometricRealization

end QPainleve.SignedClusterModularGroup

namespace QPainleve.SignedClusterModularGroup.ContractedToricFiber

open Multiplicative QPainleve.CharacterTorus TauCeti TauCeti.Toric LineBundleClass

variable {k : Type} [Field k] [IsAlgClosed k]

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i} [h₀ : Nonempty Φ.cones]
  {r m n : ℕ} [NeZero m] [NeZero n] {L : Type} [AddCommGroup L]
  {B : LinearMap.BilinForm ℤ L} {b : Module.Basis (Fin 2) ℤ N}
  {s : Fin r → Φ.Ray} {hΦ : Φ.IsRegular}

variable [PrestableFamily ((Φ.boundaryIdealSheaf k).subscheme ↘ Spec (.of k))] {γ : Type*}
  {a : γ → ((Φ.boundaryIdealSheaf k).subscheme ↘ Spec (.of k)).smoothLocus}
  {T : NodalCycleNumbering a m} {origin : ZMod m}
  {ι : L →ₗ[ℤ] (Additive (LineBundleClass (Φ.finiteFanScheme k)) × (Fin r → ℤ))}
  {c : Multiplicative (Fin r → ℤ) →* kˣ} {M : MarkedSurface k n B (scheme k (Fin r →₀ ℤ))}
  (p : ContractedToricFiber b s hΦ T origin ι c M)

local notation "center" => (fun j : Fin r ↦ c (ofAdd (Pi.single j 1)))

/-- The Weil multiplicity of the total transform of the boundary along a strict toric ray. -/
def totalBoundaryRayMultiplicity (ρ : Φ.Ray) : ℤ :=
  letI := Fan.isIntegral_internalBlowupTower k b s center hΦ
  Fan.internalBlowupRayMultiplicity k hΦ b s center
        (M.isEffectiveCartier_boundaryIdeal.comap_of_isDominant p.projection) ρ

/-- The contracted boundary multiplicity is the ray coefficient of the pulled-back divisor. -/
theorem totalBoundaryRayMultiplicity_def (ρ : Φ.Ray) :
    letI := Fan.isIntegral_internalBlowupTower k b s center hΦ
    p.totalBoundaryRayMultiplicity ρ =
      Fan.internalBlowupRayMultiplicity k hΦ b s center
        (M.isEffectiveCartier_boundaryIdeal.comap_of_isDominant p.projection) ρ :=
  (rfl)

/-- Every ray of the strict toric boundary occurs in the total transform. -/
theorem totalBoundaryRayMultiplicity_pos (ρ : Φ.Ray) :
    0 < p.totalBoundaryRayMultiplicity ρ := by
  rw [p.totalBoundaryRayMultiplicity_def, Fan.internalBlowupRayMultiplicity_pos_iff,
    p.support_comap]
  exact (mem_boundaryPrimes.mp
    (Fan.internalBlowupBoundaryPrimeEquiv k hΦ b s center ρ).property).1

/-- The marked inclusion sends the total boundary class to the weighted strict boundary
class with its actual pullback multiplicities. -/
theorem inclusion_sum_boundaryClass :
    ι (∑ j, M.boundaryClass j) =
      Fan.markedBoundaryMap k hΦ s p.totalBoundaryRayMultiplicity := by
  let := Fan.isIntegral_internalBlowupTower k b s center hΦ
  have hPullback := M.isEffectiveCartier_boundaryIdeal.comap_of_isDominant p.projection
  have hclass : pullback p.projection M.boundaryLineBundleClass =
      (LineBundleClass.mk hPullback.toInvertibleSheaf)⁻¹ := by
    rw [SurfacePair.boundaryLineBundleClass, pullback_inv,
      M.isEffectiveCartier_boundaryIdeal.pullback_mk_toInvertibleSheaf hPullback]
  rw [← p.marked_pullback, M.picardMarking_sum_boundaryClass, toMul_ofMul, hclass]
  exact Fan.internalBlowupPicardMarking_symm_ofMul_inv_toInvertibleSheaf
    k hΦ b s center hPullback p.support_comap.le

end QPainleve.SignedClusterModularGroup.ContractedToricFiber
