/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Fan.Picard.WeightedBoundary
public import QPainleve.SignedClusterModularGroup.Boundary.Isometry
public import QPainleve.SignedClusterModularGroup.Realization.Agreement
public import QPainleve.SignedClusterModularGroup.Realization.Basic
public import QPainleve.SignedClusterModularGroup.Realization.Surface.Classes

/-!
# Boundary classes of geometric realizations

The generic points of a numbered nodal Cartier boundary give prime divisor classes
in the marked Picard lattice. A pair isomorphism acts forward on those points and
pulls their classes back along the inverse permutation. Thus a geometric realization
between fibers of a fixed boundary marking gives a signed boundary isometry, or a
boundary rotation when the action preserves orientation.

The pullback calculation uses `LineBundleClass.pullback_primeDivisorClass_mapOfIsOpenImmersion`
on the ambient surface isomorphism. The pullback along a toric contraction gives
the total boundary class in terms of its multiplicities along the strict toric rays.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory DihedralGroup Order TauCeti.AlgebraicGeometry
open Scheme Scheme.IdealSheafData

universe u

namespace QPainleve.SignedClusterModularGroup

variable {k : Type u} [Field k]

variable [IsSepClosed k] {n : ℕ} [NeZero n]

variable {L₀ : Type u} [AddCommGroup L₀] {B₀ : LinearMap.BilinForm ℤ L₀}
variable {L₁ : Type u} [AddCommGroup L₁] {B₁ : LinearMap.BilinForm ℤ L₁}
  {X₀ X₁ : Scheme.{u}} {M : MarkedSurface k n B₀ X₀} {N : MarkedSurface k n B₁ X₁}

namespace FiberRealization

variable [IsIntegral X₀] [X₀.IsSeparated] [X₁.IsSeparated]
  {F : X₀ ⤏ X₁} {I : B₁.IsometryEquiv B₀} {g : DihedralGroup n}

/-- Picard pullback along a fiber realization sends a numbered boundary class to the
class at the inverse image of its component under the forward dihedral action. -/
theorem picard_boundaryClass (R : FiberRealization M N F I g)
    (hM : M.boundaryIdeal.IsEffectiveCartier) (hN : N.boundaryIdeal.IsEffectiveCartier)
    (j : ZMod n) :
    I (N.boundaryClass hN j) = M.boundaryClass hM (cycleVertexPerm g⁻¹ j) := by
  have hprime := M.map_boundaryPrime hM hN R.iso (cycleVertexPerm g⁻¹ j)
  rw [R.boundaryAction_eq, ← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one,
    Equiv.Perm.one_apply] at hprime
  apply M.picardMarking.injective
  rw [R.picard_eq, N.picardMarking_boundaryClass, M.picardMarking_boundaryClass, toMul_ofMul]
  exact congrArg Additive.ofMul (hprime ▸
    LineBundleClass.pullback_primeDivisorClass_mapOfIsOpenImmersion
      (SurfacePair.surfaceIso R.iso).hom (M.boundaryPrime hM (cycleVertexPerm g⁻¹ j)))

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
    (h₀ : (P₀ (c ≫ C.domainSource)).boundaryIdeal.IsEffectiveCartier)
    (h₁ : (P₁ (c ≫ C.domainTarget)).boundaryIdeal.IsEffectiveCartier)
    (j : ZMod n) :
    R.picard ((P₁ (c ≫ C.domainTarget)).boundaryClass h₁ j) =
      (P₀ (c ≫ C.domainSource)).boundaryClass h₀ (cycleVertexPerm R.boundaryAction⁻¹ j) :=
  (R.fiber c).picard_boundaryClass h₀ h₁ j

section BoundaryOrthogonal

variable {d₀ : ZMod n → L₀} {d₁ : ZMod n → L₁}
  {h₀ : ∀ c, (P₀ c).boundaryIdeal.IsEffectiveCartier}
  {h₁ : ∀ c, (P₁ c).boundaryIdeal.IsEffectiveCartier}
  (hd₀ : ∀ c j, (P₀ c).boundaryClass (h₀ c) j = d₀ j)
  (hd₁ : ∀ c j, (P₁ c).boundaryClass (h₁ c) j = d₁ j)

local notation "K₀" => B₀.orthogonal (Submodule.span ℤ (Set.range d₀))
local notation "K₁" => B₁.orthogonal (Submodule.span ℤ (Set.range d₁))

/-- Marked Picard pullback restricts to an equivalence between the target and source
boundary orthogonals. -/
def boundaryOrthogonalEquiv : K₁ ≃ₗ[ℤ] K₀ := by
  have hspan : (Submodule.span ℤ (Set.range d₁)).map R.picard.toLinearEquiv.toLinearMap =
      Submodule.span ℤ (Set.range d₀) := by
    obtain ⟨c⟩ := nonempty_centerPoint C
    have h (j : ZMod n) : R.picard (d₁ j) = d₀ (cycleVertexPerm R.boundaryAction⁻¹ j) := by
      simpa only [hd₀, hd₁] using R.picard_boundaryClass c (h₀ _) (h₁ _) j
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
  (D : ZMod n → L₀) (hD : ∀ c, (P c).boundaryIdeal.IsEffectiveCartier)
  (hmark : ∀ c j, (P c).boundaryClass (hD c) j = D j)

include hmark in
/-- Pullback in the common marking subtracts the forward boundary shift before
applying the branch sign to the index. -/
theorem picard_apply_boundaryClass (j : ZMod n) :
    A.picard (D j) = D (A.orientation • (j - A.boundaryPerm 0)) := by
  obtain ⟨c⟩ := nonempty_centerPoint C₀
  have h := A.picard_boundaryClass c (hD _) (hD _) j
  rwa [hmark, hmark, cycleVertexPerm_inv_apply, ← A.orientation_def, ← A.boundaryPerm_def] at h

include hmark in
/-- For a fixed marked boundary, the Picard pullback together with the branch orientation
of a geometric self-realization belongs to the signed boundary isometry group. -/
theorem picard_mem_signedBoundaryIsometryGroup :
    (B₀.isometryGroupEquivIsometryEquiv.symm A.picard, A.orientation) ∈
      signedBoundaryIsometryGroup B₀ D := by
  refine (mem_signedBoundaryIsometryGroup_iff B₀ D).2
    ⟨-(A.orientation • A.boundaryPerm 0), fun j ↦ ?_⟩
  simpa only [LinearMap.BilinForm.coe_isometryGroupEquivIsometryEquiv_symm, sub_eq_add_neg,
    smul_add, smul_neg] using A.picard_apply_boundaryClass D hD hmark j

include hmark in
/-- An orientation-preserving geometric self-realization of a fixed marked boundary
acts by a boundary rotation on the Picard lattice. -/
theorem picard_mem_boundaryRotationGroup (hpos : A.orientation = 1) :
    B₀.isometryGroupEquivIsometryEquiv.symm A.picard ∈ boundaryRotationGroup B₀ D := by
  have h := A.picard_mem_signedBoundaryIsometryGroup D hD hmark
  rw [hpos] at h
  simpa only [mem_boundaryRotationGroup_iff, mem_signedBoundaryIsometryGroup_iff, one_smul] using h

include hmark in
/-- The signed Picard action of a geometric self-realization in a fixed boundary marking. -/
def toSignedBoundaryIsometry : signedBoundaryIsometryGroup B₀ D :=
  ⟨(B₀.isometryGroupEquivIsometryEquiv.symm A.picard, A.orientation),
    A.picard_mem_signedBoundaryIsometryGroup D hD hmark⟩

@[simp]
theorem coe_toSignedBoundaryIsometry :
    (↑(A.toSignedBoundaryIsometry D hD hmark) : B₀.isometryGroup × ℤˣ) =
      (B₀.isometryGroupEquivIsometryEquiv.symm A.picard, A.orientation) :=
  (rfl)

include hmark in
@[simp]
theorem toSignedBoundaryIsometry_refl :
    (GeometricRealization.refl P).toSignedBoundaryIsometry D hD hmark = 1 := by
  apply Subtype.ext
  rw [coe_toSignedBoundaryIsometry, Subgroup.coe_one]
  refine Prod.ext ?_ ?_
  · apply Subtype.ext
    refine LinearEquiv.ext fun a ↦ ?_
    simp only [refl_picard, LinearMap.BilinForm.coe_isometryGroupEquivIsometryEquiv_symm]
    rfl
  · simp [orientation_def]

variable [PreirreducibleSpace T₀.left]
  {C₁ : T₀.left.PartialMap T₀.left} [IsDominant C₁.hom] [C₁.IsOver T₀.hom T₀.hom]
  {F₁ : X₀ ⤏ X₀} [F₁.IsDominant]

include hmark in
/-- Signed Picard actions compose by pullback, with the first geometric map's action
on the left of the product. -/
@[simp]
theorem toSignedBoundaryIsometry_comp (A' : GeometricRealization P P C₁ F₁) :
    (A.comp A').toSignedBoundaryIsometry D hD hmark =
      A.toSignedBoundaryIsometry D hD hmark * A'.toSignedBoundaryIsometry D hD hmark := by
  apply Subtype.ext
  simp only [coe_toSignedBoundaryIsometry, Subgroup.coe_mul, Prod.mk_mul_mk]
  refine Prod.ext ?_ ((A.comp_orientation A').trans (mul_comm _ _))
  apply Subtype.ext
  refine LinearEquiv.ext fun a ↦ ?_
  simp only [comp_picard, Subgroup.coe_mul, mul_apply_eq_comp,
    LinearMap.BilinForm.coe_isometryGroupEquivIsometryEquiv_symm]
  rfl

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
def totalBoundaryRayMultiplicity (hD : M.boundaryIdeal.IsEffectiveCartier) (ρ : Φ.Ray) : ℤ :=
  letI := Fan.isIntegral_internalBlowupTower k b s center hΦ
  Fan.internalBlowupRayMultiplicity k hΦ b s center (hD.comap_of_isDominant p.projection) ρ

/-- The contracted boundary multiplicity is the ray coefficient of the pulled-back divisor. -/
theorem totalBoundaryRayMultiplicity_def (hD : M.boundaryIdeal.IsEffectiveCartier) (ρ : Φ.Ray) :
    letI := Fan.isIntegral_internalBlowupTower k b s center hΦ
    p.totalBoundaryRayMultiplicity hD ρ =
      Fan.internalBlowupRayMultiplicity k hΦ b s center (hD.comap_of_isDominant p.projection) ρ :=
  (rfl)

/-- Every ray of the strict toric boundary occurs in the total transform. -/
theorem totalBoundaryRayMultiplicity_pos (hD : M.boundaryIdeal.IsEffectiveCartier) (ρ : Φ.Ray) :
    0 < p.totalBoundaryRayMultiplicity hD ρ := by
  rw [p.totalBoundaryRayMultiplicity_def, Fan.internalBlowupRayMultiplicity_pos_iff,
    p.support_comap]
  exact (mem_boundaryPrimes.mp
    (Fan.internalBlowupBoundaryPrimeEquiv k hΦ b s center ρ).property).1

/-- The marked inclusion sends the total boundary class to the weighted strict boundary
class with its actual pullback multiplicities. -/
theorem inclusion_sum_boundaryClass (hD : M.boundaryIdeal.IsEffectiveCartier) :
    ι (∑ j, M.boundaryClass hD j) =
      Fan.markedBoundaryMap k hΦ s (p.totalBoundaryRayMultiplicity hD) := by
  let := Fan.isIntegral_internalBlowupTower k b s center hΦ
  have hPullback := hD.comap_of_isDominant p.projection
  have hclass : pullback p.projection (LineBundleClass.mk hD.toInvertibleSheaf)⁻¹ =
      (LineBundleClass.mk hPullback.toInvertibleSheaf)⁻¹ := by
    rw [pullback_inv, hD.pullback_mk_toInvertibleSheaf hPullback]
  rw [← p.marked_pullback, M.picardMarking_sum_boundaryClass, toMul_ofMul, hclass]
  exact Fan.internalBlowupPicardMarking_symm_ofMul_inv_toInvertibleSheaf
    k hΦ b s center hPullback p.support_comap.le

end QPainleve.SignedClusterModularGroup.ContractedToricFiber
