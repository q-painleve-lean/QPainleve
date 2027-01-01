/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.DiagonalGluing.Basic
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.Maps
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.DiagonalIndex.Polynomial
import QPainleve.Algebra.Polynomial.Laurent.Action

/-! # Cut transitions and twists for diagonal polynomial lattices -/

public section

namespace TauCeti.AlgebraicGeometry.projectiveLine.PolynomialLattices

variable {ι : Type*} (b c : ι → ℤ) (r s : ℤ)

/-- Change of cut for the divisor `r[0] + s[∞]` with signed weights `b`. -/
def twistCut (i : ι) : ℤ :=
  c i + (if 0 < b i then -r else s) * b i

theorem twistCut_apply (i : ι) :
    twistCut b c r s i = c i + (if 0 < b i then -r else s) * b i := by rfl

@[simp] theorem twistCut_of_pos {i : ι} (h : 0 < b i) :
    twistCut b c r s i = c i + -r * b i := by
  simp [twistCut_apply, h]

@[simp] theorem twistCut_of_nonpos {i : ι} (h : b i ≤ 0) :
    twistCut b c r s i = c i + s * b i := by
  simp [twistCut_apply, h.not_gt]

@[simp] theorem twistCut_zero_zero :
    twistCut b c 0 0 = c := by
  ext i
  simp [twistCut_apply]

@[simp] theorem twistCut_add (p q : ℤ) :
    twistCut b (twistCut b c r s) p q =
      twistCut b c (r + p) (s + q) := by
  ext i
  simp only [twistCut_apply]
  split <;> ring

/-- An equal twist at the two ends moves every bound by the absolute weight. -/
theorem twistCut_self :
    twistCut b c r r = fun i ↦ c i - r * |b i| := by
  funext i
  rcases lt_or_ge 0 (b i) with h | h
  · rw [twistCut_of_pos _ _ _ _ h, abs_of_pos h, neg_mul, sub_eq_add_neg]
  · rw [twistCut_of_nonpos _ _ _ _ h, abs_of_nonpos h, mul_neg, sub_neg_eq_add]

/-- For fixed orders at the two ends, twisting preserves the order of the
original cuts. -/
theorem monotone_twistCut :
    Monotone fun l ↦ twistCut b l r s :=
  fun _ _ h i ↦ add_le_add_left (h i) _

end TauCeti.AlgebraicGeometry.projectiveLine.PolynomialLattices

noncomputable section

open scoped Pointwise
open CategoryTheory MonoidalCategory LinearMap Module Submodule LaurentPolynomial
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine.PolynomialLattices

section

variable {ι R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {P : ι → ℤ → Submodule R M} {b : ι → ℤ}

variable [Module R[T;T⁻¹] M] [IsScalarTower R R[T;T⁻¹] M]
    (hs : ∀ i n, (T 1 : R[T;T⁻¹]) • P i n = P i (n + b i))
    {L : (ι → ℤ) → PolynomialLattices R M} (hL : IsDiagonal L P b)

include hs hL in
theorem IsDiagonal.image_T_smul_chart (c : ι → ℤ) (r s : ℤ) (j : Fin 2) :
    (fun z : M ↦ (T (if j = 0 then -r else s) : R[T;T⁻¹]) • z) '' ((L c).chart j : Set M) =
      ((L (twistCut b c r s)).chart j : Set M) := by
  have ht i (n : ℤ) (z : M) :
      (T n : R[T;T⁻¹]) • z ∈ P i (c i + n * b i) ↔ z ∈ P i (c i) := by
    simpa only [smul_eq_mul] using T_smul_mem_iff_of_shift (hs i) n (c i) z
  rw [hL, hL,
    ← Set.eq_preimage_iff_image_eq (isUnit_T _).smul_bijective]
  ext z
  by_cases hj : j = 0
  · simp only [hj, ↓reduceIte, Set.mem_ofPred_eq, Set.mem_preimage]
    exact forall_congr' fun i ↦ forall_congr' fun hi ↦ by
      rw [twistCut_of_pos b c r s (i := i) hi, ht]
  · simp only [hj, ↓reduceIte, Set.mem_ofPred_eq, Set.mem_preimage]
    exact forall_congr' fun i ↦ forall_congr' fun hi ↦ by
      rw [twistCut_of_nonpos b c r s (i := i) hi.le, ht]

end

variable {ι : Type*} {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    {P : ι → ℤ → Submodule R M} {b : ι → ℤ}
    [Module R[T;T⁻¹] M] [IsScalarTower R R[T;T⁻¹] M]
    (hs : ∀ i n, (T 1 : R[T;T⁻¹]) • P i n = P i (n + b i))
    {L : (ι → ℤ) → PolynomialLattices R M} (hL : IsDiagonal L P b)
    (c : ι → ℤ) (r s : ℤ)

local notation "E(" l ")" => ObjectProperty.FullSubcategory.obj (bundle (L l))
local notation "𝒪(" n ")" =>
  Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) n
local notation "c'" => twistCut b c r s

/-- Twisting shifts the cut according to the two chart trivializations. -/
def IsDiagonal.twistIso :
    E(c) ⊗ 𝒪(r + s) ≅ E(c') := by
  exact (L c).twistIso (L c') (LinearEquiv.refl _ _) r s
    (by simpa using IsDiagonal.image_T_smul_chart hs hL c r s 0)
    (by simpa using IsDiagonal.image_T_smul_chart hs hL c r s 1)

theorem IsDiagonal.twistIso_def :
    IsDiagonal.twistIso hs hL c r s = (L c).twistIso (L c') (LinearEquiv.refl _ _) r s
      (by simpa using IsDiagonal.image_T_smul_chart hs hL c r s 0)
      (by simpa using IsDiagonal.image_T_smul_chart hs hL c r s 1) := by rfl

/-- Twisted global sections are the intersection at the shifted cut. -/
def IsDiagonal.cohomologyZeroTwistEquiv (hb : ∀ i, b i ≠ 0) :
    Cohomology (E(c) ⊗ 𝒪(r + s)) 0 ≃ₗ[R] intersectionStep P c' := by
  refine cohomologyBaseLinearEquivOfIso R (IsDiagonal.twistIso hs hL c r s) 0 ≪≫ₗ
    (L c').cohomologyZeroEquivKer (fun i ↦ P i (c' i)) (fun i ↦ 0 < b i) ?_ ?_ ≪≫ₗ
      LinearEquiv.ofEq _ _ (by rw [← filtrationDiagonal_def P, ker_filtrationDiagonal])
  · exact hL.forall_mem_iff_mem_chart_zero c'
  · exact hL.forall_mem_iff_mem_chart_one hb c'

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "U" => Proj.basicOpen 𝒜 (coord R 0) ⊓ Proj.basicOpen 𝒜 (coord R 1)
local notation "τ" => IsDiagonal.twistIso hs hL c r s
local notation "untwist" => untwistOnTorus R E(c) r s

theorem IsDiagonal.eq_twistIso_iff :
    ∀ φ : E(c) ⊗ 𝒪(r + s) ≅ E(c'), φ = τ ↔
      ∀ z : Γ(E(c) ⊗ 𝒪(r + s), U),
        (L c').gluedLaurentEquiv (φ.hom.app U z) = (L c).gluedLaurentEquiv ((untwist) z) := by
  intro φ
  rw [IsDiagonal.twistIso, PolynomialLattices.eq_twistIso_iff, LinearMap.ext_iff]
  apply forall_congr'
  intro z
  rw [← (L c').gluedLaurentEquiv.injective.eq_iff, Hom.coe_appₗ, LinearMap.comp_apply,
    gluedLaurentEquiv_gluedTorusMap]
  rfl

@[simp] theorem IsDiagonal.gluedLaurentEquiv_twistIso_hom_app :
    ∀ z : Γ(E(c) ⊗ 𝒪(r + s), U),
      (L c').gluedLaurentEquiv ((τ).hom.app U z) = (L c).gluedLaurentEquiv ((untwist) z) := by
  exact (IsDiagonal.eq_twistIso_iff hs hL c r s _).mp rfl

@[simp] theorem IsDiagonal.gluedLaurentEquiv_untwistOnTorus_twistIso_inv_app :
    ∀ z : Γ(E(c'), U), (L c).gluedLaurentEquiv ((untwist) ((τ).inv.app U z)) =
      (L c').gluedLaurentEquiv z := by
  intro z
  rw [IsDiagonal.twistIso, PolynomialLattices.gluedLaurentEquiv_untwistOnTorus_twistIso_inv_app]
  rfl

@[simp] theorem IsDiagonal.cohomologyZeroTwistEquiv_apply (hb : ∀ i, b i ≠ 0) :
    ∀ z : Cohomology (E(c) ⊗ 𝒪(r + s)) 0,
      (IsDiagonal.cohomologyZeroTwistEquiv hs hL c r s hb z).val =
        (L c).gluedLaurentEquiv ((untwist) ((E(c) ⊗ 𝒪(r + s)).presheaf.map (U).leTop.op
          (cohomologyZeroEquiv _ z))) := by
  intro z
  rw [IsDiagonal.cohomologyZeroTwistEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.coe_ofEq_apply, cohomologyZeroEquivKer_apply, cohomologyBaseLinearEquivOfIso_apply,
    cohomologyMapBaseLinear_apply, cohomologyZeroEquiv_naturality, ← Hom.naturality_apply,
    IsDiagonal.gluedLaurentEquiv_twistIso_hom_app]

@[simp] theorem IsDiagonal.cohomologyZeroTwistEquiv_symm_apply (hb : ∀ i, b i ≠ 0)
    (w : intersectionStep P c') :
    (untwist) ((E(c) ⊗ 𝒪(r + s)).presheaf.map (U).leTop.op (cohomologyZeroEquiv _
      ((IsDiagonal.cohomologyZeroTwistEquiv hs hL c r s hb).symm w))) =
        (L c).gluedLaurentEquiv.symm w.val := by
  rw [LinearEquiv.eq_symm_apply,
    ← IsDiagonal.cohomologyZeroTwistEquiv_apply hs hL c r s hb, LinearEquiv.apply_symm_apply]

include hL hs in
theorem IsDiagonal.nonempty_iso_infinityTwistDown :
    Nonempty (E(twistCut b c 0 1) ⊗ 𝒪(-1) ≅ E(c)) := by
  have e := IsDiagonal.twistIso hs hL (twistCut b c 0 1) 0 (-1)
  simp only [zero_add, twistCut_add, add_neg_cancel, twistCut_zero_zero] at e
  exact ⟨e⟩

namespace IsDiagonal

variable (hb : ∀ i, b i ≠ 0)
    (su : Function.Surjective (LinearMap.pi fun i : {i // 0 < b i} ↦
      (P i (twistCut b c r s i)).mkQ))
    (sv : Function.Surjective (LinearMap.pi fun i : {i // ¬0 < b i} ↦
      (P i (twistCut b c r s i)).mkQ))

local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "ob" =>
  (Submodule.quotEquivOfEq _ _ (congrArg LinearMap.range (filtrationDiagonal_def P c'))) ≪≫ₗ
    PolynomialLattices.cokernelEquivCohomologyOne (L c') (fun i ↦ P i (c' i)) (fun i ↦ 0 < b i)
      (IsDiagonal.forall_mem_iff_mem_chart_zero hL c')
      (IsDiagonal.forall_mem_iff_mem_chart_one hL hb c') su sv

/-- First cohomology of the twist is the obstruction at the same shifted cut. -/
def cokernelFiltrationDiagonalEquivTwist :
    ((∀ i, M ⧸ P i (c' i)) ⧸ range (filtrationDiagonal P c')) ≃ₗ[R]
      Cohomology (E(c) ⊗ 𝒪(r + s)) 1 :=
  (ob) ≪≫ₗ
    (cohomologyBaseLinearEquivOfIso R (τ) 1).symm

theorem cokernelFiltrationDiagonalEquivTwist_def :
    cokernelFiltrationDiagonalEquivTwist hs hL c r s hb su sv =
      (ob) ≪≫ₗ
        (cohomologyBaseLinearEquivOfIso R (τ) 1).symm := by rfl

/-- Transporting a twisted class to the shifted cut recovers the original obstruction. -/
@[simp]
theorem cohomologyMap_twistIso_hom_cokernelFiltrationDiagonalEquivTwist
    (z : (∀ i, M ⧸ P i (c' i)) ⧸ range (filtrationDiagonal P c')) :
    cohomologyMap (τ).hom 1
        (cokernelFiltrationDiagonalEquivTwist hs hL c r s hb su sv z) =
      (ob) z := by
  rw [cokernelFiltrationDiagonalEquivTwist_def, LinearEquiv.trans_apply]
  rw [← coe_cohomologyMapBaseLinear R (projectiveLine R) (τ).hom 1,
    ← cohomologyBaseLinearEquivOfIso_apply, LinearEquiv.apply_symm_apply]

/-- The obstruction of an arbitrary twisted class can be read after transport. -/
@[simp↓] theorem cokernelFiltrationDiagonalEquiv_symm_twistIso_hom
    (z : Cohomology (E(c) ⊗ 𝒪(r + s)) 1) :
    (ob).symm
        (cohomologyMap (τ).hom 1 z) =
      (cokernelFiltrationDiagonalEquivTwist hs hL c r s hb su sv).symm
        z := by
  conv_rhs => rw [cokernelFiltrationDiagonalEquivTwist_def, LinearEquiv.symm_trans_apply,
    LinearEquiv.symm_symm, cohomologyBaseLinearEquivOfIso_apply]
  rw [← coe_cohomologyMapBaseLinear R (projectiveLine R) (τ).hom 1]

attribute [local instance] Scheme.algebraOfOver

theorem cokernelFiltrationDiagonalEquivTwist_mk
    (w z : M) (y : ∀ i, M ⧸ P i (c' i))
    (hw : ∀ i, 0 < b i → (P i (c' i)).mkQ w = y i)
    (hz : ∀ i, b i < 0 → (P i (c' i)).mkQ z = y i) :
    cokernelFiltrationDiagonalEquivTwist hs hL c r s hb su sv
      (Submodule.Quotient.mk y) =
        mayerVietorisBoundaryLinear _ D(0) D(1) (basicOpen_coord_sup_eq_top R)
          ((untwist).symm ((L c).gluedLaurentEquiv.symm (z - w))) := by
  rw [cokernelFiltrationDiagonalEquivTwist_def, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    cokernelEquivCohomologyOne_mk _ _ _ _ _ _ _ w z y hw
      (fun i hi ↦ hz i (lt_of_le_of_ne (not_lt.mp hi) (hb i))),
    LinearEquiv.symm_apply_eq, cohomologyBaseLinearEquivOfIso_apply,
    cohomologyMapBaseLinear_apply, ← cohomologyMapLinear_apply,
    mayerVietorisBoundaryLinear_naturality]
  congr 1
  apply (L c').gluedLaurentEquiv.injective
  rw [gluedLaurentEquiv_twistIso_hom_app,
    LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- On a boundary, untwist the Laurent representative and take its
principal parts on the negative indices. -/
@[simp] theorem cokernelFiltrationDiagonalEquivTwist_symm_boundary
    (z : Γ(E(c) ⊗ 𝒪(r + s), U)) :
    (cokernelFiltrationDiagonalEquivTwist hs hL c r s hb su sv).symm
      (mayerVietorisBoundaryLinear _ D(0) D(1) (basicOpen_coord_sup_eq_top R) z) =
        Submodule.Quotient.mk (fun i ↦
          if b i < 0 then (P i (c' i)).mkQ ((L c).gluedLaurentEquiv ((untwist) z))
          else 0) := by
  rw [cokernelFiltrationDiagonalEquivTwist_def, LinearEquiv.symm_trans_apply,
    LinearEquiv.symm_symm, cohomologyBaseLinearEquivOfIso_apply, cohomologyMapBaseLinear_apply,
    ← cohomologyMapLinear_apply, mayerVietorisBoundaryLinear_naturality,
    LinearEquiv.symm_trans_apply, cokernelEquivCohomologyOne_symm_boundary,
    gluedLaurentEquiv_twistIso_hom_app, toCokernelPi_apply, LinearEquiv.symm_apply_eq,
    Submodule.quotEquivOfEq_mk]
  congr 1
  funext i
  have := hb i
  split_ifs <;> first | rfl | omega

end IsDiagonal

end TauCeti.AlgebraicGeometry.projectiveLine.PolynomialLattices
