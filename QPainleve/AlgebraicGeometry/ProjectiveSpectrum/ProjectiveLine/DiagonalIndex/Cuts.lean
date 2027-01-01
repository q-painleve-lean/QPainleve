/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.DiagonalGluing
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.Maps
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.DiagonalIndex.Polynomial
import QPainleve.Algebra.Polynomial.Laurent.Action
import TauCeti.Algebra.Algebra.Tower

/-! # Cut transitions and twists for diagonal polynomial lattices -/

public noncomputable section

open scoped Pointwise
open CategoryTheory MonoidalCategory LinearMap Module Submodule LaurentPolynomial
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine

universe u

namespace QPainleve.IntegralTorus

section

variable {ι : Type*} (b c : ι → ℤ) (r s : ℤ)

/-- Change of cut for the divisor `r[0] + s[∞]` with signed ray weights `b`. -/
def transverseTwistCut (i : ι) : ℤ :=
  c i + (if 0 < b i then -r else s) * b i

@[simp] theorem transverseTwistCut_of_pos {i : ι} (h : 0 < b i) :
    transverseTwistCut b c r s i = c i + -r * b i := by
  simp [transverseTwistCut, h]

@[simp] theorem transverseTwistCut_of_nonpos {i : ι} (h : b i ≤ 0) :
    transverseTwistCut b c r s i = c i + s * b i := by
  simp [transverseTwistCut, h.not_gt]

@[simp] theorem transverseTwistCut_zero_zero :
    transverseTwistCut b c 0 0 = c := by
  ext i
  simp [transverseTwistCut]

@[simp] theorem transverseTwistCut_add (p q : ℤ) :
    transverseTwistCut b (transverseTwistCut b c r s) p q =
      transverseTwistCut b c (r + p) (s + q) := by
  ext i
  simp only [transverseTwistCut]
  split <;> ring

/-- An equal twist at the two ends moves every bound by the absolute weight. -/
theorem transverseTwistCut_self :
    transverseTwistCut b c r r = fun i ↦ c i - r * |b i| := by
  funext i
  rcases lt_or_ge 0 (b i) with h | h
  · rw [transverseTwistCut_of_pos _ _ _ _ h, abs_of_pos h, neg_mul, sub_eq_add_neg]
  · rw [transverseTwistCut_of_nonpos _ _ _ _ h, abs_of_nonpos h, mul_neg, sub_neg_eq_add]

/-- For fixed orders at the two ends, twisting preserves the order of the
original cuts. -/
theorem monotone_transverseTwistCut :
    Monotone fun l ↦ transverseTwistCut b l r s :=
  fun _ _ h i ↦ add_le_add_left (h i) _

end

end QPainleve.IntegralTorus

open QPainleve QPainleve.IntegralTorus

namespace TauCeti.AlgebraicGeometry.projectiveLine.PolynomialLattices

section

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {P : ι → ℤ → Submodule R M} {b : ι → ℤ}

section

variable [Module R[T;T⁻¹] M] (L : (ι → ℤ) → PolynomialLattices R M)

/-- A family whose two charts impose the positive and negative rows at each cut. -/
abbrev IsDiagonal (P : ι → ℤ → Submodule R M) (b : ι → ℤ) : Prop :=
  ∀ c j, ((L c).chart j : Set M) =
    if j = 0 then {s | ∀ i, 0 < b i → s ∈ P i (c i)}
    else {s | ∀ i, b i < 0 → s ∈ P i (c i)}

variable {L} (hL : IsDiagonal L P b)

include hL in
theorem IsDiagonal.chart_le {c l : ι → ℤ} (h : ∀ i, P i (c i) ≤ P i (l i)) (j : Fin 2) :
    letI := chartPolynomialModule R M j
    (L c).chart j ≤ (L l).chart j := by
  let := chartPolynomialModule R M j
  rw [← SetLike.coe_subset_coe, hL, hL]
  split <;> exact fun _ hy i hi ↦ h i (hy i hi)

end

theorem isDiagonal_ofDiagonal [Finite ι] {d : ι → ℤ}
    (ha : ∀ i, Antitone (P i)) (hex : ∀ i, ⨆ n, P i n = ⊤)
    (hD : Function.Surjective (filtrationDiagonal P d))
    [Module.Finite R (intersectionStep P d)] [Projective R (intersectionStep P d)]
    (hb : ∀ i, b i ≠ 0) (X : (Module.End R M)ˣ)
    (hs : ∀ i n, X • P i n = P i (n + b i))
    (hf : ∀ i j, d i - |b i| ≤ j → j < d i →
      Module.Finite R ((P i j).Subquotient (P i (j + 1))))
    (hp : ∀ i j, d i - |b i| ≤ j → j < d i →
      Projective R ((P i j).Subquotient (P i (j + 1))))
    (hproj : letI := Module.compHom M (laurentEval (R := R) X).toRingHom
             Projective R[T;T⁻¹] M) :
    letI := Module.compHom M (laurentEval (R := R) X).toRingHom
    IsDiagonal (ofDiagonal ha hex hD hb X hs hf hp hproj) P b := by
  let := Module.compHom M (laurentEval (R := R) X).toRingHom
  intro c j
  ext s
  by_cases hj : j = 0 <;> simp [hj]

variable {X : (Module.End R M)ˣ} (hs : ∀ i n, X • P i n = P i (n + b i))
local notation "act" => Module.compHom M (AlgHom.toRingHom (laurentEval (R := R) X))
variable {L : letI := Module.compHom M (laurentEval (R := R) X).toRingHom;
      (ι → ℤ) → PolynomialLattices R M}
    (hL : letI := Module.compHom M (laurentEval (R := R) X).toRingHom; IsDiagonal L P b)

include hs hL in
theorem IsDiagonal.image_T_smul_chart (c : ι → ℤ) (r s : ℤ) (j : Fin 2) :
    letI := act
    (fun z : M ↦ (T (if j = 0 then -r else s) : R[T;T⁻¹]) • z) '' ((L c).chart j : Set M) =
      ((L (transverseTwistCut b c r s)).chart j : Set M) := by
  let := act
  have ht i (n : ℤ) (z : M) :
      (T n : R[T;T⁻¹]) • z ∈ P i (c i + n * b i) ↔ z ∈ P i (c i) := by
    simpa only [smul_eq_mul] using! laurentEval_T_mem_iff_of_shift (hs i) n (c i) z
  rw [hL, hL,
    ← Set.eq_preimage_iff_image_eq (isUnit_T _).smul_bijective]
  ext z
  by_cases hj : j = 0
  · simp only [hj, ↓reduceIte, Set.mem_ofPred_eq, Set.mem_preimage]
    exact forall_congr' fun i ↦ forall_congr' fun hi ↦ by
      rw [transverseTwistCut_of_pos b c r s (i := i) hi, ht]
  · simp only [hj, ↓reduceIte, Set.mem_ofPred_eq, Set.mem_preimage]
    exact forall_congr' fun i ↦ forall_congr' fun hi ↦ by
      rw [transverseTwistCut_of_nonpos b c r s (i := i) hi.le, ht]

end

variable {ι : Type*} {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    {P : ι → ℤ → Submodule R M} {b : ι → ℤ}
    {X : (Module.End R M)ˣ} (hs : ∀ i n, X • P i n = P i (n + b i))
    {L : letI := Module.compHom M (laurentEval (R := R) X).toRingHom;
      (ι → ℤ) → PolynomialLattices R M}
    (hL : letI := Module.compHom M (laurentEval (R := R) X).toRingHom; IsDiagonal L P b)
    (c : ι → ℤ) (r s : ℤ)

local notation "act" => Module.compHom M (AlgHom.toRingHom (laurentEval (R := R) X))
local notation "E(" l ")" => ObjectProperty.FullSubcategory.obj (bundle (L l))
local notation "𝒪(" n ")" =>
  Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) n
local notation "c'" => transverseTwistCut b c r s

/-- Twisting shifts the cut according to the two chart trivializations. -/
def IsDiagonal.twistIso :
    letI := act
    E(c) ⊗ 𝒪(r + s) ≅ E(c') := by
  let := act
  exact (L c).twistIso (L c') (LinearEquiv.refl _ _) r s
    (by simpa using IsDiagonal.image_T_smul_chart hs hL c r s 0)
    (by simpa using IsDiagonal.image_T_smul_chart hs hL c r s 1)

/-- Twisted global sections are the intersection at the shifted cut. -/
def IsDiagonal.cohomologyZeroTwistEquiv (hb : ∀ i, b i ≠ 0) :
    letI := act
    Cohomology (E(c) ⊗ 𝒪(r + s)) 0 ≃ₗ[R] intersectionStep P c' := by
  let := act
  have := AlgHom.isScalarTower_compHom (laurentEval (R := R) X) (M := M)
  refine cohomologyBaseLinearEquivOfIso R (IsDiagonal.twistIso hs hL c r s) 0 ≪≫ₗ
    (L c').cohomologyZeroEquivKer (fun i ↦ P i (c' i)) (fun i ↦ 0 < b i) ?_ ?_ ≪≫ₗ
      LinearEquiv.ofEq _ _ (by rw [← filtrationDiagonal_def P, ker_filtrationDiagonal])
  · intro y
    rw [← SetLike.mem_coe (p := (L c').chart 0), hL, ite_eq_left rfl]
    rfl
  · intro y
    rw [← SetLike.mem_coe (p := (L c').chart 1), hL, ite_eq_right (by decide)]
    exact forall_congr' fun i ↦ by rw [not_lt, le_iff_lt_or_eq, or_iff_left (hb i)]

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "U" => Proj.basicOpen 𝒜 (coord R 0) ⊓ Proj.basicOpen 𝒜 (coord R 1)
local notation "τ" => IsDiagonal.twistIso hs hL c r s
local notation "untwist" => untwistOnTorus R E(c) r s

theorem IsDiagonal.eq_twistIso_iff :
    letI := act
    ∀ φ : E(c) ⊗ 𝒪(r + s) ≅ E(c'), φ = τ ↔
      ∀ z : Γ(E(c) ⊗ 𝒪(r + s), U),
        (L c').gluedLaurentEquiv (φ.hom.app U z) = (L c).gluedLaurentEquiv ((untwist) z) := by
  let := act
  intro φ
  rw [IsDiagonal.twistIso, PolynomialLattices.eq_twistIso_iff, LinearMap.ext_iff]
  apply forall_congr'
  intro z
  rw [← (L c').gluedLaurentEquiv.injective.eq_iff, Hom.coe_appₗ, LinearMap.comp_apply,
    gluedLaurentEquiv_gluedTorusMap]
  rfl

@[simp] theorem IsDiagonal.gluedLaurentEquiv_twistIso_hom_app :
    letI := act
    ∀ z : Γ(E(c) ⊗ 𝒪(r + s), U),
      (L c').gluedLaurentEquiv ((τ).hom.app U z) = (L c).gluedLaurentEquiv ((untwist) z) := by
  let := act
  exact (IsDiagonal.eq_twistIso_iff hs hL c r s _).mp rfl

@[simp] theorem IsDiagonal.gluedLaurentEquiv_untwistOnTorus_twistIso_inv_app :
    letI := act
    ∀ z : Γ(E(c'), U), (L c).gluedLaurentEquiv ((untwist) ((τ).inv.app U z)) =
      (L c').gluedLaurentEquiv z := by
  let := act
  intro z
  rw [← IsDiagonal.gluedLaurentEquiv_twistIso_hom_app hs hL c r s,
    Iso.modules_inv_hom_id_app_apply]

@[simp] theorem IsDiagonal.cohomologyZeroTwistEquiv_apply (hb : ∀ i, b i ≠ 0) :
    letI := act
    ∀ z : Cohomology (E(c) ⊗ 𝒪(r + s)) 0,
      (IsDiagonal.cohomologyZeroTwistEquiv hs hL c r s hb z).val =
        (L c).gluedLaurentEquiv ((untwist) ((E(c) ⊗ 𝒪(r + s)).presheaf.map (U).leTop.op
          (cohomologyZeroEquiv _ z))) := by
  let := act
  have := AlgHom.isScalarTower_compHom (laurentEval (R := R) X) (M := M)
  intro z
  rw [IsDiagonal.cohomologyZeroTwistEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.coe_ofEq_apply, cohomologyZeroEquivKer_apply, cohomologyBaseLinearEquivOfIso_apply,
    cohomologyMapBaseLinear_apply, cohomologyZeroEquiv_naturality, ← Hom.naturality_apply,
    IsDiagonal.gluedLaurentEquiv_twistIso_hom_app]

@[simp] theorem IsDiagonal.cohomologyZeroTwistEquiv_symm_apply (hb : ∀ i, b i ≠ 0)
    (w : intersectionStep P c') :
    letI := act
    (untwist) ((E(c) ⊗ 𝒪(r + s)).presheaf.map (U).leTop.op (cohomologyZeroEquiv _
      ((IsDiagonal.cohomologyZeroTwistEquiv hs hL c r s hb).symm w))) =
        (L c).gluedLaurentEquiv.symm w.val := by
  let := act
  rw [LinearEquiv.eq_symm_apply,
    ← IsDiagonal.cohomologyZeroTwistEquiv_apply hs hL c r s hb, LinearEquiv.apply_symm_apply]

include hL hs in
theorem IsDiagonal.nonempty_iso_infinityTwistDown :
    letI := act
    Nonempty (E(transverseTwistCut b c 0 1) ⊗ 𝒪(-1) ≅ E(c)) := by
  let := act
  have e := IsDiagonal.twistIso hs hL (transverseTwistCut b c 0 1) 0 (-1)
  simp only [zero_add, transverseTwistCut_add, add_neg_cancel, transverseTwistCut_zero_zero] at e
  exact ⟨e⟩

end TauCeti.AlgebraicGeometry.projectiveLine.PolynomialLattices
