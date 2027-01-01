/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Transverse.Cohomology
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialMaps
import QPainleve.Algebra.Polynomial.Laurent.Action
import QPainleve.LinearAlgebra.Dual.Primitive

/-!
# Twisting a transverse bundle by the two ends

In the common Laurent module, the generator at zero is sent to
`T (-r)` and the generator at infinity to `T s`. The bound on a
negative ray therefore decreases by `s` times its absolute weight.
-/

public noncomputable section

open scoped Pointwise
open CategoryTheory MonoidalCategory Function LinearMap Module Submodule LaurentPolynomial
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

theorem transverseTwistCut_add (p q : ℤ) :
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

variable {ι : Type*} [Finite ι] {R M : Type u} [CommRing R]
    [AddCommGroup M] [Module R M] {q : Rˣ}
    {P : ι → ℤ → Submodule R M} {d : ι → ℤ}
    (ha : ∀ i, Antitone (P i)) (hex : ∀ i, ⨆ n, P i n = ⊤)
    (hD : Function.Surjective (filtrationDiagonal P d))
    [Module.Finite R (intersectionStep P d)] [Module.Projective R (intersectionStep P d)]
    (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1))

variable {N : Type*} [AddCommGroup N] [Module.Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {v : ι → N} (he : ∀ i, IsRayEquivariant a (v i) (P i))
    (hu : ∀ i, IsPrimitive (v i))
    (hf : ∀ i, Module.Finite R ((P i 0).Subquotient (P i 1)))
    (hp : ∀ i, Module.Projective R ((P i 0).Subquotient (P i 1)))
    {x : Dual ℤ N} (hx : IsPrimitive x) (hb : ∀ i, x (v i) ≠ 0) (c : ι → ℤ) (r s : ℤ)

local notation "L(" r ")" => transverseLattices ha hex hD hq he hu hf hp hx hb r
local notation "E(" r ")" => ObjectProperty.FullSubcategory.obj
  (transverseBundle ha hex hD hq he hu hf hp hx hb r)
local notation "X" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom a))
  (Orientation.projectionX o h q x)
local notation "act" => Module.compHom M (AlgHom.toRingHom (laurentEval (R := R) X))
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)

local notation "c'" => transverseTwistCut (fun i ↦ x (v i)) c r s
local notation "𝒪(" n ")" => Proj.twistingSheaf 𝒜 n

/-- The two shifted chart images are exactly the charts at the twisted cut,
with no choice of splitting on the projective line. -/
theorem image_T_smul_transverseLattices_chart (j : Fin 2) :
    letI := act
    (fun z : M ↦ (T (if j = 0 then -r else s) : R[T;T⁻¹]) • z) '' ((L(c)).chart j : Set M) =
      ((L(c')).chart j : Set M) := by
  let := act
  obtain ⟨w, hw⟩ := Dual.isPrimitive_iff_exists_apply_eq_one.mp hx
  have hs i n : X • P i n = P i (n + x (v i)) := by
    erw [← o.rayOperatorEquiv_X_eq_map_projectionX h q hw a]
    exact (he i).X_smul a hw n
  have ht i (n : ℤ) (z : M) :
      (T n : R[T;T⁻¹]) • z ∈ P i (c i + n * x (v i)) ↔ z ∈ P i (c i) := by
    simpa only [smul_eq_mul] using! laurentEval_T_mem_iff_of_shift (hs i) n (c i) z
  rw [coe_transverseLattices_chart, coe_transverseLattices_chart,
    ← Set.eq_preimage_iff_image_eq (isUnit_T _).smul_bijective]
  ext z
  by_cases hj : j = 0
  · simp only [hj, ↓reduceIte, Set.mem_ofPred_eq, Set.mem_preimage]
    exact forall_congr' fun i ↦ forall_congr' fun hi ↦ by
      rw [transverseTwistCut_of_pos (fun i ↦ x (v i)) c r s (i := i) hi, ht]
  · simp only [hj, ↓reduceIte, Set.mem_ofPred_eq, Set.mem_preimage]
    exact forall_congr' fun i ↦ forall_congr' fun hi ↦ by
      rw [transverseTwistCut_of_nonpos (fun i ↦ x (v i)) c r s (i := i) hi.le, ht]

/-- Twisting by any two integral orders agrees with recomputing the bundle
at the corresponding cut. The comparison is the identity on the common
Laurent module in the specified trivialization. -/
def transverseTwistIso : E(c) ⊗ 𝒪(r + s) ≅ E(c') := by
  let := act
  exact (L(c)).twistIso L(c') (LinearEquiv.refl _ _) r s
    (by simpa using image_T_smul_transverseLattices_chart ha hex hD hq he hu hf hp hx hb c r s 0)
    (by simpa using image_T_smul_transverseLattices_chart ha hex hD hq he hu hf hp hx hb c r s 1)

local notation "τ" => transverseTwistIso ha hex hD hq he hu hf hp hx hb c r s
local notation "untwist" => untwistOnTorus R E(c) r s

@[simp] theorem gluedLaurentEquiv_transverseTwistIso_hom_app (z : Γ(E(c) ⊗ 𝒪(r + s), U)) :
    letI := act
    (L(c')).gluedLaurentEquiv ((τ).hom.app U z) = (L(c)).gluedLaurentEquiv ((untwist) z) := by
  let := act
  unfold transverseTwistIso
  erw [PolynomialLattices.gluedLaurentEquiv_twistIso_hom_app, LinearEquiv.refl_apply]

@[simp] theorem gluedLaurentEquiv_untwistOnTorus_transverseTwistIso_inv_app (z : Γ(E(c'), U)) :
    letI := act
    (L(c)).gluedLaurentEquiv ((untwist) ((τ).inv.app U z)) = (L(c')).gluedLaurentEquiv z := by
  let := act
  rw [← gluedLaurentEquiv_transverseTwistIso_hom_app, Iso.modules_inv_hom_id_app_apply]

/-- Global sections of the twist are the intersection at the shifted cut. -/
def cohomologyZeroTwistEquivIntersectionStep :
    Cohomology (E(c) ⊗ 𝒪(r + s)) 0 ≃ₗ[R] intersectionStep P c' :=
  cohomologyBaseLinearEquivOfIso R (τ) 0 ≪≫ₗ
    cohomologyZeroEquivIntersectionStep ha hex hD hq he hu hf hp hx hb c'

@[simp] theorem cohomologyZeroTwistEquivIntersectionStep_apply
    (z : Cohomology (E(c) ⊗ 𝒪(r + s)) 0) :
    letI := act
    (cohomologyZeroTwistEquivIntersectionStep ha hex hD hq he hu hf hp hx hb c r s z).val =
      (L(c)).gluedLaurentEquiv ((untwist) ((E(c) ⊗ 𝒪(r + s)).presheaf.map (U).leTop.op
        (cohomologyZeroEquiv _ z))) := by
  let := act
  rw [cohomologyZeroTwistEquivIntersectionStep, LinearEquiv.trans_apply,
    cohomologyZeroEquivIntersectionStep_apply, cohomologyBaseLinearEquivOfIso_apply,
    cohomologyMapBaseLinear_apply, cohomologyZeroEquiv_naturality, ← Hom.naturality_apply,
    gluedLaurentEquiv_transverseTwistIso_hom_app]

/-- First cohomology of the twist is the obstruction at the same shifted cut. -/
def cokernelFiltrationDiagonalEquivCohomologyOneTwist :
    ((∀ i, M ⧸ P i (c' i)) ⧸ range (filtrationDiagonal P c')) ≃ₗ[R]
      Cohomology (E(c) ⊗ 𝒪(r + s)) 1 :=
  cokernelFiltrationDiagonalEquiv ha hex hD hq he hu hf hp hx hb c' ≪≫ₗ
    (cohomologyBaseLinearEquivOfIso R (τ) 1).symm

attribute [local instance] Scheme.algebraOfOver

/-- On a boundary, untwist the Laurent representative and take its
principal parts on the negative rays. -/
@[simp] theorem cokernelFiltrationDiagonalEquivCohomologyOneTwist_symm_boundary
    (z : Γ(E(c) ⊗ 𝒪(r + s), U)) :
    letI := act
    (cokernelFiltrationDiagonalEquivCohomologyOneTwist ha hex hD hq he hu hf hp hx hb c r s).symm
      (mayerVietorisBoundaryLinear _ D(0) D(1) (basicOpen_coord_sup_eq_top R) z) =
        Submodule.Quotient.mk (fun i ↦
          if x (v i) < 0 then (P i (c' i)).mkQ ((L(c)).gluedLaurentEquiv ((untwist) z))
          else 0) := by
  let := act
  rw [cokernelFiltrationDiagonalEquivCohomologyOneTwist, LinearEquiv.symm_trans_apply,
    LinearEquiv.symm_symm, cohomologyBaseLinearEquivOfIso_apply, cohomologyMapBaseLinear_apply,
    ← cohomologyMapLinear_apply, mayerVietorisBoundaryLinear_naturality,
    cokernelFiltrationDiagonalEquiv_symm_boundary, gluedLaurentEquiv_transverseTwistIso_hom_app]

local notation "vCut" => transverseTwistCut (fun i ↦ x (v i)) c 0 1

/-- For the connection bundle obtained by moving the infinity bounds by one
period, twisting back down recovers the original transverse bundle. -/
theorem nonempty_iso_transverseInfinityTwistDown : Nonempty (E(vCut) ⊗ 𝒪(-1) ≅ E(c)) := by
  have e := transverseTwistIso ha hex hD hq he hu hf hp hx hb vCut 0 (-1)
  rw [zero_add, transverseTwistCut_add, zero_add, add_neg_cancel, transverseTwistCut_zero_zero] at e
  exact ⟨e⟩

end QPainleve.IntegralTorus
