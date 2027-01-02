/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Transverse.Pullback
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.Tower
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Scalar towers for transverse bundles

Over a tower of coefficient rings we compare the reconstructed bundles on single
tensor products. The comparison acts by changing the coefficient of a pure
tensor. It is compatible with the original pullback isomorphism, identity maps,
successive extensions and inclusions between cuts.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open Module Submodule LaurentPolynomial TauCeti TensorProduct
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine

universe u

namespace QPainleve.IntegralTorus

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
    {x : Dual ℤ N} (hx : IsPrimitive x) (hb : ∀ i, x (v i) ≠ 0)
    (S : Type u) [CommRing S] [Algebra R S]
    (A : Type u) [CommRing A] [Algebra R A] [Algebra S A] [IsScalarTower R S A]

attribute [local instance] Submodule.extendedGroup

local notation "q(" B ")" => Units.map (algebraMap R B : R →* B) q
local notation "X(" B ")" => Units.map
  (RingHom.toMonoidHom (AlgHom.toRingHom (baseChangeAction a B)))
  (Orientation.projectionX o h q(B) x)
local notation "act(" B ")" =>
  Module.compHom (B ⊗[R] M) (AlgHom.toRingHom (laurentEval (R := B) X(B)))
local notation "tower(" B ")" =>
  AlgHom.isScalarTower_compHom (laurentEval (R := B) X(B)) (M := B ⊗[R] M)
local notation "K(" B "," c ")" => tensorTransverseLattices ha hex hD hq he hu hf hp hx hb B c
local notation "bc(" B "," C ")" =>
  isBaseChange_tensorProduct_map (R := R) (S := B) (M := B) (N := C) (P := M) C
    (IsBaseChange.linearMap B C)
local notation "ht(" src "," dst ")" =>
  rTensor_T_one_smul_projectionX (A := dst) (B := src) a src x (Algebra.linearMap src dst)

variable (c : ι → ℤ)

/-- Extending the rebuilt chart lattices again recovers the lattices for the composite
extension, realized on a single tensor product. -/
theorem baseChange_tensorTransverseLattices :
    letI := act(S)
    letI := tower(S)
    letI := act(A)
    letI := tower(A)
    (K(S,c)).baseChange (N := A ⊗[R] M) A bc(S,A) ht(S,A) = K(A,c) := by
  let X₀ := Units.map a.toMonoidHom (Orientation.projectionX o h q x)
  let := Module.compHom M (laurentEval (R := R) X₀).toRingHom
  have := AlgHom.isScalarTower_compHom (laurentEval (R := R) X₀) (M := M)
  let := act(S)
  have := tower(S)
  let := act(A)
  have := tower(A)
  rw [← baseChange_transverseLattices, ← baseChange_transverseLattices]
  apply PolynomialLattices.baseChange_trans
  intro m
  simp only [TensorProduct.mk_apply, AlgebraTensorModule.map_tmul, LinearMap.id_apply,
    Algebra.linearMap_apply, map_one]

local notation "W(" B "," k ")" =>
  ObjectProperty.FullSubcategory.obj (PolynomialLattices.bundle K(B,k))
local notation "π(" B "," C ")" => baseChangeProjection B C
local notation "D(" B "," j ")" =>
  Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule B (Fin 2 → B)) (coord B j)
local notation "U(" B ")" => D(B,0) ⊓ D(B,1)

attribute [local instance] Scheme.algebraOfOver

open scoped TorusAtZero

local notation "chartEq" => fun j ↦ Eq.trans
  (Eq.symm (PolynomialLattices.coe_baseChange_chart A K(S,c) bc(S,A) ht(S,A) j))
  (congrArg (fun J : PolynomialLattices A (A ⊗[R] M) ↦ (J.chart j : Set (A ⊗[R] M)))
    (baseChange_tensorTransverseLattices ha hex hD hq he hu hf hp hx hb S A c))

/-- Comparison from the pullback of a reconstruction over the intermediate ring to
the reconstruction over the final ring, both taken from the original filtration. -/
def tensorTransversePullbackIso :
    letI := act(S)
    letI := act(A)
    (pullback π(S,A)).obj W(S,c) ≅ W(A,c) := by
  let := act(S)
  have := tower(S)
  let := act(A)
  have := tower(A)
  exact (K(S,c)).pullbackIso (N := A ⊗[R] M) A bc(S,A) ht(S,A) K(A,c) chartEq

local notation "e(" B "," C "," r ")" =>
  tensorTransversePullbackIso ha hex hD hq he hu hf hp hx hb B C r
local notation "j(" B "," C ")" =>
  AlgebraTensorModule.rTensor R M (Algebra.linearMap B C)

theorem tensorTransversePullbackIso_def :
    letI := act(S)
    letI := tower(S)
    letI := act(A)
    letI := tower(A)
    e(S,A,c) = (K(S,c)).pullbackIso (N := A ⊗[R] M) A bc(S,A) ht(S,A) K(A,c) chartEq := by
  rfl

/-- On arbitrary sections the comparison reads off their Laurent coordinates
in the single tensor product over the original ring. -/
@[simp] theorem gluedLaurentEquiv_tensorTransversePullbackIso_hom_app :
    letI := act(S)
    letI := tower(S)
    letI := act(A)
    letI := tower(A)
    ∀ y : Γ((pullback π(S,A)).obj W(S,c), U(A)),
      (K(A,c)).gluedLaurentEquiv ((e(S,A,c)).hom.app U(A) y) =
        (K(S,c)).pullbackLaurentEquiv A bc(S,A) ht(S,A) y := by
  let := act(S)
  have := tower(S)
  let := act(A)
  have := tower(A)
  intro y
  rw [tensorTransversePullbackIso_def]
  erw [PolynomialLattices.gluedLaurentEquiv_pullbackIso_hom_app]

/-- The inverse comparison preserves Laurent coordinates on all torus sections. -/
@[simp↓] theorem pullbackLaurentEquiv_tensorTransversePullbackIso_inv_app :
    letI := act(S)
    letI := tower(S)
    letI := act(A)
    letI := tower(A)
    ∀ y : Γ(W(A,c), U(A)),
      (K(S,c)).pullbackLaurentEquiv A bc(S,A) ht(S,A) ((e(S,A,c)).inv.app U(A) y) =
        (K(A,c)).gluedLaurentEquiv y := by
  let := act(S)
  have := tower(S)
  let := act(A)
  have := tower(A)
  intro y
  rw [tensorTransversePullbackIso_def]
  erw [PolynomialLattices.pullbackLaurentEquiv_pullbackIso_inv_app]

/-- The transition acts on the Laurent module by changing the coefficient factor. -/
@[simp↓] theorem tensorTransversePullbackIso_hom_app_pullbackLaurent (z : S ⊗[R] M) :
    letI := act(S)
    letI := tower(S)
    letI := act(A)
    (e(S,A,c)).hom.app U(A) ((K(S,c)).pullbackLaurent A z) =
      (K(A,c)).gluedLaurentEquiv.symm (j(S,A) z) := by
  let := act(S)
  have := tower(S)
  let := act(A)
  have := tower(A)
  rw [tensorTransversePullbackIso_def]
  exact PolynomialLattices.pullbackIso_hom_app_pullbackLaurent ..

/-- The inverse transition takes extended coordinates back to their pullback sections. -/
@[simp↓] theorem tensorTransversePullbackIso_inv_app_gluedLaurentEquiv_symm (z : S ⊗[R] M) :
    letI := act(S)
    letI := tower(S)
    letI := act(A)
    (e(S,A,c)).inv.app U(A) ((K(A,c)).gluedLaurentEquiv.symm (j(S,A) z)) =
      (K(S,c)).pullbackLaurent A z := by
  let := act(S)
  have := tower(S)
  let := act(A)
  have := tower(A)
  rw [tensorTransversePullbackIso_def]
  exact PolynomialLattices.pullbackIso_inv_app_gluedLaurentEquiv_symm ..

/-- Along the identity on the intermediate ring, the rebuilt bundle has the canonical
identification with its own pullback. -/
theorem tensorTransversePullbackIso_hom_self :
    letI := act(S)
    (e(S,S,c)).hom = (pullbackCongr (baseChangeProjection_self S)).hom.app W(S,c) ≫
      (pullbackId (projectiveLine S)).hom.app W(S,c) := by
  let := act(S)
  have := tower(S)
  rw [tensorTransversePullbackIso_def]
  erw [PolynomialLattices.pullbackIso_hom_eq_pullbackId_iff]
  simp only [Algebra.linearMap_self, AlgebraTensorModule.map_id, LinearMap.id_apply,
    forall_const]

local notation "E" => ObjectProperty.FullSubcategory.obj
  (transverseBundle ha hex hD hq he hu hf hp hx hb c)
local notation "u(" B ")" => transversePullbackIso ha hex hD hq he hu hf hp hx hb B c

/-- Two steps from the original filtration give the same comparison as extending
directly to the final ring. -/
@[reassoc] theorem pullback_map_transversePullbackIso_hom_comp :
    letI := act(S)
    letI := act(A)
    (pullback π(S,A)).map (u(S)).hom ≫ (e(S,A,c)).hom =
      (pullbackCompIsoOfEq (baseChangeProjection_comp_baseChangeProjection R S A)).hom.app E ≫
        (u(A)).hom := by
  let X₀ := Units.map a.toMonoidHom (Orientation.projectionX o h q x)
  let := Module.compHom M (laurentEval (R := R) X₀).toRingHom
  have := AlgHom.isScalarTower_compHom (laurentEval (R := R) X₀) (M := M)
  let := act(S)
  have := tower(S)
  let := act(A)
  have := tower(A)
  rw [tensorTransversePullbackIso_def]
  rw [transversePullbackIso_def, transversePullbackIso_def]
  erw [PolynomialLattices.pullback_map_pullbackIso_hom_comp_eq_iff]
  intro m
  change j(S,A) ((1 : S) ⊗ₜ[R] m) = (1 : A) ⊗ₜ[R] m
  rw [AlgebraTensorModule.rTensor_tmul, Algebra.linearMap_apply, map_one]

/-- The transitions satisfy the cocycle equation on the reconstructed bundles themselves.
No choice of identification between iterated tensor products occurs in this equation. -/
@[reassoc] theorem pullback_map_tensorTransversePullbackIso_hom_comp
    (B : Type u) [CommRing B] [Algebra R B] [Algebra S B] [Algebra A B]
    [IsScalarTower R S B] [IsScalarTower R A B] [IsScalarTower S A B] :
    letI := act(S)
    letI := act(A)
    letI := act(B)
    (pullback π(A,B)).map (e(S,A,c)).hom ≫ (e(A,B,c)).hom =
      (pullbackCompIsoOfEq (baseChangeProjection_comp_baseChangeProjection S A B)).hom.app
        W(S,c) ≫ (e(S,B,c)).hom := by
  let := act(S)
  have := tower(S)
  let := act(A)
  have := tower(A)
  let := act(B)
  have := tower(B)
  rw [tensorTransversePullbackIso_def, tensorTransversePullbackIso_def,
    tensorTransversePullbackIso_def]
  erw [PolynomialLattices.pullback_map_pullbackIso_hom_comp_eq_iff]
  intro z
  change j(A,B) (j(S,A) z) = j(S,B) z
  simp only [AlgebraTensorModule.rTensor_linearMap_apply, ← LinearMap.rTensor_comp_apply]
  apply congrArg (fun F : S →ₗ[R] B ↦ F.rTensor M z)
  exact congrArg (LinearMap.restrictScalars R)
    (IsScalarTower.linearMap_eq_restrictScalars_comp S A B).symm

variable {c} {l : ι → ℤ} (hl : l ≤ c)

local notation "diag(" B ")" => isDiagonal_tensorTransverseLattices ha hex hD hq he hu hf hp hx hb B
local notation "inc(" B ")" =>
  PolynomialLattices.glueMap K(B,c) K(B,l) LinearMap.id fun j _ hy ↦
    PolynomialLattices.IsDiagonal.chart_le diag(B) (c := c) (l := l)
      (fun i ↦ baseChange_mono B (ha i (hl i))) j hy

/-- Pullback of a cut inclusion commutes with the transition over the intermediate ring. -/
@[reassoc] theorem tensorTransversePullbackIso_hom_naturality :
    letI := act(S)
    letI := act(A)
    (pullback π(S,A)).map inc(S) ≫ (e(S,A,l)).hom =
      (e(S,A,c)).hom ≫ inc(A) := by
  let := act(S)
  have := tower(S)
  let := act(A)
  have := tower(A)
  rw [tensorTransversePullbackIso_def, tensorTransversePullbackIso_def]
  apply PolynomialLattices.pullbackIso_hom_naturality
  intro z
  erw [PolynomialLattices.gluedLaurentEquiv_glueMap_app,
    PolynomialLattices.gluedLaurentEquiv_glueMap_app]
  simp only [LinearMap.id_apply, LinearEquiv.apply_symm_apply]

/-- The inverse transition takes a cut inclusion back to the pulled-back inclusion. -/
@[reassoc] theorem tensorTransversePullbackIso_inv_naturality :
    letI := act(S)
    letI := act(A)
    (e(S,A,c)).inv ≫ (pullback π(S,A)).map inc(S) =
      inc(A) ≫ (e(S,A,l)).inv := by
  let := act(S)
  let := act(A)
  exact (CommSq.horiz_inv (f := e(S,A,c)) (i := e(S,A,l))
    ⟨(tensorTransversePullbackIso_hom_naturality ha hex hD hq he hu hf hp hx hb S A hl).symm⟩).w

end QPainleve.IntegralTorus
