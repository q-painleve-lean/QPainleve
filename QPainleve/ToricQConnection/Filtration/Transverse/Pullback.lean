/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Transverse.Inclusion
public import QPainleve.Algebra.QuantumTorus.Projection.Variable
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.DiagonalGluing.BaseChange
import QPainleve.Algebra.QuantumTorus.Ray.BaseChange
import QPainleve.Algebra.QuantumTorus.Ray.Diagonal.BaseChange
import QPainleve.Algebra.Ring.Units
import QPainleve.LinearAlgebra.Dual.Primitive

/-! # Recomputing the transverse lattices after a coefficient extension -/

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

local notation "L(" r ")" => transverseLattices ha hex hD hq he hu hf hp hx hb r
local notation "E(" r ")" => ObjectProperty.FullSubcategory.obj
  (transverseBundle ha hex hD hq he hu hf hp hx hb r)
local notation "X" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom a))
  (Orientation.projectionX o h q x)
local notation "act" => Module.compHom M (AlgHom.toRingHom (laurentEval (R := R) X))

attribute [local instance] Submodule.extendedGroup

local notation "qS" => Units.map (algebraMap R S : R →* S) q
local notation "aS" => baseChangeAction a S
local notation "Mₛ" => S ⊗[R] M
local notation "XS" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom aS))
  (Orientation.projectionX o h qS x)
local notation "actS" => Module.compHom Mₛ (AlgHom.toRingHom (laurentEval (R := S) XS))
local notation "Q" => fun i n ↦ Submodule.baseChange S (P i n)

/-- Rebuild the transverse lattices on the tensor product using the extended
quantum torus action and the image of each step. The original reference
cut works without any further hypothesis on the coefficient ring. -/
def tensorTransverseLattices (c : ι → ℤ) :
    letI := actS
    PolynomialLattices S Mₛ := by
  have H := surjective_finite_projective_filtrationDiagonal_baseChange
    ha hex he (fun i ↦ isPrimitive_def.mp (hu i)) S (fun i ↦ inferInstance) hD
  have := H.2.1
  have := H.2.2
  have hg (i : ι) := (he i).finite_projective_grade_baseChange S
    (ha i) (hex i) (isPrimitive_def.mp (hu i)) 0
  exact transverseLattices (P := Q) (fun i _ _ hle ↦ baseChange_mono S (ha i hle))
    (fun i ↦ by rw [← baseChange_iSup, hex i, baseChange_top]) H.1
    (q := qS) (fun n hn ↦ Units.isUnit_pow_sub_one_map n (hq n hn) (algebraMap R S))
    (fun i ↦ (he i).baseChange a S) hu (fun i ↦ (hg i).1) (fun i ↦ (hg i).2) hx hb c

local notation "K" => tensorTransverseLattices ha hex hD hq he hu hf hp hx hb S
local notation "tower" => AlgHom.isScalarTower_compHom (laurentEval (R := R) X) (M := M)
local notation "towerS" => AlgHom.isScalarTower_compHom (laurentEval (R := S) XS) (M := Mₛ)
local notation "bc" => TensorProduct.isBaseChange R M S
local notation "ht" => one_tmul_T_one_smul_projectionX a S x

/-- On the two charts the rebuilt lattices impose exactly the extended
positive and negative bounds. -/
@[simp] theorem isDiagonal_tensorTransverseLattices :
    letI := actS
    PolynomialLattices.IsDiagonal K Q (fun i ↦ x (v i)) := by
  let := actS
  intro c j
  unfold tensorTransverseLattices
  erw [coe_transverseLattices_chart]

/-- Gluing from the extended steps gives the scalar extension of the
original polynomial lattices, at every cut. -/
theorem baseChange_transverseLattices (c : ι → ℤ) :
    letI := act
    letI := tower
    letI := actS
    letI := towerS
    (L(c)).baseChange S bc ht = K c := by
  let := act
  have := tower
  let := actS
  have := towerS
  have hL : PolynomialLattices.IsDiagonal
      (transverseLattices ha hex hD hq he hu hf hp hx hb) P (fun i ↦ x (v i)) :=
    coe_transverseLattices_chart ha hex hD hq he hu hf hp hx hb
  have hK := isDiagonal_tensorTransverseLattices ha hex hD hq he hu hf hp hx hb S
  have hs (r : ι → ℤ) (j : Fin 2) : Function.Surjective (LinearMap.pi fun i :
      {i // if j = 0 then 0 < x (v i) else x (v i) < 0} ↦ (P i.val (r i.val)).mkQ) := by
    refine surjective_pi_mkQ_of_positive_character hD Subtype.val_injective
      (fun i ↦ he i.val) (fun i ↦ ha i.val) (if j = 0 then x else -x) ?_ _
    intro i
    have hi := i.property
    by_cases hj : j = 0
    · simpa only [hj, ↓reduceIte] using hi
    · simpa only [hj, ↓reduceIte, LinearMap.neg_apply, neg_pos] using hi
  refine congrFun ((hL.baseChange_eq_iff hK bc ht (fun r j ↦ ?_)
    (fun i _ ↦ (ha i).directed_le) (fun i _ ↦ hex i)).mpr ?_) c
  · rw [LinearMap.range_eq_top.mpr (hs r j)]
    exact LinearMap.lTensor_injective_of_exact_of_flat _ (Submodule.mkQ_surjective _)
      _ (Submodule.injective_subtype _) (LinearMap.exact_subtype_mkQ _) S
  · intro i _ n
    rw [Submodule.baseChange_eq_span, Submodule.map_coe]

local notation "π" => baseChangeProjection R S
local notation "V(" c ")" => Functor.obj (pullback π) E(c)
local notation "W(" c ")" => ObjectProperty.FullSubcategory.obj (PolynomialLattices.bundle (K c))
local notation "D(" j ")" =>
  Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule S (Fin 2 → S)) (coord S j)
local notation "U" => D(0) ⊓ D(1)

attribute [local instance] Scheme.algebraOfOver

open scoped TorusAtZero

variable (c : ι → ℤ)

local notation "chartEq" => fun j ↦ Eq.trans
  (Eq.symm (PolynomialLattices.coe_baseChange_chart S L(c) bc ht j))
  (congrArg (fun J : PolynomialLattices S Mₛ ↦ (J.chart j : Set Mₛ))
    (baseChange_transverseLattices ha hex hD hq he hu hf hp hx hb S c))

/-- The comparison from pullback of the transverse bundle to the bundle
rebuilt from the tensor product representation. -/
def transversePullbackIso :
    letI := actS
    V(c) ≅ W(c) := by
  let := act
  have := tower
  let := actS
  have := towerS
  exact (L(c)).pullbackIso S bc ht (K c) chartEq

local notation "e(" r ")" => transversePullbackIso ha hex hD hq he hu hf hp hx hb S r

theorem transversePullbackIso_def :
    letI := act
    letI := tower
    letI := actS
    letI := towerS
    e(c) = (L(c)).pullbackIso S bc ht (K c) chartEq := by rfl

@[simp] theorem gluedLaurentEquiv_transversePullbackIso_hom_app (s : Γ(V(c), U)) :
    letI := act
    letI := tower
    letI := actS
    letI := towerS
    (K c).gluedLaurentEquiv ((e(c)).hom.app U s) = (L(c)).pullbackLaurentEquiv S bc ht s := by
  let := act
  have := tower
  let := actS
  have := towerS
  unfold transversePullbackIso
  erw [PolynomialLattices.gluedLaurentEquiv_pullbackIso_hom_app]

@[simp↓] theorem pullbackLaurentEquiv_transversePullbackIso_inv_app :
    letI := act
    letI := tower
    letI := actS
    letI := towerS
    ∀ s : Γ(W(c), U), (L(c)).pullbackLaurentEquiv S bc ht ((e(c)).inv.app U s) =
      (K c).gluedLaurentEquiv s := by
  let := act
  have := tower
  let := actS
  have := towerS
  intro s
  unfold transversePullbackIso
  erw [PolynomialLattices.pullbackLaurentEquiv_pullbackIso_inv_app]

/-- On sections coming from the original module the comparison sends
the original coordinate to its pure tensor. -/
@[simp↓] theorem transversePullbackIso_hom_app_pullbackLaurent (m : M) :
    letI := act
    letI := tower
    letI := actS
    (e(c)).hom.app U ((L(c)).pullbackLaurent S m) =
      (K c).gluedLaurentEquiv.symm ((1 : S) ⊗ₜ[R] m) := by
  let := act
  have := tower
  let := actS
  have := towerS
  unfold transversePullbackIso
  exact PolynomialLattices.pullbackIso_hom_app_pullbackLaurent ..

@[simp↓] theorem transversePullbackIso_inv_app_gluedLaurentEquiv_symm_one_tmul (m : M) :
    letI := act
    letI := tower
    letI := actS
    (e(c)).inv.app U ((K c).gluedLaurentEquiv.symm ((1 : S) ⊗ₜ[R] m)) =
      (L(c)).pullbackLaurent S m := by
  let := act
  have := tower
  let := actS
  have := towerS
  unfold transversePullbackIso
  exact PolynomialLattices.pullbackIso_inv_app_gluedLaurentEquiv_symm ..

variable {c} {l : ι → ℤ} (hl : l ≤ c)

local notation "inc" => transverseInclusion ha hex hD hq he hu hf hp hx hb hl
local notation "hK" => isDiagonal_tensorTransverseLattices ha hex hD hq he hu hf hp hx hb S

/-- The comparison respects the transitions in the entire diagram of cuts.
On the tensor product the transition is glued from the identity. -/
@[reassoc] theorem transversePullbackIso_hom_naturality :
    letI := actS
    (pullback π).map inc ≫ (e(l)).hom =
      (e(c)).hom ≫ (K c).glueMap (K l) LinearMap.id fun j _ hy ↦
        (hK).chart_le (c := c) (l := l) (fun i ↦ baseChange_mono S (ha i (hl i))) j hy := by
  let := act
  have := tower
  let := actS
  have := towerS
  unfold transversePullbackIso
  apply PolynomialLattices.pullbackIso_hom_naturality
  intro z
  erw [PolynomialLattices.gluedLaurentEquiv_glueMap_app,
    gluedLaurentEquiv_transverseInclusion_app, LinearMap.id_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

@[reassoc] theorem transversePullbackIso_inv_naturality :
    letI := actS
    (e(c)).inv ≫ (pullback π).map inc =
      ((K c).glueMap (K l) LinearMap.id fun j _ hy ↦
        (hK).chart_le (c := c) (l := l) (fun i ↦ baseChange_mono S (ha i (hl i))) j hy) ≫
          (e(l)).inv := by
  let := actS
  rw [Iso.inv_comp_eq, ← Category.assoc, ← transversePullbackIso_hom_naturality,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

end QPainleve.IntegralTorus
