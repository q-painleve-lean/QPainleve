/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Transverse.Bundle
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.Morphism
public import QPainleve.AlgebraicGeometry.Modules.Scalar.Sections
import TauCeti.Algebra.Algebra.Tower

/-! # Restriction of transverse bundle morphisms to the torus -/

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open Module Submodule LaurentPolynomial Multiplicative TauCeti TwistedMonoidAlgebra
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
    {x : Dual ℤ N} (hx : IsPrimitive x) (hb : ∀ i, x (v i) ≠ 0) (c : ι → ℤ)

variable {M' : Type u} [AddCommGroup M'] [Module R M']
    {Q : ι → ℤ → Submodule R M'} {d' : ι → ℤ}
    (ha' : ∀ i, Antitone (Q i)) (hex' : ∀ i, ⨆ n, Q i n = ⊤)
    (hD' : Function.Surjective (filtrationDiagonal Q d'))
    [Module.Finite R (intersectionStep Q d')] [Module.Projective R (intersectionStep Q d')]
    {b : OrientedTorus o h q →ₐ[R] Module.End R M'}
    (he' : ∀ i, IsRayEquivariant b (v i) (Q i))
    (hf' : ∀ i, Module.Finite R ((Q i 0).Subquotient (Q i 1)))
    (hp' : ∀ i, Module.Projective R ((Q i 0).Subquotient (Q i 1))) (c' : ι → ℤ)

local notation "L" => transverseLattices ha hex hD hq he hu hf hp hx hb c
local notation "K" => transverseLattices ha' hex' hD' hq he' hu hf' hp' hx hb c'
local notation "X(" f ")" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom f))
  (Orientation.projectionX o h q x)
local notation "act(" f "," V ")" => Module.compHom V
  (AlgHom.toRingHom (laurentEval (R := R) X(f)))
local notation "tower(" f "," V ")" => AlgHom.isScalarTower_compHom
  (laurentEval (R := R) X(f)) (M := V)
local notation "E" => ObjectProperty.FullSubcategory.obj
  (transverseBundle ha hex hD hq he hu hf hp hx hb c)
local notation "E'" => ObjectProperty.FullSubcategory.obj
  (transverseBundle ha' hex' hD' hq he' hu hf' hp' hx hb c')
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)

attribute [local instance] Scheme.algebraOfOver

/-- Restrict a bundle map to the common torus, in the original modules. -/
def transverseMap (φ : E ⟶ E') : M →ₗ[R] M' := by
  let := act(a,M)
  let := act(b,M')
  have := tower(a,M)
  have := tower(b,M')
  exact ((L).laurentMap K φ).restrictScalars R

local notation "ρ" => transverseMap ha hex hD hq he hu hf hp hx hb c ha' hex' hD' he' hf' hp' c'

theorem coe_transverseMap (φ : E ⟶ E') :
    letI := act(a,M)
    letI := act(b,M')
    ⇑(ρ φ) = ⇑((L).laurentMap K φ) := by
  rfl

theorem transverseMap_apply (φ : E ⟶ E') (m : M) :
    letI := act(a,M)
    letI := act(b,M')
    ρ φ m = (K).gluedLaurentEquiv (φ.app U ((L).gluedLaurentEquiv.symm m)) := by
  let := act(a,M)
  let := act(b,M')
  exact (L).laurentMap_apply K φ m

open scoped TorusAtZero in
/-- Restricting a bundle map to Laurent sections respects the action
of the base ring on sheaf morphisms. -/
@[simp] theorem transverseMap_smul (r : R) (φ : E ⟶ E') :
    ρ (r • φ) = r • ρ φ := by
  let := act(a,M)
  let := act(b,M')
  have := tower(b,M')
  let := sectionsBaseModule R (K).bundle.obj U
  have := isScalarTower_laurentModule R (K).bundle.obj 0
  ext m
  rw [LinearMap.smul_apply, transverseMap_apply, transverseMap_apply, Hom.smul_app_apply]
  exact (K).gluedLaurentEquiv.map_smul_of_tower r _

@[simp] theorem transverseMap_gluedLaurentEquiv (φ : E ⟶ E') (z : Γ(E, U)) :
    letI := act(a,M)
    letI := act(b,M')
    ρ φ ((L).gluedLaurentEquiv z) = (K).gluedLaurentEquiv (φ.app U z) := by
  let := act(a,M)
  let := act(b,M')
  rw [transverseMap_apply, LinearEquiv.symm_apply_apply]

theorem transverseMap_injective : Function.Injective ρ := by
  let := act(a,M)
  let := act(b,M')
  intro φ ψ e
  exact (L).laurentMap_injective K (LinearMap.ext fun m ↦ DFunLike.congr_fun e m)

@[simp] theorem transverseMap_id :
    transverseMap ha hex hD hq he hu hf hp hx hb c ha hex hD he hf hp c (𝟙 E) = LinearMap.id := by
  let := act(a,M)
  ext z
  exact DFunLike.congr_fun ((L).laurentMap_id) z

variable {M'' : Type u} [AddCommGroup M''] [Module R M'']
    {S : ι → ℤ → Submodule R M''} {d'' : ι → ℤ}
    (ha'' : ∀ i, Antitone (S i)) (hex'' : ∀ i, ⨆ n, S i n = ⊤)
    (hD'' : Function.Surjective (filtrationDiagonal S d''))
    [Module.Finite R (intersectionStep S d'')] [Module.Projective R (intersectionStep S d'')]
    {b' : OrientedTorus o h q →ₐ[R] Module.End R M''}
    (he'' : ∀ i, IsRayEquivariant b' (v i) (S i))
    (hf'' : ∀ i, Module.Finite R ((S i 0).Subquotient (S i 1)))
    (hp'' : ∀ i, Module.Projective R ((S i 0).Subquotient (S i 1))) (c'' : ι → ℤ)

local notation "E''" => ObjectProperty.FullSubcategory.obj
  (transverseBundle ha'' hex'' hD'' hq he'' hu hf'' hp'' hx hb c'')

@[simp] theorem transverseMap_comp (φ : E ⟶ E') (ψ : E' ⟶ E'') :
    transverseMap ha hex hD hq he hu hf hp hx hb c ha'' hex'' hD'' he'' hf'' hp'' c'' (φ ≫ ψ) =
      (transverseMap ha' hex' hD' hq he' hu hf' hp' hx hb c'
        ha'' hex'' hD'' he'' hf'' hp'' c'' ψ).comp (ρ φ) := by
  let := act(a,M)
  let := act(b,M')
  let := act(b',M'')
  ext z
  exact DFunLike.congr_fun ((L).laurentMap_comp K
    (transverseLattices ha'' hex'' hD'' hq he'' hu hf'' hp'' hx hb c'') φ ψ) z

local notation "ρ'" => transverseMap ha' hex' hD' hq he' hu hf' hp' hx hb c' ha hex hD he hf hp c

/-- Restricting the inverse of a bundle isomorphism recovers the inverse
of its restriction. No horizontality is needed. -/
theorem transverseMap_inv_eq_symm (φ : E ≅ E') (g : M ≃ₗ[R] M') (e : ρ φ.hom = g.toLinearMap) :
    ρ' φ.inv = g.symm.toLinearMap := by
  have h : (ρ' φ.inv).comp (ρ φ.hom) = LinearMap.id := by
    rw [← transverseMap_comp, Iso.hom_inv_id, transverseMap_id]
  rw [e] at h
  simpa only [LinearMap.id_comp] using (g.eq_comp_toLinearMap_symm _ LinearMap.id).mpr h

end QPainleve.IntegralTorus
