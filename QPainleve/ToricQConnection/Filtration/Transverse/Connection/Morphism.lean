/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Transverse.Connection.Basic
import QPainleve.Algebra.QuantumTorus.Projection.Intertwiner
public import QPainleve.ToricQConnection.Filtration.Transverse.Chart.Order
public import QPainleve.ToricQConnection.Filtration.Transverse.Morphism

/-!
# Horizontal morphisms of transverse connections

Restriction to the torus identifies the horizontal bundle maps at a single
pair of cuts with torus intertwiners respecting the translated filtrations.
The two cuts need not agree. This concerns the integral ray filtrations,
without additional flags on the grades.
-/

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
local notation "E" => ObjectProperty.FullSubcategory.obj
  (transverseBundle ha hex hD hq he hu hf hp hx hb c)
local notation "E'" => ObjectProperty.FullSubcategory.obj
  (transverseBundle ha' hex' hD' hq he' hu hf' hp' hx hb c')
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)

attribute [local instance] Scheme.algebraOfOver

local notation "ρ" => transverseMap ha hex hD hq he hu hf hp hx hb c ha' hex' hD' he' hf' hp' c'

variable {y : Dual ℤ N} (hy : y (o.transverse h x) = 1)

local notation "A" => transverseConnection ha hex hD hq he hu hf hp hx hb c hy
local notation "A'" => transverseConnection ha' hex' hD' hq he' hu hf' hp' hx hb c' hy
local notation "σ" => pullback (Iso.hom (qShift R q))

/-- The horizontal square on the torus detects equivariance for the
entire quantum torus. This does not require distinct rays. -/
theorem comp_transverseConnection_eq_iff (φ : E ⟶ E') :
    (((σ).map φ).appₗ U).comp (A).toLinearMap = (A').toLinearMap.comp (φ.appₗ U) ↔
      ∀ z, Function.Semiconj (ρ φ) (a z) (b z) := by
  let := act(a,M)
  let := act(b,M')
  rw [transverseConnection_def, transverseConnection_def, a.semiconj_iff_projectionShift b hy,
    coe_transverseMap,
    and_iff_right (show ∀ (p : R[T;T⁻¹]) m, (L).laurentMap K φ (p • m) =
      p • (L).laurentMap K φ m from
      fun p m ↦ map_smul ((L).laurentMap K φ) p m)]
  exact (L).comp_gluedConnection_eq_iff L (a.projectionShift hy) K K (b.projectionShift hy)
    (a.bijective_projectionShift hy) (b.bijective_projectionShift hy) φ φ

variable (hv : Function.Injective v)

local notation "square" => comp_transverseConnection_eq_iff ha hex hD hq he hu hf hp hx hb c
  ha' hex' hD' he' hf' hp' c' hy
local notation "charts" => mapsTo_transverseLattices_iff ha hex hD hq he hu hf hp hx hb c
  ha' hex' hD' he' hf' hp' c' hv

include hv in
/-- The torus restriction of a horizontal morphism preserves each translated bound. -/
theorem mapsTo_transverseMap (φ : E ⟶ E')
    (hφ : (((σ).map φ).appₗ U).comp (A).toLinearMap =
      (A').toLinearMap.comp (φ.appₗ U)) (i : ι) (n : ℤ) :
    Set.MapsTo (ρ φ) (P i (c i + n)) (Q i (c' i + n)) := by
  let := act(a,M)
  let := act(b,M')
  apply (charts ((square φ).mp hφ)).mp _ i n
  rw [coe_transverseMap]
  exact (L).mapsTo_laurentMap_chart K φ

include hv in
/-- A linear map comes from a unique horizontal bundle morphism exactly
when it intertwines the action and preserves the translated bounds. -/
theorem existsUnique_transverseMap_eq_iff (g : M →ₗ[R] M') :
    (∃! φ : E ⟶ E', (((σ).map φ).appₗ U).comp (A).toLinearMap =
      (A').toLinearMap.comp (φ.appₗ U) ∧ ρ φ = g) ↔ (∀ z, Function.Semiconj g (a z) (b z)) ∧
        ∀ i n, Set.MapsTo g (P i (c i + n)) (Q i (c' i + n)) := by
  let := act(a,M)
  let := act(b,M')
  constructor
  · rintro ⟨φ, ⟨hφ, rfl⟩, -⟩
    exact ⟨(square φ).mp hφ, mapsTo_transverseMap ha hex hD hq he hu hf hp hx hb c
      ha' hex' hD' he' hf' hp' c' hy hv φ hφ⟩
  · rintro ⟨hg, hc⟩
    let f : M →ₗ[R[T;T⁻¹]] M' :=
      { g.toAddMonoidHom with map_smul' := ((a.semiconj_iff_projectionShift b hy g).mp hg).1 }
    obtain ⟨φ, heq, huq⟩ := ((L).existsUnique_laurentMap_eq_iff K f).mpr ((charts hg).mpr hc)
    have e : ρ φ = g := by
      apply LinearMap.ext
      rw [coe_transverseMap, heq]
      intro
      rfl
    refine ⟨φ, ⟨(square φ).mpr (by rwa [e]), e⟩, fun ψ hψ ↦ huq ψ ?_⟩
    apply LinearMap.ext
    rw [← coe_transverseMap, hψ.2]
    intro
    rfl

/-- At fixed cuts on distinct rays the construction is fully faithful
for the integral filtrations, before imposing stability. -/
def transverseHomEquiv (hv : Function.Injective v) :
    {φ : E ⟶ E' // (((σ).map φ).appₗ U).comp (A).toLinearMap =
      (A').toLinearMap.comp (φ.appₗ U)} ≃
    {g : M →ₗ[R] M' // (∀ z, Function.Semiconj g (a z) (b z)) ∧
        ∀ i n, Set.MapsTo g (P i (c i + n)) (Q i (c' i + n))} :=
  Equiv.ofBijective (fun φ ↦ ⟨ρ φ.val, (square φ.val).mp φ.property,
    mapsTo_transverseMap ha hex hD hq he hu hf hp hx hb c ha' hex' hD' he' hf' hp' c'
      hy hv φ.val φ.property⟩)
    ⟨fun _ _ h ↦ Subtype.ext (transverseMap_injective ha hex hD hq he hu hf hp hx hb c
      ha' hex' hD' he' hf' hp' c' (congrArg Subtype.val h)), by
      rintro ⟨g, hg⟩
      obtain ⟨φ, ⟨hφ, e⟩, -⟩ := (existsUnique_transverseMap_eq_iff ha hex hD hq he hu hf hp hx hb c
        ha' hex' hD' he' hf' hp' c' hy hv g).mpr hg
      exact ⟨⟨φ, hφ⟩, Subtype.ext e⟩⟩

local notation "eHom" => transverseHomEquiv ha hex hD hq he hu hf hp hx hb c
  ha' hex' hD' he' hf' hp' c' hy hv

@[simp] theorem transverseHomEquiv_apply (φ) :
    ((eHom) φ).val = ρ φ.val := by
  unfold transverseHomEquiv
  exact congrArg Subtype.val (congrFun (Equiv.coe_ofBijective _ _) φ)

@[simp] theorem transverseMap_transverseHomEquiv_symm (g) :
    ρ ((eHom).symm g).val = g.val := by
  rw [← transverseHomEquiv_apply (hy := hy) (hv := hv), Equiv.apply_symm_apply]

include hv in
/-- A torus identification extends to a unique horizontal bundle isomorphism
exactly when the actions intertwine and every translated step is carried onto
its counterpart. -/
theorem existsUnique_iso_transverseMap_eq_iff (g : M ≃ₗ[R] M') :
    (∃! φ : E ≅ E', (((σ).map φ.hom).appₗ U).comp (A).toLinearMap =
      (A').toLinearMap.comp (φ.hom.appₗ U) ∧ ρ φ.hom = g.toLinearMap) ↔
      (∀ z, Function.Semiconj g (a z) (b z)) ∧
        ∀ i n, g '' (P i (c i + n) : Set M) = (Q i (c' i + n) : Set M') := by
  have inv (hg : ∀ z, Function.Semiconj g (a z) (b z)) :
      ∀ z, Function.Semiconj g.symm (b z) (a z) :=
    fun z ↦ (hg z).inverse_left g.symm_apply_apply g.apply_symm_apply
  constructor
  · rintro ⟨φ, ⟨hφ, e⟩, -⟩
    have hg := (square φ.hom).mp hφ
    rw [e] at hg
    have f := transverseMap_inv_eq_symm ha hex hD hq he hu hf hp hx hb c
      ha' hex' hD' he' hf' hp' c' φ g e
    have hψ := (comp_transverseConnection_eq_iff ha' hex' hD' hq he' hu hf' hp' hx hb c'
      ha hex hD he hf hp c hy φ.inv).mpr (by rw [f]; exact inv hg)
    have hForward := mapsTo_transverseMap ha hex hD hq he hu hf hp hx hb c
      ha' hex' hD' he' hf' hp' c' hy hv φ.hom hφ
    have hInverse := mapsTo_transverseMap ha' hex' hD' hq he' hu hf' hp' hx hb c'
      ha hex hD he hf hp c hy hv φ.inv hψ
    rw [e] at hForward
    rw [f] at hInverse
    exact ⟨hg, fun i n ↦ (g.toEquiv.bijOn' (hForward i n) (hInverse i n)).image_eq⟩
  · rintro ⟨hg, heq⟩
    have hBij (i n) := g.toEquiv.image_eq_iff_bijOn.mp (heq i n)
    obtain ⟨φ, ⟨hφ, e⟩, huniq⟩ := (existsUnique_transverseMap_eq_iff ha hex hD hq he hu hf hp
      hx hb c ha' hex' hD' he' hf' hp' c' hy hv g.toLinearMap).mpr
        ⟨hg, fun i n ↦ (hBij i n).mapsTo⟩
    obtain ⟨ψ, ⟨-, f⟩, -⟩ := (existsUnique_transverseMap_eq_iff ha' hex' hD' hq he' hu hf' hp'
      hx hb c' ha hex hD he hf hp c hy hv g.symm.toLinearMap).mpr
        ⟨inv hg, fun i n ↦ (g.toEquiv.bijOn_symm.mpr (hBij i n)).mapsTo⟩
    refine ⟨⟨φ, ψ, ?_, ?_⟩, ⟨hφ, e⟩, fun χ hχ ↦ Iso.ext (huniq χ.hom hχ)⟩
    · apply transverseMap_injective ha hex hD hq he hu hf hp hx hb c ha hex hD he hf hp c
      rw [transverseMap_comp, e, f, transverseMap_id, g.symm_comp]
    · apply transverseMap_injective ha' hex' hD' hq he' hu hf' hp' hx hb c'
        ha' hex' hD' he' hf' hp' c'
      rw [transverseMap_comp, f, e, transverseMap_id, g.comp_symm]

end QPainleve.IntegralTorus
