/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Transverse.Connection.Basic
import QPainleve.Algebra.QuantumTorus.Projection.Intertwiner
import QPainleve.Algebra.QuantumTorus.Ray.Diagonal.Morphism
import TauCeti.Algebra.Algebra.Tower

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

/-- For an intertwiner, the two chart inclusions detect all row inclusions. -/
theorem mapsTo_transverseLattices_iff (hv : Function.Injective v) {g : M →ₗ[R] M'}
    (hg : ∀ z, Function.Semiconj g (a z) (b z)) :
    letI := act(a,M)
    letI := act(b,M')
    (∀ j, Set.MapsTo g ((L).chart j : Set M) ((K).chart j : Set M')) ↔
      ∀ i n, Set.MapsTo g (P i (c i + n)) (Q i (c' i + n)) := by
  let := act(a,M)
  let := act(b,M')
  have aux (l : Dual ℤ N) := mapsTo_halfSpace_iff hg l hv.injOn
    (fun i _ ↦ hu i) (fun i _ ↦ he i) (fun i _ ↦ he' i)
    (fun i _ ↦ ha i) (fun i _ ↦ ha' i) (fun i _ ↦ hex i) (fun i _ ↦ hex' i)
    (fun i _ ↦ hf i) c c'
  have hn := aux (-x)
  simp only [LinearMap.neg_apply, neg_pos] at hn
  simp only [Fin.forall_fin_two, coe_transverseLattices_chart, ↓reduceIte, one_ne_zero, aux x, hn]
  exact ⟨fun h i ↦ (lt_or_gt_of_ne (hb i)).elim (h.2 i) (h.1 i),
    fun h ↦ ⟨fun i _ ↦ h i, fun i _ ↦ h i⟩⟩

/-- Restrict a bundle map to the common torus, in the original modules. -/
def transverseMap (φ : E ⟶ E') : M →ₗ[R] M' := by
  let := act(a,M)
  let := act(b,M')
  have := tower(a,M)
  have := tower(b,M')
  exact ((L).laurentMap K φ).restrictScalars R

local notation "ρ" => transverseMap ha hex hD hq he hu hf hp hx hb c ha' hex' hD' he' hf' hp' c'

theorem transverseMap_apply (φ : E ⟶ E') (m : M) :
    letI := act(a,M)
    letI := act(b,M')
    ρ φ m = (K).gluedLaurentEquiv (φ.app U ((L).gluedLaurentEquiv.symm m)) := by
  let := act(a,M)
  let := act(b,M')
  exact (L).laurentMap_apply K φ m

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
    and_iff_right (show ∀ (p : R[T;T⁻¹]) m, ρ φ (p • m) = p • ρ φ m from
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
  exact (charts ((square φ).mp hφ)).mp ((L).mapsTo_laurentMap_chart K φ) i n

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
    have e : ρ φ = g := LinearMap.ext fun m ↦ DFunLike.congr_fun heq m
    exact ⟨φ, ⟨(square φ).mpr (by rwa [e]), e⟩, fun ψ hψ ↦
      huq ψ (LinearMap.ext fun m ↦ DFunLike.congr_fun hψ.2 m)⟩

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

local notation "ρ'" => transverseMap ha' hex' hD' hq he' hu hf' hp' hx hb c' ha hex hD he hf hp c

/-- Restricting the inverse of a bundle isomorphism recovers the inverse
of its restriction. No horizontality is needed. -/
theorem transverseMap_inv_eq_symm (φ : E ≅ E') (g : M ≃ₗ[R] M') (e : ρ φ.hom = g.toLinearMap) :
    ρ' φ.inv = g.symm.toLinearMap := by
  have h : (ρ' φ.inv).comp (ρ φ.hom) = LinearMap.id := by
    rw [← transverseMap_comp, Iso.hom_inv_id, transverseMap_id]
  rw [e] at h
  simpa only [LinearMap.id_comp] using (g.eq_comp_toLinearMap_symm _ LinearMap.id).mpr h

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
