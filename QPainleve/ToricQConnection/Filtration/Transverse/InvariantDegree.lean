/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Transverse.GenericFiber
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.DiagonalIndex.Saturated
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.RiemannRoch
import QPainleve.ToricQConnection.Filtration.Opposite.Degree
import QPainleve.LinearAlgebra.Quotient.Diagonal.Reindex

/-!
# Index of invariant submodules of a transverse family

The comparison uses the generic fiber of the glued bundle. Separate approximation
at the two ends holds on the submodule, even when its full diagonal is not onto.
The degree is taken after the twist by one, transporting the generic subspace
by the image of the twisted inclusion.
-/

public section

open scoped nonZeroDivisors
open CategoryTheory MonoidalCategory MonoidalLeftAction LinearMap Module Submodule
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open LaurentPolynomial Multiplicative TauCeti TwistedMonoidAlgebra
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.projectiveLine

universe u

namespace QPainleve.IntegralTorus

variable {ι : Type*} [Finite ι] {R M : Type u} [Field R]
    [AddCommGroup M] [Module R M] {q : Rˣ}
    {P : ι → ℤ → Submodule R M} {d : ι → ℤ}
    (ha : ∀ i, Antitone (P i)) (hex : ∀ i, ⨆ n, P i n = ⊤)
    (hD : Function.Surjective (filtrationDiagonal P d))
    [Module.Finite R (intersectionStep P d)]
    (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1))

variable {N : Type*} [AddCommGroup N] [Module.Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {v : ι → N} (he : ∀ i, IsRayEquivariant a (v i) (P i))
    (hu : ∀ i, IsPrimitive (v i))
    (hf : ∀ i, Module.Finite R ((P i 0).Subquotient (P i 1)))
    {x : Dual ℤ N} (hx : IsPrimitive x) (hb : ∀ i, x (v i) ≠ 0) (c : ι → ℤ)

local notation "E(" l ")" => transverseBundle ha hex hD hq he hu hf
  (fun _ ↦ Module.Projective.of_free) hx hb l
local notation "L" => transverseLattices ha hex hD hq he hu hf
  (fun _ ↦ Module.Projective.of_free) hx hb c
local notation "opX" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom a))
  (Orientation.projectionX o h q x)
local notation "act" => Module.compHom M (AlgHom.toRingHom (laurentEval (R := R) opX))
local notation "tower" => AlgHom.isScalarTower_compHom (laurentEval (R := R) opX) (M := M)
open scoped TorusAtZero

variable {w : N} (hw : x w = 1)

local notation "e" => transverseInvariantOrderIso ha hex hD hq he hu hf hx hb c hw
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "𝒪₁" => (ObjectProperty.FullSubcategory.mk
  (Proj.twistingSheaf 𝒜 1) inferInstance : InvertibleSheaf (projectiveLine R))
local notation "hX" => le_of_eq (Scheme.IsCurveOver.topologicalKrullDim_eq_one
  (X := projectiveLine R) R)
local notation "A" => fun i ↦ P i (c i)
local notation "sat(" W ")" => FiniteLocallyFreeSheaf.saturatedSubbundle E(c) W hX

attribute [local instance] AlgebraicGeometry.Scheme.Modules.sectionsBaseModule

variable (hv : Function.Injective v) (S : InvariantSubmodule a)

include hv in
/-- At every cut, both defects on an invariant submodule are finite and
the index is the degree of the saturated subbundle of the degree-one twist.
This includes the zero and full submodules. -/
theorem finite_and_diagonalIndex_eq_degree_transverse :
    let b := LinearMap.pi fun i ↦ ((P i (c i)).comap S.val.subtype).mkQ
    Module.Finite R (ker b) ∧
    Module.Finite R ((∀ i, S.val ⧸ (P i (c i)).comap S.val.subtype) ⧸ range b) ∧
    diagonalIndex A S.val = FiniteLocallyFreeSheaf.degree R ((𝒪₁ ⊙ₗ E(c)).saturatedSubbundle
      (LinearMap.range ((FiniteLocallyFreeSheaf.genericFiber (projectiveLine R)).map
        (𝒪₁ ⊴ₗ (E(c)).saturatedSubbundleι (e S).val hX)).hom.hom) hX) := by
  let := act
  have := tower
  have ht := finite_and_diagonalIndex_inf_eq_degree_of_invariant
    (E := E(c)) (P := P) (x := x) (v := v) («L» := (e S).val)
    (H := ⊤) (D := S.val) hv.injOn (basicOpen_coord_sup_eq_top R)
    (isAffineOpen_basicOpen_coord R 0) (isAffineOpen_basicOpen_coord R 1) S.property
    (fun m _ ↦ by rw [comap_top]; exact hasPolynomialDenominators_top _)
    (fun i _ ↦ ⟨he i, ha i, hex i, isPrimitive_def.mp (hu i), by
      have := hf i
      have := Subquotient.isNoetherian_comap (P i 0) (P i 1) S.val.subtype
      exact IsNoetherian.finite _ _⟩)
    (Submodule.topEquiv.trans (L).gluedBaseEquiv.symm) (by
      intro y
      rw [LinearEquiv.trans_apply, Submodule.topEquiv_apply,
        PolynomialLattices.gluedBaseEquiv_symm_apply, ← PolynomialLattices.toGenericFiber_apply]
      exact (mem_transverseInvariantOrderIso_iff ha hex hD hq he hu hf hx hb c hw S y.val).symm)
    (fun i ↦ c i.val) (by
      intro y _
      rw [LinearEquiv.trans_apply, Submodule.topEquiv_apply, ← (L).mem_chart_iff_mem_range 0,
        ← SetLike.mem_coe (p := (L).chart 0), coe_transverseLattices_chart, ite_eq_left rfl]
      simp only [Set.mem_ofPred_eq, Subtype.forall]
      exact forall_congr' fun i ↦ ⟨fun h ↦ h (hb i), fun h _ ↦ h⟩) (by
      intro y _
      rw [LinearEquiv.trans_apply, Submodule.topEquiv_apply, ← (L).mem_chart_iff_mem_range 1,
        ← SetLike.mem_coe (p := (L).chart 1), coe_transverseLattices_chart,
        ite_eq_right one_ne_zero]
      simp only [Set.mem_ofPred_eq, Subtype.forall]
      exact forall_congr' fun i ↦ ⟨fun h ↦ h (hb i), fun h _ ↦ h⟩)
  dsimp only at ht
  rw [top_inf_eq] at ht
  obtain ⟨hk, hc, hdeg⟩ := ht
  obtain ⟨hk', hc', hi⟩ := ker_eq_and_finite_cokernel_iff_and_diagonalIndex_of_injective
    A (v := @Subtype.val ι (fun i ↦ x (v i) ≠ 0)) Subtype.val_injective S.val
    (fun i hi ↦ (hi ⟨⟨i, hb i⟩, rfl⟩).elim)
  rw [hk'] at hk
  exact ⟨hk, hc'.mp hc, hi.symm.trans hdeg⟩

include hv in
/-- Before twisting, the Euler characteristic of the saturated subbundle
is exactly the index of the induced diagonal. -/
theorem diagonalIndex_eq_eulerCharBelow_transverse :
    diagonalIndex A S.val =
      eulerCharBelow R (projectiveLine R) (sat((e S).val)).obj 2 := by
  rw [(finite_and_diagonalIndex_eq_degree_transverse ha hex hD hq he hu hf hx hb c hw hv S).2.2,
    eulerCharBelow_eq_degree_twist_one]
  exact FiniteLocallyFreeSheaf.degree_congr R
    (FiniteLocallyFreeSheaf.whiskerLeftSaturatedIso hX (e S).val
      ((InvertibleSheaf.toFiniteLocallyFree (projectiveLine R)).obj 𝒪₁)).symm

include hv in
/-- The induced index is the untwisted saturated degree plus the dimension
of the rational invariant subspace. -/
theorem diagonalIndex_eq_degree_add_finrank_transverse :
    diagonalIndex A S.val =
      FiniteLocallyFreeSheaf.degree R sat((e S).val) +
        finrank (Scheme.functionField (projectiveLine R)) (e S).val := by
  rw [(finite_and_diagonalIndex_eq_degree_transverse ha hex hD hq he hu hf hx hb c hw hv S).2.2,
    FiniteLocallyFreeSheaf.degree_saturatedSubbundle_range_actionHomRight,
    eulerDegree_twistingSheaf, mul_one]

end QPainleve.IntegralTorus
