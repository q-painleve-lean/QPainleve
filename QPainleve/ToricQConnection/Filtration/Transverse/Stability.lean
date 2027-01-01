/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Transverse.InvariantDegree
public import QPainleve.AlgebraicGeometry.DifferenceConnection.GenericShift
public import QPainleve.AlgebraicGeometry.DifferenceConnection.LineTwist
public import QPainleve.LinearAlgebra.Quotient.Diagonal.Stability
import QPainleve.LinearAlgebra.Dual.Transverse
import QPainleve.ToricQConnection.Filtration.Transverse.Degree
import QPainleve.AlgebraicGeometry.VectorBundle.Saturated.Twist

/-!
# Index stability and degrees for a transverse rational connection

For any cut the invariant submodules correspond to the rational invariant
subspaces. Tensoring the associated connection by any rank-one connection
of degree one converts the index condition to nonpositive invariant degrees.
-/

public noncomputable section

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
local notation "Xₚ" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom a))
  (Orientation.projectionX o h q x)
local notation "act" => Module.compHom M (AlgHom.toRingHom (laurentEval (R := R) Xₚ))
local notation "F" => Scheme.functionField (projectiveLine R)
local notation "V" => ModuleCat.carrier (ObjectProperty.FullSubcategory.obj
  (Functor.obj (FiniteLocallyFreeSheaf.genericFiber (projectiveLine R)) E(c)))

open scoped TorusAtZero

variable {w : N} (hw : x w = 1)

local notation "G" => transverseRationalShift ha hex hD hq he hu hf hx hb c hw
local notation "e" => transverseInvariantOrderIso ha hex hD hq he hu hf hx hb c hw
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "𝒪₁" => (ObjectProperty.FullSubcategory.mk
  (Proj.twistingSheaf 𝒜 1) inferInstance : InvertibleSheaf (projectiveLine R))
local notation "hX" => le_of_eq (Scheme.IsCurveOver.topologicalKrullDim_eq_one
  (X := projectiveLine R) R)
local notation "A" => fun i ↦ P i (c i)
local notation "sat(" W ")" => FiniteLocallyFreeSheaf.saturatedSubbundle E(c) W hX

open FiniteLocallyFreeSheaf

local notation "σ" => qShift R q

/-- The rational connection at a cut, before the twist at infinity.
It has the prescribed shift on the actual generic fiber of the glued bundle. -/
@[expose] def transverseRationalConnection : RationalDifferenceConnection σ :=
  RationalDifferenceConnection.ofGenericShift σ E(c) G
    (bijective_transverseRationalShift ha hex hD hq he hu hf hx hb c hw)

local notation "C" => transverseRationalConnection ha hex hD hq he hu hf hx hb c hw

@[simp] theorem transverseRationalConnection_bundle : (C).bundle = E(c) := by rfl

@[simp↓] theorem transverseRationalConnection_frobenius :
    (C).toFrobeniusModule.obj.frobenius = G :=
  RationalDifferenceConnection.ofGenericShift_frobenius _ _ _ _

/-- The Frobenius action on a Laurent section is the complementary monomial. -/
@[simp↓] theorem transverseRationalConnection_frobenius_toGenericFiber (m : M) :
    letI := act
    (C).toFrobeniusModule.obj.frobenius ((L).toGenericFiber m) =
      (L).toGenericFiber (a (of (ofAdd (o.intersectionForm w))) m) := by
  let := act
  erw [transverseRationalConnection_frobenius ha hex hD hq he hu hf hx hb c hw,
    transverseRationalShift_toGenericFiber ha hex hD hq he hu hf hx hb c hw]

variable (hv : Function.Injective v)

include hv in
/-- The induced index is the untwisted saturated degree plus the dimension
of the rational invariant subspace. -/
theorem diagonalIndex_eq_degree_add_finrank_transverse (S : InvariantSubmodule a) :
    diagonalIndex A S.val =
      FiniteLocallyFreeSheaf.degree R sat((e S).val) + finrank F (e S).val := by
  rw [(finite_and_diagonalIndex_eq_degree_transverse ha hex hD hq he hu hf hx hb c hw hv S).2.2,
    degree_saturatedSubbundle_range_actionHomRight, eulerDegree_twistingSheaf, mul_one]

include hv in
/-- Rational form of the index test at any cut. -/
theorem isIndexStable_iff_transverse_invariant_degrees :
    IsIndexStable a A ↔
      ∀ W : Submodule F V, Set.MapsTo G W W → W ≠ ⊥ → W ≠ ⊤ →
        FiniteLocallyFreeSheaf.degree R sat(W) + finrank F W ≤ 0 := by
  constructor
  · intro h W hw' hb' ht'
    obtain ⟨S, hS⟩ := (e).surjective ⟨W, hw'⟩
    have heq : (e S).val = W := congrArg Subtype.val hS
    rw [← heq, ← diagonalIndex_eq_degree_add_finrank_transverse ha hex hD hq he hu hf hx hb c hw hv]
    refine h.nonpos ?_ S.property
    rw [ne_eq, ← transverseInvariantOrderIso_eq_top_iff ha hex hD hq he hu hf hx hb c hw S, heq]
    exact ht'
  · intro h
    rw [isIndexStable_iff]
    intro S hb' ht' hs
    let T' : InvariantSubmodule a := ⟨S, hs⟩
    obtain ⟨hk, hc, -⟩ :=
      finite_and_diagonalIndex_eq_degree_transverse ha hex hD hq he hu hf hx hb c hw hv T'
    refine ⟨hk, hc, ?_⟩
    change diagonalIndex A T'.val ≤ 0
    rw [diagonalIndex_eq_degree_add_finrank_transverse ha hex hD hq he hu hf hx hb c hw hv]
    exact h _ (e T').property
      (mt (transverseInvariantOrderIso_eq_bot_iff ha hex hD hq he hu hf hx hb c hw T').mp hb')
      (mt (transverseInvariantOrderIso_eq_top_iff ha hex hD hq he hu hf hx hb c hw T').mp ht')

variable (B : RationalDifferenceConnection (qShift R q))
    (hr : B.bundle.rank (genericPoint (projectiveLine R)) = 1)
    (hd : FiniteLocallyFreeSheaf.degree R B.bundle = 1)

include hv hr hd in
/-- The index condition coincides with the degree condition after any
degree-one line twist. The result does not assume index one. -/
theorem isIndexStable_iff_hasNonpositiveInvariantDegrees_transverse :
    IsIndexStable a A ↔ (B ⊗ C).HasNonpositiveInvariantDegrees R hX := by
  rw [isIndexStable_iff_transverse_invariant_degrees ha hex hD hq he hu hf hx hb c hw hv,
    RationalDifferenceConnection.hasNonpositiveInvariantDegrees_tensor_iff B C hr R hX]
  erw [transverseRationalConnection_frobenius ha hex hD hq he hu hf hx hb c hw]
  simp only [hd, mul_one]
  rfl

include hr hd in
/-- The total index is the degree of the twisted connection bundle. -/
theorem index_filtrationDiagonal_eq_degree_transverseRationalConnection :
    (filtrationDiagonal P c).index = FiniteLocallyFreeSheaf.degree R (B ⊗ C).bundle := by
  rw [index_filtrationDiagonal_eq_degree ha hex hD hq he hu hf hx hb c]
  change FiniteLocallyFreeSheaf.degree R (𝒪₁ ⊙ₗ E(c)) =
    FiniteLocallyFreeSheaf.degree R (B.bundle ⊗ E(c))
  rw [degree_actionObj R hX, degree_tensor R hX, hd, hr, eulerDegree_twistingSheaf]
  rw [Nat.cast_one, one_mul, mul_one, add_comm]

include hv in
/-- A single transverse projection works for all cuts, before choosing a
degree-one line connection. At cut zero this identifies the index-one
stable condition with degree one and nonpositive proper invariant degrees. -/
theorem exists_transverse_index_one_stability :
    ∃ (m : Dual ℤ N) (hm : IsPrimitive m) (ht : ∀ i, m (v i) ≠ 0)
      (z : N) (hz : m z = 1), ∀ (b : ι → ℤ) (J : RationalDifferenceConnection σ),
        J.bundle.rank (genericPoint (projectiveLine R)) = 1 →
        FiniteLocallyFreeSheaf.degree R J.bundle = 1 →
        let D := J ⊗ transverseRationalConnection ha hex hD hq he hu hf hm ht b hz
        (IsIndexStable a (fun i ↦ P i (b i)) ∧ (filtrationDiagonal P b).index = 1) ↔
          (D.HasNonpositiveInvariantDegrees R hX ∧
            FiniteLocallyFreeSheaf.degree R D.bundle = 1) := by
  have := Module.nontrivial_of_finrank_pos (show 0 < finrank ℤ N by omega)
  obtain ⟨m, hm, ht⟩ := Dual.exists_isPrimitive_forall_apply_ne_zero (fun i ↦ (hu i).ne_zero)
  obtain ⟨z, hz⟩ := Dual.isPrimitive_iff_exists_apply_eq_one.mp hm
  refine ⟨m, hm, ht, z, hz, fun b J hj hdj ↦ ?_⟩
  dsimp only
  rw [isIndexStable_iff_hasNonpositiveInvariantDegrees_transverse
      ha hex hD hq he hu hf hm ht b hz hv J hj hdj,
    index_filtrationDiagonal_eq_degree_transverseRationalConnection
      ha hex hD hq he hu hf hm ht b hz J hj hdj]

end QPainleve.IntegralTorus
