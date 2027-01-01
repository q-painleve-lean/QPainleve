/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Transverse.GenericFiber
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.DiagonalIndex.Saturated
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.RiemannRoch
import QPainleve.Algebra.QuantumTorus.Ray.Diagonal.HalfSpace
import QPainleve.AlgebraicGeometry.VectorBundle.Saturated.Tensor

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
  have hblock (p : ι → Prop) (m : Dual ℤ N) (hm : ∀ i, p i → 0 < m (v i)) :
      Function.Surjective (LinearMap.pi fun i : Subtype p ↦
        ((P i (c i)).comap S.val.subtype).mkQ) := by
    refine surjective_pi_mkQ_comap_of_halfSpace (v := fun i : Subtype p ↦ v i)
      (P := fun i ↦ P i.val) (fun i ↦ he i) (fun i ↦ ha i) (fun i ↦ hex i)
      (hv.comp Subtype.val_injective) (fun i ↦ isPrimitive_def.mp (hu i))
      (x := m) (fun i ↦ hm i i.property) S.property ?_ (fun i ↦ c i)
    intro i
    have := hf i
    infer_instance
  refine finite_and_diagonalIndex_eq_degree (e S).val (basicOpen_coord_sup_eq_top R)
    (isAffineOpen_basicOpen_coord R 0) (isAffineOpen_basicOpen_coord R 1)
    (L).gluedBaseEquiv.symm (S := S.val) ?_ A (fun i ↦ 0 < x (v i)) ?_ ?_
    (hblock _ x (fun _ hi ↦ hi)) (hblock _ (-x) ?_)
  · intro z
    rw [PolynomialLattices.gluedBaseEquiv_symm_apply, ← PolynomialLattices.toGenericFiber_apply]
    exact (mem_transverseInvariantOrderIso_iff ha hex hD hq he hu hf hx hb c hw S z).symm
  · intro z
    rw [← (L).mem_chart_iff_mem_range 0, ← SetLike.mem_coe (p := (L).chart 0),
      coe_transverseLattices_chart, ite_eq_left rfl]
    rfl
  · intro z
    rw [← (L).mem_chart_iff_mem_range 1, ← SetLike.mem_coe (p := (L).chart 1),
      coe_transverseLattices_chart, ite_eq_right one_ne_zero]
    simp only [Set.mem_ofPred_eq, not_lt, fun i ↦ le_iff_lt_or_eq (a := x (v i)) (b := 0), hb,
      or_false]
  · exact fun i hi ↦ neg_pos.mpr (lt_of_le_of_ne (not_lt.mp hi) (hb i))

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

end QPainleve.IntegralTorus
