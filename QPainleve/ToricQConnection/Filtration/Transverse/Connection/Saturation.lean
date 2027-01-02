/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Transverse.Connection.Rational
public import QPainleve.ToricQConnection.Filtration.Transverse.Connection.Invariant
public import QPainleve.AlgebraicGeometry.DifferenceConnection.ProjectiveLine.Infinity

/-! # Saturated degrees of the reconstructed connection -/

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry Module Submodule TauCeti
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine
open TauCeti.AlgebraicGeometry.RelativeDifferenceConnection
open AlgebraicGeometry.Scheme.Modules

namespace QPainleve.IntegralTorus.RayModule

open scoped QPainleve.IntegralTorus.RayModule

universe u

variable {ι N : Type*} [Finite ι] [AddCommGroup N] [Module.Free ℤ N] {R : Type u}
    [Field R] {o : Orientation ℤ N (Fin 2)} {h : finrank ℤ N = 2} {q : Rˣ} {v : ι → N}
    (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1))
    (hu : ∀ i, IsPrimitive (v i))
    {x y : Dual ℤ N} (hb : ∀ i, x (v i) ≠ 0)
    (hy : y (o.transverse h x) = 1) (c : ι → ℤ)
    {I : (projectiveLine R).IdealSheafData} [Nonempty I.support.compl]
    (hI : I.support.compl =
      Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R 0) ⊓
      Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R 1))
    (X : RayModule.{u, u} o h q v)

local notation "hx" => o.isPrimitive_of_apply_transverse_eq_one h hy
local notation "σ" => qShift R q
local notation "D" => Functor.obj (toRational σ I) (connection hq hu hb hy c hI X)
local notation "hs" => And.left (Exists.choose_spec (exists_cut X))

variable (hv : Function.Injective v)

local notation "K" => Scheme.functionField (projectiveLine R)
local notation "hX" => le_of_eq (Scheme.IsCurveOver.topologicalKrullDim_eq_one
  (X := projectiveLine R) R)
local notation "J" => rationalInfinityLine R q 1
local notation "M" => J ⊗ D
local notation "V" => ModuleCat.carrier (ObjectProperty.FullSubcategory.obj
  (Functor.obj (FiniteLocallyFreeSheaf.genericFiber (projectiveLine R))
    (RationalDifferenceConnection.bundle M)))
local notation "P" => fun i ↦ step X i (c i)
local notation "hr" => rank_rationalInfinityLine R q 1 (genericPoint (projectiveLine R))

local notation "𝒪₋₁" => Proj.twistingSheaf
  (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (-1)

include hv in
/-- Submodules and rational invariant subspaces of the degree-one twist of
the reconstructed connection correspond in order. The induced diagonal
has finite defects. Its index computes both the Euler characteristic of
the saturation twisted down by one and the degree of the saturation. -/
theorem exists_invariantOrderIso_diagonalIndex_eq_degree :
    ∃ e : InvariantSubmodule X.action ≃o
        {W : Submodule K V // Set.MapsTo (M).toFrobeniusModule.obj.frobenius W W},
      ∀ S : InvariantSubmodule X.action,
        let b := LinearMap.pi fun i ↦ ((X.step i (c i)).comap S.val.subtype).mkQ
        let F := (M).bundle.saturatedSubbundle (e S).val hX
        let χ := eulerCharBelow R (projectiveLine R) (F.obj ⊗ 𝒪₋₁) 2
        Module.Finite R (LinearMap.ker b) ∧
        Module.Finite R ((∀ i, S.val ⧸ (X.step i (c i)).comap S.val.subtype) ⧸
          LinearMap.range b) ∧
        diagonalIndex P S.val = χ ∧ χ = FiniteLocallyFreeSheaf.degree R F := by
  obtain ⟨w, hw, he⟩ := o.exists_apply_eq_one_and_intersectionForm_eq h hy
  rw [toRational_connection hq hu hb hy c hI X hw he]
  refine ⟨twistedInvariantOrderIso X.antitone X.exhaustive hs hq X.equivariant hu X.finite
    hx hb c hw J hr, fun S ↦ ?_⟩
  intro b F χ
  have hχ : χ = FiniteLocallyFreeSheaf.degree R F := by
    have rr := finrank_cohomology_tensor_sub
      (F.toFixedRank (x := genericPoint (projectiveLine R)) rfl) (-1)
    rw [← FiniteLocallyFreeSheaf.degree_obj, FiniteLocallyFreeSheaf.toFixedRank_obj,
      neg_add_cancel, mul_zero, add_zero] at rr
    unfold χ
    rw [eulerCharBelow_two]
    exact rr
  obtain ⟨hk, hc, _⟩ := finite_and_diagonalIndex_eq_degree_transverse X.antitone X.exhaustive
    hs hq X.equivariant hu X.finite hx hb c hw hv S
  refine ⟨hk, hc, Eq.trans ?_ hχ.symm, hχ⟩
  unfold F
  erw [degree_saturatedSubbundle_twistedInvariantOrderIso X.antitone X.exhaustive hs hq
    X.equivariant hu X.finite hx hb c hw J hr hv S, degree_rationalInfinityLine]
  simp

end QPainleve.IntegralTorus.RayModule
