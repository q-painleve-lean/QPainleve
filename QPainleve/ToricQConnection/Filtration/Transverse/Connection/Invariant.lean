/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.DifferenceConnection.LineTwist
public import QPainleve.ToricQConnection.Filtration.Transverse.InvariantDegree

/-! # The transverse invariant correspondence after twisting -/

public noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open LinearMap Module Submodule LaurentPolynomial
open scoped TensorProduct
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti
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
variable {w : N} (hw : x w = 1)

open FiniteLocallyFreeSheaf

variable (B : RationalDifferenceConnection (qShift R q))
    (hr : B.bundle.rank (genericPoint (projectiveLine R)) = 1)

local notation "D" => transverseRationalConnection ha hex hD hq he hu hf hx hb c hw
local notation "K" => Scheme.functionField (projectiveLine R)
local notation "V" => ModuleCat.carrier (ObjectProperty.FullSubcategory.obj
  (Functor.obj (genericFiber (projectiveLine R)) (RationalDifferenceConnection.bundle (B ⊗ D))))
local notation "T" => genericFiberTensorOrderIso E(c) hr
local notation "e" => transverseInvariantOrderIso ha hex hD hq he hu hf hx hb c hw

/-- After a line twist the invariant subspaces of the rationalized connection
are precisely the twists of the localizations of invariant submodules. -/
def twistedInvariantOrderIso :
    InvariantSubmodule a ≃o
      {W : Submodule K V // Set.MapsTo (B ⊗ D).toFrobeniusModule.obj.frobenius W W} := by
  refine (e).trans { toEquiv := (T).toEquiv.subtypeEquiv ?_, map_rel_iff' := ?_ }
  · intro W
    erw [RationalDifferenceConnection.mapsTo_frobenius_genericFiberTensorOrderIso_iff B D hr W]
    erw [transverseRationalConnection_frobenius]
    exact Iff.rfl
  · intro W Z
    exact (T).map_rel_iff

local notation "t" => twistedInvariantOrderIso ha hex hD hq he hu hf hx hb c hw B hr

@[simp↓] theorem twistedInvariantOrderIso_apply (S : InvariantSubmodule a) :
    (t S).val = (T) (e S).val := by rfl

local notation "G" => genericFiber (projectiveLine R)
local notation "L" => transverseLattices ha hex hD hq he hu hf
  (fun _ ↦ Module.Projective.of_free) hx hb c
local notation "monomialX" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom a))
  (Orientation.projectionX o h q x)
local notation "act" => Module.compHom M (AlgHom.toRingHom (laurentEval (R := R) monomialX))

open scoped TorusAtZero

/-- Contract an invariant subspace along the generic section map. Any
nonzero vector in the generic line gives the same membership test. -/
theorem mem_twistedInvariantOrderIso_symm_iff
    (W : {W : Submodule K V // Set.MapsTo (B ⊗ D).toFrobeniusModule.obj.frobenius W W})
    {b : ((G).obj B.bundle).obj} (hb' : b ≠ 0) (m : M) :
    letI := act
    m ∈ ((t).symm W).val ↔
      (μ (G) B.bundle E(c)).hom.hom (b ⊗ₜ[K] (L).toGenericFiber m) ∈ W.val := by
  let := act
  obtain ⟨U, rfl⟩ := (t).surjective W
  rw [OrderIso.symm_apply_apply, twistedInvariantOrderIso_apply]
  exact ((μ_tmul_mem_genericFiberTensorOrderIso_iff hr (e U).val hb'
    ((L).toGenericFiber m)).trans
      (mem_transverseInvariantOrderIso_iff ha hex hD hq he hu hf hx hb c hw U m)).symm

/-- The inverse-image test characterizes the correspondence without
choosing a frame of the twist. -/
theorem twistedInvariantOrderIso_eq_iff (S : InvariantSubmodule a)
    (W : {W : Submodule K V // Set.MapsTo (B ⊗ D).toFrobeniusModule.obj.frobenius W W})
    {b : ((G).obj B.bundle).obj} (hb' : b ≠ 0) :
    letI := act
    t S = W ↔ ∀ m : M,
      (μ (G) B.bundle E(c)).hom.hom (b ⊗ₜ[K] (L).toGenericFiber m) ∈ W.val ↔ m ∈ S.val := by
  let := act
  rw [← (t).symm.injective.eq_iff, OrderIso.symm_apply_apply, eq_comm, Subtype.ext_iff,
    Submodule.ext_iff]
  exact forall_congr' fun m ↦ iff_congr
    (mem_twistedInvariantOrderIso_symm_iff ha hex hD hq he hu hf hx hb c hw B hr W hb' m) Iff.rfl

local notation "hX" => le_of_eq (Scheme.IsCurveOver.topologicalKrullDim_eq_one
  (X := projectiveLine R) R)

variable (hv : Function.Injective v) (S : InvariantSubmodule a)

include hv in
/-- Each cut and each submodule, including zero and the whole module,
give the same rank correction. A degree-one twist cancels it. -/
theorem degree_saturatedSubbundle_twistedInvariantOrderIso :
    FiniteLocallyFreeSheaf.degree R ((B ⊗ D).bundle.saturatedSubbundle (t S).val hX) =
      diagonalIndex (fun i ↦ P i (c i)) S.val +
        finrank K (e S).val * (FiniteLocallyFreeSheaf.degree R B.bundle - 1) := by
  rw [twistedInvariantOrderIso_apply]
  erw [degree_saturatedSubbundle_genericFiberTensorOrderIso hX (e S).val R hr,
    diagonalIndex_eq_degree_add_finrank_transverse ha hex hD hq he hu hf hx hb c hw hv S]
  rw [mul_sub, mul_one]
  abel

end QPainleve.IntegralTorus
