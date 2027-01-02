/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Transverse.Bundle
public import QPainleve.Algebra.QuantumTorus.Projection.Action
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.Linearization.Basic

/-! # The transverse difference connection on the torus at a fixed cut -/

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

variable {y : Dual ℤ N} (hy : y (o.transverse h x) = 1)

local notation "L(" e ")" => transverseLattices ha hex hD hq he hu hf hp hx hb e
local notation "X" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom a))
  (Orientation.projectionX o h q x)
local notation "act" => Module.compHom M (AlgHom.toRingHom (laurentEval (R := R) X))
local notation "F" => AlgHom.projectionShift a hy
local notation "E(" e ")" => ObjectProperty.FullSubcategory.obj
  (transverseBundle ha hex hD hq he hu hf hp hx hb e)
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)
local notation "σE" => Functor.obj (pullback (Iso.hom (qShift R q))) E(c)
local notation "σ" => qShiftTorusSections R q E(c)

attribute [local instance] Scheme.algebraOfOver

open scoped TorusAtZero

/-- At the original cut, invert the linearization on the torus. This applies
both to the untwisted cut and to the one shifted at infinity. -/
def transverseConnection : Γ(E(c), U) ≃ₗ[Γ(projectiveLine R, U)] Γ(σE, U) :=
  letI := act
  L(c).gluedConnection L(c) F (a.bijective_projectionShift hy)

local notation "A" => transverseConnection ha hex hD hq he hu hf hp hx hb c hy

theorem transverseConnection_def :
    letI := act
    A = L(c).gluedConnection L(c) F (a.bijective_projectionShift hy) := by rfl

theorem transverseConnection_symm_apply (z : Γ(σE, U)) :
    letI := act
    (A).symm z = L(c).gluedLinearization L(c) F z := by
  let := act
  exact L(c).gluedConnection_symm_apply L(c) F (a.bijective_projectionShift hy) z

/-- Recover the given character operator as `A⁻¹ σ`. -/
@[simp] theorem gluedLaurentEquiv_transverseConnection_symm_qShiftTorusSections (z : Γ(E(c), U)) :
    letI := act
    L(c).gluedLaurentEquiv ((A).symm (σ z)) =
      a (of (ofAdd y)) (L(c).gluedLaurentEquiv z) := by
  let := act
  rw [transverseConnection_symm_apply,
    PolynomialLattices.gluedLaurentEquiv_gluedLinearization_qShiftTorusSections,
    AlgHom.projectionShift_apply]

theorem transverseConnection_apply_eq_iff (z w : Γ(E(c), U)) :
    letI := act
    A z = σ w ↔ L(c).gluedLaurentEquiv z = a (of (ofAdd y)) (L(c).gluedLaurentEquiv w) := by
  let := act
  rw [← AlgHom.projectionShift_apply a hy]
  exact L(c).gluedConnection_apply_eq_iff L(c) F (a.bijective_projectionShift hy) z w

/-- The inverse linearization is characterized by its difference operator. -/
theorem eq_transverseConnection_iff
    (B : Γ(E(c), U) ≃ₗ[Γ(projectiveLine R, U)] Γ(σE, U)) :
    letI := act
    B = A ↔ ∀ z, L(c).gluedLaurentEquiv (B.symm (σ z)) =
      a (of (ofAdd y)) (L(c).gluedLaurentEquiv z) := by
  let := act
  constructor
  · rintro rfl
    exact gluedLaurentEquiv_transverseConnection_symm_qShiftTorusSections
      ha hex hD hq he hu hf hp hx hb c hy
  intro hB
  apply LinearEquiv.symm_bijective.injective
  ext z
  obtain ⟨w, rfl⟩ := (bijective_qShiftTorusSections R q E(c)).surjective z
  apply L(c).gluedLaurentEquiv.injective
  rw [hB, gluedLaurentEquiv_transverseConnection_symm_qShiftTorusSections]

/-- Replacing `y` by `y + k x` changes the connection by precomposition
with `T^(-k)`. This is the inverse form of the left factor `T^k` in the shift. -/
theorem transverseConnection_add_smul (k : ℤ) (z : Γ(E(c), U)) :
    transverseConnection ha hex hD hq he hu hf hp hx hb c
      (show (y + k • x) (o.transverse h x) = 1 by simp [hy]) z =
      A ((T (-k) : R[T;T⁻¹]) • z) := by
  let := act
  have hy' : (y + k • x) (o.transverse h x) = 1 := by simp [hy]
  let B := transverseConnection ha hex hD hq he hu hf hp hx hb c hy'
  obtain ⟨w, rfl⟩ := ((B.symm.surjective).comp
    (bijective_qShiftTorusSections R q E(c)).surjective) z
  change B (B.symm (σ w)) = A ((T (-k) : R[T;T⁻¹]) • B.symm (σ w))
  rw [LinearEquiv.apply_symm_apply, eq_comm, transverseConnection_apply_eq_iff,
    LinearEquiv.map_smul]
  have hw : L(c).gluedLaurentEquiv (B.symm (σ w)) =
      a.projectionShift hy' (L(c).gluedLaurentEquiv w) := by
    unfold B
    rw [gluedLaurentEquiv_transverseConnection_symm_qShiftTorusSections,
      AlgHom.projectionShift_apply]
  rw [hw, a.projectionShift_add_smul hy, ← mul_smul, ← T_add, neg_add_cancel, T_zero, one_smul,
    AlgHom.projectionShift_apply]

end QPainleve.IntegralTorus
