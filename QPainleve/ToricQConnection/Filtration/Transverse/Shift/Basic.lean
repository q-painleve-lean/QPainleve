/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Transverse.Cohomology
public import QPainleve.ToricQConnection.Filtration.Transverse.Shift.Lattices
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.Linearization

/-!
# The transverse shift on the projective line

The pullback of the bundle at a cut is canonically isomorphic, given a
complementary character, to the bundle at the translated cut. On the torus
the same construction at the original cut yields the difference connection
by inverting the linearization.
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

variable {y : Dual ℤ N} (hy : y (o.transverse h x) = 1)

local notation "L(" e ")" => transverseLattices ha hex hD hq he hu hf hp hx hb e
local notation "X" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom a))
  (Orientation.projectionX o h q x)
local notation "act" => Module.compHom M (AlgHom.toRingHom (laurentEval (R := R) X))
local notation "F" => projectionShift a hy
local notation "c'" => fun i ↦ c i + y (v i)
local notation "E(" e ")" => ObjectProperty.FullSubcategory.obj
  (transverseBundle ha hex hD hq he hu hf hp hx hb e)
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)
local notation "σE" => Functor.obj (pullback (Iso.hom (qShift R q))) E(c)
local notation "σ" => qShiftTorusSections R q E(c)

attribute [local instance] Scheme.algebraOfOver

open scoped TorusAtZero

private theorem existsUnique_transverseShiftIso :
    letI := act
    ∃! φ : σE ≅ E(c'), φ.hom.appₗ U = L(c).gluedLinearization L(c') F := by
  let := act
  exact (L(c).existsUnique_iso_appₗ_eq_gluedLinearization_iff L(c') F
    (bijective_projectionShift a hy).injective).mpr
      (image_projectionShift_transverseLattices_chart ha hex hD hq he hu hf hp hx hb c hy)

local notation "H" => existsUnique_transverseShiftIso ha hex hD hq he hu hf hp hx hb c hy

/-- The pullback at `c` is the bundle at the translated cut. -/
def transverseShiftIso : σE ≅ E(c') := (H).choose

local notation "e" => transverseShiftIso ha hex hD hq he hu hf hp hx hb c hy

@[simp] theorem transverseShiftIso_hom_appₗ :
    letI := act
    (e).hom.appₗ U = L(c).gluedLinearization L(c') F := (H).choose_spec.1

@[simp] theorem gluedLaurentEquiv_transverseShiftIso_hom_app (z : Γ(E(c), U)) :
    letI := act
    L(c').gluedLaurentEquiv ((e).hom.app U (σ z)) =
      a (of (ofAdd y)) (L(c).gluedLaurentEquiv z) := by
  let := act
  rw [← Hom.coe_appₗ, transverseShiftIso_hom_appₗ,
    PolynomialLattices.gluedLaurentEquiv_gluedLinearization_qShiftTorusSections,
    projectionShift_apply]

/-- The shift isomorphism is determined by the complementary character acting
on Laurent sections. -/
theorem eq_transverseShiftIso_iff (φ : σE ≅ E(c')) :
    letI := act
    φ = e ↔ ∀ z, L(c').gluedLaurentEquiv (φ.hom.app U (σ z)) =
      a (of (ofAdd y)) (L(c).gluedLaurentEquiv z) := by
  let := act
  constructor
  · rintro rfl
    exact gluedLaurentEquiv_transverseShiftIso_hom_app ha hex hD hq he hu hf hp hx hb c hy
  intro hφ
  apply (H).choose_spec.2
  ext s
  obtain ⟨z, rfl⟩ := (bijective_qShiftTorusSections R q E(c)).surjective s
  apply L(c').gluedLaurentEquiv.injective
  rw [Hom.coe_appₗ, hφ,
    PolynomialLattices.gluedLaurentEquiv_gluedLinearization_qShiftTorusSections,
    projectionShift_apply]

/-- At the original cut, invert the linearization on the torus. This applies
both to the untwisted cut and to the one shifted at infinity. -/
def transverseConnection : Γ(E(c), U) ≃ₗ[Γ(projectiveLine R, U)] Γ(σE, U) :=
  letI := act
  L(c).gluedConnection L(c) F (bijective_projectionShift a hy)

local notation "A" => transverseConnection ha hex hD hq he hu hf hp hx hb c hy

theorem transverseConnection_def :
    letI := act
    A = L(c).gluedConnection L(c) F (bijective_projectionShift a hy) := by rfl

theorem transverseConnection_symm_apply (z : Γ(σE, U)) :
    letI := act
    (A).symm z = L(c).gluedLinearization L(c) F z := by
  let := act
  exact L(c).gluedConnection_symm_apply L(c) F (bijective_projectionShift a hy) z

/-- Recover the given character operator as `A⁻¹ σ`. -/
@[simp] theorem gluedLaurentEquiv_transverseConnection_symm_qShiftTorusSections (z : Γ(E(c), U)) :
    letI := act
    L(c).gluedLaurentEquiv ((A).symm (σ z)) =
      a (of (ofAdd y)) (L(c).gluedLaurentEquiv z) := by
  let := act
  rw [transverseConnection_symm_apply,
    PolynomialLattices.gluedLaurentEquiv_gluedLinearization_qShiftTorusSections,
    projectionShift_apply]

theorem transverseConnection_apply_eq_iff (z w : Γ(E(c), U)) :
    letI := act
    A z = σ w ↔ L(c).gluedLaurentEquiv z = a (of (ofAdd y)) (L(c).gluedLaurentEquiv w) := by
  let := act
  rw [← projectionShift_apply a hy]
  exact L(c).gluedConnection_apply_eq_iff L(c) F (bijective_projectionShift a hy) z w

/-- On the translated cut the inverse of the global isomorphism agrees with
the connection via the identity of the two Laurent modules. -/
theorem transverseShiftIso_inv_app (z : Γ(E(c'), U)) :
    letI := act
    (e).inv.app U z = A (L(c).gluedLaurentEquiv.symm (L(c').gluedLaurentEquiv z)) := by
  let := act
  obtain ⟨w, hw⟩ := (bijective_qShiftTorusSections R q E(c)).surjective ((e).inv.app U z)
  rw [← hw, eq_comm, transverseConnection_apply_eq_iff, LinearEquiv.apply_symm_apply,
    ← gluedLaurentEquiv_transverseShiftIso_hom_app ha hex hD hq he hu hf hp hx hb c hy, hw]
  simp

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
      projectionShift a hy' (L(c).gluedLaurentEquiv w) := by
    unfold B
    rw [gluedLaurentEquiv_transverseConnection_symm_qShiftTorusSections, projectionShift_apply]
  rw [hw, projectionShift_add_smul a hy, ← mul_smul, ← T_add, neg_add_cancel, T_zero, one_smul,
    projectionShift_apply]

end QPainleve.IntegralTorus
