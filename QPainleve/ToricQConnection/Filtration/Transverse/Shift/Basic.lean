/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Transverse.Connection.Basic
public import QPainleve.ToricQConnection.Filtration.Transverse.Shift.Lattices

/-!
# The transverse shift on the projective line

The pullback of the bundle at a cut is canonically isomorphic, given a
complementary character, to the bundle at the translated cut. On the torus
the inverse agrees with the connection at the original cut.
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
local notation "F" => AlgHom.projectionShift a hy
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
    (a.bijective_projectionShift hy).injective).mpr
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
    AlgHom.projectionShift_apply]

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
    AlgHom.projectionShift_apply]

local notation "A" => transverseConnection ha hex hD hq he hu hf hp hx hb c hy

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

end QPainleve.IntegralTorus
