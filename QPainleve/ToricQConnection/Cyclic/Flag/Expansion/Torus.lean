/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module


public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Descent
public import QPainleve.ToricQConnection.Cyclic.Step.Expansion
public import QPainleve.AlgebraicGeometry.DifferenceConnection.Torus.Expansion

/-!
# Reconstruction of one ordered end from the torus connection

Fix a projection on the punctured module and a decreasing chain of
projective lattices with the two prescribed translations on sections.
The connection determines the factor operator. One ordered scalar
flag on the sections determines its complete cyclic end flag.
-/

public noncomputable section

open scoped PowerSeries LaurentSeries Pointwise
open AlgebraicGeometry CategoryTheory LaurentPolynomial Submodule
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.LaurentSeries QPainleve.LaurentSeries
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine

open QPainleve.IntegralTorus

namespace QPainleve.ToricQConnection

universe u

variable (R : Type u) [CommRing R]

local notation "P" => projectiveLine R
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)

attribute [local instance] Scheme.algebraOfOver sectionsBaseModule

open scoped TorusAtZero

variable (q : Rˣ) (i : Fin 2) {M : (projectiveLine R).Modules}

local notation "σ" => Iso.hom (qShift R q)
local notation "S(" X ")" => Functor.obj (pullback σ) X
local notation "p" => ite (i = 0) q q⁻¹
local notation "ε" => ite (i = 0) (1 : ℤ) (-1)
attribute [local instance] isScalarTower_of_powerSeries

variable {A : Type*} [AddCommGroup A] [Module R A] [Module R⟦X⟧ A] [Module R⸨X⸩ A]
    [IsScalarTower R R⟦X⟧ A] [IsScalarTower R⟦X⟧ R⸨X⸩ A]
    {π : torusExpansionModule R M i →ₗ[R⸨X⸩] A} (hp : Function.Surjective π)
    (L : ℤ → ProjectiveLattice R⟦X⟧ R⸨X⸩ A) {m : ℕ} {a : ℤ}

local notation "j" => π ∘ torusExpansion R M i
local notation "offset" => ite (i = 0) (0 : ℤ) (m : ℤ)
local notation "cut(" n ")" =>
  Submodule.restrictScalars R (ProjectiveLattice.toSubmodule (L n))

local notation "g(" α ")" => Subtype.val (qShiftTorusConnectionEquiv R q M M α)
local notation "B(" α ")" => Subtype.val (torusOperatorsEquiv R q M α)

include hp in
/-- Given the two global shift formulas, a single graded test is equivalent
to the existence of a unique compatible factor operator and a unique
ordered flag inducing the test and the entire prescribed chain. -/
theorem isScalarFlag_iff_existsUnique_cyclicEndFlag
    (α : Γ(M, U) ≃ₗ[Γ(P, U)] Γ(S(M), U))
    (hm : 0 < m) (ha : Antitone L) {u v : ℤ} (hb : (m : ℤ) * u + a * v = 1)
    (hx : ∀ n x, j x ∈ L n ↔ j (torusCoordinateAlgEquiv R i (T 1) • x) ∈ L (n + m))
    (h : ∀ n x, j x ∈ L n ↔ j (g(α) x) ∈ L (n + a))
    (f : Γ(M, U) →ₗ[R] A) (hf : ∀ x, j x = f x)
    {r : ℕ} (t : Fin r → Rˣ) (d : Fin r → ℕ) (n : ℤ)
    (C : Fin (r + 1) → Submodule R Γ(M, U)) :
    IsScalarFlag ((B(α)).lift (Z q (-a, (m : ℤ) * ε))) (fun l ↦ (↑(q ^ n) : R) * ↑(t l)) d
      ((cut(n + 1)).comap f) ((cut(n)).comap f) C ↔
      ∃! F : A ≃ₗ[R] A, Function.Semiconj j (fun x ↦ g(α) x) F ∧
        ∃! D : CyclicEndFlag p F m a (fun l ↦ ↑(t l ^ ε)) d (L (-offset)),
          D.expansionStep f (n + offset) = C ∧
            ∀ l, D.lattice (l + offset) (Fin.last r) = L l := by
  have hg := (qShiftTorusConnectionEquiv R q M M α).property
  obtain ⟨F, ⟨hF, hcomm, hc, ht⟩, _⟩ :=
    (forall_mem_torusExpansion_iff_existsUnique_hasCyclicStep R q i hp L g(α)
      hg.surjective ha hb (-offset)).mp ⟨hx, h⟩
  have hi := mem_intertwiners_torusOperatorsEquiv_and_span_eq_top_iff R q i α hF f
  let ρ := ((TauCeti.LaurentSeries.rescale p).toRingEquiv : R⸨X⸩ →+* R⸨X⸩)
  have hπ : Function.Semiconj π (semilinearTorusExpansion R q i g(α)) F := by
    let u' : A →ₛₗ[ρ] A := { F.toAddEquiv.toAddMonoidHom with map_smul' := hF }
    exact (semiconj_semilinearTorusExpansion_iff R q i g(α) u' π).mpr hcomm
  obtain ⟨hB, hsp⟩ := hi.mpr ⟨π, ⟨⟨hf, hπ⟩, hp⟩,
    fun ψ hψ ↦ (eq_iff_comp_torusExpansion R M i ψ π).mpr
      (fun x ↦ (hψ.1.1 x).trans (hf x).symm)⟩
  rw [CyclicEndFlag.isScalarFlag_iff_existsUnique_expansionStep i L hm hc ht hsp hF hB]
  have heq (G : A ≃ₗ[R] A) (hG : Function.Semiconj j (fun x ↦ g(α) x) G)
      (D : CyclicEndFlag p G m a (fun l ↦ ↑(t l ^ ε)) d (L (-offset))) : G = F :=
    eq_of_comp_torusExpansion_eq R i («σ» := ρ) hp D.semilinear hF
      fun x ↦ (hG x).symm.trans (hcomm x)
  constructor
  · intro hD
    refine ⟨F, ⟨hcomm, hD⟩, ?_⟩
    rintro G ⟨hG, D, _, _⟩
    exact heq G hG D
  · rintro ⟨G, ⟨hG, hD⟩, _⟩
    obtain ⟨D, _⟩ := hD.exists
    exact heq G hG D ▸ hD

end QPainleve.ToricQConnection
