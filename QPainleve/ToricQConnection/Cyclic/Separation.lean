/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Step.Basic
public import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Separation

/-!
# Detecting the common kernel at one cyclic end

The degree parameter in a cyclic factor need not itself be Laurent
linear. Full periods contain arbitrarily deep coordinate translates.
This suffices to detect the common kernel, even after changing the
coefficient ring.
-/

public section

open scoped LaurentSeries PowerSeries LaurentPolynomial Pointwise
open TauCeti.LaurentSeries LinearEquiv Submodule

namespace QPainleve.ToricQConnection

section

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [Module R⟦X⟧ M]
    [Module R⸨X⸩ M] [IsScalarTower R R⟦X⟧ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M]
    {z F : M ≃ₗ[R] M} {p : Rˣ} {m : ℕ} {a u v : ℤ} {L : Submodule R⟦X⟧ M}

/-- The degree corresponding to any signed number of periods gives
the same lattice as the corresponding power of the local variable. -/
theorem zpow_smul_restrictScalars_of_turn
    (hz : ∀ x : M, z x = (unitX : R⸨X⸩ˣ) • x)
    (h : F * z = smulOfUnit p * z * F) (hb : (m : ℤ) * u + a * v = 1)
    (ht : (z ^ (-a) * F ^ (m : ℤ)) • L.restrictScalars R = L.restrictScalars R) (n : ℤ) :
    (z ^ u * F ^ v) ^ ((m : ℤ) * n) • L.restrictScalars R =
      ((unitX : R⸨X⸩ˣ) ^ n • L).restrictScalars R := by
  have he := MonomialFiber.ordered_smul (smulOfUnit_commute p z) (smulOfUnit_commute p F)
    h (smulOfUnit_smul p _) hb ht n 0
  rw [zpow_zero, mul_one, mul_zero, add_zero] at he
  rw [← he]
  have := IsScalarTower.to₁₃₄ R R⟦X⟧ R⸨X⸩ M
  have heq : z = DistribMulAction.toModuleAut R M (unitX : R⸨X⸩ˣ) := LinearEquiv.ext hz
  rw [heq, ← map_zpow]
  exact smul_restrictScalars_of_forall _ ((unitX : R⸨X⸩ˣ) ^ n) (fun _ ↦ rfl) _

end

variable {R W ι : Type*} [CommSemiring R] [AddCommMonoid W] [Module R W]
    [Module R[T;T⁻¹] W] [IsScalarTower R R[T;T⁻¹] W] [Module.Projective R[T;T⁻¹] W]
    [Finite ι] {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    [∀ i, Module R⸨X⸩ (M i)] [∀ i, Module R[T;T⁻¹] (M i)]
    [∀ i, IsScalarTower R[T;T⁻¹] R⸨X⸩ (M i)] [∀ i, Module R⟦X⟧ (M i)]
    [∀ i, IsScalarTower R⟦X⟧ R⸨X⸩ (M i)] [∀ i, IsScalarTower R R⟦X⟧ (M i)]
    {f : W →ₗ[R[T;T⁻¹]] ∀ i, M i} {L : ∀ i, Submodule R⟦X⟧ (M i)}
    {z F : ∀ i, M i ≃ₗ[R] M i} {p : ι → Rˣ} {m : ι → ℕ} {a u v : ι → ℤ}

/-- All stages at one end have zero common intersection after arbitrary
base change. It suffices to test a cofinal set of degrees in each ray,
and each tested submodule may impose additional conditions. -/
theorem iInf_iInf_baseChange_eq_bot_of_cyclic
    (hf : IsBaseChange R⸨X⸩ f) (hL : ∀ i, (L i).FG)
    (hz : ∀ i (x : M i), z i x = (unitX : R⸨X⸩ˣ) • x)
    (h : ∀ i, F i * z i = smulOfUnit (p i) * z i * F i)
    (hc : ∀ i, HasCyclicStep (z i) (F i) (m i) (a i) (u i) (v i) ((L i).restrictScalars R))
    (S : Type*) [Semiring S] [Algebra R S] {J : ι → Type*} (P : ∀ i, J i → Submodule R W)
    {k : ∀ i, J i → ℤ} (hk : ∀ i n, ∃ j, n ≤ k i j)
    (hp : ∀ i j, ∀ w ∈ P i j,
      f w i ∈ (z i ^ u i * F i ^ v i) ^ k i j • (L i).restrictScalars R) :
    ⨅ i, ⨅ j, (P i j).baseChange S = ⊥ := by
  refine hf.iInf_iInf_baseChange_eq_bot_of_laurentSeries hL P ?_ S
  intro i n
  obtain ⟨j, hj⟩ := hk i (m i * n)
  have he := (hc i).antitone hj
  dsimp only at he
  rw [zpow_smul_restrictScalars_of_turn (hz i) (h i) (hc i).bezout (hc i).turn n] at he
  exact ⟨j, fun w hw ↦ he (hp i j w hw)⟩

end QPainleve.ToricQConnection
