/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module


public import QPainleve.ToricQConnection.Filtration.Transverse.Cohomology
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Cohomology.Basic
import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Cohomology.FinitePresentation
import QPainleve.AlgebraicGeometry.Modules.Flat.LocallyFree
import QPainleve.Order.Int

/-!
# Universal vanishing for the transverse bundles

The reference cut is part of the filtered presentation. Lowering its
bounds preserves simultaneous approximation. This gives a single bound
for every change of coefficients, including non-flat changes.
-/

public noncomputable section

open scoped TensorProduct
open CategoryTheory Function Module Submodule AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.projectiveLine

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

local notation "B(" l ")" => transverseBundle ha hex hD hq he hu hf hp hx hb l
local notation "E(" l ")" => ObjectProperty.FullSubcategory.obj B(l)
local notation "π" => projectiveLine R ↘ Spec (CommRingCat.of R)
local notation "g(" S ")" => baseChangeProjection R S
local notation "H(" S ")" => IsPullback.toCommSq (isPullback_baseChangeProjection R S)

/-- At any surjective cut, global sections are finite projective, their
canonical comparison is bijective, and first cohomology vanishes after
arbitrary scalar extension. -/
theorem transverseBundle_cohomology_baseChange
    (hs : Surjective (filtrationDiagonal P c)) :
    Module.Finite R (Cohomology E(c) 0) ∧ Module.Projective R (Cohomology E(c) 0) ∧
      ∀ (S : Type u) [CommRing S] [Algebra R S],
        Bijective (cohomologyBaseChange H(S) E(c) 0) ∧
        Subsingleton (Cohomology ((Scheme.Modules.pullback g(S)).obj E(c)) 1) := by
  have h₁ := (surjective_filtrationDiagonal_iff_cohomologyOne
    ha hex hD hq he hu hf hp hx hb c).mp hs
  have := finitePresentation_cohomology_zero_of_subsingleton_cohomology_one R B(c)
  obtain ⟨hf, hbc⟩ := flat_and_bijective_cohomologyBaseChange_zero R E(c)
    (isFlatOver_of_isFiniteLocallyFree π (B(c)).property) h₁
  exact ⟨inferInstance, Module.Flat.projective_of_finitePresentation, fun S _ _ ↦
    ⟨hbc S, subsingleton_cohomology_one_pullback_baseChangeProjection R E(c) h₁ S⟩⟩

variable (hs : Surjective (filtrationDiagonal P c)) (S : Type u) [CommRing S] [Algebra R S]

/-- At a surjective cut the intersection over the original ring computes
global sections after base change. -/
def intersectionStepBaseChangeEquiv :
    S ⊗[R] intersectionStep P c ≃ₗ[S]
      Cohomology ((Scheme.Modules.pullback g(S)).obj E(c)) 0 :=
  LinearEquiv.baseChange R S _ _
    (cohomologyZeroEquivIntersectionStep ha hex hD hq he hu hf hp hx hb c).symm ≪≫ₗ
    LinearEquiv.ofBijective (cohomologyBaseChange H(S) E(c) 0)
      ((transverseBundle_cohomology_baseChange ha hex hD hq he hu hf hp hx hb c hs).2.2 S).1

@[simp] theorem intersectionStepBaseChangeEquiv_tmul (s : S) (y : intersectionStep P c) :
    intersectionStepBaseChangeEquiv ha hex hD hq he hu hf hp hx hb c hs S (s ⊗ₜ[R] y) =
      s • (g(S)).cohomologyPullback E(c) 0
        ((cohomologyZeroEquivIntersectionStep ha hex hD hq he hu hf hp hx hb c).symm y) := by
  rw [intersectionStepBaseChangeEquiv, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul,
    LinearEquiv.ofBijective_apply, cohomologyBaseChange_tmul]

/-- One bound works for every algebra over the given base. It depends
on the reference cut and need not be uniform in the family. -/
theorem exists_forall_subsingleton_cohomologyOne_pullback :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ (A : Type u) [CommRing A] [Algebra R A],
      Subsingleton (Cohomology ((Scheme.Modules.pullback g(A)).obj E(fun _ ↦ -(m : ℤ))) 1) := by
  obtain ⟨m₀, hm₀⟩ := Int.exists_uniform_lower d
  refine ⟨m₀, fun m hm A _ _ ↦ ?_⟩
  have hc : (fun _ ↦ -(m : ℤ)) ≤ d :=
    fun i ↦ le_trans (neg_le_neg (Int.ofNat_le.mpr hm)) (hm₀ i)
  exact subsingleton_cohomology_one_pullback_baseChangeProjection R _
    (subsingleton_cohomologyOne_of_le ha hex hD hq he hu hf hp hx hb _ hc) A

end QPainleve.IntegralTorus
