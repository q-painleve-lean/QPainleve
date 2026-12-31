/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Action
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.BaseChange
public import QPainleve.AlgebraicGeometry.Cohomology.Twist.Bilinear

/-!
# Bilinear tests for isomorphisms on the projective line

The parameters may satisfy linear equations. A common high twist makes the
action of a family of morphisms on all solutions over all test algebras
the scalar extension of one bilinear map on the ambient variables.
-/

public section

open CategoryTheory CategoryTheory.CommSq MonoidalCategory TensorProduct AlgebraicGeometry Filter
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable {R : Type u} [CommRing R] {E F : FiniteLocallyFreeSheaf (projectiveLine R)}
    {P : Type u} {Q : Type*} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    [Module.Finite R P] [Module.Projective R P] [Module.Projective R Q]

local notation "G(" S ")" => pullback (baseChangeProjection R S)
local notation "H(" S ")" => IsPullback.toCommSq (isPullback_baseChangeProjection R S)
local notation "𝒪(" n ")" =>
  Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) n

/-- On all sufficiently high twists, the action of a homogeneous family of
bundle maps compatible with scalar extension has a bilinear representative.
An isomorphism acts bijectively without any rank condition. In the other
direction, surjectivity suffices if the source rank is at most the target rank. -/
theorem eventually_exists_baseChange₂_eq_pullbackTwistedCohomologyMap
    (d : P →ₗ[R] Q)
    (e : ∀ (S : Type u) [CommRing S] [Algebra R S],
      LinearMap.ker (d.baseChange S) → ((G(S)).obj E.obj ⟶ (G(S)).obj F.obj))
    (hn : ∀ (S T : Type u) [CommRing S] [Algebra R S] [CommRing T] [Algebra R T]
      [Algebra S T] [IsScalarTower R S T] (x : LinearMap.ker (d.baseChange S))
      (y : LinearMap.ker (d.baseChange T)),
      y.val = (IsScalarTower.toAlgHom R S T).toLinearMap.rTensor P x.val →
      let w := baseChangeProjection_comp_baseChangeProjection R S T
      modulesPullHom (e S x) (baseChangeProjection S T) (baseChangeProjection R T)
        (baseChangeProjection R T) w w = e T y)
    (hs : ∀ (S : Type u) [CommRing S] [Algebra R S] (s : S) x, e S (s • x) = s • e S x) :
    ∀ᶠ n : ℤ in atTop,
      let V := Cohomology (E.obj ⊗ 𝒪(n)) 0
      let W := Cohomology (F.obj ⊗ 𝒪(n)) 0
      Module.Finite R V ∧ Module.Projective R V ∧ Module.Finite R W ∧ Module.Projective R W ∧
      ∃ b : P →ₗ[R] V →ₗ[R] W, ∀ (S : Type u) [CommRing S] [Algebra R S],
        ∃ hF : Function.Bijective (cohomologyBaseChange H(S) (F.obj ⊗ 𝒪(n)) 0),
        Function.Injective (pullbackTwistedCohomologyMap (M := E.obj) H(S) 𝒪(n) 0 hF) ∧
        ∀ x : LinearMap.ker (d.baseChange S),
          b.baseChange₂ S x.val = pullbackTwistedCohomologyMap H(S) 𝒪(n) 0 hF (e S x) ∧
          (IsIso (e S x) → Function.Bijective (b.baseChange₂ S x.val)) ∧
          ((∀ y, E.rank (baseChangeProjection R S y) ≤ F.rank (baseChangeProjection R S y)) →
            Function.Surjective (b.baseChange₂ S x.val) → IsIso (e S x)) := by
  filter_upwards [eventually_injective_pullbackTwistedCohomologyMap_and_isIso_iff R E F]
    with n hn'
  obtain ⟨h₀, h₁, h₂, h₃, ha⟩ := hn'
  choose hF hd using fun (S : Type u) [CommRing S] [Algebra R S] ↦ (ha S).2
  obtain ⟨b, hb⟩ := exists_baseChange₂_eq_pullbackTwistedCohomologyMap
    (M := E.obj) (N := F.obj) d (Y := fun S ↦ projectiveLine S)
    (g := fun S ↦ baseChangeProjection R S) (fun S ↦ H(S)) 𝒪(n) 0
    (fun S ↦ hF S) (fun S ↦ e S) (by
      intro S T φ
      let : Algebra S T := φ.hom.toRingHom.toAlgebra
      have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun r ↦ (φ.hom.commutes r).symm
      exact ⟨baseChangeProjection S T, baseChangeProjection_comp_baseChangeProjection R S T,
        (isPullback_baseChangeProjection S T).toCommSq, fun x ↦ hn S T x _ rfl⟩)
    (fun S ↦ hs S)
  refine ⟨h₀, h₁, h₂, h₃, b, fun S _ _ ↦ ⟨hF S, (hd S).1, fun x ↦ ?_⟩⟩
  have hx : b.baseChange₂ S x.val = pullbackTwistedCohomologyMap H(S) 𝒪(n) 0 (hF S) (e S x) :=
    hb (CommAlgCat.of R S) x
  refine ⟨hx, ?_⟩
  rw [hx]
  exact ⟨fun _ ↦ bijective_pullbackTwistedCohomologyMap_of_isIso H(S) 𝒪(n) 0 (ha S).1 (hF S) _,
    fun hr ↦ ((hd S).2 hr _).mpr⟩

end TauCeti.AlgebraicGeometry.projectiveLine
