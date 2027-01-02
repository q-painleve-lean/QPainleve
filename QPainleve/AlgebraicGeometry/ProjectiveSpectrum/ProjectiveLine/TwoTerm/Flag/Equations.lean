/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pullback.AffineEvaluation.Basic
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.BaseChange
import QPainleve.Algebra.Category.CommAlgCat.Kernel.Incidence

/-!
# Equations for flag steps on affine restrictions

Incidence on sections of affine restrictions is tested by finitely many
linear equations as soon as the source steps are finitely generated and
the target quotients are projective. The ambient modules can be infinite.
-/

public section

open CategoryTheory AlgebraicGeometry Module
open AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme.Hom
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
open scoped TensorProduct

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable {R : Type u} [CommRing R] {E F : (projectiveLine R).Modules}
    [F.IsQuasicoherent]
    {P : Type u} {Q : Type*} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    [Module.Finite R P] [Module.Projective R P] [Module.Projective R Q]

local notation "G(" S ")" => pullback (baseChangeProjection R S)

/-- Add linear equations to a system of module maps to require that their
restrictions take each source step into its target. The test uses the actual
restriction of the map over the test algebra, without a lifting assumption. -/
theorem exists_baseChange_apply_eq_zero_iff_forall_mapsTo_affineRestrictionStep
    (d : P →ₗ[R] Q)
    (e : ∀ (S : Type u) [CommRing S] [Algebra R S],
      LinearMap.ker (d.baseChange S) → ((G(S)).obj E ⟶ (G(S)).obj F))
    (hn : ∀ (S T : Type u) [CommRing S] [Algebra R S] [CommRing T] [Algebra R T]
      [Algebra S T] [IsScalarTower R S T] (x : LinearMap.ker (d.baseChange S))
      (y : LinearMap.ker (d.baseChange T)),
      y.val = (IsScalarTower.toAlgHom R S T).toLinearMap.rTensor P x.val →
      let w := baseChangeProjection_comp_baseChangeProjection R S T
      modulesPullHom (e S x) (baseChangeProjection S T) (baseChangeProjection R T)
        (baseChangeProjection R T) w w = e T y)
    (hs : ∀ (S : Type u) [CommRing S] [Algebra R S] (s : S) x, e S (s • x) = s • e S x)
    {α : Type*} [Finite α] {X : α → Scheme.{u}} [∀ i, (X i).Over (Spec (.of R))]
    [∀ i, IsAffine (X i)]
    (j : ∀ i, X i ⟶ projectiveLine R) [∀ i, (j i).IsOver (Spec (.of R))]
    (A : ∀ i, Submodule R Γ((pullback (j i)).obj E, ⊤))
    (B : ∀ i, Submodule R Γ((pullback (j i)).obj F, ⊤))
    (hfg : ∀ i, (A i).FG) [∀ i, Module.Projective R (Γ((pullback (j i)).obj F, ⊤) ⧸ B i)] :
    ∃ (m : ℕ) (a : P →ₗ[R] Fin m → R),
      ∀ (S : Type u) [CommRing S] [Algebra R S] (x : LinearMap.ker (d.baseChange S)),
        a.baseChange S x.val = 0 ↔ ∀ i,
          let p := baseChangeProjection R S
          Set.MapsTo (((pullback (Limits.pullback.snd (j i) p)).map (e S x)).app ⊤)
            (affineRestrictionStep (S := S) (p := p) (j i) E (A i))
            (affineRestrictionStep (S := S) (p := p) (j i) F (B i)) := by
  obtain ⟨m, a, ha⟩ := d.exists_baseChange_apply_eq_zero_iff_forall_map_le A B hfg
    (fun i S x ↦ evaluateAffineRestriction (j i) (isPullback_baseChangeProjection R S)
      (e S x)) (by
        intro i S T f x z _
        let φ : S →ₐ[R] T := f.hom
        let : Algebra S T := φ.toRingHom.toAlgebra
        have : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun r ↦ (φ.commutes r).symm
        have h := evaluateAffineRestriction_modulesPullHom (j i)
          (isPullback_baseChangeProjection R S) φ (isPullback_baseChangeProjection S T).toCommSq
          (isPullback_baseChangeProjection R T)
          (baseChangeProjection_comp_baseChangeProjection R S T)
          (e S x) (1 ⊗ₜ[R] z)
        rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_one,
          hn S T x (d.kerBaseChangeFunctor.map f x) rfl] at h
        rw [LinearMap.rTensor_baseChange, h]) (by
        intro i S s x z _
        rw [hs, LinearMap.map_smul, LinearMap.smul_apply, LinearMap.map_smul])
  refine ⟨m, a, fun S _ _ x ↦ (ha (CommAlgCat.of R S) x).trans ?_⟩
  exact forall_congr' fun i ↦ map_evaluateAffineRestriction_le_iff (j i)
    (isPullback_baseChangeProjection R S) (e S x) (A i) (B i)

end TauCeti.AlgebraicGeometry.projectiveLine
