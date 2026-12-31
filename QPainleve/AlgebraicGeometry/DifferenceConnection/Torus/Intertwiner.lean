/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Intertwiner
public import QPainleve.AlgebraicGeometry.DifferenceConnection.Horizontal.Sections
import QPainleve.Algebra.Module.LinearMap.Adjoin

/-! # Torus intertwiners as rational horizontal maps -/

public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.RationalDifferenceConnection

open FiniteLocallyFreeSheaf

universe u

variable {X : Scheme.{u}} [IsIntegral X] {σ : X ≅ X}
    {A B : RationalDifferenceConnection σ} {U : X.Opens} [Nonempty U]

open QPainleve.IntegralTorus

attribute [local instance] Scheme.Modules.sectionsBaseModule Scheme.algebraOfOver

variable {R : Type u} [CommRing R] [X.Over (Spec (.of R))] {q : Rˣ}
    (p : Operators q (Module.End R Γ(A.bundle.obj, U)))
    (r : Operators q (Module.End R Γ(B.bundle.obj, U)))
    (z : Γ(X, U)ˣ)
    (hp : ∀ s, p.X.val s = z.val • s) (hr : ∀ s, r.X.val s = z.val • s)
    (ha : Function.Semiconj (A.bundle.sectionsToGenericFiber U) p.F.val
      A.toFrobeniusModule.obj.frobenius)
    (hb : Function.Semiconj (B.bundle.sectionsToGenericFiber U) r.F.val
      B.toFrobeniusModule.obj.frobenius)
    (f : Γ(A.bundle.obj, U) →ₗ[R] Γ(B.bundle.obj, U))

include hp hr ha hb

/-- A rational horizontal map acting on the sections of a common open
intertwines the two torus actions. -/
theorem mem_intertwiners_of_fiberMap_sectionsToGenericFiber
    (φ : (toWithRationalHom σ).obj A ⟶ (toWithRationalHom σ).obj B)
    (hφ : ∀ s, (WithRationalHom.fiberMap φ).hom (A.bundle.sectionsToGenericFiber U s) =
      B.bundle.sectionsToGenericFiber U (f s)) :
    f ∈ p.intertwiners r := by
  rw [Operators.mem_intertwiners_iff]
  refine ⟨semiconj_of_fiberMap_sectionsToGenericFiber ha hb φ hφ, fun x ↦ ?_⟩
  apply B.bundle.sectionsToGenericFiber_injective U
  erw [hp, hr, ← hφ, map_smulₛₗ, map_smul, hφ, map_smulₛₗ]
  rfl

/-- On an affine Laurent chart, intertwiners are precisely the maps
induced by unique rational horizontal morphisms. The coordinate and
its inverse need only generate the algebra of the chart. -/
theorem mem_intertwiners_iff_existsUnique_fiberMap (hU : IsAffineOpen U)
    (hz : Algebra.adjoin R {z.val, (z⁻¹).val} = ⊤) :
    f ∈ p.intertwiners r ↔
      ∃! φ : (toWithRationalHom σ).obj A ⟶ (toWithRationalHom σ).obj B,
        ∀ s, (WithRationalHom.fiberMap φ).hom (A.bundle.sectionsToGenericFiber U s) =
          B.bundle.sectionsToGenericFiber U (f s) := by
  constructor
  · intro hf
    obtain ⟨hF, hX⟩ := (p.mem_intertwiners_iff r f).mp hf
    have := Scheme.Modules.isScalarTower_sectionsBaseModule R A.bundle.obj U
    have := Scheme.Modules.isScalarTower_sectionsBaseModule R B.bundle.obj U
    let l : Γ(A.bundle.obj, U) →ₗ[Γ(X, U)] Γ(B.bundle.obj, U) :=
      { f.toAddMonoidHom with
        map_smul' := f.map_smul_of_adjoin_unit_eq_top z hz fun s ↦ by
          rw [← hp, ← hr, hX] }
    exact existsUnique_fiberMap_sectionsToGenericFiber ha hb hU l hF
  · rintro ⟨φ, hφ, -⟩
    exact mem_intertwiners_of_fiberMap_sectionsToGenericFiber p r z hp hr ha hb f φ hφ

end TauCeti.AlgebraicGeometry.RationalDifferenceConnection
