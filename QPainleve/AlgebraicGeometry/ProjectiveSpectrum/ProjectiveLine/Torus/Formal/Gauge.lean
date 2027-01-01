/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Formal.Shift

/-!
# Gauge equations on the torus and on the two formal charts

A gauge must respect both lattices to give a bundle isomorphism. The equation
relating the two linearizations can be tested at just one end when the target
admits an injective expansion there, in particular for vector bundles.
-/

public noncomputable section

open scoped PowerSeries
open AlgebraicGeometry CategoryTheory LaurentPolynomial
open AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

variable (R : Type u) [CommRing R]

local notation "P" => projectiveLine R
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)

attribute [local instance] Scheme.algebraOfOver

open scoped TorusAtZero

variable (q : Rˣ) {M N : (projectiveLine R).Modules}

local notation "τ₀" => (rescaleEquiv q : R[T;T⁻¹] →+* R[T;T⁻¹])
local notation "σ" => Iso.hom (qShift R q)

/-- Check the square between two linearizations on one punctured disc.
Only expansion into the final target must be injective. -/
theorem comp_qShiftTorusLinearization_eq_iff_formal
    {M' N' : (projectiveLine R).Modules}
    (i : Fin 2) (ht : Function.Injective (torusExpansion R N' i))
    (f : Γ(M, U) →ₛₗ[τ₀] Γ(N, U)) (g : Γ(M', U) →ₛₗ[τ₀] Γ(N', U))
    (φ : M ⟶ M') (v : Γ(N, U) →ₗ[Γ(P, U)] Γ(N', U)) :
    v.comp (qShiftTorusLinearization R q f) =
        (qShiftTorusLinearization R q g).comp (((pullback σ).map φ).appₗ U) ↔
      (torusExpansionMap R i v).comp (semilinearTorusExpansion R q i f) =
        (semilinearTorusExpansion R q i g).comp (torusExpansionMap R i (φ.appₗ U)) := by
  rw [comp_qShiftTorusLinearization_eq_iff,
    torusExpansionMap_comp_semilinearTorusExpansion_eq_iff R q i ht]

private theorem existsUnique_and_iff {α : Sort*} {P₁ Q : α → Prop} {A : Prop}
    (h : ∀ x, P₁ x → (Q x ↔ A)) :
    (∃! x, P₁ x ∧ Q x) ↔ (∃! x, P₁ x) ∧ A := by
  constructor
  · rintro ⟨x, ⟨hx, hq⟩, hu⟩
    have ha := (h x hx).mp hq
    exact ⟨⟨x, hx, fun y hy ↦ hu y ⟨hy, (h y hy).mpr ha⟩⟩, ha⟩
  · rintro ⟨⟨x, hx, hu⟩, ha⟩
    exact ⟨x, ⟨hx, (h x hx).mpr ha⟩, fun y hy ↦ hu y hy.1⟩

variable [M.IsQuasicoherent] [N.IsQuasicoherent]

/-- Horizontal morphisms with specified Laurent restriction are detected by
two lattice inclusions and one equation of semilinear maps. -/
theorem existsUnique_appₗ_eq_and_comp_qShiftTorusLinearization_eq_iff
    (i : Fin 2) (ht : Function.Injective (torusExpansion R N i))
    (hn : ∀ j, Function.Injective (N.presheaf.map (homOfLE (inf_basicOpen_coord_le R j)).op))
    (f : Γ(M, U) →ₛₗ[τ₀] Γ(M, U)) (g : Γ(N, U) →ₛₗ[τ₀] Γ(N, U))
    (u : Γ(M, U) →ₗ[Γ(P, U)] Γ(N, U)) :
    (∃! φ : M ⟶ N, φ.appₗ U = u ∧
        (φ.appₗ U).comp (qShiftTorusLinearization R q f) =
          (qShiftTorusLinearization R q g).comp (((pullback σ).map φ).appₗ U)) ↔
      (∀ j, (formalChart R M j).map ((torusExpansionMap R j u).restrictScalars R⟦X⟧) ≤
        formalChart R N j) ∧
      (torusExpansionMap R i u).comp (semilinearTorusExpansion R q i f) =
        (semilinearTorusExpansion R q i g).comp (torusExpansionMap R i u) := by
  rw [← existsUnique_appₗ_inf_eq_iff_map_formalChart_le R hn u]
  apply existsUnique_and_iff
  intro φ hφ
  rw [comp_qShiftTorusLinearization_eq_iff_formal R q i ht, hφ]

/-- A Laurent gauge extends uniquely if and only if it identifies both
formal lattices and intertwines the expansions at a single chosen end. -/
theorem existsUnique_iso_appₗ_eq_and_comp_qShiftTorusLinearization_eq_iff
    (i : Fin 2) (ht : Function.Injective (torusExpansion R N i))
    (hm : ∀ j, Function.Injective (M.presheaf.map (homOfLE (inf_basicOpen_coord_le R j)).op))
    (hn : ∀ j, Function.Injective (N.presheaf.map (homOfLE (inf_basicOpen_coord_le R j)).op))
    (f : Γ(M, U) →ₛₗ[τ₀] Γ(M, U)) (g : Γ(N, U) →ₛₗ[τ₀] Γ(N, U))
    (u : Γ(M, U) ≃ₗ[Γ(P, U)] Γ(N, U)) :
    (∃! φ : M ≅ N, φ.hom.appₗ U = u.toLinearMap ∧
        (φ.hom.appₗ U).comp (qShiftTorusLinearization R q f) =
          (qShiftTorusLinearization R q g).comp (((pullback σ).map φ.hom).appₗ U)) ↔
      (∀ j, (formalChart R M j).map
        ((torusExpansionMap R j u.toLinearMap).restrictScalars R⟦X⟧) = formalChart R N j) ∧
      (torusExpansionMap R i u.toLinearMap).comp (semilinearTorusExpansion R q i f) =
        (semilinearTorusExpansion R q i g).comp (torusExpansionMap R i u.toLinearMap) := by
  rw [← existsUnique_iso_appₗ_inf_eq_iff_map_formalChart_eq R hm hn u]
  apply existsUnique_and_iff
  intro φ hφ
  rw [comp_qShiftTorusLinearization_eq_iff_formal R q i ht, hφ]

end TauCeti.AlgebraicGeometry.projectiveLine
