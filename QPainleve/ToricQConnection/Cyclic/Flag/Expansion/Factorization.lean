/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module


public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Formal.Projection
public import QPainleve.ToricQConnection.Cyclic.Flag.Lattice
import Mathlib.RingTheory.AdicCompletion.Completeness
import TauCeti.RingTheory.AdicCompletion.Finite

/-!
# Detecting morphisms of cyclic end flags on torus sections

A bound on each ordered step suffices. They can be tested at different
degrees, and the same induced map transports all the translates. For
isomorphisms the tests are equalities of membership conditions.
-/

public noncomputable section

open scoped PowerSeries LaurentSeries Pointwise
open AlgebraicGeometry CategoryTheory LaurentPolynomial Submodule
open AlgebraicGeometry.Scheme.Modules

open TauCeti TauCeti.LaurentSeries
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine

namespace QPainleve.ToricQConnection.CyclicEndFlag

universe u

variable (R : Type u) [CommRing R]

local notation "P" => projectiveLine R
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)

attribute [local instance] Scheme.algebraOfOver

variable {M N : (projectiveLine R).Modules} (i : Fin 2)
    {A B : Type*} [AddCommGroup A] [Module R A] [Module R⟦X⟧ A] [Module R⸨X⸩ A]
    [IsScalarTower R R⟦X⟧ A] [IsScalarTower R⟦X⟧ R⸨X⸩ A]
    [AddCommGroup B] [Module R B] [Module R⟦X⟧ B] [Module R⸨X⸩ B]
    [IsScalarTower R R⟦X⟧ B] [IsScalarTower R⟦X⟧ R⸨X⸩ B]
    {π : torusExpansionModule R M i →ₗ[R⸨X⸩] A} (hp : Function.Surjective π)
    {ρ : torusExpansionModule R N i →ₗ[R⸨X⸩] B}
    {L : ProjectiveLattice R⟦X⟧ R⸨X⸩ A} {K : ProjectiveLattice R⟦X⟧ R⸨X⸩ B}
    {p : Rˣ} {F : A ≃ₗ[R] A} {G : B ≃ₗ[R] B} {m r : ℕ} {a : ℤ}
    {t t' : Fin r → R} {d d' : Fin r → ℕ}
    (D : CyclicEndFlag p F m a t d L) (E : CyclicEndFlag p G m a t' d' K)

local notation "J" => Fin (r + 1)

private theorem existsUnique_forall_of_subsingleton {X Y : Type*} [Nonempty Y]
    {Q : X → Prop} {T : X → Y → Prop}
    (hu : ∀ x y, Q x → Q y → x = y) (h : ∀ j, ∃! x, Q x ∧ T x j) :
    ∃! x, Q x ∧ ∀ j, T x j := by
  obtain ⟨j⟩ := ‹Nonempty Y›
  obtain ⟨x, ⟨hx, _⟩, _⟩ := h j
  refine ⟨x, ⟨hx, fun l ↦ ?_⟩, fun y hy ↦ hu y x hy.1 hx⟩
  obtain ⟨y, ⟨hy, ht⟩, _⟩ := h l
  exact hu y x hy hx ▸ ht

include hp D E

private theorem semiconj_of_comp_eq
    {g : Γ(M, U) →ₗ[Γ(P, U)] Γ(N, U)}
    {shift : Γ(M, U) → Γ(M, U)}
    (hF : ∀ x : Γ(M, U), π (torusExpansion R M i (shift x)) = F (π (torusExpansion R M i x)))
    (hG : ∀ x : Γ(M, U),
      ρ (torusExpansion R N i (g (shift x))) = G (ρ (torusExpansion R N i (g x))))
    {c : A →ₗ[R⸨X⸩] B} (hc : c.comp π = ρ.comp (torusExpansionMap R i g)) :
    Function.Semiconj c F G := by
  have he (x : Γ(M, U)) : c (π (torusExpansion R M i x)) = ρ (torusExpansion R N i (g x)) := by
    rw [← LinearMap.comp_apply, hc, LinearMap.comp_apply, torusExpansionMap_torusExpansion]
  let := laurentModuleAt R M i
  have hs : span R⸨X⸩ (π '' Set.range (torusExpansion R M i)) = ⊤ := by
    rw [← map_span, (isBaseChange_torusExpansion R M i).span_range_eq_top,
      Submodule.map_top,
      LinearMap.range_eq_top.mpr hp]
  intro y
  have hy : y ∈ span R⸨X⸩ (π '' Set.range (torusExpansion R M i)) := by rw [hs]; exact mem_top
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v, hv, e⟩ := hy
    obtain ⟨x, hx⟩ := hv
    rw [← e, ← hx, ← hF, he, hG, he]
  | zero => rw [map_zero, map_zero, map_zero]
  | add v w _ _ hv hw => rw [map_add, map_add, map_add, map_add, hv, hw]
  | smul a v _ hv => rw [D.semilinear, c.map_smul, hv, c.map_smul, E.semilinear]

/-- On any ray the map is forced by the filtration on torus sections.
Testing a single degree per flag position suffices for all translates. -/
theorem forall_mem_imp_iff_existsUnique_map_lattice
    (g : Γ(M, U) →ₗ[Γ(P, U)] Γ(N, U))
    {shift : Γ(M, U) → Γ(M, U)}
    (hF : ∀ x : Γ(M, U), π (torusExpansion R M i (shift x)) = F (π (torusExpansion R M i x)))
    (hG : ∀ x : Γ(M, U),
      ρ (torusExpansion R N i (g (shift x))) = G (ρ (torusExpansion R N i (g x))))
    (k : J → ℤ) :
    (∀ j x, π (torusExpansion R M i x) ∈ D.lattice (k j) j →
      ρ (torusExpansion R N i (g x)) ∈ E.lattice (k j) j) ↔
      ∃! c : A →ₗ[R⸨X⸩] B, c.comp π = ρ.comp (torusExpansionMap R i g) ∧
        Function.Semiconj c F G ∧ ∀ n j, Set.MapsTo c (D.lattice n j) (E.lattice n j) := by
  have ht (j : J) := forall_mem_imp_torusExpansion_iff_existsUnique R i hp ρ
    (D.lattice (k j) j).span_eq_top
    (IsAdicComplete.of_finite_projective (Ideal.span {(PowerSeries.X : R⟦X⟧)})
      (E.lattice (k j) j).toSubmodule).toIsHausdorff g
  constructor
  · intro h
    obtain ⟨c, ⟨hc, hm⟩, _⟩ := existsUnique_forall_of_subsingleton
      (fun _ _ h₁ h₂ ↦ (LinearMap.cancel_right hp).mp (h₁.trans h₂.symm))
      (fun j ↦ (ht j).mp (h j))
    have h' := semiconj_of_comp_eq R i hp D E hF hG hc
    refine ⟨c, ⟨hc, h', fun n j ↦ ?_⟩,
      fun _ he ↦ (LinearMap.cancel_right hp).mp (he.1.trans hc.symm)⟩
    have hz (x : A) : c ((unitX : R⸨X⸩ˣ) • x) = (unitX : R⸨X⸩ˣ) • c x :=
      c.map_smul_of_tower _ _
    exact (D.mapsTo_lattice_iff E hz h' n j).mpr ((D.mapsTo_lattice_iff E hz h' (k j) j).mp
      (hm j))
  · rintro ⟨c, ⟨hc, _, hm⟩, _⟩ j
    exact (ht j).mpr ⟨c, ⟨hc, hm (k j) j⟩,
      fun _ he ↦ (LinearMap.cancel_right hp).mp (he.1.trans hc.symm)⟩

/-- Identical bounds on the torus under an isomorphism induce a unique
isomorphism of the punctured factors respecting the full periodic flags. -/
theorem forall_mem_iff_existsUnique_equiv_lattice
    (hr : Function.Surjective ρ) (g : Γ(M, U) ≃ₗ[Γ(P, U)] Γ(N, U))
    {shift : Γ(M, U) → Γ(M, U)}
    (hF : ∀ x : Γ(M, U), π (torusExpansion R M i (shift x)) = F (π (torusExpansion R M i x)))
    (hG : ∀ x : Γ(M, U),
      ρ (torusExpansion R N i (g (shift x))) = G (ρ (torusExpansion R N i (g x))))
    (k : J → ℤ) :
    (∀ j x, π (torusExpansion R M i x) ∈ D.lattice (k j) j ↔
      ρ (torusExpansion R N i (g x)) ∈ E.lattice (k j) j) ↔
      ∃! e : A ≃ₗ[R⸨X⸩] B, e.toLinearMap.comp π = ρ.comp (torusExpansionMap R i g.toLinearMap) ∧
        Function.Semiconj e F G ∧ ∀ n j, Set.BijOn e (D.lattice n j) (E.lattice n j) := by
  have ht (j : J) := forall_mem_iff_torusExpansion_iff_existsUnique R i hp ρ
    (D.lattice (k j) j).span_eq_top
    (IsAdicComplete.of_finite_projective (Ideal.span {(PowerSeries.X : R⟦X⟧)})
      (E.lattice (k j) j).toSubmodule).toIsHausdorff hr (E.lattice (k j) j).span_eq_top
    (IsAdicComplete.of_finite_projective (Ideal.span {(PowerSeries.X : R⟦X⟧)})
      (D.lattice (k j) j).toSubmodule).toIsHausdorff g
  have hu (e e' : A ≃ₗ[R⸨X⸩] B) (h : e.toLinearMap.comp π = e'.toLinearMap.comp π) : e = e' :=
    LinearEquiv.toLinearMap_injective ((LinearMap.cancel_right hp).mp h)
  constructor
  · intro h
    obtain ⟨e, ⟨he, hm⟩, _⟩ := existsUnique_forall_of_subsingleton
      (fun x y h₁ h₂ ↦ hu x y (h₁.trans h₂.symm)) (fun j ↦ (ht j).mp (h j))
    have h' := semiconj_of_comp_eq R i hp D E hF hG he
    refine ⟨e, ⟨he, h', fun n j ↦ ?_⟩, fun x hx ↦ hu x e (hx.1.trans he.symm)⟩
    have hz (x : A) : e ((unitX : R⸨X⸩ˣ) • x) = (unitX : R⸨X⸩ˣ) • e x :=
      e.toLinearMap.map_smul_of_tower _ _
    have hz' (x : B) : e.symm ((unitX : R⸨X⸩ˣ) • x) = (unitX : R⸨X⸩ˣ) • e.symm x :=
      e.symm.toLinearMap.map_smul_of_tower _ _
    have hi (x : B) : e.symm (G x) = F (e.symm x) := by
      apply e.injective
      rw [e.apply_symm_apply, show ∀ y, e (F y) = G (e y) from h', e.apply_symm_apply]
    apply e.toEquiv.bijOn'
    · exact (D.mapsTo_lattice_iff E hz h' n j).mpr
        ((D.mapsTo_lattice_iff E hz h' (k j) j).mp (hm j).mapsTo)
    · exact (E.mapsTo_lattice_iff D hz' hi n j).mpr
        ((E.mapsTo_lattice_iff D hz' hi (k j) j).mp (e.toEquiv.bijOn_symm.mpr (hm j)).mapsTo)
  · rintro ⟨e, ⟨he, _, hm⟩, _⟩ j
    exact (ht j).mpr ⟨e, ⟨he, hm (k j) j⟩, fun x hx ↦ hu x e (hx.1.trans he.symm)⟩

end QPainleve.ToricQConnection.CyclicEndFlag
