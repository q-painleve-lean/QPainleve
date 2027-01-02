/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Factorization

/-!
# Extension from the torus in the presence of cyclic end flags

A system of projections at each end tests the chart range on torus
sections via unrefined lattices. The two families may have different index types.
One test per ordered step on the torus determines both the global
extension and its maps on the punctured factors. We do not require
that the map be given on the factors in advance.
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

variable {M N : (projectiveLine R).Modules}
    {ι : Fin 2 → Type*} {A B : ∀ i, ι i → Type*}
    [∀ i j, AddCommGroup (A i j)] [∀ i j, Module R (A i j)]
    [∀ i j, Module R⟦X⟧ (A i j)] [∀ i j, Module R⸨X⸩ (A i j)]
    [∀ i j, IsScalarTower R R⟦X⟧ (A i j)] [∀ i j, IsScalarTower R⟦X⟧ R⸨X⸩ (A i j)]
    [∀ i j, AddCommGroup (B i j)] [∀ i j, Module R (B i j)]
    [∀ i j, Module R⟦X⟧ (B i j)] [∀ i j, Module R⸨X⸩ (B i j)]
    [∀ i j, IsScalarTower R R⟦X⟧ (B i j)] [∀ i j, IsScalarTower R⟦X⟧ R⸨X⸩ (B i j)]
    {π : ∀ i j, torusExpansionModule R M i →ₗ[R⸨X⸩] A i j}
    {ρ : ∀ i j, torusExpansionModule R N i →ₗ[R⸨X⸩] B i j}
    {L : ∀ i j, ProjectiveLattice R⟦X⟧ R⸨X⸩ (A i j)}
    {K : ∀ i j, ProjectiveLattice R⟦X⟧ R⸨X⸩ (B i j)}
    (hp : ∀ i j, Function.Surjective (π i j))
    (hM : ∀ i y, y ∈ chartRange R M i ↔ ∀ j, π i j (torusExpansion R M i y) ∈ L i j)
    (hN : ∀ i y, y ∈ chartRange R N i ↔ ∀ j, ρ i j (torusExpansion R N i y) ∈ K i j)
    (hsrc : ∀ i y, y ∈ chartRange R M i → ∀ j, π i j (torusExpansion R M i y) ∈ L i j)
    (htgt : ∀ i y, (∀ j, ρ i j (torusExpansion R N i y) ∈ K i j) → y ∈ chartRange R N i)
    {p : ∀ i, ι i → Rˣ} {F : ∀ i j, A i j ≃ₗ[R] A i j} {G : ∀ i j, B i j ≃ₗ[R] B i j}
    {m r : ∀ i, ι i → ℕ} {a : ∀ i, ι i → ℤ}
    {t t' : ∀ i j, Fin (r i j) → R} {d d' : ∀ i j, Fin (r i j) → ℕ}
    (D : ∀ i j, CyclicEndFlag (p i j) (F i j) (m i j) (a i j) (t i j) (d i j) (L i j))
    (E : ∀ i j, CyclicEndFlag (p i j) (G i j) (m i j) (a i j) (t' i j) (d' i j) (K i j))

local notation "J(" i "," j ")" => Fin (r i j + 1)

include hp

include hsrc htgt in
/-- A map of torus sections satisfying the one-degree tests extends
uniquely and induces unique horizontal maps of all punctured factors.
The tests need only be necessary on the source and sufficient on the target.
Only the target needs injective chart restrictions. -/
theorem forall_mem_imp_iff_existsUnique_extension [M.IsQuasicoherent] [N.IsQuasicoherent]
    (hn : ∀ i, Function.Injective (N.presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op))
    (g : Γ(M, U) →ₗ[Γ(P, U)] Γ(N, U)) {shift : Γ(M, U) → Γ(M, U)}
    (hF : ∀ i j x, π i j (torusExpansion R M i (shift x)) = F i j (π i j (torusExpansion R M i x)))
    (hG : ∀ i j x, ρ i j (torusExpansion R N i (g (shift x))) =
      G i j (ρ i j (torusExpansion R N i (g x))))
    (k : ∀ i j, J(i,j) → ℤ) :
    (∀ i j l x, π i j (torusExpansion R M i x) ∈ (D i j).lattice (k i j l) l →
      ρ i j (torusExpansion R N i (g x)) ∈ (E i j).lattice (k i j l) l) ↔
      ∃! φ : M ⟶ N, φ.appₗ U = g ∧ ∀ i j, ∃! c : A i j →ₗ[R⸨X⸩] B i j,
        c.comp (π i j) = (ρ i j).comp (torusExpansionMap R i (φ.appₗ U)) ∧
        Function.Semiconj c (F i j) (G i j) ∧ ∀ n l,
          Set.MapsTo c ((D i j).lattice n l) ((E i j).lattice n l) := by
  simp_rw [forall_mem_imp_iff_existsUnique_map_lattice R _ (hp _ _) (D _ _) (E _ _) g
    (hF _ _) (hG _ _)]
  constructor
  · intro h
    have hg (i : Fin 2) : Set.MapsTo g (chartRange R M i) (chartRange R N i) := by
      intro y hy
      apply htgt i
      intro j
      obtain ⟨c, ⟨hc, _, ht⟩, _⟩ := h i j
      have hs := ht 0 (Fin.last (r i j))
      rw [lattice_zero, lattice_zero, stage_last, stage_last] at hs
      rw [← torusExpansionMap_torusExpansion, ← LinearMap.comp_apply, ← hc]
      exact hs (hsrc i y hy j)
    obtain ⟨φ, hφ, hu⟩ := (existsUnique_appₗ_inf_eq_iff_mapsTo_chartRange R hn g).mpr hg
    exact ⟨φ, ⟨hφ, by rw [hφ]; exact h⟩, fun ψ hψ ↦ hu ψ hψ.1⟩
  · rintro ⟨φ, ⟨rfl, h⟩, _⟩
    exact h

include hM hN in
/-- The same tests with equivalences of membership conditions give
exactly the isomorphisms of bundles and of all their cyclic end flags. -/
theorem forall_mem_iff_existsUnique_iso_extension [M.IsQuasicoherent] [N.IsQuasicoherent]
    (hr : ∀ i j, Function.Surjective (ρ i j))
    (hm : ∀ i, Function.Injective (M.presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op))
    (hn : ∀ i, Function.Injective (N.presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op))
    (g : Γ(M, U) ≃ₗ[Γ(P, U)] Γ(N, U)) {shift : Γ(M, U) → Γ(M, U)}
    (hF : ∀ i j x, π i j (torusExpansion R M i (shift x)) = F i j (π i j (torusExpansion R M i x)))
    (hG : ∀ i j x, ρ i j (torusExpansion R N i (g (shift x))) =
      G i j (ρ i j (torusExpansion R N i (g x))))
    (k : ∀ i j, J(i,j) → ℤ) :
    (∀ i j l x, π i j (torusExpansion R M i x) ∈ (D i j).lattice (k i j l) l ↔
      ρ i j (torusExpansion R N i (g x)) ∈ (E i j).lattice (k i j l) l) ↔
      ∃! φ : M ≅ N, φ.hom.appₗ U = g.toLinearMap ∧ ∀ i j, ∃! c : A i j ≃ₗ[R⸨X⸩] B i j,
        c.toLinearMap.comp (π i j) = (ρ i j).comp (torusExpansionMap R i (φ.hom.appₗ U)) ∧
        Function.Semiconj c (F i j) (G i j) ∧ ∀ n l,
          Set.BijOn c ((D i j).lattice n l) ((E i j).lattice n l) := by
  have heq (i j) := forall_mem_iff_existsUnique_equiv_lattice R i (hp i j) (D i j) (E i j)
    g.toLinearMap ((hr i j).comp (bijective_torusExpansionMap R i g).surjective)
    (hF i j) (hG i j) (k i j)
  simp only [LinearEquiv.coe_toLinearMap] at heq
  simp_rw [heq]
  constructor
  · intro h
    have hg (i : Fin 2) (x : Γ(M, U)) : x ∈ chartRange R M i ↔ g x ∈ chartRange R N i := by
      rw [hM, hN]
      refine forall_congr' fun j ↦ ?_
      obtain ⟨c, ⟨hc, _, ht⟩, _⟩ := h i j
      have hs := ht 0 (Fin.last (r i j))
      rw [lattice_zero, lattice_zero, stage_last, stage_last] at hs
      have he := DFunLike.congr_fun hc (torusExpansion R M i x)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        torusExpansionMap_torusExpansion] at he
      rw [← he]
      change _ ∈ (L i j : Set (A i j)) ↔ c _ ∈ (K i j : Set (B i j))
      rw [← hs.image_eq, c.injective.mem_set_image]
    obtain ⟨φ, hφ, hu⟩ := (existsUnique_iso_appₗ_inf_eq_iff_bijOn_chartRange R hm hn
      g.toLinearMap).mpr (fun i ↦ g.toEquiv.bijOn fun x ↦ (hg i x).symm)
    exact ⟨φ, ⟨hφ, by rw [hφ]; exact h⟩, fun ψ hψ ↦ hu ψ hψ.1⟩
  · rintro ⟨φ, ⟨he, h⟩, _⟩
    rw [he] at h
    exact h

end QPainleve.ToricQConnection.CyclicEndFlag
