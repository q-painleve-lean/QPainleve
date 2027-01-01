/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Extension
public import QPainleve.AlgebraicGeometry.DifferenceConnection.Torus.Operators

/-!
# Horizontal extension of quantum torus intertwiners

At the two ends of the projective line, test a base-linear map on one
translate of each cyclic flag step. Together with the two intertwining
equations these tests characterize the maps of connections extending it,
including the induced maps of punctured factors. The extension statements
apply before imposing stability or restricting to families of fixed rank.
-/

public noncomputable section

open scoped PowerSeries LaurentSeries Pointwise
open AlgebraicGeometry CategoryTheory LaurentPolynomial Submodule
open AlgebraicGeometry.Scheme.Modules

open TauCeti TauCeti.LaurentSeries
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine

namespace QPainleve.ToricQConnection.CyclicEndFlag

universe u

variable (R : Type u) [CommRing R] (q : Rˣ)

local notation "P" => projectiveLine R
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)

local notation "σ" => Iso.hom (qShift R q)
local notation "S(" X ")" => Functor.obj (pullback σ) X
local notation "s(" X ")" => qShiftTorusSections R q X
local notation "Conn(" M ")" => Γ(M, U) ≃ₗ[Γ(P, U)] Γ(S(M), U)
local notation "Op(" M "," α ")" => Subtype.val (torusOperatorsEquiv R q M α)

attribute [local instance] Scheme.algebraOfOver sectionsBaseModule
attribute [local instance 50] isScalarTower_sectionsBaseModule

variable {M N : (projectiveLine R).Modules}

variable {ι : Fin 2 → Type*} {A B : ∀ i, ι i → Type*}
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

omit [∀ i j, Module R⟦X⟧ (B i j)]
    [∀ i j, IsScalarTower R R⟦X⟧ (B i j)] [∀ i j, IsScalarTower R⟦X⟧ R⸨X⸩ (B i j)] in
private theorem exists_horizontal_torusMap (α : Conn(M)) (β : Conn(N))
    (u : Γ(M, U) →ₗ[R] Γ(N, U)) (hu : u ∈ Op(M,α).intertwiners Op(N,β))
    (hG : ∀ i j y, ρ i j (torusExpansion R N i (β.symm (s(N) y))) =
      G i j (ρ i j (torusExpansion R N i y))) :
    ∃ g : Γ(M, U) →ₗ[Γ(P, U)] Γ(N, U), g.restrictScalars R = u ∧
      ∀ i j x, ρ i j (torusExpansion R N i (g (α.symm (s(M) x)))) =
        G i j (ρ i j (torusExpansion R N i (g x))) := by
  obtain ⟨hl, hs⟩ := (mem_intertwiners_torusOperatorsEquiv_iff R q α β _).mp hu
  refine ⟨{ toFun := u, map_add' := map_add u, map_smul' := hl }, rfl, fun i j x ↦ ?_⟩
  exact (congrArg (fun y ↦ ρ i j (torusExpansion R N i y)) (hs x)).trans (hG i j (u x))

include hp

include hsrc htgt in
/-- A base-linear map extends uniquely to a horizontal morphism with
the specified cyclic flags exactly when it intertwines both generators
and preserves the chosen steps. Only the target needs injective chart
restrictions, and the lattice tests may be one-sided. -/
theorem forall_mem_imp_iff_existsUnique_horizontal_extension [M.IsQuasicoherent] [N.IsQuasicoherent]
    (hn : ∀ i, Function.Injective (N.presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op))
    (α : Conn(M)) (β : Conn(N)) (u : Γ(M, U) →ₗ[R] Γ(N, U))
    (hF : ∀ i j x, π i j (torusExpansion R M i (α.symm (s(M) x))) =
      F i j (π i j (torusExpansion R M i x)))
    (hG : ∀ i j y, ρ i j (torusExpansion R N i (β.symm (s(N) y))) =
      G i j (ρ i j (torusExpansion R N i y)))
    (k : ∀ i j, J(i,j) → ℤ) :
    u ∈ Op(M,α).intertwiners Op(N,β) ∧
      (∀ i j l x, π i j (torusExpansion R M i x) ∈ (D i j).lattice (k i j l) l →
        ρ i j (torusExpansion R N i (u x)) ∈ (E i j).lattice (k i j l) l) ↔
      ∃! φ : M ⟶ N, (φ.appₗ U).restrictScalars R = u ∧
        (((pullback σ).map φ).appₗ U).comp α.toLinearMap =
          β.toLinearMap.comp (φ.appₗ U) ∧
        ∀ i j, ∃! c : A i j →ₗ[R⸨X⸩] B i j,
          c.comp (π i j) = (ρ i j).comp (torusExpansionMap R i (φ.appₗ U)) ∧
          Function.Semiconj c (F i j) (G i j) ∧ ∀ n l,
            Set.MapsTo c ((D i j).lattice n l) ((E i j).lattice n l) := by
  rw [existsUnique_horizontal_iff R q α β (fun φ : M ⟶ N ↦ φ)]
  refine and_congr_right fun hu ↦ ?_
  obtain ⟨g, rfl, hg⟩ := exists_horizontal_torusMap R q α β u hu hG
  refine (forall_mem_imp_iff_existsUnique_extension R hp hsrc htgt D E
    hn g (shift := fun x ↦ α.symm (s(M) x)) hF hg k).trans ?_
  refine existsUnique_congr fun φ ↦ and_congr_left' ?_
  exact (LinearMap.restrictScalars_inj R _ _).symm

include hM hN in
/-- A base-linear isomorphism extends to a horizontal isomorphism with
the specified cyclic flags exactly when it intertwines both generators
and reflects as well as preserves the chosen steps. -/
theorem forall_mem_iff_existsUnique_horizontal_iso_extension [M.IsQuasicoherent] [N.IsQuasicoherent]
    (hr : ∀ i j, Function.Surjective (ρ i j))
    (hm : ∀ i, Function.Injective (M.presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op))
    (hn : ∀ i, Function.Injective (N.presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op))
    (α : Conn(M)) (β : Conn(N)) (u : Γ(M, U) ≃ₗ[R] Γ(N, U))
    (hF : ∀ i j x, π i j (torusExpansion R M i (α.symm (s(M) x))) =
      F i j (π i j (torusExpansion R M i x)))
    (hG : ∀ i j y, ρ i j (torusExpansion R N i (β.symm (s(N) y))) =
      G i j (ρ i j (torusExpansion R N i y)))
    (k : ∀ i j, J(i,j) → ℤ) :
    u.toLinearMap ∈ Op(M,α).intertwiners Op(N,β) ∧
      (∀ i j l x, π i j (torusExpansion R M i x) ∈ (D i j).lattice (k i j l) l ↔
        ρ i j (torusExpansion R N i (u x)) ∈ (E i j).lattice (k i j l) l) ↔
      ∃! φ : M ≅ N, (φ.hom.appₗ U).restrictScalars R = u.toLinearMap ∧
        (((pullback σ).map φ.hom).appₗ U).comp α.toLinearMap =
          β.toLinearMap.comp (φ.hom.appₗ U) ∧
        ∀ i j, ∃! c : A i j ≃ₗ[R⸨X⸩] B i j,
          c.toLinearMap.comp (π i j) = (ρ i j).comp (torusExpansionMap R i (φ.hom.appₗ U)) ∧
          Function.Semiconj c (F i j) (G i j) ∧ ∀ n l,
            Set.BijOn c ((D i j).lattice n l) ((E i j).lattice n l) := by
  rw [existsUnique_horizontal_iff R q α β (fun φ : M ≅ N ↦ φ.hom)]
  refine and_congr_right fun hu ↦ ?_
  obtain ⟨g, he, hg⟩ := exists_horizontal_torusMap R q α β u.toLinearMap hu hG
  have hb : Function.Bijective g := by
    change Function.Bijective (g.restrictScalars R)
    rw [he]
    exact u.bijective
  rw [← he, show ⇑u = ⇑g from congrArg DFunLike.coe he.symm]
  refine (forall_mem_iff_existsUnique_iso_extension R hp hM hN D E
    hr hm hn (LinearEquiv.ofBijective g hb) (shift := fun x ↦ α.symm (s(M) x)) hF hg k).trans ?_
  refine existsUnique_congr fun φ ↦ and_congr_left' ?_
  exact (LinearMap.restrictScalars_inj R _ _).symm

end QPainleve.ToricQConnection.CyclicEndFlag
