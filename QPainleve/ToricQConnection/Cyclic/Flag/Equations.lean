/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Lattice
public import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Incidence
import QPainleve.LinearAlgebra.TensorProduct.Kernel.Prod

/-!
# Appending the flag equations to a horizontal system

For each ray we start with a family of candidate maps on the punctured
modules. On solutions of a prior differential, the specialized maps are
horizontal. A finite list of additional scalar equations tests every flag
position in every translated lattice, uniformly over coefficient algebras.

The test uses the images of lattice generators over the new power series
ring. It does not identify a completed factor with the tensor product of
its underlying coefficient module.
-/

public section

open scoped PowerSeries LaurentSeries TensorProduct
open TauCeti TauCeti.LaurentSeries QPainleve.LaurentSeries Submodule

universe u v w

namespace QPainleve.ToricQConnection.CyclicEndFlag

variable {R : Type*} [CommRing R]

section

variable {S M N M' N' : Type*} [CommRing S] [Algebra R S]
    [AddCommMonoid M] [Module R M]
    [AddCommGroup N] [Module R N] [Module R⟦X⟧ N] [Module R⸨X⸩ N]
    [IsScalarTower R R⟦X⟧ N] [IsScalarTower R⟦X⟧ R⸨X⸩ N]
    [AddCommGroup M'] [Module S M'] [Module S⟦X⟧ M'] [Module S⸨X⸩ M']
    [IsScalarTower S S⟦X⟧ M'] [IsScalarTower S⟦X⟧ S⸨X⸩ M']
    [AddCommGroup N'] [Module S N'] [Module S⟦X⟧ N'] [Module S⸨X⸩ N']
    [IsScalarTower S S⟦X⟧ N'] [IsScalarTower S⟦X⟧ S⸨X⸩ N']
    [Module R⟦X⟧ N'] [IsScalarTower R⟦X⟧ S⟦X⟧ N']
    {p q : Sˣ} {F : M' ≃ₗ[S] M'} {G : N' ≃ₗ[S] N'}
    {m r : ℕ} {a : ℤ} {t t' : Fin r → S} {d d' : Fin r → ℕ}
    {L : ProjectiveLattice S⟦X⟧ S⸨X⸩ M'} {K : ProjectiveLattice S⟦X⟧ S⸨X⸩ N'}

/-- The ordinary tensor test at a single position is equivalent to the
formal inclusion at any translate of the source and target flags. -/
theorem mapsTo_lattice_iff_map_baseChange_le
    (D : CyclicEndFlag p F m a t d L) (E : CyclicEndFlag q G m a t' d' K)
    {f : N →ₗ[R⟦X⟧] N'} (hf : IsBaseChange S⟦X⟧ f)
    {e : S ⊗[R] N →ₗ[S] N'} (he : ∀ y, e (1 ⊗ₜ[R] y) = f y)
    {V : Submodule R⟦X⟧ N} (hv : span R⸨X⸩ (V : Set N) = ⊤)
    {g : M → M'} {U : Submodule R M} {j : Fin (r + 1)}
    (hu' : span S⟦X⟧ (g '' U) = (D.stage j).toSubmodule)
    (hv' : span S⟦X⟧ (f '' V) = (E.stage j).toSubmodule)
    {c : S ⊗[R] M →ₗ[S] S ⊗[R] N} {b : M' →ₗ[S⟦X⟧] N'}
    (h : ∀ x ∈ U, b (g x) = e (c (1 ⊗ₜ[R] x))) (hF : ∀ y, b (F y) = G (b y))
    (k : ℤ) :
    Set.MapsTo b (D.lattice k j) (E.lattice k j) ↔
      (U.baseChange S).map c ≤ (V.restrictScalars R).baseChange S := by
  have := IsScalarTower.to₁₃₄ S S⟦X⟧ S⸨X⸩ M'
  have := IsScalarTower.to₁₃₄ S S⟦X⟧ S⸨X⸩ N'
  rw [hf.map_baseChange_le_iff_mapsTo_of_lattice he hv hu' hv' h]
  refine D.mapsTo_lattice_iff E (b := b) ?_ hF k j
  intro x
  rw [← coordinate_apply, ← coordinate_apply, coordinate_apply_eq_X_smul,
    coordinate_apply_eq_X_smul, map_smul]

end

variable {ι P Q : Type*} [Finite ι] [AddCommMonoid P] [Module R P] [AddCommMonoid Q] [Module R Q]
    {M N : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] [∀ i, Module R⟦X⟧ (M i)]
    [∀ i, IsScalarTower R R⟦X⟧ (M i)]
    [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    [∀ i, Module R⟦X⟧ (N i)] [∀ i, Module R⸨X⸩ (N i)]
    [∀ i, IsScalarTower R R⟦X⟧ (N i)] [∀ i, IsScalarTower R⟦X⟧ R⸨X⸩ (N i)]

/-- Append finite scalar equations to the differential on the parameters.
They work simultaneously over all test algebras and for all realizations
of the transported bounds as cyclic flags. Compatibility of the evaluated
maps with the expansions and the shifts is required only on solutions
of the original differential. Semilinearity of the candidates is only
required modulo the target stage, with a separate scalar map at each stage.
Finiteness of the image
is also tested separately after restriction and projection at each stage. -/
theorem _root_.LinearMap.exists_prod_baseChange_apply_eq_zero_iff_mapsTo_lattice
    {r : ι → ℕ} (d : P →ₗ[R] Q)
    (U : ∀ i, Fin (r i + 1) → Submodule R⟦X⟧ (M i))
    (V : ∀ i, Fin (r i + 1) → Submodule R⟦X⟧ (N i))
    [∀ i j, Module.Finite R⟦X⟧ (U i j)] [∀ i j, Module.Projective R⟦X⟧ (V i j)]
    (hv : ∀ i j, span R⸨X⸩ (V i j : Set (N i)) = ⊤)
    (b : ∀ i, P →ₗ[R] M i →ₗ[R] N i)
    [∀ i j, Module.Finite R (((b i).compl₁₂ LinearMap.id
      ((U i j).subtype.restrictScalars R)).compr₂ ((V i j).mkQ.restrictScalars R)).range]
    {σ : ∀ i, Fin (r i + 1) → R⟦X⟧ →ₐ[R] R⟦X⟧}
    (hb : ∀ i j p, ∀ c : R⟦X⟧, ∀ x ∈ U i j,
      (V i j).mkQ (b i p (c • x)) = σ i j c • (V i j).mkQ (b i p x)) :
    ∃ (n : (Σ i, Fin (r i + 1)) → ℕ) (δ : P →ₗ[R] ∀ l, Fin (n l) → R),
    ∀ (S : Type u) [CommRing S] [Algebra R S] (z : S ⊗[R] P)
      {M' : ι → Type v} {N' : ι → Type w}
      [∀ i, AddCommGroup (M' i)] [∀ i, Module S (M' i)]
      [∀ i, Module S⟦X⟧ (M' i)] [∀ i, Module S⸨X⸩ (M' i)]
      [∀ i, IsScalarTower S S⟦X⟧ (M' i)] [∀ i, IsScalarTower S⟦X⟧ S⸨X⸩ (M' i)]
      [∀ i, AddCommGroup (N' i)] [∀ i, Module S (N' i)]
      [∀ i, Module S⟦X⟧ (N' i)] [∀ i, Module S⸨X⸩ (N' i)]
      [∀ i, IsScalarTower S S⟦X⟧ (N' i)] [∀ i, IsScalarTower S⟦X⟧ S⸨X⸩ (N' i)]
      [∀ i, Module R⟦X⟧ (N' i)] [∀ i, IsScalarTower R⟦X⟧ S⟦X⟧ (N' i)]
      {p q : ι → Sˣ} {F : ∀ i, M' i ≃ₗ[S] M' i} {G : ∀ i, N' i ≃ₗ[S] N' i}
      {m : ι → ℕ} {a : ι → ℤ} {t t' : ∀ i, Fin (r i) → S} {c c' : ∀ i, Fin (r i) → ℕ}
      {L : ∀ i, ProjectiveLattice S⟦X⟧ S⸨X⸩ (M' i)}
      {K : ∀ i, ProjectiveLattice S⟦X⟧ S⸨X⸩ (N' i)}
      (D : ∀ i, CyclicEndFlag (p i) (F i) (m i) (a i) (t i) (c i) (L i))
      (E : ∀ i, CyclicEndFlag (q i) (G i) (m i) (a i) (t' i) (c' i) (K i))
      {f : ∀ i, N i →ₗ[R⟦X⟧] N' i} (_ : ∀ i, IsBaseChange S⟦X⟧ (f i))
      {e : ∀ i, S ⊗[R] N i →ₗ[S] N' i} (_ : ∀ i y, e i (1 ⊗ₜ[R] y) = f i y)
      {g : ∀ i, M i → M' i}
      (_ : ∀ i j, span S⟦X⟧ (g i '' (U i j : Set (M i))) = ((D i).stage j).toSubmodule)
      (_ : ∀ i j, span S⟦X⟧ (f i '' (V i j : Set (N i))) = ((E i).stage j).toSubmodule)
      (b' : ∀ i, M' i →ₗ[S⟦X⟧] N' i)
      (_ : d.baseChange S z = 0 → ∀ i j, ∀ x ∈ U i j,
        b' i (g i x) = e i ((b i).baseChange₂ S z (1 ⊗ₜ[R] x)))
      (_ : d.baseChange S z = 0 → ∀ i y, b' i (F i y) = G i (b' i y)),
      (d.prod δ).baseChange S z = 0 ↔ d.baseChange S z = 0 ∧
        ∀ i k j, Set.MapsTo (b' i) ((D i).lattice k j) ((E i).lattice k j) := by
  obtain ⟨n, δ, hδ⟩ :=
    QPainleve.exists_baseChange_apply_eq_zero_iff_forall_map_le_of_lattice.{u}
      (ι := Σ i, Fin (r i + 1)) (M := fun l ↦ M l.1) (N := fun l ↦ N l.1)
      (fun l ↦ U l.1 l.2) (fun l ↦ V l.1 l.2) (fun l ↦ hv l.1 l.2)
      (fun l ↦ b l.1) (σ := fun l ↦ σ l.1 l.2) (fun l ↦ hb l.1 l.2)
  refine ⟨n, δ, fun S _ _ z ↦ ?_⟩
  intro M' N' _ _ _ _ _ _ _ _ _ _ _ _ _ _ p q F G m a t t' c c' L K D E
    f hf e he g hU hV b' hb' hF
  rw [LinearMap.prod_baseChange_apply_eq_zero_iff, hδ]
  apply and_congr_right
  intro hz
  have hh (i : ι) (k : ℤ) (j : Fin (r i + 1)) :=
    (D i).mapsTo_lattice_iff_map_baseChange_le (E i) (hf i) (he i) (hv i j)
      (U := (U i j).restrictScalars R) (g := g i) (hU i j) (hV i j)
      (c := (b i).baseChange₂ S z) (b := b' i) (hb' hz i j) (hF hz i) k
  exact ⟨fun h i k j ↦ (hh i k j).mpr (h ⟨i, j⟩),
    fun h l ↦ (hh l.1 0 l.2).mp (h l.1 0 l.2)⟩

end QPainleve.ToricQConnection.CyclicEndFlag
