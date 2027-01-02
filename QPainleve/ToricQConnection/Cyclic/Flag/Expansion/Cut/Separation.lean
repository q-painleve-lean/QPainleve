/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Cut.Rows
import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Separation
import QPainleve.LinearAlgebra.TensorProduct.Intersection.Finite

/-! # Universal joint separation for the rows at one end -/

public noncomputable section

open scoped PowerSeries LaurentSeries Pointwise
open AlgebraicGeometry CategoryTheory MonoidalCategory LaurentPolynomial Submodule
open AlgebraicGeometry.Scheme.Modules

open TauCeti TauCeti.LaurentSeries
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine

namespace QPainleve.ToricQConnection.CyclicEndFlag

universe u

variable (R : Type u) [CommRing R]

local notation "D(" A "," i ")" =>
  Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule A (Fin 2 → A)) (coord A i)
local notation "U(" A ")" => D(A,0) ⊓ D(A,1)

attribute [local instance] Scheme.algebraOfOver sectionsBaseModule

open scoped TorusAtZero

variable {M : (projectiveLine R).Modules}
    {ι : Fin 2 → Type*} {A : ∀ i, ι i → Type*}
    [∀ i j, AddCommGroup (A i j)] [∀ i j, Module R (A i j)]
    [∀ i j, Module R⟦X⟧ (A i j)] [∀ i j, Module R⸨X⸩ (A i j)]
    [∀ i j, IsScalarTower R R⟦X⟧ (A i j)] [∀ i j, IsScalarTower R⟦X⟧ R⸨X⸩ (A i j)]
    {L : ∀ i j, ProjectiveLattice R⟦X⟧ R⸨X⸩ (A i j)}
    {p : ∀ i, ι i → Rˣ} {F : ∀ i j, A i j ≃ₗ[R] A i j}
    {m r : ∀ i, ι i → ℕ} {a : ∀ i, ι i → ℤ}
    {t : ∀ i j, Fin (r i j) → R} {d : ∀ i j, Fin (r i j) → ℕ}
    (D : ∀ i j, CyclicEndFlag (p i j) (F i j) (m i j) (a i j) (t i j) (d i j) (L i j))
    (π : ∀ i, torusExpansionModule R M i ≃ₗ[R⸨X⸩] ∀ j, A i j)

variable (i : Fin 2) [Finite (ι i)]

/-- A single end separates all torus sections even after tensoring by
an arbitrary coefficient module. The cuts need only be unbounded on each
row of this end separately. Both the degrees and the flag positions may
vary with the test. -/
theorem iInf_iInf_range_lTensor_cutRow_eq_bot
    (hm : letI := laurentModuleAt R M i
      Module.Projective R[T;T⁻¹] Γ(M, U(R)))
    {κ : Type*} (k : κ → (Σ i, ι i) → ℤ) (s : κ → ∀ i j, Fin (r i j + 1))
    (hk : ∀ j (n : ℤ), ∃ x, n ≤ k x ⟨i, j⟩) (V : Type*) [AddCommMonoid V] [Module R V] :
    ⨅ x, ⨅ j : ι i, LinearMap.range
      ((cutRow R D π (s x) ⟨i, j⟩ (k x ⟨i, j⟩)).subtype.lTensor V) = ⊥ := by
  refine Eq.trans (iInf_congr fun x ↦ ?_)
    (iInf_range_lTensor_jointPreimage_eq_bot R i (D i)
      (π := (π i).toLinearMap) (π i).bijective hm (fun x j ↦ k x ⟨i, j⟩)
      (fun x ↦ s x i) hk V)
  rw [← range_lTensor_iInf_of_surjective_pi_mkQ V
    (surjective_pi_mkQ_cutRow R D π (s x) (k x) i)]
  refine congrArg (fun P : Submodule R Γ(M, U(R)) ↦ LinearMap.range (P.subtype.lTensor V)) ?_
  ext z
  simp only [mem_iInf, mem_cutRow, mem_jointPreimage, torusExpansionComponents_apply,
    LinearEquiv.coe_toLinearMap]

end QPainleve.ToricQConnection.CyclicEndFlag
