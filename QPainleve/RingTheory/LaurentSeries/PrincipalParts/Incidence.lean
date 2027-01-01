/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.PowerSeries.Incidence
public import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Projective
public import QPainleve.RingTheory.TensorProduct.CentralBaseChange.Inclusion
import TauCeti.Algebra.Module.LocalizedModule.Submodule
import TauCeti.Algebra.Module.Torsion.Basic

/-!
# Scalar equations for maps of formal lattices

The target principal parts are projective over the coefficient ring,
although they may have infinite rank. Their torsion over the power series
ring allows the same equations to test the actual formal lattices over
every test algebra.
-/

public section

open scoped PowerSeries LaurentSeries TensorProduct
open Submodule

universe u

variable {R : Type*} [CommRing R]

namespace QPainleve

variable {ι P : Type*} [Finite ι] [AddCommMonoid P] [Module R P]
    {M N : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] [∀ i, Module R⟦X⟧ (M i)]
    [∀ i, IsScalarTower R R⟦X⟧ (M i)]
    [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    [∀ i, Module R⟦X⟧ (N i)] [∀ i, Module R⸨X⸩ (N i)]
    [∀ i, IsScalarTower R R⟦X⟧ (N i)] [∀ i, IsScalarTower R⟦X⟧ R⸨X⸩ (N i)]

/-- A finite system of scalar equations tests whether a family of maps
carries prescribed finite power series submodules into spanning projective
lattices. The power series action may be twisted separately at each index. -/
theorem exists_baseChange_apply_eq_zero_iff_forall_map_le_of_lattice
    (U : ∀ i, Submodule R⟦X⟧ (M i)) (V : ∀ i, Submodule R⟦X⟧ (N i))
    [∀ i, Module.Finite R⟦X⟧ (U i)] [∀ i, Module.Projective R⟦X⟧ (V i)]
    (hv : ∀ i, span R⸨X⸩ (V i : Set (N i)) = ⊤)
    (b : ∀ i, P →ₗ[R] M i →ₗ[R] N i)
    [∀ i, Module.Finite R (((b i).compl₁₂ LinearMap.id
      ((U i).subtype.restrictScalars R)).compr₂ ((V i).mkQ.restrictScalars R)).range]
    {σ : ι → R⟦X⟧ →ₐ[R] R⟦X⟧}
    (h : ∀ i p, ∀ a : R⟦X⟧, ∀ x ∈ U i,
      (V i).mkQ (b i p (a • x)) = σ i a • (V i).mkQ (b i p x)) :
    ∃ (n : ι → ℕ) (δ : P →ₗ[R] ∀ i, Fin (n i) → R),
      ∀ (S : Type u) [CommRing S] [Algebra R S] (z : S ⊗[R] P),
        δ.baseChange S z = 0 ↔ ∀ i,
          (((U i).restrictScalars R).baseChange S).map ((b i).baseChange₂ S z) ≤
            ((V i).restrictScalars R).baseChange S := by
  have (i : ι) : Module.Projective R (N i ⧸ V i) :=
    projective_quotient_restrictScalars (hv i)
  exact exists_baseChange_apply_eq_zero_iff_forall_map_le_of_semilinear
    (A := fun _ ↦ R⟦X⟧) (B := fun _ ↦ R⟦X⟧) U V b h

end QPainleve

namespace IsBaseChange

variable {S M N M' N' : Type*} [CommRing S] [Algebra R S]
    [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module S⟦X⟧ M']
    [AddCommGroup N] [Module R N] [Module R⟦X⟧ N] [Module R⸨X⸩ N]
    [IsScalarTower R R⟦X⟧ N] [IsScalarTower R⟦X⟧ R⸨X⸩ N]
    [AddCommGroup N'] [Module S N'] [Module R⟦X⟧ N'] [Module S⟦X⟧ N']
    [IsScalarTower S S⟦X⟧ N'] [IsScalarTower R⟦X⟧ S⟦X⟧ N']

/-- If the bounds over the test algebra are generated over power series by
the original bounds, the tensor test is equivalent to actual inclusion in
the new target lattice. There is no flatness assumption on the test algebra. -/
theorem map_baseChange_le_iff_mapsTo_of_lattice
    {f : N →ₗ[R⟦X⟧] N'} (hf : IsBaseChange S⟦X⟧ f)
    {e : S ⊗[R] N →ₗ[S] N'} (he : ∀ y, e (1 ⊗ₜ[R] y) = f y)
    {V : Submodule R⟦X⟧ N} (hv : span R⸨X⸩ (V : Set N) = ⊤)
    {g : M → M'} {U : Submodule R M} {U' : Submodule S⟦X⟧ M'} {V' : Submodule S⟦X⟧ N'}
    (hu' : span S⟦X⟧ (g '' U) = U') (hv' : span S⟦X⟧ (f '' V) = V')
    {a : S ⊗[R] M →ₗ[S] S ⊗[R] N} {b : M' →ₗ[S⟦X⟧] N'}
    (h : ∀ x ∈ U, b (g x) = e (a (1 ⊗ₜ[R] x))) :
    (U.baseChange S).map a ≤ (V.restrictScalars R).baseChange S ↔
      Set.MapsTo b U' V' := by
  have ht : Module.IsTorsion' (N ⧸ V) (Submonoid.powers (PowerSeries.X : R⟦X⟧)) := by
    rw [isTorsion'_quotient_iff]
    exact (span_eq_top_iff_forall_exists_smul_mem (Submonoid.powers _) (F := R⸨X⸩)).mp hv
  rw [hf.map_baseChange_le_iff_map_span_image_le_of_isTorsion'_X he ht U g a b h,
    hu', hv', map_le_iff_le_comap]
  rfl

end IsBaseChange
