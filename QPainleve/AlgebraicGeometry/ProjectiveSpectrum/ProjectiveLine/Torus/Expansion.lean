/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Sections
public import QPainleve.RingTheory.LaurentSeries.Polynomial.Lattice
import TauCeti.Algebra.Module.LocalizedModule.Submodule

/-!
# Regularity of torus sections by formal expansion at either end

A quasicoherent sheaf suffices for the membership test. Even when
restriction kills sections, the expansion recovers exactly the chart image.
-/

public noncomputable section

open scoped PowerSeries LaurentSeries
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

variable (M : (projectiveLine R).Modules)

variable (i : Fin 2)

section

variable {V : Type*} [AddCommGroup V] [Module R[T;T⁻¹] V] [Module R⸨X⸩ V]
    [IsScalarTower R[T;T⁻¹] R⸨X⸩ V] [Module R⟦X⟧ V] [IsScalarTower R⟦X⟧ R⸨X⸩ V]

/-- At either end a torus section extends over the chart if and only if its
Laurent expansion lies in the power series span of the chart sections. -/
theorem mem_chartRange_iff_mem_span_powerSeries [M.IsQuasicoherent]
    : letI := laurentModuleAt R M i
      ∀ {j : Γ(M, U) →ₗ[R[T;T⁻¹]] V}, IsBaseChange R⸨X⸩ j → ∀ x : Γ(M, U),
      x ∈ chartRange R M i ↔ j x ∈ Submodule.span R⟦X⟧ (j '' chartRange R M i) := by
  let := laurentModuleAt R M i
  intro j hj x
  let := Module.compHom Γ(M, U) (algebraMap (Polynomial R) R[T;T⁻¹])
  have := IsScalarTower.of_compHom (Polynomial R) R[T;T⁻¹] Γ(M, U)
  let L : Submodule (Polynomial R) Γ(M, U) :=
    { carrier := chartRange R M i
      zero_mem' := ⟨0, map_zero _⟩
      add_mem' := by
        rintro _ _ ⟨y, rfl⟩ ⟨z, rfl⟩
        exact ⟨y + z, map_add _ _ _⟩
      smul_mem' := by
        intro p y hy
        change (Polynomial.toLaurent p) • y ∈ chartRange R M i
        rw [laurentModuleAt_smul]
        exact mapsTo_smul_chartRange R M i p hy }
  have hL : Submodule.span R[T;T⁻¹] (L : Set Γ(M, U)) = ⊤ := by
    rw [Submodule.span_eq_top_iff_forall_exists_smul_mem (Submonoid.powers Polynomial.X)]
    intro y
    obtain ⟨n, hn⟩ := exists_T_smul_mem_chartRange R M i y
    refine ⟨Polynomial.X ^ n, ⟨n, rfl⟩, ?_⟩
    change Polynomial.toLaurent ((Polynomial.X : Polynomial R) ^ n) • y ∈ chartRange R M i
    rwa [Polynomial.toLaurent_X_pow, laurentModuleAt_smul]
  have hb := L.isBaseChange_subtype_of_span_eq_top (Submonoid.powers Polynomial.X) hL
  have he : Set.range (j ∘ L.subtype) = j '' chartRange R M i := by
    rw [Set.range_comp, ← LinearMap.coe_range, Submodule.range_subtype]
    rfl
  rw [← he, ← hb.mem_range_iff_mem_span_powerSeries hj, Submodule.range_subtype]
  rfl

end

end TauCeti.AlgebraicGeometry.projectiveLine
