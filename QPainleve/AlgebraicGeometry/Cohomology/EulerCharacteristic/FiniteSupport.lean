/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic.FiniteSupport
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic.Length
import QPainleve.AlgebraicGeometry.VectorBundle.Field
import TauCeti.AlgebraicGeometry.Cohomology.Flasque

/-! # Euler characteristic of modules with finite support over Artinian bases -/

public section

universe u

open CategoryTheory Limits TopologicalSpace Order TauCeti.AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Modules

/-- Finite support makes the full Euler characteristic agree with every positive truncation. -/
theorem lengthEulerChar_eq_eulerCharBelow_of_finite_stalkSupport (k : Type u) [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [JacobsonSpace X] (M : X.Modules)
    (h : M.stalkSupport.Finite) (n : ℕ) :
    lengthEulerChar k M = eulerCharBelow k X M (n + 1) := by
  refine lengthEulerChar_eq_eulerCharBelow k M ?_
  rintro (_ | i) hi
  · omega
  · exact M.subsingleton_cohomology_succ_of_finite_support
      (h.subset fun _ hx ↦ mem_stalkSupport.mpr hx) i

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (M : X.Modules)

/-- On a Jacobson scheme over a field, finite support makes Euler characteristic
one equivalent to invertibility of the direct image. -/
theorem isInvertible_pushforward_iff_eulerCharBelow_eq_one [JacobsonSpace X]
    (h : M.stalkSupport.Finite) (n : ℕ) :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible _
      ((pushforward (X ↘ Spec (.of k))).obj M) ↔ eulerCharBelow k X M (n + 1) = 1 := by
  replace h : {x | Nontrivial (M.presheaf.stalk x)}.Finite :=
    h.subset fun _ hx ↦ mem_stalkSupport.mpr hx
  let f := X ↘ Spec (.of k)
  let : f.IsOver (Spec (.of k)) := ⟨by simp [f, specOverSpec_over]⟩
  let e := ((pushforward f).obj M).globalSectionsModuleSpecΓLinearEquiv.symm.trans
    (pushforwardGlobalSectionsBaseLinearEquiv k f M)
  rw [isInvertible_iff_finrank_eq_one,
    M.eulerCharBelow_eq_finrank_globalSections_of_finite_support k h n, e.finrank_eq]
  exact_mod_cast Iff.rfl

variable [LocallyOfFiniteType (X ↘ Spec (.of k))] [M.IsQuasicoherent] [M.IsFiniteType]

/-- For coherent sheaves supported on finitely many points, nonpositive
Euler characteristic forces vanishing. -/
theorem isZero_of_finite_stalkSupport_of_eulerCharBelow_nonpos
    (h : M.stalkSupport.Finite) {n : ℕ} (hχ : eulerCharBelow k X M (n + 1) ≤ 0) : IsZero M := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of k))
  replace h : {x | Nontrivial (M.presheaf.stalk x)}.Finite :=
    h.subset fun _ hx ↦ mem_stalkSupport.mpr hx
  have := M.moduleFinite_globalSections_of_finite_support k h
  rw [M.eulerCharBelow_eq_finrank_globalSections_of_finite_support k h n] at hχ
  have : Subsingleton Γ(M, ⊤) :=
    (Module.finrank_eq_zero_iff_of_free k _).mp (by omega)
  exact M.isZero_of_subsingleton_globalSections_of_finite_support h

/-- On a scheme locally of finite type over an Artinian ring, a finite-support
coherent sheaf with nonpositive length Euler characteristic vanishes. -/
theorem isZero_of_finite_stalkSupport_of_lengthEulerChar_nonpos
    (R : Type u) [CommRing R] [IsArtinianRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    [LocallyOfFiniteType (X ↘ Spec (.of R))] (M : X.Modules) [M.IsQuasicoherent]
    [M.IsFiniteType] (h : M.stalkSupport.Finite) (hχ : lengthEulerChar R M ≤ 0) : IsZero M := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of R))
  replace h : {x | Nontrivial (M.presheaf.stalk x)}.Finite :=
    h.subset fun _ hx ↦ mem_stalkSupport.mpr hx
  have := M.moduleFinite_cohomology_of_finite_support R h 0
  rw [lengthEulerChar_eq_sum_range R M (n := 1) (by
    rintro (_ | j) hj
    · omega
    · exact M.subsingleton_cohomology_succ_of_finite_support h j),
    Finset.sum_range_one, pow_zero, one_mul] at hχ
  have hz : (Module.length R (Cohomology M 0)).toNat = 0 := by omega
  have : Subsingleton (Cohomology M 0) :=
    Module.length_eq_zero_iff.mp ((ENat.toNat_eq_zero.mp hz).resolve_right Module.length_ne_top)
  have := (cohomologyZeroBaseLinearEquiv R X M).surjective.subsingleton
  exact M.isZero_of_subsingleton_globalSections_of_finite_support h

end AlgebraicGeometry.Scheme.Modules
