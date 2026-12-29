/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic.FiniteSupport
import QPainleve.AlgebraicGeometry.VectorBundle.Field
import TauCeti.AlgebraicGeometry.Cohomology.Flasque

/-! # Euler characteristic of modules with finite support over a field -/

public section

universe u

open CategoryTheory Limits TopologicalSpace Order TauCeti.AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Modules

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (M : X.Modules)

/-- On a Jacobson scheme over a field, finite support makes Euler characteristic
one equivalent to invertibility of the direct image. -/
theorem isInvertible_pushforward_iff_eulerCharBelow_eq_one [JacobsonSpace X]
    (h : M.stalkSupport.Finite) (n : ℕ) :
    TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible _
      ((pushforward (X ↘ Spec (.of k))).obj M) ↔ eulerCharBelow k X M (n + 1) = 1 := by
  let f := X ↘ Spec (.of k)
  let : f.IsOver (Spec (.of k)) := ⟨by simp [f, specOverSpec_over]⟩
  let e := ((pushforward f).obj M).globalSectionsModuleSpecΓLinearEquiv.symm.trans
    (pushforwardGlobalSectionsBaseLinearEquiv k f M)
  have h : {x | Nontrivial (M.presheaf.stalk x)}.Finite := by
    simpa only [← mem_stalkSupport, Set.ofPred_mem_eq] using h
  rw [isInvertible_iff_finrank_eq_one,
    M.eulerCharBelow_eq_finrank_globalSections_of_finite_support k h n, e.finrank_eq]
  exact_mod_cast Iff.rfl

variable [LocallyOfFiniteType (X ↘ Spec (.of k))] [M.IsQuasicoherent] [M.IsFiniteType]

/-- For coherent sheaves supported on finitely many points, nonpositive
Euler characteristic forces vanishing. -/
theorem isZero_of_finite_stalkSupport_of_eulerCharBelow_nonpos
    (h : M.stalkSupport.Finite) {n : ℕ} (hχ : eulerCharBelow k X M (n + 1) ≤ 0) : IsZero M := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (X ↘ Spec (.of k))
  have h : {x | Nontrivial (M.presheaf.stalk x)}.Finite := by
    simpa only [← mem_stalkSupport, Set.ofPred_mem_eq] using h
  have := M.moduleFinite_globalSections_of_finite_support k h
  rw [M.eulerCharBelow_eq_finrank_globalSections_of_finite_support k h n] at hχ
  have : Subsingleton Γ(M, ⊤) :=
    (Module.finrank_eq_zero_iff_of_free k _).mp (by omega)
  exact M.isZero_of_subsingleton_globalSections_of_finite_support h


end AlgebraicGeometry.Scheme.Modules
