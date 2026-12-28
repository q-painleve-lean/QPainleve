/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.FittingIdeal.Vanishing
public import TauCeti.AlgebraicGeometry.ResidueField

/-! # Detection of epimorphisms on geometric points -/

public noncomputable section

open CategoryTheory
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y T : Scheme.{u}} {M N : Y.Modules} (φ : M ⟶ N)
    [(cokernel φ).IsQuasicoherent] [(cokernel φ).IsFiniteType]

/-- Testing epimorphy on geometric points requires no finiteness of
the source or target if the cokernel is quasicoherent of finite type. -/
theorem Hom.epi_iff_forall_geometric :
    Epi φ ↔ ∀ {K : Type u} [Field K] [IsAlgClosed K] (x : Spec (.of K) ⟶ Y),
      Epi ((pullback x).map φ) := by
  refine ⟨fun h _ _ _ _ ↦ by infer_instance, fun h ↦ ?_⟩
  exact epi_of_forall_epi_pullback_of_jointlySurjective φ Y.fromSpecAlgebraicClosure
    (fun y ↦ ⟨y, default, Scheme.fromSpecAlgebraicClosure_apply _ _ _⟩) (fun _ ↦ h _)

end AlgebraicGeometry.Scheme.Modules
