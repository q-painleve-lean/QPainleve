/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.AffineSubmodule.Restriction

/-! # The global sections of a quotient supported on a chart -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable (R : Type u) [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {M : X.Modules}

namespace AffineSubmoduleData

variable [M.IsQuasicoherent] (D : M.AffineSubmoduleData) (U : X.affineOpens)
    (h : closure D.quotient.stalkSupport ⊆ U.val)

attribute [local instance 50] Scheme.algebraOfOver sectionsBaseModule
attribute [local instance 50] isScalarTower_sectionsBaseModule

/-- Global sections of a quotient carried by an affine chart identify with
the quotient of sections on that chart. Restrict a representative before
taking its class, without a lifting assumption on global sections. -/
def globalSectionsQuotientEquiv :
    Γ(D.quotient, ⊤) ≃ₗ[R] Γ(M, U) ⧸ D.submodule U :=
  have := D.quotient.isIso_map_of_inf_le_of_closure_stalkSupport_subset U.val.leTop
    inf_le_left h
  let f := (((sectionsBasePresheafFunctor R).obj D.quotient).map U.val.leTop.op).hom
  have hf : Function.Bijective f := by
    have he : ⇑f = ⇑(D.quotient.presheaf.map U.val.leTop.op) :=
      funext (sectionsBasePresheafFunctor_obj_map_hom_apply R D.quotient U.val.leTop.op)
    rw [he]
    exact ConcreteCategory.bijective_of_isIso _
  globalSectionsLinearEquivSectionsBaseTop R D.quotient ≪≫ₗ
    LinearEquiv.ofBijective f hf ≪≫ₗ (D.sectionsQuotientEquiv U).restrictScalars R

/-- The comparison is computed by restriction followed by the affine comparison. -/
theorem globalSectionsQuotientEquiv_apply (s : Γ(D.quotient, ⊤)) :
    D.globalSectionsQuotientEquiv R U h s =
      D.sectionsQuotientEquiv U (D.quotient.presheaf.map U.val.leTop.op s) := by
  change D.sectionsQuotientEquiv U
    ((((sectionsBasePresheafFunctor R).obj D.quotient).map U.val.leTop.op).hom
      (globalSectionsLinearEquivSectionsBaseTop R D.quotient s)) = _
  rw [globalSectionsLinearEquivSectionsBaseTop_apply, sectionsBasePresheafFunctor_obj_map_hom_apply]

/-- A class coming from a global section is represented by its restriction. -/
@[simp] theorem globalSectionsQuotientEquiv_π_app (s : Γ(M, ⊤)) :
    D.globalSectionsQuotientEquiv R U h (D.π.app ⊤ s) =
      Submodule.Quotient.mk (M.presheaf.map U.val.leTop.op s) := by
  rw [globalSectionsQuotientEquiv_apply]
  exact (congrArg (D.sectionsQuotientEquiv U)
    (D.π.mapPresheaf.naturality_apply U.val.leTop.op s).symm).trans
      (D.sectionsQuotientEquiv_π_app U _)

end AffineSubmoduleData

end AlgebraicGeometry.Scheme.Modules
