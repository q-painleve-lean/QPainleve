/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.RelativeProj.Map

import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Maps

/-!
# Relative projective spectra of isomorphic graded algebras

Applying `CategoryTheory.CommMon.relativeProjMap` to both directions of a graded
algebra isomorphism gives a relative projective isomorphism over the base. On each
affine chart it is induced by the isomorphism on graded sections.
-/

public noncomputable section

open AlgebraicGeometry

namespace CategoryTheory.CommMon

universe u

variable {X : Scheme.{u}} {A B : CommMon (GradedObject ℕ X.Modules)}

variable [∀ n, (A.X n).IsQuasicoherent] [∀ n, (B.X n).IsQuasicoherent]

/-- The inverse projective comparison is induced by the inverse graded isomorphism. -/
@[simp]
theorem relativeProjMapIso_symm (e : A ≅ B) :
    (relativeProjMapIso e).symm = relativeProjMapIso e.symm := by
  apply Iso.ext
  rw [Iso.symm_hom, relativeProjMapIso_inv, relativeProjMapIso_hom]
  rfl

/-- On the chart over an affine open, the isomorphism is induced by the map
on graded sections there. -/
@[reassoc]
theorem relativeProjCover_f_relativeProjMapIso_hom (e : A ≅ B) (U : X.AffineZariskiSite) :
    B.relativeProjCover.f U ≫ (relativeProjMapIso e).hom =
      Proj.map (gradedSectionsGradedHom e.hom U.toOpens)
        (irrelevant_le_map_of_isIso e.hom U.toOpens) ≫
        A.relativeProjCover.f U := by
  rw [relativeProjMapIso_hom, relativeProjCover_f_relativeProjMap, relativeProjFunctorMap_app]
  rfl

end CategoryTheory.CommMon
