/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.Ample
public import QPainleve.AlgebraicGeometry.Blowup.Projective.TwistedIdeal
import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
import QPainleve.AlgebraicGeometry.LineBundle.Ample
import QPainleve.AlgebraicGeometry.LineBundle.GlobalGeneration
import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Embedding
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample

/-!
# Projectivity of blowups of projective schemes

A blowup of a projective scheme in a center of finite type is projective over the
same coefficient ring. An ample twist of the ideal sheaf admits finite global
generators, giving a closed graph in the product of the base with projective space.
Noetherian coefficient rings make the finite-type hypothesis on the ideal automatic.
-/

public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry TauCeti.SymmetricAlgebra

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{u}} (I : X.IdealSheafData) (R : Type u) [CommRing R]
  [X.Over (Spec (.of R))] [X.IsProjectiveOver R]

/-- Over a Noetherian coefficient ring, every blowup of a projective scheme is projective. -/
theorem isProjectiveOver_blowup_of_isNoetherianRing [IsNoetherianRing R] :
    let : I.blowup.Over (Spec (.of R)) := ⟨I.blowupToBase ≫ (X ↘ Spec (.of R))⟩
    I.blowup.IsProjectiveOver R := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of R))
  let : I.blowup.Over (Spec (.of R)) := ⟨I.blowupToBase ≫ (X ↘ Spec (.of R))⟩
  let : I.blowupToBase.IsOver (Spec (.of R)) := ⟨rfl⟩
  let : IsProper I.blowupToBase := I.isProper_blowupToBase_of_isLocallyNoetherian
  exact I.isProjectiveOver_blowup R

end AlgebraicGeometry.Scheme.IdealSheafData
