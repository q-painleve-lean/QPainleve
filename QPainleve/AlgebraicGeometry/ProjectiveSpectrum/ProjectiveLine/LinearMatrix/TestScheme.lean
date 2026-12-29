/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.LinearMatrix.Exact
import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.BaseChange

/-! # Presentations along composites of affine base changes -/

public section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open scoped CategoryTheory.Limits

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable {R A C : CommRingCat.{u}} {I J : Type} [Finite I] [Finite J]

/-- If the sheaf on the chart is flat over the chart, a matrix chosen
there works over every affine test scheme mapping to that chart, with
entries evaluated by the test morphism. -/
theorem HasLinearPresentation.of_spec_comp
    {p : Spec A ⟶ Spec R} {M : (projectiveLine R).Modules}
    {B : Matrix J I (Fin 2 → A)}
    (hB : let : Algebra R A := (Spec.preimage p).hom.toAlgebra
          HasLinearPresentation A ((pullback (baseChangeProjection R A)).obj M) B)
    (hM : let : Algebra R A := (Spec.preimage p).hom.toAlgebra
          ((pullback (baseChangeProjection R A)).obj M).IsFlatOver
            (projectiveLine A ↘ Spec (.of A)))
    (q : Spec C ⟶ Spec A) :
    let : Algebra R C := (Spec.preimage (q ≫ p)).hom.toAlgebra
    HasLinearPresentation C ((pullback (baseChangeProjection R C)).obj M)
      (B.map fun v i ↦ (Spec.preimage q).hom (v i)) := by
  let : Algebra R A := (Spec.preimage p).hom.toAlgebra
  let : Algebra A C := (Spec.preimage q).hom.toAlgebra
  intro _
  have : IsScalarTower R A C := IsScalarTower.of_algebraMap_eq fun r ↦ by
    change (Spec.preimage (q ≫ p)).hom r = (Spec.preimage q).hom ((Spec.preimage p).hom r)
    rw [Spec.preimage_comp]
    rfl
  exact (hB.baseChange C hM).of_iso ((pullbackComp _ _).app M ≪≫
      (pullbackCongr (baseChangeProjection_comp_baseChangeProjection R A C)).app M)

end TauCeti.AlgebraicGeometry.projectiveLine
