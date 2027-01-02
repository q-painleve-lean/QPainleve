/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.GlobalSections

/-! # Sections on the pullback to an affine chart -/

public noncomputable section

open CategoryTheory
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (M : X.Modules) {U : X.Opens} (hU : IsAffineOpen U)

/-- Sections on an affine open identify with the global sections of the
pullback to its canonical spectrum, without a quasi-coherence assumption. -/
def fromSpecPullbackSectionsEquiv :
    Γ(M, U) ≃ₗ[Γ(X, U)] moduleSpecΓFunctor.obj ((pullback hU.fromSpec).obj M) :=
  (M.fromSpecSectionsEquiv hU).trans
    (moduleSpecΓFunctor.mapIso ((restrictFunctorIsoPullback hU.fromSpec).app M)).toLinearEquiv

theorem fromSpecPullbackSectionsEquiv_apply (x : Γ(M, U)) :
    M.fromSpecPullbackSectionsEquiv hU x =
      moduleSpecΓFunctor.map ((restrictFunctorIsoPullback hU.fromSpec).app M).hom
        (M.fromSpecSectionsEquiv hU x) := by rfl

variable [M.IsQuasicoherent] {S : CommRingCat.{u}} (φ : Γ(X, U) ⟶ S)

/-- Extending scalars on an affine open computes sections on the corresponding
affine pullback. The ring map need not be flat. -/
def fromSpecPullbackSectionsEquivBaseChange :
    let := φ.hom.toAlgebra
    S ⊗[Γ(X, U)] Γ(M, U) ≃ₗ[S] moduleSpecΓFunctor.obj
      ((pullback (Spec.map φ)).obj ((pullback hU.fromSpec).obj M)) :=
  let := φ.hom.toAlgebra
  (LinearEquiv.baseChange _ S _ _ (M.fromSpecPullbackSectionsEquiv hU)).trans
    (φ.moduleSpecΓPullbackIso ((pullback hU.fromSpec).obj M)).toLinearEquiv

@[simp]
theorem fromSpecPullbackSectionsEquivBaseChange_one_tmul (x : Γ(M, U)) :
    let := φ.hom.toAlgebra
    M.fromSpecPullbackSectionsEquivBaseChange hU φ ((1 : S) ⊗ₜ[Γ(X, U)] x) =
      (Spec.map φ).pullbackSections ((pullback hU.fromSpec).obj M) ⊤
        (M.fromSpecPullbackSectionsEquiv hU x) := by
  let := φ.hom.toAlgebra
  exact φ.moduleSpecΓPullbackIso_hom_one_tmul _ _

end AlgebraicGeometry.Scheme.Modules

namespace CommRingCat.Hom

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

/-- The range of the pulled back map is the image of the scalar extension
of the range. Quasi-coherence of the source suffices. -/
@[simp]
theorem map_range_moduleSpecΓPullback {R S : CommRingCat.{u}} (φ : R ⟶ S)
    {M N : (Spec R).Modules} [M.IsQuasicoherent] (f : M ⟶ N) :
    (dsimp% (letI := φ.hom.toAlgebra;
      ((LinearMap.range (moduleSpecΓFunctor.map f).hom).baseChange S).map
        ((φ.moduleSpecΓPullback.app N).hom))) =
      LinearMap.range (moduleSpecΓFunctor.map ((pullback (Spec.map φ)).map f)).hom := by
  let := φ.hom.toAlgebra
  have he := φ.moduleSpecΓPullback.naturality f
  simp only [Functor.comp_map] at he
  erw [← LinearMap.range_baseChange, ← LinearMap.range_comp]
  change LinearMap.range (((ModuleCat.extendScalars φ.hom).map (moduleSpecΓFunctor.map f) ≫
    φ.moduleSpecΓPullback.app N).hom) = _
  rw [he, ModuleCat.hom_comp, LinearMap.range_comp_of_range_eq_top]
  rw [← φ.moduleSpecΓPullbackIso_hom]
  exact ModuleCat.range_eq_top_of_epi _

end CommRingCat.Hom
