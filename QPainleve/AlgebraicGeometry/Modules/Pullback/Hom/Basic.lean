/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module


public import QPainleve.AlgebraicGeometry.Modules.Pullback.InternalHom
public import TauCeti.AlgebraicGeometry.Cohomology.BaseChange.Canonical
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.Flat
import TauCeti.AlgebraicGeometry.Modules.InternalHom.Quasicoherent

/-! # Base change of morphisms of module sheaves

The tensor comparison is defined for any commuting square over affine bases.
It is obtained from degree-zero cohomology and the internal Hom comparison.
In particular flat base change commutes with Hom out of a finitely presented
sheaf on a quasi-compact and quasi-separated scheme.
-/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TensorProduct
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry

universe u

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of S))] {g : Y ⟶ X}
    (H : CommSq g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    (M N : X.Modules)

/-- Scalar extension of pullback on sheaf morphisms. -/
def homBaseChange :
    S ⊗[R] (M ⟶ N) →ₗ[S] ((Scheme.Modules.pullback g).obj M ⟶
      (Scheme.Modules.pullback g).obj N) :=
  let e := homLinearEquivCohomologyZeroIhom R M N
  let e' := homLinearEquivCohomologyZeroIhom S ((Scheme.Modules.pullback g).obj M)
    ((Scheme.Modules.pullback g).obj N)
  let c := ((Scheme.Modules.pullback g).ihomComparison M).app N
  e'.symm.toLinearMap.comp ((cohomologyMapBaseLinear S Y c 0).comp
    ((cohomologyBaseChange H ((ihom M).obj N) 0).comp (e.baseChange R S _ _).toLinearMap))

@[simp]
theorem homBaseChange_tmul (s : S) (f : M ⟶ N) :
    homBaseChange H M N (s ⊗ₜ[R] f) = s • (Scheme.Modules.pullback g).map f := by
  apply (homLinearEquivCohomologyZeroIhom S _ _).injective
  simp only [homBaseChange, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply, LinearEquiv.baseChange_tmul, cohomologyBaseChange_tmul,
    _root_.map_smul, homLinearEquivCohomologyZeroIhom_apply,
    g.homAddEquivCohomologyZeroIhom_pullback_map, coe_cohomologyMapBaseLinear]

/-- If the sheaf-level comparison is invertible, base change for ordinary
morphisms is equivalent to degree-zero base change on the internal Hom. -/
theorem bijective_homBaseChange_iff
    [IsIso (((Scheme.Modules.pullback g).ihomComparison M).app N)] :
    Function.Bijective (homBaseChange H M N) ↔
      Function.Bijective (cohomologyBaseChange H ((ihom M).obj N) 0) := by
  let c := ((Scheme.Modules.pullback g).ihomComparison M).app N
  have hc : Function.Bijective (cohomologyMapBaseLinear S Y c 0) := by
    rw [coe_cohomologyMapBaseLinear]
    exact cohomologyMap_bijective_of_isIso c 0
  simp only [homBaseChange, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap]
  rw [(LinearEquiv.bijective _).of_comp_iff', hc.of_comp_iff',
    (LinearEquiv.bijective _).of_comp_iff]

variable (D : IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R S))))

/-- Flat base change for sheaf morphisms. The source of a morphism
only needs finite presentation and the target may have infinite rank. -/
theorem bijective_homBaseChange_of_flat [Module.Flat R S] [CompactSpace X]
    [QuasiSeparatedSpace X] [M.IsFinitePresentation] [N.IsQuasicoherent] :
    Function.Bijective (homBaseChange D.toCommSq M N) := by
  have hf : Flat (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
    Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr ‹_›)
  have : Flat g := MorphismProperty.of_isPullback (P := @Flat) D.flip hf
  have := g.isIso_pullback_ihomComparison_app M N
  exact (bijective_homBaseChange_iff D.toCommSq M N).mpr
    (bijective_cohomologyBaseChange_zero D _)

end TauCeti.AlgebraicGeometry
