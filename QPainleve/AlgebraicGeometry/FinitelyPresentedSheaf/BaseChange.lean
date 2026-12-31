/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module


public import QPainleve.AlgebraicGeometry.Modules.Pullback.Hom.Basic
public import QPainleve.CategoryTheory.Linear.ScalarExtension
public import TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.Linear
public import TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf.Pullback
import TauCeti.CategoryTheory.Linear.FullyFaithful
import TauCeti.LinearAlgebra.LinearEquiv.Basic
import QPainleve.AlgebraicGeometry.Modules.Pullback.Scalar

/-! # Extending the category of finitely presented sheaves along the base ring -/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TensorProduct
open AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf

universe u

variable {R S : Type u} [CommRing R] [CommRing S]
    {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of S))] {g : Y ⟶ X}

/-- Pullback is semilinear over the map of constants in the base square. -/
theorem pullback_map_smul {φ : R →+* S}
    (H : CommSq g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R)) (Spec.map (CommRingCat.ofHom φ)))
    {M N : FinitelyPresentedSheaf X} (r : R) (f : M ⟶ N) :
    (pullback g).map (r • f) = φ r • (pullback g).map f := by
  apply (toModules Y).map_injective
  rw [(toModules Y).map_smul, toModules_map, pullback_map_hom, toModules_map, pullback_map_hom]
  exact pullback_map_smul_of_comp_eq H.w r f.hom

section

variable {φ : R →+* S} (H : CommSq g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom φ)))

/-- Pullback, extended linearly to the scalar extension of the category.
Its objects are the pullbacks of finitely presented sheaves on the source. -/
@[expose]
def scalarExtensionPullback :
    LinearScalarExtension φ (FinitelyPresentedSheaf X) ⥤
      FinitelyPresentedSheaf Y :=
  LinearScalarExtension.lift (pullback g)
    (pullback_map_smul H)

instance : (scalarExtensionPullback H).Additive := by
  unfold scalarExtensionPullback
  infer_instance

instance : (scalarExtensionPullback H).Linear S := by
  unfold scalarExtensionPullback
  infer_instance

@[simp]
theorem scalarExtensionPullback_obj
    (M : LinearScalarExtension φ (FinitelyPresentedSheaf X)) :
    (scalarExtensionPullback H).obj M = (pullback g).obj M.obj :=
  LinearScalarExtension.lift_obj (pullback g) (pullback_map_smul H) M

@[simp]
theorem scalarExtensionPullback_map_tmul {M N : FinitelyPresentedSheaf X} (s : S) (f : M ⟶ N) :
    (scalarExtensionPullback H).map (LinearScalarExtension.tmul s f) =
      s • (pullback g).map f :=
  LinearScalarExtension.lift_map_tmul (pullback g) (pullback_map_smul H) s f

end

variable [Algebra R S] (H : CommSq g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R S))))

/-- Fullness and faithfulness on an individual pair can be tested on
ordinary Hom between the underlying module sheaves. -/
theorem bijective_scalarExtensionPullback_map_iff (M N : FinitelyPresentedSheaf X) :
    Function.Bijective ((scalarExtensionPullback H).map
      (X := .mk M) (Y := .mk N)) ↔
      Function.Bijective (homBaseChange H M.obj N.obj) := by
  let e := ((toModules X).homLinearEquiv R M N).baseChange R S _ _
  let e' := (toModules Y).homLinearEquiv S ((pullback g).obj M) ((pullback g).obj N)
  let b := e'.symm.toLinearMap.comp ((homBaseChange H M.obj N.obj).comp e.toLinearMap)
  have hb (f : M ⟶ N) : b (1 ⊗ₜ[R] f) = (pullback g).map f := by
    apply e'.injective
    change e' (e'.symm (homBaseChange H M.obj N.obj (e (1 ⊗ₜ[R] f)))) = _
    erw [LinearEquiv.apply_symm_apply]
    unfold e
    erw [LinearEquiv.baseChange_tmul, homBaseChange_tmul, one_smul]
    unfold e'
    erw [Functor.homLinearEquiv_apply, Functor.homLinearEquiv_apply]
    rfl
  refine (LinearScalarExtension.bijective_lift_map_iff (pullback g)
    (pullback_map_smul (φ := algebraMap R S) H) M N b hb).trans ?_
  refine LinearEquiv.bijective_iff_of_comp_eq e.symm e'.symm ?_
  apply LinearMap.ext
  intro z
  change e'.symm (homBaseChange H M.obj N.obj z) =
    e'.symm (homBaseChange H M.obj N.obj (e (e.symm z)))
  erw [LinearEquiv.apply_symm_apply]

variable (D : IsPullback g (Y ↘ Spec (.of S)) (X ↘ Spec (.of R))
    (Spec.map (CommRingCat.ofHom (algebraMap R S))))
    [Module.Flat R S] [CompactSpace X] [QuasiSeparatedSpace X]

/-- Pullback from the scalar extension of finitely presented sheaves
is fully faithful for any flat extension on a quasi-compact and
quasi-separated scheme. No assertion of essential surjectivity is made. -/
def fullyFaithfulScalarExtensionPullback :
    (scalarExtensionPullback D.toCommSq).FullyFaithful :=
  Classical.choice ((Functor.FullyFaithful.nonempty_iff_map_bijective _).mpr fun M N ↦
    (bijective_scalarExtensionPullback_map_iff D.toCommSq M.obj N.obj).mpr
      (bijective_homBaseChange_of_flat M.obj.obj N.obj.obj D))

end TauCeti.AlgebraicGeometry.FinitelyPresentedSheaf
