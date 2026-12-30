/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.KFlat.Total
public import TauCeti.AlgebraicGeometry.Modules.Derived.KFlat
public import QPainleve.AlgebraicGeometry.Modules.Tilde.Stalk
import QPainleve.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Flat
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections

/-! # Bounded above flat resolutions on affine schemes -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry

universe u

variable {R : CommRingCat.{u}}

/-- The sheaf associated to a flat module is flat, without any finiteness hypothesis. -/
theorem ModuleCat.preservesFiniteLimits_tensorLeft_tilde_of_flat
    (M : ModuleCat.{u} R) [Module.Flat R M] :
    PreservesFiniteLimits (tensorLeft ((tilde.functor R).obj M)) := by
  apply (SheafOfModules.preservesFiniteLimits_tensorLeft_iff_flat_stalk
    (R := (Spec R).sheaf) _).mpr
  intro x
  let : Algebra R ((Spec R).presheaf.stalk x) := StructureSheaf.stalkAlgebra R x
  have h := Module.Flat.baseChange R ((Spec R).presheaf.stalk x) M
  exact (Module.Flat.equiv_iff
    (((tilde.extendScalarsIsoStalkFunctor x).app M).toLinearEquiv)).mp h

namespace CochainComplex

/-- Resolve a bounded above complex of quasi-coherent modules on a spectrum by
a bounded above K-flat complex of flat quasi-coherent modules with the same bound. -/
theorem exists_quasiIso_isKFlat_isQuasicoherent_of_spec
    (K : CochainComplex (Spec R).Modules ℤ) (b : ℤ) [K.IsStrictlyLE b]
    [∀ i, (K.X i).IsQuasicoherent] :
    ∃ (L : CochainComplex (Spec R).Modules ℤ) (π : L ⟶ K) (_ : QuasiIso π)
      (_ : L.IsKFlat) (_ : L.IsStrictlyLE b) (_ : ∀ i, (L.X i).IsQuasicoherent),
      ∀ i, PreservesFiniteLimits (tensorLeft (L.X i)) := by
  let F := (tilde.functor R).mapHomologicalComplex (.up ℤ)
  obtain ⟨P, π, hπ, hP, hb⟩ := exists_quasiIso_projective
    ((moduleSpecΓFunctor.mapHomologicalComplex _).obj K) b
  have h (i : ℤ) : PreservesFiniteLimits (tensorLeft ((F.obj P).X i)) :=
    ModuleCat.preservesFiniteLimits_tensorLeft_tilde_of_flat (P.X i)
  have := HomologicalComplex.quasiIso_map_of_preservesHomology π (tilde.functor R)
  exact ⟨F.obj P, F.map π ≫ (tildeΓComplexIso K (fun _ ↦ inferInstance)).hom, inferInstance,
    isKFlat_of_boundedAbove_flat _ b, inferInstance,
    fun i ↦ inferInstanceAs ((tilde.functor R).obj (P.X i)).IsQuasicoherent, h⟩

end CochainComplex
