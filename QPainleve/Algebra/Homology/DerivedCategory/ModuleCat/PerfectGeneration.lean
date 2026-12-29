/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Perfect.Basic
import QPainleve.Algebra.Homology.DerivedCategory.BoundedTerms
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.RingTheory.Finiteness.Projective

/-! # Generation of perfect complexes by the regular module -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory

universe w u

namespace CategoryTheory.ObjectProperty

variable {R : Type u} [Ring R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- A thick subcategory containing the regular module in degree zero
contains every perfect complex. -/
theorem prop_of_isPerfect (P : ObjectProperty (DerivedCategory (ModuleCat.{u} R)))
    [P.IsTriangulated] [P.IsStableUnderRetracts]
    (hR : P ((singleFunctor (ModuleCat R) 0).obj (ModuleCat.of R R)))
    {K : DerivedCategory (ModuleCat.{u} R)} (hK : TauCeti.DerivedDeRham.IsPerfect R K) : P K := by
  obtain ⟨L, a, b, ha, hb, hf, hp, ⟨e⟩⟩ := (DerivedCategory.isPerfect_iff K).mp hK
  have hL := (CochainComplex.bounded_iff _ _).mpr ⟨a, b, ha, hb⟩
  refine P.prop_of_iso e (P.prop_Q_obj_of_bounded hL fun i ↦ ?_)
  -- Every term is a retract of a finite biproduct of copies of the regular module.
  let S := P.inverseImage (singleFunctor (ModuleCat R) 0)
  obtain ⟨n, π, σ, -, -, h⟩ := Module.Finite.exists_comp_eq_id_of_projective R (L.X i)
  let r : Retract (L.X i) (ModuleCat.of R (Fin n → R)) :=
    ⟨ModuleCat.ofHom σ, ModuleCat.ofHom π, ModuleCat.hom_ext h⟩
  let f := fun _ : Fin n ↦ ModuleCat.of R R
  exact S.prop_of_retract r (S.prop_of_iso (ModuleCat.biproductIsoPi f)
    (S.prop_of_isLimit (biproduct.isLimit f) fun _ ↦ hR))

end CategoryTheory.ObjectProperty
