/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import TauCeti.AlgebraicGeometry.ResidueDegree

/-!
# Residue fields at closed points over a field

The residue-field extension at a closed point of a scheme locally of finite type
over a field is finite. This is the form of the Nullstellensatz for the native
algebra structure on the residue field.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme

/-- The residue field of a closed point on a scheme locally of finite type
over a field is finite over the base field. -/
theorem moduleFinite_residueField_of_isClosed {k : Type u} [Field k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    {x : X} (hx : IsClosed ({x} : Set X)) :
    Module.Finite k (X.residueField x) := by
  have : IsClosedImmersion (X.fromSpecResidueField x) :=
    isClosed_singleton_iff_isClosedImmersion.mp hx
  have h : IsFinite (X.fromSpecResidueField x ≫ X ↘ Spec (.of k)) :=
    isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  rwa [Scheme.fromSpecResidueField_comp_over, IsFinite.SpecMap_iff, CommRingCat.hom_ofHom,
    RingHom.finite_algebraMap] at h

/-- A finite residue extension forces closedness, without a finite type
or separation hypothesis. Over its residue field the point gives a closed
section, and the projection back to the original scheme is finite. -/
theorem isClosed_singleton_of_moduleFinite_residueField {k : Type u} [Field k]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] {x : X} [Module.Finite k (X.residueField x)] :
    IsClosed ({x} : Set X) := by
  let f := X ↘ Spec (.of k)
  let p := X.fromSpecResidueField x
  have : IsFinite (p ≫ f) := by
    rw [show p ≫ f = _ from X.fromSpecResidueField_comp_over (k := k) x,
      IsFinite.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.finite_algebraMap]
    infer_instance
  let s := pullback.lift p (𝟙 _) (show p ≫ f = 𝟙 _ ≫ (p ≫ f) by simp)
  have := isClosedImmersion_of_comp_eq_id (pullback.snd f (p ≫ f)) s
    (by simp [s])
  have hf : IsFinite p := by
    rw [show p = s ≫ pullback.fst f (p ≫ f) by simp [s]]
    infer_instance
  simpa only [Set.image_univ, Scheme.range_fromSpecResidueField, p] using
    p.isClosedMap _ isClosed_univ

/-- A point of residue degree one over a field is closed, without any
finite type assumption on the scheme. -/
theorem Hom.isClosed_singleton_of_residueDegree_eq_one {k : Type u} [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) {p : X} (hr : f.residueDegree p = 1) :
    IsClosed {p} := by
  let : X.Over (Spec (.of k)) := ⟨f⟩
  have := Module.finite_of_finrank_eq_succ
    ((X.residueDegree_over_eq_finrank (k := k) p).symm.trans hr)
  exact X.isClosed_singleton_of_moduleFinite_residueField (k := k)

end AlgebraicGeometry.Scheme
