/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra

/-!
# Algebra homomorphisms between stalks

Morphisms over an affine base induce algebra homomorphisms between the stalks.
-/

public section

open CategoryTheory Limits Opposite TopologicalSpace TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

namespace Hom

/-- The stalk map of a morphism over an affine base, as a homomorphism of base algebras. -/
noncomputable def stalkMapAlgHom {k : Type u} [CommRing k] {X Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))] (f : X ⟶ Y)
    [f.IsOver (Spec (.of k))] (x : X) :
    Y.presheaf.stalk (f x) →ₐ[k] X.presheaf.stalk x where
  __ := (f.stalkMap x).hom
  commutes' := f.stalkMap_algebraMap k x

/-- The underlying ring homomorphism is the stalk map of the scheme morphism. -/
@[simp]
theorem stalkMapAlgHom_toRingHom {k : Type u} [CommRing k] {X Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))] (f : X ⟶ Y)
    [f.IsOver (Spec (.of k))] (x : X) :
    (f.stalkMapAlgHom (k := k) x : _ →+* _) = (f.stalkMap x).hom := (rfl)

/-- The stalk algebra homomorphism has the same values as the scheme stalk map. -/
@[simp]
theorem stalkMapAlgHom_apply {k : Type u} [CommRing k] {X Y : Scheme.{u}}
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))] (f : X ⟶ Y)
    [f.IsOver (Spec (.of k))] (x : X) (a : Y.presheaf.stalk (f x)) :
    f.stalkMapAlgHom (k := k) x a = f.stalkMap x a := (rfl)

end Hom

end AlgebraicGeometry.Scheme
