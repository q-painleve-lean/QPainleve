/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.MultiplicativeGroup
public import Mathlib.CategoryTheory.Sites.Subcanonical

/-! # Invariance of scalars under changes of presentation -/

public noncomputable section

open CategoryTheory Opposite TauCeti.GroupScheme TauCeti.AlgebraicGeometry.Descent
open AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.MonObj CategoryTheory.Obj

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} {f : X ⟶ S} {M : X.Modules} {N : X.Modules}

/-- The identification with the multiplicative group is independent
of the representative of the graph line. -/
theorem graphLineAutPresheafIso_naturality
    (h : f.graphLineProperty (Core.mk M)) (h' : f.graphLineProperty (Core.mk N))
    (e : M ≅ N) :
    graphLineAutPresheafIso h ≪≫ Functor.isoWhiskerLeft (Over.pullback f).op
      (modulesPseudofunctor.automorphismPresheafIso e) = graphLineAutPresheafIso h' := by
  apply Iso.ext
  rw [Iso.trans_hom, graphLineAutPresheafIso_hom, graphLineAutPresheafIso_hom]
  exact relativeScalarAction_naturality f e

/-- The automorphism presheaf of a graph line satisfies descent for
every subcanonical topology on the slice. -/
theorem isSheaf_relativeAutPresheaf_of_graphLineProperty
    (h : f.graphLineProperty (Core.mk M)) (J : GrothendieckTopology (Over S))
    [J.Subcanonical] : Presheaf.IsSheaf J (f.relativeAutPresheaf M) := by
  refine (Presheaf.isSheaf_of_iso_iff (graphLineAutPresheafIso h)).mp ?_
  exact Presheaf.isSheaf_of_isSheaf_comp J _ (CategoryTheory.forget GrpCat.{u})
    (J.yoneda.obj (Gm S).X).property

end AlgebraicGeometry.Scheme.Hom
