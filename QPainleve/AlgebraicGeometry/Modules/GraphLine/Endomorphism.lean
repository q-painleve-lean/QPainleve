/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.EssentialImage
import TauCeti.AlgebraicGeometry.Modules.Stalk.Pushforward

/-! # The scalars of an intrinsic graph line -/

public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} {f : X ⟶ S} {M : X.Modules} (h : f.graphLineProperty (Core.mk M))

include h in
/-- The action of functions on the base is bijective. This uses
no separatedness assumption on the structure morphism. -/
theorem bijective_globalSectionsAction_comp_appTop_of_graphLineProperty :
    Function.Bijective ((globalSectionsAction M).comp f.appTop.hom) := by
  obtain ⟨s, hs, L, ⟨e⟩⟩ := (f.graphLineProperty_iff_exists_closed _).mp h
  rw [f.bijective_globalSectionsAction_comp_appTop_iff_bijective_mapEnd s L.obj e,
    Functor.mapEnd_bijective_iff]
  exact (Functor.FullyFaithful.ofFullyFaithful _).map_bijective L.obj L.obj

/-- Endomorphisms of a graph line are precisely the functions on
the base, with multiplication given by composition. -/
def graphLineEndRingEquiv : Γ(S, ⊤) ≃+* End M :=
  RingEquiv.ofBijective ((globalSectionsAction M).comp f.appTop.hom)
    (bijective_globalSectionsAction_comp_appTop_of_graphLineProperty h)

@[simp] theorem graphLineEndRingEquiv_apply (r : Γ(S, ⊤)) :
    graphLineEndRingEquiv h r = End.of (globalSectionsSmul M (f.appTop r)) := by
  rw [graphLineEndRingEquiv, RingEquiv.ofBijective_apply, RingHom.comp_apply,
    globalSectionsAction_apply]

@[simp] theorem globalSectionsSmul_graphLineEndRingEquiv_symm (a : End M) :
    globalSectionsSmul M (f.appTop ((graphLineEndRingEquiv h).symm a)) = a.asHom := by
  have ha := congrArg End.asHom ((graphLineEndRingEquiv h).apply_symm_apply a)
  rwa [graphLineEndRingEquiv_apply] at ha

@[simp] theorem graphLineEndRingEquiv_symm_globalSectionsSmul (r : Γ(S, ⊤)) :
    (graphLineEndRingEquiv h).symm (End.of (globalSectionsSmul M (f.appTop r))) = r := by
  rw [← graphLineEndRingEquiv_apply h, RingEquiv.symm_apply_apply]

include h in
/-- A relative scalar is invertible on a graph line exactly when it
is a unit on the base. -/
theorem isIso_globalSectionsSmul_appTop_iff_of_graphLineProperty (r : Γ(S, ⊤)) :
    IsIso (globalSectionsSmul M (f.appTop r)) ↔ IsUnit r := by
  rw [← isUnit_iff_isIso (End.of _), ← graphLineEndRingEquiv_apply h,
    isUnit_map_iff]

end AlgebraicGeometry.Scheme.Hom
