/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.EssentialImage
import TauCeti.AlgebraicGeometry.Modules.Stalk.Pushforward
import TauCeti.AlgebraicGeometry.Scheme.Basic

/-! # The scalars of an intrinsic graph line -/

public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S Y T : Scheme.{u}} (f : X ⟶ S)

/-- For a line pushed forward by a section, the action of base scalars
is bijective exactly when pushforward induces a bijection on
endomorphisms of that line. -/
theorem bijective_globalSectionsAction_iff_bijective_mapEnd (s : SplitEpi f)
    (L : S.Modules) [SheafOfModules.isInvertible S L]
    {M : X.Modules} (e : M ≅ (pushforward s.section_).obj L) :
    Function.Bijective ((globalSectionsAction M).comp f.appTop.hom) ↔
      Function.Bijective ((pushforward s.section_).mapEnd L) := by
  suffices h : ⇑((globalSectionsAction M).comp f.appTop.hom) =
      e.symm.conj ∘ (pushforward s.section_).mapEnd L ∘ globalSectionsAction L by
    rw [h, Function.Bijective.of_comp_iff' e.symm.conj.bijective,
      Function.Bijective.of_comp_iff _ (globalSectionsAction_bijective L)]
  funext r
  have he : globalSectionsSmul ((pushforward s.section_).obj L) (f.appTop r) =
      (pushforward s.section_).map (globalSectionsSmul L r) := by
    rw [← pushforward_map_globalSectionsSmul, leftInverse_appTop_of_comp_eq_id s.id r]
  apply End.ext
  simp only [Function.comp_apply, RingHom.comp_apply, globalSectionsAction_apply,
    Iso.conj_apply_asHom, Iso.symm_inv, Iso.symm_hom, Functor.mapEnd_apply_asHom]
  rw [← he, ← globalSectionsSmul_naturality_assoc, Iso.hom_inv_id, Category.comp_id]

variable {f} {M : X.Modules} (h : f.graphLineProperty (Core.mk M))

include h in
/-- The action of functions on the base is bijective. This uses
no separatedness assumption on the structure morphism. -/
theorem bijective_globalSectionsAction_of_graphLineProperty :
    Function.Bijective ((globalSectionsAction M).comp f.appTop.hom) := by
  obtain ⟨s, hs, L, ⟨e⟩⟩ := (f.graphLineProperty_iff_exists_closed _).mp h
  rw [f.bijective_globalSectionsAction_iff_bijective_mapEnd s L.obj e,
    Functor.mapEnd_bijective_iff]
  exact (Functor.FullyFaithful.ofFullyFaithful _).map_bijective L.obj L.obj

/-- Endomorphisms of a graph line are precisely the functions on
the base, with multiplication given by composition. -/
def graphLineEndRingEquiv : Γ(S, ⊤) ≃+* End M :=
  RingEquiv.ofBijective ((globalSectionsAction M).comp f.appTop.hom)
    (bijective_globalSectionsAction_of_graphLineProperty h)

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
theorem isIso_globalSectionsSmul_iff_of_graphLineProperty (r : Γ(S, ⊤)) :
    IsIso (globalSectionsSmul M (f.appTop r)) ↔ IsUnit r := by
  rw [← isUnit_iff_isIso (End.of _), ← graphLineEndRingEquiv_apply h,
    isUnit_map_iff]

end AlgebraicGeometry.Scheme.Hom
