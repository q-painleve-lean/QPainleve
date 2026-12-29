/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Annihilator
import TauCeti.AlgebraicGeometry.Scheme.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Section
import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Pushforward
import TauCeti.AlgebraicGeometry.Modules.Stalk.Pushforward

/-! # Pushforward of a line along a section -/

public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} {f : X ⟶ S} (s t : SplitEpi f)

variable [IsClosedImmersion t.section_]

/-- An isomorphism between the direct image of a line on a section
and any module pushed forward from another section forces equality
of the sections over the original base. -/
theorem eq_of_iso_pushforward_line (L : InvertibleSheaf S) {M : S.Modules}
    (e : (pushforward s.section_).obj L.obj ≅ (pushforward t.section_).obj M) :
    s = t := by
  have := s.section_.isImmersion_of_comp_eq_id s.id
  -- The line has nonzero stalk at every point of the source. Its direct image
  -- forces the two sections to agree on points, so the first section is closed.
  have he : (s.section_ : S → X) = t.section_ := by
    funext x
    have hx : s.section_ x ∈ ((pushforward s.section_).obj L.obj).stalkSupport := by
      rw [mem_stalkSupport]
      have := mem_stalkSupport.mp (show x ∈ L.obj.stalkSupport by simp)
      exact (stalkPushforwardₛₗ_bijective s.section_ L.obj x
        s.section_.isEmbedding.isInducing).surjective.nontrivial
    rw [stalkSupport_eq_of_iso e, stalkSupport_pushforward _ t.section_.isClosedEmbedding] at hx
    obtain ⟨y, _, hy⟩ := hx
    have hxy := congrArg f hy
    rw [← comp_apply, t.id, ← comp_apply, s.id] at hxy
    exact (show y = x from hxy) ▸ hy.symm
  have : IsClosedImmersion s.section_ := .of_isPreimmersion _ (by
    rw [he]
    exact t.section_.isClosedEmbedding.isClosed_range)
  ext
  exact ((t.section_.ker_le_ker_iff_of_comp_eq_id s.section_ t.id s.id).mp
    (s.section_.ker_le_of_iso_pushforward_line L t.section_ e)).symm

/-- For a line pushed forward by a section, the action of base scalars
is bijective exactly when pushforward induces a bijection on
endomorphisms of that line. -/
theorem bijective_globalSectionsAction_comp_appTop_iff_bijective_mapEnd
    (f : X ⟶ S) (s : SplitEpi f)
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

end AlgebraicGeometry.Scheme.Hom

open AlgebraicGeometry

namespace CategoryTheory.SplitEpi

variable {X S : Scheme.{u}} {p : X ⟶ S}

/-- On a module supported scheme-theoretically on a section, every
function acts by the corresponding scalar on the base. -/
theorem globalSectionsSmul_eq_of_iso_pushforward (s : SplitEpi p)
    {F : X.Modules} {L : S.Modules} (e : F ≅ (pushforward s.section_).obj L)
    (r : Γ(X, ⊤)) :
    globalSectionsSmul F r = globalSectionsSmul F (p.appTop (s.section_.appTop r)) := by
  apply (cancel_mono e.hom).mp
  rw [globalSectionsSmul_naturality, globalSectionsSmul_naturality e.hom (p.appTop _),
    ← pushforward_map_globalSectionsSmul, ← pushforward_map_globalSectionsSmul,
    Scheme.Hom.leftInverse_appTop_of_comp_eq_id s.id _]

end CategoryTheory.SplitEpi
