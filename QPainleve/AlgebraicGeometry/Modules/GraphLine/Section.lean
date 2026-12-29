/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Annihilator
import TauCeti.AlgebraicGeometry.Scheme.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Section

/-! # Pushforward of a line along a section -/

public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} {f : X ⟶ S} (s t : SplitEpi f)

variable [IsAffineHom s.section_] [IsClosedImmersion t.section_]

/-- An isomorphism between the direct image of a line on a section
and any module pushed forward from another section forces equality
of the sections over the original base. -/
theorem eq_of_iso_pushforward_line (L : InvertibleSheaf S) {M : S.Modules}
    (e : (pushforward s.section_).obj L.obj ≅ (pushforward t.section_).obj M) :
    s = t := by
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
