/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.BaseChange.Equivalence
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Endomorphism

/-! # The action of functions on an affine graph line -/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {A R : CommRingCat.{u}} (f : Spec A ⟶ Spec R)
    (M N : f.graphLineProperty.FullSubcategory)

local notation "s(" M ")" => Discrete.as (Prod.fst (f.graphLineEquiv.inverse.obj M))

/-- The character of the affine coordinate ring on a graph line. -/
def graphLineCharacter : A →+* R :=
  (Spec.preimage (s(M)).section_).hom

theorem graphLineCharacter_def :
    f.graphLineCharacter M = (Spec.preimage (s(M)).section_).hom := by rfl

@[simp] theorem specMap_graphLineCharacter :
    Spec.map (CommRingCat.ofHom (f.graphLineCharacter M)) = (s(M)).section_ := by
  rw [graphLineCharacter_def, CommRingCat.ofHom_hom, Spec.map_preimage]

@[simp] theorem graphLineCharacter_comp_preimage :
    (f.graphLineCharacter M).comp (Spec.preimage f).hom = RingHom.id R := by
  rw [graphLineCharacter_def, ← CommRingCat.hom_comp, ← Spec.preimage_comp,
    (s(M)).id, Spec.preimage_id]
  rfl

@[simp] theorem graphLineCharacter_preimage (r : R) :
    f.graphLineCharacter M ((Spec.preimage f).hom r) = r :=
  DFunLike.congr_fun (f.graphLineCharacter_comp_preimage M) r

section Algebra

variable {B S : Type u} [CommRing B] [CommRing S] [Algebra S B]

local notation "π" => Spec.algebraMap S B

/-- The character of a graph on an affine algebra respects the base. -/
@[simp] theorem graphLineCharacter_algebraMap
    (P : (π).graphLineProperty.FullSubcategory) (r : S) :
    (π).graphLineCharacter P (algebraMap S B r) = r := by
  simpa only [Spec.preimage_map, CommRingCat.hom_ofHom] using
    (π).graphLineCharacter_preimage P r

end Algebra

/-- Isomorphic graph lines have identical characters. -/
theorem graphLineCharacter_eq_of_hom {M N : f.graphLineProperty.FullSubcategory}
    (i : M ⟶ N) : f.graphLineCharacter M = f.graphLineCharacter N := by
  have he : s(M) = s(N) := Discrete.eq_of_hom (f.graphLineEquiv.inverse.map i).1
  rw [graphLineCharacter_def, graphLineCharacter_def, he]

@[simp] theorem graphLineCharacter_graphLineEquiv_functor_obj
    (p : Discrete (SplitEpi f) × Core (InvertibleSheaf (Spec R))) :
    f.graphLineCharacter (f.graphLineEquiv.functor.obj p) =
      (Spec.preimage p.1.as.section_).hom := by
  have he : s(f.graphLineEquiv.functor.obj p) = p.1.as :=
    Discrete.eq_of_hom (f.graphLineEquiv.unitIso.inv.app p).1
  rw [graphLineCharacter_def, he]

/-- The character computes the full action of functions, including
nilpotents, on the given sheaf. -/
theorem globalSectionsSmul_eq_graphLineCharacter (a : A) :
    globalSectionsSmul M.obj.of ((Scheme.ΓSpecIso A).inv a) =
      globalSectionsSmul M.obj.of (f.appTop ((Scheme.ΓSpecIso R).inv
        (f.graphLineCharacter M a))) := by
  obtain ⟨e⟩ := f.graphLineEquiv_inverse_nonempty_iso_pushforward M
  rw [(s(M)).globalSectionsSmul_eq_of_iso_pushforward e.symm,
    graphLineCharacter_def]
  exact congrArg (fun r ↦ globalSectionsSmul M.obj.of (f.appTop r)) (by
    simpa only [Spec.map_preimage] using Spec.map_appTop_ΓSpecIso_inv
      (Spec.preimage (s(M)).section_) a)

/-- The annihilator ideal of the graph is the kernel of its character. -/
theorem graphLineIdeal_eq_ofIdealSpec_ker :
    f.graphLineIdeal M =
      Scheme.IdealSheafData.ofIdealSpec (RingHom.ker (f.graphLineCharacter M)) := by
  rw [← graphLineEquiv_inverse_ker, ← specMap_graphLineCharacter, ker_Spec_map]
  rfl

/-- The scalar by which a function acts determines its character value. -/
theorem globalSectionsSmul_eq_iff_graphLineCharacter (a : A) (r : R) :
    globalSectionsSmul M.obj.of ((Scheme.ΓSpecIso A).inv a) =
      globalSectionsSmul M.obj.of (f.appTop ((Scheme.ΓSpecIso R).inv r)) ↔
      f.graphLineCharacter M a = r := by
  rw [globalSectionsSmul_eq_graphLineCharacter]
  have h : f.graphLineProperty (Core.mk M.obj.of) := M.property
  have hi := (graphLineEndRingEquiv h).injective
  constructor
  · intro he
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv).injective
    apply hi
    rw [graphLineEndRingEquiv_apply, graphLineEndRingEquiv_apply, he]
  · intro he
    rw [he]

end AlgebraicGeometry.Scheme.Hom

namespace CategoryTheory.IsPullback

variable {A R B T : CommRingCat.{u}} {f : Spec A ⟶ Spec R} {g : Spec T ⟶ Spec R}
    {p : Spec B ⟶ Spec A} {q : Spec B ⟶ Spec T} (H : IsPullback p q f g)
    (M : f.graphLineProperty.FullSubcategory)

/-- On an affine base change the character square commutes, even for
nonflat changes of coefficients. -/
theorem graphLineCharacter_comp_preimage :
    (q.graphLineCharacter (H.graphLinePullback.obj M)).comp (Spec.preimage p).hom =
      (Spec.preimage g).hom.comp (f.graphLineCharacter M) := by
  rw [Scheme.Hom.graphLineCharacter_def, Scheme.Hom.graphLineCharacter_def,
    ← CommRingCat.hom_comp, ← CommRingCat.hom_comp, ← Spec.preimage_comp,
    ← Spec.preimage_comp, H.graphLineEquiv_inverse_section, H.baseChangeSection_fst]

@[simp] theorem graphLineCharacter_preimage (a : A) :
    q.graphLineCharacter (H.graphLinePullback.obj M) ((Spec.preimage p).hom a) =
      (Spec.preimage g).hom (f.graphLineCharacter M a) :=
  DFunLike.congr_fun (H.graphLineCharacter_comp_preimage M) a

end CategoryTheory.IsPullback
