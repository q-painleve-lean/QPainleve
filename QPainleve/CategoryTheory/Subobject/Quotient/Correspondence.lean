/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.Subobject
public import TauCeti.CategoryTheory.Subobject.Functor
import TauCeti.CategoryTheory.Subobject.Image
import Mathlib.CategoryTheory.Category.GaloisConnection

/-! # Subobjects under a quotient natural transformation -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.NatTrans

variable {C D : Type*} [Category* C] [Category* D]
    [HasImages D] [∀ {A B : D} (f : A ⟶ B), Epi (factorThruImage f)]
    {F : C ⥤ D} {G : D ⥤ C} (η : 𝟭 C ⟶ F ⋙ G) [∀ M, Epi (η.app M)]
    [G.PreservesEpimorphisms] {M : C}

/-- Computing the image after applying the second functor amounts to taking the
direct image along the component of the quotient transformation. -/
theorem mapSubobject_imageSubobject_map_arrow [Balanced C] [HasImages C] [HasEqualizers C]
    [G.PreservesMonomorphisms] (U : Subobject M) :
    G.mapSubobject _ (imageSubobject (F.map U.arrow)) =
      (Subobject.exists (η.app M)).obj U := by
  rw [G.mapSubobject_imageSubobject, ← imageSubobject_comp_eq_of_epi (η.app U),
    Subobject.exists_eq_imageSubobject]
  congr 1
  exact (η.naturality U.arrow).symm

variable [Abelian C] [HasPullbacks D] [PreservesLimitsOfShape WalkingCospan G]
    [G.ReflectsIsomorphisms]

/-- The order on images sees a subobject only up to adjoining the kernel. -/
theorem imageSubobject_map_arrow_le_iff (U V : Subobject M) :
    imageSubobject (F.map U.arrow) ≤ imageSubobject (F.map V.arrow) ↔
      U ≤ kernelSubobject (η.app M) ⊔ V := by
  rw [← G.mapSubobject_le_iff_le, η.mapSubobject_imageSubobject_map_arrow,
    η.mapSubobject_imageSubobject_map_arrow, (Subobject.existsPullbackAdj _).gc _ _,
    Subobject.pullback_exists_eq_kernelSubobject_sup]

/-- Subobjects containing the kernel of a quotient correspond to all subobjects after
applying the first functor. The inverse takes the preimage along the quotient. -/
def quotientSubobjectOrderIso (M : C) :
    Set.Ici (kernelSubobject (η.app M)) ≃o Subobject (F.obj M) where
  toFun U := imageSubobject (F.map U.val.arrow)
  invFun V := ⟨(Subobject.pullback (η.app M)).obj (G.mapSubobject _ V), by
    change kernelSubobject _ ≤ _
    rw [← (Subobject.existsPullbackAdj _).gc _ _]
    simp [Subobject.exists_eq_imageSubobject]⟩
  left_inv U := by
    apply Subtype.ext
    dsimp only
    rw [η.mapSubobject_imageSubobject_map_arrow,
      Subobject.pullback_exists_eq_self_of_kernelSubobject_le _ U.property]
  right_inv V := by
    apply G.mapSubobject_injective
    dsimp only
    rw [η.mapSubobject_imageSubobject_map_arrow, Subobject.exists_pullback_eq_self_of_epi]
  map_rel_iff' {U V} := by
    change imageSubobject (F.map U.val.arrow) ≤ imageSubobject (F.map V.val.arrow) ↔ U.val ≤ V.val
    rw [η.imageSubobject_map_arrow_le_iff, sup_eq_right.mpr V.property]

@[simp] theorem quotientSubobjectOrderIso_apply
    (U : Set.Ici (kernelSubobject (η.app M))) :
    η.quotientSubobjectOrderIso M U = imageSubobject (F.map U.val.arrow) := by rfl

@[simp] theorem quotientSubobjectOrderIso_symm_apply_val (V : Subobject (F.obj M)) :
    ((η.quotientSubobjectOrderIso M).symm V).val =
      (Subobject.pullback (η.app M)).obj (G.mapSubobject _ V) := by rfl

end CategoryTheory.NatTrans
