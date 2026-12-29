/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.TorsionPair
public import QPainleve.CategoryTheory.Triangulated.TStructure.TruncationCohomology
import TauCeti.CategoryTheory.Exact.KernelCokernelPair
import TauCeti.CategoryTheory.Triangulated.TStructure.TExact

/-!
# Ordinary truncation in an intermediate heart

Consider two t-structures `v` and `t`. Suppose the aisle of `v` lies in degrees at most
`n` for `t`, and its coaisle in degrees at least `n - 1`. Then truncating at `n` for `t`
preserves the heart of `v`. The two pieces give a short exact sequence in this heart
and form the two classes of a torsion pair.

For the vertexwise heart take `v` to be the vertexwise t-structure, `t` the ordinary
sheaf t-structure and `n = 0`. The torsion-free class consists of ordinary sheaves.
In particular, a subobject of a point sheaf in the vertexwise heart is a sheaf.
Conversely, `IsIntermediate.torsionPair_heart` gives the torsion pair on the ordinary
heart whose torsion objects lie in the vertexwise heart and whose torsion-free objects
lie in it after shifting by one.
-/

public section

namespace CategoryTheory.Triangulated.TStructure

open Category Limits Pretriangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The t-structure `v` is intermediate between two consecutive translates of `t`,
with its heart in degrees `n - 1` and `n`. -/
structure IsIntermediate (v t : TStructure C) (n : ℤ) : Prop where
  /-- The upper bound on the aisle. -/
  le : v.le 0 ≤ t.le n
  /-- The lower bound on the coaisle. -/
  ge : v.ge 0 ≤ t.ge (n - 1)

/-- The intermediate condition is equivalent to the two inclusions of aisles. -/
theorem isIntermediate_iff (v t : TStructure C) (n : ℤ) :
    v.IsIntermediate t n ↔ t.le (n - 1) ≤ v.le 0 ∧ v.le 0 ≤ t.le n := by
  have adj := Adjunction.id.forall_isLE_obj_iff_forall_isGE_obj t v
    (sub_add_cancel n 1) (zero_add 1)
  constructor
  · intro h
    refine ⟨fun X hX ↦ (v.le_iff_isLE _ _).2 (adj.2 ?_ X ⟨hX⟩), h.le⟩
    intro Y hY
    exact (t.isGE_shift_iff Y n 1 (n - 1)).1
      ⟨h.ge _ ((v.ge_iff_isGE _ _).2 ((v.isGE_shift_iff Y 1 1 0).2 hY))⟩
  · rintro ⟨hl, hu⟩
    have hg := adj.1 fun X hX ↦ ⟨hl X ((t.le_iff_isLE _ _).2 hX)⟩
    refine ⟨hu, fun X hX ↦ (t.ge_iff_isGE _ _).2 ?_⟩
    exact (t.isGE_shift_iff X (n - 1) (-1) n).1
      (hg _ ((v.isGE_shift_iff X 0 (-1) 1).2 ⟨hX⟩))

namespace IsIntermediate

variable {v t : TStructure C} {n : ℤ} (h : v.IsIntermediate t n)

include h

/-- The ordinary cohomology of an object of the intermediate heart is concentrated
in the two adjacent degrees. -/
theorem isZero_homologyZero_shift_obj {X : C} (hX : v.heart X)
    (i : ℤ) (hi : i ≠ n - 1) (hi' : i ≠ n) : IsZero ((t.homologyZero.shift i).obj X) := by
  have : t.IsLE X n := ⟨h.le X hX.1⟩
  have : t.IsGE X (n - 1) := ⟨h.ge X hX.2⟩
  rcases lt_or_gt_of_ne hi' with hlt | hgt
  · exact t.isZero_homologyZero_shift_obj_of_isGE X (n - 1) i (by lia)
  · exact t.isZero_homologyZero_shift_obj_of_isLE X n i hgt

/-- The roles of the two t-structures can be exchanged. In particular,
if the intermediate heart has degrees `-1, 0` for the ordinary t-structure,
the ordinary heart has degrees `0, 1` for the intermediate t-structure. -/
theorem symm : t.IsIntermediate v (1 - n) := by
  obtain ⟨hl, hu⟩ := (isIntermediate_iff v t n).1 h
  refine (isIntermediate_iff t v _).2 ⟨fun X hX ↦ ?_, fun X hX ↦ ?_⟩
  · have : v.IsLE X (1 - n - 1) := ⟨hX⟩
    have := v.isLE_shift X (1 - n - 1) (-n) 0
    exact (t.le_iff_isLE _ _).2 ((t.isLE_shift_iff X 0 (-n) n).1 ⟨hu _ (v.le_of_isLE _ _)⟩)
  · have : t.IsLE X 0 := ⟨hX⟩
    have := t.isLE_shift X 0 (1 - n) (n - 1)
    exact (v.le_iff_isLE _ _).2 ((v.isLE_shift_iff X (1 - n) (1 - n) 0).1
      ⟨hl _ (t.le_of_isLE _ _)⟩)

private theorem isLE_truncLT (X : C) : v.IsLE ((t.truncLT n).obj X) 0 :=
  ⟨((isIntermediate_iff v t n).1 h).1 _ (t.le_of_isLE ((t.truncLT n).obj X) (n - 1))⟩

private theorem isGE_truncGE (X : C) : v.IsGE ((t.truncGE n).obj X) 0 := by
  let Y := (t.truncGE n).obj X
  have := t.isGE_shift Y n n 0
  have : v.IsGE (Y⟦n⟧) (1 - n - 1) := ⟨h.symm.ge _ (t.ge_of_isGE _ _)⟩
  exact v.isGE_of_shift Y 0 n (1 - n - 1)

/-- The lower truncation of an object of the intermediate heart stays in that heart. -/
theorem mem_heart_truncLT {X : C} (hX : v.heart X) : v.heart ((t.truncLT n).obj X) := by
  have := h.isGE_truncGE X
  refine (v.mem_heart_iff _).2 ⟨h.isLE_truncLT X, ?_⟩
  simpa using v.isGE₁ _ (t.triangleLTGE_distinguished n X) 0 ((v.mem_heart_iff _).1 hX).2
    (by dsimp; exact v.isGE_of_ge ((t.truncGE n).obj X) (0 - 1) 0)

/-- The upper truncation of an object of the intermediate heart stays in that heart. -/
theorem mem_heart_truncGE {X : C} (hX : v.heart X) : v.heart ((t.truncGE n).obj X) := by
  have := h.isLE_truncLT X
  have := v.isLE_shift ((t.truncLT n).obj X) 0 1 (-1)
  refine (v.mem_heart_iff _).2 ⟨?_, h.isGE_truncGE X⟩
  simpa using v.isLE₂ _ (rot_of_distTriang _ (t.triangleLTGE_distinguished n X)) 0
    ((v.mem_heart_iff _).1 hX).1 (by dsimp; exact v.isLE_of_le _ (-1) 0)

/-- Membership in the intermediate heart is detected by the two ordinary cohomology
objects placed in their original degrees, together with the two ordinary bounds.
The bounds are essential in the absence of a nondegeneracy assumption. -/
theorem mem_heart_iff (X : C) :
    v.heart X ↔ t.IsGE X (n - 1) ∧ t.IsLE X n ∧
      v.heart (((t.homologyZero.shift (n - 1)).obj X).obj⟦1 - n⟧) ∧
      v.heart (((t.homologyZero.shift n).obj X).obj⟦-n⟧) := by
  constructor
  · intro hX
    have h₁ : t.IsGE X (n - 1) := ⟨h.ge X hX.2⟩
    have h₂ : t.IsLE X n := ⟨h.le X hX.1⟩
    exact ⟨h₁, h₂,
      v.heart.prop_of_iso (t.truncLTIsoShiftHomologyZero X n) (h.mem_heart_truncLT hX),
      v.heart.prop_of_iso (t.truncGEIsoShiftHomologyZero X n) (h.mem_heart_truncGE hX)⟩
  · rintro ⟨_, _, h₁, h₂⟩
    simpa using v.heart.ext_of_isTriangulatedClosed₂ _ (t.triangleLTGE_distinguished n X)
      (by dsimp; exact v.heart.prop_of_iso (t.truncLTIsoShiftHomologyZero X n).symm h₁)
      (by dsimp; exact v.heart.prop_of_iso (t.truncGEIsoShiftHomologyZero X n).symm h₂)

/-- The two truncation maps as a functorial short complex in the intermediate heart.
The endpoint objects must reduce definitionally for the morphism and comparison
formulas below to typecheck without transports. -/
@[expose, simps! obj_X₁_obj obj_X₂ obj_X₃_obj obj_f_hom obj_g_hom
    map_τ₁_hom map_τ₂ map_τ₃_hom]
noncomputable def truncation :
    v.heart.FullSubcategory ⥤ ShortComplex v.heart.FullSubcategory where
  obj X := ShortComplex.mk
    (ObjectProperty.homMk ((t.truncLTι n).app X.obj) :
      ⟨_, h.mem_heart_truncLT X.property⟩ ⟶ X)
    (ObjectProperty.homMk ((t.truncGEπ n).app X.obj) :
      X ⟶ ⟨_, h.mem_heart_truncGE X.property⟩)
    (by ext; exact t.truncLTι_comp_truncGEπ_app n X.obj)
  map f := ShortComplex.homMk
    (ObjectProperty.homMk ((t.truncLT n).map f.hom)) f
    (ObjectProperty.homMk ((t.truncGE n).map f.hom))
    (v.heart.hom_ext ((t.truncLTι n).naturality f.hom))
    (v.heart.hom_ext ((t.truncGEπ n).naturality f.hom))
  map_id X := by ext <;> simp
  map_comp f g := by ext <;> simp

/-- The first term of truncation is naturally the lower cohomology placed in degree
`n - 1`, inside the intermediate heart. -/
noncomputable def truncationπ₁Iso :
    h.truncation ⋙ ShortComplex.π₁ ≅
      v.heart.lift (v.heart.ι ⋙ t.homologyZero.shift (n - 1) ⋙ t.heart.ι ⋙ shiftFunctor C (1 - n))
        (fun X ↦ ((h.mem_heart_iff _).1 X.property).2.2.1) :=
  NatIso.ofComponents (fun X ↦ by
    have : t.IsGE X.obj (n - 1) := ⟨h.ge _ X.property.2⟩
    exact v.heart.isoMk (t.truncLTIsoShiftHomologyZero X.obj n)) (by
      intro X Y f
      have : t.IsGE X.obj (n - 1) := ⟨h.ge _ X.property.2⟩
      have : t.IsGE Y.obj (n - 1) := ⟨h.ge _ Y.property.2⟩
      exact v.heart.hom_ext (t.truncLTIsoShiftHomologyZero_hom_naturality f.hom n))

/-- The lower comparison in the heart induces the canonical map in `C`. -/
@[simp] theorem truncationπ₁Iso_hom_app_hom (X : v.heart.FullSubcategory) :
    (h.truncationπ₁Iso.hom.app X).hom =
      (by have : t.IsGE X.obj (n - 1) := ⟨h.ge _ X.property.2⟩
          exact (t.truncLTIsoShiftHomologyZero X.obj n).hom) := (rfl)

/-- The inverse lower comparison in the heart induces the canonical inverse map in `C`. -/
@[simp] theorem truncationπ₁Iso_inv_app_hom (X : v.heart.FullSubcategory) :
    (h.truncationπ₁Iso.inv.app X).hom =
      (by have : t.IsGE X.obj (n - 1) := ⟨h.ge _ X.property.2⟩
          exact (t.truncLTIsoShiftHomologyZero X.obj n).inv) := (rfl)

/-- The last term of truncation is naturally the upper cohomology placed in degree
`n`, inside the intermediate heart. -/
noncomputable def truncationπ₃Iso :
    h.truncation ⋙ ShortComplex.π₃ ≅
      v.heart.lift (v.heart.ι ⋙ t.homologyZero.shift n ⋙ t.heart.ι ⋙ shiftFunctor C (-n))
        (fun X ↦ ((h.mem_heart_iff _).1 X.property).2.2.2) :=
  NatIso.ofComponents (fun X ↦ by
    have : t.IsLE X.obj n := ⟨h.le _ X.property.1⟩
    exact v.heart.isoMk (t.truncGEIsoShiftHomologyZero X.obj n)) (by
      intro X Y f
      have : t.IsLE X.obj n := ⟨h.le _ X.property.1⟩
      have : t.IsLE Y.obj n := ⟨h.le _ Y.property.1⟩
      exact v.heart.hom_ext (t.truncGEIsoShiftHomologyZero_hom_naturality f.hom n))

/-- The upper comparison in the heart induces the canonical map in `C`. -/
@[simp] theorem truncationπ₃Iso_hom_app_hom (X : v.heart.FullSubcategory) :
    (h.truncationπ₃Iso.hom.app X).hom =
      (by have : t.IsLE X.obj n := ⟨h.le _ X.property.1⟩
          exact (t.truncGEIsoShiftHomologyZero X.obj n).hom) := (rfl)

/-- The inverse upper comparison in the heart induces the canonical inverse map in `C`. -/
@[simp] theorem truncationπ₃Iso_inv_app_hom (X : v.heart.FullSubcategory) :
    (h.truncationπ₃Iso.inv.app X).hom =
      (by have : t.IsLE X.obj n := ⟨h.le _ X.property.1⟩
          exact (t.truncGEIsoShiftHomologyZero X.obj n).inv) := (rfl)

/-- The ordinary truncation triangle gives a short exact sequence in the intermediate heart. -/
theorem shortExact_truncation (X : v.heart.FullSubcategory) :
    (h.truncation.obj X).ShortExact := by
  let := v.hasHeartFullSubcategory
  have := v.hasFiniteProducts_heart v.heart.FullSubcategory
  have : HasZeroObject v.heart.FullSubcategory := hasZeroObject_of_hasTerminal_object
  let S := h.truncation.obj X
  let δ := (t.truncGEδLT n).app X.obj
  have hT : Triangle.mk (v.ιHeart.map S.f) (v.ιHeart.map S.g) δ ∈ distTriang C :=
    t.triangleLTGE_distinguished n X.obj
  have hp : TauCeti.IsKernelCokernelPair S :=
    ⟨⟨AbelianSubcategory.isLimitKernelForkOfDistTriang
        v.eq_zero_of_hom_ιHeart_obj_shift_neg S.f S.g δ hT⟩,
      ⟨AbelianSubcategory.isColimitCokernelCoforkOfDistTriang
        v.eq_zero_of_hom_ιHeart_obj_shift_neg S.f S.g δ hT⟩⟩
  have := hp.hasHomology
  exact hp.shortExact

/-- The lower and upper pieces form a torsion pair on the intermediate heart. -/
theorem torsionPair [IsTriangulated C] :
    Abelian.TorsionPair ((t.le (n - 1)).inverseImage v.heart.ι)
      ((t.ge n).inverseImage v.heart.ι) := by
  refine Abelian.TorsionPair.of_le_rightOrthogonal ?_ fun X ↦ ?_
  · intro Y hY X f hX
    have : t.IsLE X.obj (n - 1) := ⟨hX⟩
    have : t.IsGE Y.obj n := ⟨hY⟩
    ext
    exact t.zero f.hom (n - 1) n
  · have := t.isLE_truncLT_obj X.obj n (n - 1)
    exact ⟨_, _, _, _, _, h.shortExact_truncation X,
      t.le_of_isLE ((t.truncLT n).obj X.obj) (n - 1),
      t.ge_of_isGE ((t.truncGE n).obj X.obj) n⟩

/-- A subobject in the intermediate heart of an object concentrated in the upper
degree is concentrated in the same degree. -/
theorem isGE_of_mono {X Y : v.heart.FullSubcategory}
    (i : X ⟶ Y) [Mono i] [t.IsGE Y.obj n] : t.IsGE X.obj n := by
  have := t.isLE_truncLT_obj X.obj n (n - 1)
  have hz : (h.truncation.obj X).f = 0 := by
    erw [← cancel_mono i, zero_comp]
    exact v.heart.hom_ext (t.zero ((t.truncLTι n).app X.obj ≫ i.hom) (n - 1) n)
  rw [t.isGE_iff_isZero_truncLT_obj, IsZero.iff_id_eq_zero]
  apply t.to_truncLT_obj_ext
  rw [id_comp, zero_comp]
  exact congrArg (fun f ↦ f.hom) hz

/-- A quotient in the intermediate heart of an object concentrated in the lower
degree is concentrated in the same degree. -/
theorem isLE_of_epi {X Y : v.heart.FullSubcategory}
    (p : X ⟶ Y) [Epi p] [t.IsLE X.obj (n - 1)] : t.IsLE Y.obj (n - 1) := by
  have hz : (h.truncation.obj Y).g = 0 := by
    erw [← cancel_epi p, comp_zero]
    exact v.heart.hom_ext (t.zero (p.hom ≫ (t.truncGEπ n).app Y.obj) (n - 1) n)
  rw [t.isLE_iff_isZero_truncGE_obj (n - 1) n (by lia), IsZero.iff_id_eq_zero]
  apply t.from_truncGE_obj_ext
  rw [comp_id, comp_zero]
  exact congrArg (fun f ↦ f.hom) hz

end IsIntermediate

variable [IsTriangulated C]

/-- When the intermediate heart has degrees `-1, 0`, the ordinary heart has a
torsion pair consisting of the objects belonging to the intermediate heart
and those belonging to it after shifting by one. -/
theorem IsIntermediate.torsionPair_heart {v t : TStructure C} (h : v.IsIntermediate t 0) :
    Abelian.TorsionPair (v.heart.inverseImage t.heart.ι)
      (v.heart.inverseImage (t.heart.ι ⋙ shiftFunctor C (1 : ℤ))) := by
  have h' : t.IsIntermediate v 1 := by simpa using h.symm
  have e₁ : v.heart.inverseImage t.heart.ι = (v.le (1 - 1)).inverseImage t.heart.ι := by
    ext X
    change v.heart X.obj ↔ v.le (1 - 1) X.obj
    rw [sub_self]
    exact ⟨fun hX ↦ hX.1, fun hX ↦ ⟨hX, by simpa using h'.ge X.obj X.property.2⟩⟩
  have e₂ : v.heart.inverseImage (t.heart.ι ⋙ shiftFunctor C (1 : ℤ)) =
      (v.ge 1).inverseImage t.heart.ι := by
    ext X
    have : v.IsLE X.obj 1 := ⟨h'.le X.obj X.property.1⟩
    change v.heart (X.obj⟦(1 : ℤ)⟧) ↔ v.ge 1 X.obj
    rw [v.mem_heart_iff, v.isGE_shift_iff X.obj 1 1 0, v.ge_iff_isGE]
    exact and_iff_right (v.isLE_shift X.obj 1 1 0)
  rw [e₁, e₂]
  exact h'.torsionPair

end CategoryTheory.Triangulated.TStructure
