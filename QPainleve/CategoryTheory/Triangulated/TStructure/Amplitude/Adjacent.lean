/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.TStructure.Amplitude.ShortComplex
public import QPainleve.CategoryTheory.Triangulated.TStructure.Amplitude.TruncatedEndpoint
public import QPainleve.Algebra.Homology.ShortComplex.Vanishing

/-!
# Cohomology for a functor with two consecutive degrees on the heart

For a triangulated functor sending the source heart into degrees `p,p+1`,
the truncation triangle of a bounded object `X` gives the natural short exact
sequence

`0 ⟶ H^{p+1}(F H^{n-1} X) ⟶ H^{n+p}(F X) ⟶ H^p(F H^n X) ⟶ 0`.

The two outer identifications are natural by
`Functor.topHomologyTruncLTIso_hom_naturality` and
`Functor.bottomHomologyTruncGEIso_hom_naturality`. No splitting is assumed.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] (v : TStructure C) (t : TStructure D)

variable [CategoryTheory.IsTriangulated D]

variable {p : ℤ} (hl : ∀ Y, v.heart Y → t.IsGE (F.obj Y) p)
  (hu : ∀ Y, v.heart Y → t.IsLE (F.obj Y) (p + 1))

include hl hu

/-- If the heart has image in two adjacent degrees, the corresponding
truncation short complex is short exact in every degree. -/
theorem shortExact_homologyTruncationShortComplex {X : C} (hX : v.bounded X) (n : ℤ) :
    ((v.homologyTruncationShortComplex t F n (n + p)).obj X).ShortExact := by
  apply v.homologyTruncationShortComplex_shortExact
  · convert F.isLE_obj_truncLT_of_isLE_obj_heart v t hu hX.1 n using 1
    lia
  · convert F.isGE_obj_truncGE_of_isGE_obj_heart v t hl hX.2 n using 1
    lia

/-- In a given degree, vanishing of the image is equivalent to the two
corresponding vanishings on consecutive source cohomology objects. -/
theorem isZero_homologyZero_shift_obj_iff_of_adjacent {X : C} (hX : v.bounded X) (n : ℤ) :
    IsZero ((t.homologyZero.shift (n + p)).obj (F.obj X)) ↔
      IsZero ((t.homologyZero.shift (p + 1)).obj
        (F.obj ((v.homologyZero.shift (n - 1)).obj X).obj)) ∧
      IsZero ((t.homologyZero.shift p).obj (F.obj ((v.homologyZero.shift n).obj X).obj)) := by
  -- First discard degrees above n, so the upper piece at n is a single graded piece.
  let Y := (v.truncLT (n + 1)).obj X
  have hY : v.bounded Y := ⟨v.plus_truncLT_obj hX.1 _, ⟨n + 1 - 1, inferInstance⟩⟩
  have := v.isIso_homologyZero_shift_map_map_truncLTι t F X (n + 1) (n + p) (by
    convert F.isGE_obj_truncGE_of_isGE_obj_heart v t hl hX.2 (n + 1) using 1
    lia)
  have := v.isIso_homologyZero_shift_map_truncLTι X (n - 1) (n + 1) (by lia)
  refine (asIso ((t.homologyZero.shift (n + p)).map
    (F.map ((v.truncLTι (n + 1)).app X)))).isZero_iff.symm.trans
    ((F.shortExact_homologyTruncationShortComplex v t hl hu hY n).isZero_X₂_iff.trans
      (and_congr ?_ ?_))
  · exact (F.topHomologyTruncLTIso v t hu hY.1 n (n + p) (by lia) ≪≫
      (v.heart.ι ⋙ F ⋙ t.homologyZero.shift (p + 1)).mapIso
        (asIso ((v.homologyZero.shift (n - 1)).map ((v.truncLTι (n + 1)).app X)))).isZero_iff
  · exact ((F ⋙ t.homologyZero.shift (n + p)).mapIso
      ((v.truncGELTIsoShiftHomologyZero n).app X) ≪≫
      ((F ⋙ t.homologyZero).shiftIso (-n) (n + p) p (by lia)).app
        ((v.homologyZero.shift n).obj X).obj).isZero_iff

/-- No cancellation between source cohomology objects is possible when the
image of the heart is confined to two consecutive degrees. -/
theorem isZero_obj_iff_forall_isZero_obj_homologyZero_shift_of_adjacent
    {X : C} (hX : v.bounded X) :
    IsZero (F.obj X) ↔ ∀ i : ℤ, IsZero (F.obj ((v.homologyZero.shift i).obj X).obj) := by
  constructor
  · intro h i
    let Y := (v.homologyZero.shift i).obj X
    have := hl Y.obj Y.property
    have := hu Y.obj Y.property
    have hz (n : ℤ) := (F.isZero_homologyZero_shift_obj_iff_of_adjacent v t hl hu hX n).mp
      ((t.homologyZero.shift _).map_isZero h)
    have h₀ : IsZero ((t.homologyZero.shift p).obj (F.obj Y.obj)) := (hz i).2
    have h₁ : IsZero ((t.homologyZero.shift (p + 1)).obj (F.obj Y.obj)) := by
      simpa only [add_sub_cancel_right] using (hz (i + 1)).1
    have := t.isGE_of_isZero_homologyZero_shift_obj (F.obj Y.obj) p h₀
    have := t.isLE_of_isZero_homologyZero_shift_obj (F.obj Y.obj) (p + 1) h₁
    exact t.isZero (F.obj Y.obj) (p + 1 - 1) (p + 1)
  · exact F.isZero_obj_of_forall_isZero_obj_homologyZero_shift v hX

end CategoryTheory.Functor
