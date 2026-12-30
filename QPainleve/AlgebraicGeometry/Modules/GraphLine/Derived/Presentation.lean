/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module


public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Graph.Normalized
public import QPainleve.Algebra.Homology.DerivedCategory.SingleCore.Basic

/-! # Normalized presentations of complexes on a single test scheme -/

public section

open CategoryTheory Pseudofunctor DerivedCategory MonoidalCategory TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

universe u v

namespace AlgebraicGeometry.Scheme.Modules

variable {X S T : Scheme.{u}} (f : X ⟶ S) [IsSeparated f] (n : ℤ)
    (V : InvertibleSheaf X) (g : T ⟶ S)

local notation "i" => LocallyDiscrete.mk (Opposite.op (Over.mk g))
local notation "Y" => Limits.pullback g f
local notation "q" => Limits.pullback.fst g f
local notation "R" => InvertibleSheaf.pullback
local notation "D" => Over.forget (Over.mk f) ⋙ Over.forget S

/-- A complex admits a normalized presentation if and only if it satisfies
the intrinsic graph condition. Both the section and line are allowed to vary. -/
theorem singleCore_graphLineProperty_iff_exists_normalized
    [HasDerivedCategory.{v} (Limits.pullback g f).Modules]
    (C : DerivedCategory (Y).Modules) :
    (q).graphLineProperty.singleCore n (Core.mk C) ↔
      ∃ (a : Over.mk g ⟶ Over.mk f) (L : InvertibleSheaf T),
        Nonempty (C ≅ (singleFunctor (Y).Modules n).obj
          ((pushforward (graphSection a)).obj (L.obj ⊗ ((R a.left).obj V).dual.obj))) := by
  rw [ObjectProperty.singleCore_iff_exists]
  let F := ((normalizedGraphEquivalence f V).hom.app i).toFunctor
  have : F.IsEquivalence := (normalizedGraphEquivalence f V).isEquivalence_hom_app i
  constructor
  · rintro ⟨M, hM, ⟨e⟩⟩
    let N : (pointsWithLinePushforward f).essImageObjectProperty.Obj i :=
      ⟨Core.mk M, (pointsWithLinePushforward_essImage_iff f i _).mpr hM⟩
    let p := F.objPreimage N
    refine ⟨p.base, p.fiber.of, ⟨?_⟩⟩
    erw [← normalizedGraphEquivalence_hom_obj_of f V i p]
    exact e ≪≫ (singleFunctor _ n).mapIso (F.objObjPreimageIso N).inv.hom.iso
  · rintro ⟨a, L, ⟨e⟩⟩
    let p : sigmaOver.Obj ((linesOn D).fullsubcategory.core) (Over.mk g) := ⟨a, Core.mk L⟩
    refine ⟨(F.obj p).obj.of,
      (pointsWithLinePushforward_essImage_iff f i _).mp (F.obj p).property, ⟨?_⟩⟩
    unfold F
    rw [normalizedGraphEquivalence_hom_obj_of]
    exact e

end AlgebraicGeometry.Scheme.Modules
