/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Stability.Sections
public import QPainleve.CategoryTheory.Monoidal.Mod.BaseChange

/-! # Comparing stability on successive base changes -/

public noncomputable section

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Obj

universe u v

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {Y T S : Scheme.{u}} {A : Y.Modules} {B : T.Modules} {D : S.Modules}
    [MonObj A] [MonObj B] [MonObj D] {I K : Type*} [DivisionRing K]
    (G : S.Modules ⥤ ModuleCat.{v} K) (W : Mod Y.Modules A) (P : I → Subobject W.X)
    {f : T ⟶ Y} {x : S ⟶ T}

/-- If the scalar maps agree under the pullback comparison, the two
stability tests agree. No flatness is required for the image steps. -/
theorem isStableOn_baseChange_comp_iff (a : B ⟶ (pullback f).obj A) [IsMonHom a]
    (b : D ⟶ (pullback x).obj B) [IsMonHom b]
    (c : D ⟶ (pullback (x ≫ f)).obj A) [IsMonHom c]
    (hc : c ≫ (pullbackComp x f).inv.app A = b ≫ (pullback x).map a) :
    IsStableOn G ((Mod.baseChange (pullback x) b).obj ((Mod.baseChange (pullback f) a).obj W))
        (fun i ↦ pulled x (pulled f (P i))) ↔
      IsStableOn G ((Mod.baseChange (pullback (x ≫ f)) c).obj W)
        (fun i ↦ pulled (x ≫ f) (P i)) := by
  let E := Mod.baseChangeComp a b c (pullbackComp x f).symm hc
  refine IsStableOn.mapIso_iff (E.app W).symm (fun i ↦ ?_)
  have he : id (α := (pullback x).obj ((pullback f).obj W.X) ≅
      (pullback (x ≫ f)).obj W.X) ((Mod.forget D).mapIso (E.app W).symm) =
      (pullbackComp x f).app W.X := by
    apply Iso.ext
    exact Mod.baseChangeComp_inv_app_hom a b c (pullbackComp x f).symm hc W
  erw [he]
  exact pulled_comp x f (P i)

/-- Specialize to a second pullback with its full scalar algebra. -/
theorem isStableOn_pullback_baseChange_iff (a : B ⟶ (pullback f).obj A) [IsMonHom a]
    (x : S ⟶ T) (c : (pullback x).obj B ⟶ (pullback (x ≫ f)).obj A) [IsMonHom c]
    (hc : c = (pullback x).map a ≫ (pullbackComp x f).hom.app A) :
    IsStableOn G (((pullback x).mapMod B).obj ((Mod.baseChange (pullback f) a).obj W))
        (fun i ↦ pulled x (pulled f (P i))) ↔
      IsStableOn G ((Mod.baseChange (pullback (x ≫ f)) c).obj W)
        (fun i ↦ pulled (x ≫ f) (P i)) := by
  have he : c ≫ (pullbackComp x f).inv.app A = 𝟙 _ ≫ (pullback x).map a := by
    simp [hc]
  refine Iff.trans ?_ (isStableOn_baseChange_comp_iff G W P a (𝟙 _) c he)
  exact ⟨fun h ↦ h.restrict _ (fun b ↦ ⟨b, Category.comp_id _⟩),
    IsStableOn.of_restrict (𝟙 _)⟩

end AlgebraicGeometry.Scheme.Modules.Filtration
