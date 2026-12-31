/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.DifferenceConnection.Relative.Horizontal
public import QPainleve.AlgebraicGeometry.Modules.HorizontalOperator.Basic

/-!
# Morphisms of pulled-back connections as a linear kernel

The common pole bound gives a linear equation on module maps. The kernel
parametrizes maps of connections and its invertible elements parametrize
isomorphisms. No bound on the poles of an inverse connection is required.
-/

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.RelativeDifferenceConnection

variable {X Y : Scheme.{u}} {σ : X ⟶ X} {τ : Y ⟶ Y} {I : X.IdealSheafData}
    (p : Y ⟶ X) (e : p ≫ σ = τ ≫ p) (E : RelativeDifferenceConnection σ I)

variable {D : X.IdealSheafData} (F : RelativeDifferenceConnection σ I)
    (a : E.sheaf.obj ⊗ D.sheaf ⟶ (Scheme.Modules.pullback σ).obj E.sheaf.obj)
    (b : F.sheaf.obj ⊗ D.sheaf ⟶ (Scheme.Modules.pullback σ).obj F.sheaf.obj)

variable (R : Type u) [CommRing R] [Y.Over (Spec (.of R))] [τ.IsOver (Spec (.of R))]
    [QuasiCompact (Scheme.Opens.ι (I.comap p).support.compl)]
    [IsSchemeTheoreticallyDominant (Scheme.Opens.ι (I.comap p).support.compl)]
    (hD : Epi ((Scheme.Modules.pullback (Scheme.Opens.ι (I.comap p).support.compl)).map
      ((Scheme.Modules.pullback p).map (D.tensorSheafι E.sheaf.obj))))
    (ha : E.ClearsPoles (D := D) a) (hb : F.ClearsPoles (D := D) b)

local notation "L" => horizontalOperator R (CommSq.mk e.symm : CommSq τ p p σ) a b

/-- Identify a horizontal morphism with its underlying module map in the
kernel of the comparison operator. -/
def homEquivKer :
    ((pullback p e I).obj E ⟶ (pullback p e I).obj F) ≃ LinearMap.ker (L) :=
  Equiv.ofBijective
    (fun h ↦ ⟨underlyingMap p e E F h, (mem_ker_horizontalOperator_iff ..).mpr
      ((isClearedHorizontal_iff ..).mp (isClearedHorizontal_underlyingMap p e E F a b ha hb h))⟩)
    ⟨fun _ _ h ↦ underlyingMap_injective p e E F (congrArg Subtype.val h), by
      intro g
      obtain ⟨h, hg, _⟩ := existsUnique_of_isClearedHorizontal p e E F a b hD ha hb
        ((isClearedHorizontal_iff ..).mpr ((mem_ker_horizontalOperator_iff ..).mp g.property))
      exact ⟨h, Subtype.ext hg⟩⟩

@[simp] theorem homEquivKer_apply (h : (pullback p e I).obj E ⟶ (pullback p e I).obj F) :
    (homEquivKer p e E F a b R hD ha hb h).val = underlyingMap p e E F h := by rfl

@[simp] theorem underlyingMap_homEquivKer_symm (g : LinearMap.ker (L)) :
    underlyingMap p e E F ((homEquivKer p e E F a b R hD ha hb).symm g) = g.val :=
  congrArg Subtype.val ((homEquivKer p e E F a b R hD ha hb).apply_symm_apply g)

/-- An isomorphism corresponds to a solution invertible as a module map. -/
def isoEquivKer :
    ((pullback p e I).obj E ≅ (pullback p e I).obj F) ≃ {g : LinearMap.ker (L) // IsIso g.val} where
  toFun i := ⟨homEquivKer p e E F a b R hD ha hb i.hom,
    (isIso_underlyingMap_iff ..).mpr i.isIso_hom⟩
  invFun g := by
    let h := (homEquivKer p e E F a b R hD ha hb).symm g.val
    have : IsIso h := (isIso_underlyingMap_iff ..).mp (by
      dsimp only [h]
      rw [underlyingMap_homEquivKer_symm]
      exact g.property)
    exact asIso h
  left_inv i := Iso.ext ((homEquivKer p e E F a b R hD ha hb).symm_apply_apply i.hom)
  right_inv g := Subtype.ext ((homEquivKer p e E F a b R hD ha hb).apply_symm_apply g.val)

@[simp] theorem isoEquivKer_apply (i : (pullback p e I).obj E ≅ (pullback p e I).obj F) :
    (isoEquivKer p e E F a b R hD ha hb i).val.val = underlyingMap p e E F i.hom := by rfl

@[simp] theorem underlyingMap_isoEquivKer_symm
    (g : {g : LinearMap.ker (L) // IsIso g.val}) :
    underlyingMap p e E F ((isoEquivKer p e E F a b R hD ha hb).symm g).hom = g.val.val :=
  underlyingMap_homEquivKer_symm p e E F a b R hD ha hb g.val

end TauCeti.AlgebraicGeometry.RelativeDifferenceConnection
