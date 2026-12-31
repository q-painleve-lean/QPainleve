/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.DifferenceConnection.Relative.Horizontal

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
    (fun h ↦ ⟨toModuleHom p e E F h, (mem_ker_horizontalOperator_iff ..).mpr
      (isClearedHorizontal_toModuleHom p e E F a b ha hb h)⟩)
    ⟨fun _ _ h ↦ toModuleHom_injective p e E F (congrArg Subtype.val h), by
      intro g
      obtain ⟨h, hg, _⟩ := existsUnique_of_isClearedHorizontal p e E F a b hD ha hb
        ((mem_ker_horizontalOperator_iff ..).mp g.property)
      exact ⟨h, Subtype.ext hg⟩⟩

@[simp] theorem homEquivKer_apply_val (h : (pullback p e I).obj E ⟶ (pullback p e I).obj F) :
    (homEquivKer p e E F a b R hD ha hb h).val = toModuleHom p e E F h := by rfl

@[simp] theorem toModuleHom_homEquivKer_symm (g : LinearMap.ker (L)) :
    toModuleHom p e E F ((homEquivKer p e E F a b R hD ha hb).symm g) = g.val :=
  congrArg Subtype.val ((homEquivKer p e E F a b R hD ha hb).apply_symm_apply g)

/-- An isomorphism corresponds to a solution invertible as a module map. -/
def isoEquivKer :
    ((pullback p e I).obj E ≅ (pullback p e I).obj F) ≃ {g : LinearMap.ker (L) // IsIso g.val} where
  toFun i := ⟨homEquivKer p e E F a b R hD ha hb i.hom,
    (isIso_toModuleHom_iff ..).mpr i.isIso_hom⟩
  invFun g := by
    let h := (homEquivKer p e E F a b R hD ha hb).symm g.val
    have : IsIso h := (isIso_toModuleHom_iff ..).mp (by
      dsimp only [h]
      rw [toModuleHom_homEquivKer_symm]
      exact g.property)
    exact asIso h
  left_inv i := Iso.ext ((homEquivKer p e E F a b R hD ha hb).symm_apply_apply i.hom)
  right_inv g := Subtype.ext ((homEquivKer p e E F a b R hD ha hb).apply_symm_apply g.val)

@[simp] theorem isoEquivKer_apply_val (i : (pullback p e I).obj E ≅ (pullback p e I).obj F) :
    (isoEquivKer p e E F a b R hD ha hb i).val = homEquivKer p e E F a b R hD ha hb i.hom :=
  by rfl

@[simp] theorem isoEquivKer_symm_hom (g : {g : LinearMap.ker (L) // IsIso g.val}) :
    ((isoEquivKer p e E F a b R hD ha hb).symm g).hom =
      (homEquivKer p e E F a b R hD ha hb).symm g.val :=
  by rfl

end TauCeti.AlgebraicGeometry.RelativeDifferenceConnection
