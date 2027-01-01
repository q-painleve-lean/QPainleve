/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.DifferenceConnection.Relative.BaseAction
public import QPainleve.AlgebraicGeometry.DifferenceConnection.Relative.Horizontal
public import QPainleve.AlgebraicGeometry.Modules.RelativeAutomorphism

/-! # The horizontal lift of the relative multiplicative group action -/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

open TauCeti.GroupScheme Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace TauCeti.AlgebraicGeometry.RelativeDifferenceConnection

variable {X Y S : Scheme.{u}} {σ : X ⟶ X} {I : X.IdealSheafData}
    (E : RelativeDifferenceConnection σ I)

/-- After pulling back a connection, the action of a function on the new base
is scalar multiplication on the pullback of the original module. -/
@[simp] theorem toModuleHom_baseAction {τ : Y ⟶ Y} (k : Y ⟶ X) (e : k ≫ σ = τ ≫ k)
    (b : Y ⟶ S) (hb : τ ≫ b = b) (c : Γ(S, ⊤)) :
    toModuleHom k e E E (baseAction ((pullback k e I).obj E) b hb c).asHom =
      globalSectionsSmul ((Scheme.Modules.pullback k).obj E.sheaf.obj) (b.appTop c) := by
  rw [toModuleHom_def]
  erw [FiniteLocallyFreeSheaf.toModuleHom_def, baseAction_apply]
  erw [globalSectionsSmul_naturality, ← Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp]

variable (p : X ⟶ S) (T : Over S)
local notation "π" => Limits.pullback.fst T.hom p
local notation "k" => Limits.pullback.snd T.hom p

/-- On a fibre product, the underlying action is the relative scalar action
on the module family. -/
theorem toModuleHom_baseAut_eq_relativeScalarAut
    {τ : Limits.pullback T.hom p ⟶ Limits.pullback T.hom p}
    (e : k ≫ σ = τ ≫ k) (h : τ ≫ π = π) (c : Γ(T.left, ⊤)ˣ) :
    toModuleHom k e E E (baseAut ((pullback k e I).obj E) π h c).asIso.hom =
      (p.relativeScalarAut E.sheaf.obj T c).asIso.hom := by
  rw [baseAut_hom, toModuleHom_baseAction, Scheme.Hom.relativeScalarAut_apply_hom]

/-- Every test point of the multiplicative group acts on the module family
by a unique horizontal automorphism. -/
theorem existsUnique_toModuleHom_eq_relativeScalarAction
    {τ : Limits.pullback T.hom p ⟶ Limits.pullback T.hom p}
    (e : k ≫ σ = τ ≫ k) (h : τ ≫ π = π) (x : T ⟶ (Gm S).X) :
    ∃! a : Aut ((pullback k e I).obj E), toModuleHom k e E E a.asIso.hom =
      ((p.relativeScalarAction E.sheaf.obj).app (op T) x).asIso.hom := by
  let c := Gm.pointsMulEquiv T x
  let a := baseAut ((pullback k e I).obj E) π h c
  have ha : toModuleHom k e E E a.asIso.hom =
      ((p.relativeScalarAction E.sheaf.obj).app (op T) x).asIso.hom := by
    rw [Scheme.Hom.relativeScalarAction_app_apply]
    exact toModuleHom_baseAut_eq_relativeScalarAut E p T e h c
  exact ⟨a, ha, fun b hb ↦ Aut.ext (Iso.ext (toModuleHom_injective k e E E (hb.trans ha.symm)))⟩

end TauCeti.AlgebraicGeometry.RelativeDifferenceConnection
