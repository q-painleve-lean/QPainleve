/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pullback.Scalar
public import QPainleve.AlgebraicGeometry.VectorBundle.Pullback.Scalar
public import TauCeti.AlgebraicGeometry.DifferenceConnection.Relative.Basic
import TauCeti.AlgebraicGeometry.Scheme.Basic

/-! # The action of invariant functions on relative difference connections -/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

variable {X Y : Scheme.{u}}

namespace TauCeti.AlgebraicGeometry.RelativeDifferenceConnection

variable {σ : X ⟶ X} {I : X.IdealSheafData} (E : RelativeDifferenceConnection σ I)

/-- Multiplication by a shift-invariant global function defines a horizontal morphism. -/
def scalarOfFixed (r : Γ(X, ⊤)) (hr : σ.appTop r = r) : E ⟶ E := by
  let i := Scheme.Opens.ι I.support.compl
  let f : E.sheaf ⟶ E.sheaf := ObjectProperty.homMk (globalSectionsSmul E.sheaf.obj r)
  apply homMk f
  apply ObjectProperty.hom_ext
  have hf : f.hom = globalSectionsSmul E.sheaf.obj r := rfl
  have hσ := FiniteLocallyFreeSheaf.pullback_map_hom_eq_globalSectionsSmul σ r hf
  rw [hr] at hσ
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    FiniteLocallyFreeSheaf.pullback_map_hom_eq_globalSectionsSmul i r hf,
    FiniteLocallyFreeSheaf.pullback_map_hom_eq_globalSectionsSmul i r hσ,
    globalSectionsSmul_naturality]

/-- Forgetting horizontality recovers multiplication by the original function. -/
@[simp] theorem scalarOfFixed_hom (r : Γ(X, ⊤)) (hr : σ.appTop r = r) :
    (scalarOfFixed E r hr).hom.hom.hom = globalSectionsSmul E.sheaf.obj r := by
  unfold scalarOfFixed
  rfl

/-- Multiplication by a fixed function commutes with horizontal maps. -/
@[reassoc] theorem scalarOfFixed_naturality {F : RelativeDifferenceConnection σ I}
    (f : E ⟶ F) (r : Γ(X, ⊤)) (hr : σ.appTop r = r) :
    scalarOfFixed E r hr ≫ f = f ≫ scalarOfFixed F r hr := by
  apply hom_ext
  apply ObjectProperty.hom_ext
  change (scalarOfFixed E r hr).hom.hom.hom ≫ f.hom.hom.hom =
    f.hom.hom.hom ≫ (scalarOfFixed F r hr).hom.hom.hom
  rw [scalarOfFixed_hom, scalarOfFixed_hom, globalSectionsSmul_naturality]

variable {S : Scheme.{u}} (p : X ⟶ S) (hp : σ ≫ p = p)

/-- Functions from a base over which the shift acts give horizontal endomorphisms. -/
def baseAction (hp : σ ≫ p = p) : Γ(S, ⊤) →+* End E := by
  have fixed (r : Γ(S, ⊤)) : σ.appTop (p.appTop r) = p.appTop r :=
    RingHom.congr_fun (Scheme.Hom.appTop_hom_eq_comp hp).symm r
  exact {
    toFun r := .of (scalarOfFixed E (p.appTop r) (fixed r))
    map_one' := by
      apply End.ext
      apply hom_ext
      apply ObjectProperty.hom_ext
      change (scalarOfFixed E _ (fixed 1)).hom.hom.hom = 𝟙 E.sheaf.obj
      rw [scalarOfFixed_hom, map_one, globalSectionsSmul_one]
    map_mul' r s := by
      apply End.ext
      apply hom_ext
      apply ObjectProperty.hom_ext
      change (scalarOfFixed E _ (fixed (r * s))).hom.hom.hom =
        (scalarOfFixed E _ (fixed s)).hom.hom.hom ≫
          (scalarOfFixed E _ (fixed r)).hom.hom.hom
      rw [scalarOfFixed_hom, scalarOfFixed_hom, scalarOfFixed_hom, map_mul, globalSectionsSmul_mul]
    map_zero' := by
      apply End.ext
      apply hom_ext
      apply ObjectProperty.hom_ext
      change (scalarOfFixed E _ (fixed 0)).hom.hom.hom = 0
      rw [scalarOfFixed_hom, map_zero, globalSectionsSmul_zero]
    map_add' r s := by
      apply End.ext
      apply hom_ext
      apply ObjectProperty.hom_ext
      change (scalarOfFixed E _ (fixed (r + s))).hom.hom.hom =
        (scalarOfFixed E _ (fixed r)).hom.hom.hom +
          (scalarOfFixed E _ (fixed s)).hom.hom.hom
      rw [scalarOfFixed_hom, scalarOfFixed_hom, scalarOfFixed_hom, map_add, globalSectionsSmul_add]
  }

/-- The underlying module map multiplies by the pullback of the base function. -/
@[simp] theorem baseAction_apply (r : Γ(S, ⊤)) :
    (baseAction E p hp r).asHom.hom.hom.hom = globalSectionsSmul E.sheaf.obj (p.appTop r) := by
  exact scalarOfFixed_hom E _ (RingHom.congr_fun (Scheme.Hom.appTop_hom_eq_comp hp).symm r)

/-- The base ring action is central on the category of connections. -/
@[reassoc] theorem baseAction_naturality {F : RelativeDifferenceConnection σ I}
    (f : E ⟶ F) (r : Γ(S, ⊤)) :
    (baseAction E p hp r).asHom ≫ f = f ≫ (baseAction F p hp r).asHom :=
  scalarOfFixed_naturality E f _ (RingHom.congr_fun (Scheme.Hom.appTop_hom_eq_comp hp).symm r)

/-- The multiplicative group of the base acts by horizontal automorphisms. -/
def baseAut (hp : σ ≫ p = p) : Γ(S, ⊤)ˣ →* Aut E :=
  (Aut.unitsEndEquivAut _).toMonoidHom.comp (Units.map (baseAction E p hp).toMonoidHom)

/-- On the underlying sheaf the action is multiplication by a unit. -/
@[simp] theorem baseAut_apply (c : Γ(S, ⊤)ˣ) :
    (baseAut E p hp c).asIso.hom.hom.hom.hom =
      globalSectionsSmul E.sheaf.obj (p.appTop c) := by
  unfold baseAut
  exact baseAction_apply E p hp c

/-- The automorphism induced by a unit is natural in the connection. -/
@[reassoc] theorem baseAut_naturality {F : RelativeDifferenceConnection σ I}
    (f : E ⟶ F) (c : Γ(S, ⊤)ˣ) :
    (baseAut E p hp c).asIso.hom ≫ f = f ≫ (baseAut F p hp c).asIso.hom :=
  baseAction_naturality E p hp f c

/-- Base change transports the action of any global function along a commuting square. -/
theorem map_baseAction {Z : Scheme.{u}} {τ : Y ⟶ Y} {q : Y ⟶ Z}
    (hq : τ ≫ q = q) {k : Y ⟶ X} {b : Z ⟶ S} (sq : CommSq k q p b) (e : k ≫ σ = τ ≫ k)
    (r : Γ(S, ⊤)) :
    (pullback k e I).map (baseAction E p hp r).asHom =
      (baseAction ((pullback k e I).obj E) q hq (b.appTop r)).asHom := by
  apply hom_ext
  rw [pullback_map_hom]
  apply ObjectProperty.hom_ext
  rw [baseAction_apply, FiniteLocallyFreeSheaf.pullback_map_hom_eq_globalSectionsSmul k _
    (baseAction_apply E p hp r), sq.appTop_apply]
  rfl

/-- Base change of the connection transports the action by pullback of units.
Only commutativity of the square and compatibility with the shifts are needed. -/
theorem mapAut_baseAut {Z : Scheme.{u}} {τ : Y ⟶ Y} {q : Y ⟶ Z}
    (hq : τ ≫ q = q) {k : Y ⟶ X} {b : Z ⟶ S} (sq : CommSq k q p b) (e : k ≫ σ = τ ≫ k)
    (c : Γ(S, ⊤)ˣ) :
    (RelativeDifferenceConnection.pullback k e I).mapAut E (baseAut E p hp c) =
      baseAut ((RelativeDifferenceConnection.pullback k e I).obj E) q hq
        (c.map b.appTop.hom.toMonoidHom) := by
  apply Aut.ext
  apply Iso.ext
  exact map_baseAction E p hp hq sq e c

end TauCeti.AlgebraicGeometry.RelativeDifferenceConnection
