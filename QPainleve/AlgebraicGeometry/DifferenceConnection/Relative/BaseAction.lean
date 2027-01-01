/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pullback.Scalar
public import QPainleve.AlgebraicGeometry.VectorBundle.Pullback.Scalar
public import TauCeti.AlgebraicGeometry.DifferenceConnection.Relative.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Basic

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

/-- Zero acts by the zero morphism. -/
@[simp] theorem scalarOfFixed_zero :
    scalarOfFixed E 0 (map_zero σ.appTop.hom) = 0 := by
  apply hom_ext
  apply ObjectProperty.hom_ext
  change (scalarOfFixed E 0 (map_zero σ.appTop.hom)).hom.hom.hom = 0
  simp only [scalarOfFixed_hom, globalSectionsSmul_zero]

/-- One acts by the identity. -/
@[simp] theorem scalarOfFixed_one :
    scalarOfFixed E 1 (map_one σ.appTop.hom) = 𝟙 E := by
  apply hom_ext
  apply ObjectProperty.hom_ext
  change (scalarOfFixed E 1 (map_one σ.appTop.hom)).hom.hom.hom = 𝟙 E.sheaf.obj
  simp only [scalarOfFixed_hom, globalSectionsSmul_one]

/-- Addition of scalars gives addition of horizontal morphisms. -/
theorem scalarOfFixed_add (r s : Γ(X, ⊤)) (hr : σ.appTop r = r)
    (hs : σ.appTop s = s) :
    scalarOfFixed E (r + s) (by rw [map_add, hr, hs]) =
      scalarOfFixed E r hr + scalarOfFixed E s hs := by
  apply hom_ext
  apply ObjectProperty.hom_ext
  change (scalarOfFixed E (r + s) (by rw [map_add, hr, hs])).hom.hom.hom =
    (scalarOfFixed E r hr).hom.hom.hom + (scalarOfFixed E s hs).hom.hom.hom
  simp only [scalarOfFixed_hom, globalSectionsSmul_add]

/-- Multiplication of scalars gives composition of horizontal morphisms. -/
theorem scalarOfFixed_mul (r s : Γ(X, ⊤)) (hr : σ.appTop r = r)
    (hs : σ.appTop s = s) :
    scalarOfFixed E (r * s) (by rw [map_mul, hr, hs]) =
      scalarOfFixed E s hs ≫ scalarOfFixed E r hr := by
  apply hom_ext
  apply ObjectProperty.hom_ext
  change (scalarOfFixed E (r * s) (by rw [map_mul, hr, hs])).hom.hom.hom =
    (scalarOfFixed E s hs).hom.hom.hom ≫ (scalarOfFixed E r hr).hom.hom.hom
  simp only [scalarOfFixed_hom, globalSectionsSmul_mul]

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
    map_zero' := by
      apply End.ext
      simp only [map_zero]
      exact scalarOfFixed_zero E
    map_one' := by
      apply End.ext
      simp only [map_one]
      exact scalarOfFixed_one E
    map_add' r s := by
      apply End.ext
      simp only [map_add]
      exact scalarOfFixed_add E _ _ (fixed r) (fixed s)
    map_mul' r s := by
      apply End.ext
      simp only [map_mul]
      exact scalarOfFixed_mul E _ _ (fixed r) (fixed s)
  }

/-- A base function acts on the connection by its shift-invariant pullback. -/
theorem baseAction_asHom (r : Γ(S, ⊤)) :
    (baseAction E p hp r).asHom = scalarOfFixed E (p.appTop r)
      (RingHom.congr_fun (Scheme.Hom.appTop_hom_eq_comp hp).symm r) := by rfl

/-- The underlying module map multiplies by the pullback of the base function. -/
@[simp] theorem baseAction_apply (r : Γ(S, ⊤)) :
    (baseAction E p hp r).asHom.hom.hom.hom = globalSectionsSmul E.sheaf.obj (p.appTop r) := by
  rw [baseAction_asHom, scalarOfFixed_hom]

/-- The base ring action is central on the category of connections. -/
@[reassoc] theorem baseAction_naturality {F : RelativeDifferenceConnection σ I}
    (f : E ⟶ F) (r : Γ(S, ⊤)) :
    (baseAction E p hp r).asHom ≫ f = f ≫ (baseAction F p hp r).asHom :=
  scalarOfFixed_naturality E f _ (RingHom.congr_fun (Scheme.Hom.appTop_hom_eq_comp hp).symm r)

/-- The multiplicative group of the base acts by horizontal automorphisms. -/
def baseAut (hp : σ ≫ p = p) : Γ(S, ⊤)ˣ →* Aut E :=
  (Aut.unitsEndEquivAut _).toMonoidHom.comp (Units.map (baseAction E p hp).toMonoidHom)

/-- The forward map of a base unit acts by its underlying section. -/
@[simp] theorem baseAut_hom (c : Γ(S, ⊤)ˣ) :
    (baseAut E p hp c).asIso.hom = (baseAction E p hp (c : Γ(S, ⊤))).asHom := by rfl

/-- The inverse map of a base unit acts by the section of its inverse. -/
@[simp] theorem baseAut_inv (c : Γ(S, ⊤)ˣ) :
    (baseAut E p hp c).asIso.inv = (baseAction E p hp (↑c⁻¹ : Γ(S, ⊤))).asHom := by rfl

/-- On the underlying sheaf the action is multiplication by a unit. -/
theorem baseAut_apply (c : Γ(S, ⊤)ˣ) :
    (baseAut E p hp c).asIso.hom.hom.hom.hom =
      globalSectionsSmul E.sheaf.obj (p.appTop c) := by
  rw [baseAut_hom, baseAction_apply]

/-- The inverse acts on the sheaf by the inverse unit. -/
theorem baseAut_inv_apply (c : Γ(S, ⊤)ˣ) :
    (baseAut E p hp c).asIso.inv.hom.hom.hom =
      globalSectionsSmul E.sheaf.obj (p.appTop ↑c⁻¹) := by
  rw [baseAut_inv, baseAction_apply]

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
