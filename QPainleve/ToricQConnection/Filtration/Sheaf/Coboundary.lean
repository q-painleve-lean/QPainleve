/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Restriction
public import QPainleve.AlgebraicGeometry.Modules.Twist.Comparison.Basic

/-!
# Rescaling filtered actions of a twisted sum

A cochain rescales each generator family by a unit. The sections
specifying scalar action on graded quotients are transported together
with the twist. Steps and all their intersections are unchanged.
-/

public noncomputable section

open CategoryTheory MonoidalCategory Multiplicative TauCeti
open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.Scheme.Modules.Filtration.Filtered

universe u

variable {X : Scheme.{u}} {I : Type*} [Fintype I]

variable {M : Type} [AddMonoid M] [DecidableEq M]
    (F : Discrete M ⥤ X.Modules) [F.LaxMonoidal]
    (a b : Multiplicative M → Multiplicative M → Γ(X, ⊤)ˣ) [IsFactorSet a] [IsFactorSet b]
    (c : Multiplicative M → Γ(X, ⊤)ˣ)
    (hc : ∀ i j, a i j * c (i * j) = b i j * (c i * c j))
    (p : I → (𝟙_ X.Modules ⟶ (twistedTotal F a).X))
    (r : I → (𝟙_ X.Modules ⟶ (twistedTotal F b).X))
    (hr : ∀ i, p i ≫ (twistedTotalIsoOfCoboundary F a b c hc).hom.hom = r i)
    (w : M → I → ℤ) (q : Γ(X, ⊤)ˣ) (d : I → ℤ) (e : ℤ)

local notation "φ" => twistedTotalIsoOfCoboundary F a b c hc
local notation "Src" => Filtered (ιTwistedTotal F b) w q r d e
local notation "Dst" => Filtered (ιTwistedTotal F a) w q p d e

/-- Restricting along the rescaling gives an equivalence whenever it
identifies the distinguished sections. -/
def coboundaryEquivalence : Src ≌ Dst := by
  let s : (twistedTotal F a).X ≅ (twistedTotal F b).X := (Mon.forget _).mapIso φ
  haveI : IsMonHom s.hom := (φ).hom.isMonHom_hom
  exact restrictEquivalence s (fun m ↦ globalSectionsSmul (F.obj ⟨m⟩) ↑(c (ofAdd m)))
    (ιTwistedTotal_isoOfCoboundary_hom F a b c hc) hr

local notation "E" => coboundaryEquivalence F a b c hc p r hr w q d e

@[simp] theorem coboundaryEquivalence_steps (V : Src) :
    underlyingSteps ((E).functor.obj V) = underlyingSteps V := by
  let s : (twistedTotal F a).X ≅ (twistedTotal F b).X := (Mon.forget _).mapIso φ
  have : IsMonHom s.hom := (φ).hom.isMonHom_hom
  exact restrictEquivalence_underlyingSteps s
    (fun m ↦ globalSectionsSmul (F.obj ⟨m⟩) ↑(c (ofAdd m)))
    (ιTwistedTotal_isoOfCoboundary_hom F a b c hc) hr V

@[simp] theorem coboundaryEquivalence_window (V : Src) (t : I → ℤ) :
    (⟨((E).functor.obj V).obj.W.X, window ((E).functor.obj V) t⟩ :
      Σ T : X.Modules, Subobject T) = ⟨V.obj.W.X, window V t⟩ := by
  apply window_of_underlyingSteps
  apply coboundaryEquivalence_steps

@[simp] theorem coboundaryEquivalence_inverse_steps (V : Dst) :
    underlyingSteps ((E).inverse.obj V) = underlyingSteps V := by
  let s : (twistedTotal F a).X ≅ (twistedTotal F b).X := (Mon.forget _).mapIso φ
  have : IsMonHom s.hom := (φ).hom.isMonHom_hom
  exact restrictEquivalence_inverse_underlyingSteps s
    (fun m ↦ globalSectionsSmul (F.obj ⟨m⟩) ↑(c (ofAdd m)))
    (ιTwistedTotal_isoOfCoboundary_hom F a b c hc) hr V

@[simp] theorem coboundaryEquivalence_inverse_window (V : Dst) (t : I → ℤ) :
    (⟨((E).inverse.obj V).obj.W.X, window ((E).inverse.obj V) t⟩ :
      Σ T : X.Modules, Subobject T) = ⟨V.obj.W.X, window V t⟩ := by
  apply window_of_underlyingSteps
  apply coboundaryEquivalence_inverse_steps

end AlgebraicGeometry.Scheme.Modules.Filtration.Filtered
