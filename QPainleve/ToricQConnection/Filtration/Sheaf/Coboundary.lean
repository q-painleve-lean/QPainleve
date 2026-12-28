/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Restriction
public import QPainleve.AlgebraicGeometry.Modules.Twist.Comparison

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

section

variable {D : Type*} {A B : X.Modules} [MonObj A] [MonObj B]
    {L K : D → X.Modules} {j : ∀ m, L m ⟶ A} {k : ∀ m, K m ⟶ B} {w : D → I → ℤ}
    {q : Γ(X, ⊤)ˣ} {c : I → (𝟙_ X.Modules ⟶ A)} {b : I → (𝟙_ X.Modules ⟶ B)}
    {d : I → ℤ} {e : ℤ} (a : B ≅ A) [IsMonHom a.hom] (p : ∀ m, K m ⟶ L m)
    [∀ m, Epi (p m)] (hp : ∀ m, k m ≫ a.hom = p m ≫ j m) (hc : ∀ i, b i ≫ a.hom = c i)

local notation "R" => restrictEquivalence (w := w) (q := q) (d := d) (e := e) a p hp hc

/-- Keep the carrier and its family of subobjects together, so that comparing
actions on different algebras does not require reducing the transported module. -/
def underlyingSteps (V : Filtered j w q c d e) :
    Σ W : X.Modules, I → ℤ → Subobject W := ⟨V.obj.W.X, V.obj.step⟩

/-- Recover the carrier and the steps from a filtered object. -/
theorem underlyingSteps_eq (V : Filtered j w q c d e) :
    underlyingSteps V = ⟨V.obj.W.X, V.obj.step⟩ := by rfl

/-- An intersection packaged with its carrier is determined by the steps.
The statement also applies when two presentations use distinct algebras. -/
theorem window_of_underlyingSteps {D' : Type*} {H : D' → X.Modules}
    {l : ∀ m, H m ⟶ B} {w' : D' → I → ℤ} {q' : Γ(X, ⊤)ˣ} {d' : I → ℤ} {e' : ℤ}
    {V : Filtered j w q c d e} {W : Filtered l w' q' b d' e'}
    (h : underlyingSteps V = underlyingSteps W) (t : I → ℤ) :
    (⟨V.obj.W.X, window V t⟩ : Σ T : X.Modules, Subobject T) = ⟨W.obj.W.X, window W t⟩ := by
  rw [window_eq_iInf, window_eq_iInf]
  exact congrArg (fun s : Σ T : X.Modules, I → ℤ → Subobject T ↦
    (⟨s.1, ⨅ i, s.2 i (t i)⟩ : Σ T : X.Modules, Subobject T)) h

/-- Restriction preserves the full system of steps with its carrier. -/
@[simp] theorem restrictEquivalence_underlyingSteps (V : Filtered j w q c d e) :
    underlyingSteps ((R).functor.obj V) = underlyingSteps V := by rfl

/-- So does restriction along the inverse. -/
@[simp] theorem restrictEquivalence_inverse_underlyingSteps (V : Filtered k w q b d e) :
    underlyingSteps ((R).inverse.obj V) = underlyingSteps V := by rfl

end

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

/-- The comparison preserves the carrier with its whole system of steps. -/
@[simp] theorem coboundaryEquivalence_steps (V : Src) :
    underlyingSteps ((E).functor.obj V) = underlyingSteps V := by
  let s : (twistedTotal F a).X ≅ (twistedTotal F b).X := (Mon.forget _).mapIso φ
  have : IsMonHom s.hom := (φ).hom.isMonHom_hom
  exact restrictEquivalence_underlyingSteps s
    (fun m ↦ globalSectionsSmul (F.obj ⟨m⟩) ↑(c (ofAdd m)))
    (ιTwistedTotal_isoOfCoboundary_hom F a b c hc) hr V

/-- The inverse preserves the carrier with its whole system of steps. -/
@[simp] theorem coboundaryEquivalence_inverse_steps (V : Dst) :
    underlyingSteps ((E).inverse.obj V) = underlyingSteps V := by
  let s : (twistedTotal F a).X ≅ (twistedTotal F b).X := (Mon.forget _).mapIso φ
  have : IsMonHom s.hom := (φ).hom.isMonHom_hom
  exact restrictEquivalence_inverse_underlyingSteps s
    (fun m ↦ globalSectionsSmul (F.obj ⟨m⟩) ↑(c (ofAdd m)))
    (ιTwistedTotal_isoOfCoboundary_hom F a b c hc) hr V

end AlgebraicGeometry.Scheme.Modules.Filtration.Filtered
