/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Skyscraper.Stalk

/-! # Comparing the residue field skyscraper with the skyscraper of the stalk module -/

public noncomputable section

open CategoryTheory Opposite TauCeti.SheafOfModules

universe u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} (x : X)

local notation "κ" => X.residueField x
local notation "action" => (inferInstance : Module (X.presheaf.stalk x)
  (IsLocalRing.ResidueField (X.presheaf.stalk x)))
local notation "sky" => @skyscraper X X.sheaf x κ _ action

private def residueComparison : skyscraperResidueField x ⟶ sky :=
  @skyscraperHomEquiv X X.sheaf x κ _ action (skyscraperResidueField x)
    (skyscraperResidueFieldStalkLinearEquiv x).toLinearMap

private theorem residueComparison_apply (U : X.Opens)
    (s : Γ(skyscraperResidueField x, U)) (p : PLift (x ∈ U)) :
    (residueComparison x).app U s p = skyscraperResidueFieldEquiv x p.down s :=
  (@skyscraperHomEquiv_apply_val_app_apply X X.sheaf x κ _ action
    (skyscraperResidueField x) (skyscraperResidueFieldStalkLinearEquiv x).toLinearMap
    (op U) s p).trans (skyscraperResidueFieldStalkLinearEquiv_germ p.down s)

private instance : IsIso (residueComparison x) := by
  apply Modules.Hom.isIso_iff_isIso_app.mpr
  intro U
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  by_cases hx : x ∈ U
  · let : Unique (PLift (x ∈ U)) := ⟨⟨⟨hx⟩⟩, fun _ ↦ Subsingleton.elim _ _⟩
    refine ((Equiv.funUnique (PLift (x ∈ U)) κ).bijective.of_comp_iff' _).mp ?_
    have he : (Equiv.funUnique (PLift (x ∈ U)) κ) ∘ (residueComparison x).app U =
        ⇑(skyscraperResidueFieldEquiv x hx) :=
      funext fun s ↦ residueComparison_apply x U s ⟨hx⟩
    rw [he]
    exact (skyscraperResidueFieldEquiv x hx).bijective
  · have := subsingleton_skyscraperResidueField x hx
    refine ⟨Function.injective_of_subsingleton _, fun t ↦ ⟨0, ?_⟩⟩
    funext p
    exact (hx p.down).elim

/-- The direct image of the residue field along its point is the skyscraper sheaf
associated with the residue field as a module over the local ring. -/
def skyscraperResidueFieldIsoSkyscraper : skyscraperResidueField x ≅ sky :=
  asIso (residueComparison x)

@[simp] theorem skyscraperResidueFieldIsoSkyscraper_hom_app_apply (U : X.Opens)
    (s : Γ(skyscraperResidueField x, U)) (p : PLift (x ∈ U)) :
    (skyscraperResidueFieldIsoSkyscraper x).hom.app U s p =
      skyscraperResidueFieldEquiv x p.down s :=
  residueComparison_apply x U s p

@[simp] theorem skyscraperResidueFieldEquiv_skyscraperResidueFieldIsoSkyscraper_inv_app_apply
    {U : X.Opens}
    (hx : x ∈ U) (t : Γ(sky, U)) :
    skyscraperResidueFieldEquiv x hx ((skyscraperResidueFieldIsoSkyscraper x).inv.app U t) =
      t ⟨hx⟩ := by
  rw [← skyscraperResidueFieldIsoSkyscraper_hom_app_apply x U _ ⟨hx⟩]
  exact congrFun ((skyscraperResidueFieldIsoSkyscraper x).modules_inv_hom_id_app_apply U t) ⟨hx⟩

end AlgebraicGeometry.Scheme
