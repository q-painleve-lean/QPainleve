/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
public import TauCeti.AlgebraicGeometry.Modules.Linear
public import TauCeti.AlgebraicGeometry.LineBundle.Dual

/-! # Sections as morphisms out of a line bundle -/

public noncomputable section

open CategoryTheory CategoryTheory.Abelian MonoidalCategory
open TauCeti AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (k : Type u) [CommRing k] [X.Over (Spec (.of k))]

variable (D M : X.Modules)

/-- Tensoring by a section of the second factor parametrizes all morphisms
from the first factor when the latter is invertible. -/
def tensorWithSectionEquiv [SheafOfModules.isInvertible X D] :
    Γ(M, ⊤) ≃ₗ[k] (D ⟶ D ⊗ M) :=
  LinearEquiv.ofBijective
    { toFun := tensorWithSection D
      map_add' := tensorWithSection_add D
      map_smul' r s := by
        rw [RingHom.id_apply, base_smul_globalSections, tensorWithSection_smul,
          smul_eq_comp_globalSectionsSmul] } (by
    let e : Γ(M, ⊤) ≃ (D ⟶ D ⊗ M) := M.unitHomEquivTop.symm.trans
      ((tensorLeft D).asEquivalence.fullyFaithfulFunctor.homEquiv.trans
        (Iso.homCongr (ρ_ D) (Iso.refl _)))
    have he : ⇑e = tensorWithSection D := by
      funext s
      change (ρ_ D).inv ≫ (D ◁ M.unitHomEquivTop.symm s) ≫ 𝟙 _ = _
      rw [Category.comp_id, tensorWithSection_def]
    change Function.Bijective (tensorWithSection D (L := M))
    rw [← he]
    exact e.bijective)

@[simp] theorem tensorWithSectionEquiv_apply [SheafOfModules.isInvertible X D]
    (s : Γ(M, ⊤)) :
    tensorWithSectionEquiv k D M s = tensorWithSection D s := by rfl

variable (N : X.Modules) (s : 𝟙_ X.Modules ⟶ N)

/-- Tensoring by the section as a natural transformation. -/
def twistBySection : 𝟭 X.Modules ⟶ tensorLeft N :=
  (leftUnitorNatIso X.Modules).inv ≫ (tensoringLeft X.Modules).map s

@[reassoc, simp]
lemma twistBySection_app (M : X.Modules) :
    (twistBySection N s).app M = (λ_ M).inv ≫ s ▷ M := by rfl

end AlgebraicGeometry.Scheme.Modules
