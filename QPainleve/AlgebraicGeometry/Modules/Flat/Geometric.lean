/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Flat.Pullback
public import QPainleve.AlgebraicGeometry.Modules.FinitePresentation.Stalk
import QPainleve.RingTheory.Flat.Presentation
public import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Field
public import TauCeti.AlgebraicGeometry.ResidueField

/-! # Detecting flat quotients by injectivity at geometric points -/

public section

open CategoryTheory TauCeti.SheafOfModules

universe u

open AlgebraicGeometry Scheme.Modules

namespace CategoryTheory.ShortComplex.Exact

variable {X Y : Scheme.{u}} {S : ShortComplex Y.Modules}

/-- In a right exact presentation, a flat middle stalk and a finitely
presented quotient stalk suffice to test freeness of the quotient at a
single field-valued point above that stalk. -/
theorem free_stalk_X₃_of_injective_stalkₗ_pullback (h : S.Exact) [Epi S.g]
    (p : X ⟶ Y) (x : X) (hx : IsField (X.presheaf.stalk x))
    [Module.Flat (Y.presheaf.stalk (p x)) (S.X₂.presheaf.stalk (p x))]
    [Module.FinitePresentation (Y.presheaf.stalk (p x)) (S.X₃.presheaf.stalk (p x))]
    (hi : Function.Injective (((pullback p).map S.f).stalkₗ x)) :
    Module.Free (Y.presheaf.stalk (p x)) (S.X₃.presheaf.stalk (p x)) := by
  let : Algebra (Y.presheaf.stalk (p x)) (X.presheaf.stalk x) :=
    stalkAlgebra p.toRingCatSheafHom x
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (p x)) (X.presheaf.stalk x)) := by
    change IsLocalHom (ringStalkMap p.toRingCatSheafHom x).hom
    rw [Scheme.Hom.ringStalkMap_toRingCatSheafHom]
    exact inferInstanceAs (IsLocalHom (p.stalkMap x).hom)
  let := hx.toField
  apply (exact_stalkₗ_of_exact h (p x)).free_of_injective_lTensor
    (S.g.stalkₗ_surjective_of_epi (p x)) (X.presheaf.stalk x)
  rw [Hom.stalkₗ_eq_stalkMapCommRing] at hi ⊢
  exact (injective_stalkMapCommRing_pullback_map_iff p.toRingCatSheafHom _ x S.f).mp hi

/-- A finite presentation hypothesis on the quotient alone suffices.
Neither of the presenting modules needs to be quasi-coherent. -/
theorem isFlatOver_X₃_of_mono_geometric (h : S.Exact) [Epi S.g]
    [S.X₃.IsFinitePresentation] (h₂ : IsFlatOver S.X₂ (𝟙 Y))
    (hm : ∀ (K : Type u) [Field K] [IsAlgClosed K] (p : Spec (.of K) ⟶ Y),
      Mono ((pullback p).map S.f)) :
    IsFlatOver S.X₃ (𝟙 Y) := by
  refine isFlatOver_id_iff.mpr fun y ↦ ?_
  let p := Y.fromSpecAlgebraicClosure y
  have hy : y ∈ Set.range p := by
    unfold p
    rw [Y.range_fromSpecAlgebraicClosure]
    rfl
  obtain ⟨x, hx⟩ := hy
  rw [← hx]
  have := isFlatOver_id_iff.mp h₂ (p x)
  have := S.X₃.finitePresentation_stalk (p x)
  have := hm _ p
  have := h.free_stalk_X₃_of_injective_stalkₗ_pullback p x (Spec.isField_stalk x)
    (((pullback p).map S.f).stalkₗ_injective_of_mono x)
  infer_instance

end CategoryTheory.ShortComplex.Exact
