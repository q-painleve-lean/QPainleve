/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Saturated.Basic

/-! # Sections of a saturated subbundle in coordinates -/

public noncomputable section

open CategoryTheory Function AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.sectionsBaseModule

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormalScheme X]
    (hX : topologicalKrullDim X ≤ 1) {E : FiniteLocallyFreeSheaf X}
    (L : Submodule X.functionField ((genericFiber X).obj E).obj)

/-- A section of a saturated subbundle extends to a larger open exactly
when its image in the ambient bundle extends. -/
theorem mem_range_sectionsRestrictionLinear_saturatedSubbundle_iff
    {A B : X.Opens} [Nonempty A] (i : A ⟶ B) (s : Γ((E.saturatedSubbundle L hX).obj, A)) :
    s ∈ LinearMap.range (sectionsRestrictionLinear _ i) ↔
      (E.saturatedSubbundleι L hX).hom.app A s ∈
        LinearMap.range (sectionsRestrictionLinear E.obj i) := by
  let j := (E.saturatedSubbundleι L hX).hom
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨j.app B t, ?_⟩
    rw [sectionsRestrictionLinear_apply, sectionsRestrictionLinear_apply]
    exact (j.naturality_apply i t).symm
  · rintro ⟨t, ht⟩
    have : Nonempty B := by
      obtain ⟨x, hx⟩ := ‹Nonempty A›
      exact ⟨x, leOfHom i hx⟩
    rw [sectionsRestrictionLinear_apply] at ht
    obtain ⟨u, hu⟩ := (E.exists_saturatedSubbundleι_app_eq_iff L hX (s := t)).mpr (by
      rw [← E.sectionsToGenericFiber_restrict i, ht]
      exact (E.exists_saturatedSubbundleι_app_eq_iff L hX).mp ⟨s, rfl⟩)
    refine ⟨u, j.app_injective_of_mono A ?_⟩
    change j.app B u = t at hu
    rw [sectionsRestrictionLinear_apply, j.naturality_apply i u, hu]
    exact ht

variable {R : Type u} [CommRing R] [X.Over (Spec (.of R))]
    {A : X.Opens} [Nonempty A] {W : Type*} [AddCommGroup W] [Module R W]
    (e : W ≃ₗ[R] Γ(E.obj, A)) {S : Submodule R W}
    (hS : ∀ w, w ∈ S ↔ E.sectionsToGenericFiber A (e w) ∈ L)

/-- In any coordinates on the ambient sections, the inverse image of
the generic subspace is the module of sections of its saturation. -/
def sectionsSaturatedSubbundleEquiv :
    Γ((E.saturatedSubbundle L hX).obj, A) ≃ₗ[R] S :=
  let j := (E.saturatedSubbundleι L hX).hom
  let a : Γ((E.saturatedSubbundle L hX).obj, A) →ₗ[R] Γ(E.obj, A) :=
    (((sectionsBasePresheafFunctor R).map j).app (Opposite.op A)).hom
  have ha (s) : a s = j.app A s :=
    sectionsBasePresheafFunctor_map_app_hom_apply R j _ s
  have hi : Function.Injective a := fun x y h ↦
    j.app_injective_of_mono A (by rwa [← ha, ← ha])
  (LinearEquiv.ofInjective (e.symm.toLinearMap.comp a) (e.symm.injective.comp hi)).trans
    (LinearEquiv.ofEq _ _ (by
      ext w
      rw [hS, ← E.exists_saturatedSubbundleι_app_eq_iff L hX, LinearMap.mem_range]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, e.symm_apply_eq, ha]
      rfl))

@[simp] theorem sectionsSaturatedSubbundleEquiv_apply (s : Γ((E.saturatedSubbundle L hX).obj, A)) :
    (sectionsSaturatedSubbundleEquiv hX L e hS s).val =
      e.symm ((E.saturatedSubbundleι L hX).hom.app A s) := by
  rw [sectionsSaturatedSubbundleEquiv]
  exact congrArg e.symm
    (sectionsBasePresheafFunctor_map_app_hom_apply R _ (Opposite.op A) s)

@[simp↓] theorem app_sectionsSaturatedSubbundleEquiv_symm (w : S) :
    (E.saturatedSubbundleι L hX).hom.app A ((sectionsSaturatedSubbundleEquiv hX L e hS).symm w) =
      e w.val := by
  rw [← e.symm_apply_eq, ← sectionsSaturatedSubbundleEquiv_apply hX L e hS,
    LinearEquiv.apply_symm_apply]

/-- The extension test on the saturation can be checked in the
ambient bundle on the corresponding section. -/
theorem sectionsSaturatedSubbundleEquiv_symm_mem_range_iff
    {B : X.Opens} (i : A ⟶ B) (w : S) :
    (sectionsSaturatedSubbundleEquiv hX L e hS).symm w ∈
        LinearMap.range (sectionsRestrictionLinear _ i) ↔
      e w.val ∈ LinearMap.range (sectionsRestrictionLinear E.obj i) := by
  rw [mem_range_sectionsRestrictionLinear_saturatedSubbundle_iff,
    app_sectionsSaturatedSubbundleEquiv_symm]

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
