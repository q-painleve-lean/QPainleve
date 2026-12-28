/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Moduli.BaseChange.Symmetry.Basic

/-!
# Compatibility of affine base change with the symmetry laws

The comparison with base change respects the unit and composition
of translations and of shifts, and their commutation isomorphism.
All equations are in the filtered
groupoid, so they also control automorphisms.
-/

public noncomputable section

open Module TauCeti Multiplicative TensorProduct
open TwistedMonoidAlgebra (of characterAction)
open CategoryTheory QPainleve.IntegralTorus TauCeti.SplitTorus

universe w u

namespace QPainleve.ToricQConnection.FilteredModule

variable {N : Type*} [AddCommGroup N] [Free ℤ N]
    {ι R : Type*} [Fintype ι] [CommRing R]
    {o : Orientation ℤ N (Fin 2)} {hN : finrank ℤ N = 2}
    {v : ι → N} {d : ι → ℤ} {q : Rˣ} {t s : ι → Rˣ}
    (S : Type w) [CommRing S] [Algebra R S]

local notation "φ" => Units.map (algebraMap R S : R →* S)

variable (X : FilteredModule.{w, u} o hN v d q t)

section Translation

/-- Scalar extension respects the trivial change of origin. -/
theorem translateBaseChange_one :
    (translateBaseChange S 1 (s := t) (fun i ↦ one_mul (t i)) (MonoidHom.comp_one φ)).hom.app X ≫
      translateOne.hom.app ((baseChange S).obj X) =
    (baseChange S).map (translateOne.hom.app X) := by
  apply baseChange_hom_ext
  intro x
  erw [comp_equiv_apply, translateOne_hom_app_equiv_apply,
    translateBaseChange_hom_app_equiv_apply, baseChange_map_equiv, LinearEquiv.baseChange_tmul,
    translateOne_hom_app_equiv_apply]

variable (γ δ : Multiplicative (Dual ℤ N) →* Rˣ) {ρ : Multiplicative (Dual ℤ N) →* Rˣ}
    {r : ι → Rˣ}
    (hs : ∀ i, γ (ofAdd (o.intersectionForm (v i))) * t i = s i)
    (hr : ∀ i, δ (ofAdd (o.intersectionForm (v i))) * s i = r i) (he : δ * γ = ρ)

/-- Extending the product of two translations agrees with extending
them separately, including the comparison for their product. -/
theorem translateBaseChange_mul :
    (baseChange S).map ((translateMul γ δ hs hr he).hom.app X) ≫
      (translateBaseChange S ρ (s := r)
        (fun i ↦ by rw [← he, mul_apply, mul_assoc, hs, hr]) rfl).hom.app X =
    (translateBaseChange S δ hr rfl).hom.app ((translate γ hs).obj X) ≫
      (translate (s := φ ∘ r) ((φ).comp δ)
        (fun i ↦ (map_mul φ _ _).symm.trans (congrArg φ (hr i)))).map
          ((translateBaseChange S γ hs rfl).hom.app X) ≫
      (translateMul ((φ).comp γ) ((φ).comp δ) (s := φ ∘ s) (r := φ ∘ r)
        (fun i ↦ (map_mul φ _ _).symm.trans (congrArg φ (hs i)))
        (fun i ↦ (map_mul φ _ _).symm.trans (congrArg φ (hr i)))
        (ρ := (φ).comp ρ) (by rw [← he, MonoidHom.comp_mul])).hom.app ((baseChange S).obj X) := by
  apply baseChange_hom_ext
  intro x
  erw [comp_equiv_apply, translateBaseChange_hom_app_equiv_apply, baseChange_map_equiv,
    LinearEquiv.baseChange_tmul, translateMul_hom_app_equiv_apply, comp_equiv_apply,
    comp_equiv_apply, translateMul_hom_app_equiv_apply, translate_map_equiv,
    translateBaseChange_hom_app_equiv_apply, translateBaseChange_hom_app_equiv_apply]

end Translation

section Shift

/-- Scalar extension respects the zero shift. -/
theorem shiftBaseChange_zero :
    (shiftBaseChange S (o := o) (v := v) (hN := hN) (zero_dotProduct d)
        (shiftCenters_zero q t)).hom.app X ≫
      (shiftZero (q := φ q) (t := φ ∘ t) (v := v) (hN := hN) (d := d) (o := o)).hom.app
        ((baseChange S).obj X) =
    (baseChange S).map (shiftZero.hom.app X) := by
  apply baseChange_hom_ext
  intro x
  erw [comp_equiv_apply, shiftZero_hom_app_equiv_apply,
    shiftBaseChange_hom_app_equiv_apply, baseChange_map_equiv, LinearEquiv.baseChange_tmul,
    shiftZero_hom_app_equiv_apply]

variable {h k l : ι → ℤ} {r : ι → Rˣ}
    (hh : h ⬝ᵥ d = 0) (hs : shiftCenters q h t = s)
    (hk : k ⬝ᵥ d = 0) (hr : shiftCenters q k s = r) (he : k + h = l)

/-- Extending a sum of shifts agrees with extending each shift in turn. -/
theorem shiftBaseChange_add :
    (baseChange S).map ((shiftAdd hh hs hk hr he).hom.app X) ≫
      (shiftBaseChange S (h := l) (by rw [← he, add_dotProduct, hk, hh, add_zero])
        (s := r) (by rw [← he, ← shiftCenters_add, hs, hr])).hom.app X =
    (shiftBaseChange S hk hr).hom.app ((shift hh hs).obj X) ≫
      (shift (s := φ ∘ r) hk ((map_shiftCenters φ q s k).symm.trans
        (congrArg (φ ∘ ·) hr))).map ((shiftBaseChange S hh hs).hom.app X) ≫
      (shiftAdd hh ((map_shiftCenters φ q t h).symm.trans (congrArg (φ ∘ ·) hs))
        hk ((map_shiftCenters φ q s k).symm.trans (congrArg (φ ∘ ·) hr)) he).hom.app
          ((baseChange S).obj X) := by
  apply baseChange_hom_ext
  intro x
  erw [comp_equiv_apply, shiftBaseChange_hom_app_equiv_apply, baseChange_map_equiv,
    LinearEquiv.baseChange_tmul, shiftAdd_hom_app_equiv_apply, comp_equiv_apply,
    comp_equiv_apply, shiftAdd_hom_app_equiv_apply, shift_map_equiv,
    shiftBaseChange_hom_app_equiv_apply, shiftBaseChange_hom_app_equiv_apply]

end Shift

section Mixed

variable (γ : Multiplicative (Dual ℤ N) →* Rˣ)
    (hs : ∀ i, γ (ofAdd (o.intersectionForm (v i))) * t i = s i)
    {h : ι → ℤ} (hh : h ⬝ᵥ d = 0)

/-- Scalar extension respects the commutation isomorphism between translation
and shift. The two paths on the extended side have the same action and steps. -/
theorem translateShift_baseChange (X : FilteredModule.{w, u} o hN v d q t) :
    (shiftBaseChange S hh rfl).hom.app ((translate γ hs).obj X) ≫
      (shift hh (map_shiftCenters φ q s h).symm).map
        ((translateBaseChange S γ hs rfl).hom.app X) =
    (baseChange S).map ((translateShift γ hs hh).hom.app X) ≫
      (translateBaseChange S γ (t := shiftCenters q h t) (s := shiftCenters q h s)
        (fun i ↦ by simp only [shiftCenters_apply, ← hs i]; ac_rfl) rfl).hom.app
          ((shift hh rfl).obj X) ≫
      (translate (t := φ ∘ shiftCenters q h t) (s := φ ∘ shiftCenters q h s) ((φ).comp γ)
        (fun i ↦ by
          simp only [MonoidHom.comp_apply, Function.comp_apply, ← map_mul, shiftCenters_apply,
            ← hs i]
          congr 1
          ac_rfl)).map ((shiftBaseChange S hh rfl).hom.app X) := by
  apply baseChange_hom_ext
  intro x
  erw [comp_equiv_apply, shift_map_equiv, translateBaseChange_hom_app_equiv_apply,
    shiftBaseChange_hom_app_equiv_apply, comp_equiv_apply, comp_equiv_apply, translate_map_equiv,
    shiftBaseChange_hom_app_equiv_apply, translateBaseChange_hom_app_equiv_apply,
    baseChange_map_equiv, LinearEquiv.baseChange_tmul, translateShift_hom_app_equiv_apply]

end Mixed

end QPainleve.ToricQConnection.FilteredModule
