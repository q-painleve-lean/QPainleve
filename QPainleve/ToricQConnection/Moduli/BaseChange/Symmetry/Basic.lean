/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Moduli.BaseChange.Basic
public import QPainleve.ToricQConnection.Moduli.Scalar
import QPainleve.Algebra.MonoidAlgebra.Twisted.Coboundary.BaseChange

/-!
# Scalar extension of changes of origin and integral shifts

The affine comparisons have identity underlying maps on the extended
modules. Translation changes the action and shifts change the filtration.
Neither comparison requires flatness.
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

/-- On the scalar inertia, base change is the map on units. -/
@[simp] theorem baseChange_map_scalar (X : FilteredModule.{w, u} o hN v d q t) (a : Rˣ) :
    (baseChange S).map (X.scalar a).asIso.hom =
      (((baseChange S).obj X).scalar (φ a)).asIso.hom := by
  apply baseChange_hom_ext
  intro x
  rw [scalar_apply, baseChange_map_equiv, LinearEquiv.baseChange_tmul, scalar_apply,
    Units.coe_map]
  change _ = algebraMap R S (a : R) • (1 ⊗ₜ[R] x)
  rw [algebraMap_smul, TensorProduct.tmul_smul]

/-- Two scalar automorphisms agree after extension precisely when their units do. -/
@[simp↓] theorem baseChange_map_scalar_eq_iff (X : FilteredModule.{w, u} o hN v d q t) {a b : Rˣ} :
    (baseChange S).map (X.scalar a).asIso.hom = (baseChange S).map (X.scalar b).asIso.hom ↔
      φ a = φ b := by
  rw [baseChange_map_scalar, baseChange_map_scalar]
  exact ⟨fun h ↦ scalar_injective _ (Aut.ext (Iso.ext h)), fun h ↦ by rw [h]⟩

section Translation

variable (γ : Multiplicative (Dual ℤ N) →* Rˣ)
    (hs : ∀ i, γ (ofAdd (o.intersectionForm (v i))) * t i = s i)

local notation "γS" => MonoidHom.comp φ γ

/-- Extension after a change of origin is restriction of the extended action
along the transported character, on the whole twisted algebra. -/
theorem baseChange_translate_action (X : FilteredModule.{w, u} o hN v d q t) :
    ((baseChange S).obj ((translate γ hs).obj X)).action =
      ((baseChange S).obj X).action.comp
        (characterAction (orientedFactor o hN (φ q)) γS).toAlgHom := by
  rw [baseChange_action, translate_obj_action, baseChange_action, baseChangeAction_def,
    baseChangeAction_def]
  exact TwistedMonoidAlgebra.baseChangeAction_comp_characterAction _ _ _

variable {γ' : Multiplicative (Dual ℤ N) →* Sˣ}
    (hγ : (Units.map (algebraMap R S : R →* S)).comp γ = γ')

/-- Natural comparison of translation and scalar extension. -/
def translateBaseChange :
    translate.{w, u} (q := q) (d := d) (hN := hN) γ hs ⋙ baseChange S ≅
      baseChange S ⋙ translate (s := φ ∘ s) γ'
        (fun i ↦ by simp only [← hγ, MonoidHom.comp_apply,
          Function.comp_apply, ← map_mul, hs]) :=
  NatIso.ofComponents (fun X ↦ (Groupoid.isoEquivHom _ _).symm
    (show (baseChange S).obj ((translate γ hs).obj X) ⟶
      (translate (s := φ ∘ s) γ'
        (fun i ↦ by simp only [← hγ, MonoidHom.comp_apply,
          Function.comp_apply, ← map_mul, hs])).obj
          ((baseChange S).obj X) from
      ⟨LinearEquiv.refl S (S ⊗[R] X.carrier), fun a x ↦ by
        rw [baseChange_translate_action, translate_obj_action]
        exact congrArg (fun δ ↦ (((baseChange S).obj X).action.comp
          (characterAction (orientedFactor o hN (φ q)) δ).toAlgHom) a x) hγ,
        fun _ _ ↦ Submodule.map_id _⟩))
    (by intros; apply hom_ext; intro; rfl)

@[simp↓] theorem translateBaseChange_hom_app_equiv_apply
    (X : FilteredModule.{w, u} o hN v d q t) (z : S ⊗[R] X.carrier) :
    ((translateBaseChange S γ hs hγ).hom.app X).equiv z = z := (rfl)

@[simp↓] theorem translateBaseChange_inv_app_equiv_apply
    (X : FilteredModule.{w, u} o hN v d q t) (z : S ⊗[R] X.carrier) :
    ((translateBaseChange S γ hs hγ).inv.app X).equiv z = z := (rfl)

end Translation

section Shift

variable {h : ι → ℤ} (hh : h ⬝ᵥ d = 0) (hs : shiftCenters q h t = s)

/-- Reindexing before or after extension gives the same filtered representation.
The two step families agree by `shift_obj_step` and `baseChange_step`. The component
uses the identity linear map so its action on tensors computes definitionally. -/
def shiftBaseChange :
    shift.{w, u} (o := o) (v := v) (hN := hN) hh hs ⋙ baseChange S ≅
      baseChange S ⋙ shift (s := φ ∘ s) hh ((map_shiftCenters φ q t h).symm.trans
        (congrArg (φ ∘ ·) hs)) :=
  NatIso.ofComponents (fun X ↦ (Groupoid.isoEquivHom _ _).symm
    (show (baseChange S).obj ((shift hh hs).obj X) ⟶
      (shift (s := φ ∘ s) hh ((map_shiftCenters φ q t h).symm.trans
        (congrArg (φ ∘ ·) hs))).obj ((baseChange S).obj X) from
      ⟨LinearEquiv.refl S (S ⊗[R] X.carrier), fun _ _ ↦ rfl, fun i n ↦ by
        rw [baseChange_step, shift_obj_step, shift_obj_step, baseChange_step]
        exact Submodule.map_id _⟩))
    (by intros; apply hom_ext; intro; rfl)

@[simp↓] theorem shiftBaseChange_hom_app_equiv_apply
    (X : FilteredModule.{w, u} o hN v d q t) (z : S ⊗[R] X.carrier) :
    ((shiftBaseChange S hh hs).hom.app X).equiv z = z := (rfl)

@[simp↓] theorem shiftBaseChange_inv_app_equiv_apply
    (X : FilteredModule.{w, u} o hN v d q t) (z : S ⊗[R] X.carrier) :
    ((shiftBaseChange S hh hs).inv.app X).equiv z = z := (rfl)

end Shift

end QPainleve.ToricQConnection.FilteredModule
