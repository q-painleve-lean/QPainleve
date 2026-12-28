/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.MonoidAlgebra.Twisted.Character.Basic
public import QPainleve.ToricQConnection.Moduli.Affine

/-!
# Changes of origin in the filtered module problem

A translation acts on the representation by restriction of scalars. Its
value on each boundary character multiplies the corresponding centre,
while all steps remain fixed.
-/

public noncomputable section

open scoped Pointwise
open Module TauCeti TwistedMonoidAlgebra Multiplicative
open CategoryTheory QPainleve.IntegralTorus TauCeti.SplitTorus

namespace QPainleve.ToricQConnection.FilteredModule

universe w u

variable {N : Type*} [AddCommGroup N] [Free ℤ N]
variable {ι R : Type*} [Fintype ι] [CommRing R]
  {o : Orientation ℤ N (Fin 2)} {hN : finrank ℤ N = 2}
  {v : ι → N} {d : ι → ℤ} {q : Rˣ} {t s : ι → Rˣ}
  (γ : Multiplicative (Dual ℤ N) →* Rˣ)

private theorem translated_action (X : FilteredModule.{w, u} o hN v d q t) (m : Dual ℤ N) :
    X.action (characterAction (orientedFactor o hN q) γ (of (ofAdd m))) =
      (γ (ofAdd m) : R) • X.action (of (ofAdd m)) := by
  rw [characterAction_of]
  exact map_smul _ _ _

private theorem translate_filtration (X : FilteredModule.{w, u} o hN v d q t)
    (hs : ∀ i, γ (ofAdd (o.intersectionForm (v i))) * t i = s i) :
    let a := X.action.comp (characterAction (orientedFactor o hN q) γ).toAlgHom
    HasToricFiltration.{w} (fun m ↦ a (of (ofAdd m))) (fun (m : Dual ℤ N) i ↦ m (v i))
      (fun i ↦ a (of (ofAdd (o.intersectionForm (v i))))) d q s X.step := by
  intro a
  have ha (m : Dual ℤ N) : a (of (ofAdd m)) = (γ (ofAdd m) : R) • X.action (of (ofAdd m)) :=
    translated_action γ X m
  refine { X.filtration with homogeneous := ?_, scalar := ?_ }
  · intro m i n
    rw [ha, ← X.filtration.homogeneous m i n]
    rw [← Submodule.smul_eq_self_of_isUnit (N := (X.step i n).map (X.action (of (ofAdd m))))
      (γ (ofAdd m)).isUnit, Submodule.pointwise_smul_def, ← Submodule.map_comp]
    rfl
  · intro i n x hx
    rw [ha, ← hs, mul_assoc, Units.val_mul, mul_smul, LinearMap.smul_apply, ← smul_sub]
    exact (X.step i (n + 1)).smul_mem _ (X.filtration.scalar i n x hx)

/-- Restrict the action along a translation while keeping every step fixed. -/
@[expose, implicit_reducible]
def translate (hs : ∀ i, γ (ofAdd (o.intersectionForm (v i))) * t i = s i) :
    FilteredModule.{w, u} o hN v d q t ⥤ FilteredModule.{w, u} o hN v d q s where
  obj X := ⟨X.carrier, X.action.comp (characterAction (orientedFactor o hN q) γ).toAlgHom,
    X.step, by exact translate_filtration γ X hs⟩
  map f := ⟨f.equiv, fun a ↦ f.intertwine _, f.map_step⟩

/-- Translation precomposes the representation with the character automorphism. -/
theorem translate_obj_action
    (hs : ∀ i, γ (ofAdd (o.intersectionForm (v i))) * t i = s i)
    (X : FilteredModule.{w, u} o hN v d q t) :
    ((translate γ hs).obj X).action =
      X.action.comp (characterAction (orientedFactor o hN q) γ).toAlgHom := (rfl)

/-- In the translated representation each monomial picks up its character value. -/
@[simp] theorem translate_obj_action_of
    (hs : ∀ i, γ (ofAdd (o.intersectionForm (v i))) * t i = s i)
    (X : FilteredModule.{w, u} o hN v d q t) (m : Dual ℤ N) :
    ((translate γ hs).obj X).action (of (ofAdd m)) = (γ (ofAdd m) : R) • X.action (of (ofAdd m)) :=
  translated_action γ X m

/-- A trivial translation acts by the identity. -/
def translateOne :
    translate.{w, u} (q := q) (d := d) (o := o) (hN := hN) (v := v)
      (s := t) 1 (fun i ↦ one_mul (t i)) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun X ↦ (Groupoid.isoEquivHom _ _).symm
    (show (translate (q := q) (o := o) (hN := hN) (v := v) (d := d)
        (s := t) 1 (fun i ↦ one_mul (t i))).obj X ⟶ X from
      ⟨LinearEquiv.refl R X.carrier, fun a x ↦ by
        change X.action (characterAction (orientedFactor o hN q) 1 a) x = X.action a x
        rw [map_one]
        rfl, fun _ _ ↦ Submodule.map_id _⟩))
    (by intros; apply hom_ext; intro; rfl)

variable (δ : Multiplicative (Dual ℤ N) →* Rˣ) {r : ι → Rˣ}

/-- Composition of translations is multiplication of characters. -/
def translateMul {ρ : Multiplicative (Dual ℤ N) →* Rˣ}
    (hs : ∀ i, γ (ofAdd (o.intersectionForm (v i))) * t i = s i)
    (hr : ∀ i, δ (ofAdd (o.intersectionForm (v i))) * s i = r i) (he : δ * γ = ρ) :
    translate.{w, u} (hN := hN) (d := d) (q := q) γ hs ⋙ translate δ hr ≅
      translate (s := r) ρ (fun i ↦ by rw [← he, mul_apply, mul_assoc, hs, hr]) :=
  NatIso.ofComponents (fun X ↦ (Groupoid.isoEquivHom _ _).symm
    (show (translate δ hr).obj ((translate γ hs).obj X) ⟶
      (translate (s := r) ρ (fun i ↦ by rw [← he, mul_apply, mul_assoc, hs, hr])).obj X from
      ⟨LinearEquiv.refl R X.carrier, fun a x ↦ by
        change X.action (((characterAction (orientedFactor o hN q) δ).trans
          (characterAction (orientedFactor o hN q) γ)) a) x =
            X.action (characterAction (orientedFactor o hN q) ρ a) x
        rw [← he, mul_comm δ γ, map_mul]
        rfl, fun _ _ ↦ Submodule.map_id _⟩))
    (by intros; apply hom_ext; intro; rfl)

/-- Translation gives an equivalence even when it fixes every centre. -/
@[expose, implicit_reducible]
def translateEquivalence (hs : ∀ i, γ (ofAdd (o.intersectionForm (v i))) * t i = s i) :
    FilteredModule.{w, u} o hN v d q t ≌ FilteredModule.{w, u} o hN v d q s :=
  have ht : ∀ i, γ⁻¹ (ofAdd (o.intersectionForm (v i))) * s i = t i := fun i ↦ by
    rw [← hs, inv_apply, inv_mul_cancel_left]
  { functor := translate γ hs
    inverse := translate γ⁻¹ ht
    unitIso := (translateMul γ γ⁻¹ hs ht (inv_mul_cancel γ) ≪≫ translateOne).symm
    counitIso := translateMul γ⁻¹ γ ht hs (mul_inv_cancel γ) ≪≫ translateOne
    functor_unitIso_comp := fun _ ↦ by apply hom_ext; intro; rfl }

/-- A change of origin commutes with the orthogonal shift on the whole groupoid. -/
def translateShift {h : ι → ℤ}
    (hs : ∀ i, γ (ofAdd (o.intersectionForm (v i))) * t i = s i) (hh : h ⬝ᵥ d = 0) :
    translate.{w, u} (hN := hN) (q := q) γ hs ⋙ shift hh rfl ≅
      shift hh rfl ⋙ translate (s := shiftCenters q h s) γ (fun i ↦ by
        simp only [shiftCenters_apply, ← hs i]
        ac_rfl) :=
  Iso.refl _

variable {X Y : FilteredModule.{w, u} o hN v d q t}

@[simp↓] theorem translateOne_hom_app_equiv_apply
    (x : X.carrier) :
    (translateOne.hom.app X).equiv x = x := (rfl)

@[simp↓] theorem translateOne_inv_app_equiv_apply
    (x : X.carrier) :
    (translateOne.inv.app X).equiv x = x := (rfl)

variable (hs : ∀ i, γ (ofAdd (o.intersectionForm (v i))) * t i = s i)

@[simp] theorem translate_obj_step (X : FilteredModule.{w, u} o hN v d q t) :
    ((translate γ hs).obj X).step = X.step := (rfl)

@[simp] theorem translate_map_equiv (f : X ⟶ Y) :
    ((translate γ hs).map f).equiv = f.equiv := (rfl)

variable {Y : FilteredModule.{w, u} o hN v d q s}

@[simp] theorem translateEquivalence_functor :
    (translateEquivalence.{w, u} (q := q) (hN := hN) (d := d) γ hs).functor = translate γ hs :=
  (rfl)

@[simp] theorem translateEquivalence_inverse :
    (translateEquivalence.{w, u} (q := q) (hN := hN) (d := d) γ hs).inverse =
      translate γ⁻¹ (fun i ↦ by rw [← hs, inv_apply, inv_mul_cancel_left]) :=
  (rfl)

-- Rewriting the functor alone changes the type of the steps, which depends on the carrier.
@[simp↓] theorem translateEquivalence_functor_obj_step (X : FilteredModule.{w, u} o hN v d q t) :
    ((translateEquivalence γ hs).functor.obj X).step = X.step := (rfl)

@[simp↓] theorem translateEquivalence_inverse_obj_step (Y : FilteredModule.{w, u} o hN v d q s) :
    ((translateEquivalence γ hs).inverse.obj Y).step = Y.step := (rfl)

@[simp↓] theorem translateEquivalence_functor_obj_action_of
    (X : FilteredModule.{w, u} o hN v d q t) (m : Dual ℤ N) :
    ((translateEquivalence γ hs).functor.obj X).action (of (ofAdd m)) =
      (γ (ofAdd m) : R) • X.action (of (ofAdd m)) :=
  translated_action γ X m

@[simp↓] theorem translateEquivalence_functor_map_equiv
    {Z : FilteredModule.{w, u} o hN v d q t} (f : X ⟶ Z) :
    ((translateEquivalence γ hs).functor.map f).equiv = f.equiv := (rfl)

@[simp↓] theorem translateEquivalence_inverse_obj_action_of
    (Y : FilteredModule.{w, u} o hN v d q s) (m : Dual ℤ N) :
    ((translateEquivalence γ hs).inverse.obj Y).action (of (ofAdd m)) =
      ((γ⁻¹) (ofAdd m) : R) • Y.action (of (ofAdd m)) :=
  translated_action γ⁻¹ Y m

@[simp↓] theorem translateEquivalence_inverse_map_equiv
    {Z : FilteredModule.{w, u} o hN v d q s} (f : Y ⟶ Z) :
    ((translateEquivalence γ hs).inverse.map f).equiv = f.equiv := (rfl)

@[simp↓] theorem translateEquivalence_unitIso_hom_app_equiv_apply
    (x : X.carrier) :
    ((translateEquivalence γ hs).unitIso.hom.app X).equiv x = x := (rfl)

@[simp↓] theorem translateEquivalence_unitIso_inv_app_equiv_apply
    (x : X.carrier) :
    ((translateEquivalence γ hs).unitIso.inv.app X).equiv x = x := (rfl)

@[simp↓] theorem translateEquivalence_counitIso_hom_app_equiv_apply
    (x : Y.carrier) :
    ((translateEquivalence γ hs).counitIso.hom.app Y).equiv x = x := (rfl)

@[simp↓] theorem translateEquivalence_counitIso_inv_app_equiv_apply
    (x : Y.carrier) :
    ((translateEquivalence γ hs).counitIso.inv.app Y).equiv x = x := (rfl)

variable {ρ : Multiplicative (Dual ℤ N) →* Rˣ}
    (hr : ∀ i, δ (ofAdd (o.intersectionForm (v i))) * s i = r i) (he : δ * γ = ρ)

@[simp↓] theorem translateMul_hom_app_equiv_apply
    (x : X.carrier) :
    ((translateMul γ δ hs hr he).hom.app X).equiv x = x := (rfl)

@[simp↓] theorem translateMul_inv_app_equiv_apply
    (x : X.carrier) :
    ((translateMul γ δ hs hr he).inv.app X).equiv x = x := (rfl)

variable {h : ι → ℤ} (hh : h ⬝ᵥ d = 0)

@[simp↓] theorem translateShift_hom_app_equiv_apply
    (x : X.carrier) :
    ((translateShift γ hs hh).hom.app X).equiv x = x := (rfl)

@[simp↓] theorem translateShift_inv_app_equiv_apply
    (x : X.carrier) :
    ((translateShift γ hs hh).inv.app X).equiv x = x := (rfl)

end QPainleve.ToricQConnection.FilteredModule
