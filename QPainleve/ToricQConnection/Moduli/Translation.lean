/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.CoordinateChange
public import QPainleve.ToricQConnection.Moduli.Affine

/-!
# Changes of origin in the filtered module problem

A translation acts on the representation by restriction of scalars. Its
value on each boundary character multiplies the corresponding centre,
while all steps remain fixed.
-/

public noncomputable section

open scoped Pointwise
open CategoryTheory Multiplicative QPainleve.IntegralTorus TauCeti.SplitTorus

namespace QPainleve.ToricQConnection.FilteredModule

universe w u

variable {ι R : Type*} [Fintype ι] [CommRing R]
  {v : ι → ℤ × ℤ} {d : ι → ℤ} {q : Rˣ} {t s : ι → Rˣ}
  (γ : Multiplicative (ℤ × ℤ) →* Rˣ)

private theorem translated_action (X : FilteredModule.{w, u} v d q t) (m : ℤ × ℤ) :
    X.action (change q (AddEquiv.refl _) γ (fun _ _ ↦ rfl) (Z q m)) =
      (γ (ofAdd m) : R) • X.action (Z q m) := by
  erw [change_Z]
  exact map_smul _ _ _

private theorem translate_filtration (X : FilteredModule.{w, u} v d q t)
    (hs : ∀ i, γ (ofAdd (-(v i).2, (v i).1)) * t i = s i) :
    let a := X.action.comp (change q (AddEquiv.refl _) γ (fun _ _ ↦ rfl)).toAlgHom
    HasToricFiltration.{w} (fun m ↦ a (Z q m)) (fun m i ↦ degree (v i) m)
      (fun i ↦ a (Z q (-(v i).2, (v i).1))) d q s X.step := by
  intro a
  have ha (m : ℤ × ℤ) : a (Z q m) = (γ (ofAdd m) : R) • X.action (Z q m) :=
    translated_action γ X m
  refine { X.filtration with homogeneous := ?_, scalar := ?_ }
  · intro m i n
    rw [ha, ← X.filtration.homogeneous m i n]
    rw [← Submodule.smul_eq_self_of_isUnit (N := (X.step i n).map (X.action (Z q m)))
      (γ (ofAdd m)).isUnit, Submodule.pointwise_smul_def, ← Submodule.map_comp]
    rfl
  · intro i n x hx
    rw [ha, ← hs, mul_assoc, Units.val_mul, mul_smul, LinearMap.smul_apply, ← smul_sub]
    exact (X.step i (n + 1)).smul_mem _ (X.filtration.scalar i n x hx)

/-- Restrict the action along a translation while keeping every step fixed. -/
@[expose] def translate (hs : ∀ i, γ (ofAdd (-(v i).2, (v i).1)) * t i = s i) :
    FilteredModule.{w, u} v d q t ⥤ FilteredModule.{w, u} v d q s where
  obj X := ⟨X.carrier, X.action.comp (change q (AddEquiv.refl _) γ (fun _ _ ↦ rfl)).toAlgHom,
    X.step, by exact translate_filtration γ X hs⟩
  map f := ⟨f.equiv, fun a ↦ f.intertwine _, f.map_step⟩

/-- In the translated representation each monomial picks up its character value. -/
@[simp] theorem translate_obj_action_Z
    (hs : ∀ i, γ (ofAdd (-(v i).2, (v i).1)) * t i = s i)
    (X : FilteredModule.{w, u} v d q t) (m : ℤ × ℤ) :
    ((translate γ hs).obj X).action (Z q m) = (γ (ofAdd m) : R) • X.action (Z q m) :=
  translated_action γ X m

/-- A trivial translation acts by the identity. -/
def translateOne :
    translate.{w, u} (q := q) (d := d) (v := v) (s := t) 1 (fun i ↦ one_mul (t i)) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun X ↦ (Groupoid.isoEquivHom _ _).symm
    (show (translate (q := q) (v := v) (d := d) (s := t) 1 (fun i ↦ one_mul (t i))).obj X ⟶ X from
      ⟨LinearEquiv.refl R X.carrier, fun a x ↦ by
        change X.action (change q (AddEquiv.refl _) 1 (fun _ _ ↦ rfl) a) x = X.action a x
        rw [change_refl]
        rfl, fun _ _ ↦ Submodule.map_id _⟩))
    (by intros; apply hom_ext; intro; rfl)

variable (δ : Multiplicative (ℤ × ℤ) →* Rˣ) {r : ι → Rˣ}

/-- Composition of translations is multiplication of characters. -/
def translateMul {ρ : Multiplicative (ℤ × ℤ) →* Rˣ}
    (hs : ∀ i, γ (ofAdd (-(v i).2, (v i).1)) * t i = s i)
    (hr : ∀ i, δ (ofAdd (-(v i).2, (v i).1)) * s i = r i) (he : δ * γ = ρ) :
    translate.{w, u} (d := d) (q := q) γ hs ⋙ translate δ hr ≅
      translate (s := r) ρ (fun i ↦ by rw [← he, mul_apply, mul_assoc, hs, hr]) :=
  NatIso.ofComponents (fun X ↦ (Groupoid.isoEquivHom _ _).symm
    (show (translate δ hr).obj ((translate γ hs).obj X) ⟶
      (translate (s := r) ρ (fun i ↦ by rw [← he, mul_apply, mul_assoc, hs, hr])).obj X from
      ⟨LinearEquiv.refl R X.carrier, fun a x ↦ by
        change X.action (((change q (AddEquiv.refl _) δ (fun _ _ ↦ rfl)).trans
          (change q (AddEquiv.refl _) γ (fun _ _ ↦ rfl))) a) x =
            X.action (change q (AddEquiv.refl _) ρ (fun _ _ ↦ rfl) a) x
        erw [change_trans]
        rw [← he]
        rfl, fun _ _ ↦ Submodule.map_id _⟩))
    (by intros; apply hom_ext; intro; rfl)

/-- Translation gives an equivalence even when it fixes every centre. -/
@[expose] def translateEquivalence (hs : ∀ i, γ (ofAdd (-(v i).2, (v i).1)) * t i = s i) :
    FilteredModule.{w, u} v d q t ≌ FilteredModule.{w, u} v d q s :=
  have ht : ∀ i, γ⁻¹ (ofAdd (-(v i).2, (v i).1)) * s i = t i := fun i ↦ by
    rw [← hs, inv_apply, inv_mul_cancel_left]
  { functor := translate γ hs
    inverse := translate γ⁻¹ ht
    unitIso := (translateMul γ γ⁻¹ hs ht (inv_mul_cancel γ) ≪≫ translateOne).symm
    counitIso := translateMul γ⁻¹ γ ht hs (mul_inv_cancel γ) ≪≫ translateOne
    functor_unitIso_comp := fun _ ↦ by apply hom_ext; intro; rfl }

/-- A change of origin commutes with the orthogonal shift on the whole groupoid. -/
def translateShift {h : ι → ℤ}
    (hs : ∀ i, γ (ofAdd (-(v i).2, (v i).1)) * t i = s i) (hh : h ⬝ᵥ d = 0) :
    translate.{w, u} (q := q) γ hs ⋙ shift hh rfl ≅
      shift hh rfl ⋙ translate (s := shiftCenters q h s) γ (fun i ↦ by
        simp only [shiftCenters_apply, ← hs i]
        ac_rfl) :=
  Iso.refl _

end QPainleve.ToricQConnection.FilteredModule
