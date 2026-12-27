/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import QPainleve.Algebra.QuantumTorus.Oriented
public import QPainleve.ToricQConnection.Filtration.Shift

/-!
# Affine fibres of the filtered module problem

Fix a trivialization of the configuration torsor. The action is a representation
of the integral quantum torus, so the homogeneous and boundary operators in the
filtration conditions are determined by the same representation. Arrows lie
over the identity of the configuration and retain scalar automorphisms.
-/

public noncomputable section

open Module TauCeti TwistedMonoidAlgebra Multiplicative
open CategoryTheory TauCeti.SplitTorus QPainleve.IntegralTorus

namespace QPainleve.ToricQConnection

universe w u

variable {N : Type*} [AddCommGroup N] [Free ℤ N]
variable {ι R : Type*} [Fintype ι] [CommRing R]

/-- A filtered left module over the quantum torus at a fixed affine configuration.
The test rings for the universal conditions live in universe `w`. -/
structure FilteredModule (o : Orientation ℤ N (Fin 2)) (hN : finrank ℤ N = 2)
    (v : ι → N) (d : ι → ℤ) (q : Rˣ) (t : ι → Rˣ) where
  /-- The underlying module on the base. -/
  carrier : ModuleCat.{u} R
  /-- The left action in the chosen trivialization. -/
  action : OrientedTorus o hN q →ₐ[R] Module.End R carrier
  /-- The steps at each label. -/
  step : ι → ℤ → Submodule R carrier
  /-- Each boundary character is the determinant pairing with its ray. -/
  filtration : HasToricFiltration.{w} (fun m ↦ action (of (ofAdd m)))
    (fun (m : Dual ℤ N) i ↦ m (v i))
    (fun i ↦ action (of (ofAdd (o.intersectionForm (v i))))) d q t step

namespace FilteredModule

variable {o : Orientation ℤ N (Fin 2)} {hN : finrank ℤ N = 2}
  {v : ι → N} {d : ι → ℤ} {q : Rˣ} {t : ι → Rˣ}

/-- Filtered intertwiners that are isomorphisms on the ambient modules
and carry each step onto the corresponding step. -/
@[ext]
structure Arrow (X Y : FilteredModule.{w, u} o hN v d q t) where
  /-- Underlying linear equivalence. -/
  equiv : X.carrier ≃ₗ[R] Y.carrier
  /-- Compatibility with the full torus action. -/
  intertwine : ∀ a, Function.Semiconj equiv (X.action a) (Y.action a)
  /-- Both the map and its inverse preserve the filtration. -/
  map_step : ∀ i n, (X.step i n).map equiv.toLinearMap = Y.step i n

variable {X Y : FilteredModule.{w, u} o hN v d q t}

/-- The fibre groupoid, before taking isomorphism classes. -/
instance : Groupoid (FilteredModule.{w, u} o hN v d q t) where
  Hom := Arrow
  id X := ⟨LinearEquiv.refl R X.carrier, fun _ _ ↦ rfl, fun _ _ ↦ Submodule.map_id _⟩
  comp f g := ⟨f.equiv.trans g.equiv, fun a ↦ (g.intertwine a).comp_left (f.intertwine a),
    fun i n ↦ by rw [LinearEquiv.coe_trans, Submodule.map_comp, f.map_step, g.map_step]⟩
  id_comp _ := Arrow.ext rfl
  comp_id _ := Arrow.ext rfl
  assoc _ _ _ := Arrow.ext rfl
  inv f := ⟨f.equiv.symm,
    fun a ↦ (f.intertwine a).inverse_left f.equiv.symm_apply_apply f.equiv.apply_symm_apply,
    fun i n ↦ (Submodule.map_symm_eq_iff f.equiv).mpr (f.map_step i n)⟩
  inv_comp f := Arrow.ext (LinearEquiv.symm_trans_self f.equiv)
  comp_inv f := Arrow.ext (LinearEquiv.self_trans_symm f.equiv)

/-- Equality of arrows can be checked on the ambient modules. -/
@[ext]
theorem hom_ext {f g : X ⟶ Y} (h : ∀ x, f.equiv x = g.equiv x) : f = g :=
  Arrow.ext (LinearEquiv.ext h)

/-- Forget the action and all the steps, retaining the underlying linear maps. -/
def forget : FilteredModule.{w, u} o hN v d q t ⥤ ModuleCat.{u} R where
  obj X := X.carrier
  map f := ModuleCat.ofHom f.equiv.toLinearMap

instance : (forget (o := o) (hN := hN) (v := v) (d := d) (q := q) (t := t)).Faithful where
  map_injective h := hom_ext fun x ↦ DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp h) x

variable {h : ι → ℤ} {s : ι → Rˣ}

/-- Reindex the entire fibre along an orthogonal shift. Specifying the target
centres by equality allows inverse shifts without transporting the carrier. -/
@[expose, implicit_reducible]
def shift (hh : h ⬝ᵥ d = 0) (hs : shiftCenters q h t = s) :
    FilteredModule.{w, u} o hN v d q t ⥤ FilteredModule.{w, u} o hN v d q s where
  obj X := ⟨X.carrier, X.action, shiftSteps h X.step, hs ▸ X.filtration.shift hh⟩
  map f := ⟨f.equiv, f.intertwine, (map_shiftSteps_iff h _ _).mpr f.map_step⟩

/-- Shifting by zero acts by the identity. -/
def shiftZero :
    shift.{w, u} (o := o) (hN := hN) (v := v) (d := d) (by simp) (shiftCenters_zero q t) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun X ↦ (Groupoid.isoEquivHom _ _).symm (show (shift (d := d) (by simp)
      (shiftCenters_zero q t)).obj X ⟶ X from
    ⟨LinearEquiv.refl R X.carrier, fun _ _ ↦ rfl, fun i n ↦ by
      change (shiftSteps 0 X.step i n).map LinearMap.id = X.step i n
      simp⟩)) (by intros; apply hom_ext; intro; rfl)

/-- Successive shifts compose additively, with identity comparison on carriers. -/
def shiftAdd {k l : ι → ℤ} {r : ι → Rˣ}
    (hh : h ⬝ᵥ d = 0) (hs : shiftCenters q h t = s)
    (hk : k ⬝ᵥ d = 0) (hr : shiftCenters q k s = r) (he : k + h = l) :
    shift.{w, u} (o := o) (hN := hN) (v := v) hh hs ⋙ shift hk hr ≅
      shift (h := l) (by rw [← he, add_dotProduct, hk, hh, add_zero])
        (by rw [← he, ← shiftCenters_add, hs, hr]) :=
  NatIso.ofComponents (fun X ↦ (Groupoid.isoEquivHom _ _).symm
    (show (shift hk hr).obj ((shift hh hs).obj X) ⟶
      (shift (o := o) (hN := hN) (v := v) (d := d) (h := l)
        (by rw [← he, add_dotProduct, hk, hh, add_zero])
        (s := r) (by rw [← he, ← shiftCenters_add, hs, hr])).obj X from
    ⟨LinearEquiv.refl R X.carrier, fun _ _ ↦ rfl, fun i n ↦ by
      change (shiftSteps k (shiftSteps h X.step) i n).map LinearMap.id =
        shiftSteps l X.step i n
      rw [shiftSteps_add, he, Submodule.map_id]⟩)) (by intros; apply hom_ext; intro; rfl)

/-- Orthogonal shifts give equivalences of groupoids, with inverse the negative shift. -/
@[expose, implicit_reducible]
def shiftEquivalence (hh : h ⬝ᵥ d = 0) (hs : shiftCenters q h t = s) :
    FilteredModule.{w, u} o hN v d q t ≌ FilteredModule.{w, u} o hN v d q s :=
  have hn : -h ⬝ᵥ d = 0 := by rw [neg_dotProduct, hh, neg_zero]
  have ht : shiftCenters q (-h) s = t := by rw [← hs, shiftCenters_add, neg_add_cancel,
    shiftCenters_zero]
  { functor := shift hh hs
    inverse := shift hn ht
    unitIso := (shiftAdd hh hs hn ht (neg_add_cancel h) ≪≫ shiftZero).symm
    counitIso := shiftAdd hn ht hh hs (add_neg_cancel h) ≪≫ shiftZero
    functor_unitIso_comp := fun _ ↦ by apply hom_ext; intro; rfl }

@[simp] theorem id_equiv_apply (x : X.carrier) : (𝟙 X : X ⟶ X).equiv x = x := (rfl)

@[simp] theorem comp_equiv_apply {Z : FilteredModule.{w, u} o hN v d q t}
    (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.carrier) :
    (f ≫ g).equiv x = g.equiv (f.equiv x) := (rfl)

@[simp] theorem inv_equiv (f : X ⟶ Y) : (CategoryTheory.inv f).equiv = f.equiv.symm := by
  rw [← Groupoid.inv_eq_inv]
  rfl

@[simp] theorem forget_obj (X : FilteredModule.{w, u} o hN v d q t) :
    forget.obj X = X.carrier := (rfl)

@[simp] theorem forget_map (f : X ⟶ Y) :
    forget.map f = eqToHom (forget_obj X) ≫ ModuleCat.ofHom f.equiv.toLinearMap ≫
      eqToHom (forget_obj Y).symm := by
  rfl

@[simp↓] theorem forget_map_apply (f : X ⟶ Y) (x : X.carrier) :
    (eqToHom (forget_obj X).symm ≫ forget.map f ≫ eqToHom (forget_obj Y)) x =
      f.equiv x := by
  rfl

@[simp↓] theorem shiftZero_hom_app_equiv_apply
    (x : X.carrier) :
    (shiftZero.hom.app X).equiv x = x := (rfl)

@[simp↓] theorem shiftZero_inv_app_equiv_apply
    (x : X.carrier) :
    (shiftZero.inv.app X).equiv x = x := (rfl)

section

variable (hh : h ⬝ᵥ d = 0) (hs : shiftCenters q h t = s)
    {Y : FilteredModule.{w, u} o hN v d q s}

@[simp] theorem shift_obj_action (X : FilteredModule.{w, u} o hN v d q t) :
    ((shift hh hs).obj X).action = X.action := (rfl)

@[simp] theorem shift_obj_step (X : FilteredModule.{w, u} o hN v d q t) (i : ι) (n : ℤ) :
    ((shift hh hs).obj X).step i n = X.step i (n + h i) :=
  shiftSteps_apply h X.step i n

@[simp] theorem shift_map_equiv {Z : FilteredModule.{w, u} o hN v d q t} (f : X ⟶ Z) :
    ((shift hh hs).map f).equiv = f.equiv := (rfl)

@[simp] theorem shiftEquivalence_functor :
    (shiftEquivalence.{w, u} (o := o) (hN := hN) (v := v) hh hs).functor = shift hh hs :=
  (rfl)

@[simp] theorem shiftEquivalence_inverse :
    (shiftEquivalence.{w, u} (o := o) (hN := hN) (v := v) hh hs).inverse =
      shift (h := -h) (by rw [neg_dotProduct, hh, neg_zero])
        (by rw [← hs, shiftCenters_add, neg_add_cancel, shiftCenters_zero]) :=
  (rfl)

-- Rewriting the functor alone changes the type of the steps, which depends on the carrier.
@[simp↓] theorem shiftEquivalence_functor_obj_step
    (X : FilteredModule.{w, u} o hN v d q t) (i : ι) (n : ℤ) :
    ((shiftEquivalence hh hs).functor.obj X).step i n = X.step i (n + h i) :=
  shift_obj_step hh hs X i n

@[simp↓] theorem shiftEquivalence_inverse_obj_step
    (Y : FilteredModule.{w, u} o hN v d q s) (i : ι) (n : ℤ) :
    ((shiftEquivalence hh hs).inverse.obj Y).step i n = Y.step i (n - h i) := by
  rw [sub_eq_add_neg]
  exact shiftSteps_apply (-h) Y.step i n

@[simp↓] theorem shiftEquivalence_functor_obj_action (X : FilteredModule.{w, u} o hN v d q t) :
    ((shiftEquivalence hh hs).functor.obj X).action = X.action := (rfl)

@[simp↓] theorem shiftEquivalence_functor_map_equiv
    {Z : FilteredModule.{w, u} o hN v d q t} (f : X ⟶ Z) :
    ((shiftEquivalence hh hs).functor.map f).equiv = f.equiv := (rfl)

@[simp↓] theorem shiftEquivalence_inverse_obj_action (Y : FilteredModule.{w, u} o hN v d q s) :
    ((shiftEquivalence hh hs).inverse.obj Y).action = Y.action := (rfl)

@[simp↓] theorem shiftEquivalence_inverse_map_equiv
    {Z : FilteredModule.{w, u} o hN v d q s} (f : Y ⟶ Z) :
    ((shiftEquivalence hh hs).inverse.map f).equiv = f.equiv := (rfl)

@[simp↓] theorem shiftEquivalence_unitIso_hom_app_equiv_apply
    (x : X.carrier) :
    ((shiftEquivalence hh hs).unitIso.hom.app X).equiv x = x := (rfl)

@[simp↓] theorem shiftEquivalence_unitIso_inv_app_equiv_apply
    (x : X.carrier) :
    ((shiftEquivalence hh hs).unitIso.inv.app X).equiv x = x := (rfl)

@[simp↓] theorem shiftEquivalence_counitIso_hom_app_equiv_apply
    (x : Y.carrier) :
    ((shiftEquivalence hh hs).counitIso.hom.app Y).equiv x = x := (rfl)

@[simp↓] theorem shiftEquivalence_counitIso_inv_app_equiv_apply
    (x : Y.carrier) :
    ((shiftEquivalence hh hs).counitIso.inv.app Y).equiv x = x := (rfl)

variable {k l : ι → ℤ} {r : ι → Rˣ}
    (hk : k ⬝ᵥ d = 0) (hr : shiftCenters q k s = r) (he : k + h = l)

@[simp↓] theorem shiftAdd_hom_app_equiv_apply
    (x : X.carrier) :
    ((shiftAdd hh hs hk hr he).hom.app X).equiv x = x := (rfl)

@[simp↓] theorem shiftAdd_inv_app_equiv_apply
    (x : X.carrier) :
    ((shiftAdd hh hs hk hr he).inv.app X).equiv x = x := (rfl)

end

end FilteredModule

end QPainleve.ToricQConnection
