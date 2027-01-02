/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.RayModule.Linear
import QPainleve.Algebra.QuantumTorus.Ray.Diagonal.Restriction
import QPainleve.Algebra.Module.Filtration.Diagonal.Translates
import TauCeti.Algebra.Group.Action.Pow
import TauCeti.LinearAlgebra.Submodule.EqOn

/-! # Restriction and extension of morphisms on a single cut -/

public noncomputable section

open scoped Pointwise
open CategoryTheory Module Submodule TauCeti Function
open Multiplicative TwistedMonoidAlgebra LinearMap.GeneralLinearGroup

namespace QPainleve.IntegralTorus.RayModule

universe u w

variable {ι L : Type*} [AddCommGroup L] [Free ℤ L] {R : Type u} [CommRing R]
    {o : Orientation ℤ L (Fin 2)} {h : finrank ℤ L = 2} {q : Rˣ} {v : ι → L}
    (X Y : RayModule.{u, w} o h q v)

local notation "H(" Z "," t ")" => intersectionStep (step Z) t

/-- Restrict a filtered map to simultaneous sections at any cut. -/
def restrictHom (c : ι → ℤ) : (X ⟶ Y) →ₗ[R] H(X,c) →ₗ[R] H(Y,c) where
  toFun f := f.linear.restrict (by
    intro x hx
    exact (mem_intersectionStep _).mpr fun i ↦
      f.mapsTo i (c i) (intersectionStep_le X.step i hx))
  map_add' f g := LinearMap.ext fun x ↦ Subtype.ext <| by
    change (f + g).linear x.val = f.linear x.val + g.linear x.val
    rw [add_linear, LinearMap.add_apply]
  map_smul' r f := LinearMap.ext fun x ↦ Subtype.ext <| by
    change (r • f).linear x.val = r • f.linear x.val
    rw [smul_linear, LinearMap.smul_apply]

variable {X Y} {Z : RayModule.{u, w} o h q v} (c : ι → ℤ)

@[simp] theorem coe_restrictHom_apply (f : X ⟶ Y) (x : H(X,c)) :
    (restrictHom X Y c f x).val = f.linear x.val := by rfl

@[simp] theorem restrictHom_id :
    restrictHom X X c (𝟙 X) = LinearMap.id := by
  ext x
  simp

@[simp] theorem restrictHom_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    restrictHom X Z c (f ≫ g) = (restrictHom Y Z c g).comp (restrictHom X Y c f) := by
  ext x
  simp

theorem restrictHom_eq_iff (f : X ⟶ Y) (g : H(X,c) →ₗ[R] H(Y,c)) :
    restrictHom X Y c f = g ↔ ∀ x : H(X,c), f.linear x.val = (g x).val := by
  simp only [LinearMap.ext_iff, Subtype.ext_iff, coe_restrictHom_apply]

/-- Restriction to a cut whose translates under a transverse shift span the
source is injective on morphisms. No distinctness, primitivity, or
complementary coordinate is needed. -/
theorem restrictHom_injective (X Y : RayModule.{u, w} o h q v) [Finite ι]
    {c d : ι → ℤ} {x : Dual ℤ L} (hb : ∀ i, x (v i) ≠ 0)
    (hs : Surjective (filtrationDiagonal X.step d)) (hd : c ⊔ (c + x ∘ v) ≤ d) :
    Injective (restrictHom X Y c) := by
  intro f g hfg
  let u := (TwistedMonoidAlgebra.isUnit_of (α := orientedFactor o h q) (ofAdd x)).unit
  let T := generalLinearEquiv R X.carrier (Units.map X.action.toMonoidHom u)
  let G := generalLinearEquiv R Y.carrier (Units.map Y.action.toMonoidHom u)
  have hT : ∀ i n, (X.step i n).map T.toLinearMap = X.step i (n + x (v i)) :=
    fun i ↦ (isRayEquivariant_def _ _ _).mp (X.equivariant i) x
  have hgen : ⨆ j : ℤ, T ^ j • H(X,c) = ⊤ :=
    iSup_zpow_smul_intersectionStep_eq_top_of_surjective X.antitone hT hb hd hs X.exhaustive
  refine hom_ext (Submodule.hom_ext_of_iSup_eq_top hgen ?_)
  rintro j _ ⟨y, hy, rfl⟩
  have hf : f.linear ((T ^ j) y) = (G ^ j) (f.linear y) :=
    TauCeti.apply_zpow_smul (a := T) (b := G) (f := f.linear) (f.intertwine _) j y
  have hg : g.linear ((T ^ j) y) = (G ^ j) (g.linear y) :=
    TauCeti.apply_zpow_smul (a := T) (b := G) (f := g.linear) (g.intertwine _) j y
  change f.linear ((T ^ j) y) = g.linear ((T ^ j) y)
  rw [hf, hg, (restrictHom_eq_iff c f (restrictHom X Y c g)).mp hfg ⟨y, hy⟩,
    coe_restrictHom_apply]

variable (X Y) [Finite ι] {c d e : ι → ℤ} {u₀ : L} {m : Dual ℤ L} (hm : m u₀ = 1)
    (hv : Injective v) (hu : ∀ i, IsPrimitive (v i))
local notation "p(" Z ")" => rayOperatorEquiv o h q hm (action Z)
local notation "β" => o.intersectionForm u₀
local notation "a" => m ∘ v
local notation "b" => β ∘ v

include hv hu in
/-- Two partial commutation tests on the same pair of cuts characterize
the restrictions of morphisms. Only the source must have a sufficiently
large cut. No stability or hypothesis on the order of `q` is needed. -/
theorem existsUnique_restrictHom_eq_iff (hb : ∀ i, β (v i) ≠ 0)
    (hs : Surjective (filtrationDiagonal X.step d))
    (hc : c ≤ e) (hx : c ≤ e + a) (hd : e ⊔ (e + b) ≤ d)
    (f : H(X,c) →ₗ[R] H(Y,c)) :
    (∃! g : X ⟶ Y, restrictHom X Y c g = f) ↔
      (∀ x y : H(X,c), p(X).X • x.val = y.val → (f y).val = p(Y).X • (f x).val) ∧
        ∀ x y : H(X,c), p(X).F • x.val = y.val → (f y).val = p(Y).F • (f x).val := by
  have H := existsUnique_intertwiner_of_intersectionStep_iff
    X.antitone X.exhaustive X.equivariant hs hm Y.action hb hc hx hd ((H(Y,c)).subtype.comp f)
  have filtered (g : X.carrier →ₗ[R] Y.carrier)
      (hg : ∀ x : H(X,c), g x.val = (f x).val)
      (h : ∀ z, Semiconj g (X.action z) (Y.action z)) :
      ∀ i n, Set.MapsTo g (X.step i (c i + n)) (Y.step i (c i + n)) := by
    have Hf : Set.MapsTo g H(X,c) H(Y,c) := by
      intro x hx
      rw [show g x = (f ⟨x, hx⟩).val from hg ⟨x, hx⟩]
      exact (f ⟨x, hx⟩).prop
    have hl := (sup_le_sup hc (add_le_add_left hc b)).trans hd
    exact (mapsTo_intersectionStep_iff_of_surjective X.antitone X.exhaustive
      X.equivariant hs hv hu Y.antitone Y.equivariant hb hl h c).mp Hf
  refine (Equiv.existsUnique_subtype_congr ?_).trans H
  exact {
    toFun g := ⟨g.val.linear, (restrictHom_eq_iff c g.val f).mp g.prop, g.val.intertwine⟩
    invFun g := ⟨(X.homEquiv Y c).symm ⟨g.val, g.prop.2, filtered g.val g.prop.1 g.prop.2⟩,
      (restrictHom_eq_iff c _ f).mpr (by rw [homEquiv_symm_apply]; exact g.prop.1)⟩
    left_inv g := Subtype.ext (hom_ext (homEquiv_symm_apply _ _))
    right_inv g := Subtype.ext (homEquiv_symm_apply _ _)
  }

end QPainleve.IntegralTorus.RayModule
