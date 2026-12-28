/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Algebra.Tower
public import TauCeti.Algebra.Algebra.Hom
public import QPainleve.ToricQConnection.Moduli.BaseChange.Parameters
import QPainleve.Algebra.MonoidAlgebra.Twisted.Intertwiner
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# Comparing repeated scalar extension with direct extension
-/

public noncomputable section

open Module TauCeti TensorProduct TensorProduct.AlgebraTensorModule CategoryTheory

universe w u

namespace QPainleve.ToricQConnection.FilteredModule

variable {N : Type*} [AddCommGroup N] [Free ℤ N]
    {ι R : Type*} [Fintype ι] [CommRing R]
    {o : Orientation ℤ N (Fin 2)} {hN : finrank ℤ N = 2}
    {v : ι → N} {d : ι → ℤ} {q : Rˣ} {t : ι → Rˣ}
    {S : Type w} [CommRing S] [Algebra R S]

variable {p : Sˣ} {s : ι → Sˣ}
    (hp : Units.map (algebraMap R S : R →* S) q = p)
    (hs : Units.map (algebraMap R S : R →* S) ∘ t = s)
    {T : Type w} [CommRing T] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    {r : Tˣ} {b : ι → Tˣ}
    (hr : Units.map (algebraMap S T : S →* T) p = r)
    (hb : Units.map (algebraMap S T : S →* T) ∘ s = b)

local notation "F" => baseChangeTo hp hs
local notation "G" => baseChangeTo hr hb
local notation "H" => baseChangeTo
  (Eq.trans (Eq.symm (AlgHom.units_map_units_map_algebraMap (IsScalarTower.toAlgHom R S T) q))
    (Eq.trans (congrArg (Units.map (algebraMap S T : S →* T)) hp) hr))
  (funext fun i ↦ Eq.trans
    (Eq.symm (AlgHom.units_map_units_map_algebraMap (IsScalarTower.toAlgHom R S T) (t i)))
    (Eq.trans (congrArg (Units.map (algebraMap S T : S →* T)) (congrFun hs i)) (congrFun hb i)))

/-- The tensor tower equivalence intertwines the full torus actions and
carries each twice-extended step onto the corresponding direct extension. -/
def baseChangeComp :
    baseChangeTo.{w, u} (o := o) (hN := hN) (v := v) (d := d) hp hs ⋙ G ≅ H :=
  NatIso.ofComponents (fun X ↦ (Groupoid.isoEquivHom _ _).symm
    (show (G).obj ((F).obj X) ⟶ (H).obj X from
      ⟨cancelBaseChange R S T T X.carrier, by
        apply (TwistedMonoidAlgebra.semiconj_iff_of _ _
          (cancelBaseChange R S T T X.carrier).toLinearMap).mpr
        intro m
        rw [baseChangeTo_action_of, baseChangeTo_action_of, baseChangeTo_action_of,
          LinearMap.baseChange_baseChange]
        intro z
        simp,
        fun i n ↦ Submodule.map_cancelBaseChange_baseChange_baseChange
          (K := S) (X.step i n) T⟩))
    (by
      intro X Y f
      apply hom_ext
      intro z
      change cancelBaseChange R S T T Y.carrier
        ((f.equiv.toLinearMap.baseChange S).baseChange T z) =
          f.equiv.toLinearMap.baseChange T (cancelBaseChange R S T T X.carrier z)
      rw [LinearMap.baseChange_baseChange]
      simp)

variable (X : FilteredModule.{w, u} o hN v d q t)

@[simp↓] theorem baseChangeComp_hom_app_equiv_apply (z : T ⊗[S] (S ⊗[R] X.carrier)) :
    ((baseChangeComp hp hs hr hb).hom.app X).equiv z = cancelBaseChange R S T T X.carrier z :=
  (rfl)

@[simp↓] theorem baseChangeComp_inv_app_equiv_apply (z : T ⊗[R] X.carrier) :
    ((baseChangeComp hp hs hr hb).inv.app X).equiv z =
      (cancelBaseChange R S T T X.carrier).symm z := (rfl)

end QPainleve.ToricQConnection.FilteredModule
