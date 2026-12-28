/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Twist.Oriented.Square
import TauCeti.Algebra.Group.Units.Basic

/-!
# Changing a square root on the character lattice

Two square roots can differ by any section of μ₂. This applies even to
nonreduced bases. The transition rescales each weight by the parity power
of the ratio.
-/

public noncomputable section

open CategoryTheory Multiplicative TauCeti Module
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace QPainleve.IntegralTorus

universe u

variable {N : Type} [AddCommGroup N] [Module.Free ℤ N] (o : Orientation ℤ N (Fin 2))
    (h : finrank ℤ N = 2) [DecidableEq (Dual ℤ N)]
    {X : Scheme.{u}} (F : Discrete (Dual ℤ N) ⥤ X.Modules) [F.LaxMonoidal]
    {u v w : Γ(X, ⊤)ˣ} (huv : u ^ 2 = v ^ 2) (hvw : v ^ 2 = w ^ 2)

local notation "b " z:arg => QuantumTorus.factorSet z (dualSkew o h)

/-- Change of square root, through the common integral algebra. -/
def changeRoot : twistedTotal F (b u) ≅ twistedTotal F (b v) :=
  (orientedSquareIso o h F _ u rfl).symm ≪≫ orientedSquareIso o h F _ v huv

/-- Compatibility with the identification with the integral algebra
for any presentation of the common square. -/
@[simp] theorem orientedSquareIso_changeRoot (q : Γ(X, ⊤)ˣ) (hu : q = u ^ 2) :
    orientedSquareIso o h F q u hu ≪≫ changeRoot o h F huv =
      orientedSquareIso o h F q v (hu.trans huv) := by
  subst q
  simp [changeRoot]

@[simp] theorem changeRoot_refl (u : Γ(X, ⊤)ˣ) :
    changeRoot o h F (show u ^ 2 = u ^ 2 from rfl) = Iso.refl _ := by
  simp [changeRoot]

@[simp] theorem changeRoot_trans :
    changeRoot o h F huv ≪≫ changeRoot o h F hvw = changeRoot o h F (huv.trans hvw) := by
  apply Iso.ext
  apply (cancel_epi (orientedSquareIso o h F _ u rfl).hom).mp
  have H := fun {x y : Γ(X, ⊤)ˣ} (e : x ^ 2 = y ^ 2) (q : Γ(X, ⊤)ˣ) (hx : q = x ^ 2) ↦
    congrArg Iso.hom (orientedSquareIso_changeRoot o h F e q hx)
  simp only [Iso.trans_hom] at H
  erw [Iso.trans_hom, ← Category.assoc, H huv _ rfl, H hvw _ huv, H (huv.trans hvw) _ rfl]

@[simp] theorem changeRoot_symm :
    (changeRoot o h F huv).symm = changeRoot o h F huv.symm := by
  apply Iso.ext
  apply Iso.inv_ext (f := changeRoot o h F huv)
  have he := changeRoot_trans o h F huv huv.symm
  rw [changeRoot_refl] at he
  exact congrArg Iso.hom he

/-- The transition fixes the even weights and scales all other summands
by the ratio of the two square roots. -/
@[reassoc (attr := simp)] theorem ι_changeRoot_hom (m : Dual ℤ N) :
    ιTwistedTotal F (b u) m ≫ (changeRoot o h F huv).hom.hom =
      (F.obj ⟨m⟩).globalSectionsSmul ↑((u / v) ^ parity m) ≫ ιTwistedTotal F (b v) m := by
  erw [changeRoot, Iso.trans_hom, Mon.comp_hom, Iso.symm_hom, ι_orientedSquareIso_inv_assoc,
    ι_orientedSquareIso_hom, ← Category.assoc, ← globalSectionsSmul_mul, ← Units.val_mul,
    div_zpow, div_eq_mul_inv, zpow_neg, mul_comm]

@[reassoc (attr := simp)] theorem ι_changeRoot_inv (m : Dual ℤ N) :
    ιTwistedTotal F (b v) m ≫ (changeRoot o h F huv).inv.hom =
      (F.obj ⟨m⟩).globalSectionsSmul ↑((v / u) ^ parity m) ≫ ιTwistedTotal F (b u) m := by
  erw [← Iso.symm_hom, changeRoot_symm, ι_changeRoot_hom]

section BaseChange

variable {Y : Scheme.{u}} {f : Y ⟶ X}
    {K : Discrete (Dual ℤ N) ⥤ Y.Modules} [K.LaxMonoidal]
    {u' v' : Γ(Y, ⊤)ˣ} (hu : f.appTop ↑u = ↑u') (hv : f.appTop ↑v = ↑v')
    (τ : K ⟶ F ⋙ pullback f) [NatTrans.IsMonoidal τ]

/-- Changing roots commutes with the transition of the alternating algebras,
including when the base map is nonflat. -/
@[reassoc] theorem changeRoot_baseChange (huv' : u' ^ 2 = v' ^ 2) :
    twistedTotalBaseChange (b u) (b u') (f := f) (fun i j ↦ by
      rw [QuantumTorus.factorSet_apply, QuantumTorus.factorSet_apply]
      exact Units.map_val_zpow hu _) τ ≫ (pullback f).mapMon.map (changeRoot o h F huv).hom =
      (changeRoot o h K huv').hom ≫
        twistedTotalBaseChange (b v) (b v') (f := f) (fun i j ↦ by
          rw [QuantumTorus.factorSet_apply, QuantumTorus.factorSet_apply]
          exact Units.map_val_zpow hv _) τ := by
  apply (cancel_epi (orientedSquareIso o h K _ u' rfl).hom).mp
  have H := congrArg Iso.hom (orientedSquareIso_changeRoot o h F huv _ rfl)
  have H' := congrArg Iso.hom (orientedSquareIso_changeRoot o h K huv' _ rfl)
  rw [Iso.trans_hom] at H H'
  erw [← Category.assoc, ← Category.assoc, H',
    ← orientedSquareIso_baseChange o h F _ u rfl _ u' rfl hu τ,
    Category.assoc, ← Functor.map_comp, H]
  exact orientedSquareIso_baseChange o h F _ v huv _ v' huv' hv τ

end BaseChange

end QPainleve.IntegralTorus
