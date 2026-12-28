/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.CoordinateChange
public import QPainleve.AlgebraicGeometry.Modules.Twist.Comparison.Basic

/-!
# Integral quantum multiplication on a family of sheaves

Use the rank-two lattice in positive coordinates. Only the lattice has
coordinates. The homogeneous sheaves do not require chosen frames, even
for the comparison with the square-root normalization.
-/

public noncomputable section

open CategoryTheory MonoidalCategory Multiplicative TauCeti AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace QPainleve.IntegralTorus

variable {X Y : Scheme.{u}} (q : Γ(Y, ⊤)ˣ)
    (F : Discrete (ℤ × ℤ) ⥤ Y.Modules)

section Lax

variable [F.LaxMonoidal]

variable (f : X ⟶ Y) (r : Γ(X, ⊤)ˣ) (hr : f.appTop q = (r : Γ(X, ⊤)))

/-- Pullback carries the integral twist to the twist for the image of q. -/
def pullbackIso :
    (pullback f).mapMon.obj (twistedTotal F (factor q)) ≅
      twistedTotal (F ⋙ pullback f) (factor r) :=
  pullbackTwistedTotalIso F (factor q) f (factor r) (map_factor q hr)

@[simp] theorem map_ι_pullbackIso_hom (m : ℤ × ℤ) :
    (pullback f).map (ιTwistedTotal F (factor q) m) ≫ (pullbackIso q F f r hr).hom.hom =
      ιTwistedTotal (F ⋙ pullback f) (factor r) m :=
  map_ιTwistedTotal_pullbackTwistedTotalIso_hom F (factor q) f (factor r) (map_factor q hr) m

-- Here `reassoc` leaves the left side left-associated, duplicating the base simp rule.
@[simp] theorem map_ι_pullbackIso_hom_assoc (m : ℤ × ℤ) {Z : X.Modules}
    (g : (twistedTotal (F ⋙ pullback f) (factor r)).X ⟶ Z) :
    (pullback f).map (ιTwistedTotal F (factor q) m) ≫ (pullbackIso q F f r hr).hom.hom ≫ g =
      ιTwistedTotal (F ⋙ pullback f) (factor r) m ≫ g := by
  erw [← Category.assoc, map_ι_pullbackIso_hom]

@[reassoc (attr := simp)] theorem ι_pullbackIso_inv (m : ℤ × ℤ) :
    ιTwistedTotal (F ⋙ pullback f) (factor r) m ≫
      (pullbackIso q F f r hr).inv.hom = (pullback f).map (ιTwistedTotal F (factor q) m) :=
  ιTwistedTotal_pullbackTwistedTotalIso_inv F (factor q) f (factor r) (map_factor q hr) m

/-- Identify the integral algebra with the skew twist by the chosen square root. -/
def squareIso (u : Γ(Y, ⊤)ˣ) (hu : q = u ^ 2) :
    twistedTotal F (factor q) ≅ twistedTotal F (QuantumTorus.factorSet u skew) :=
  twistedTotalIsoOfCoboundary F _ _ (fun m ↦ u ^ (-ε m.toAdd)) (square_coboundary q u hu)

/-- The square-root comparison rescales the whole summand by the parity correction. -/
@[reassoc (attr := simp)] theorem ι_squareIso_hom (u : Γ(Y, ⊤)ˣ) (hu : q = u ^ 2)
    (m : ℤ × ℤ) :
    ιTwistedTotal F (factor q) m ≫ (squareIso q F u hu).hom.hom =
      (F.obj (Discrete.mk m)).globalSectionsSmul ↑(u ^ (-ε m)) ≫
        ιTwistedTotal F (QuantumTorus.factorSet u skew) m :=
  ιTwistedTotal_isoOfCoboundary_hom F _ _ (fun n ↦ u ^ (-ε n.toAdd))
    (square_coboundary q u hu) m

@[reassoc (attr := simp)] theorem ι_squareIso_inv (u : Γ(Y, ⊤)ˣ) (hu : q = u ^ 2)
    (m : ℤ × ℤ) :
    ιTwistedTotal F (QuantumTorus.factorSet u skew) m ≫ (squareIso q F u hu).inv.hom =
      (F.obj (Discrete.mk m)).globalSectionsSmul ↑(u ^ ε m) ≫
        ιTwistedTotal F (factor q) m := by
  unfold squareIso
  rw [ιTwistedTotal_isoOfCoboundary_inv, toAdd_ofAdd, zpow_neg, inv_inv]

variable {G : Discrete (ℤ × ℤ) ⥤ Y.Modules} [G.LaxMonoidal]
    (τ : F ⟶ G) [NatTrans.IsMonoidal τ]

/-- Pullback of the integral twist commutes with a map of families. -/
@[reassoc] theorem pullbackIso_naturality :
    twistedTotalMap (factor r) (Functor.whiskerRight τ (pullback f)) ≫
        (pullbackIso q G f r hr).inv =
      (pullbackIso q F f r hr).inv ≫ (pullback f).mapMon.map (twistedTotalMap (factor q) τ) :=
  pullbackTwistedTotalIso_naturality (factor q) f (factor r) (map_factor q hr) τ

/-- The comparison with the skew twist is natural in the homogeneous family. -/
@[reassoc] theorem squareIso_naturality (u : Γ(Y, ⊤)ˣ) (hu : q = u ^ 2) :
    twistedTotalMap (factor q) τ ≫ (squareIso q G u hu).hom =
      (squareIso q F u hu).hom ≫ twistedTotalMap (QuantumTorus.factorSet u skew) τ :=
  twistedTotalIsoOfCoboundary_naturality F _ _ (fun n ↦ u ^ (-ε n.toAdd))
    (square_coboundary q u hu) τ

end Lax

/-- The integral commutation rule holds before any local frame is chosen. -/
theorem ι_mul_comm [F.LaxBraided] (m n : ℤ × ℤ) :
    (ιTwistedTotal F (factor q) m ⊗ₘ ιTwistedTotal F (factor q) n) ≫
        MonObj.mul (X := (twistedTotal F (factor q)).X) =
      (β_ _ _).hom ≫ (ιTwistedTotal F (factor q) n ⊗ₘ ιTwistedTotal F (factor q) m) ≫
        MonObj.mul (X := (twistedTotal F (factor q)).X) ≫
          (twistedTotal F (factor q)).X.globalSectionsSmul ↑(q ^ skew m n) := by
  apply ιTwistedTotal_mul_comm
  rw [factor_apply, factor_apply, toAdd_ofAdd, toAdd_ofAdd, twist_comm m n, zpow_add]

end QPainleve.IntegralTorus
