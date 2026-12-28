/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Oriented.Square
public import QPainleve.AlgebraicGeometry.Modules.Twist.Comparison.BaseChange
import TauCeti.Algebra.Group.Units.Basic

/-!
# Square-root comparison on the dual lattice over a scheme

Rescale whole summands. The algebra comparison is compatible with
arbitrary base maps and simultaneous transport of the weights.
-/

public noncomputable section

open CategoryTheory MonoidalCategory Multiplicative TauCeti Module
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace QPainleve.IntegralTorus

universe u

variable {N : Type} [AddCommGroup N] [Module.Free ℤ N] (o : Orientation ℤ N (Fin 2))
    (h : finrank ℤ N = 2) [DecidableEq (Dual ℤ N)]
    {X Y : Scheme.{u}}
    (F : Discrete (Dual ℤ N) ⥤ Y.Modules) [F.LaxMonoidal]
    (q u : Γ(Y, ⊤)ˣ) (hu : q = u ^ 2)

local notation "a" => orientedFactor o h q
local notation "b" => QuantumTorus.factorSet u (dualSkew o h)

/-- The integral algebra on any family of weights is identified with the
twist by the negative determinant once a square root has been given. -/
def orientedSquareIso : twistedTotal F a ≅ twistedTotal F b :=
  twistedTotalIsoOfCoboundary F a b (fun m ↦ u ^ (-parity m.toAdd))
    (oriented_square_coboundary o h q u hu)

local notation "e" => orientedSquareIso o h F q u hu

/-- The oriented comparison is the coboundary map for the inverse parity power. -/
theorem orientedSquareIso_eq :
    e = twistedTotalIsoOfCoboundary F a b (fun m ↦ u ^ (-parity m.toAdd))
      (oriented_square_coboundary o h q u hu) := by rfl

/-- The comparison scales the weight space by the inverse parity power. -/
@[reassoc (attr := simp)] theorem ι_orientedSquareIso_hom (m : Dual ℤ N) :
    ιTwistedTotal F a m ≫ (e).hom.hom =
      (F.obj ⟨m⟩).globalSectionsSmul ↑(u ^ (-parity m)) ≫ ιTwistedTotal F b m :=
  ιTwistedTotal_isoOfCoboundary_hom F a b (fun n ↦ u ^ (-parity n.toAdd))
    (oriented_square_coboundary o h q u hu) m

/-- The inverse scales the same weight by the positive parity power. -/
@[reassoc (attr := simp)] theorem ι_orientedSquareIso_inv (m : Dual ℤ N) :
    ιTwistedTotal F b m ≫ (e).inv.hom =
      (F.obj ⟨m⟩).globalSectionsSmul ↑(u ^ parity m) ≫ ιTwistedTotal F a m := by
  unfold orientedSquareIso
  rw [ιTwistedTotal_isoOfCoboundary_inv, toAdd_ofAdd, zpow_neg, inv_inv]

variable {f : X ⟶ Y} {K : Discrete (Dual ℤ N) ⥤ X.Modules} [K.LaxMonoidal]
    (r v : Γ(X, ⊤)ˣ) (hv : r = v ^ 2) (hf : f.appTop ↑u = ↑v)
    (τ : K ⟶ F ⋙ pullback f) [NatTrans.IsMonoidal τ]

local notation "a'" => orientedFactor o h r
local notation "b'" => QuantumTorus.factorSet v (dualSkew o h)

/-- Pulling back the square root suffices to compare the two integral twists. -/
@[reassoc] theorem orientedSquareIso_baseChange :
    twistedTotalBaseChange a a' (f := f) (fun i j ↦ by
      rw [orientedFactor_apply, orientedFactor_apply]
      exact Units.map_val_zpow (show f.appTop ↑q = ↑r by
        simpa [hu, hv] using Units.map_val_zpow hf 2) _) τ ≫ (pullback f).mapMon.map (e).hom =
      (orientedSquareIso o h K r v hv).hom ≫
        twistedTotalBaseChange b b' (f := f) (fun i j ↦ by
          rw [QuantumTorus.factorSet_apply, QuantumTorus.factorSet_apply]
          exact Units.map_val_zpow hf _) τ := by
  unfold orientedSquareIso
  apply twistedTotalIsoOfCoboundary_baseChange
  intro i
  exact Units.map_val_zpow hf _

end QPainleve.IntegralTorus
