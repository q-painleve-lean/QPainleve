/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Twist.Oriented.Basic
public import QPainleve.AlgebraicGeometry.LineBundle.Weight.Pullback.Morphism
public import QPainleve.AlgebraicGeometry.Modules.Twist.Sections
import TauCeti.Algebra.Group.Units.Basic

/-!
# Integral quantum algebras along maps of torsors

The period can be any global unit. An arrow comprises a change of base
and a map to the pulled-back torsor. An evaluation can be recovered
from the normalized section of the twisted algebra.
-/

public noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Multiplicative
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules Module

namespace QPainleve.IntegralTorus

universe u

variable {S : Scheme.{u}} {J : GrothendieckTopology Scheme.{u}}
    {G : Sheaf (J.over S) GrpCat.{u + 1}} {N : Type} [AddCommGroup N] [Module.Free ℤ N]
    (o : Orientation ℤ N (Fin 2)) (hN : finrank ℤ N = 2)
    (χ : WeightEvaluation G (Multiplicative (Dual ℤ N)))
    (hJ : J ≤ Scheme.fpqcTopology) (hZ : Scheme.zariskiTopology ≤ J)
    {U V : Over S} {P : Sheaf.Torsor (G.over U)} {Q : Sheaf.Torsor (G.over V)}
    (a : V ⟶ U) (t : Q ⟶ (Sheaf.Torsor.overMapPullback a).obj P)
    {q : Γ(U.left, ⊤)ˣ} {r : Γ(V.left, ⊤)ˣ} (hq : a.left.appTop ↑q = ↑r)

attribute [local instance] dualDecidableEq
local notation "L" => Functor.onAdditiveWeights (χ.weights hJ hZ P)
local notation "K" => Functor.onAdditiveWeights (χ.weights hJ hZ Q)
local notation "α" => orientedFactor o hN q
local notation "δ" => orientedFactor o hN r
local notation "τ" => Iso.hom (χ.weightsMap hJ hZ a t)
local notation "F" => pullback a.left

/-- Comparison from the integral algebra on the new torsor to the pulled-back algebra. -/
def comparison : twistedTotal K δ ⟶ (F).mapMon.obj (twistedTotal L α) :=
  twistedTotalBaseChange α δ (f := a.left)
    (fun i j ↦ by
      rw [orientedFactor_apply, orientedFactor_apply]
      exact Units.map_val_zpow hq _) (Functor.onAdditiveWeightsIso (χ.weightsMap hJ hZ a t)).hom

local notation "c" => comparison o hN χ hJ hZ a t hq

/-- Description using any proof of compatibility of the integral factors. -/
theorem comparison_eq (e : ∀ i j, a.left.appTop (α i j) = (δ i j : Γ(V.left, ⊤))) :
    c = twistedTotalBaseChange α δ (f := a.left) e
      (Functor.onAdditiveWeightsIso (χ.weightsMap hJ hZ a t)).hom := by rfl

instance : IsIso c := by
  unfold comparison
  infer_instance

/-- A homogeneous summand is carried to the corresponding pulled-back summand. -/
@[reassoc (attr := simp)] theorem ι_comparison (m : Dual ℤ N) :
    ιTwistedTotal K δ m ≫ (c).hom =
      (τ).app ⟨ofAdd m⟩ ≫ (F).map (ιTwistedTotal L α m) := by
  unfold comparison
  erw [ιTwistedTotal_baseChange]
  exact congrArg (· ≫ _) (Functor.onAdditiveWeightsIso_hom_app _ _)

/-- The inverse comparison acts by inverse weight transport. -/
@[reassoc (attr := simp)] theorem map_ι_comparison_inv (m : Dual ℤ N) :
    (F).map (ιTwistedTotal L α m) ≫ (inv c).hom =
      (χ.weightsMap hJ hZ a t).inv.app ⟨ofAdd m⟩ ≫ ιTwistedTotal K δ m := by
  unfold comparison
  erw [map_ιTwistedTotal_baseChange_inv]
  let e := Functor.onAdditiveWeightsIso (χ.weightsMap hJ hZ a t)
  exact congrArg (· ≫ ιTwistedTotal K δ m)
    ((IsIso.inv_eq_of_hom_inv_id (e.hom_inv_id_app ⟨m⟩)).trans
      (Functor.onAdditiveWeightsIso_inv_app _ _))

local notation "P₀" => Sheaf.Torsor.restrict (J.over U.left) U.iteratedSliceBackward P
local notation "Q₀" => Sheaf.Torsor.restrict (J.over V.left) V.iteratedSliceBackward Q

/-- The comparison carries one normalized section to the other exactly
when the evaluations correspond. -/
theorem normalized_comparison_iff (m : Dual ℤ N)
    (p : (χ.overScheme U).weightLine hJ hZ (ofAdd m) P₀ ≅ 𝟙_ U.left.Modules)
    (s : (χ.overScheme V).weightLine hJ hZ (ofAdd m) Q₀ ≅ 𝟙_ V.left.Modules) :
    normalized o hN (χ.overScheme V) hJ hZ r Q₀ m s ≫ (c).hom =
      Functor.LaxMonoidal.ε F ≫ (F).map (normalized o hN (χ.overScheme U) hJ hZ q P₀ m p) ↔
        (τ).app ⟨ofAdd m⟩ ≫ (F).map p.hom = s.hom ≫ Functor.LaxMonoidal.ε F := by
  erw [normalized_def, normalized_def]
  unfold comparison
  erw [ιTwistedTotal_baseChange_normalized_iff,
    Functor.onAdditiveWeightsIso_hom_app]
  rfl

end QPainleve.IntegralTorus
