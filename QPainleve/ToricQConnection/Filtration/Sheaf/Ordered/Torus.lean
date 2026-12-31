/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Twist.Oriented.Action
public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Shift
public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Rank

/-! # All grades of an ordered module over the integral torus

The degree-zero flag controls every grade of a primitive ray. The
boundary section is required only for the scalar formula. In particular
the rank calculation does not use a trivialization of the character line.
-/

public noncomputable section

open CategoryTheory MonoidalCategory Multiplicative AlgebraicGeometry
open CategoryTheory.Mod (operator)
open AlgebraicGeometry.Scheme.Modules Module Opposite
open AlgebraicGeometry.Scheme.Modules.Filtration
open TauCeti TauCeti.AlgebraicGeometry

universe u

namespace QPainleve.IntegralTorus

variable {N : Type} [AddCommGroup N] [Module.Free ℤ N] (o : Orientation ℤ N (Fin 2))
    (hN : finrank ℤ N = 2)
    {Y : Scheme.{u}} {J : GrothendieckTopology Scheme.{u}} {G : Sheaf (J.over Y) GrpCat.{u + 1}}
    (χ : WeightEvaluation G (Multiplicative (Dual ℤ N)))
    (hJ : J ≤ Scheme.fpqcTopology) (hZ : Scheme.zariskiTopology ≤ J) (q : Γ(Y, ⊤)ˣ)
    (P : Sheaf.Torsor G)

attribute [local instance] dualDecidableEq
open RayDiagram Action

variable {I : Type*} {n : I → ℕ} {v : I → N} {b : I → (𝟙_ Y.Modules ⟶
      ((family o hN χ hJ hZ q).obj P).X)}
    {t : ∀ i, Fin (n i) → Γ(Y, ⊤)} {d : ∀ i, Fin (n i) → ℕ}
    (X : Ordered (ιTwistedTotal (Functor.onAdditiveWeights (χ.weightFunctor hJ hZ P))
      (orientedFactor o hN q)) (fun m i ↦ m (v i)) b t d) (i : I)

/-- The rank hypothesis for descent of the diagonal condition follows
from primitivity alone on a ray of an ordered module. -/
theorem ordered_grade_rank (hv : IsPrimitive (v i)) (k : ℤ) :
    isVectorBundleOfRank Y (∑ z, d i z) (Ordered.grade X i k) := by
  obtain ⟨m, hm⟩ := isPrimitive_def.mp hv
  have := isIso_weightAction o hN χ hJ hZ q P X.obj.W (k • m)
  have hL : SheafOfModules.isInvertible Y
      ((Functor.onAdditiveWeights (χ.weightFunctor hJ hZ P)).obj (Discrete.mk (k • m))) := by
    rw [Functor.onAdditiveWeights_obj, WeightEvaluation.weightFunctor_obj]
    infer_instance
  exact X.grade_rank_of_weight i (k • m) k (by simp [hm])

/-- The factor on the translated flag is `q ^ k` times the original
scalar. This also applies to repeated labels and negative degrees. -/
theorem ordered_shiftedFlag_scalar
    (e : 𝟙_ Y.Modules ⟶ χ.weightLine hJ hZ (ofAdd (o.intersectionForm (v i))) P)
    (hb : b i = e ≫ ιTwistedTotal (Functor.onAdditiveWeights (χ.weightFunctor hJ hZ P))
      (orientedFactor o hN q) (o.intersectionForm (v i))) (m : Dual ℤ N) :
    IsScalarFlag (operator X.obj.W (b i)) (fun s ↦ t i s * ↑(q ^ m (v i))) (d i)
      (filtration X.obj i (m (v i) + 1)) (filtration X.obj i (m (v i)))
        (X.obj.shiftedFlag i (ιTwistedTotal (Functor.onAdditiveWeights (χ.weightFunctor hJ hZ P))
          (orientedFactor o hN q) m)) := by
  have := isIso_weightAction o hN χ hJ hZ q P X.obj.W m
  have hL : SheafOfModules.isInvertible Y
      ((Functor.onAdditiveWeights (χ.weightFunctor hJ hZ P)).obj (Discrete.mk m)) := by
    rw [Functor.onAdditiveWeights_obj, WeightEvaluation.weightFunctor_obj]
    infer_instance
  apply X.shiftedFlag_scalar
  rw [hb]
  exact boundary_operator o hN χ hJ hZ q P X.obj.W (v i) e m

end QPainleve.IntegralTorus
