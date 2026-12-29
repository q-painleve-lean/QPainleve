/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Torus
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Window.Basic

/-! # The common line of an ordered diagram for a primitive ray family -/

public noncomputable section

open CategoryTheory CategoryTheory.Subobject MonoidalCategory Multiplicative AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules Module Opposite
open AlgebraicGeometry.Scheme.Modules.Filtration
open TauCeti TauCeti.AlgebraicGeometry

universe u

open QPainleve.IntegralTorus

namespace Orientation

variable {N : Type} [AddCommGroup N] [Module.Free ℤ N] (o : Orientation ℤ N (Fin 2))
    (hN : finrank ℤ N = 2)
    {Y : Scheme.{u}} {J : GrothendieckTopology Scheme.{u}} {G : Sheaf (J.over Y) GrpCat.{u + 1}}
    (χ : WeightEvaluation G (Multiplicative (Dual ℤ N)))
    (hJ : J ≤ Scheme.fpqcTopology) (hZ : Scheme.zariskiTopology ≤ J) (q : Γ(Y, ⊤)ˣ)
    (P : Sheaf.Torsor G)

attribute [local instance] dualDecidableEq
open RayDiagram Action

variable {I : Type*} [Fintype I] {n : I → ℕ} {v : I → N} {b : I → (𝟙_ Y.Modules ⟶
      ((family o hN χ hJ hZ q).obj P).X)}
    {t : ∀ i, Fin (n i) → Γ(Y, ⊤)} {d : ∀ i, Fin (n i) → ℕ}
    (X : Ordered (ιTwistedTotal (Functor.onAdditiveWeights (χ.weightFunctor hJ hZ P))
      (orientedFactor o hN q)) (fun m i ↦ m (v i)) b t d)
    (h : HasLocalDiagonalIndex (filtration X.obj) (fun i ↦ ∑ z, d i z) 1)
    (hv : ∀ i, IsPrimitive (v i))

include h hv

/-- On the integral torus the index-one window is equivalent to surjectivity.
Primitivity supplies every grade rank from the ordered flags. -/
theorem ordered_window_iff_epi :
    Window 1 (fun i ↦ filtration X.obj i 0) ↔
      Epi (quotientDiagonal (fun i ↦ filtration X.obj i 0)) := by
  simpa using h.window_iff_epi X.property.steps.antitone
    (fun i ↦ ordered_grade_rank o hN χ hJ hZ q P X i (hv i))
    X.property.steps.iSup_eq_top 0 (by simp)

/-- The line condition on the recomputed geometric intersections suffices
for the universal comparison over a possibly nonreduced base. -/
theorem ordered_window_iff_geometric_line :
    Window 1 (fun i ↦ filtration X.obj i 0) ↔
      ∀ {K : Type u} [Field K] [IsAlgClosed K] (x : Spec (.of K) ⟶ Y),
        SheafOfModules.isInvertible (Spec (.of K))
          (⨅ i, pulled x (filtration X.obj i 0) : Subobject _) := by
  rw [o.ordered_window_iff_epi hN χ hJ hZ q P X h hv]
  simpa only [Pi.zero_apply, isVectorBundleOfRank_one] using
    h.epi_iff_forall_geometric_rank X.property.steps.antitone
      (fun i ↦ ordered_grade_rank o hN χ hJ hZ q P X i (hv i))
      X.property.steps.iSup_eq_top 0 (r := 1) (by simp)

end Orientation
