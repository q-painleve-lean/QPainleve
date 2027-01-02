/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Torus
public import QPainleve.ToricQConnection.Filtration.Sheaf.StableOrdered.Basic
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Affine

/-! # The stable ordered locus in affine coordinates

The full module is tested on affine charts of the base, including their
nilpotents. The proper submodule test remains on geometric points.
-/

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

local notation "S" f:arg i:arg k:arg =>
  LinearMap.range (ModuleCat.Hom.hom (CategoryTheory.Functor.map moduleSpecΓFunctor
    (Subobject.arrow (pulled f (filtration (ObjectProperty.FullSubcategory.obj X) i k)))))

/-- For primitive rays, the multiplicities of the ordered flags determine
the rank correction on each chart. Bounds can be chosen independently,
without a frame of the character lines or a global bound on the base. -/
theorem isStableOrdered_iff_forall_moduleSpecΓ (hv : ∀ i, IsPrimitive (v i))
    {L : Type*} {R : L → CommRingCat.{u}} (p : ∀ l, Spec (R l) ⟶ Y)
    (hp : Sieve.ofArrows (fun l ↦ Spec (R l)) p ∈ Scheme.fpqcTopology Y) :
    IsStableOrdered (ιTwistedTotal (Functor.onAdditiveWeights (χ.weightFunctor hJ hZ P))
      (orientedFactor o hN q)) (fun m i ↦ m (v i)) b t d X.obj ↔
      (∀ l, Nonempty (Spec (R l)) → ∃ m : ℕ,
        Submodule.HasDiagonalRank (fun i ↦ S (p l) i (-(m : ℤ)))
          (1 + m * ∑ i, ∑ z, d i z)) ∧
      GeometricallyIndexStable X.obj.W (fun i ↦ filtration X.obj i 0) := by
  have := X.property.quasi
  have h := X.property.steps
  erw [isStableOrdered_iff, and_iff_right X.property,
    hasLocalDiagonalIndex_iff_forall_moduleSpecΓ (fun i k _ ↦ h.quasi i k)
      h.antitone h.iSup_eq_top (fun i n _ ↦ ordered_grade_rank o hN χ hJ hZ q P X i (hv i) n) p hp]
  refine and_congr_left fun _ ↦ forall_congr' fun l ↦ forall_congr' fun _ ↦ ?_
  exact Submodule.hasDiagonalIndex_natCast_iff 1

end Orientation
