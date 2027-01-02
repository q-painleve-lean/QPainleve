/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Torus
public import QPainleve.ToricQConnection.Filtration.Sheaf.StableOrdered.Basic
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Affine
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Stability.Generators

/-! # The stable ordered locus via the weight sections on an affine base -/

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
    {R : CommRingCat.{u}} {J : GrothendieckTopology Scheme.{u}}
    {G : Sheaf (J.over (Spec R)) GrpCat.{u + 1}}
    (χ : WeightEvaluation G (Multiplicative (Dual ℤ N)))
    (hJ : J ≤ Scheme.fpqcTopology) (hZ : Scheme.zariskiTopology ≤ J) (q : Γ(Spec R, ⊤)ˣ)
    (P : Sheaf.Torsor G)

attribute [local instance] dualDecidableEq
open RayDiagram Action

variable {I : Type*} [Fintype I] {n : I → ℕ} {v : I → N} {b : I → (𝟙_ (Spec R).Modules ⟶
      ((family o hN χ hJ hZ q).obj P).X)}
    {t : ∀ i, Fin (n i) → Γ(Spec R, ⊤)} {d : ∀ i, Fin (n i) → ℕ}
    (X : Ordered (ιTwistedTotal (Functor.onAdditiveWeights (χ.weightFunctor hJ hZ P))
      (orientedFactor o hN q)) (fun m i ↦ m (v i)) b t d)

local notation "S" i:arg k:arg =>
  LinearMap.range (ModuleCat.Hom.hom (CategoryTheory.Functor.map moduleSpecΓFunctor
    (Subobject.arrow (filtration (ObjectProperty.FullSubcategory.obj X) i k))))
local notation "Fₓ" => Functor.onAdditiveWeights (χ.weightFunctor hJ hZ P)

/-- Test index one on the actual module of affine sections, and stability
over geometric fields using just the actions of homogeneous sections.
No local basis of a character line enters either condition. -/
theorem isStableOrdered_iff_weightSections (hv : ∀ i, IsPrimitive (v i)) :
    IsStableOrdered (ιTwistedTotal Fₓ (orientedFactor o hN q)) (fun m i ↦ m (v i)) b t d X.obj ↔
      (∃ m : ℕ, Submodule.HasDiagonalRank (fun i ↦ S i (-(m : ℤ)))
          (1 + m * ∑ i, ∑ z, d i z)) ∧
      ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K],
        Submodule.IsIndexStable (K := K)
          (fun p : Σ m, 𝟙_ (Spec R).Modules ⟶ (Fₓ).obj (Discrete.mk m) ↦
            (moduleSpecΓFunctor.map (Mod.operator X.obj.W
              (p.2 ≫ ιTwistedTotal Fₓ (orientedFactor o hN q) p.1))).hom.baseChange K)
          (fun i ↦ (S i 0).baseChange K) := by
  have := X.property.quasi
  have h := X.property.steps
  have hq (m : Discrete (Dual ℤ N)) : ((Fₓ).obj m).IsQuasicoherent := by
    obtain ⟨m⟩ := m
    rw [Functor.onAdditiveWeights_obj, WeightEvaluation.weightFunctor_obj]
    infer_instance
  erw [isStableOrdered_iff, and_iff_right X.property]
  refine and_congr ?_ (geometricallyIndexStable_twistedTotal_iff Fₓ (orientedFactor o hN q)
    X.obj.W (fun i ↦ h.quasi i 0))
  refine Iff.trans ?_ (Submodule.hasDiagonalIndex_natCast_iff
    (F := fun i n ↦ S i n) (d := fun i ↦ ∑ z, d i z) 1)
  cases isEmpty_or_nonempty (Spec R) with
  | inl h₀ =>
    erw [← hasDiagonalIndex_iff_moduleSpecΓ (fun i n _ ↦ h.quasi i n),
      hasDiagonalIndex_iff_of_isEmpty, iff_of_true hasLocalDiagonalIndex_of_isEmpty]
    exact ⟨0, by simp⟩
  | inr h₁ =>
    exact hasLocalDiagonalIndex_iff_moduleSpecΓ (fun i n _ ↦ h.quasi i n)
      (fun i n _ ↦ isFlatOver_cokernel_of_grade_rank (r := fun _ ↦ ∑ z, d i z)
        (h.antitone i) (h.iSup_eq_top i) n
        (fun k _ ↦ ordered_grade_rank o hN χ hJ hZ q P X i (hv i) k))

end Orientation
