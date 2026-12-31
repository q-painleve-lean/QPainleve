/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Grade
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Action.Diagonal
import QPainleve.AlgebraicGeometry.Modules.Subobject.Field

/-! # Diagonal defects of ordered modules at field points -/

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open CategoryTheory.Mod (operator weightAction)
open CategoryTheory.Limits hiding pullback
open TauCeti TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

open Action RayDiagram

variable {K : Type u} [Field K]

local notation "G" => moduleSpecΓFunctor (R := CommRingCat.of K)

variable {A : (Spec (.of K)).Modules} [MonObj A]

variable {I D : Type*} {n : I → ℕ}
    {L : D → (Spec (.of K)).Modules} {j : ∀ m, L m ⟶ A} {w : D → I → ℤ}
    {b : I → (𝟙_ (Spec (.of K)).Modules ⟶ A)}
    {t : ∀ i, Fin (n i) → Γ(Spec (.of K), ⊤)} {d : ∀ i, Fin (n i) → ℕ}

namespace Ordered

local notation "Fₛ" X:arg => fun i k ↦
  LinearMap.range (ModuleCat.Hom.hom (CategoryTheory.Functor.map G
    (Subobject.arrow (filtration (ObjectProperty.FullSubcategory.obj X) i k))))

open Submodule

private theorem finite_grade_sections (X : Ordered j w b t d) (i : I) :
    Module.Finite K (((Fₛ X) i 0).Subquotient ((Fₛ X) i 1)) :=
  ((isVectorBundleOfRank_interval_iff (X.succ_le i 0) _).mp (X.grade_rank i)).1

variable {N : Type*} [AddCommGroup N] [Module.Projective ℤ N]
    {v : I → N} {U : Module.Dual ℤ N → (Spec (.of K)).Modules}
    {ι : ∀ m, U m ⟶ A}
    (X : Ordered ι (fun m i ↦ m (v i)) b t d)
    [∀ m, SheafOfModules.isInvertible (Spec (.of K)) (U m)]
    [∀ m, IsIso (weightAction (Mod.regular A) (ι m))]
    (hinj : Function.Injective v) (hp : ∀ i, IsPrimitive (v i))
    {S : Submodule K ((moduleSpecΓFunctor (R := .of K)).obj X.obj.W.X)}
    (hs : ∀ a, S ∈ Module.End.invtSubmodule
      ((moduleSpecΓFunctor (R := .of K)).map (operator X.obj.W a)).hom)

include hinj hp hs

/-- The diagonal cokernel of an invariant subspace is finite-dimensional
without any bound on the ambient kernel. -/
theorem finite_cokernel_comap [Finite I] (c : I → ℤ) :
    Module.Finite K ((∀ i, S ⧸ ((Fₛ X) i (c i)).comap S.subtype) ⧸
      LinearMap.range (filtrationDiagonal (fun i k ↦ ((Fₛ X) i k).comap S.subtype) c)) :=
  Action.finite_cokernel_comap X.obj.W (filtration X.obj)
    X.property.steps.antitone X.property.steps.iSup_eq_top X.property.homogeneous
    X.finite_grade_sections hinj hp hs c

omit hinj hs [Module.Projective ℤ N] in
/-- A single finite ambient kernel bounds the kernels at all cuts on
arbitrary subspaces, even for repeated directions. -/
theorem finite_ker_comap_of_finite_ker [Finite I]
    {l : I → ℤ} (h : Module.Finite K (LinearMap.ker (filtrationDiagonal (Fₛ X) l)))
    (S : Submodule K ((G).obj X.obj.W.X)) (c : I → ℤ) :
    Module.Finite K (LinearMap.ker (filtrationDiagonal
      (fun i k ↦ ((Fₛ X) i k).comap S.subtype) c)) :=
  Action.finite_ker_comap_of_finite_ker X.obj.W (filtration X.obj)
    X.property.steps.antitone X.property.homogeneous
    X.finite_grade_sections hp h S c

/-- The degree-zero grades of the restricted filtrations give the signed
change in the subspace index between any two cuts. -/
theorem diagonalIndex_comap_of_finite_ker [Fintype I]
    {l : I → ℤ} (hk : Module.Finite K (LinearMap.ker (filtrationDiagonal
      (fun i k ↦ ((Fₛ X) i k).comap S.subtype) l)))
    (c : I → ℤ) :
    diagonalIndex (fun i ↦ (Fₛ X) i (c i)) S = diagonalIndex (fun i ↦ (Fₛ X) i (l i)) S -
      ∑ i, (c i - l i) *
        (Module.finrank K ((((Fₛ X) i 0).comap S.subtype).Subquotient
          (((Fₛ X) i 1).comap S.subtype)) : ℤ) :=
  Action.diagonalIndex_comap_of_finite_ker X.obj.W (filtration X.obj)
    X.property.steps.antitone X.property.steps.iSup_eq_top X.property.homogeneous
    X.finite_grade_sections hinj hp hs hk c

/-- An ambient index witness gives finite defects on every invariant
subspace. This holds for arbitrary index and requires no stability. -/
theorem finite_defects_comap [Fintype I]
    {r : I → ℕ} {e : ℤ} (h : HasDiagonalIndex (filtration X.obj) r e)
    (c : I → ℤ) :
    Module.Finite K (LinearMap.ker (filtrationDiagonal
      (fun i k ↦ ((Fₛ X) i k).comap S.subtype) c)) ∧
    Module.Finite K ((∀ i, S ⧸ ((Fₛ X) i (c i)).comap S.subtype) ⧸
      LinearMap.range (filtrationDiagonal (fun i k ↦ ((Fₛ X) i k).comap S.subtype) c)) :=
  Action.finite_defects_comap X.obj.W (filtration X.obj)
    X.property.steps.antitone X.property.steps.iSup_eq_top X.property.homogeneous
    X.finite_grade_sections hinj hp hs h c

end Ordered

end AlgebraicGeometry.Scheme.Modules.Filtration
