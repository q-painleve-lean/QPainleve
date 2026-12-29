/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.DerivedStages.Recovery
public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Step
import QPainleve.LinearAlgebra.TensorProduct.Submodule

/-!
# Scalar flags on the images of the unrolled stages

The reverse arrows give the scalar congruence before extension. The
layers supply finite projectivity and the prescribed ranks. Each finite
initial segment then gives a scalar flag on every new base.
-/

public noncomputable section

open CategoryTheory Limits Pretriangulated DerivedCategory LinearMap TensorProduct

namespace QPainleve.ToricQConnection

universe u v w

variable {ι : Type*} [Finite ι] {R : Type u} [CommRing R] {d : ℤ}
    [HasDerivedCategory.{w} (ModuleCat.{v} R)]
    {Γ W : DerivedCategory (ModuleCat.{v} R)}
    {D : ι → ℕ ⥤ CochainComplex (ModuleCat.{v} R) ℤ}
    {c : ∀ i, Cocone (D i)}
    {α : Γ ⟶ (⨁ fun i ↦ Q.obj ((D i).obj 0)) ⊞ W}
    {Δ : (⨁ fun i ↦ Q.obj ((D i).obj 0)) ⊞ W ⟶ ⨁ fun _ : ι ↦ W}
    {δ : (⨁ fun _ : ι ↦ W) ⟶ Γ⟦(1 : ℤ)⟧}
    (hc : ∀ i, IsColimit (c i)) (e : ∀ i, Q.obj (c i).pt ≅ W)
    (hT : Triangle.mk α Δ δ ∈ distTriang _)
    (hl : biprod.inl ≫ Δ = biproduct.map (fun i ↦ Q.map ((c i).ι.app 0) ≫ (e i).hom))
    (hΓ : flatInDegree R d Γ)
    (ht : ∀ i n, (flatInDegree R d).trW (Q.map ((D i).map (homOfLE (Nat.le_succ n)))))

local notation "H" => homologyFunctor (ModuleCat R) d
variable (i : ι)

local notation "p" n:arg =>
  ModuleCat.Hom.hom (CategoryTheory.Functor.map (H)
    (CategoryTheory.Functor.map Q (NatTrans.app (Cocone.ι (c i)) n) ≫ Iso.hom (e i)))

variable {m : ℕ} (T : Module.End R ((homologyFunctor (ModuleCat.{v} R) d).obj W))
    (a : Fin m → R) (r : Fin m → ℕ)
    (S : Type*) [CommRing S] [Algebra R S]

local notation "P" n:arg => LinearMap.range (LinearMap.baseChange S (p n))

include hc hT hl hΓ ht in
/-- The images in the new common module form a scalar flag, with equal
successive scalars allowed and without choosing bases for the layers. -/
theorem isScalarFlag_of_layers
    (hL : ∀ j : Fin m, (homologyFiniteProjectiveOfRank R d (r j)).trW
      (Q.map ((D i).map (homOfLE (Nat.le_succ j.val)))))
    (hs : ∀ (j : Fin m) x, T ((p j.succ.val) x) - a j • (p j.succ.val) x ∈
      LinearMap.range (p j.val)) :
    Submodule.IsScalarFlag (T.baseChange S) (fun j ↦ algebraMap R S (a j)) r
      (P 0) (P m) (fun j ↦ P j.val) := by
  refine Submodule.isScalarFlag_iff_forall_step.mpr ⟨rfl, rfl, fun j ↦ ?_⟩
  obtain ⟨hle, hfin, hproj, hdim⟩ :=
    stageLayer_rank hc e hT hl hΓ ht i j.val S (hL j)
  refine ⟨hle, hfin, hproj, hdim, ?_⟩
  change ∀ x ∈ P (j.val + 1), _ ∈ P j.val
  rw [range_baseChange, range_baseChange]
  intro x hx
  apply Submodule.baseChange_apply_sub_smul_mem S (a j) _ hx
  rintro _ ⟨y, rfl⟩
  exact hs j y

end QPainleve.ToricQConnection
