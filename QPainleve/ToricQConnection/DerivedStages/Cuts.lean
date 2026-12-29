/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Stage
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Diagram.Comparison.Rank
public import QPainleve.Algebra.Module.Filtration.Diagonal.Steps

/-!
# Diagonal ranks at arbitrary finite cuts

After a change of base the simultaneous projection at any finite cut
is still surjective. Its kernel is finite projective of the global rank plus
the total rank of the layers between the initial and final cuts.
The number of stages may differ between rays.
-/

public noncomputable section

open CategoryTheory Limits Pretriangulated DerivedCategory LinearMap TensorProduct

namespace QPainleve.ToricQConnection

universe u v w

variable {ι : Type*} [Fintype ι] {R : Type u} [CommRing R] {d : ℤ}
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
local notation "p" i:arg n:arg =>
  ModuleCat.Hom.hom (CategoryTheory.Functor.map (H)
    (CategoryTheory.Functor.map Q (NatTrans.app (Cocone.ι (c i)) n) ≫ Iso.hom (e i)))

variable (hr : ∀ i, biprod.inr ≫ Δ ≫ biproduct.π (fun _ : ι ↦ W) i = -𝟙 W)
    (S : Type*) [CommRing S] [Algebra R S]

include hc hT hl hr hΓ ht in
/-- Each layer contributes its own rank to the intersection. No
splitting or choice of bases for the layers is needed. -/
theorem hasDiagonalRank_of_layers {s : ℕ} (hΓr : homologyFiniteProjectiveOfRank R d s Γ)
    (m : ι → ℕ) (r : ∀ i, Fin (m i) → ℕ)
    (hL : ∀ i (j : Fin (m i)), (homologyFiniteProjectiveOfRank R d (r i j)).trW
      (Q.map ((D i).map (homOfLE (Nat.le_succ j.val))))) :
    Submodule.HasDiagonalRank (fun i ↦ LinearMap.range ((p i (m i)).baseChange S))
      (s + ∑ i, ∑ j, r i j) := by
  have hρ := trW_of_layers hc e ht 0
  refine Submodule.HasDiagonalRank.of_steps
    (P := fun i n ↦ LinearMap.range ((p i n).baseChange S))
    (hasDiagonalRank_of_comparison hT hl hr hΓ hρ S hΓr) m r fun i j ↦ ?_
  have hinit := (flatInDegree_target_of_comparison hT hl hΓ hρ).2.1 i
  exact (hc i).rankAtStalk_stageSubquotient_of_layer (e i) (ht i) (hinit.isZero_homology _ (by lia))
    j.val S (hL i j)

end QPainleve.ToricQConnection
