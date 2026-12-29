/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.SingleDegree.Flat
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.ScalarFlag
public import QPainleve.ToricQConnection.DerivedStages.Cuts
public import TauCeti.Algebra.Homology.DerivedCategory.Linear

/-!
# Recovering scalar flags and windows from perfect layers

A perfect global term with line fibres and perfect layers of prescribed
fibre ranks suffice. The relation with the reverse arrows is imposed in
the derived category. In particular we need neither a choice of basis for
the common line nor an a priori scalar action on the ordinary quotients.
-/

public noncomputable section

open CategoryTheory Limits Pretriangulated DerivedCategory LinearMap TensorProduct

namespace QPainleve.ToricQConnection

universe u w

variable {ι : Type*} [Fintype ι] {R : Type u} [CommRing R] {d : ℤ}
    [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    {Γ W : DerivedCategory (ModuleCat.{u} R)}
    {D : ι → ℕ ⥤ CochainComplex (ModuleCat.{u} R) ℤ}
    {c : ∀ i, Cocone (D i)}
    {α : Γ ⟶ (⨁ fun i ↦ Q.obj ((D i).obj 0)) ⊞ W}
    {Δ : (⨁ fun i ↦ Q.obj ((D i).obj 0)) ⊞ W ⟶ ⨁ fun _ : ι ↦ W}
    {δ : (⨁ fun _ : ι ↦ W) ⟶ Γ⟦(1 : ℤ)⟧}
    (hc : ∀ i, IsColimit (c i)) (e : ∀ i, Q.obj (c i).pt ≅ W)
    (hT : Triangle.mk α Δ δ ∈ distTriang _)
    (hl : biprod.inl ≫ Δ = biproduct.map (fun i ↦ Q.map ((c i).ι.app 0) ≫ (e i).hom))
    (hΓ : singleDegreeProperty R d 1 Γ)
    (r : ι → ℕ → ℕ)
    (ht : ∀ i n, (singleDegreeProperty R d (r i n)).trW
      (Q.map ((D i).map (homOfLE (Nat.le_succ n)))))

local notation "H" => homologyFunctor (ModuleCat R) d
local notation "ρ" i:arg n:arg =>
  CategoryTheory.Functor.map Q (NatTrans.app (Cocone.ι (c i)) n) ≫ Iso.hom (e i)

variable (hr : ∀ i, biprod.inr ≫ Δ ≫ biproduct.π (fun _ : ι ↦ W) i = -𝟙 W)
    (S : Type*) [CommRing S] [Algebra R S]

local notation "U" i:arg n:arg => LinearMap.range (LinearMap.baseChange S
  (ModuleCat.Hom.hom (CategoryTheory.Functor.map (H) (ρ i n))))

include hc hT hl hr hΓ ht in
/-- Over every new base the window has the sum of the layer ranks plus
one, and each reverse relation gives the required scalar action on
the corresponding successive quotient. -/
theorem hasDiagonalRank_and_isScalarFlag_of_singleDegree
    (m : ι → ℕ) (T : ι → (W ⟶ W)) (a : ∀ i, Fin (m i) → R)
    (hrev : ∀ i (j : Fin (m i)), ∃ b : Q.obj ((D i).obj j.succ.val) ⟶ Q.obj ((D i).obj j.val),
      (ρ i j.succ.val) ≫ T i - a i j • (ρ i j.succ.val) = b ≫ (ρ i j.val)) :
    Submodule.HasDiagonalRank (fun i ↦ U i (m i))
      (1 + ∑ i, ∑ j : Fin (m i), r i j) ∧
    ∀ i, Submodule.IsScalarFlag (((H).map (T i)).hom.baseChange S)
      (fun j ↦ algebraMap R S (a i j)) (fun j ↦ r i j.val)
      (U i 0) (U i (m i)) (fun j ↦ U i j.val) := by
  obtain ⟨hflat, hline⟩ :=
    singleDegreeProperty_iff_flatInDegree_and_homologyFiniteProjectiveOfRank.mp hΓ
  have hstep (i : ι) (n : ℕ) := ObjectProperty.trW_monotone
    (show singleDegreeProperty R d (r i n) ≤ flatInDegree R d from
      fun _ h ↦
        (singleDegreeProperty_iff_flatInDegree_and_homologyFiniteProjectiveOfRank.mp h).1)
      _ (ht i n)
  have hrk (i : ι) (n : ℕ) := ObjectProperty.trW_monotone
    (show singleDegreeProperty R d (r i n) ≤ homologyFiniteProjectiveOfRank R d (r i n) from
      fun _ h ↦
        (singleDegreeProperty_iff_flatInDegree_and_homologyFiniteProjectiveOfRank.mp h).2)
      _ (ht i n)
  refine ⟨hasDiagonalRank_of_layers hc e hT hl hflat hstep hr S hline m
    (fun i j ↦ r i j.val) (fun i j ↦ hrk i j.val), fun i ↦ ?_⟩
  have hinit := (flatInDegree_target_of_comparison hT hl hflat
    (trW_of_layers hc e hstep 0)).2.1 i
  refine (hc i).isScalarFlag_of_layers (e i) (hstep i) (hinit.isZero_homology _ (by lia))
    ((H).map (T i)).hom
    (a i) (fun j ↦ r i j.val) S (fun j ↦ hrk i j.val) fun j x ↦ ?_
  obtain ⟨b, hb⟩ := hrev i j
  refine ⟨(H).map b x, ?_⟩
  have he := congrArg (H).map hb
  rw [Functor.map_sub, Functor.map_smul, Functor.map_comp, (H).map_comp b] at he
  exact congrArg (fun f ↦ ModuleCat.Hom.hom f x) he.symm

end QPainleve.ToricQConnection
