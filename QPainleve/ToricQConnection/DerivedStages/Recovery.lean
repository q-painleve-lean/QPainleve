/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.HomologyRank
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Layer
public import QPainleve.ToricQConnection.DerivedStages.Diagonal
public import QPainleve.LinearAlgebra.Quotient.Diagonal.Line

/-!
# Recovering the line and successive flag quotients from an unrolled diagram

The stages are cochain complexes exhausting the common object on each
ray. Flatness in one degree is required only for the successive cones and
the global sections. The quotient diagonal and the flag quotients below
are formed from images after arbitrary extension of the ground ring.
-/

public noncomputable section

open CategoryTheory Limits Pretriangulated DerivedCategory LinearMap TensorProduct

namespace QPainleve.ToricQConnection

universe u v w

section Comparison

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
local notation "p" i:arg n:arg =>
  ModuleCat.Hom.hom (CategoryTheory.Functor.map (H)
    (CategoryTheory.Functor.map Q (NatTrans.app (Cocone.ι (c i)) n) ≫ Iso.hom (e i)))

variable (hr : ∀ i, biprod.inr ≫ Δ ≫ biproduct.π (fun _ : ι ↦ W) i = -𝟙 W)
    [Module.Invertible R ((homologyFunctor (ModuleCat.{v} R) d).obj Γ)]
    (S : Type*) [CommRing S] [Algebra R S]

include hc hT hl hr hΓ ht in
/-- Surjectivity of the recomputed initial quotient diagonal and the
line property of its kernel, on every affine base change. -/
theorem hasDiagonalRank_one_of_layers :
    Submodule.HasDiagonalRank (fun i ↦ LinearMap.range ((p i 0).baseChange S)) 1 := by
  have hρ := trW_of_layers hc e ht 0
  have h := isPure_projection_and_exact_quotientDiagonal_of_comparison hT hl hr hΓ hρ
  have eq : (fun i ↦ LinearMap.range ((p i 0).baseChange S)) =
      (fun i ↦ (LinearMap.range (p i 0)).baseChange S) :=
    funext fun _ ↦ range_baseChange _
  rw [eq, Submodule.hasDiagonalRank_one_iff_ker]
  exact ⟨Submodule.surjective_pi_mkQ_baseChange S _ h.2.2.1,
    Module.Invertible.congr (diagonalKernelEquiv hT hl hr hΓ hρ S)⟩

end Comparison

variable {R : Type u} [CommRing R] {d : ℤ}
    [HasDerivedCategory.{w} (ModuleCat.{v} R)]
    {W : DerivedCategory (ModuleCat.{v} R)}
    {D : ℕ ⥤ CochainComplex (ModuleCat.{v} R) ℤ} {c : Cocone D}
    (hc : IsColimit c) (e : Q.obj c.pt ≅ W)
    (ht : ∀ n, (flatInDegree R d).trW (Q.map (D.map (homOfLE (Nat.le_succ n)))))
    (h₀ : IsZero ((homologyFunctor _ (d + 1)).obj (Q.obj (D.obj 0))))

local notation "H" => homologyFunctor (ModuleCat R) d
local notation "p" n:arg =>
  ModuleCat.Hom.hom (CategoryTheory.Functor.map (H)
    (CategoryTheory.Functor.map Q (NatTrans.app (Cocone.ι c) n) ≫ Iso.hom e))

variable (n : ℕ) {Z : DerivedCategory (ModuleCat.{v} R)}
    {g : Q.obj (D.obj (n + 1)) ⟶ Z}
    {β : Z ⟶ (Q.obj (D.obj n))⟦(1 : ℤ)⟧}
    (hL : Triangle.mk (Q.map (D.map (homOfLE (Nat.le_succ n)))) g β ∈ distTriang _)
    (S : Type*) [Ring S] [Algebra R S]

local notation "P" m:arg => LinearMap.range (LinearMap.baseChange S (p m))

/-- The layer and the successive quotient inside the common module
agree after every base change. Thus a rank condition on the layer
can be read directly on the flag. -/
def stageLayerEquiv :
    S ⊗[R] (H).obj Z ≃ₗ[S] (P (n + 1)).Subquotient (P n) := by
  have hz (j : ℕ) : IsZero ((homologyFunctor _ (d + 1)).obj (Q.obj (D.obj j))) := by
    have := flatInDegree.epi_homologyMap
      (flatInDegree.trW_map_of_succ (homOfLE (Nat.zero_le j)) (fun m _ _ ↦ ht m))
      (d + 1) (by lia)
    exact IsZero.of_epi ((homologyFunctor _ (d + 1)).map
      (Q.map (D.map (homOfLE (Nat.zero_le j))))) h₀
  have hp := flatInDegree.isPure_homologyMap
    ((flatInDegree R d).trW.comp_mem _ _ (hc.trW_ι_of_succ ht (n + 1))
      ((flatInDegree R d).trW.of_isIso e.hom)) (hz (n + 1))
  have he : Q.map (D.map (homOfLE (Nat.le_succ n))) ≫
      (Q.map (c.ι.app (n + 1)) ≫ e.hom) = Q.map (c.ι.app n) ≫ e.hom :=
    ((Q.mapCocone c).extend e.hom).w (homOfLE (Nat.le_succ n))
  exact layerEquiv hL (hz n) he S
    (show Function.Injective ((p (n + 1)).baseChange S) from
      hp.lTensor_injective S)

@[simp] theorem stageLayerEquiv_apply
    (x : S ⊗[R] (H).obj (Q.obj (D.obj (n + 1)))) :
    stageLayerEquiv hc e ht h₀ n hL S (((H).map g).hom.baseChange S x) =
      Submodule.Quotient.mk (((p (n + 1)).baseChange S).rangeRestrict x) := by
  unfold stageLayerEquiv
  exact layerEquiv_apply _ _ _ _ _ _

@[simp] theorem stageLayerEquiv_symm_mk
    (x : S ⊗[R] (H).obj (Q.obj (D.obj (n + 1)))) :
    (stageLayerEquiv hc e ht h₀ n hL S).symm
      (Submodule.Quotient.mk (((p (n + 1)).baseChange S).rangeRestrict x)) =
        ((H).map g).hom.baseChange S x := by
  rw [← stageLayerEquiv_apply hc e ht h₀ n hL S, LinearEquiv.symm_apply_apply]

section

variable (A : Type*) [CommRing A] [Algebra R A]

local notation "U" k:arg => LinearMap.range (LinearMap.baseChange A (p k))

include hc ht h₀ in
/-- A finite projective layer of constant rank yields a flag step
of that rank inside the new ambient module. -/
theorem stageLayer_rank {r : ℕ}
    (h : (homologyFiniteProjectiveOfRank R d r).trW
      (Q.map (D.map (homOfLE (Nat.le_succ n))))) :
    U n ≤ U (n + 1) ∧ Module.Finite A ((U (n + 1)).Subquotient (U n)) ∧
      Module.Projective A ((U (n + 1)).Subquotient (U n)) ∧
      ∀ x : PrimeSpectrum A, Module.rankAtStalk ((U (n + 1)).Subquotient (U n)) x = r := by
  obtain ⟨Z, g, β, hZ, hr⟩ := h
  obtain ⟨hf, hp, hrk⟩ := homologyFiniteProjectiveOfRank_iff.mp hr
  let E := stageLayerEquiv hc e ht h₀ n hZ A
  refine ⟨?_, Module.Finite.equiv E, Module.Projective.of_equiv E, fun x ↦ ?_⟩
  · have he : Q.map (D.map (homOfLE (Nat.le_succ n))) ≫
        (Q.map (c.ι.app (n + 1)) ≫ e.hom) = Q.map (c.ι.app n) ≫ e.hom :=
      ((Q.mapCocone c).extend e.hom).w (homOfLE (Nat.le_succ n))
    rw [← he, CategoryTheory.Functor.map_comp, ModuleCat.hom_comp, baseChange_comp]
    exact range_comp_le_range _ _
  · rw [← Module.rankAtStalk_eq_of_equiv E, Module.rankAtStalk_baseChange, hrk]

end

end QPainleve.ToricQConnection
