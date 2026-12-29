/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.HomologyRank
public import QPainleve.ToricQConnection.ComparisonDiagonal
public import QPainleve.LinearAlgebra.Quotient.Diagonal.Rank
import QPainleve.Algebra.Category.ModuleCat.Functor.Diagonal.Exact
import TauCeti.LinearAlgebra.LinearMap.Range

/-!
# Initial diagonal rank from the comparison triangle

The kernel has the same rank as the supporting cohomology of global
sections after an arbitrary commutative extension of the ground ring.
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
    (S : Type*) [CommRing S] [Algebra R S]

include hc hT hl hr hΓ ht in
/-- Surjectivity of the recomputed initial quotient diagonal and the
rank of its kernel, on every affine base change. -/
theorem hasDiagonalRank_initial_of_layers {s : ℕ} (hΓr : homologyFiniteProjectiveOfRank R d s Γ) :
    Submodule.HasDiagonalRank (fun i ↦ LinearMap.range ((p i 0).baseChange S)) s := by
  have hρ := trW_of_layers hc e ht 0
  have h := (shortExact_quotientDiagonal_extendScalars_of_comparison hT hl hr hΓ hρ
    (algebraMap R S)).choose_spec
  obtain ⟨he, hs⟩ := h.exact.exact_and_surjective_pi_mkQ h.epi_g
  let B := ModuleCat.extendScalars (algebraMap R S)
  let ρ := fun i ↦ (H).map (Q.map ((c i).ι.app 0) ≫ (e i).hom)
  let P := fun i ↦ LinearMap.range (B.map (ρ i)).hom
  let E := (ModuleCat.extendScalarsAlgebraMapIso (S := S) ((H).obj W)).toLinearEquiv
  have hP : (fun i ↦ LinearMap.range ((p i 0).baseChange S)) =
      fun i ↦ (P i).comap E.symm.toLinearMap := by
    funext i
    rw [← Submodule.map_equiv_eq_comap_symm]
    exact (map_range_eq_range_of_comp_eq _
      (ModuleCat.extendScalarsAlgebraMapIso (S := S) _).toLinearEquiv.surjective
      (congrArg ModuleCat.Hom.hom
        (ModuleCat.extendScalarsAlgebraMapIso_hom_naturality (S := S) (ρ i)).symm)).symm
  rw [hP]
  apply Submodule.HasDiagonalRank.comap_equiv
  obtain ⟨hf, hp, hrk⟩ := homologyFiniteProjectiveOfRank_iff.mp hΓr
  have hk : ker (LinearMap.pi fun i ↦ (P i).mkQ) = ⨅ i, P i := by
    rw [ker_pi, iInf_congr fun i ↦ Submodule.ker_mkQ (P i)]
  let F := (ModuleCat.extendScalarsAlgebraMapIso (S := S) ((H).obj Γ)).toLinearEquiv.symm ≪≫ₗ
    he.linearEquivOfInjective h.moduleCat_injective_f ≪≫ₗ LinearEquiv.ofEq _ _ hk
  refine ⟨hs, Module.Finite.equiv F, Module.Projective.of_equiv F, fun x ↦ ?_⟩
  rw [← Module.rankAtStalk_eq_of_equiv F, Module.rankAtStalk_baseChange, hrk]

end Comparison

end QPainleve.ToricQConnection
