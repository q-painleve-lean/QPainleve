/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.FlatInDegree.Colimit

import TauCeti.CategoryTheory.Triangulated.ExtensionClosed

/-!
# Flatness of toric vertex complexes

Over an affine base, unroll each ray into a sequence of cochain complexes.
Its successive cofibers are the elementary layers and its colimit represents
the common torus complex `W`. The global sections complex `Γ` is the fiber of
a comparison map from the sum of the initial vertices and `W` to one copy
of `W` per ray. Only the restriction to the initial vertices matters here.

The cone of each initial vertex map is a filtered colimit of iterated extensions
of the layers. The octahedral axiom then expresses `W` as an extension of the
sum of these cones by `Γ`. If the layers and `Γ` are flat modules in degree
zero, so is `W`. The same triangle kills the possible first cohomology at the
initial vertices. Flatness in degree zero follows at every vertex, with pure
maps to the torus. We allow a common shift of the supporting degree.
-/

public section

open CategoryTheory Limits Pretriangulated DerivedCategory

universe w u v

namespace QPainleve.ToricQConnection

variable {ι : Type*} [Finite ι] {R : Type u} [CommRing R] {d : ℤ}

local notation "H" => homologyFunctor (ModuleCat R)

section Comparison

variable [HasDerivedCategory.{w} (ModuleCat.{v} R)]
  {Γ W : DerivedCategory (ModuleCat.{v} R)}
  {M : ι → DerivedCategory (ModuleCat.{v} R)} {ρ : ∀ i, M i ⟶ W}
  {α : Γ ⟶ (⨁ M) ⊞ W} {Δ : (⨁ M) ⊞ W ⟶ ⨁ fun _ : ι ↦ W}
  {δ : (⨁ fun _ : ι ↦ W) ⟶ Γ⟦(1 : ℤ)⟧}

/-- The global sections triangle recovers the torus complex from the global
sections and the individual defects. Each initial vertex is a summand of
an extension of flat objects in degree `d`, so its next cohomology vanishes. -/
theorem flatInDegree_torus_of_comparison
    (hT : Triangle.mk α Δ δ ∈ distTriang _)
    (hΔ : biprod.inl ≫ Δ = biproduct.map ρ)
    (hΓ : flatInDegree R d Γ) (hρ : ∀ i, (flatInDegree R d).trW (ρ i)) :
    flatInDegree R d W ∧ (∀ i, flatInDegree R d (M i)) ∧
      (ShortComplex.mk ((H d).map α) ((H d).map Δ)
        (by rw [← Functor.map_comp, show α ≫ Δ = 0 from comp_distTriang_mor_zero₁₂ _ hT,
          Functor.map_zero])).ShortExact := by
  let P := flatInDegree R d
  have hw := P.prop_summand_of_trW hT hΓ (hΔ.symm ▸ P.trW_biproduct_map ρ hρ)
  have hy : P (⨁ fun _ : ι ↦ W) :=
    P.prop_of_isLimit_fan (biproduct.isLimit _) (fun _ ↦ hw)
  have hs : P ((⨁ M) ⊞ W) := P.ext_of_isTriangulatedClosed₂ _ hT hΓ hy
  refine ⟨hw, fun i ↦ ?_, flatInDegree.shortExact_homology hT hy (hΓ.isZero_homology _ (by lia))⟩
  exact ObjectProperty.IsStableUnderRetracts.of_biproduct P M
    (ObjectProperty.IsStableUnderRetracts.of_biprod_left P hs) i

end Comparison

section Sequences

variable [HasDerivedCategory.{w} (ModuleCat.{v} R)]
  {Γ W : DerivedCategory (ModuleCat.{v} R)}
  {D : ι → ℕ ⥤ CochainComplex (ModuleCat.{v} R) ℤ}
  {c : ∀ i, Cocone (D i)}
  {α : Γ ⟶ (⨁ fun i ↦ Q.obj ((D i).obj 0)) ⊞ W}
  {Δ : (⨁ fun i ↦ Q.obj ((D i).obj 0)) ⊞ W ⟶ ⨁ fun _ : ι ↦ W}
  {δ : (⨁ fun _ : ι ↦ W) ⟶ Γ⟦(1 : ℤ)⟧}

omit [Finite ι] in
/-- Each stage maps to the common torus with flat cofiber in the supporting degree. -/
theorem trW_of_layers (hc : ∀ i, IsColimit (c i)) (e : ∀ i, Q.obj (c i).pt ≅ W)
    (ht : ∀ i j, (flatInDegree R d).trW (Q.map ((D i).map (homOfLE (Nat.le_succ j)))))
    (j : ℕ) (i : ι) : (flatInDegree R d).trW (Q.map ((c i).ι.app j) ≫ (e i).hom) :=
  (flatInDegree R d).trW.comp_mem _ _ ((hc i).trW_ι_of_succ (ht i) j)
    ((flatInDegree R d).trW.of_isIso (e i).hom)

/-- Flatness and concentration of global sections and elementary layers imply
the same at the torus and every ray vertex. The maps of modules to the torus
and the transition maps along each ray are universally injective. No amplitude
or flatness hypothesis is imposed on the vertices or their colimits. -/
theorem flatInDegree_vertices_of_layers
    (hc : ∀ i, IsColimit (c i)) (e : ∀ i, Q.obj (c i).pt ≅ W)
    (hT : Triangle.mk α Δ δ ∈ distTriang _)
    (hΔ : biprod.inl ≫ Δ = biproduct.map (fun i ↦ Q.map ((c i).ι.app 0) ≫ (e i).hom))
    (hΓ : flatInDegree R d Γ)
    (ht : ∀ i j, (flatInDegree R d).trW (Q.map ((D i).map (homOfLE (Nat.le_succ j))))) :
    flatInDegree R d W ∧
      (ShortComplex.mk ((H d).map α) ((H d).map Δ)
        (by rw [← Functor.map_comp, show α ≫ Δ = 0 from comp_distTriang_mor_zero₁₂ _ hT,
          Functor.map_zero])).ShortExact ∧
      ∀ i j, flatInDegree R d (Q.obj ((D i).obj j)) ∧
        ((H d).map (Q.map ((c i).ι.app j) ≫ (e i).hom)).hom.IsPure ∧
        ∀ ⦃k⦄ (f : j ⟶ k), ((H d).map (Q.map ((D i).map f))).hom.IsPure := by
  obtain ⟨hw, hm, hs⟩ := flatInDegree_torus_of_comparison hT hΔ hΓ
    (trW_of_layers hc e ht 0)
  refine ⟨hw, hs, fun i j ↦ ?_⟩
  obtain ⟨hv, hp, _⟩ := (hc i).flatInDegree_stages_of_succ (ht i)
    ((flatInDegree R d).prop_of_iso (e i).symm hw) ((hm i).isZero_homology _ (by lia)) j
  have hv' := hv.isZero_homology (d + 1) (by lia)
  refine ⟨hv, ?_,
    fun _ f ↦ flatInDegree.isPure_homologyMap
      (flatInDegree.trW_map_of_succ f (fun m _ _ ↦ ht i m)) hv'⟩
  rw [Functor.map_comp, ModuleCat.hom_comp]
  refine LinearMap.IsPure.comp ?_ hp
  apply LinearMap.isPure_of_comp_eq_id (g := ((H d).map (e i).inv).hom)
  simp [← ModuleCat.hom_comp, ← Functor.map_comp]

end Sequences

end QPainleve.ToricQConnection
