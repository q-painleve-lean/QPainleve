/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Subobject
public import QPainleve.Algebra.Category.ModuleCat.Pure
public import QPainleve.CategoryTheory.Subobject.Diagonal.Comparison
public import QPainleve.ToricQConnection.DerivedStages

import TauCeti.CategoryTheory.Triangulated.ExtensionClosed

/-!
# Global sections and the simultaneous quotient at the initial vertices

The comparison triangle has two prescribed restrictions. The vertices map
componentwise into the torus, and the torus maps by the negative diagonal.
In the supporting degree the resulting short exact sequence has flat last
term. Thus the comparison is still short exact after any extension of scalars.
The same is true of the simultaneous quotient sequence, with the subobjects
and the intersection computed over the new base.
-/

public section

open CategoryTheory Limits Pretriangulated DerivedCategory

universe w u v t

namespace QPainleve.ToricQConnection

/-- Use the carrier universe for the subobject lattice even when the ring is larger. -/
noncomputable local instance moduleSubobjectCompleteLattice
    {R : Type u} [CommRing R] {X : ModuleCat.{v} R} :
    CompleteLattice (Subobject X) := Subobject.instCompleteLattice.{v}

variable {ι : Type*} [Finite ι] {R : Type u} [CommRing R] {d : ℤ}
    [HasDerivedCategory.{w} (ModuleCat.{v} R)]
    {Γ W : DerivedCategory (ModuleCat.{v} R)}

local notation "H" => homologyFunctor (ModuleCat R) d

section Comparison

variable {M : ι → DerivedCategory (ModuleCat.{v} R)} {ρ : ∀ i, M i ⟶ W}
    {α : Γ ⟶ (⨁ M) ⊞ W} {Δ : (⨁ M) ⊞ W ⟶ ⨁ fun _ : ι ↦ W}
    {δ : (⨁ fun _ : ι ↦ W) ⟶ Γ⟦(1 : ℤ)⟧}
    (hT : Triangle.mk α Δ δ ∈ distTriang _)
    (hl : biprod.inl ≫ Δ = biproduct.map ρ)
    (hr : ∀ i, biprod.inr ≫ Δ ≫ biproduct.π _ i = -𝟙 W)
    (hΓ : flatInDegree R d Γ) (hρ : ∀ i, (flatInDegree R d).trW (ρ i))

local notation "U" => fun i ↦ imageSubobject (CategoryTheory.Functor.map H (ρ i))

include hT hl hr hΓ hρ

/-- A comparison triangle with flat defects identifies global sections
with the kernel of the simultaneous quotient and makes that quotient epic. -/
theorem shortExact_quotientDiagonal_of_comparison :
    ∃ z, (ShortComplex.mk ((H).map (α ≫ biprod.snd))
      (Subobject.quotientDiagonal (U)) z).ShortExact := by
  obtain ⟨_, hm₀, hs⟩ := flatInDegree_torus_of_comparison hT hl hΓ hρ
  have hm (i : ι) : Mono ((H).map (ρ i)) :=
    (ModuleCat.mono_iff_injective _).mpr
      (flatInDegree.isPure_homologyMap (hρ i) ((hm₀ i).isZero_homology _ (by lia))).injective
  rw [Functor.map_comp]
  exact (H).shortExact_quotientDiagonal_of_comparison hl hr hs

/-- The intersection of the images in a derived comparison triangle. -/
noncomputable def sectionsIsoIntersectionOfComparison :
    (H).obj Γ ≅ Subobject.underlying.obj (⨅ i, (U) i) :=
  have hs := (shortExact_quotientDiagonal_of_comparison hT hl hr hΓ hρ).choose_spec
  have := hs.mono_f
  hs.exact.iInfIsoOfExactQuotientDiagonal.{v}

@[reassoc (attr := simp)]
theorem sectionsIsoIntersectionOfComparison_hom_arrow :
    (sectionsIsoIntersectionOfComparison hT hl hr hΓ hρ).hom ≫ (⨅ i, (U) i).arrow =
      (H).map (α ≫ biprod.snd) := by
  simp [sectionsIsoIntersectionOfComparison]

variable {S : Type t} [CommRing S] (f : R →+* S)

local notation "B" => ModuleCat.extendScalars f
local notation "V" =>
  fun i ↦ imageSubobject (CategoryTheory.Functor.map B (CategoryTheory.Functor.map H (ρ i)))

/-- Purity preserves the comparison sequence and all component images
under arbitrary extension of scalars. -/
theorem shortExact_quotientDiagonal_extendScalars_of_comparison :
    ∃ z, (ShortComplex.mk ((B).map ((H).map (α ≫ biprod.snd)))
      (Subobject.quotientDiagonal (V)) z).ShortExact := by
  obtain ⟨hw, hm₀, hs⟩ := flatInDegree_torus_of_comparison hT hl hΓ hρ
  have hy : flatInDegree R d (⨁ fun _ : ι ↦ W) :=
    (flatInDegree R d).prop_of_isLimit_fan (biproduct.isLimit _) (fun _ ↦ hw)
  have ha := flatInDegree.isPure_homology hT hy (hΓ.isZero_homology _ (by lia))
  have hm (i : ι) : Mono (((H) ⋙ B).map (ρ i)) :=
    f.mono_extendScalars_of_isPure
      (flatInDegree.isPure_homologyMap (hρ i) ((hm₀ i).isZero_homology _ (by lia)))
  rw [Functor.map_comp, Functor.map_comp]
  refine ((H) ⋙ B).shortExact_quotientDiagonal_of_comparison hl hr (a := ((H) ⋙ B).map α)
    (w := by rw [← Functor.map_comp, show α ≫ Δ = 0 from comp_distTriang_mor_zero₁₂ _ hT,
      Functor.map_zero]) ?_
  exact hs.extendScalars_of_isPure f ha

/-- Recompute the intersection in the target of an arbitrary ring map. -/
noncomputable def extendScalarsSectionsIsoIntersectionOfComparison :
    (B).obj ((H).obj Γ) ≅ Subobject.underlying.obj (⨅ i, (V) i) :=
  have hs := (shortExact_quotientDiagonal_extendScalars_of_comparison hT hl hr hΓ hρ f).choose_spec
  have := hs.mono_f
  hs.exact.iInfIsoOfExactQuotientDiagonal.{max v t}

@[reassoc (attr := simp)]
theorem extendScalarsSectionsIsoIntersectionOfComparison_hom_arrow :
    (extendScalarsSectionsIsoIntersectionOfComparison hT hl hr hΓ hρ f).hom ≫ (⨅ i, (V) i).arrow =
      (B).map ((H).map (α ≫ biprod.snd)) := by
  simp [extendScalarsSectionsIsoIntersectionOfComparison]

end Comparison

variable {D : ι → ℕ ⥤ CochainComplex (ModuleCat.{v} R) ℤ}
    {c : ∀ i, Cocone (D i)}
    {α : Γ ⟶ (⨁ fun i ↦ Q.obj ((D i).obj 0)) ⊞ W}
    {Δ : (⨁ fun i ↦ Q.obj ((D i).obj 0)) ⊞ W ⟶ ⨁ fun _ : ι ↦ W}
    {δ : (⨁ fun _ : ι ↦ W) ⟶ Γ⟦(1 : ℤ)⟧}
    (hc : ∀ i, IsColimit (c i)) (e : ∀ i, Q.obj (c i).pt ≅ W)
    (hT : Triangle.mk α Δ δ ∈ distTriang _)
    (hl : biprod.inl ≫ Δ = biproduct.map (fun i ↦ Q.map ((c i).ι.app 0) ≫ (e i).hom))
    (hr : ∀ i, biprod.inr ≫ Δ ≫ biproduct.π _ i = -𝟙 W)
    (hΓ : flatInDegree R d Γ)
    (ht : ∀ i j, (flatInDegree R d).trW (Q.map ((D i).map (homOfLE (Nat.le_succ j)))))

local notation "ρ" i:arg =>
  CategoryTheory.Functor.map Q (NatTrans.app (Cocone.ι (c i)) 0) ≫ Iso.hom (e i)
local notation "U" => fun i ↦ imageSubobject (CategoryTheory.Functor.map H (ρ i))

include hc hT hl hr hΓ ht

/-- The diagonal at the initial vertices is epic with kernel given by
cohomology of the global sections via the torus projection. -/
theorem shortExact_quotientDiagonal_of_layers :
    ∃ z, (ShortComplex.mk ((H).map (α ≫ biprod.snd))
      (Subobject.quotientDiagonal (U)) z).ShortExact :=
  shortExact_quotientDiagonal_of_comparison hT hl hr hΓ (trW_of_layers hc e ht 0)

/-- Global sections as the intersection of the initial vertices. -/
noncomputable def sectionsIsoIntersection :
    (H).obj Γ ≅ Subobject.underlying.obj (⨅ i, (U) i) :=
  sectionsIsoIntersectionOfComparison hT hl hr hΓ (trW_of_layers hc e ht 0)

@[reassoc (attr := simp)]
theorem sectionsIsoIntersection_hom_arrow :
    (sectionsIsoIntersection hc e hT hl hr hΓ ht).hom ≫ (⨅ i, (U) i).arrow =
      (H).map (α ≫ biprod.snd) := by
  simp [sectionsIsoIntersection]

variable {S : Type t} [CommRing S] (f : R →+* S)

local notation "B" => ModuleCat.extendScalars f
local notation "V" =>
  fun i ↦ imageSubobject (CategoryTheory.Functor.map B (CategoryTheory.Functor.map H (ρ i)))

/-- The simultaneous quotient remains epic with the base changed sections
as kernel. No flatness assumption is imposed on the ring map. -/
theorem shortExact_quotientDiagonal_extendScalars_of_layers :
    ∃ z, (ShortComplex.mk ((B).map ((H).map (α ≫ biprod.snd)))
      (Subobject.quotientDiagonal (V)) z).ShortExact :=
  shortExact_quotientDiagonal_extendScalars_of_comparison hT hl hr hΓ
    (trW_of_layers hc e ht 0) f

/-- Scalar extension of the global sections identifies canonically with
the intersection recomputed inside the new ambient module. -/
noncomputable def extendScalarsSectionsIsoIntersection :
    (B).obj ((H).obj Γ) ≅ Subobject.underlying.obj (⨅ i, (V) i) :=
  extendScalarsSectionsIsoIntersectionOfComparison hT hl hr hΓ (trW_of_layers hc e ht 0) f

@[reassoc (attr := simp)]
theorem extendScalarsSectionsIsoIntersection_hom_arrow :
    (extendScalarsSectionsIsoIntersection hc e hT hl hr hΓ ht f).hom ≫ (⨅ i, (V) i).arrow =
      (B).map ((H).map (α ≫ biprod.snd)) := by
  simp [extendScalarsSectionsIsoIntersection]

end QPainleve.ToricQConnection
