/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Section
public import TauCeti.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.AlgebraicGeometry.Morphisms.RegularImmersion
import Mathlib.RingTheory.Regular.Flat
import TauCeti.RingTheory.MvPolynomial.RegularSequence
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# Regular immersions from sections of smooth morphisms

The étale coordinates of a smooth chart give a regular sequence on
an affine neighbourhood of the section, over an arbitrary base ring.
The length equals the relative dimension of the chart.
-/

public section

open CategoryTheory RingTheory.Sequence

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} {f : X ⟶ S} {s : S ⟶ X} {d : ℕ}

/-- A standard smooth chart of dimension `d` at a point of a quasi-compact
section gives `d` regular equations on an affine neighbourhood of that point. -/
theorem exists_isRegular_and_ker_ideal_eq_ofList (hs : s ≫ f = 𝟙 S)
    [QuasiCompact s] {y : S} (hchart : HasStandardSmoothChart f d (s y)) :
    ∃ V : X.affineOpens, s y ∈ V.val ∧ ∃ rs : List Γ(X, V), rs.length = d ∧
      IsRegular Γ(X, V) rs ∧ s.ker.ideal V = Ideal.ofList rs := by
  obtain ⟨W, V, hy, hx, e, _, φ, hφ, hmap, hker⟩ :=
    exists_affineOpen_etale_mvPolynomial_ker_eq s hs hchart
  let := (f.appLE W V e).hom.toAlgebra
  let := φ.toRingHom.toAlgebra
  have : Module.Flat (MvPolynomial (Fin d) Γ(S, W)) Γ(X, V) :=
    (RingHom.Etale.iff_flat_and_formallyUnramified.mp hφ).1
  let xs := (List.finRange d).map (MvPolynomial.X (R := Γ(S, W)))
  have hxs : Ideal.ofList xs = MvPolynomial.idealOfVars (Fin d) Γ(S, W) := by
    unfold xs
    rw [← List.ofFn_eq_map, Ideal.ofList_ofFn]
  have hI : s.ker.ideal V = Ideal.ofList (xs.map φ.toRingHom) := by
    rw [hmap, ← Ideal.map_ofList, hxs]
  refine ⟨V, hx, _, by simp [xs], ⟨?_, ?_⟩, hI⟩
  · exact (MvPolynomial.isWeaklyRegular_map_X (R := Γ(S, W)) (List.finRange d)
      (List.nodup_finRange d)).of_flat (S := Γ(X, V))
  · have : Nonempty W.val := ⟨⟨y, hy⟩⟩
    rw [Ideal.smul_eq_mul, Ideal.mul_top, ← hI, hker]
    exact (RingHom.ker_ne_top _).symm

/-- Every section of a smooth morphism of relative dimension `d` is a regular
immersion of codimension `d`, even when the morphism is not separated. -/
theorem isRegularImmersion_of_section [SmoothOfRelativeDimension d f] (hs : s ≫ f = 𝟙 S) :
    have := s.isImmersion_of_comp_eq_id hs
    s.IsRegularImmersion d := by
  have := s.isImmersion_of_comp_eq_id hs
  have hf : SmoothOfRelativeDimension d (s.coborderRange.ι ≫ f) :=
    IsZariskiLocalAtSource.comp ‹SmoothOfRelativeDimension d f› _
  have h : s.liftCoborder ≫ s.coborderRange.ι ≫ f = 𝟙 S := by
    rw [← Category.assoc, liftCoborder_ι, hs]
  rw [isRegularImmersion_iff, IdealSheafData.isLocallyRegular_iff]
  intro x hx
  rw [← SetLike.mem_coe, support_ker,
    s.liftCoborder.isClosedEmbedding.isClosed_range.closure_eq] at hx
  obtain ⟨y, rfl⟩ := hx
  exact exists_isRegular_and_ker_ideal_eq_ofList h
    (SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension
      (n := d) (f := s.coborderRange.ι ≫ f) (s.liftCoborder y))

end AlgebraicGeometry.Scheme.Hom
