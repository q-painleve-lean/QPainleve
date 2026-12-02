/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Fan.Boundary.Node
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import QPainleve.Geometry.Toric.BaseChange.Fan.Map

import QPainleve.Geometry.Toric.BaseChange.Projective
import QPainleve.Geometry.Toric.Fan.Boundary.Component
import QPainleve.Geometry.Toric.Fan.Ray
import QPainleve.Geometry.Toric.Fan.CyclicOrder.Basic
import QPainleve.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Pullback.Carrier

/-!
# Prestable toric boundaries

The reduced boundary of a complete regular rank-two fan is covered by split-node
charts. Its ray components meet along the cyclic ordering of the rays, and this
connectedness persists after field extension. For a proper toric surface these
facts provide the prestable curve needed for its normalization and boundary periods.
See [Stacks Project, §109.20](https://stacks.math.columbia.edu/tag/0E6S) for prestable
curves and [Gross, Hacking and Keel, §2](https://arxiv.org/html/1211.6367v5#S2)
for periods on the boundary cycle.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti.AlgebraicGeometry TensorProduct
open Scheme.IdealSheafData

namespace TauCeti.Toric.Fan

universe u

variable (k : Type u) [Field k] {N : Type u} {V : Type*}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i}

variable [Nonempty Φ.cones]

local notation "D" => Φ.toricBoundaryIdeal k inferInstance
local notation "boundaryMap" => subschemeι D ≫ (Φ.finiteFanSchemeToSpec k)

private theorem isConnected_preimage_range_boundaryComponentι (hΦ : Φ.IsRegular)
    (hdim : Module.finrank ℤ N = 2) (b : Module.Basis (Fin 2) ℤ N) (ρ : Φ.Ray)
    {K : Type u} [Field K] (p : Spec (.of K) ⟶ Spec (.of k))
    {Y : Scheme.{u}} {g : Y ⟶ (D).subscheme} {s : Y ⟶ Spec (.of K)}
    (sq : IsPullback g s boundaryMap p) :
    _root_.IsConnected (g ⁻¹' Set.range (ρ.boundaryComponentι k hΦ)) := by
  let j := ρ.boundaryComponentι k hΦ
  let t := ρ.orbitToComponent k hΦ hdim (b.detDualEquiv_self _) (ρ.surjective_detCharacter b)
  have hLaurent : IrreducibleSpace (PrimeSpectrum (LaurentPolynomial k)) := inferInstance
  have : Nonempty (Spec (.of (LaurentPolynomial k))) := hLaurent.toNonempty
  have : IsOpenImmersion t := ρ.isOpenImmersion_orbitToComponent k hΦ hdim _ _
  have : IsDominant t := isDominant_of_isOpenImmersion t
  have : GeometricallyIrreducible (t ≫ j ≫ boundaryMap) := by
    have ht := ρ.orbitToComponent_boundaryComponentι k hΦ hdim
      (b.detDualEquiv_self _) (ρ.surjective_detCharacter b)
    change t ≫ j = _ at ht
    have hs := ρ.orbitToBoundary_comp_finiteFanSchemeToSpec k hdim
      (b.detDualEquiv_self _) (ρ.surjective_detCharacter b)
    rw [← Category.assoc t j, ht, hs]
    exact geometricallyIrreducible_laurentSpec k
  have : GeometricallyIrreducible (j ≫ boundaryMap) :=
    GeometricallyIrreducible.of_comp_isDominant t _
  have : IrreducibleSpace (pullback j g : Scheme) :=
    GeometricallyIrreducible.irreducibleSpace_pullback_of_comp j boundaryMap sq
  rw [← Scheme.Pullback.range_snd j g, ← Set.image_univ]
  exact isConnected_univ.image _ (pullback.snd j g).continuous.continuousOn

/-- The reduced boundary of a complete regular rank-two fan is geometrically connected. -/
theorem geometricallyConnected_boundary (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)
    (hdim : Module.finrank ℤ N = 2) : GeometricallyConnected boundaryMap := by
  classical
  have := Φ.lattice.free
  have := Φ.lattice.finite
  let b : Module.Basis (Fin 2) ℤ N := hdim ▸ Module.finBasis ℤ N
  have : Nontrivial N := Module.nontrivial_of_finrank_eq_succ (n := 1) hdim
  have : Nonempty Φ.Ray := Φ.nonempty_ray_of_isComplete hc
  have : NeZero (Nat.card Φ.Ray) := ⟨Nat.card_pos.ne'⟩
  obtain ⟨u, ⟨-, hu⟩, -⟩ := Φ.existsUnique_cyclicRayNumbering b hΦ hc (Nonempty.some ‹_›)
  refine ⟨fun K _ p Y g s sq ↦ connectedSpace_iff_univ.mpr ?_⟩
  have : Surjective g := MorphismProperty.of_isPullback sq.flip inferInstance
  let A (j : ZMod (Nat.card Φ.Ray)) := g ⁻¹' Set.range ((u j).boundaryComponentι k hΦ)
  have hcover : (⋃ j, A j) = Set.univ := by
    simp only [A, ← Set.preimage_iUnion]
    rw [u.surjective.iUnion_comp (fun ρ ↦ Set.range (ρ.boundaryComponentι k hΦ)),
      iUnion_range_boundaryComponentι k hΦ, Set.preimage_univ]
  rw [← hcover]
  have hA (j : ZMod (Nat.card Φ.Ray)) : (A j ∩ A (j + 1)).Nonempty := by
    obtain ⟨-, σ, h₀, h₁⟩ := hu j
    simp only [A, ← Set.preimage_inter]
    exact (range_boundaryComponentι_inter_nonempty k hΦ σ h₀ h₁).preimage g.surjective
  rw [← ZMod.natCast_zmod_surjective.iUnion_comp A]
  exact IsConnected.iUnion_of_chain
    (fun n : ℕ ↦ isConnected_preimage_range_boundaryComponentι k hΦ hdim b (u n) p sq)
    (fun n ↦ by simpa only [Order.succ_eq_add_one, Nat.cast_add, Nat.cast_one] using hA n)

/-- The reduced boundary of a proper toric surface with a complete regular fan is
a prestable curve over the coefficient field. -/
theorem prestableFamily_boundary (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)
    (hdim : Module.finrank ℤ N = 2)
    [IsProper (Φ.finiteFanSchemeToSpec k)] :
    PrestableFamily ((D).subscheme ↘ Spec (.of k)) := by
  rw [over_eq_subschemeι_comp, Φ.finiteFanScheme_over k]
  exact {
    toIsProper := inferInstance
    toGeometricallyConnected := geometricallyConnected_boundary k hΦ hc hdim
    atWorstNodalOfRelativeDimensionOne :=
      atWorstNodalOfRelativeDimensionOne_toricBoundary k hΦ hc hdim }

end TauCeti.Toric.Fan

namespace TauCeti.Toric.Fan

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} (Φ : Fan i)

/-- The comparison of fan models carries the prestable toric boundary to the complex realization. -/
theorem prestableFamily_algebraicBoundary (hΦ : Φ.IsRegular) (hc : Φ.IsComplete)
    (hdim : Module.finrank ℤ N = 2) :
    PrestableFamily ((Φ.boundaryIdeal hc.nonempty_cones).subscheme ↘ Spec (.of ℂ)) := by
  let : Nonempty Φ.cones := hc.nonempty_cones
  have := Φ.lattice.free
  have := Φ.lattice.finite
  let : (Φ.finiteFanScheme ℂ).IsProjectiveOver ℂ :=
    Φ.isProjectiveOver_finiteFanScheme_of_isComplete ℂ hΦ hc (hdim ▸ Module.finBasis ℤ N)
  have : IsProper (Φ.finiteFanSchemeToSpec ℂ) := by
    rw [← Φ.finiteFanScheme_over ℂ]
    infer_instance
  let d := Φ.boundarySubschemeComplexIso hc.nonempty_cones
  apply (MorphismProperty.cancel_left_of_respectsIso (P := @PrestableFamily) d.hom _).mp
  rw [comp_over d.hom (Spec (.of ℂ))]
  exact Φ.prestableFamily_boundary ℂ hΦ hc hdim

end TauCeti.Toric.Fan
