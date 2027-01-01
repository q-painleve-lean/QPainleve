/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Expansion.Joint
public import QPainleve.RingTheory.LaurentSeries.PrincipalParts.BaseChange
import QPainleve.ToricQConnection.Cyclic.Flag.Span
import TauCeti.LinearAlgebra.Span.ScalarTower
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Detecting coefficient extension on joint bounds of cyclic flags

At any degrees the preimage cut out by the transported flags is generated
by sections satisfying the original conditions. The restricted map
exhibits scalar extension. Conversely, if the new expansions also span
and are stable under the coordinate, one joint bound detects generation
at the corresponding stage in each factor.
-/

public section

open scoped PowerSeries LaurentSeries Pointwise
open TauCeti TauCeti.LaurentSeries QPainleve.LaurentSeries Submodule

namespace QPainleve.ToricQConnection.CyclicEndFlag

variable {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S] [Finite ι]
    {M N : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, AddCommGroup (N i)]
    [∀ i, Module R (M i)] [∀ i, Module R⟦X⟧ (M i)] [∀ i, Module R⸨X⸩ (M i)]
    [∀ i, IsScalarTower R R⟦X⟧ (M i)] [∀ i, IsScalarTower R⟦X⟧ R⸨X⸩ (M i)]
    [∀ i, Module S (N i)] [∀ i, Module S⸨X⸩ (N i)]
    [∀ i, Module R⟦X⟧ (N i)] [∀ i, Module S⟦X⟧ (N i)]
    [∀ i, IsScalarTower S S⟦X⟧ (N i)]
    [∀ i, IsScalarTower R⟦X⟧ S⟦X⟧ (N i)] [∀ i, IsScalarTower S⟦X⟧ S⸨X⸩ (N i)]
    {W W' : Type*} [AddCommGroup W] [Module R W] [AddCommMonoid W']
    [Module R W'] [Module S W'] [IsScalarTower R S W']
    {p : ι → Rˣ} {q : ι → Sˣ} {F : ∀ i, M i ≃ₗ[R] M i} {G : ∀ i, N i ≃ₗ[S] N i}
    {m r : ι → ℕ} {a : ι → ℤ}
    {t : ∀ i, Fin (r i) → R} {d : ∀ i, Fin (r i) → ℕ}
    {t' : ∀ i, Fin (r i) → S} {d' : ∀ i, Fin (r i) → ℕ}
    {L : ∀ i, ProjectiveLattice R⟦X⟧ R⸨X⸩ (M i)}
    {L' : ∀ i, ProjectiveLattice S⟦X⟧ S⸨X⸩ (N i)}
    (D : ∀ i, CyclicEndFlag (p i) (F i) (m i) (a i) (t i) (d i) (L i))
    (E : ∀ i, CyclicEndFlag (q i) (G i) (m i) (a i) (t' i) (d' i) (L' i))
    {i : W →ₗ[R] W'} {f : ∀ l, M l →ₗ[R⟦X⟧] N l}
    {j : W →ₗ[R] ∀ l, M l} {j' : W' →ₗ[S] ∀ l, N l}
    (hi : IsBaseChange S i) (hf : ∀ l, IsBaseChange S⟦X⟧ (f l))
    (h : ∀ w l, j' (i w) l = f l (j w l))
    (hz : (unitX : R⸨X⸩ˣ) • Set.range j = Set.range j)
    (hj : span R⸨X⸩ (Set.range j) = ⊤)
    (hF : ∀ l x, f l (F l x) = G l (f l x))
    (k : ι → ℤ) (s : ∀ l, Fin (r l + 1))

local notation "lat(" D "," l ")" =>
  ProjectiveLattice.toSubmodule (lattice (D l) (k l) (s l))
local notation "st(" D "," l ")" => ProjectiveLattice.toSubmodule (stage (D l) (s l))

omit [Finite ι] in
include hF in
private theorem span_image_translate_iff (l : ι) :
    span S⟦X⟧ (f l '' lat(D,l)) = lat(E,l) ↔ span S⟦X⟧ (f l '' st(D,l)) = st(E,l) := by
  have := IsScalarTower.to₁₃₄ R R⟦X⟧ R⸨X⸩ (M l)
  have := IsScalarTower.to₁₃₄ S S⟦X⟧ S⸨X⸩ (N l)
  apply (D l).span_image_lattice_eq_iff (E l) _ (hF l)
  intro x
  rw [← coordinate_apply, ← coordinate_apply, coordinate_apply_eq_X_smul,
    coordinate_apply_eq_X_smul, map_smul, ← algebraMap_smul S⟦X⟧, PowerSeries.algebraMap_X]

include hi hf h hz hj hF

/-- Extending each selected stage over power series extends the
simultaneous cut over the coefficients, at all integer degrees. -/
theorem jointPreimage_eq_span_image
    (hs : ∀ l, span S⟦X⟧ (f l '' st(D,l)) = st(E,l)) :
    jointPreimage E j' k s = span S (i '' jointPreimage D j k s) := by
  rw [jointPreimage_def, jointPreimage_def]
  exact hi.comap_pi_restrictScalars_eq_span_image hf h hz hj
    (fun l ↦ ((D l).lattice (k l) (s l)).span_eq_top)
    (fun l ↦ (span_image_translate_iff D E hF k s l).mpr (hs l))

/-- The coefficient comparison on the cut is an isomorphism after
tensoring. Its ambient map is the comparison on all sections. -/
theorem isBaseChange_jointPreimage
    (hs : ∀ l, span S⟦X⟧ (f l '' st(D,l)) = st(E,l))
    {g : jointPreimage D j k s →ₗ[R] jointPreimage E j' k s}
    (hg : ∀ w, (g w : W') = i w) : IsBaseChange S g := by
  revert hg g
  rw [jointPreimage_def, jointPreimage_def]
  intro g hg
  exact hi.restrict_comap_pi_of_projective hf h hz hj
    (fun l ↦ ((D l).lattice (k l) (s l)).span_eq_top)
    (fun l ↦ (span_image_translate_iff D E hF k s l).mpr (hs l)) hg

/-- When both expansion maps span and are stable under the local
coordinate, testing a single joint cut detects coefficient extension of
all selected stages, including intermediate steps. -/
theorem jointPreimage_eq_span_image_iff
    (hz' : (unitX : S⸨X⸩ˣ) • Set.range j' = Set.range j')
    (hj' : span S⸨X⸩ (Set.range j') = ⊤) :
    jointPreimage E j' k s = span S (i '' jointPreimage D j k s) ↔
      ∀ l, span S⟦X⟧ (f l '' st(D,l)) = st(E,l) := by
  refine ⟨fun he l ↦ ?_, jointPreimage_eq_span_image D E hi hf h hz hj hF k s⟩
  apply (span_image_translate_iff D E hF k s l).mp
  rw [← span_image_jointPreimage D hz hj k s l, ← span_image_jointPreimage E hz' hj' k s l,
    he, span_image_span]
  let e := (LinearMap.proj l).comp j'
  change _ = span S⟦X⟧ (e '' (span S (i '' jointPreimage D j k s) : Set W'))
  rw [span_image_span, Set.image_image, Set.image_image]
  simp only [e, LinearMap.comp_apply, LinearMap.proj_apply, h]

end QPainleve.ToricQConnection.CyclicEndFlag
