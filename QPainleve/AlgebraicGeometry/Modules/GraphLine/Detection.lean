/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Flat
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.BaseChange.Equivalence
import QPainleve.AlgebraicGeometry.Modules.StalkSupport.FiniteTest
import QPainleve.AlgebraicGeometry.Modules.Pushforward.FiniteSupport.Rank

/-! # Recognizing graph lines on a flat family

On proper support it suffices to find, above each point of the base,
one base change exhibiting a graph. Such tests need not be flat and
the sections and lines on them require no compatibility data.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u v

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S) (M : Core X.Modules)
    [M.of.IsQuasicoherent] (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M.of, U))
    [IsProper ((M.of.annihilator hM).subschemeι ≫ f)]

/-- A graph test above each point already forces finiteness of the
scheme-theoretic support, regardless of flatness of the family. -/
theorem isFinite_support_of_exists_graphLine
    (h : ∀ s : S, ∃ (T Y : Scheme.{u}) (g : T ⟶ S) (p : Y ⟶ X) (q : Y ⟶ T),
      s ∈ Set.range g ∧ IsPullback p q f g ∧ q.graphLineProperty ((pullback p).core.obj M)) :
    IsFinite ((M.of.annihilator hM).subschemeι ≫ f) := by
  apply M.of.isFinite_annihilator_comp_of_exists f hM
  intro s
  obtain ⟨T, Y, g, p, q, ⟨t, ht⟩, H, hq⟩ := h s
  exact ⟨T, Y, g, p, q, t, ht, H, hq.finiteSupportLocus_eq_univ.ge (Set.mem_univ t)⟩

include hM

/-- A flat family of finite type with proper support is a graph line
if each point is reached by some base change exhibiting a graph line. -/
theorem graphLineProperty_of_flat_of_exists (hf : M.of.IsFlatOver f)
    (h : ∀ s : S, ∃ (T Y : Scheme.{u}) (g : T ⟶ S) (p : Y ⟶ X) (q : Y ⟶ T),
      s ∈ Set.range g ∧ IsPullback p q f g ∧ q.graphLineProperty ((pullback p).core.obj M)) :
    f.graphLineProperty M := by
  have := f.isFinite_support_of_exists_graphLine M hM h
  refine (f.graphLineProperty_iff M).mpr ⟨inferInstance, hM, inferInstance, ?_⟩
  rw [← isVectorBundleOfRank_one]
  have := M.of.isFiniteType_of_finite_sections fun U hU ↦ hM ⟨U, hU⟩
  let i := (M.of.annihilator hM).subschemeι
  let e : M.of ≅ (pushforward i).obj ((pullback i).obj M.of) :=
    asIso ((pullbackPushforwardAdjunction i).unit.app M.of)
  apply isVectorBundleOfRank_pushforward_of_flat_of_exists f i e hf
  intro s
  obtain ⟨T, Y, g, p, q, hs, H, hq⟩ := h s
  refine ⟨T, Y, g, p, q, hs, H, ?_⟩
  rw [isVectorBundleOfRank_one]
  exact hq.isInvertible_pushforward

/-- Jointly surjective tests, including non-flat tests, detect graph lines
provided the original family is flat. -/
theorem graphLineProperty_iff_of_jointlySurjective
    {I : Type v} {T Y : I → Scheme.{u}}
    {g : ∀ i, T i ⟶ S} {p : ∀ i, Y i ⟶ X} {q : ∀ i, Y i ⟶ T i}
    (H : ∀ i, IsPullback (p i) (q i) f (g i))
    (hg : ∀ s : S, ∃ i, s ∈ Set.range (g i)) :
    f.graphLineProperty M ↔ M.of.IsFlatOver f ∧
      ∀ i, (q i).graphLineProperty ((pullback (p i)).core.obj M) := by
  refine ⟨fun h ↦ ⟨h.isFlatOver, fun i ↦ (H i).graphLineProperty_pullback h⟩,
    fun ⟨hf, h⟩ ↦ f.graphLineProperty_of_flat_of_exists M hM hf fun s ↦ ?_⟩
  obtain ⟨i, hi⟩ := hg s
  exact ⟨_, _, _, _, _, hi, H i, h i⟩

end AlgebraicGeometry.Scheme.Hom
