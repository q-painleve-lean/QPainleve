/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Detection
public import QPainleve.AlgebraicGeometry.Modules.Pushforward.BaseChange.Fpqc
import TauCeti.AlgebraicGeometry.Sites.Fpqc

/-! # Fpqc detection of graph lines on proper support -/

public section

open CategoryTheory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u v

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S) (M : Core X.Modules)
    [M.of.IsQuasicoherent] (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M.of, U))
    {I : Type v} {T Y : I → Scheme.{u}}
    {g : ∀ i, T i ⟶ S} {p : ∀ i, Y i ⟶ X} {q : ∀ i, Y i ⟶ T i}

include hM

/-- On affine support the graph condition is fpqc local on the base.
Neither the family nor the individual testing maps need be flat a priori. -/
theorem graphLineProperty_iff_of_affine_support_of_mem_fpqcTopology
    [IsAffineHom ((M.of.annihilator hM).subschemeι ≫ f)]
    (H : ∀ i, IsPullback (p i) (q i) f (g i))
    (hg : Sieve.ofArrows T g ∈ Scheme.fpqcTopology S) :
    f.graphLineProperty M ↔ ∀ i, (q i).graphLineProperty ((pullback (p i)).core.obj M) := by
  refine ⟨fun h i ↦ (H i).graphLineProperty_pullback h, fun h ↦
    (f.graphLineProperty_iff M).mpr ⟨inferInstance, hM, inferInstance, ?_⟩⟩
  rw [← isVectorBundleOfRank_one,
    isVectorBundleOfRank_pushforward_iff_of_mem_fpqcTopology H hg M.of hM]
  intro i
  rw [isVectorBundleOfRank_one]
  exact (h i).isInvertible_pushforward

/-- For a finite type family with proper support, graph presentations
on an fpqc cover suffice. The support becomes finite before descending
the line, so no base change assumption on the direct image is needed. -/
theorem graphLineProperty_iff_of_mem_fpqcTopology
    [IsProper ((M.of.annihilator hM).subschemeι ≫ f)]
    (H : ∀ i, IsPullback (p i) (q i) f (g i))
    (hg : Sieve.ofArrows T g ∈ Scheme.fpqcTopology S) :
    f.graphLineProperty M ↔ ∀ i, (q i).graphLineProperty ((pullback (p i)).core.obj M) := by
  refine ⟨fun h i ↦ (H i).graphLineProperty_pullback h, fun h ↦ ?_⟩
  have : IsFinite ((M.of.annihilator hM).subschemeι ≫ f) := by
    apply f.isFinite_support_of_exists_graphLine M hM
    intro s
    obtain ⟨i, hi⟩ := TauCeti.AlgebraicGeometry.Scheme.jointlySurjective_of_mem_fpqcTopology hg s
    exact ⟨_, _, _, _, _, hi, H i, h i⟩
  exact (f.graphLineProperty_iff_of_affine_support_of_mem_fpqcTopology M hM H hg).mpr h

end AlgebraicGeometry.Scheme.Hom
