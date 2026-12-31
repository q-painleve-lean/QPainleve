/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Fpqc
public import QPainleve.AlgebraicGeometry.Morphisms.OpenImmersion.Basic
public import QPainleve.AlgebraicGeometry.Modules.Quasicoherent.OpenCover

/-! # Zariski descent for graph lines without prior quasi-coherence -/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- Descent for arbitrary modules along a family of open immersions
covering the base. Local presentations already force quasi-coherence. -/
theorem graphLineProperty_iff_of_isOpenCover_opensRange (M : Core X.Modules)
    {I : Type*} {T Y : I → Scheme.{u}}
    {g : ∀ i, T i ⟶ S} {p : ∀ i, Y i ⟶ X} {q : ∀ i, Y i ⟶ T i}
    [∀ i, IsOpenImmersion (g i)] (H : ∀ i, IsPullback (p i) (q i) f (g i))
    (hg : TopologicalSpace.IsOpenCover fun i ↦ (g i).opensRange) :
    f.graphLineProperty M ↔ ∀ i, (q i).graphLineProperty ((pullback (p i)).core.obj M) := by
  refine ⟨fun h i ↦ (H i).graphLineProperty_pullback h, fun h ↦ ?_⟩
  let 𝒰 : S.OpenCover := Scheme.Cover.mkOfCovers I T g (fun x ↦ hg.exists_mem x)
  have hc : Sieve.ofArrows T g ∈ Scheme.fpqcTopology S :=
    Scheme.zariskiTopology_le_fpqcTopology _ 𝒰.mem_grothendieckTopology
  have : ∀ i, IsOpenImmersion (p i) :=
    fun i ↦ MorphismProperty.of_isPullback (H i).flip inferInstance
  have hcov := f.isOpenCover_opensRange_of_isPullback H hg
  have : M.of.IsQuasicoherent :=
    (M.of.isQuasicoherent_iff_pullback_of_isOpenCover_opensRange p hcov).mpr
      fun i ↦ ((q i).graphLineProperty_iff _ |>.mp (h i)).choose
  exact (f.graphLineProperty_iff_of_mem_fpqcTopology M H hc).mpr h

end AlgebraicGeometry.Scheme.Hom
