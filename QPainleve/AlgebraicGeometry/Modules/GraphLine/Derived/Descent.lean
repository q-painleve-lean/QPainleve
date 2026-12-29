/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.SingleCore.ExactFunctor
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Zariski
public import TauCeti.AlgebraicGeometry.Modules.Derived.Restrict
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat

/-! # Local recognition of derived graph lines

Only the cohomology in the specified degree needs to be quasi-coherent for
fpqc detection. For an open cover even this hypothesis is unnecessary.
-/

public section

open TauCeti.AlgebraicGeometry
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules DerivedCategory

universe u w w'

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} [HasDerivedCategory.{w} X.Modules] (f : X ⟶ S)
    (n : ℤ) (K : Core (DerivedCategory X.Modules))

/-- A complex concentrated in degree `n` with a graph line as its cohomology
is the direct image of a line along a closed section, placed in degree `n`. -/
theorem singleCore_graphLineProperty_iff_exists_closed :
    f.graphLineProperty.singleCore n K ↔
      ∃ s : SplitEpi f, IsClosedImmersion s.section_ ∧ ∃ L : InvertibleSheaf S,
        Nonempty (K.of ≅ (singleFunctor X.Modules n).obj
          ((pushforward s.section_).obj L.obj)) := by
  rw [ObjectProperty.singleCore_iff_exists]
  constructor
  · rintro ⟨M, hM, ⟨e⟩⟩
    obtain ⟨s, hs, L, ⟨a⟩⟩ := (f.graphLineProperty_iff_exists_closed _).mp hM
    exact ⟨s, hs, L, ⟨e ≪≫ (singleFunctor _ n).mapIso a⟩⟩
  · rintro ⟨s, hs, L, e⟩
    exact ⟨_, (f.graphLineProperty_iff_exists_closed _).mpr ⟨s, hs, L, ⟨Iso.refl _⟩⟩, e⟩

/-- Fpqc detection for flat pullbacks of complexes. Flatness of the
projections on the ambient schemes suffices. -/
theorem singleCore_graphLineProperty_iff_of_mem_fpqcTopology
    [((homologyFunctor X.Modules n).obj K.of).IsQuasicoherent]
    {I : Type*} {T Y : I → Scheme.{u}}
    [∀ i, HasDerivedCategory.{w'} (Y i).Modules]
    {g : ∀ i, T i ⟶ S} {p : ∀ i, Y i ⟶ X} {q : ∀ i, Y i ⟶ T i}
    [∀ i, Flat (p i)] (H : ∀ i, IsPullback (p i) (q i) f (g i))
    (hg : Sieve.ofArrows T g ∈ Scheme.fpqcTopology S) :
    f.graphLineProperty.singleCore n K ↔
      ∀ i, (q i).graphLineProperty.singleCore n
        ((pullback (p i)).mapDerivedCategory.core.obj K) := by
  have : ((homologyFunctor X.Modules n).core.obj K).of.IsQuasicoherent :=
    inferInstanceAs (((homologyFunctor X.Modules n).obj K.of).IsQuasicoherent)
  have hp : Sieve.ofArrows Y p ∈ Scheme.fpqcTopology X :=
    Precoverage.mem_coverings_of_isPullback (J := Scheme.fpqcTopology.toPrecoverage) g hg f p q H
  exact ObjectProperty.singleCore_iff_of_jointlyFaithful n (fun i ↦ (q i).graphLineProperty)
    (jointlyFaithful_pullback_of_mem_fpqcTopology p hp) K
    (f.graphLineProperty_iff_of_mem_fpqcTopology _ H hg)

/-- The graph-line condition on an arbitrary complex can be checked after
derived restriction to a cover of the base by open immersions. -/
theorem singleCore_graphLineProperty_iff_of_isOpenCover_opensRange
    {I : Type*} {T Y : I → Scheme.{u}}
    [∀ i, HasDerivedCategory.{w'} (Y i).Modules]
    {g : ∀ i, T i ⟶ S} {p : ∀ i, Y i ⟶ X} {q : ∀ i, Y i ⟶ T i}
    [∀ i, IsOpenImmersion (g i)] [∀ i, IsOpenImmersion (p i)]
    (H : ∀ i, IsPullback (p i) (q i) f (g i))
    (hg : TopologicalSpace.IsOpenCover fun i ↦ (g i).opensRange) :
    f.graphLineProperty.singleCore n K ↔
      ∀ i, (q i).graphLineProperty.singleCore n ((p i).derivedRestrict.core.obj K) := by
  have hp := f.isOpenCover_opensRange_of_isPullback H hg
  have hj : JointlyFaithful fun i ↦ Scheme.Modules.restrictFunctor (p i) := by
    refine ⟨fun {M N a b} h ↦
      (jointlyFaithful_pullback_of_isOpenCover_opensRange p hp).map_injective fun i ↦ ?_⟩
    rw [← cancel_epi ((restrictFunctorIsoPullback (p i)).hom.app M),
      ← NatTrans.naturality, ← NatTrans.naturality, h i]
  refine ObjectProperty.singleCore_iff_of_jointlyFaithful n (fun i ↦ (q i).graphLineProperty)
    hj K ?_
  rw [f.graphLineProperty_iff_of_isOpenCover_opensRange _ H hg]
  exact forall_congr' fun i ↦ (q i).graphLineProperty.prop_iff_of_iso
    (Core.isoMk ((restrictFunctorIsoPullback (p i)).app _).symm)

end AlgebraicGeometry.Scheme.Hom
