/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Gluing
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.BaseChange.Equivalence
public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Preimmersion.Fpqc

/-!
# Fpqc detection of graph lines

Local graph presentations determine a single closed section. Restricting the
ambient module to this section recovers a line. The adjunction unit then
recovers the ambient module, without assuming properness of its support.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S) (M : Core X.Modules)

/-- The graph-line condition on a quasi-coherent module is fpqc local on the base.
Finite type, proper support and flatness over the base all follow from the local
presentations, even if the ambient scheme is not separated over the base. -/
theorem graphLineProperty_iff_of_mem_fpqcTopology [M.of.IsQuasicoherent]
    {I : Type*} {T Y : I → Scheme.{u}}
    {g : ∀ i, T i ⟶ S} {p : ∀ i, Y i ⟶ X} {q : ∀ i, Y i ⟶ T i}
    (H : ∀ i, IsPullback (p i) (q i) f (g i))
    (hg : Sieve.ofArrows T g ∈ Scheme.fpqcTopology S) :
    f.graphLineProperty M ↔ ∀ i, (q i).graphLineProperty ((pullback (p i)).core.obj M) := by
  refine ⟨fun h i ↦ (H i).graphLineProperty_pullback h, fun h ↦ ?_⟩
  have he (i : I) := ((q i).graphLineProperty_iff_exists_closed _).mp (h i)
  choose s hs L e using he
  obtain ⟨t, ⟨ht, ht'⟩, -⟩ := M.of.existsUnique_section_of_local_iso_pushforward_line
    H hg s hs L (fun i ↦ (e i).some)
  have hp : Sieve.ofArrows Y p ∈ Scheme.fpqcTopology X := by
    rw [Sieve.ofArrows_eq_pullback_of_isPullback g H]
    exact Scheme.fpqcTopology.pullback_stable f hg
  have hL := mem_essImage_pushforward_line_iff_of_mem_fpqcTopology
    (fun i ↦ ((H i).isPullback_baseChangeSection t).flip) hp M
  rw [Functor.mem_essImage_core_iff] at hL
  obtain ⟨N, ⟨α⟩⟩ := hL.mpr fun i ↦ by
    rw [ht' i, Functor.mem_essImage_core_iff]
    exact ⟨L i, ⟨(e i).some.symm⟩⟩
  exact (f.graphLineProperty_iff_exists_closed M).mpr ⟨t, ht, N, ⟨α.symm⟩⟩

end AlgebraicGeometry.Scheme.Hom
