/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
import TauCeti.AlgebraicGeometry.Modules.Stalk.Pushforward

/-! # Stalk support of a line on a closed subscheme -/

public noncomputable section

universe u

open CategoryTheory TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}}

/-- Isomorphic modules have the same stalk support. -/
theorem stalkSupport_eq_of_iso {M N : X.Modules} (e : M ≅ N) :
    M.stalkSupport = N.stalkSupport :=
  Set.ext fun _ ↦ mem_stalkSupport.trans <|
    (Iff.intro (fun h ↦ e.hom.setOf_nontrivial_stalk_subset_of_mono h)
      (fun h ↦ e.hom.setOf_nontrivial_stalk_subset_of_epi h)).trans mem_stalkSupport.symm

/-- For a closed embedding of the underlying spaces, direct image
takes the support of any module to its set-theoretic image. -/
theorem stalkSupport_pushforward (i : X ⟶ Y) (hi : Topology.IsClosedEmbedding i)
    (M : X.Modules) :
    ((pushforward i).obj M).stalkSupport = i '' M.stalkSupport := by
  ext y
  by_cases hy : y ∈ Set.range i
  · obtain ⟨x, rfl⟩ := hy
    rw [hi.injective.mem_set_image, mem_stalkSupport, mem_stalkSupport]
    have h := stalkPushforwardₛₗ_bijective i M x hi.isInducing
    exact ⟨fun _ ↦ h.injective.nontrivial, fun _ ↦ h.surjective.nontrivial⟩
  · have := subsingleton_stalk_pushforward_of_notMem_closure_range i M
      (y := y) (by rwa [hi.isClosed_range.closure_eq])
    rw [mem_stalkSupport]
    exact iff_of_false (not_nontrivial_iff_subsingleton.mpr this)
      (fun h ↦ hy (Set.image_subset_range _ _ h))

/-- A line bundle is supported on the whole base, including in the
absence of a global trivialization. -/
@[simp] theorem stalkSupport_eq_univ_of_isInvertible (M : X.Modules)
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M] :
    M.stalkSupport = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  rw [mem_stalkSupport]
  exact (nonempty_linearEquiv_stalk_of_isInvertible M x).some.injective.nontrivial

/-- The support of a line on a closed subscheme is its entire image. -/
theorem stalkSupport_eq_range {M : Y.Modules} (i : X ⟶ Y) [IsClosedImmersion i]
    (L : InvertibleSheaf X) (e : M ≅ (pushforward i).obj L.obj) :
    M.stalkSupport = Set.range i := by
  rw [stalkSupport_eq_of_iso e, stalkSupport_pushforward i i.isClosedEmbedding,
    stalkSupport_eq_univ_of_isInvertible, Set.image_univ]

end AlgebraicGeometry.Scheme.Modules
