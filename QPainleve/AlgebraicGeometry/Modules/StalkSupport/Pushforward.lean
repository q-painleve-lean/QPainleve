/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Stalk
import TauCeti.AlgebraicGeometry.Modules.Stalk.Pushforward
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
import TauCeti.AlgebraicGeometry.Modules.Restriction.Stalk

/-! # Stalk support and direct images along inducing maps -/

public noncomputable section

universe u

open CategoryTheory TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}}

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

/-- Pushing a line along a closed embedding of underlying spaces
gives a module supported on its entire image. -/
theorem stalkSupport_eq_range {M : Y.Modules} (i : X ⟶ Y)
    (hi : Topology.IsClosedEmbedding i) (L : InvertibleSheaf X)
    (e : M ≅ (pushforward i).obj L.obj) :
    M.stalkSupport = Set.range i := by
  rw [stalkSupport_eq_of_iso e, stalkSupport_pushforward i hi,
    stalkSupport_eq_univ_of_isInvertible, Set.image_univ]

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Hom

open CategoryTheory.Limits AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} {U : X.Opens}

/-- Where the pushforward vanishes, no point of the stalk support can map. -/
theorem image_stalkSupport_subset_compl_of_isZero_restrict_pushforward (i : Y ⟶ X)
    (hi : Topology.IsInducing i.base) (M : Y.Modules)
    (h : IsZero (((pushforward i).obj M).restrict U.ι)) :
    i '' M.stalkSupport ⊆ (U : Set X)ᶜ := by
  rintro _ ⟨y, hM, rfl⟩ hy
  have := mem_stalkSupport.mp hM
  have hn := (stalkPushforwardₛₗ_bijective i M y hi).surjective.nontrivial
  have hs := (isZero_iff_forall_subsingleton_stalk _).mp h ⟨i y, hy⟩
  exact not_nontrivial_iff_subsingleton.mpr hs
    ((restrictStalkAddEquiv U.ι _ ⟨i y, hy⟩).toEquiv.nontrivial_congr.mpr hn)

end AlgebraicGeometry.Scheme.Hom
