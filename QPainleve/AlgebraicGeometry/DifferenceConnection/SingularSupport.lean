/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.DifferenceConnection.Sections
public import TauCeti.AlgebraicGeometry.DifferenceConnection.SingularSupport

/-! # Detecting the singular support by sections -/

public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.RationalDifferenceConnection

open FiniteLocallyFreeSheaf

universe u

variable {X : Scheme.{u}} [IsIntegral X] {σ : X ≅ X}
    (A : RationalDifferenceConnection σ) {U V : X.Opens} [Nonempty U] [Nonempty V]

/-- Empty singular support characterizes the existence of a unique global
linear connection isomorphism on the given bundle. -/
theorem existsUnique_mapIso_eq_connectionIso_iff :
    (∃! d : A.bundle ≅ (FiniteLocallyFreeSheaf.pullback σ.hom).obj A.bundle,
      (genericFiber X).mapIso d = A.connectionIso) ↔
      A.singularSupport = ∅ := by
  rw [existsUnique_genericFiber_mapIso_eq_iff_forall_point, Set.eq_empty_iff_forall_notMem]
  exact forall_congr' fun x ↦ (connectionIso_map_localLattice_eq_iff_image_frobenius_eq A x).trans
    (A.notMem_singularSupport_iff x).symm

/-- Inside any prescribed nonempty open there is a nonempty affine
open on which all the shifts in a finite family are regular, with
regular inverses, and whose image lies in the prescribed source open. -/
theorem exists_isAffineOpen_disjoint_singularSupport {ι : Type*} [Finite ι]
    (E : ι → RationalDifferenceConnection σ) (U V : X.Opens) [Nonempty U] [Nonempty V] :
    ∃ W : X.Opens, Nonempty W ∧ IsAffineOpen W ∧ W ≤ V ∧ W ≤ σ.hom ⁻¹ᵁ U ∧
      ∀ i, Disjoint (W : Set X) (E i).singularSupport := by
  let D : X.Opens := ⟨(⋃ i, (E i).singularSupport)ᶜ,
    (isClosed_iUnion_of_finite fun i ↦ (E i).isClosed_singularSupport).isOpen_compl⟩
  have hd : genericPoint X ∈ D :=
    fun h ↦ by
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp h
      exact (E i).genericPoint_notMem_singularSupport hi
  have hx : genericPoint X ∈ V ⊓ σ.hom ⁻¹ᵁ U ⊓ D :=
    ⟨⟨Scheme.genericPoint_mem V, σ.hom.genericPoint_mem_preimage_iff.mpr
      (Scheme.genericPoint_mem U)⟩, hd⟩
  obtain ⟨W, hw, hxw, hle⟩ := exists_isAffineOpen_mem_and_subset hx
  obtain ⟨⟨hv, hu⟩, he⟩ := (and_congr_left' le_inf_iff).mp (le_inf_iff.mp hle)
  exact ⟨W, ⟨⟨_, hxw⟩⟩, hw, hv, hu, fun i ↦ Set.disjoint_left.mpr
    fun _ h h' ↦ he h (Set.mem_iUnion.mpr ⟨i, h'⟩)⟩

/-- Away from the singular support, the forward operator preserves the
local lattices, so `frobeniusSections` is defined. -/
theorem mapsTo_localLattice_of_disjoint {s : Set X} (hd : Disjoint s A.singularSupport)
    (x : X) (hx : x ∈ s) :
    Set.MapsTo A.toFrobeniusModule.obj.frobenius
      (A.bundle.localLattice (σ.hom x)) (A.bundle.localLattice x) :=
  Set.mapsTo_iff_image_subset.mpr ((A.notMem_singularSupport_iff x).mp
    (Set.disjoint_left.mp hd hx)).le

/-- A surjective shift on sections with the prescribed generic values rules out
singularities on the target affine open. No linearity assumption is needed. -/
theorem disjoint_singularSupport_of_semiconj (hV : IsAffineOpen V)
    (hUV : σ.hom ''ᵁ V = U) {f : Γ(A.bundle.obj, U) → Γ(A.bundle.obj, V)}
    (hs : Function.Surjective f)
    (he : ∀ s, A.bundle.sectionsToGenericFiber V (f s) =
      A.toFrobeniusModule.obj.frobenius (A.bundle.sectionsToGenericFiber U s)) :
    Disjoint (V : Set X) A.singularSupport := by
  refine Set.disjoint_left.mpr fun x hx ↦ (A.notMem_singularSupport_iff x).mpr ?_
  refine (image_range_sectionsToGenericFiber_eq_iff σ A.toFrobeniusModule.obj.frobenius
    A.frobenius_bijective.1 hV hUV).mp ?_ x hx
  rw [← Set.range_comp', ← funext he]
  exact hs.range_comp (A.bundle.sectionsToGenericFiber V)

variable (h : V ≤ σ.hom ⁻¹ᵁ U)

/-- On matching affine opens the singular support is empty on the
target precisely when the shift lifts to a semilinear bijection of
sections. The lift is unique. -/
theorem existsUnique_bijective_frobeniusSections_iff (hV : IsAffineOpen V)
    (hUV : σ.hom ''ᵁ V = U) :
    (∃! φ : Γ(A.bundle.obj, U) →ₛₗ[(σ.hom.appLE U V
      (by rw [← hUV, Scheme.Hom.preimage_image_eq])).hom] Γ(A.bundle.obj, V),
      Function.Bijective φ ∧ ∀ s, A.bundle.sectionsToGenericFiber V (φ s) =
        A.toFrobeniusModule.obj.frobenius (A.bundle.sectionsToGenericFiber U s)) ↔
      Disjoint (V : Set X) A.singularSupport := by
  rw [existsUnique_bijective_semilinear_sections_iff σ.hom _ _ A.frobenius_bijective.1,
    image_range_sectionsToGenericFiber_eq_iff σ _ A.frobenius_bijective.1 hV hUV]
  simp only [A.notMem_singularSupport_iff, Set.disjoint_left, SetLike.mem_coe]

/-- On any corresponding pair of opens avoiding the singular support
on the target, the shift is a bijection. -/
theorem frobeniusSections_bijective_of_disjoint
    (hs : Set.SurjOn σ.hom V U) (hd : Disjoint (V : Set X) A.singularSupport) :
    Function.Bijective (A.frobeniusSections h (A.mapsTo_localLattice_of_disjoint hd)) :=
  ⟨A.frobeniusSections_injective _ _, A.frobeniusSections_surjective _ _ hs fun x hx ↦
    ((A.notMem_singularSupport_iff x).mp (Set.disjoint_left.mp hd hx)).ge⟩

variable
    (hA : ∀ x ∈ V, Set.MapsTo A.toFrobeniusModule.obj.frobenius
      (A.bundle.localLattice (σ.hom x)) (A.bundle.localLattice x))

/-- On corresponding affine opens, poles of the inverse are the sole
obstruction to surjectivity once the forward operator is regular. -/
theorem frobeniusSections_surjective_iff (hV : IsAffineOpen V)
    (hUV : σ.hom ''ᵁ V = U) :
    Function.Surjective (A.frobeniusSections h hA) ↔ Disjoint (V : Set X) A.singularSupport := by
  constructor
  · exact fun hs ↦ A.disjoint_singularSupport_of_semiconj hV hUV hs
      (A.sectionsToGenericFiber_frobeniusSections h hA)
  · intro hd
    have hs : Set.SurjOn σ.hom V U := by
      rw [← hUV]
      exact Set.surjOn_image _ _
    exact (A.frobeniusSections_bijective_of_disjoint h hs hd).2

end TauCeti.AlgebraicGeometry.RationalDifferenceConnection
