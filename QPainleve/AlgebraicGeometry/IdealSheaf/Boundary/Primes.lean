/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
public import TauCeti.AlgebraicGeometry.Scheme.CodimensionOnePoint
public import TauCeti.AlgebraicGeometry.Scheme.Normal

import Mathlib.Data.Set.Card
import QPainleve.AlgebraicGeometry.Morphisms.Modification.IsoLocus

/-!
# Boundary primes of ideal sheaves

Boundary primes are the codimension-one points in the support of an ideal sheaf.
-/

public section

open CategoryTheory Order TopologicalSpace
open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X Y : Scheme}

/-- The generic points of the prime divisors supported on a closed subscheme. -/
def boundaryPrimes (D : X.IdealSheafData) : Set X :=
  {x | x ∈ D.support ∧ Order.coheight x = 1}

/-- Boundary primes are the codimension-one points of the ambient scheme in the support. -/
@[simp]
theorem mem_boundaryPrimes {D : X.IdealSheafData} {x : X} :
    x ∈ D.boundaryPrimes ↔ x ∈ D.support ∧ Order.coheight x = 1 :=
  (Iff.rfl)

/-- The inclusion of boundary primes into the codimension-one points of the ambient scheme. -/
def boundaryPrimeEmbedding (D : X.IdealSheafData) :
    D.boundaryPrimes ↪ CodimensionOnePoint X where
  toFun p := ⟨p.val, (mem_boundaryPrimes.mp p.property).2⟩
  inj' _ _ h := Subtype.ext (congrArg (fun q : CodimensionOnePoint X ↦ (q : X)) h)

/-- The boundary prime and its image have the same underlying point. -/
@[simp]
theorem coe_boundaryPrimeEmbedding (D : X.IdealSheafData) (p : D.boundaryPrimes) :
    (D.boundaryPrimeEmbedding p : X) = p.val := (rfl)

/-- The image of the inclusion of boundary primes consists of the codimension-one points
in the support of the ideal sheaf. -/
theorem range_boundaryPrimeEmbedding (D : X.IdealSheafData) :
    Set.range D.boundaryPrimeEmbedding = {p : CodimensionOnePoint X | (p : X) ∈ D.support} := by
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    exact (mem_boundaryPrimes.mp q.property).1
  · intro hp
    exact ⟨⟨p.val, mem_boundaryPrimes.mpr ⟨hp, p.property⟩⟩, Subtype.ext rfl⟩

/-- A boundary prime lies in the closure of another boundary prime exactly when they agree. -/
@[simp]
theorem mem_support_vanishingIdeal_boundaryPrime_iff {D : X.IdealSheafData}
    (x y : D.boundaryPrimes) :
    x.val ∈ (vanishingIdeal (Closeds.mk (closure {y.val}) isClosed_closure)).support ↔ x = y := by
  simp only [← SetLike.mem_coe, coe_support_vanishingIdeal, Closeds.coe_mk]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ subset_closure (Set.mem_singleton _)⟩
  apply D.boundaryPrimeEmbedding.injective
  exact (CodimensionOnePoint.eq_of_specializes (x := D.boundaryPrimeEmbedding x)
    (y := D.boundaryPrimeEmbedding y)
    (specializes_iff_mem_closure.mpr (by simpa only [coe_boundaryPrimeEmbedding] using h))).symm

/-- A bijection from the boundary primes off one component to the target boundary primes
induces a numbering of the target primes by the remaining labels. -/
noncomputable def eraseBoundaryPrimeEquiv (D : X.IdealSheafData) {α : Type*} [DecidableEq α]
    {s : Finset α} (a : s ≃ D.boundaryPrimes) (j : s)
    {F : Y.IdealSheafData} {f : X ⟶ Y}
    (h : Set.BijOn f
      (D.boundaryPrimes \
        (vanishingIdeal (Closeds.mk (closure {(a j).val}) isClosed_closure)).support)
      F.boundaryPrimes) :
    (s.erase j.val : Finset α) ≃ F.boundaryPrimes := by
  let e := (Set.equivOfEq (Finset.coe_erase j.val s)).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter (fun x ↦ x ∈ s) (fun x ↦ x ∉ ({j.val} : Set α))).symm
  let b := a.subtypeEquiv (p := fun i ↦ i.val ∉ ({j.val} : Set α))
    (q := fun x ↦
      x.val ∉ (vanishingIdeal (Closeds.mk (closure {(a j).val}) isClosed_closure)).support)
    fun i ↦ by
      rw [Set.mem_singleton_iff, mem_support_vanishingIdeal_boundaryPrime_iff, a.injective.eq_iff]
      exact not_congr Subtype.ext_iff.symm
  let d := Equiv.subtypeSubtypeEquivSubtypeInter (fun x ↦ x ∈ D.boundaryPrimes)
    (fun x ↦ x ∉ (vanishingIdeal (Closeds.mk (closure {(a j).val}) isClosed_closure)).support)
  exact e.trans (b.trans (d.trans (h.equiv f)))

/-- The surviving label maps to the image of its original boundary prime. -/
@[simp]
theorem eraseBoundaryPrimeEquiv_apply_val (D : X.IdealSheafData) {α : Type*} [DecidableEq α]
    {s : Finset α} (a : s ≃ D.boundaryPrimes) (j : s)
    {F : Y.IdealSheafData} {f : X ⟶ Y}
    (h : Set.BijOn f
      (D.boundaryPrimes \
        (vanishingIdeal (Closeds.mk (closure {(a j).val}) isClosed_closure)).support)
      F.boundaryPrimes)
    (i : (s.erase j.val : Finset α)) :
    (D.eraseBoundaryPrimeEquiv a j h i).val =
      f (a ⟨i.val, (Finset.mem_erase.mp i.property).2⟩).val := (rfl)

/-- If the support is the union of closures of specified codimension-one points,
those points are exactly its boundary primes. -/
theorem boundaryPrimes_eq_range_of_iUnion_closure {ι : Type*} (D : X.IdealSheafData)
    (η : ι → CodimensionOnePoint X)
    (hD : (D.support : Set X) = ⋃ j, closure {(η j : X)}) :
    D.boundaryPrimes = Set.range fun j ↦ (η j : X) := by
  ext x
  rw [mem_boundaryPrimes]
  constructor
  · rintro ⟨hx, hc⟩
    have hx' : x ∈ ⋃ j, closure {(η j : X)} := hD ▸ hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx'
    have he : η j = (⟨x, hc⟩ : CodimensionOnePoint X) :=
      CodimensionOnePoint.eq_of_specializes (specializes_iff_mem_closure.mpr hj)
    exact ⟨j, congrArg Subtype.val he⟩
  · rintro ⟨j, rfl⟩
    have hj : (η j : X) ∈ (D.support : Set X) := by
      rw [hD]
      exact Set.mem_iUnion.mpr ⟨j, subset_closure (Set.mem_singleton _)⟩
    exact ⟨hj, (η j).property⟩

/-- A boundary covered by the closures of distinct codimension-one points has one
prime divisor per index. -/
theorem ncard_boundaryPrimes_eq_of_iUnion_closure {ι : Type*} (D : X.IdealSheafData)
    (η : ι → CodimensionOnePoint X) (hη : Function.Injective η)
    (hD : (D.support : Set X) = ⋃ j, closure {(η j : X)}) :
    D.boundaryPrimes.ncard = Nat.card ι := by
  rw [D.boundaryPrimes_eq_range_of_iUnion_closure η hD]
  exact Set.ncard_range_of_injective (Subtype.val_injective.comp hη)

/-- Ideal sheaves with identical support have the same boundary prime set. -/
theorem boundaryPrimes_eq_of_support_eq {D E : X.IdealSheafData} (h : D.support = E.support) :
    D.boundaryPrimes = E.boundaryPrimes := by
  simp only [boundaryPrimes, h]

/-- A scheme isomorphism matches the primes of a pulled-back boundary with their images. -/
noncomputable def boundaryPrimesEquivOfIso (D : Y.IdealSheafData) (e : X ≅ Y) :
    (D.comap e.hom).boundaryPrimes ≃ D.boundaryPrimes :=
  Set.BijOn.equiv e.hom (by
    have h (x : X) : e.hom x ∈ D.boundaryPrimes ↔ x ∈ (D.comap e.hom).boundaryPrimes := by
      rw [mem_boundaryPrimes, mem_boundaryPrimes, support_comap,
        coheight_eq_of_isOpenImmersion e.hom]
      rfl
    refine ⟨fun x hx ↦ (h x).mpr hx, e.hom.isOpenEmbedding.injective.injOn, ?_⟩
    intro y hy
    obtain ⟨x, rfl⟩ := e.hom.surjective y
    exact ⟨x, (h x).mp hy, rfl⟩)

/-- The prime correspondence of an isomorphism acts by the underlying point map. -/
@[simp]
theorem boundaryPrimesEquivOfIso_apply_val (D : Y.IdealSheafData) (e : X ≅ Y)
    (x : (D.comap e.hom).boundaryPrimes) :
    (D.boundaryPrimesEquivOfIso e x).val = e.hom x.val := (rfl)

/-- The inverse prime correspondence acts by the inverse point map. -/
@[simp]
theorem boundaryPrimesEquivOfIso_symm_apply_val (D : Y.IdealSheafData) (e : X ≅ Y)
    (y : D.boundaryPrimes) :
    ((D.boundaryPrimesEquivOfIso e).symm y).val = e.inv y.val := by
  have h := congrArg Subtype.val ((D.boundaryPrimesEquivOfIso e).apply_symm_apply y)
  rw [boundaryPrimesEquivOfIso_apply_val] at h
  rw [← h, ← Scheme.Hom.comp_apply, e.hom_inv_id]
  rfl

/-- Pullback along a scheme isomorphism preserves the number of boundary primes. -/
@[simp]
theorem ncard_boundaryPrimes_eq_of_iso (e : X ≅ Y) (D : Y.IdealSheafData) :
    (D.comap e.hom).boundaryPrimes.ncard = D.boundaryPrimes.ncard :=
  Nat.card_congr (D.boundaryPrimesEquivOfIso e)

/-- Over a subset of the isomorphism locus, taking inverse images of points gives a
bijection on the boundary primes. -/
theorem bijOn_boundaryPrimes_comap_of_subset_isoLocus (D : X.IdealSheafData) (π : Y ⟶ X)
    {U : Set X} (hU : U ⊆ π.isoLocus) :
    Set.BijOn π ((D.comap π).boundaryPrimes ∩ π ⁻¹' U) (D.boundaryPrimes ∩ U) := by
  refine ⟨?_, π.injOn_preimage_isoLocus.mono (fun _ hy ↦ hU hy.2), ?_⟩
  · intro y hy
    obtain ⟨h, hc⟩ := mem_boundaryPrimes.mp hy.1
    rw [support_comap] at h
    exact ⟨mem_boundaryPrimes.mpr
      ⟨h, (π.coheight_eq_of_apply_mem_isoLocus (hU hy.2)).trans hc⟩, hy.2⟩
  · intro x hx
    obtain ⟨hxD, hxc⟩ := mem_boundaryPrimes.mp hx.1
    let W := π.isoLocus
    obtain ⟨y, hy⟩ := (π ∣_ W).surjective ⟨x, hU hx.2⟩
    have hxy : π ((π ⁻¹ᵁ W).ι y) = x := by
      rw [← Scheme.Hom.comp_apply, ← morphismRestrict_ι, Scheme.Hom.comp_apply, hy]
      rfl
    have hyU : π ((π ⁻¹ᵁ W).ι y) ∈ U := hxy.symm ▸ hx.2
    have hyD : π ((π ⁻¹ᵁ W).ι y) ∈ D.support := hxy.symm ▸ hxD
    refine ⟨_, ⟨mem_boundaryPrimes.mpr ⟨?_,
      (π.coheight_eq_of_apply_mem_isoLocus (hU hyU)).symm.trans (hxy.symm ▸ hxc)⟩, hyU⟩, hxy⟩
    simpa only [← SetLike.mem_coe, support_comap, Closeds.coe_preimage, Set.mem_preimage] using hyD

section Modification

variable (D : X.IdealSheafData) (π : Y ⟶ X)
  [IsIntegral X] [IsNormalScheme X] [IsLocallyNoetherian X] [IsReduced Y] [IsModification π]
  {B : Y.IdealSheafData} (hB : (D.comap π).support = B.support)

include hB in
private theorem bijOn_strictBoundaryPrimes :
    Set.BijOn π (B.boundaryPrimes ∩ π ⁻¹' (π.isoLocus : Set X)) D.boundaryPrimes := by
  have hsub : D.boundaryPrimes ⊆ (π.isoLocus : Set X) :=
    fun _ hx ↦ π.mem_isoLocus_of_coheight_eq_one (mem_boundaryPrimes.mp hx).2
  rw [← boundaryPrimes_eq_of_support_eq hB]
  simpa only [Set.inter_eq_left.mpr hsub] using
    D.bijOn_boundaryPrimes_comap_of_subset_isoLocus π (U := π.isoLocus) Set.Subset.rfl

local notation "E" => Set.BijOn.equiv π (D.bijOn_strictBoundaryPrimes π hB)

/-- Taking a strict transform embeds the boundary primes downstairs into the
codimension-one components of the inverse image upstairs. -/
noncomputable def strictBoundaryPrimeEmbedding : D.boundaryPrimes ↪ B.boundaryPrimes :=
  (E).symm.toEmbedding.trans
    ⟨Set.inclusion Set.inter_subset_left, Set.inclusion_injective Set.inter_subset_left⟩

@[simp]
theorem strictBoundaryPrimeEmbedding_apply_comp (x : D.boundaryPrimes) :
    π (D.strictBoundaryPrimeEmbedding π hB x).val = x.val :=
  congrArg Subtype.val ((E).apply_symm_apply x)

/-- A boundary prime upstairs is the strict transform precisely when it maps
to the specified boundary prime downstairs. -/
theorem strictBoundaryPrimeEmbedding_eq_iff (x : D.boundaryPrimes) (y : B.boundaryPrimes) :
    D.strictBoundaryPrimeEmbedding π hB x = y ↔ π y.val = x.val := by
  constructor
  · rintro rfl
    exact D.strictBoundaryPrimeEmbedding_apply_comp π hB x
  · intro h
    have hx := π.mem_isoLocus_of_coheight_eq_one (mem_boundaryPrimes.mp x.property).2
    have h' := D.strictBoundaryPrimeEmbedding_apply_comp π hB x
    exact Subtype.ext (π.injOn_preimage_isoLocus (Set.mem_preimage.mpr (h'.symm ▸ hx))
      (Set.mem_preimage.mpr (h.symm ▸ hx)) (h'.trans h.symm))

end Modification

/-- A boundary prime of the inverse image under a modification projects to a
boundary prime exactly when its image lies in the isomorphism locus. -/
theorem mem_boundaryPrimes_iff_mem_isoLocus_of_mem_boundaryPrimes_comap
    (D : X.IdealSheafData) (π : Y ⟶ X) [IsIntegral X] [IsNormalScheme X]
    [IsLocallyNoetherian X] [IsReduced Y] [IsModification π] {y : Y}
    (hy : y ∈ (D.comap π).boundaryPrimes) :
    π y ∈ D.boundaryPrimes ↔ π y ∈ π.isoLocus := by
  have h := D.bijOn_boundaryPrimes_comap_of_subset_isoLocus π
    (U := π.isoLocus) Set.Subset.rfl
  exact ⟨fun hp ↦ π.mem_isoLocus_of_coheight_eq_one (mem_boundaryPrimes.mp hp).2,
    fun hp ↦ (h.mapsTo (Set.mem_inter hy hp)).1⟩

/-- A boundary prime of the inverse image under a modification projects to the centre exactly
when its image is outside the original boundary primes. -/
theorem mem_centre_iff_notMem_boundaryPrimes_of_mem_boundaryPrimes_comap
    (D : X.IdealSheafData) (π : Y ⟶ X) [IsIntegral X] [IsNormalScheme X]
    [IsLocallyNoetherian X] [IsReduced Y] [IsModification π] {y : Y}
    (hy : y ∈ (D.comap π).boundaryPrimes) :
    π y ∈ π.centre ↔ π y ∉ D.boundaryPrimes := by
  rw [Scheme.Hom.centre_def, Set.mem_compl_iff, SetLike.mem_coe]
  exact not_congr (D.mem_boundaryPrimes_iff_mem_isoLocus_of_mem_boundaryPrimes_comap π hy).symm

/-- If a morphism is an isomorphism away from a point of coheight other than one,
its point map bijects the pulled-back boundary primes away from that point with the
original boundary primes. -/
theorem bijOn_boundaryPrimes_comap_off_point (D : X.IdealSheafData) (π : Y ⟶ X)
    {p : X} (hp : Order.coheight p ≠ 1) (hIso : ∀ x : X, x ≠ p → x ∈ π.isoLocus) :
    Set.BijOn π ((D.comap π).boundaryPrimes ∩ {y | π y ≠ p}) D.boundaryPrimes := by
  have hsub : D.boundaryPrimes ⊆ {x | x ≠ p} :=
    fun _ hx h ↦ hp (h ▸ (mem_boundaryPrimes.mp hx).2)
  have hpreimage : π ⁻¹' {x | x ≠ p} = {y | π y ≠ p} := (rfl)
  simpa only [Set.inter_eq_left.mpr hsub, hpreimage] using
    D.bijOn_boundaryPrimes_comap_of_subset_isoLocus (U := {x | x ≠ p}) π (fun _ ↦ hIso _)

/-- A modification identifies the source boundary primes that survive with the
boundary primes of the schematic image. -/
theorem bijOn_boundaryPrimes_map (B : Y.IdealSheafData) (π : Y ⟶ X)
    [IsIntegral X] [IsNormalScheme X] [IsLocallyNoetherian X] [IsReduced Y] [IsModification π] :
    Set.BijOn π (B.boundaryPrimes ∩ π ⁻¹' (B.map π).boundaryPrimes) (B.map π).boundaryPrimes := by
  have hiso : (B.map π).boundaryPrimes ⊆ π.isoLocus :=
    fun _ hy ↦ π.mem_isoLocus_of_coheight_eq_one (mem_boundaryPrimes.mp hy).2
  refine ⟨fun _ hx ↦ hx.2, π.injOn_preimage_isoLocus.mono (fun _ hx ↦ hiso hx.2), ?_⟩
  intro y hy
  have hsupport : ((B.map π).support : Set X) = π '' (B.support : Set Y) := by
    rw [support_map, Closeds.coe_closure, (π.isClosedMap _ B.support.isClosed).closure_eq]
  have hy' : y ∈ ((B.map π).support : Set X) := (mem_boundaryPrimes.mp hy).1
  rw [hsupport] at hy'
  obtain ⟨x, hx, rfl⟩ := hy'
  refine ⟨x, ⟨mem_boundaryPrimes.mpr ⟨hx, ?_⟩, hy⟩, rfl⟩
  exact (π.coheight_eq_of_apply_mem_isoLocus (hiso hy)).symm.trans (mem_boundaryPrimes.mp hy).2

end AlgebraicGeometry.Scheme.IdealSheafData
