/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.CohomologySupport.Perfect
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.IsoLocus

/-!
# The relative isomorphism locus of a map of complexes

For a map with perfect cone on a scheme closed over the base, being an
isomorphism on stalks along one fibre is equivalent to being an isomorphism
over an affine neighborhood. The locus also works when only the support
of the cone has a model closed over the base.
-/

public noncomputable section

open scoped Topology
open CategoryTheory Limits Pretriangulated DerivedCategory

universe u w w' w''

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]
    {K L : DerivedCategory X.Modules}

variable {S : Scheme.{u}} (f : X ⟶ S) (φ : K ⟶ L)

/-- Base points at which the map on derived stalks is invertible
at every point of the fibre. -/
def derivedIsoLocus : Set S :=
  {s | ∀ x : X, f x = s →
    letI := HasDerivedCategory.standard (ModuleCat.{u} (X.presheaf.stalk x))
    IsIso ((linearStalkFunctor x).mapDerivedCategory.map φ)}

/-- Express the relative isomorphism locus by the stalkwise condition on each fibre. -/
theorem derivedIsoLocus_def :
    derivedIsoLocus f φ = {s | ∀ x : X, f x = s →
      letI := HasDerivedCategory.standard (ModuleCat.{u} (X.presheaf.stalk x))
      IsIso ((linearStalkFunctor x).mapDerivedCategory.map φ)} := (rfl)

@[simp] theorem mem_derivedIsoLocus {s : S} :
    s ∈ derivedIsoLocus f φ ↔ ∀ x : X, f x = s →
      letI := HasDerivedCategory.standard (ModuleCat.{u} (X.presheaf.stalk x))
      IsIso ((linearStalkFunctor x).mapDerivedCategory.map φ) := Iff.rfl

variable {φ} {Z : DerivedCategory X.Modules} {g : L ⟶ Z} {δ : Z ⟶ K⟦(1 : ℤ)⟧}
    (hT : Triangle.mk φ g δ ∈ distTriang _)

/-- Isomorphic arrows have the same relative isomorphism locus. -/
theorem derivedIsoLocus_eq_of_arrow_iso {K' L' : DerivedCategory X.Modules} {ψ : K' ⟶ L'}
    {S : Scheme.{u}} (p : X ⟶ S) (e : Arrow.mk φ ≅ Arrow.mk ψ) :
    derivedIsoLocus p φ = derivedIsoLocus p ψ := by
  ext s
  rw [mem_derivedIsoLocus, mem_derivedIsoLocus]
  refine forall_congr' fun x ↦ forall_congr' fun _ ↦ ?_
  let := HasDerivedCategory.standard (ModuleCat.{u} (X.presheaf.stalk x))
  exact Arrow.isIso_hom_iff_isIso_hom_of_isIso
    ((linearStalkFunctor x).mapDerivedCategory.mapArrow.map e.hom)

include hT in
/-- The excluded base points are exactly the image of the support of any cone. -/
theorem derivedIsoLocus_eq_compl_image :
    derivedIsoLocus f φ = (f '' cohomologySupport Z)ᶜ := by
  ext s
  rw [mem_derivedIsoLocus]
  refine ⟨fun h ⟨x, hx, he⟩ ↦ ?_, fun h x he ↦ ?_⟩
  · let := HasDerivedCategory.standard (ModuleCat.{u} (X.presheaf.stalk x))
    exact (notMem_cohomologySupport_obj₃_iff hT x).mpr (h x he) hx
  · let := HasDerivedCategory.standard (ModuleCat.{u} (X.presheaf.stalk x))
    exact (notMem_cohomologySupport_obj₃_iff hT x).mp fun hx ↦ h ⟨x, hx, he⟩

variable {T : Triangle (DerivedCategory X.Modules)}

/-- The connecting map is invertible over precisely the base points whose
fibre misses the support of the middle vertex. -/
theorem derivedIsoLocus_mor₃ {S : Scheme.{u}} (f : X ⟶ S) (hT : T ∈ distTriang _) :
    derivedIsoLocus f T.mor₃ = (f '' cohomologySupport T.obj₂)ᶜ := by
  have h : derivedIsoLocus f T.mor₃ =
      (f '' cohomologySupport (T.obj₂⟦(1 : ℤ)⟧))ᶜ :=
    derivedIsoLocus_eq_compl_image f (rot_of_distTriang _ (rot_of_distTriang _ hT))
  rwa [cohomologySupport_shift] at h

/-- Test the support condition along an arbitrary subset by the connecting map. -/
theorem subset_derivedIsoLocus_mor₃_iff (hT : T ∈ distTriang _) (D : Set X) :
    D ⊆ derivedIsoLocus (𝟙 X) T.mor₃ ↔ Disjoint D (cohomologySupport T.obj₂) := by
  rw [derivedIsoLocus_mor₃ _ hT]
  change D ⊆ (id '' cohomologySupport T.obj₂)ᶜ ↔ _
  rw [Set.image_id, Set.subset_compl_iff_disjoint_right]

@[simp] theorem derivedIsoLocus_eq_univ_iff (φ : K ⟶ L) :
    derivedIsoLocus f φ = Set.univ ↔ IsIso φ := by
  obtain ⟨Z, g, δ, hT⟩ := distinguished_cocone_triangle φ
  rw [derivedIsoLocus_eq_compl_image f hT, compl_eq_comm, Set.compl_univ,
    eq_comm (a := (∅ : Set S)), Set.image_eq_empty,
    cohomologySupport_eq_empty_iff]
  exact Triangle.isZero₃_iff_isIso₁ _ hT

include hT in
theorem isOpen_derivedIsoLocus_of_range {Y : Scheme.{u}} (i : Y ⟶ X)
    (hi : Set.range i = cohomologySupport Z) (hc : IsClosedMap (i ≫ f)) :
    IsOpen (derivedIsoLocus f φ) := by
  rw [derivedIsoLocus_eq_compl_image f hT, ← hi, ← Set.range_comp]
  exact hc.isClosed_range.isOpen_compl

include hT in
theorem isOpen_derivedIsoLocus_of_isPerfect_cone
    (hf : IsClosedMap f) (hZ : isPerfect X Z) :
    IsOpen (derivedIsoLocus f φ) := by
  rw [derivedIsoLocus_eq_compl_image f hT]
  exact (hf _ (isClosed_cohomologySupport hZ)).isOpen_compl

theorem isOpen_derivedIsoLocus (hf : IsClosedMap f) (hK : isPerfect X K) (hL : isPerfect X L) :
    IsOpen (derivedIsoLocus f φ) := by
  obtain ⟨Z, hZ, g, δ, hT⟩ :=
    ObjectProperty.distinguished_cocone_triangle (isPerfect X) φ hK hL
  exact isOpen_derivedIsoLocus_of_isPerfect_cone f hT hf hZ

/-- On a given base open, the stalkwise condition is equivalent to invertibility
of the restricted arrow. This equivalence has no finiteness assumption. -/
theorem subset_derivedIsoLocus_iff (φ : K ⟶ L) (V : S.Opens)
    [HasDerivedCategory.{w'} (f ⁻¹ᵁ V).toScheme.Modules] :
    (V : Set S) ⊆ derivedIsoLocus f φ ↔ IsIso ((f ⁻¹ᵁ V).ι.derivedRestrict.map φ) := by
  obtain ⟨Z, g, δ, hT⟩ := distinguished_cocone_triangle φ
  rw [derivedIsoLocus_eq_compl_image f hT]
  refine Iff.trans ?_
    (Triangle.isZero₃_iff_isIso₁ _ ((f ⁻¹ᵁ V).ι.derivedRestrict.map_distinguished _ hT))
  change _ ↔ IsZero ((f ⁻¹ᵁ V).ι.derivedRestrict.obj Z)
  rw [isZero_derivedRestrict_iff_disjoint_cohomologySupport, Scheme.Opens.range_ι,
    Hom.coe_preimage,
    Set.subset_compl_iff_disjoint_right, Set.disjoint_image_right]

theorem mem_derivedIsoLocus_iff_exists_affine
    {s : S} (ho : s ∈ derivedIsoLocus f φ → derivedIsoLocus f φ ∈ 𝓝 s) :
    s ∈ derivedIsoLocus f φ ↔ ∃ V : S.affineOpens, s ∈ V.val ∧
      letI := HasDerivedCategory.standard (f ⁻¹ᵁ V.val).toScheme.Modules
      IsIso ((f ⁻¹ᵁ V.val).ι.derivedRestrict.map φ) := by
  constructor
  · intro hs
    obtain ⟨_, ⟨V, hV, rfl⟩, hsV, hsub⟩ := S.isBasis_affineOpens.mem_nhds_iff.mp (ho hs)
    let := HasDerivedCategory.standard (f ⁻¹ᵁ V).toScheme.Modules
    exact ⟨⟨V, hV⟩, hsV, (subset_derivedIsoLocus_iff f φ V).mp hsub⟩
  · rintro ⟨V, hsV, hi⟩
    let := HasDerivedCategory.standard (f ⁻¹ᵁ V.val).toScheme.Modules
    exact (subset_derivedIsoLocus_iff f φ V.val).mpr hi hsV

/-- Formation of the relative isomorphism locus commutes with restriction
of the base to an open. -/
theorem derivedIsoLocus_derivedRestrict {T : Scheme.{u}} [HasDerivedCategory.{w'} Y.Modules]
    {p : Y ⟶ X} [IsOpenImmersion p] {q : Y ⟶ T} {b : T ⟶ S} (H : IsPullback p q f b)
    (φ : K ⟶ L) :
    derivedIsoLocus q (p.derivedRestrict.map φ) = b ⁻¹' derivedIsoLocus f φ := by
  obtain ⟨Z, g, δ, hT⟩ := distinguished_cocone_triangle φ
  have he : derivedIsoLocus q (p.derivedRestrict.map φ) =
      (q '' cohomologySupport (p.derivedRestrict.obj Z))ᶜ :=
    derivedIsoLocus_eq_compl_image q (p.derivedRestrict.map_distinguished _ hT)
  rw [he, derivedIsoLocus_eq_compl_image f hT, cohomologySupport_derivedRestrict,
    Scheme.image_preimage_eq_of_isPullback H, Set.preimage_compl]

open TauCeti.DerivedDeRham

/-- For a map of complexes of modules with perfect cone, derived residue fields
detect the stalkwise isomorphism locus of the associated sheaf map. -/
theorem derivedIsoLocus_mapDerivedCategory_tilde_map_of_isPerfect_cone {R : CommRingCat.{u}}
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w'} (Spec R).Modules]
    {M N P : DerivedCategory (ModuleCat.{u} R)} {a : M ⟶ N} {g : N ⟶ P} {δ : P ⟶ M⟦(1 : ℤ)⟧}
    (hT : Triangle.mk a g δ ∈ distTriang _) (hP : IsPerfect R P) :
    derivedIsoLocus (𝟙 (Spec R)) ((tilde.functor R).mapDerivedCategory.map a) =
      DerivedCategory.isoLocus a := by
  let F := (tilde.functor R).mapDerivedCategory
  have he : derivedIsoLocus (𝟙 (Spec R)) (F.map a) =
      ((𝟙 (Spec R) : Spec R ⟶ Spec R) '' cohomologySupport (F.obj P))ᶜ :=
    derivedIsoLocus_eq_compl_image _ (F.map_distinguished _ hT)
  rw [he, DerivedCategory.isoLocus_eq_vanishingLocus hT]
  change (id '' cohomologySupport ((tilde.functor R).mapDerivedCategory.obj P))ᶜ = _
  rw [Set.image_id, cohomologySupport_mapDerivedCategory_tilde_obj,
    ← P.compl_vanishingLocus_eq_iUnion_support hP]
  exact compl_compl P.vanishingLocus

/-- For associated perfect complexes on an affine scheme, the stalkwise
comparison locus is the one computed by derived residue fields. -/
theorem derivedIsoLocus_mapDerivedCategory_tilde_map {R : CommRingCat.{u}}
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w'} (Spec R).Modules]
    {M N : DerivedCategory (ModuleCat.{u} R)} (a : M ⟶ N)
    (hM : IsPerfect R M) (hN : IsPerfect R N) :
    derivedIsoLocus (𝟙 (Spec R)) ((tilde.functor R).mapDerivedCategory.map a) =
      DerivedCategory.isoLocus a := by
  obtain ⟨P, hP, g, δ, hT⟩ := ObjectProperty.distinguished_cocone_triangle (IsPerfect R) a hM hN
  exact derivedIsoLocus_mapDerivedCategory_tilde_map_of_isPerfect_cone hT hP

open TauCeti

variable {R : CommRingCat.{u}} [HasDerivedCategory.{w'} (Spec R).Modules]
    [HasDerivedCategory.{w''} (ModuleCat.{u} R)] {j : Spec R ⟶ X} [IsOpenImmersion j]
    {M N : DerivedCategory (ModuleCat.{u} R)} {a : M ⟶ N}
    {P : DerivedCategory (ModuleCat.{u} R)} {b : N ⟶ P} {c : P ⟶ M⟦(1 : ℤ)⟧}
    (hΔ : Triangle.mk a b c ∈ distTriang _) (hP : IsPerfect R P)
    (e : Arrow.mk ((tilde.functor R).mapDerivedCategory.map a) ≅
      Arrow.mk (j.derivedRestrict.map φ))

include hΔ hP e

/-- On an affine chart the comparison locus is computed by any model
whose cone is perfect. -/
theorem preimage_derivedIsoLocus_eq_isoLocus_of_isPerfect_cone :
    j ⁻¹' derivedIsoLocus (𝟙 X) φ = DerivedCategory.isoLocus a := by
  rw [← derivedIsoLocus_derivedRestrict _ (IsPullback.id_vert j),
    ← derivedIsoLocus_eq_of_arrow_iso _ e,
    derivedIsoLocus_mapDerivedCategory_tilde_map_of_isPerfect_cone hΔ hP]

/-- For a perfect cone, invertibility along the image of any affine test scheme
is equivalent to invertibility after derived base change. -/
theorem image_range_subset_derivedIsoLocus_iff_of_isPerfect_cone {A : Type u} [CommRing A]
    [HasDerivedCategory (ModuleCat.{u} A)] (f : R →+* A) :
    j '' Set.range (PrimeSpectrum.comap f) ⊆ derivedIsoLocus (𝟙 X) φ ↔
      IsIso ((derivedExtendScalars f).map a) := by
  rw [Set.image_subset_iff, preimage_derivedIsoLocus_eq_isoLocus_of_isPerfect_cone hΔ hP e]
  exact DerivedCategory.range_subset_isoLocus_iff_of_isPerfect_cone hΔ hP f

end AlgebraicGeometry.Scheme.Modules
