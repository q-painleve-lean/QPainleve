/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Subobject.Inf
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
public import TauCeti.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Fpqc
import TauCeti.CategoryTheory.Subobject.Limits
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Kernels
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Colimits

/-!
# Finite intersections of filtration steps under flat base change

A pullback-preserving functor carries finite intersections of subobjects to
intersections of their images. For sheaves of modules this applies to any flat base
change, including at a window of Euler characteristic zero.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open CategoryTheory.Limits hiding pullback

universe u v w

namespace AlgebraicGeometry.Scheme.Modules

local notation "img" f:arg U:arg =>
  imageSubobject (CategoryTheory.Functor.map (pullback f) (Subobject.arrow U))

section Flat

variable {Y T : Scheme.{u}} {M : Y.Modules} {I : Type v} [Finite I]
    (f : T ⟶ Y) [Flat f] (U : I → Subobject M)

/-- Flat base change preserves finite intersections, including the empty one. -/
theorem pulled_iInf_of_flat :
    img f (⨅ i, U i) = ⨅ i, img f (U i) := by
  let := Fintype.ofFinite I
  have h := map_finset_inf ((pullback f).subobjectInfTopHom M) Finset.univ U
  rw [Finset.inf_univ_eq_iInf, Finset.inf_univ_eq_iInf] at h
  simpa only [imageSubobject_mono, Functor.subobjectInfTopHom_apply,
    Function.comp_def] using h

/-- Identify the pulled back intersection with the recomputed intersection under
flat base change. -/
def pulledInfIsoOfFlat :
    (pullback f).obj (⨅ i, U i : Subobject M) ≅
      (⨅ i, img f (U i) : Subobject ((pullback f).obj M)) :=
  Subobject.isoOfMkEq ((pullback f).map (⨅ i, U i).arrow) _ (by
    rw [← pulled_iInf_of_flat, imageSubobject_mono])

/-- The comparison induces the original inclusion under base change. -/
@[reassoc (attr := simp)]
theorem pulledInfIsoOfFlat_hom_arrow :
    (pulledInfIsoOfFlat f U).hom ≫ (⨅ i, img f (U i)).arrow =
      (pullback f).map (⨅ i, U i).arrow := by
  unfold pulledInfIsoOfFlat
  apply Subobject.ofMkLE_arrow

end Flat

section Quasicoherent

variable {Y : Scheme.{u}} {M : Y.Modules} {I : Type v}

/-- A finite intersection of quasi-coherent submodules of a quasi-coherent module is
quasi-coherent. It is the kernel of the map to the product of the quotients. -/
theorem isQuasicoherent_iInf_subobject [M.IsQuasicoherent] [Finite I]
    (U : I → Subobject M) (h : ∀ i, (U i : Y.Modules).IsQuasicoherent) :
    ((⨅ i, U i : Subobject M) : Y.Modules).IsQuasicoherent := by
  let Q := fun i ↦ cokernel (U i).arrow
  have hQ : ∀ i, (Q i).IsQuasicoherent := fun i ↦ isQuasicoherent_cokernel (U i).arrow
  have hp : (∏ᶜ Q).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso
      ((biproduct.isoCoproduct Q).symm ≪≫ biproduct.isoProduct Q) (isQuasicoherent_sigma Q)
  rw [isGLB_iInf.unique (Subobject.isGLB_kernelSubobject_piLift_of_isNormalMonoCategory U)]
  let φ := Pi.lift fun i ↦ cokernel.π (U i).arrow
  exact (SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso
    (kernelSubobjectIso φ).symm (isQuasicoherent_kernel φ)

/-- A quasi-coherent module is a vector bundle of rank `n` if and only if it is so on
each member of an fpqc covering family. -/
theorem isVectorBundleOfRank_iff_forall_pullback_of_mem_fpqcTopology
    {S : I → Scheme.{u}} (p : ∀ i, S i ⟶ Y)
    (hp : Sieve.ofArrows S p ∈ Scheme.fpqcTopology Y) (M : Y.Modules)
    [M.IsQuasicoherent] (n : ℕ) :
    isVectorBundleOfRank Y n M ↔
      ∀ i, isVectorBundleOfRank (S i) n ((pullback (p i)).obj M) := by
  refine ⟨fun h i ↦ isVectorBundleOfRank_pullback (p i) h,
    fun h ↦ isVectorBundleOfRank_of_mem_fpqcTopology M hp ?_⟩
  intro T f hf
  rw [← Sieve.ofArrows.fac hf]
  exact (isVectorBundleOfRank T n).prop_of_iso
    ((pullbackComp (Sieve.ofArrows.h hf) (p (Sieve.ofArrows.i hf))).app M)
    (isVectorBundleOfRank_pullback _ (h (Sieve.ofArrows.i hf)))

end Quasicoherent

variable {Y : Scheme.{u}} {M : Y.Modules} {I : Type v} [Finite I]
    (U : I → Subobject M) {ι : Type w} {S : ι → Scheme.{u}} (p : ∀ i, S i ⟶ Y)
    [∀ i, Flat (p i)] (hp : Sieve.ofArrows S p ∈ Scheme.fpqcTopology Y)

include hp

/-- Finite local freeness of a quasi-coherent intersection is detected on the
recomputed intersections over a flat fpqc covering family. -/
theorem isFiniteLocallyFree_iInf_iff [((⨅ i, U i : Subobject M) : Y.Modules).IsQuasicoherent] :
    isFiniteLocallyFree Y (⨅ i, U i : Subobject M) ↔
      ∀ j, isFiniteLocallyFree (S j) (⨅ i, img (p j) (U i) : Subobject _) := by
  rw [isFiniteLocallyFree_iff_forall_pullback_of_mem_fpqcTopology p hp]
  exact forall_congr' fun j ↦
    (isFiniteLocallyFree (S j)).prop_iff_of_iso (pulledInfIsoOfFlat (p j) U)

/-- The fixed-rank condition for a quasi-coherent intersection is detected on
the recomputed intersections over a flat fpqc covering family. -/
theorem isVectorBundleOfRank_iInf_iff [((⨅ i, U i : Subobject M) : Y.Modules).IsQuasicoherent]
    (n : ℕ) :
    isVectorBundleOfRank Y n (⨅ i, U i : Subobject M) ↔
      ∀ j, isVectorBundleOfRank (S j) n (⨅ i, img (p j) (U i) : Subobject _) := by
  rw [isVectorBundleOfRank_iff_forall_pullback_of_mem_fpqcTopology p hp]
  exact forall_congr' fun j ↦
    (isVectorBundleOfRank (S j) n).prop_iff_of_iso (pulledInfIsoOfFlat (p j) U)

end AlgebraicGeometry.Scheme.Modules
