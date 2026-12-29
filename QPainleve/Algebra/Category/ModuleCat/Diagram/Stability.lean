/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.Diagram.Intersection
public import QPainleve.LinearAlgebra.Quotient.Diagonal.Saturation
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Index stability on diagrams of vector spaces

A family of arrows into a common vertex gives the gluing map. Invariance
under the loops at the common vertex gives a largest lift. If each selected
arrow generates the maps into that vertex up to loops, the lift realizes
exactly the induced diagonal, including both finite defects.
-/

public section

open LinearMap Submodule Function

universe u

namespace CategoryTheory.Functor

variable {J K ι : Type*} [Category* J] {w : J} {j : ι → J}

local notation "P" X:arg p:arg => fun i ↦ LinearMap.range (ModuleCat.Hom.hom (Functor.map X (p i)))
local notation "G" Y:arg p:arg => (gluingDifference fun i ↦ ModuleCat.Hom.hom (Functor.map Y (p i)))

section Ring

variable [Ring K]
    (X : J ⥤ ModuleCat.{u} K) (p : ∀ i, j i ⟶ w)

variable {Y : J ⥤ ModuleCat.{u} K} (f : Y ⟶ X)

/-- For a saturated subdiagram, finite diagonal defects of its common
image give finite gluing defects, and the two indices agree. -/
theorem finite_and_index_gluingDifference_of_saturated
    [Mono (f.app w)] (hy : ∀ i, Injective (Y.map (p i)).hom)
    (hs : ∀ i, range (f.app (j i)).hom = (range (f.app w).hom).comap (X.map (p i)).hom)
    (S : Submodule K (X.obj w)) (he : range (f.app w).hom = S)
    [Module.Finite K (ker (LinearMap.pi fun i ↦ (((P X p) i).comap S.subtype).mkQ))]
    [Module.Finite K ((∀ i, S ⧸ ((P X p) i).comap S.subtype) ⧸
      range (LinearMap.pi fun i ↦ (((P X p) i).comap S.subtype).mkQ))] :
    Module.Finite K (ker (G Y p)) ∧ Module.Finite K ((ι → Y.obj w) ⧸ range (G Y p)) ∧
      (G Y p).index = diagonalIndex (P X p) S := by
  subst S
  let e := LinearEquiv.ofInjective (f.app w).hom
    ((ModuleCat.mono_iff_injective (f.app w)).mp inferInstance)
  let Q := fun i ↦ ((P X p) i).comap (range (f.app w).hom).subtype
  rw [Module.Finite.equiv_iff (kerGluingDifferenceEquiv _ hy),
    Module.Finite.equiv_iff (cokernelGluingDifferenceEquiv _),
    index_gluingDifference_of_injective _ hy, diagonalIndex_def]
  exact finite_and_index_pi_mkQ_of_equiv Q e
    (Q := fun i ↦ range (Y.map (p i)).hom)
    (fun i ↦ X.range_map_eq_comap_of_range_app_eq f (p i) (hs i))

/-- Conversely a saturated subdiagram with finite gluing defects
recovers both finite defects and the index of the induced diagonal. -/
theorem finite_and_index_diagonal_of_saturated
    [Mono (f.app w)]
    (hy : ∀ i, Injective (Y.map (p i)).hom)
    (hs : ∀ i, range (f.app (j i)).hom = (range (f.app w).hom).comap (X.map (p i)).hom)
    (S : Submodule K (X.obj w)) (he : range (f.app w).hom = S)
    [Module.Finite K (ker (G Y p))] [Module.Finite K ((ι → Y.obj w) ⧸ range (G Y p))] :
    Module.Finite K (ker (LinearMap.pi fun i ↦ (((P X p) i).comap S.subtype).mkQ)) ∧
      Module.Finite K ((∀ i, S ⧸ ((P X p) i).comap S.subtype) ⧸
        range (LinearMap.pi fun i ↦ (((P X p) i).comap S.subtype).mkQ)) ∧
      diagonalIndex (P X p) S = (G Y p).index := by
  subst S
  let e := LinearEquiv.ofInjective (f.app w).hom
    ((ModuleCat.mono_iff_injective (f.app w)).mp inferInstance)
  have := (Module.Finite.equiv_iff (kerGluingDifferenceEquiv _ hy)).mp
    (inferInstance : Module.Finite K (ker (G Y p)))
  have := (Module.Finite.equiv_iff (cokernelGluingDifferenceEquiv _)).mp
    (inferInstance : Module.Finite K ((ι → Y.obj w) ⧸ range (G Y p)))
  rw [index_gluingDifference_of_injective _ hy, diagonalIndex_def]
  apply finite_and_index_pi_mkQ_of_equiv (P Y p) e.symm
  intro i
  rw [X.range_map_eq_comap_of_range_app_eq f (p i) (hs i)]
  ext x
  change x.val ∈ range (X.map (p i)).hom ↔ (e (e.symm x)).val ∈ range (X.map (p i)).hom
  rw [e.apply_symm_apply]

end Ring

variable [DivisionRing K] (X : J ⥤ ModuleCat.{u} K) (p : ∀ i, j i ⟶ w)

local notation "A" => (fun g : w ⟶ w ↦ ModuleCat.Hom.hom (Functor.map X g))

/-- For monic selected arrows generating the maps to the common vertex
under loops, index stability tests exactly the monomorphisms of diagrams
saturated at the selected edges, with proper common image and finite
gluing cokernel. Finiteness for the induced diagonals is retained on
the right. Vertices may be infinite-dimensional. -/
theorem isIndexStable_iff_forall_mono
    (D : MorphismProperty J)
    (hd : ∀ ⦃k l : J⦄ (a : k ⟶ l), D a → ∀ b : k ⟶ w, ∃ c : l ⟶ w,
      X.map b = X.map a ≫ X.map c)
    (hq : ∀ i, Injective (X.map (p i)).hom)
    (hp : ∀ i (a : j i ⟶ w), ∃ g : w ⟶ w, X.map a = X.map (p i) ≫ X.map g) :
    IsIndexStable A (P X p) ↔ HasFiniteDiagonalDefects A (P X p) ∧
      ∀ (Z : J ⥤ ModuleCat.{u} K) (i : Z ⟶ X), Mono i → ¬ Surjective (i.app w).hom →
        (∀ ⦃k l : J⦄ (a : k ⟶ l), D a →
          range (i.app k).hom = (range (i.app l).hom).comap (X.map a).hom) →
        FiniteDimensional K ((ι → Z.obj w) ⧸ range (G Z p)) → (G Z p).index ≤ 0 := by
  have (l : ι) : Mono (X.map (p l)) := (ModuleCat.mono_iff_injective _).mpr (hq l)
  constructor
  · intro hs
    refine ⟨hs.finiteDefects, ?_⟩
    intro Z i hi hn _ hc
    exact hs.index_gluingDifference_nonpos ((ModuleCat.mono_iff_injective (i.app w)).mp
      inferInstance)
      (fun g ↦ (i.range_app_le_iInf_comap (w := w) le_rfl w).trans (iInf_le _ g))
      (fun l ↦ LinearMap.range_le_comap_range_of_comp_eq
        (congrArg ModuleCat.Hom.hom (i.naturality (p l))))
      (fun l ↦ (ModuleCat.mono_iff_injective _).mp (mono_of_mono_fac (i.naturality (p l)))) hn
  · rintro ⟨hf, ht⟩
    rw [isIndexStable_iff]
    intro S hb hs hv
    obtain ⟨hk, hc⟩ := hasFiniteDiagonalDefects_iff.mp hf S hb hs hv
    obtain ⟨Z, i, hi, he, hs', -⟩ := (X.invariant_iff_exists_saturated_subdiagram S).mp hv
    have hu (l : ι) : range (i.app (j l)).hom = (range (i.app w).hom).comap (X.map (p l)).hom :=
      hs' _ _ (p l) (hp l)
    obtain ⟨-, hcz, hi'⟩ :=
      X.finite_and_index_gluingDifference_of_saturated p i
        (fun l ↦ (ModuleCat.mono_iff_injective _).mp (mono_of_mono_fac (i.naturality (p l))))
        hu S he
    have hn : ¬ Surjective (i.app w).hom := fun h ↦ hs (he.symm.trans (range_eq_top.mpr h))
    exact ⟨hk, hc, hi'.symm.trans_le
      (ht Z i hi hn (fun _ _ a ha ↦ hs' _ _ a (hd a ha)) hcz)⟩

end CategoryTheory.Functor
