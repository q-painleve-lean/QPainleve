/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Stalk.Linear
public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Basic
public import TauCeti.Algebra.Homology.DerivedCategory.TStructure
public import TauCeti.AlgebraicGeometry.Modules.Derived.Restrict
import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
import TauCeti.AlgebraicGeometry.Modules.Restriction.Stalk
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact

/-!
# Support of the cohomology sheaves of a complex

This is a set of points of the scheme, defined for arbitrary unbounded
objects. It detects vanishing on opens. For a morphism, the support of
a cone detects the failure of the morphism to be invertible on stalks.
-/

public noncomputable section

open CategoryTheory Limits Pretriangulated DerivedCategory

universe u w w' w''

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]
    {K L : DerivedCategory X.Modules}

/-- The union of the stalk supports of the cohomology sheaves. -/
def cohomologySupport (K : DerivedCategory X.Modules) : Set X :=
  ⋃ i : ℤ, ((homologyFunctor X.Modules i).obj K).stalkSupport

theorem cohomologySupport_def (K : DerivedCategory X.Modules) :
    cohomologySupport K = ⋃ i : ℤ, ((homologyFunctor X.Modules i).obj K).stalkSupport := (rfl)

theorem mem_cohomologySupport_iff {x : X} :
    x ∈ cohomologySupport K ↔ ∃ i : ℤ, x ∈ ((homologyFunctor X.Modules i).obj K).stalkSupport :=
  Set.mem_iUnion

theorem cohomologySupport_eq_of_iso (e : K ≅ L) :
    cohomologySupport K = cohomologySupport L :=
  Set.iUnion_congr fun i ↦ stalkSupport_eq_of_iso ((homologyFunctor X.Modules i).mapIso e)

@[simp] theorem cohomologySupport_eq_empty_iff (K : DerivedCategory X.Modules) :
    cohomologySupport K = ∅ ↔ IsZero K := by
  rw [cohomologySupport, Set.iUnion_eq_empty, isZero_iff_forall_isZero_homologyFunctor_obj]
  refine forall_congr' fun i ↦ ?_
  rw [Set.eq_empty_iff_forall_notMem, isZero_iff_forall_subsingleton_stalk]
  simp only [mem_stalkSupport, not_nontrivial_iff_subsingleton]

@[simp] theorem cohomologySupport_singleFunctor (i : ℤ) (M : X.Modules) :
    cohomologySupport ((singleFunctor X.Modules i).obj M) = M.stalkSupport := by
  have he : ((homologyFunctor X.Modules i).obj ((singleFunctor X.Modules i).obj M)).stalkSupport =
      M.stalkSupport := stalkSupport_eq_of_iso ((singleFunctorCompHomologyFunctorIso _ i).app M)
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨j, hj⟩ := mem_cohomologySupport_iff.mp hx
    by_cases h : j = i
    · subst j
      rwa [← he]
    have hz := isZero_homologyFunctor_obj_singleFunctor_obj M h
    exact (not_nontrivial_iff_subsingleton.mpr
      ((isZero_iff_forall_subsingleton_stalk _).mp hz x) (mem_stalkSupport.mp hj)).elim
  · rw [← he]
    exact Set.subset_iUnion (fun j ↦
      ((homologyFunctor X.Modules j).obj ((singleFunctor X.Modules i).obj M)).stalkSupport) i

@[simp] theorem cohomologySupport_shift (K : DerivedCategory X.Modules) (n : ℤ) :
    cohomologySupport (K⟦n⟧) = cohomologySupport K := by
  refine Set.iUnion_congr_of_surjective (n + ·) (Equiv.addLeft n).surjective fun i ↦ ?_
  exact stalkSupport_eq_of_iso (((homologyFunctor X.Modules 0).shiftIso n i (n + i) rfl).app K).symm

/-- At each point of the complement the entire derived stalk is zero. -/
theorem notMem_cohomologySupport_iff (K : DerivedCategory X.Modules) (x : X)
    [HasDerivedCategory.{w'} (ModuleCat.{u} (X.presheaf.stalk x))] :
    x ∉ cohomologySupport K ↔ IsZero ((linearStalkFunctor x).mapDerivedCategory.obj K) := by
  rw [mem_cohomologySupport_iff, not_exists, isZero_iff_forall_isZero_homologyFunctor_obj]
  refine forall_congr' fun i ↦ ?_
  refine Iff.trans ?_
    (((linearStalkFunctor x).mapDerivedCategoryCompHomologyFunctorIso i).app K).isZero_iff.symm
  rw [mem_stalkSupport, not_nontrivial_iff_subsingleton, ModuleCat.isZero_iff_subsingleton]
  rfl

theorem notMem_cohomologySupport_obj₃_iff {T : Triangle (DerivedCategory X.Modules)}
    (hT : T ∈ distTriang _) (x : X)
    [HasDerivedCategory.{w'} (ModuleCat.{u} (X.presheaf.stalk x))] :
    x ∉ cohomologySupport T.obj₃ ↔
      IsIso ((linearStalkFunctor x).mapDerivedCategory.map T.mor₁) := by
  rw [notMem_cohomologySupport_iff]
  exact Triangle.isZero₃_iff_isIso₁ _
    ((linearStalkFunctor x).mapDerivedCategory.map_distinguished T hT)

/-- The support of a cone is contained in the union of the two supports. -/
theorem cohomologySupport_obj₃_subset {T : Triangle (DerivedCategory X.Modules)}
    (hT : T ∈ distTriang _) :
    cohomologySupport T.obj₃ ⊆ cohomologySupport T.obj₁ ∪ cohomologySupport T.obj₂ := by
  intro x hx
  let := HasDerivedCategory.standard (ModuleCat.{u} (X.presheaf.stalk x))
  rw [Set.mem_union]
  by_contra! h
  exact (notMem_cohomologySupport_obj₃_iff hT x).mpr
    (((notMem_cohomologySupport_iff _ _).mp h.1).isIso
      ((notMem_cohomologySupport_iff _ _).mp h.2) _) hx

variable [HasDerivedCategory.{w'} Y.Modules] (j : Y ⟶ X) [IsOpenImmersion j]

omit [HasDerivedCategory X.Modules] [HasDerivedCategory Y.Modules] in
@[simp] theorem stalkSupport_restrictFunctor (M : X.Modules) :
    ((restrictFunctor j).obj M).stalkSupport = j ⁻¹' M.stalkSupport := by
  ext y
  rw [Set.mem_preimage, mem_stalkSupport, mem_stalkSupport]
  exact (restrictStalkAddEquiv j M y).toEquiv.nontrivial_congr

@[simp] theorem cohomologySupport_derivedRestrict (K : DerivedCategory X.Modules) :
    cohomologySupport (j.derivedRestrict.obj K) = j ⁻¹' cohomologySupport K := by
  rw [cohomologySupport, cohomologySupport, Set.preimage_iUnion]
  refine Set.iUnion_congr fun i ↦ ?_
  refine (stalkSupport_eq_of_iso
    (((restrictFunctor j).mapDerivedCategoryCompHomologyFunctorIso i).app K)).trans ?_
  exact stalkSupport_restrictFunctor j _

theorem isZero_derivedRestrict_iff_disjoint_cohomologySupport (K : DerivedCategory X.Modules) :
    IsZero (j.derivedRestrict.obj K) ↔ Disjoint (Set.range j) (cohomologySupport K) := by
  rw [← cohomologySupport_eq_empty_iff, cohomologySupport_derivedRestrict,
    Set.preimage_eq_empty_iff, disjoint_comm]


/-- Restricting to an open containing both supports reflects isomorphisms. -/
theorem isIso_derivedRestrict_map_iff_of_cohomologySupport_subset
    (φ : K ⟶ L) (hK : cohomologySupport K ⊆ Set.range j)
    (hL : cohomologySupport L ⊆ Set.range j) :
    IsIso (j.derivedRestrict.map φ) ↔ IsIso φ := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  obtain ⟨Z, g, δ, hT⟩ := distinguished_cocone_triangle φ
  have hz : IsZero (j.derivedRestrict.obj Z) :=
    (Triangle.isZero₃_iff_isIso₁ _ (j.derivedRestrict.map_distinguished _ hT)).mpr h
  have hs : cohomologySupport Z ⊆ Set.range j :=
    (cohomologySupport_obj₃_subset hT).trans (Set.union_subset hK hL)
  apply (Triangle.isZero₃_iff_isIso₁ _ hT).mp
  rw [← cohomologySupport_eq_empty_iff]
  exact Set.eq_empty_of_forall_notMem fun _ hx ↦
    Set.disjoint_left.mp
      ((isZero_derivedRestrict_iff_disjoint_cohomologySupport j Z).mp hz) (hs hx) hx

end AlgebraicGeometry.Scheme.Modules
