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
import QPainleve.CategoryTheory.Triangulated.MapTriangle
import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor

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

@[simp] theorem mem_cohomologySupport_iff {x : X} :
    x ∈ cohomologySupport K ↔ ∃ i : ℤ, x ∈ ((homologyFunctor X.Modules i).obj K).stalkSupport :=
  Set.mem_iUnion

theorem cohomologySupport_eq_of_iso (e : K ≅ L) :
    cohomologySupport K = cohomologySupport L :=
  Set.iUnion_congr fun i ↦ stalkSupport_eq_of_iso ((homologyFunctor X.Modules i).mapIso e)

@[simp] theorem cohomologySupport_eq_empty_iff (K : DerivedCategory X.Modules) :
    cohomologySupport K = ∅ ↔ IsZero K := by
  rw [cohomologySupport, Set.iUnion_eq_empty, isZero_iff_forall_isZero_homologyFunctor_obj]
  exact forall_congr' fun i ↦ stalkSupport_eq_empty_iff _

@[simp] theorem cohomologySupport_shift (K : DerivedCategory X.Modules) (n : ℤ) :
    cohomologySupport (K⟦n⟧) = cohomologySupport K := by
  refine Set.iUnion_congr_of_surjective (n + ·) (Equiv.addLeft n).surjective fun i ↦ ?_
  exact stalkSupport_eq_of_iso (((homologyFunctor X.Modules 0).shiftIso n i (n + i) rfl).app K).symm

/-- At each point of the complement the entire derived stalk is zero. -/
theorem notMem_cohomologySupport_iff (K : DerivedCategory X.Modules) (x : X)
    [HasDerivedCategory.{w'} (ModuleCat.{u} (X.presheaf.stalk x))] :
    x ∉ cohomologySupport K ↔ IsZero ((linearStalkFunctor x).mapDerivedCategory.obj K) := by
  rw [mem_cohomologySupport_iff, not_exists,
    (linearStalkFunctor x).isZero_mapDerivedCategory_obj_iff K]
  refine forall_congr' fun i ↦ ?_
  rw [mem_stalkSupport, not_nontrivial_iff_subsingleton, ModuleCat.isZero_iff_subsingleton]
  rfl

@[simp] theorem cohomologySupport_singleFunctor (i : ℤ) (M : X.Modules) :
    cohomologySupport ((singleFunctor X.Modules i).obj M) = M.stalkSupport := by
  ext x
  let := HasDerivedCategory.standard (ModuleCat.{u} (X.presheaf.stalk x))
  apply not_iff_not.mp
  rw [notMem_cohomologySupport_iff,
    (linearStalkFunctor x).isZero_mapDerivedCategory_singleFunctor_obj_iff M i,
    ModuleCat.isZero_iff_subsingleton, mem_stalkSupport, not_nontrivial_iff_subsingleton]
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

/-- On one open containing D, the connecting maps identify the whole
diagram of fibres with the coefficient diagram shifted back by one. -/
theorem exists_open_iso_derivedRestrict_of_disjoint
    {J : Type*} [Category* J] {T : J ⥤ Triangle (DerivedCategory X.Modules)} {D : Set X}
    (ht : ∀ j, T.obj j ∈ distTriang _)
    (hd : Disjoint D (closure (⋃ j, cohomologySupport (T.obj j).obj₂))) :
    ∃ V : X.Opens, D ⊆ V ∧
      letI := HasDerivedCategory.standard V.toScheme.Modules
      ∃ e : ((T ⋙ Triangle.π₃) ⋙ V.ι.derivedRestrict) ⋙
          shiftFunctor (DerivedCategory V.toScheme.Modules) (-1 : ℤ) ≅
            (T ⋙ Triangle.π₁) ⋙ V.ι.derivedRestrict,
        ∀ j, e.hom.app j =
          (V.ι.derivedRestrict.map (T.obj j).mor₃ ≫
            (V.ι.derivedRestrict.commShiftIso (1 : ℤ)).hom.app (T.obj j).obj₁)⟦(-1 : ℤ)⟧' ≫
            (shiftFunctorCompIsoId (DerivedCategory V.toScheme.Modules)
              (1 : ℤ) (-1) (by decide)).hom.app (V.ι.derivedRestrict.obj (T.obj j).obj₁) := by
  let V : X.Opens := ⟨(closure (⋃ j, cohomologySupport (T.obj j).obj₂))ᶜ,
    isClosed_closure.isOpen_compl⟩
  let := HasDerivedCategory.standard V.toScheme.Modules
  have hz (j : J) : IsZero (V.ι.derivedRestrict.obj (T.obj j).obj₂) := by
    rw [isZero_derivedRestrict_iff_disjoint_cohomologySupport, V.range_ι]
    exact (Set.disjoint_iUnion_right (s := fun j ↦ cohomologySupport (T.obj j).obj₂)).mp
      (disjoint_compl_left.mono_right subset_closure) j
  exact ⟨V, Set.subset_compl_iff_disjoint_right.mpr hd,
    V.ι.derivedRestrict.shiftMapTriangleMor₃Iso ht hz,
    fun j ↦ V.ι.derivedRestrict.shiftMapTriangleMor₃Iso_hom_app _ _ j⟩

end AlgebraicGeometry.Scheme.Modules
