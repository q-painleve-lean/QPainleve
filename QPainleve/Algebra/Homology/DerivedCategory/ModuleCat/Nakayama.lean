/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.KFlat.BaseChange
public import TauCeti.Algebra.Homology.DerivedCategory.TStructure
public import TauCeti.CategoryTheory.Triangulated.TStructure.TExact
public import Mathlib.RingTheory.Nakayama
public import Mathlib.Algebra.Module.FinitePresentation
import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Quotient
import QPainleve.Algebra.Homology.DerivedCategory.ExactFunctor.Adjunction

/-!
# Derived Nakayama for bounded above complexes

Reduction modulo an ideal in the Jacobson radical detects upper cohomological
bounds. Only the cohomology above the proposed bound has to be finite.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated ModuleCat TauCeti

universe u w w'

namespace DerivedCategory

variable {R : Type u} [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]

instance {S : Type u} [CommRing S] [HasDerivedCategory.{w'} (ModuleCat.{u} S)]
    (f : R →+* S) :
    (derivedExtendScalars f).RightTExact TStructure.t TStructure.t :=
  ((derivedExtendScalarsAdj f).rightTExact_iff_leftTExact TStructure.t TStructure.t).mpr
    inferInstance

variable {I : Ideal R} [HasDerivedCategory.{w'} (ModuleCat.{u} (R ⧸ I))]
    (hI : I ≤ Ring.jacobson R) {K : DerivedCategory (ModuleCat.{u} R)}

local notation "red" => derivedExtendScalars (Ideal.Quotient.mk I)
local notation "H" => homologyFunctor (ModuleCat R)

include hI in
private theorem isZero_homology_of_reduction (i : ℤ) [K.IsLE i]
    [Module.Finite R ((H i).obj K)]
    (h : IsZero ((homologyFunctor _ i).obj ((red).obj K))) :
    IsZero ((H i).obj K) := by
  let f := Ideal.Quotient.mk I
  have := (extendRestrictScalarsAdj f).isIso_homologyComparison_app
    (derivedExtendScalarsAdj f) i K
  have hz := h.of_iso (asIso ((extendRestrictScalarsAdj f).homologyComparison
    (derivedExtendScalarsAdj f) i |>.app K))
  have hr := (I.extendScalars_mk_map_eq_zero_iff (𝟙 ((H i).obj K))).mp
    (hz.eq_of_src _ _)
  change LinearMap.range (LinearMap.id : ((H i).obj K) →ₗ[R] _) ≤ _ at hr
  rw [LinearMap.range_id] at hr
  have ht := Submodule.eq_bot_of_le_smul_of_le_jacobson I _ Module.Finite.fg_top hr hI
  exact ModuleCat.isZero_iff_subsingleton.mpr
    ((Submodule.subsingleton_iff R).mp (subsingleton_iff_bot_eq_top.mp ht.symm))

include hI

private theorem isLE_derivedExtendScalars_mk_iff_of_top (hb : TStructure.t.minus K) (n : ℤ)
    (hK : ∀ i > n, K.IsLE i → Module.Finite R ((H i).obj K)) :
    ((red).obj K).IsLE n ↔ K.IsLE n := by
  obtain ⟨b, hb⟩ := hb
  refine ⟨fun h ↦ (isLE_iff K n).mpr ?_, fun _ ↦
    (red).isLE_obj TStructure.t TStructure.t K n⟩
  intro i hi
  induction d : (b - i).toNat using Nat.strong_induction_on generalizing i with
  | ind d ih =>
    have : K.IsLE i := (isLE_iff K i).mpr fun j hj ↦ by
      by_cases hbj : b < j
      · exact K.isZero_of_isLE b j hbj
      exact ih _ (by omega) j (by omega) rfl
    have := hK i hi this
    exact isZero_homology_of_reduction hI i (((red).obj K).isZero_of_isLE n i hi)

/-- Reduction modulo an ideal in the Jacobson radical detects upper cohomological bounds
for bounded above complexes with finitely generated cohomology above the bound. -/
theorem isLE_derivedExtendScalars_mk_iff (hb : TStructure.t.minus K) (n : ℤ)
    (hK : ∀ i > n, Module.Finite R ((H i).obj K)) :
    ((red).obj K).IsLE n ↔ K.IsLE n :=
  isLE_derivedExtendScalars_mk_iff_of_top hI hb n fun i hi _ ↦ hK i hi

/-- **Derived Nakayama lemma** for bounded above complexes with finite
cohomology, without a lower bound or a finite Tor dimension hypothesis. -/
theorem isZero_derivedExtendScalars_mk_iff (hb : TStructure.t.minus K)
    (hK : ∀ i, Module.Finite R ((H i).obj K)) :
    IsZero ((red).obj K) ↔ IsZero K := by
  refine ⟨fun h ↦ (isZero_iff_forall_isZero_homologyFunctor_obj K).mpr fun i ↦ ?_,
    (red).map_isZero⟩
  have : K.IsLE (i - 1) :=
    (isLE_derivedExtendScalars_mk_iff hI hb _ (fun j _ ↦ hK j)).mp
      ((isLE_iff _ _).mpr fun j _ ↦ (homologyFunctor _ j).map_isZero h)
  exact K.isZero_of_isLE (i - 1) i (by lia)

omit hI in
private theorem finite_homology_obj₃_of_isLE (T : Triangle (DerivedCategory (ModuleCat.{u} R)))
    (ht : T ∈ distTriang _) (i : ℤ) (hi : T.obj₃.IsLE i)
    (_ : Module.Finite R ((H (i + 1)).obj T.obj₁))
    (_ : Module.Finite R ((H i).obj T.obj₂))
    (_ : Module.FinitePresentation R ((H (i + 1)).obj T.obj₂)) :
    Module.Finite R ((H i).obj T.obj₃) := by
  have he := (HomologySequence.epi_homologyMap_mor₁_iff T ht (i + 1)).mpr
    ((T.obj₃.isZero_of_isLE i (i + 1) (by lia)).eq_of_tgt _ _)
  let δ := (HomologySequence.δ T i (i + 1)).hom
  have hf : Module.Finite R δ.range := by
    have e := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp
      (HomologySequence.exact₁ T ht i (i + 1))
    rw [Module.Finite.iff_fg, show δ.range = _ from e]
    exact Module.FinitePresentation.fg_ker _
      ((ModuleCat.epi_iff_surjective ((H (i + 1)).map T.mor₁)).mp he)
  refine Module.Finite.of_exact (f := ((H i).map T.mor₂).hom) ?_ δ.surjective_rangeRestrict
  rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict]
  exact ((ShortComplex.moduleCat_exact_iff_range_eq_ker _).mp
    (HomologySequence.exact₃ T ht i (i + 1))).symm

/-- Reduction detects isomorphisms between bounded above complexes when
the source has finite and the target has finitely presented cohomology.
At the highest possible nonzero degree of the cone, the map in the next
degree is surjective, so its kernel is finite even over a non-Noetherian ring. -/
theorem isIso_derivedExtendScalars_mk_map_iff {L : DerivedCategory (ModuleCat.{u} R)}
    (hb : TStructure.t.minus K) (hb' : TStructure.t.minus L)
    (hK : ∀ i, Module.Finite R ((H i).obj K))
    (hL : ∀ i, Module.FinitePresentation R ((H i).obj L)) (f : K ⟶ L) :
    IsIso ((red).map f) ↔ IsIso f := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  obtain ⟨Z, hbZ, g, k, ht⟩ := TStructure.t.minus.distinguished_cocone_triangle f hb hb'
  let T := Triangle.mk f g k
  have hz : IsZero ((red).obj Z) :=
    (Triangle.isZero₃_iff_isIso₁ _ ((red).map_distinguished T ht)).mpr h
  refine (Triangle.isZero₃_iff_isIso₁ T ht).mp
    ((isZero_iff_forall_isZero_homologyFunctor_obj Z).mpr fun i ↦ ?_)
  have : Z.IsLE (i - 1) := by
    apply (isLE_derivedExtendScalars_mk_iff_of_top hI hbZ (i - 1) ?_).mp
    · exact (isLE_iff _ _).mpr fun j _ ↦ (homologyFunctor _ j).map_isZero hz
    · intro j _ hj
      have := hL j
      have hf : Module.Finite R ((H j).obj L) := inferInstance
      exact finite_homology_obj₃_of_isLE T ht j hj (hK _) hf (hL _)
  exact Z.isZero_of_isLE (i - 1) i (by lia)

end DerivedCategory
