/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import TauCeti.CategoryTheory.Triangulated.TStructure.Bounds

/-! # Extreme cohomology objects of one-sided truncations -/

public noncomputable section

open CategoryTheory DerivedCategory.TStructure

universe w

namespace DerivedCategory

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w} C]
    (K : DerivedCategory C) (q : ℤ)

/-- Truncate below the successor of a lower bound to retain only the lowest degree. -/
def truncLTIsoSingleFunctor [K.IsGE q] :
    (t.truncLT (q + 1)).obj K ≅ (singleFunctor C q).obj ((homologyFunctor C q).obj K) := by
  let A := (t.truncLT (q + 1)).obj K
  have ha : A.IsGE q := t.isGE_truncLT_obj K q (q + 1)
  have := (t.isGE_iff_isIso_truncGEπ_app q A).mp ha
  exact asIso ((t.truncGEπ q).app A) ≪≫ truncGETruncLTIsoSingleFunctor K q

@[simp] theorem truncLTIsoSingleFunctor_hom [K.IsGE q] :
    (truncLTIsoSingleFunctor K q).hom =
      (t.truncGEπ q).app ((t.truncLT (q + 1)).obj K) ≫
        (truncGETruncLTIsoSingleFunctor K q).hom := (rfl)

/-- Truncate at an upper bound to retain only the highest degree. -/
def truncGEIsoSingleFunctor [K.IsLE q] :
    (t.truncGE q).obj K ≅ (singleFunctor C q).obj ((homologyFunctor C q).obj K) := by
  have := isIso_homologyFunctor_map_truncGEπ_app K (le_refl q)
  exact isoSingleFunctorHomology ((t.truncGE q).obj K) q ≪≫
    (singleFunctor C q).mapIso (asIso ((homologyFunctor C q).map ((t.truncGEπ q).app K))).symm

@[simp] theorem truncGEIsoSingleFunctor_hom [K.IsLE q] :
    letI := isIso_homologyFunctor_map_truncGEπ_app K (le_refl q)
    (truncGEIsoSingleFunctor K q).hom =
      (isoSingleFunctorHomology ((t.truncGE q).obj K) q).hom ≫
        (singleFunctor C q).map (inv ((homologyFunctor C q).map ((t.truncGEπ q).app K))) :=
  (rfl)

variable {K L : DerivedCategory C}

@[reassoc] theorem truncLTIsoSingleFunctor_hom_naturality [K.IsGE q] [L.IsGE q] (f : K ⟶ L) :
    (t.truncLT (q + 1)).map f ≫ (truncLTIsoSingleFunctor L q).hom =
      (truncLTIsoSingleFunctor K q).hom ≫
        (singleFunctor C q).map ((homologyFunctor C q).map f) := by
  have he := (t.truncGEπ q).naturality ((t.truncLT (q + 1)).map f)
  simp only [Functor.id_map] at he
  rw [truncLTIsoSingleFunctor_hom, truncLTIsoSingleFunctor_hom, ← Category.assoc,
    he, Category.assoc, truncGETruncLTIsoSingleFunctor_hom_naturality,
    Category.assoc]

@[reassoc] theorem truncGEIsoSingleFunctor_hom_naturality [K.IsLE q] [L.IsLE q] (f : K ⟶ L) :
    (t.truncGE q).map f ≫ (truncGEIsoSingleFunctor L q).hom =
      (truncGEIsoSingleFunctor K q).hom ≫
        (singleFunctor C q).map ((homologyFunctor C q).map f) := by
  have := isIso_homologyFunctor_map_truncGEπ_app K (le_refl q)
  have := isIso_homologyFunctor_map_truncGEπ_app L (le_refl q)
  rw [truncGEIsoSingleFunctor_hom, truncGEIsoSingleFunctor_hom,
    isoSingleFunctorHomology_hom_naturality_assoc, Category.assoc, ← Functor.map_comp,
    ← Functor.map_comp]
  congr 2
  rw [eq_comm, IsIso.inv_comp_eq, ← Category.assoc, ← Functor.map_comp, ← (t.truncGEπ q).naturality,
    Functor.id_map, Functor.map_comp, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

end DerivedCategory
