/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Nakayama
import QPainleve.Algebra.Homology.DerivedCategory.ExactFunctor.Adjunction
import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Quotient

/-! # Lifting single-degree presentations through reduction -/

public section

open CategoryTheory CategoryTheory.Limits ModuleCat TauCeti

universe u w w'

namespace DerivedCategory

variable {R : Type u} [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    (I : Ideal R) [HasDerivedCategory.{w'} (ModuleCat.{u} (R ⧸ I))]
    (n : ℤ) {K : DerivedCategory (ModuleCat.{u} R)}
    (P : ModuleCat.{u} R) [Projective P]

local notation "red" => derivedExtendScalars (Ideal.Quotient.mk I)

/-- Maps from a projective placed at an upper cohomological bound lift
modulo every ideal. No finiteness is needed for lifting maps. -/
theorem _root_.Ideal.surjective_derivedExtendScalars_mk_map_singleFunctor [K.IsLE n] :
    Function.Surjective ((red).map : ((singleFunctor _ n).obj P ⟶ K) → _) := by
  let a := extendRestrictScalarsAdj (Ideal.Quotient.mk I)
  have : Epi (a.unit.app ((homologyFunctor _ n).obj K)) :=
    (ModuleCat.epi_iff_surjective _).mpr (I.extendRestrictScalarsAdj_mk_unit_app_surjective _)
  exact a.surjective_map_singleFunctor_of_epi_unit (derivedExtendScalarsAdj _) n K P

variable {I n P}

/-- For an ideal in the Jacobson radical, every presentation of the reduction as
the reduction of a shifted finite projective lifts to a presentation upstairs.
The lifted isomorphism recovers the *specified* identification after reduction. -/
theorem surjective_derivedExtendScalars_mk_mapIso_singleFunctor
    (hI : I ≤ Ring.jacobson R) (hb : TStructure.t.minus K)
    (hK : ∀ i, Module.FinitePresentation R ((homologyFunctor (ModuleCat R) i).obj K))
    [Module.Finite R P] :
    Function.Surjective ((red).mapIso : ((singleFunctor _ n).obj P ≅ K) → _) := by
  intro e
  let A := (singleFunctor (ModuleCat R) n).obj P
  have ha : A.IsLE n := inferInstanceAs (((singleFunctor _ n).obj P).IsLE n)
  have hn : K.IsLE n := by
    refine (isLE_derivedExtendScalars_mk_iff hI hb n (fun j _ ↦ ?_)).mp ?_
    · have := hK j
      infer_instance
    · have : ((red).obj A).IsLE n := (red).isLE_obj TStructure.t TStructure.t A n
      exact TStructure.t.isLE_of_iso e n
  obtain ⟨f, hf⟩ := I.surjective_derivedExtendScalars_mk_map_singleFunctor n P e.hom
  have hA (i : ℤ) : Module.Finite R ((homologyFunctor (ModuleCat R) i).obj A) := by
    by_cases h : i = n
    · subst i
      have : Module.Finite R ((𝟭 (ModuleCat R)).obj P) := ‹Module.Finite R P›
      exact Module.Finite.equiv
        ((singleFunctorCompHomologyFunctorIso (ModuleCat R) n).app P).symm.toLinearEquiv
    · have := ModuleCat.isZero_iff_subsingleton.mp
        (isZero_homologyFunctor_obj_singleFunctor_obj P h)
      dsimp [A]
      infer_instance
  have : IsIso f := (isIso_derivedExtendScalars_mk_map_iff hI ⟨n, ha⟩ hb hA hK f).mp
    (by rw [hf]; infer_instance)
  exact ⟨asIso f, Iso.ext hf⟩

end DerivedCategory
