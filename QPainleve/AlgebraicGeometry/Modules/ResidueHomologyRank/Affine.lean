/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.ResidueHomologyRank.Basic
import QPainleve.AlgebraicGeometry.Modules.Tilde.FlatPullback

/-! # Derived residue ranks via arbitrary affine charts -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Coherent

universe u v v' w'

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{v} X.Modules]
    {K : DerivedCategory X.Modules}

/-- Every affine presentation around the point computes its intrinsic
rank. The field can be any extension of the residue field. -/
theorem residueHomologyRank_eq_of_tilde
    {R : CommRingCat.{u}} [HasDerivedCategory.{v'} (ModuleCat.{u} R)]
    [HasDerivedCategory.{w'} (Spec R).Modules] {i : Spec R ⟶ X} [IsOpenImmersion i]
    {P : DerivedCategory (ModuleCat.{u} R)}
    (e : (tilde.functor R).mapDerivedCategory.obj P ≅ i.derivedRestrict.obj K)
    {F : Type u} [Field F] (a : R →+* F) {p : PrimeSpectrum R}
    (hp : p.asIdeal = RingHom.ker a) (n : ℤ) :
    residueHomologyRank K (i p) n = P.fieldHomologyRank a n := by
  let S := X.presheaf.stalk (i p)
  let := HasDerivedCategory.standard (Spec S).Modules
  let := HasDerivedCategory.standard (ModuleCat.{u} S)
  let j := X.fromSpecStalk (i p)
  have hc : j (IsLocalRing.closedPoint S) = i p := X.fromSpecStalk_closedPoint
  have hr := Scheme.range_subset_range_of_closedPoint_mem j i (hc.symm ▸ Set.mem_range_self p)
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (IsOpenImmersion.lift i j hr)
  have hw : Spec.map φ ≫ i = j := by rw [hφ, IsOpenImmersion.lift_fac]
  have : Flat (Spec.map φ) :=
    (MorphismProperty.IsStableUnderBaseChange.hasOfPostcompProperty_monomorphisms
      (P := @Flat)).of_postcomp _ _ (inferInstanceAs (Mono i))
        (show Flat (Spec.map φ ≫ i) by rw [hw]; infer_instance)
  have hφp : PrimeSpectrum.comap φ.hom (IsLocalRing.closedPoint S) = p := by
    apply i.isOpenEmbedding.injective
    exact (congrArg (fun g : Spec S ⟶ X ↦ g (IsLocalRing.closedPoint S)) hw).trans hc
  have hk : RingHom.ker ((IsLocalRing.residue S).comp φ.hom) = RingHom.ker a := by
    refine Eq.trans ?_ ((congrArg PrimeSpectrum.asIdeal hφp).trans hp)
    exact congrArg (Ideal.comap φ.hom) (IsLocalRing.ker_residue (R := S))
  let T := Scheme.Modules.pullback (Spec.map φ)
  let c : Scheme.Modules.pullback j ≅ restrictFunctor i ⋙ T :=
    (pullbackCongr hw).symm ≪≫ (pullbackComp _ _).symm ≪≫
      Functor.isoWhiskerRight (restrictFunctorIsoPullback i).symm T
  let b := (NatIso.mapDerivedCategory c).app K ≪≫
    ((Functor.mapDerivedCategoryCompIso _ _).app K).symm ≪≫
    T.mapDerivedCategory.mapIso e.symm
  obtain ⟨l⟩ := nonempty_derivedModuleSpecΓFunctor_iso_derivedExtendScalars P φ b
  rw [residueHomologyRank_def]
  exact (fieldHomologyRank_eq_of_iso _ l _ n).trans
    ((fieldHomologyRank_derivedExtendScalars P φ.hom (IsLocalRing.residue S) n).trans
      (P.fieldHomologyRank_eq_of_ker_eq _ a hk n))

end AlgebraicGeometry.Scheme.Modules
