/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pullback.Derived
public import QPainleve.AlgebraicGeometry.Modules.Quasicoherent.FlatPullback
public import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum
public import TauCeti.AlgebraicGeometry.Modules.Derived.Affine.GlobalSections
import QPainleve.AlgebraicGeometry.Modules.Tilde.FlatPullback
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.RankLocus

/-! # Derived residue ranks and flat pullback -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Coherent

universe u v w

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} Y.Modules]
    {K : DerivedCategory X.Modules}

/-- Compute the derived fibre rank at `x` over the local scheme.
The definition uses the canonical map from the spectrum of the local
ring and requires neither a chosen chart nor a local trivialization. -/
noncomputable def residueHomologyRank (K : DerivedCategory X.Modules) (x : X) (i : ℤ) :
    Cardinal.{u} :=
  let R := X.presheaf.stalk x
  letI := HasDerivedCategory.standard (Spec R).Modules
  letI := HasDerivedCategory.standard (ModuleCat.{u} R)
  ((derivedModuleSpecΓFunctor R).obj
    ((Scheme.Modules.pullback (X.fromSpecStalk x)).mapDerivedCategory.obj K)).fieldHomologyRank
      (IsLocalRing.residue R) i

theorem residueHomologyRank_def (x : X) (i : ℤ) :
    residueHomologyRank K x i =
      let R := X.presheaf.stalk x
      letI := HasDerivedCategory.standard (Spec R).Modules
      letI := HasDerivedCategory.standard (ModuleCat.{u} R)
      ((derivedModuleSpecΓFunctor R).obj
        ((Scheme.Modules.pullback (X.fromSpecStalk x)).mapDerivedCategory.obj K)).fieldHomologyRank
          (IsLocalRing.residue R) i := by rfl

/-- The ranks depend only on the isomorphism class in the derived category. -/
theorem residueHomologyRank_eq_of_iso {L : DerivedCategory X.Modules}
    (e : K ≅ L) (x : X) (n : ℤ) :
    residueHomologyRank K x n = residueHomologyRank L x n := by
  let R := X.presheaf.stalk x
  let := HasDerivedCategory.standard (Spec R).Modules
  let := HasDerivedCategory.standard (ModuleCat.{u} R)
  simp only [residueHomologyRank_def]
  exact fieldHomologyRank_eq_of_iso _ ((derivedModuleSpecΓFunctor R).mapIso
    ((Scheme.Modules.pullback (X.fromSpecStalk x)).mapDerivedCategory.mapIso e)) _ _

/-- For a complex with quasi-coherent cohomology flat pullback preserves
each derived fibre rank, with no boundedness hypothesis. -/
@[simp] theorem residueHomologyRank_mapDerivedCategory_pullback
    (hK : DQCoh X K) (f : Y ⟶ X) [Flat f] (y : Y) (n : ℤ) :
    residueHomologyRank ((Scheme.Modules.pullback f).mapDerivedCategory.obj K) y n =
      residueHomologyRank K (f y) n := by
  let R := X.presheaf.stalk (f y)
  let S := Y.presheaf.stalk y
  let := HasDerivedCategory.standard (Spec R).Modules
  let := HasDerivedCategory.standard (Spec S).Modules
  let := HasDerivedCategory.standard (ModuleCat.{u} R)
  let := HasDerivedCategory.standard (ModuleCat.{u} S)
  let i := X.fromSpecStalk (f y)
  let j := Y.fromSpecStalk y
  let φ := f.stalkMap y
  have sq : CommSq j (Spec.map φ) f i := ⟨(Scheme.SpecMap_stalkMap_fromSpecStalk f).symm⟩
  have : Flat (Spec.map φ) := Flat.SpecMap_iff.mpr (Flat.stalkMap f y)
  let E := (Scheme.Modules.pullback i).mapDerivedCategory.obj K
  let P := (derivedModuleSpecΓFunctor R).obj E
  have := isIso_tildeDerivedAdjunction_counit_app (hK.mapDerivedCategory_pullback i)
  let e : (tilde.functor R).mapDerivedCategory.obj P ≅ E :=
    asIso ((tildeDerivedAdjunction R).counit.app E)
  obtain ⟨d⟩ := sq.nonempty_mapDerivedCategory_pullback_comp_iso K
  let b := d ≪≫ (Scheme.Modules.pullback (Spec.map φ)).mapDerivedCategory.mapIso e.symm
  obtain ⟨l⟩ := nonempty_derivedModuleSpecΓFunctor_iso_derivedExtendScalars P φ b
  have hk : RingHom.ker ((IsLocalRing.residue S).comp φ.hom) =
      RingHom.ker (IsLocalRing.residue R) := by
    refine (congrArg (Ideal.comap φ.hom) (IsLocalRing.ker_residue (R := S))).trans ?_
    exact (congrArg PrimeSpectrum.asIdeal (IsLocalRing.comap_closedPoint φ.hom)).trans
      IsLocalRing.ker_residue.symm
  simp only [residueHomologyRank_def]
  exact (fieldHomologyRank_eq_of_iso _ l _ n).trans
    ((fieldHomologyRank_derivedExtendScalars P φ.hom (IsLocalRing.residue S) n).trans
      (P.fieldHomologyRank_eq_of_ker_eq _ _ hk n))

/-- Restriction computes derived residue ranks at the corresponding points. -/
@[simp] theorem residueHomologyRank_derivedRestrict
    (hK : DQCoh X K) (j : Y ⟶ X) [IsOpenImmersion j] (y : Y) (n : ℤ) :
    residueHomologyRank (j.derivedRestrict.obj K) y n = residueHomologyRank K (j y) n :=
  (residueHomologyRank_eq_of_iso
    ((NatIso.mapDerivedCategory (restrictFunctorIsoPullback j)).app K) y n).trans
      (residueHomologyRank_mapDerivedCategory_pullback hK j y n)

end AlgebraicGeometry.Scheme.Modules
