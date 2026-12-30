/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Stalk
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.RankLocus
import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Flat
public import TauCeti.AlgebraicGeometry.Modules.Derived.Restrict

/-! # Derived residue ranks and arbitrary pullback -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open TauCeti TauCeti.AlgebraicGeometry TauCeti.DerivedDeRham

universe u v w

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace DerivedCategory

variable {X Y : Scheme.{u}} [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{w} Y.Modules]
    {K : DerivedCategory X.Modules}

/-- Take the exact stalk complex, then tensor it in the derived category with
the residue field. This construction needs no quasi-coherence hypothesis. -/
noncomputable def residueHomologyRank (K : DerivedCategory X.Modules) (x : X) (i : ℤ) :
    Cardinal.{u} :=
  letI := HasDerivedCategory.standard (ModuleCat.{u} (X.presheaf.stalk x))
  ((linearStalkFunctor x).mapDerivedCategory.obj K).fieldHomologyRank
    (IsLocalRing.residue (X.presheaf.stalk x)) i

theorem residueHomologyRank_def (x : X) (i : ℤ) :
    residueHomologyRank K x i =
      letI := HasDerivedCategory.standard (ModuleCat.{u} (X.presheaf.stalk x))
      ((linearStalkFunctor x).mapDerivedCategory.obj K).fieldHomologyRank
        (IsLocalRing.residue (X.presheaf.stalk x)) i := by rfl

/-- If the stalk complex is K-flat, ordinary scalar extension computes the fibre. -/
theorem residueHomologyRank_Q_obj (P : CochainComplex X.Modules ℤ) (x : X)
    [CochainComplex.IsKFlat
      (((linearStalkFunctor x).mapHomologicalComplex (ComplexShape.up ℤ)).obj P)]
    (i : ℤ) :
    residueHomologyRank (Q.obj P) x i =
      Module.rank (IsLocalRing.ResidueField (X.presheaf.stalk x))
        (((complexBaseChange (IsLocalRing.residue (X.presheaf.stalk x))).obj
          (((linearStalkFunctor x).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj P)).homology i) := by
  let := HasDerivedCategory.standard (ModuleCat.{u} (X.presheaf.stalk x))
  rw [residueHomologyRank_def]
  exact (fieldHomologyRank_eq_of_iso _ ((linearStalkFunctor x).mapDerivedCategoryFactors.app P)
    _ i).trans (fieldHomologyRank_Q_obj _ _ i)

/-- The ranks depend only on the isomorphism class in the derived category. -/
theorem residueHomologyRank_eq_of_iso {L : DerivedCategory X.Modules}
    (e : K ≅ L) (x : X) (n : ℤ) :
    residueHomologyRank K x n = residueHomologyRank L x n := by
  let := HasDerivedCategory.standard (ModuleCat.{u} (X.presheaf.stalk x))
  simp only [residueHomologyRank_def]
  exact fieldHomologyRank_eq_of_iso _ ((linearStalkFunctor x).mapDerivedCategory.mapIso e) _ _

/-- The ranks of the derived residue fibre commute with arbitrary derived pullback.
No finiteness of the complex or of its fibre ranks is required. -/
@[simp] theorem residueHomologyRank_derivedPullback (f : Y ⟶ X) (y : Y) (n : ℤ) :
    residueHomologyRank (f.derivedPullback.obj K) y n = residueHomologyRank K (f y) n := by
  let R := X.presheaf.stalk (f y)
  let S := Y.presheaf.stalk y
  let := HasDerivedCategory.standard (ModuleCat.{u} R)
  let := HasDerivedCategory.standard (ModuleCat.{u} S)
  let φ := f.stalkMap y
  let P := (linearStalkFunctor (f y)).mapDerivedCategory.obj K
  let l := (f.derivedPullbackCompLinearStalkIso y).app K
  have hk : RingHom.ker ((IsLocalRing.residue S).comp φ.hom) =
      RingHom.ker (IsLocalRing.residue R) := by
    refine (congrArg (Ideal.comap φ.hom) (IsLocalRing.ker_residue (R := S))).trans ?_
    exact (congrArg PrimeSpectrum.asIdeal (IsLocalRing.comap_closedPoint φ.hom)).trans
      IsLocalRing.ker_residue.symm
  simp only [residueHomologyRank_def]
  exact (fieldHomologyRank_eq_of_iso _ l _ n).trans
    ((fieldHomologyRank_derivedExtendScalars P φ.hom (IsLocalRing.residue S) n).trans
      (P.fieldHomologyRank_eq_of_ker_eq _ _ hk n))

/-- Flat pullback preserves each derived fibre rank for arbitrary complexes. -/
@[simp] theorem residueHomologyRank_mapDerivedCategory_pullback
    (f : Y ⟶ X) [Flat f] (y : Y) (n : ℤ) :
    residueHomologyRank ((Scheme.Modules.pullback f).mapDerivedCategory.obj K) y n =
      residueHomologyRank K (f y) n := by
  exact (residueHomologyRank_eq_of_iso (f.derivedPullbackIsoOfFlat.app K).symm y n).trans
    (residueHomologyRank_derivedPullback f y n)

/-- Restriction computes derived residue ranks at the corresponding points. -/
@[simp] theorem residueHomologyRank_derivedRestrict
    (j : Y ⟶ X) [IsOpenImmersion j] (y : Y) (n : ℤ) :
    residueHomologyRank (j.derivedRestrict.obj K) y n = residueHomologyRank K (j y) n :=
  (residueHomologyRank_eq_of_iso
    ((NatIso.mapDerivedCategory (restrictFunctorIsoPullback j)).app K) y n).trans
      (residueHomologyRank_mapDerivedCategory_pullback j y n)

end DerivedCategory
