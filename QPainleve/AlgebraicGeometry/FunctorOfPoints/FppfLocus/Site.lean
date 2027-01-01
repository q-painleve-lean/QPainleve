/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Closed
public import QPainleve.AlgebraicGeometry.FunctorOfPoints.FppfLocus.Basic
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Site.Fppf
import TauCeti.RingTheory.Flat.FaithfullyFlat.FiniteCover
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-! # Pointwise recognition of a covering sieve in the algebraic fppf topology -/

open CategoryTheory Opposite TauCeti.FunctorOfPoints

public section

universe u

namespace TauCeti.CommAlgCat

variable {R : Type u} [CommRing R] {A : CommAlgCat.{u} R}

/-- A sieve on an affine test object over a second coefficient ring `K`
covers exactly when its condition on `K`-algebras holds fppf locally.
The ambient affine site can have a different ground ring `R`. -/
theorem mem_fppfTopologyAlgebraic_iff_fppfLocally_of_comp {S : Sieve (op A)}
    {K : Type u} [CommRing K] [Algebra K A]
    {P : ∀ (T : Type u) [CommRing T] [Algebra K T], Prop}
    (hS : ∀ ⦃B : CommAlgCat.{u} R⦄ (f : A ⟶ B),
      S f.op ↔ @P B _ (f.hom.toRingHom.comp (algebraMap K A)).toAlgebra) :
    S ∈ fppfTopologyAlgebraic R (op A) ↔ FppfLocally P A := by
  rw [fppfLocally_iff]
  constructor
  · intro h x
    obtain ⟨n, B, f, hf, hp, hs⟩ := mem_fppfTopologyAlgebraic_iff.mp h
    obtain ⟨hfl, hc⟩ := (TauCeti.faithfullyFlat_pi_iff _).mp hf
    obtain ⟨i, hi⟩ := hc x
    let : Algebra A (B i) := (f i).hom.toRingHom.toAlgebra
    let : Algebra K (B i) := ((f i).hom.toRingHom.comp (algebraMap K A)).toAlgebra
    have : IsScalarTower K A (B i) := .of_algebraMap_eq' rfl
    exact ⟨B i, inferInstance, inferInstance, inferInstance, inferInstance, hfl i,
      hp i, hi, (hS (f i)).mp (hs i)⟩
  · intro h
    choose B cr a b t hf hp hx hq using h
    obtain ⟨s, hs⟩ := Module.FaithfullyFlat.exists_finset_pi (R := A) B fun x ↦ ⟨x, hx x⟩
    let (i : s) : Algebra R (B i) := ((algebraMap A (B i)).comp (algebraMap R A)).toAlgebra
    have (i : s) : IsScalarTower R A (B i) := .of_algebraMap_eq' rfl
    let C (i : s) := CommAlgCat.of R (B i)
    let f (i : s) : A ⟶ C i := CommAlgCat.ofHom (IsScalarTower.toAlgHom R A (B i))
    have hc : (RingHom.pi fun i ↦ (f i).hom.toRingHom).FaithfullyFlat :=
      RingHom.faithfullyFlat_algebraMap_iff.mpr hs
    have hs' (i : s) : S (f i).op := by
      apply (hS (f i)).mpr
      change @P (B i) _ ((algebraMap A (B i)).comp (algebraMap K A)).toAlgebra
      rw [← IsScalarTower.algebraMap_eq, toAlgebra_algebraMap]
      exact hq i
    apply (fppfTopologyAlgebraic R).superset_covering
      ((Sieve.generate_le_iff _ _).mpr (Presieve.ofArrows_le_iff.mpr hs'))
    rw [fppfTopologyAlgebraic_def]
    refine Precoverage.generate_mem_toGrothendieck
      ((ofArrows_mem_fppfPrecoverageAlgebraic_iff _).mpr ⟨hc, fun i ↦ ?_⟩)
    exact RingHom.finitePresentation_algebraMap.mpr (hp i)

/-- When membership in a sieve depends only on the test algebra, the sieve
covers exactly when that condition holds fppf locally around each prime.
Openness of flat maps of finite presentation gives a finite subcover. -/
theorem mem_fppfTopologyAlgebraic_iff_fppfLocally
    {Q : ∀ (T : Type u) [CommRing T] [Algebra R T], Prop} {S : Sieve (op A)}
    (hS : ∀ ⦃B : CommAlgCat.{u} R⦄ (f : A ⟶ B), S f.op ↔ Q B) :
    S ∈ fppfTopologyAlgebraic R (op A) ↔ FppfLocally Q A := by
  apply mem_fppfTopologyAlgebraic_iff_fppfLocally_of_comp
  intro B f
  rw [hS, show f.hom.toRingHom.comp (algebraMap R A) = algebraMap R B from
    f.hom.comp_algebraMap, toAlgebra_algebraMap]

variable {Q : ∀ (T : Type u) [CommRing T] [Algebra A T], Prop} {S : Sieve (op A)}
    (hS : ∀ ⦃B : CommAlgCat.{u} R⦄ (f : A ⟶ B), S f.op ↔ @Q B _ f.hom.toRingHom.toAlgebra)

include hS

/-- The pullback of a sieve on `A` along `f` covers precisely when the
corresponding condition on `A`-algebras is locally satisfied over `f`. -/
theorem mem_close_iff_fppfLocally {B : CommAlgCat.{u} R} (f : A ⟶ B) :
    (fppfTopologyAlgebraic R).close S f.op ↔
      @FppfLocally A _ Q B _ f.hom.toRingHom.toAlgebra := by
  let : Algebra A B := f.hom.toRingHom.toAlgebra
  exact mem_fppfTopologyAlgebraic_iff_fppfLocally_of_comp (S := S.pullback f.op)
    (P := Q) fun _ g ↦ hS (f ≫ g)

/-- Evaluate local membership at an algebra with a compatible ground
structure, without changing its given algebra instance. -/
theorem mem_close_ofHom_iff_fppfLocally (B : Type u) [CommRing B]
    [Algebra A B] [Algebra R B] [IsScalarTower R A B] :
    (fppfTopologyAlgebraic R).close S (CommAlgCat.ofHom (IsScalarTower.toAlgHom R A B)).op ↔
      FppfLocally Q B := by
  have he := mem_close_iff_fppfLocally hS (CommAlgCat.ofHom (IsScalarTower.toAlgHom R A B))
  change _ ↔ @FppfLocally A _ Q B _ (algebraMap A B).toAlgebra at he
  rwa [toAlgebra_algebraMap] at he

end TauCeti.CommAlgCat
