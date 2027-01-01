/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.FunctorOfPoints.AffineSubfunctor.Vanishing
import QPainleve.CategoryTheory.Sites.Sieves.Closed
import QPainleve.AlgebraicGeometry.FunctorOfPoints.AffineSubfunctor.Equations
import TauCeti.Algebra.Category.CommAlgCat.Under
import TauCeti.RingTheory.Flat.Pi

/-! # Descent of the equations of a sieve -/

public section

open CategoryTheory Opposite

universe u

namespace TauCeti.FunctorOfPoints

open TauCeti.CommAlgCat

variable {R : Type u} [CommRing R] {A : CommAlgCat.{u} R} {S : Sieve (op A)}
    {ι : Type*} [Finite ι] {B : ι → CommAlgCat.{u} R} (f : ∀ i, A ⟶ B i)
    {K : ∀ i, Ideal (B i)}

/-- Local equations of the same sieve agree on the overlaps. Extending the
intersection of their contractions to a flat member recovers its ideal. -/
theorem map_iInf_comap_eq_of_pullback_eq_vanishingSieve
    (h : ∀ i, S.pullback (f i).op = vanishingSieve (B i) (K i))
    (i : ι) (hi : (f i).hom.toRingHom.Flat) :
    (⨅ j, (K j).comap (f j).hom.toRingHom).map (f i).hom.toRingHom = K i := by
  let (j : ι) : Algebra A (B j) := (f j).hom.toRingHom.toAlgebra
  have (j : ι) : IsScalarTower R A (B j) := IsScalarTower.of_algHom (f j).hom
  have : Module.Flat A (B i) := hi
  let P (T : Type u) [CommRing T] [Algebra A T] : Prop :=
    let : Algebra R T := ((algebraMap A T).comp (algebraMap R A)).toAlgebra
    have : IsScalarTower R A T := .of_algebraMap_eq' rfl
    S (CommAlgCat.ofHom (IsScalarTower.toAlgHom R A T)).op
  refine Ideal.CutsOutOn.map_iInf_comap_eq (P := P) (K := K) (fun j ↦ ?_) i
  apply Ideal.CutsOutOn.of_isScalarTower
  intro T _ _ _ _
  let : Algebra R T := ((algebraMap A T).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A T := .of_algebraMap_eq' rfl
  have := IsScalarTower.to₁₃₄ R A (B j) T
  let g : B j ⟶ CommAlgCat.of R T := CommAlgCat.ofHom (IsScalarTower.toAlgHom R (B j) T)
  have he : f j ≫ g = CommAlgCat.ofHom (IsScalarTower.toAlgHom R A T) :=
    CommAlgCat.ofHom_comp_ofHom_restrictScalars (A := A) (B := B j)
      (IsScalarTower.toAlgHom A (B j) T)
  change S (CommAlgCat.ofHom (IsScalarTower.toAlgHom R A T)).op ↔ _
  rw [← he, op_comp]
  change S.pullback (f j).op g.op ↔ _
  rw [h, mem_vanishingSieve_iff]
  rfl

/-- Equations on a finite fpqc family descend to a unique ideal. It is
finitely generated exactly when the local ideals are. -/
theorem existsUnique_vanishingSieve_of_faithfullyFlat_pi
    (hS : (fpqcTopology R).IsClosed S)
    (hf : (RingHom.pi fun i ↦ (f i).hom.toRingHom).FaithfullyFlat)
    (h : ∀ i, S.pullback (f i).op = vanishingSieve (B i) (K i)) :
    ∃! I : Ideal A, S = vanishingSieve A I ∧ (∀ i, I.map (f i).hom.toRingHom = K i) ∧
      (I.FG ↔ ∀ i, (K i).FG) := by
  let (j : ι) : Algebra A (B j) := (f j).hom.toRingHom.toAlgebra
  have : Module.FaithfullyFlat A (∀ i, B i) := hf
  let I := ⨅ j, (K j).comap (f j).hom.toRingHom
  have he (i : ι) : I.map (f i).hom.toRingHom = K i :=
    map_iInf_comap_eq_of_pullback_eq_vanishingSieve f h i
      (Module.Flat.of_pi (M := fun j ↦ B j) i)
  have hI : S = vanishingSieve A I := by
    refine hS.eq_of_pullback_eq (isClosed_vanishingSieve A I)
      (generate_ofArrows_mem_fpqcTopology f hf) ?_
    rintro Y _ ⟨_, g, _, ⟨i⟩, rfl⟩
    rw [Sieve.pullback_comp, Sieve.pullback_comp, h, pullback_vanishingSieve, he]
  refine ⟨I, ⟨hI, he, ?_⟩, fun L hL ↦ vanishingSieve_injective A (hL.1.symm.trans hI)⟩
  rw [Ideal.fg_iff_forall_map_of_faithfullyFlat_pi (fun i ↦ B i)]
  exact forall_congr' fun i ↦ (congrArg Ideal.FG (he i)).to_iff

variable {J : GrothendieckTopology (CommAlgCat.{u} R)ᵒᵖ} {T : Sieve (op A)}

/-- Being cut out by an ideal descends on a common cover for fpqc and
any topology under which the sieve is closed. -/
theorem existsUnique_vanishingSieve_of_cover (hTfpqc : T ∈ fpqcTopology R (op A))
    (hS : J.IsClosed S) (hT : T ∈ J (op A))
    (h : ∀ ⦃D : CommAlgCat.{u} R⦄ (g : A ⟶ D), T g.op →
      ∃ I : Ideal D, S.pullback g.op = vanishingSieve D I) :
    ∃! I : Ideal A, S = vanishingSieve A I := by
  have hc : (fpqcTopology R).IsClosed S := by
    refine hS.of_pullback hT fun Y g hg ↦ ?_
    obtain ⟨I, hi⟩ := h g.unop hg
    rw [← Quiver.Hom.op_unop g, hi]
    exact isClosed_vanishingSieve _ _
  obtain ⟨n, D, g, hg, ht⟩ := mem_fpqcTopology_iff.mp hTfpqc
  choose L hl using fun i ↦ h (g i) (ht i)
  obtain ⟨I, ⟨hi, -⟩, -⟩ := existsUnique_vanishingSieve_of_faithfullyFlat_pi g hc hg hl
  exact ⟨I, hi, fun K hk ↦ vanishingSieve_injective A (hk.symm.trans hi)⟩

end TauCeti.FunctorOfPoints
