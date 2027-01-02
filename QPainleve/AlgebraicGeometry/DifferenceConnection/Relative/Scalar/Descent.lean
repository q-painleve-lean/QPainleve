/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.DifferenceConnection.Relative.Scalar.Iso
import QPainleve.AlgebraicGeometry.AffineOpen.Spec
import QPainleve.AlgebraicGeometry.Modules.Descent.Scalar.Basic

/-! # Descent of scalarity for relative difference connections -/

public noncomputable section

open scoped TensorProduct
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {S : Type u} [CommRing S] {Y : Scheme.{u}} [Y.Over (Spec (.of S))]

namespace TauCeti.AlgebraicGeometry.RelativeDifferenceConnection

variable {σ : X ⟶ X} [σ.IsOver (Spec (.of R))] {I : X.IdealSheafData}
    (E : RelativeDifferenceConnection σ I)

variable {F : RelativeDifferenceConnection σ I}

variable (Y : ∀ (T : Type u) [CommRing T] [Algebra R T], Scheme.{u})
    [∀ (T : Type u) [CommRing T] [Algebra R T], (Y T).Over (Spec (.of T))]
    (p : ∀ (T : Type u) [CommRing T] [Algebra R T], Y T ⟶ X)
    (hp : ∀ (T : Type u) [CommRing T] [Algebra R T],
      IsPullback (p T) (Y T ↘ Spec (.of T)) (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R T))))
    (τ : ∀ (T : Type u) [CommRing T] [Algebra R T], Y T ⟶ Y T)
    [∀ (T : Type u) [CommRing T] [Algebra R T], (τ T).IsOver (Spec (.of T))]
    (e : ∀ (T : Type u) [CommRing T] [Algebra R T], p T ≫ σ = τ T ≫ p T)

include hp

omit hp in
private theorem existsUnique_scalarHom_comp_eq_of_faithfullyFlat_pi {ι : Type*} (A : ι → Type u)
    [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)] (f j : E ⟶ F)
    (C : ∀ (T : Type u) [CommRing T], Type u)
    (val : ∀ (T : Type u) [CommRing T], C T → T)
    (descend : (∀ i, ∃ c : C (A i),
      val (A i) c • (Scheme.Modules.pullback (p (A i))).map f.hom.hom.hom =
        (Scheme.Modules.pullback (p (A i))).map j.hom.hom.hom) →
      (∀ i k (a b : C (A i ⊗[R] A k)), let T := A i ⊗[R] A k
        val T a • (Scheme.Modules.pullback (p T)).map f.hom.hom.hom =
          (Scheme.Modules.pullback (p T)).map j.hom.hom.hom →
        val T b • (Scheme.Modules.pullback (p T)).map f.hom.hom.hom =
          (Scheme.Modules.pullback (p T)).map j.hom.hom.hom → a = b) →
      ∃! c : C R, val R c • f.hom.hom.hom = j.hom.hom.hom)
    (hs : ∀ i, let D := pullback (p (A i)) (e (A i)) I
      ∃ c : C (A i), scalarHom (D.obj E) (val (A i) c) ≫ D.map f = D.map j)
    (hi : ∀ i k (a b : C (A i ⊗[R] A k)), let T := A i ⊗[R] A k
      let D := pullback (p T) (e T) I
      scalarHom (D.obj E) (val T a) ≫ D.map f = D.map j →
      scalarHom (D.obj E) (val T b) ≫ D.map f = D.map j → a = b) :
    ∃! c : C R, scalarHom E (val R c) ≫ f = j := by
  simp only [scalarHom_comp_eq_iff]
  apply descend
  · intro i
    obtain ⟨c, hc⟩ := hs i
    exact ⟨c, (scalarHom_comp_map_eq_iff E _ (e _) f j _).mp hc⟩
  · intro i k a b T ha hb
    exact hi i k a b ((scalarHom_comp_map_eq_iff E _ (e T) f j _).mpr ha)
      ((scalarHom_comp_map_eq_iff E _ (e T) f j _).mpr hb)

/-- Endomorphisms are uniquely scalar when this holds surjectively on a
finite affine fpqc cover and injectively on its pairwise overlaps. -/
theorem bijective_scalarHom_of_faithfullyFlat_pi {ι : Type*} [Finite ι] (A : ι → Type u)
    [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)] [Module.FaithfullyFlat R (∀ i, A i)]
    (hs : ∀ i, let D := pullback (p (A i)) (e (A i)) I
      Function.Surjective (scalarHom (D.obj E) (R := A i)))
    (hi : ∀ i j, let T := A i ⊗[R] A j
      let D := pullback (p T) (e T) I
      Function.Injective (scalarHom (D.obj E) (R := T))) :
    Function.Bijective (scalarHom E (R := R)) := by
  rw [bijective_scalarHom_iff_existsUnique E (Iso.refl E)]
  intro j
  refine existsUnique_scalarHom_comp_eq_of_faithfullyFlat_pi E Y p τ e A (𝟙 E) j
    (fun T _ ↦ T) (fun _ _ ↦ id)
    (Scheme.Modules.existsUnique_smul_eq_of_faithfullyFlat_pi Y p hp A)
    ?_ ?_
  · intro i D
    simpa only [id_eq, D, CategoryTheory.Functor.map_id, Category.comp_id] using hs i (D.map j)
  · intro i k a b T D ha hb
    apply hi i k
    simpa only [id_eq, D, T, CategoryTheory.Functor.map_id, Category.comp_id] using ha.trans hb.symm

/-- Automorphisms are precisely scalars if the action is surjective on
a finite affine fpqc cover and injective on its pairwise overlaps. -/
theorem bijective_scalarAut_of_faithfullyFlat_pi {ι : Type*} [Finite ι] (A : ι → Type u)
    [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)] [Module.FaithfullyFlat R (∀ i, A i)]
    (hs : ∀ i, let D := pullback (p (A i)) (e (A i)) I
      Function.Surjective (scalarAut (D.obj E) (A i)))
    (hi : ∀ i j, let T := A i ⊗[R] A j
      let D := pullback (p T) (e T) I
      Function.Injective (scalarAut (D.obj E) T)) :
    Function.Bijective (scalarAut E R) := by
  rw [bijective_scalarAut_iff_existsUnique E (Iso.refl E)]
  intro j
  refine existsUnique_scalarHom_comp_eq_of_faithfullyFlat_pi E Y p τ e A (𝟙 E) j.hom
    (fun T _ ↦ Tˣ) (fun _ _ ↦ Units.val)
    (Scheme.Modules.existsUnique_units_smul_eq_of_faithfullyFlat_pi Y p hp A) ?_ ?_
  · intro i D
    obtain ⟨c, hc⟩ := hs i (D.mapAut E (.of j))
    refine ⟨c, ?_⟩
    rw [CategoryTheory.Functor.map_id, Category.comp_id, ← scalarAut_hom]
    exact congrArg (fun a ↦ a.asIso.hom) hc
  · intro i k a b T D ha hb
    have h := ha.trans hb.symm
    apply hi i k
    exact Aut.ext (Iso.ext (by
      simpa only [scalarAut_hom, CategoryTheory.Functor.map_id, Category.comp_id] using h))

/-- A unique scalar comparing two horizontal morphisms descends from affine
neighbourhoods if the comparison exists there and is unique after flat base change. -/
theorem existsUnique_scalarHom_comp_eq_of_isAffineOpen (i j : E ⟶ F)
    (hl : ∀ x : Spec (.of R), ∃ U : (Spec (.of R)).Opens, x ∈ U ∧ ∃ hu : IsAffineOpen U,
      let A := Γ(Spec (.of R), U)
      let : Algebra R A := (Spec.preimage hu.fromSpec).hom.toAlgebra
      let D := pullback (p A) (e A) I
      (∃ c : A, scalarHom (D.obj E) c ≫ D.map i = D.map j) ∧
      ∀ (T : Type u) [CommRing T] [Algebra A T] [Algebra R T] [IsScalarTower R A T]
        [Module.Flat A T] (a b : T),
        let D := pullback (p T) (e T) I
        scalarHom (D.obj E) a ≫ D.map i = D.map j →
        scalarHom (D.obj E) b ≫ D.map i = D.map j → a = b) :
    ∃! c : R, scalarHom E c ≫ i = j :=
  elim_of_faithfullyFlat_pi_of_isAffineOpen
    (P₁ := fun (T : Type u) [CommRing T] [Algebra R T] ↦
      let D := pullback (p T) (e T) I
      ∃ c : T, scalarHom (D.obj E) c ≫ D.map i = D.map j)
    (P₂ := fun (T : Type u) [CommRing T] [Algebra R T] ↦
      ∀ a b : T, let D := pullback (p T) (e T) I
        scalarHom (D.obj E) a ≫ D.map i = D.map j →
        scalarHom (D.obj E) b ≫ D.map i = D.map j → a = b)
    (fun A ↦ existsUnique_scalarHom_comp_eq_of_faithfullyFlat_pi E Y p τ e A i j
      (fun T _ ↦ T) (fun _ _ ↦ id)
      (Scheme.Modules.existsUnique_smul_eq_of_faithfullyFlat_pi Y p hp A)) hl

/-- A unique unit comparing two horizontal morphisms descends from affine
neighbourhoods if the comparison exists there and is unique after flat base change. -/
theorem existsUnique_unit_scalarHom_comp_eq_of_isAffineOpen (i j : E ⟶ F)
    (hl : ∀ x : Spec (.of R), ∃ U : (Spec (.of R)).Opens, x ∈ U ∧ ∃ hu : IsAffineOpen U,
      let A := Γ(Spec (.of R), U)
      let : Algebra R A := (Spec.preimage hu.fromSpec).hom.toAlgebra
      let D := pullback (p A) (e A) I
      (∃ c : Aˣ, scalarHom (D.obj E) (c : A) ≫ D.map i = D.map j) ∧
      ∀ (T : Type u) [CommRing T] [Algebra A T] [Algebra R T] [IsScalarTower R A T]
        [Module.Flat A T] (a b : Tˣ),
        let D := pullback (p T) (e T) I
        scalarHom (D.obj E) (a : T) ≫ D.map i = D.map j →
        scalarHom (D.obj E) (b : T) ≫ D.map i = D.map j → a = b) :
    ∃! c : Rˣ, scalarHom E (c : R) ≫ i = j :=
  elim_of_faithfullyFlat_pi_of_isAffineOpen
    (P₁ := fun (T : Type u) [CommRing T] [Algebra R T] ↦
      let D := pullback (p T) (e T) I
      ∃ c : Tˣ, scalarHom (D.obj E) (c : T) ≫ D.map i = D.map j)
    (P₂ := fun (T : Type u) [CommRing T] [Algebra R T] ↦
      ∀ a b : Tˣ, let D := pullback (p T) (e T) I
        scalarHom (D.obj E) (a : T) ≫ D.map i = D.map j →
        scalarHom (D.obj E) (b : T) ≫ D.map i = D.map j → a = b)
    (fun A ↦ existsUnique_scalarHom_comp_eq_of_faithfullyFlat_pi E Y p τ e A i j
      (fun T _ ↦ Tˣ) (fun _ _ ↦ Units.val)
      (Scheme.Modules.existsUnique_units_smul_eq_of_faithfullyFlat_pi Y p hp A)) hl

/-- Surjectivity on affine neighbourhoods and injectivity after flat extension
suffice for bijectivity of the global scalar map. -/
theorem bijective_scalarHom_of_isAffineOpen
    (hl : ∀ x : Spec (.of R), ∃ U : (Spec (.of R)).Opens, x ∈ U ∧ ∃ hu : IsAffineOpen U,
      let A := Γ(Spec (.of R), U)
      let : Algebra R A := (Spec.preimage hu.fromSpec).hom.toAlgebra
      let D := pullback (p A) (e A) I
      Function.Surjective (scalarHom (D.obj E) (R := A)) ∧
      ∀ (T : Type u) [CommRing T] [Algebra A T] [Algebra R T] [IsScalarTower R A T]
        [Module.Flat A T],
        let D := pullback (p T) (e T) I
        Function.Injective (scalarHom (D.obj E) (R := T))) :
    Function.Bijective (scalarHom E (R := R)) :=
  elim_of_faithfullyFlat_pi_of_isAffineOpen
    (P₁ := fun (T : Type u) [CommRing T] [Algebra R T] ↦
      let D := pullback (p T) (e T) I
      Function.Surjective (scalarHom (D.obj E) (R := T)))
    (P₂ := fun (T : Type u) [CommRing T] [Algebra R T] ↦
      let D := pullback (p T) (e T) I
      Function.Injective (scalarHom (D.obj E) (R := T)))
    (fun A ↦ bijective_scalarHom_of_faithfullyFlat_pi E Y p hp τ e A) hl

/-- Surjectivity on affine neighbourhoods and injectivity after flat extension
suffice for bijectivity of the global action. -/
theorem bijective_scalarAut_of_isAffineOpen
    (hl : ∀ x : Spec (.of R), ∃ U : (Spec (.of R)).Opens, x ∈ U ∧ ∃ hu : IsAffineOpen U,
      let A := Γ(Spec (.of R), U)
      let : Algebra R A := (Spec.preimage hu.fromSpec).hom.toAlgebra
      let D := pullback (p A) (e A) I
      Function.Surjective (scalarAut (D.obj E) A) ∧
      ∀ (T : Type u) [CommRing T] [Algebra A T] [Algebra R T] [IsScalarTower R A T]
        [Module.Flat A T],
        let D := pullback (p T) (e T) I
        Function.Injective (scalarAut (D.obj E) T)) :
    Function.Bijective (scalarAut E R) :=
  elim_of_faithfullyFlat_pi_of_isAffineOpen
    (P₁ := fun (T : Type u) [CommRing T] [Algebra R T] ↦
      let D := pullback (p T) (e T) I
      Function.Surjective (scalarAut (D.obj E) T))
    (P₂ := fun (T : Type u) [CommRing T] [Algebra R T] ↦
      let D := pullback (p T) (e T) I
      Function.Injective (scalarAut (D.obj E) T))
    (fun A ↦ bijective_scalarAut_of_faithfullyFlat_pi E Y p hp τ e A) hl

end TauCeti.AlgebraicGeometry.RelativeDifferenceConnection
