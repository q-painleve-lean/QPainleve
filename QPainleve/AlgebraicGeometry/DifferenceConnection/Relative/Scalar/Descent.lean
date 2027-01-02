/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.DifferenceConnection.Relative.Scalar.Iso
import QPainleve.AlgebraicGeometry.Modules.Descent.Scalar.AffineOpen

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
private theorem existsUnique_scalarHom_eq_of_faithfullyFlat_pi {ι : Type*} (A : ι → Type u)
    [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)] (j : E ⟶ E)
    (C : ∀ (T : Type u) [CommRing T], Type u)
    (val : ∀ (T : Type u) [CommRing T], C T → T)
    (descend : (∀ i, ∃ c : C (A i),
      val (A i) c • (Scheme.Modules.pullback (p (A i))).map (𝟙 E.sheaf.obj) =
        (Scheme.Modules.pullback (p (A i))).map j.hom.hom.hom) →
      (∀ i k (a b : C (A i ⊗[R] A k)), let T := A i ⊗[R] A k
        val T a • (Scheme.Modules.pullback (p T)).map (𝟙 E.sheaf.obj) =
          (Scheme.Modules.pullback (p T)).map j.hom.hom.hom →
        val T b • (Scheme.Modules.pullback (p T)).map (𝟙 E.sheaf.obj) =
          (Scheme.Modules.pullback (p T)).map j.hom.hom.hom → a = b) →
      ∃! c : C R, val R c • 𝟙 E.sheaf.obj = j.hom.hom.hom)
    (hs : ∀ i, let D := pullback (p (A i)) (e (A i)) I
      ∃ c : C (A i), scalarHom (D.obj E) (val (A i) c) = D.map j)
    (hi : ∀ i k, let T := A i ⊗[R] A k
      let D := pullback (p T) (e T) I
      Function.Injective (fun c : C T ↦ scalarHom (D.obj E) (val T c))) :
    ∃! c : C R, scalarHom E (val R c) ≫ 𝟙 E = j := by
  have he (T : Type u) [CommRing T] [Algebra R T] (c : C T) :
      let D := pullback (p T) (e T) I
      scalarHom (D.obj E) (val T c) = D.map j ↔
        val T c • (Scheme.Modules.pullback (p T)).map (𝟙 E.sheaf.obj) =
          (Scheme.Modules.pullback (p T)).map j.hom.hom.hom := by
    refine Iff.trans ?_ (scalarHom_comp_map_eq_iff E (p T) (e T) (𝟙 E) j (val T c))
    rw [CategoryTheory.Functor.map_id, Category.comp_id]
  simp only [scalarHom_comp_eq_iff]
  apply descend
  · intro i
    obtain ⟨c, hc⟩ := hs i
    exact ⟨c, (he _ c).mp hc⟩
  · intro i k a b T ha hb
    exact hi i k (((he T a).mpr ha).trans ((he T b).mpr hb).symm)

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
  exact existsUnique_scalarHom_eq_of_faithfullyFlat_pi E Y p τ e A j
    (fun T _ ↦ T) (fun _ _ ↦ id)
    (Scheme.Modules.existsUnique_smul_eq_of_faithfullyFlat_pi Y p hp A)
    (fun i ↦ hs i ((pullback (p (A i)) (e (A i)) I).map j)) hi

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
  refine existsUnique_scalarHom_eq_of_faithfullyFlat_pi E Y p τ e A j.hom
    (fun T _ ↦ Tˣ) (fun _ _ ↦ Units.val)
    (Scheme.Modules.existsUnique_units_smul_eq_of_faithfullyFlat_pi Y p hp A) ?_ ?_
  · intro i D
    obtain ⟨c, hc⟩ := hs i (D.mapAut E (.of j))
    refine ⟨c, ?_⟩
    rw [← scalarAut_hom]
    exact congrArg (fun a ↦ a.asIso.hom) hc
  · intro i k T D a b h
    apply hi i k
    exact Aut.ext (Iso.ext (by simpa only [scalarAut_hom] using h))

omit hp in
private theorem existsUnique_scalarHom_comp_eq_of_cover (i j : E ⟶ F)
    (C : ∀ (T : Type u) [CommRing T], Type u)
    (val : ∀ (T : Type u) [CommRing T], C T → T)
    (descend : (∀ x : Spec (.of R), ∃ U : (Spec (.of R)).Opens, x ∈ U ∧ ∃ hu : IsAffineOpen U,
      let A := Γ(Spec (.of R), U)
      let : Algebra R A := (Spec.preimage hu.fromSpec).hom.toAlgebra
      (∃ c : C A, val A c • (Scheme.Modules.pullback (p A)).map i.hom.hom.hom =
        (Scheme.Modules.pullback (p A)).map j.hom.hom.hom) ∧
      ∀ (T : Type u) [CommRing T] [Algebra A T] [Algebra R T] [IsScalarTower R A T]
        [Module.Flat A T] (a b : C T),
        val T a • (Scheme.Modules.pullback (p T)).map i.hom.hom.hom =
          (Scheme.Modules.pullback (p T)).map j.hom.hom.hom →
        val T b • (Scheme.Modules.pullback (p T)).map i.hom.hom.hom =
          (Scheme.Modules.pullback (p T)).map j.hom.hom.hom → a = b) →
      ∃! c : C R, val R c • i.hom.hom.hom = j.hom.hom.hom)
    (hl : ∀ x : Spec (.of R), ∃ U : (Spec (.of R)).Opens, x ∈ U ∧ ∃ hu : IsAffineOpen U,
      let A := Γ(Spec (.of R), U)
      let : Algebra R A := (Spec.preimage hu.fromSpec).hom.toAlgebra
      let D := pullback (p A) (e A) I
      (∃ c : C A, scalarHom (D.obj E) (val A c) ≫ D.map i = D.map j) ∧
      ∀ (T : Type u) [CommRing T] [Algebra A T] [Algebra R T] [IsScalarTower R A T]
        [Module.Flat A T] (a b : C T),
        let D := pullback (p T) (e T) I
        scalarHom (D.obj E) (val T a) ≫ D.map i = D.map j →
        scalarHom (D.obj E) (val T b) ≫ D.map i = D.map j → a = b) :
    ∃! c : C R, scalarHom E (val R c) ≫ i = j := by
  simp only [scalarHom_comp_eq_iff]
  apply descend
  intro x
  obtain ⟨U, hx, hu, h⟩ := hl x
  refine ⟨U, hx, hu, ?_⟩
  intro A _
  refine ⟨?_, ?_⟩
  · obtain ⟨c, hc⟩ := h.1
    exact ⟨c, (scalarHom_comp_map_eq_iff E (p A) (e A) i j (val A c)).mp hc⟩
  · intro T _ _ _ _ _ a b ha hb
    exact h.2 T a b ((scalarHom_comp_map_eq_iff E (p T) (e T) i j (val T a)).mpr ha)
      ((scalarHom_comp_map_eq_iff E (p T) (e T) i j (val T b)).mpr hb)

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
  existsUnique_scalarHom_comp_eq_of_cover E Y p τ e i j
    (fun T _ ↦ T) (fun _ _ ↦ id)
    (Scheme.Modules.existsUnique_smul_eq_of_isAffineOpen Y p hp) hl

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
  existsUnique_scalarHom_comp_eq_of_cover E Y p τ e i j
    (fun T _ ↦ Tˣ) (fun _ _ ↦ Units.val)
    (Scheme.Modules.existsUnique_units_smul_eq_of_isAffineOpen Y p hp) hl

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
    Function.Bijective (scalarHom E (R := R)) := by
  rw [bijective_scalarHom_iff_existsUnique E (Iso.refl E)]
  intro j
  apply existsUnique_scalarHom_comp_eq_of_isAffineOpen E Y p hp τ e
  intro x
  obtain ⟨U, hx, hu, h⟩ := hl x
  refine ⟨U, hx, hu, ?_⟩
  intro A _ D
  simp only [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.comp_id]
  exact ⟨h.1 (D.map j), fun T _ _ _ _ _ _ _ ha hb ↦ h.2 T (ha.trans hb.symm)⟩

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
    Function.Bijective (scalarAut E R) := by
  rw [bijective_scalarAut_iff_existsUnique E (Iso.refl E)]
  intro j
  apply existsUnique_unit_scalarHom_comp_eq_of_isAffineOpen E Y p hp τ e
  intro x
  obtain ⟨U, hx, hu, h⟩ := hl x
  refine ⟨U, hx, hu, ?_⟩
  intro A _ D
  refine ⟨?_, ?_⟩
  · obtain ⟨c, hc⟩ := h.1 (D.mapAut E (.of j))
    refine ⟨c, ?_⟩
    rw [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.comp_id, ← scalarAut_hom]
    exact congrArg (fun a ↦ a.asIso.hom) hc
  · intro T _ _ _ _ _ a b D' ha hb
    rw [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.comp_id, ← scalarAut_hom] at ha hb
    exact h.2 T (Aut.ext (Iso.ext (ha.trans hb.symm)))

end TauCeti.AlgebraicGeometry.RelativeDifferenceConnection
