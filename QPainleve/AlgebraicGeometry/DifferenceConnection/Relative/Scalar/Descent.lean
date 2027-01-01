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

/-- Automorphisms are precisely scalars if the action is surjective on
a finite affine fpqc cover and remains injective over the members of the
cover. -/
theorem bijective_scalarAut_of_faithfullyFlat_pi {ι : Type*} [Finite ι] (A : ι → Type u)
    [∀ i, CommRing (A i)] [∀ i, Algebra R (A i)] [Module.FaithfullyFlat R (∀ i, A i)]
    (hs : ∀ i, let D := pullback (p (A i)) (e (A i)) I
      Function.Surjective (scalarAut (D.obj E) : (A i)ˣ →* Aut (D.obj E)))
    (hi : ∀ i (T : Type u) [CommRing T] [Algebra R T] (_ : A i →ₐ[R] T),
      let D := pullback (p T) (e T) I
      Function.Injective (scalarAut (D.obj E) : Tˣ →* Aut (D.obj E))) :
    Function.Bijective (scalarAut E : Rˣ →* Aut E) := by
  rw [bijective_scalarAut_iff]
  intro j
  have he (T : Type u) [CommRing T] [Algebra R T] (c : Tˣ) :
      let D := pullback (p T) (e T) I
      scalarAut (D.obj E) c = D.mapAut E (.of j) ↔
        (c : T) • (Scheme.Modules.pullback (p T)).map (𝟙 E.sheaf.obj) =
          (Scheme.Modules.pullback (p T)).map j.hom.hom.hom.hom := by
    let D := pullback (p T) (e T) I
    refine Iff.trans ?_ (scalarHom_comp_map_eq_iff E (p T) (e T) (𝟙 E) j.hom (c : T))
    rw [CategoryTheory.Functor.map_id, Category.comp_id, ← scalarAut_hom]
    exact ⟨fun h ↦ congrArg (fun a ↦ a.asIso.hom) h, fun h ↦ Aut.ext (Iso.ext h)⟩
  apply Scheme.Modules.existsUnique_units_smul_eq_of_faithfullyFlat_pi Y p hp A
  · intro i
    obtain ⟨c, hc⟩ := hs i ((pullback (p (A i)) (e (A i)) I).mapAut E (.of j))
    exact ⟨c, (he _ c).mp hc⟩
  · intro i T _ _ φ a b ha hb
    exact hi i T φ (((he T a).mpr ha).trans ((he T b).mpr hb).symm)

/-- A unique unit comparing two horizontal morphisms descends from affine
neighbourhoods on which such a comparison exists uniquely after any base change. -/
theorem existsUnique_scalarHom_comp_eq_of_isAffineOpen (i j : E ⟶ F)
    (hl : ∀ x : Spec (.of R), ∃ U : (Spec (.of R)).Opens, x ∈ U ∧ ∃ hu : IsAffineOpen U,
      let A := Γ(Spec (.of R), U)
      let : Algebra R A := (Spec.preimage hu.fromSpec).hom.toAlgebra
      ∀ (T : Type u) [CommRing T] [Algebra A T] [Algebra R T] [IsScalarTower R A T],
      let D := pullback (p T) (e T) I
      ∃! c : Tˣ, scalarHom (D.obj E) (c : T) ≫ D.map i = D.map j) :
    ∃! c : Rˣ, scalarHom E (c : R) ≫ i = j := by
  simp only [scalarHom_comp_eq_iff]
  apply Scheme.Modules.existsUnique_units_smul_eq_of_isAffineOpen Y p hp
  intro x
  obtain ⟨U, hx, hu, h⟩ := hl x
  refine ⟨U, hx, hu, ?_⟩
  intro _ _ T _ _ _ _
  exact (existsUnique_congr fun c : Tˣ ↦
    scalarHom_comp_map_eq_iff E (p T) (e T) i j (c : T)).mp (h T)

/-- It suffices to identify the automorphisms with the base units on
test algebras over affine neighbourhoods. The given models of the base
changes need no coherence data. -/
theorem bijective_scalarAut_of_isAffineOpen
    (hl : ∀ x : Spec (.of R), ∃ U : (Spec (.of R)).Opens, x ∈ U ∧ ∃ hu : IsAffineOpen U,
      let A := Γ(Spec (.of R), U)
      let : Algebra R A := (Spec.preimage hu.fromSpec).hom.toAlgebra
      ∀ (T : Type u) [CommRing T] [Algebra A T] [Algebra R T] [IsScalarTower R A T],
      let D := pullback (p T) (e T) I
      Function.Bijective (scalarAut (D.obj E) : Tˣ →* Aut (D.obj E))) :
    Function.Bijective (scalarAut E : Rˣ →* Aut E) := by
  rw [bijective_scalarAut_iff_existsUnique E (Iso.refl E)]
  intro j
  apply existsUnique_scalarHom_comp_eq_of_isAffineOpen E Y p hp τ e
  intro x
  obtain ⟨U, hx, hu, h⟩ := hl x
  refine ⟨U, hx, hu, ?_⟩
  intro _ _ T _ _ _ _
  let D := pullback (p T) (e T) I
  exact (bijective_scalarAut_iff_existsUnique (D.obj E) (D.mapIso (Iso.refl E))).mp (h T)
    (D.mapIso j)

end TauCeti.AlgebraicGeometry.RelativeDifferenceConnection
