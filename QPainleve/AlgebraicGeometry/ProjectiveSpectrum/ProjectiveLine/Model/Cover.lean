/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Model.Local

/-!
# A finite affine cover with Noetherian models

The same finite list of models works for every twist and every further
change of coefficients. In particular any eventual bound on twists for
the models can be made uniform by taking a finite maximum.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

local notation "𝒪(" T "," n ")" =>
  Proj.twistingSheaf (TauCeti.SymmetricAlgebra.homogeneousSubmodule T (Fin 2 → T)) n
local notation "PB(" R "," A ")" => pullback (baseChangeProjection R A)

/-- On a finite affine open cover of the base, all twists of a vector
bundle come from twists of fixed-rank bundles over finitely generated ℤ-algebras.
The comparisons work over every affine test scheme in the cover. -/
theorem exists_finite_isAffineOpen_cover_pullback_twist_iso
    (R : Type u) [CommRing R] (E : FiniteLocallyFreeSheaf (projectiveLine R)) :
    ∃ 𝒰 : Finset (Spec (.of R)).Opens, (∀ s : Spec (.of R), ∃ U ∈ 𝒰, s ∈ U) ∧
      ∀ U ∈ 𝒰, ∃ (hU : IsAffineOpen U) (B : CommRingCat.{u}) (_ : Algebra.FiniteType ℤ B)
        (p : Spec Γ(Spec (.of R), U) ⟶ Spec B)
        (V : FiniteLocallyFreeSheaf (projectiveLine B)) (r : ℕ),
        (∀ x, V.rank x = r) ∧
          ∀ {C : CommRingCat.{u}} (q : Spec C ⟶ Spec Γ(Spec (.of R), U)) (n : ℤ),
            let : Algebra B C := (Spec.preimage (q ≫ p)).hom.toAlgebra
            let : Algebra R C := (Spec.preimage (q ≫ hU.fromSpec)).hom.toAlgebra
            Nonempty ((PB(B,C)).obj (V.obj ⊗ 𝒪(B,n)) ≅ (PB(R,C)).obj (E.obj ⊗ 𝒪(R,n))) := by
  classical
  choose U hs h using exists_isAffineOpen_pullback_iso_adjoin R E
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun s ↦ (U s).carrier)
    (fun s ↦ (U s).isOpen) (fun s _ ↦ Set.mem_iUnion.mpr ⟨s, hs s⟩)
  refine ⟨t.image U, fun s ↦ ?_, ?_⟩
  · obtain ⟨x, hx, hxs⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ s))
    exact ⟨U x, Finset.mem_image_of_mem _ hx, hxs⟩
  intro W hW
  obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hW
  obtain ⟨hU, a, V, r, hV, ⟨e⟩⟩ := h s
  let A := Γ(Spec (.of R), U s)
  let hRA : Algebra R A := (Spec.preimage hU.fromSpec).hom.toAlgebra
  let B := Algebra.adjoin ℤ (a : Set A)
  have hB : Algebra.FiniteType ℤ B :=
    B.fg_iff_finiteType.mp (Subalgebra.fg_def.mpr ⟨_, a.finite_toSet, rfl⟩)
  let p := Spec.map (CommRingCat.ofHom (algebraMap B A))
  refine ⟨hU, .of B, hB, p, V, r, hV, ?_⟩
  intro C q n
  obtain ⟨b⟩ := nonempty_pullback_twist_iso_of_spec B A C p rfl q e n
  obtain ⟨c⟩ := nonempty_pullback_twist_iso_of_spec R A C (hRA := hRA)
    hU.fromSpec (Spec.map_preimage hU.fromSpec) q (Iso.refl ((PB(R,A)).obj E.obj)) n
  exact ⟨b ≪≫ c.symm⟩

end TauCeti.AlgebraicGeometry.projectiveLine
