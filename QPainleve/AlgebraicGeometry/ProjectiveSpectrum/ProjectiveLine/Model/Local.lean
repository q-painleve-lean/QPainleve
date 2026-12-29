/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Model.Basic
public import QPainleve.AlgebraicGeometry.VectorBundle.Rank.Neighborhood
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible

/-!
# Local models of bundles on the projective line

A finite locally free sheaf on the projective line has constant rank locally on
the base. This gives models over finitely generated ℤ-algebras on affine neighborhoods.
-/

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry

namespace projectiveLine

/-- On the projective line, every point of the base has an affine neighborhood over which
a given finite locally free sheaf has constant rank. -/
theorem exists_isAffineOpen_rank_baseChangeProjection_eq (R : Type u) [CommRing R]
    (E : FiniteLocallyFreeSheaf (projectiveLine R)) (s : Spec (.of R)) :
    ∃ U : (Spec (.of R)).Opens, s ∈ U ∧ ∃ hU : IsAffineOpen U,
      let A := Γ(Spec (.of R), U)
      let : Algebra R A := (Spec.preimage hU.fromSpec).hom.toAlgebra
      ∃ r : ℕ, ∀ x : projectiveLine A, E.rank (baseChangeProjection R A x) = r := by
  let f := projectiveLine R ↘ Spec (.of R)
  obtain ⟨U, hsU, hU, r, hr⟩ := E.exists_isAffineOpen_rank_eq_of_isClosedMap f f.isClosedMap s
    (f.isConnected_preimage_singleton s).isPreconnected
  refine ⟨U, hsU, hU, r, fun x ↦ hr _ ?_⟩
  have h := isPullback_baseChangeProjection_of_spec R (S := Γ(Spec (.of R), U)) hU.fromSpec
  exact hU.range_fromSpec.le ⟨_, congrArg (fun g ↦ g x) h.w⟩

/-- Around each point of the base, an arbitrary vector bundle on the
projective line is obtained by coefficient extension from a constant-rank
bundle over a finitely generated ℤ-algebra, hence a Noetherian ring. -/
theorem exists_isAffineOpen_pullback_iso_adjoin (R : Type u) [CommRing R]
    (E : FiniteLocallyFreeSheaf (projectiveLine R)) (s : Spec (.of R)) :
    ∃ U : (Spec (.of R)).Opens, s ∈ U ∧ ∃ hU : IsAffineOpen U,
      let A := Γ(Spec (.of R), U)
      let : Algebra R A := (Spec.preimage hU.fromSpec).hom.toAlgebra
      ∃ (t : Finset A) (V : FiniteLocallyFreeSheaf (projectiveLine (Algebra.adjoin ℤ (t : Set A))))
        (r : ℕ), (∀ x, V.rank x = r) ∧
        Nonempty ((Scheme.Modules.pullback (baseChangeProjection
          (Algebra.adjoin ℤ (t : Set A)) A)).obj V.obj ≅
            (Scheme.Modules.pullback (baseChangeProjection R A)).obj E.obj) := by
  obtain ⟨U, hsU, hU, r, hr⟩ := exists_isAffineOpen_rank_baseChangeProjection_eq R E s
  refine ⟨U, hsU, hU, ?_⟩
  let A := Γ(Spec (.of R), U)
  let : Algebra R A := (Spec.preimage hU.fromSpec).hom.toAlgebra
  let F := (FiniteLocallyFreeSheaf.pullback (baseChangeProjection R A)).obj E
  have hF : ∀ x, F.rank x = r := by
    intro x
    dsimp only [F]
    rw [FiniteLocallyFreeSheaf.rank_pullback_apply, hr]
  obtain ⟨t, V, hV, e⟩ := exists_pullback_iso_adjoin_of_isConstantRank ℤ A F hF
  dsimp only [F] at e
  rw [FiniteLocallyFreeSheaf.pullback_obj_obj] at e
  exact ⟨t, V, r, hV, e⟩

end projectiveLine

end TauCeti.AlgebraicGeometry
