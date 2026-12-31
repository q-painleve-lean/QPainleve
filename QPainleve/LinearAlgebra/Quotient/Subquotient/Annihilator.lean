/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Quotient.Subquotient
public import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import TauCeti.LinearAlgebra.End.Aeval

/-! # Polynomial annihilators of a subquotient -/

public section

open Polynomial Module

namespace Submodule.Subquotient

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {P Q : Submodule R M} {D : End R M} (hP : P ≤ P.comap D) (hQ : Q ≤ Q.comap D)

/-- Polynomial evaluation on a subquotient acts on representatives by the
restriction of the original endomorphism to the numerator. -/
@[simp] theorem aeval_map_mk (p : R[X]) (x : P) :
    aeval (map D hP hQ) p (Quotient.mk x) =
      (Quotient.mk (⟨aeval D p x, by
        rw [← End.coe_aeval_restrict_apply D (N := P) (fun _ hx ↦ hP hx) p x]
        exact Subtype.property _⟩ : P) : P.Subquotient Q) := by
  let d : End R P := D.restrict fun _ hx ↦ hP hx
  let W := Q.comap P.subtype
  have hw : W ≤ W.comap d := fun _ hx ↦ hQ hx
  have he : map D hP hQ = W.mapQ W d hw := by
    ext x
    exact map_mk D hP hQ x
  rw [he, End.aeval_mapQ_mk]
  exact congrArg Quotient.mk (Subtype.ext
    (End.coe_aeval_restrict_apply D (N := P) (fun _ hx ↦ hP hx) p x))

/-- Evaluate on a representative and then test membership in the denominator.
Neither submodule needs to be finite or contained in the other. -/
@[simp↓] theorem aeval_map_mk_eq_zero_iff (p : R[X]) (x : P) :
    aeval (map D hP hQ) p (Quotient.mk x) = 0 ↔ aeval D p x ∈ Q := by
  rw [aeval_map_mk, mk_eq_zero_iff]

/-- Annihilating the induced operator is equivalent to taking every
representative in the numerator into the denominator. -/
theorem aeval_map_eq_zero_iff (p : R[X]) :
    aeval (map D hP hQ) p = 0 ↔ P ≤ Q.comap (aeval D p) := by
  rw [LinearMap.ext_iff, Submodule.Quotient.forall]
  simp only [LinearMap.zero_apply, aeval_map_mk_eq_zero_iff, Subtype.forall]
  rfl

include hP hQ in
/-- A finite subquotient admits a common monic denominator even over a
nonreduced base and without any freeness assumption. -/
theorem exists_monic_le_comap_aeval [Module.Finite R (P.Subquotient Q)] :
    ∃ p : R[X], p.Monic ∧ P ≤ Q.comap (aeval D p) := by
  obtain ⟨p, hp, he⟩ := LinearMap.exists_monic_and_aeval_eq_zero R (map D hP hQ)
  exact ⟨p, hp, (aeval_map_eq_zero_iff hP hQ p).mp he⟩

end Submodule.Subquotient
