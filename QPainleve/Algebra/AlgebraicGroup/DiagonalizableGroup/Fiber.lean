/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.TensorProduct.Maps
import TauCeti.Algebra.MonoidAlgebra.CosetBasis

/-!
# Fibers of morphisms of diagonalizable groups

Base change of the coset basis gives a free algebra with a universal lift of the point.
-/

public noncomputable section

open Multiplicative TensorProduct MonoidAlgebra

universe u v

namespace TauCeti.DiagonalizableGroup

variable {R : Type u} [CommRing R] {G : Type v} [CommGroup G]

/-- Pulling back a map of diagonalizable groups along a point gives a free
extension algebra with one basis element per coset, carrying a lifted point. -/
theorem exists_extension_with_coset_basis (H : Subgroup G) (χ : H →* Rˣ) :
    ∃ (S : Type (max u v)) (_ : CommRing S) (_ : Algebra R S),
      Nonempty (Module.Basis (G ⧸ H) R S) ∧
      ∃ z : G →* Sˣ, ∀ h : H, z h = Units.map (algebraMap R S) (χ h) := by
  let f := (MonoidAlgebra.lift ℤ R H (Units.coeHom R |>.comp χ)).toRingHom
  let g := mapDomainRingHom ℤ H.subtype
  let _ := f.toAlgebra
  let _ := g.toAlgebra
  let S := R ⊗[ℤ[H]] ℤ[G]
  let b : Module.Basis (G ⧸ H) ℤ[H] ℤ[G] :=
    (TauCeti.MonoidAlgebra.basisCosets ℤ H.subtype Subtype.val_injective).reindex
      (Equiv.cast (congrArg (fun K : Subgroup G ↦ G ⧸ K) H.range_subtype))
  let j : ℤ[G] →ₐ[ℤ[H]] S := Algebra.TensorProduct.includeRight
  refine ⟨S, inferInstance, inferInstance, ⟨b.baseChange R⟩,
    (j.toMonoidHom.comp (of ℤ G)).toHomUnits, ?_⟩
  intro h
  apply Units.ext
  change j (of ℤ G h.val) = algebraMap R S (χ h : R)
  have hg : g (of ℤ H h) = of ℤ G h.val := by simp [g, of_apply]
  have hf : f (of ℤ H h) = (χ h : R) := lift_of _ _
  rw [← hg, ← hf]
  change j (algebraMap ℤ[H] ℤ[G] _) = algebraMap R S (algebraMap ℤ[H] R _)
  rw [j.commutes, ← IsScalarTower.algebraMap_apply]

end TauCeti.DiagonalizableGroup
