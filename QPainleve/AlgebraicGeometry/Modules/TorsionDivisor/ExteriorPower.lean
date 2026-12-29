/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.TorsionDivisor.LineBundle
public import QPainleve.AlgebraicGeometry.Modules.TorsionDivisor.Determinant
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.ExteriorPower.Length

/-!
# Torsion divisors and the top exterior power

For an injection between bundles of the same rank, taking the determinant preserves
the cokernel length at every codimension-one point, even on a singular integral scheme.
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank

variable {X : Scheme.{u}} [IsIntegral X] {r : ℕ} {E F : FixedRank X r}
  (φ : E ⟶ F) [Mono φ.hom.hom]

/-- An injection between bundles of equal rank has torsion cokernel. -/
theorem genericPoint_notMem_stalkSupport_cokernel :
    genericPoint X ∉ (cokernel φ.hom.hom).stalkSupport :=
  FiniteLocallyFreeSheaf.genericPoint_notMem_stalkSupport_cokernel φ.hom
    (genericFiber_map_bijective φ.hom ((E.rank_apply _).trans (F.rank_apply _).symm)).surjective

omit [IsIntegral X] [Mono φ.hom.hom] in
private theorem cokernel_determinant_eq :
    cokernel ((determinant X r).map φ).hom =
      cokernel ((exteriorPower X r).map φ.hom).hom := by
  have hcongr {A A' B B' : X.Modules} (h₁ : A' = A) (h₂ : B = B') (f : A ⟶ B) :
      cokernel (eqToHom h₁ ≫ f ≫ eqToHom h₂) = cokernel f := by
    subst h₁ h₂
    simp
  rw [determinant_map_hom, exteriorPower_map_hom]
  exact (hcongr _ _ _).trans (hcongr _ _ _).symm

/-- The determinant of an injection between bundles of equal rank has torsion cokernel. -/
theorem genericPoint_notMem_stalkSupport_cokernel_determinant :
    genericPoint X ∉ (cokernel ((determinant X r).map φ).hom).stalkSupport := by
  have := mono_determinant_map_hom φ
  exact InvertibleSheaf.genericPoint_notMem_stalkSupport_cokernel _ _ _

variable [IsNoetherian X]

/-- Taking the determinant preserves the divisor of the cokernel. -/
theorem torsionDivisor_cokernel_determinant :
    (cokernel ((determinant X r).map φ).hom).torsionDivisor
        (genericPoint_notMem_stalkSupport_cokernel_determinant φ) =
      (cokernel φ.hom.hom).torsionDivisor (genericPoint_notMem_stalkSupport_cokernel φ) := by
  apply WeilDivisor.ext
  intro p
  have := krullDimLE_of_coheight_le p.property.le
  rw [coeff_torsionDivisor, coeff_torsionDivisor, cokernel_determinant_eq]
  exact congrArg (fun n : ENat ↦ (n.toNat : ℤ)) (length_stalk_cokernel_exteriorPower_top
    φ.hom p (E.rank_apply p) (F.rank_apply p) (φ.hom.hom.stalkₗ_injective_of_mono p))

/-- On a locally factorial scheme the two cokernels have the same Picard class. -/
theorem torsionClass_cokernel_determinant
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)] :
    (cokernel ((determinant X r).map φ).hom).torsionClass
        (genericPoint_notMem_stalkSupport_cokernel_determinant φ) =
      (cokernel φ.hom.hom).torsionClass (genericPoint_notMem_stalkSupport_cokernel φ) := by
  rw [torsionClass_def, torsionClass_def, torsionDivisor_cokernel_determinant]

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank
