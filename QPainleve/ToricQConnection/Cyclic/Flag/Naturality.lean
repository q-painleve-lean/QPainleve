/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Quotient
import QPainleve.Algebra.Group.Action.Pow

/-! # Comparison of cyclic quotients with different parameters -/

public noncomputable section

open scoped Pointwise
open MonomialFiber LinearEquiv Submodule

namespace QPainleve.ToricQConnection

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {r : ℕ}

namespace HasCyclicStep

variable {p : Rˣ} {z F : M ≃ₗ[R] M} {m : ℕ} {a u v : ℤ} {L : Submodule R M}
    (c : HasCyclicStep z F m a u v L) (rel : F * z = smulOfUnit p * z * F)
    (t : Fin r → R) (d : Fin r → ℕ)

local notation "T" => z ^ u * F ^ v
local notation "κ" => (a - 1) * ((m : ℤ) - 1) / 2

variable {N : Type*} [AddCommGroup N] [Module R N] {z' F' : N ≃ₗ[R] N} {L' : Submodule R N}
    {u' v' : ℤ}

local notation "T'" => z' ^ u' * F' ^ v'

section

variable (f : M →ₗ[R] N) (ez : ∀ x, f (z x) = z' (f x)) (eF : ∀ x, f (F x) = F' (f x))

include c rel ez eF

/-- An intertwiner takes the parameter lattice to the parameter translate
of the image even if the two parameters use different Bézout solutions. -/
theorem map_parameter_eq (hb : (m : ℤ) * u' + a * v' = 1) :
    ((T) • L).map f = (T') • L.map f := by
  rw [← c.parameter_eq (smulOfUnit_commute p z) (smulOfUnit_commute p F)
    rel (smulOfUnit_smul p _) hb]
  exact (smul_map_restrictScalars_of_forall f (T') (z ^ u' * F ^ v')
    (fun x ↦ (MulAction.apply_ordered_smul (f := f) (z := z) (F := F)
      (z' := z') (F' := F') ez eF u' v' x).symm) L).symm

/-- Preservation of the numerator implies preservation of the denominator. -/
theorem le_comap_parameter (hb : (m : ℤ) * u' + a * v' = 1) (hL : L ≤ L'.comap f) :
    (T) • L ≤ ((T') • L').comap f := by
  rw [← map_le_iff_le_comap, c.map_parameter_eq rel f ez eF hb]
  exact smul_mono_right _ (map_le_iff_le_comap.mpr hL)

/-- The induced map on cyclic quotients intertwines the raw turns. -/
theorem quotientTurn_map (c' : HasCyclicStep z' F' m a u' v' L')
    (rel' : F' * z' = smulOfUnit p * z' * F')
    (hL : L ≤ L'.comap f)
    (x : L.Subquotient ((T) • L)) :
    let hT := c.le_comap_parameter rel f ez eF c'.bezout hL
    Subquotient.map f hL hT (c.quotientTurn rel x) =
      c'.quotientTurn rel' (Subquotient.map f hL hT x) := by
  dsimp only
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [quotientTurn_mk, Subquotient.map_mk, Subquotient.map_mk, quotientTurn_mk]
  exact congrArg Submodule.Quotient.mk (Subtype.ext
    (MulAction.apply_ordered_smul (f := f) (z := z) (F := F)
      (z' := z') (F' := F') ez eF (-a) (m : ℤ) x))

end

/-- Even with different parameters, carrying the intermediate lattices
is equivalent to carrying the flags under the induced quotient isomorphism.
The isomorphism on the numerator determines the one on the denominator. -/
theorem scalarFlagEquiv_map_iff (c' : HasCyclicStep z' F' m a u' v' L')
    (rel' : F' * z' = smulOfUnit p * z' * F')
    (e : M ≃ₗ[R] N) (ez : ∀ x, e (z x) = z' (e x)) (eF : ∀ x, e (F x) = F' (e x))
    (hL : L.map e.toLinearMap = L')
    {r' : ℕ} {t' : Fin r' → R} {d' : Fin r' → ℕ}
    (B : {B // IsScalarFlag (c.quotientTurn rel)
      (fun i ↦ (↑(p ^ κ) : R) * t i) d ⊥ ⊤ B})
    (B' : {B // IsScalarFlag (c'.quotientTurn rel')
      (fun i ↦ (↑(p ^ κ) : R) * t' i) d' ⊥ ⊤ B})
    (j : Fin (r + 1)) (j' : Fin (r' + 1)) :
    let hT : ((T) • L).map e.toLinearMap = (T') • L' :=
      (c.map_parameter_eq rel e.toLinearMap ez eF c'.bezout).trans (congrArg ((T') • ·) hL)
    ((c.scalarFlagEquiv rel t d B).val j).map e.toLinearMap =
      (c'.scalarFlagEquiv rel' t' d' B').val j' ↔
      (B.val j).map (Subquotient.congr e hL hT).toLinearMap = B'.val j' := by
  intro hT
  rw [scalarFlagEquiv_apply, scalarFlagEquiv_apply]
  exact Subquotient.map_intermediate_eq_iff e hL hT _ _

end HasCyclicStep

end QPainleve.ToricQConnection
