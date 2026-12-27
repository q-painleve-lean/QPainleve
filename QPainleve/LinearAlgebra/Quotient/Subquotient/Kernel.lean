/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Quotient.Subquotient
import all TauCeti.LinearAlgebra.Quotient.Subquotient

/-!
# Kernels of induced maps on subquotients
-/

public noncomputable section

namespace Submodule.Subquotient

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {p q : Submodule R M} {s t : Submodule R N}
    (f : M →ₗ[R] N) (hp : p ≤ s.comap f) (hq : q ≤ t.comap f)

/-- The kernel is obtained by restricting the numerator to elements
mapping into the target denominator, keeping the denominator unchanged. -/
def kerMapEquiv :
    (p ⊓ t.comap f).Subquotient q ≃ₗ[R] LinearMap.ker (map f hp hq) := by
  let i : (p ⊓ t.comap f).Subquotient q →ₗ[R] p.Subquotient q :=
    map LinearMap.id inf_le_left le_rfl
  have hi : Function.Injective i :=
    (map_injective_iff ..).mpr inf_le_right
  have he : LinearMap.range i = LinearMap.ker (map f hp hq) := by
    unfold i Submodule.Subquotient.map
    erw [Submodule.range_mapQ, Submodule.ker_mapQ, LinearMap.comap_restrict]
    change (LinearMap.range (Submodule.inclusion (inf_le_left : p ⊓ t.comap f ≤ p))).map _ = _
    simp only [Submodule.range_inclusion, Submodule.map_comap_subtype, Submodule.comap_inf,
      Submodule.comap_subtype_self, Submodule.comap_subtype_eq_top.mpr hp, top_inf_eq]
  exact (LinearEquiv.ofInjective i hi).trans (LinearEquiv.ofEq _ _ he)

/-- A representative of a kernel class keeps its underlying numerator vector. -/
@[simp] theorem kerMapEquiv_mk (x : ↥(p ⊓ t.comap f)) :
    (kerMapEquiv f hp hq (Quotient.mk x)).val =
      (Quotient.mk (⟨x.val, x.property.1⟩ : p) : p.Subquotient q) := by
  simp [kerMapEquiv]

end Submodule.Subquotient
