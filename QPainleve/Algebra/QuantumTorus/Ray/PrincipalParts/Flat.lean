/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Equivariant
public import QPainleve.Algebra.Module.Filtration.PrincipalParts.Flat

/-! # Flat principal parts along one ray -/

public section

open Module Submodule

namespace QPainleve.IntegralTorus

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R M : Type*} [CommRing R] {q : Rˣ}
    [AddCommGroup M] [Module R M] {a : OrientedTorus o h q →ₐ[R] Module.End R M}

/-- At every cut of a primitive exhaustive ray, the principal parts are flat
as soon as the initial grade is flat. -/
theorem IsRayEquivariant.flat_quotient {u : N} {F : ℤ → Submodule R M}
    (hF : IsRayEquivariant a u F) (hanti : Antitone F) (hx : ⨆ j, F j = ⊤)
    (hu : ∃ t : Dual ℤ N, t u = 1) [Module.Flat R ((F 0).Subquotient (F 1))] (n : ℤ) :
    Module.Flat R (M ⧸ F n) := by
  refine flat_quotient_of_lattice_shifts hanti hx ?_ hu
  intro t
  exact (exists_ray_shift (ι := Unit) (v := fun _ ↦ u) (F := fun _ ↦ F)
    (fun _ ↦ hF) t).imp fun _ h ↦ h.1 ()

end QPainleve.IntegralTorus
