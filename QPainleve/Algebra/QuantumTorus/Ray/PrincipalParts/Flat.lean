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

open Module Function Submodule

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

variable {ι : Type*} {v : ι → N} {P : ι → ℤ → Submodule R M}

/-- A flat initial grade suffices for flat principal parts at every cut.
An absent ray has zero principal parts. Only the data along the chosen
direction enter the hypotheses. -/
theorem flat_quotient_extend_of_rayEquivariant (u : N)
    (hp : ∀ i, v i = u → IsRayEquivariant a u (P i))
    (ha : ∀ i, v i = u → Antitone (P i))
    (he : ∀ i, v i = u → (⨆ n, P i n) = ⊤)
    (hm : ∀ i, v i = u → ∃ d : Dual ℤ N, d u = 1)
    (hf : ∀ i, v i = u → Module.Flat R ((P i 0).Subquotient (P i 1)))
    (r : ℤ) : Module.Flat R (M ⧸ extend v P (fun _ ↦ ⊤) u r) := by
  classical
  by_cases hu : ∃ i, v i = u
  · rw [extend_def, dite_eq_left hu]
    let i := hu.choose
    have hv : v i = u := hu.choose_spec
    have := hf i hv
    exact (hp i hv).flat_quotient (ha i hv) (he i hv) (hm i hv) r
  · rw [extend_apply' _ _ _ hu, Pi.top_apply]
    infer_instance

end QPainleve.IntegralTorus
