/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Equivariant
public import Mathlib.RingTheory.Flat.Basic
public import QPainleve.Algebra.Module.Filtration.Grade.Lattice
import QPainleve.Algebra.Module.Filtration.PrincipalParts.Flat
import Mathlib.RingTheory.Flat.Equalizer

/-! # Flat principal parts along primitive rays -/

public section

open Module Function Submodule

namespace QPainleve.IntegralTorus

variable {ι N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R M : Type*} [CommRing R] {q : Rˣ}
    [AddCommGroup M] [Module R M] {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {v : ι → N} {P : ι → ℤ → Submodule R M}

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
    refine flat_quotient_of_lattice_shifts (ha i hv) (he i hv) ?_ (hm i hv)
    intro m
    exact (exists_ray_shift (ι := Unit) (v := fun _ ↦ u) (F := fun _ ↦ P i)
      (fun _ ↦ hp i hv) m).imp fun _ h ↦ h.1 ()
  · rw [extend_apply' _ _ _ hu, Pi.top_apply]
    infer_instance

/-- A flat initial grade on the chosen ray makes every extended cut inclusion
injective after tensoring with any module. -/
theorem injective_lTensor_subtype_extend_of_rayEquivariant (u : N)
    (hp : ∀ i, v i = u → IsRayEquivariant a u (P i))
    (ha : ∀ i, v i = u → Antitone (P i))
    (he : ∀ i, v i = u → (⨆ n, P i n) = ⊤)
    (hm : ∀ i, v i = u → ∃ d : Dual ℤ N, d u = 1)
    (hf : ∀ i, v i = u → Module.Flat R ((P i 0).Subquotient (P i 1)))
    (r : ℤ) (S : Type*) [AddCommGroup S] [Module R S] :
    Injective ((extend v P (fun _ ↦ ⊤) u r).subtype.lTensor S) := by
  have := flat_quotient_extend_of_rayEquivariant (v := v) u hp ha he hm hf r
  let C := extend v P (fun _ ↦ ⊤) u r
  exact C.mkQ.lTensor_injective_of_exact_of_flat C.mkQ_surjective _
    C.subtype_injective (LinearMap.exact_subtype_mkQ _) S

end QPainleve.IntegralTorus
