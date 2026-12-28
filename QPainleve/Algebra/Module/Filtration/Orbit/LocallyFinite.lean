/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Orbit.Basic
public import TauCeti.LinearAlgebra.End.OrbitSpan

/-! # Locally finite vectors and filtration jumps -/

public section

open TauCeti Submodule

namespace Module.End

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
    {F : ℤ → Submodule K V} {T : Module.End K V} {b : ℤ}

/-- A vector with a jump has independent forward iterates under a nonzero
shift. Neither invertibility of the operator nor separation is needed. -/
theorem linearIndependent_iterate_of_shift (ha : Antitone F)
    (ht : ∀ n x, T x ∈ F (n + b) ↔ x ∈ F n) (hb : b ≠ 0)
    {x : V} {l : ℤ} (hx : HasFiltrationJump F x l) :
    LinearIndependent K (fun n : ℕ ↦ T^[n] x) := by
  have hd : Function.Injective fun n : ℕ ↦ l + n * b :=
    fun _ _ he ↦ Int.ofNat_inj.mp (mul_right_cancel₀ hb (add_left_cancel he))
  refine HasFiltrationJump.linearIndependent_of_injective ha hd fun n a h ↦
    (hasFiltrationJump_smul_iff h).mpr ?_
  have step : ∀ p : ℤ × V, HasFiltrationJump F (T p.2) (p.1 + b) ↔
      HasFiltrationJump F p.2 p.1 := by
    intro p
    rw [hasFiltrationJump_iff, add_right_comm _ b, ht, ht, hasFiltrationJump_iff]
  simpa only [Prod.map_iterate, Prod.map_apply, add_right_iterate, nsmul_eq_mul] using
    (Function.iterate_iff (P := fun p : ℤ × V ↦ HasFiltrationJump F p.2 p.1)
      (f := Prod.map (· + b) T) step n (l, x)).mpr hx

/-- On an exhaustive row of nonzero shift, polynomial torsion is contained
in every step, even when the row has a nonzero intersection. -/
theorem locallyFiniteSubmodule_le_iInf_of_shift (ha : Antitone F) (he : ⨆ n, F n = ⊤)
    (ht : ∀ n x, T x ∈ F (n + b) ↔ x ∈ F n) (hb : b ≠ 0) :
    T.locallyFiniteSubmodule ≤ ⨅ n, F n := by
  intro x hx
  obtain ⟨l, hl⟩ := (mem_iSup_of_directed F ha.directed_le (x := x)).mp
    (by rw [he]; exact mem_top)
  refine (mem_iInf _).mpr fun n ↦ ?_
  by_contra hn
  obtain ⟨_, -, -, hj⟩ := exists_hasFiltrationJump_of_mem_of_notMem ha hl hn
  have := (mem_locallyFiniteSubmodule T x).mp hx
  exact Module.Finite.not_linearIndependent_of_infinite _
    (linearIndependent_span (linearIndependent_iterate_of_shift ha ht hb hj))

end Module.End
