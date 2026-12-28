/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Primary.Equivalence
public import QPainleve.LinearAlgebra.Eigenspace.BaseChange
public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.BaseChange

/-! # Primary flags after extension of scalars -/

public section

open Module.End

namespace Submodule

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ}
    {T : Module.End R M} {c : Fin n → R} {d : Fin n → ℕ} {P Q : Submodule R M}
    {F : Fin (n + 1) → Submodule R M}
    {a : ι → R} {b : Fin n → ι}
    (hu : Pairwise fun i j ↦ IsUnit (a i - a j)) (hn : ∀ i, IsNilpotent (c i - a (b i)))

include hu hn
variable (ht : Q ≤ Q.comap T) (hQ : (⨆ i, Q ⊓ T.maxGenEigenspace (a i)) = Q)

include ht hQ

namespace IsScalarFlag

variable (H : IsScalarFlag T c d Q P F) (S : Type*) [CommRing S] [Algebra R S]

include H

/-- Taking images under scalar extension commutes with the restriction
of every intermediate flag step to a primary component. -/
theorem baseChange_inf_primary (j : ι) (k : Fin (n + 1)) :
    (F k ⊓ T.maxGenEigenspace (a j)).baseChange S =
      (F k).baseChange S ⊓ maxGenEigenspace (T.baseChange S) (algebraMap R S (a j)) :=
  baseChange_inf_maxGenEigenspace S hu (H.iSup_inf_maxGenEigenspace hu hn ht hQ k) j

/-- The expected ranks hold after extension if the upper primary
component remains embedded. Other components need not stay embedded. -/
theorem primary_baseChange [DecidableEq ι] (j : ι)
    (hp : Function.Injective ((P ⊓ T.maxGenEigenspace (a j)).subtype.lTensor S)) :
    IsScalarFlag (T.baseChange S) (fun i ↦ algebraMap R S (c i))
      (fun i ↦ if b i = j then d i else 0)
      (Q.baseChange S ⊓ maxGenEigenspace (T.baseChange S) (algebraMap R S (a j)))
      (P.baseChange S ⊓ maxGenEigenspace (T.baseChange S) (algebraMap R S (a j)))
      (fun k ↦ (F k).baseChange S ⊓
        maxGenEigenspace (T.baseChange S) (algebraMap R S (a j))) := by
  have he := H.iSup_inf_maxGenEigenspace hu hn ht hQ (Fin.last n)
  rw [H.last] at he
  have H' := H.primary hn j (fun _ h ↦ hu h)
    (le_map_sup_of_iSup_inf_maxGenEigenspace hu ht hQ j)
  have H'' := H'.baseChange S hp
  simp only [baseChange_inf_maxGenEigenspace S hu hQ, baseChange_inf_maxGenEigenspace S hu he,
    H.baseChange_inf_primary hu hn ht hQ S j] at H''
  exact H''

end IsScalarFlag

end Submodule
