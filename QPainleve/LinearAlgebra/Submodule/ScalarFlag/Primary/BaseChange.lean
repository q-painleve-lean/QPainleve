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
variable (hQ : (⨆ i, Q ⊓ T.maxGenEigenspace (a i)) = Q)

include hQ

variable (S : Type*) [CommRing S] [Algebra R S]

/-- Taking images under scalar extension commutes with the restriction
of every intermediate flag step to a primary component. -/
theorem baseChange_inf_primary (h₀ : F 0 = Q) (hm : Monotone F)
    (hs : ∀ (i : Fin n) (x : M), x ∈ F i.succ → T x - c i • x ∈ F i.castSucc)
    (j : ι) (k : Fin (n + 1)) :
    (F k ⊓ T.maxGenEigenspace (a j)).baseChange S =
      (F k).baseChange S ⊓ maxGenEigenspace (T.baseChange S) (algebraMap R S (a j)) := by
  refine baseChange_inf_maxGenEigenspace S
    (iSup_inf_maxGenEigenspace hu hn hQ h₀ hm hs k) j ?_
  intro _ h
  rw [← map_sub]
  exact (hu h).map _

/-- The expected ranks hold after extension if the upper primary
component remains embedded. Other components need not stay embedded. -/
theorem IsScalarFlag.primary_baseChange [DecidableEq ι] (H : IsScalarFlag T c d Q P F)
    (j : ι) (hp : Function.Injective ((P ⊓ T.maxGenEigenspace (a j)).subtype.lTensor S)) :
    IsScalarFlag (T.baseChange S) (fun i ↦ algebraMap R S (c i))
      (fun i ↦ if b i = j then d i else 0)
      (Q.baseChange S ⊓ maxGenEigenspace (T.baseChange S) (algebraMap R S (a j)))
      (P.baseChange S ⊓ maxGenEigenspace (T.baseChange S) (algebraMap R S (a j)))
      (fun k ↦ (F k).baseChange S ⊓
        maxGenEigenspace (T.baseChange S) (algebraMap R S (a j))) := by
  have H' := H.primary_of_split hn hQ j (fun _ h ↦ hu h)
  have H'' := H'.baseChange S hp
  simpa only [← H.first, ← H.last,
    baseChange_inf_primary hu hn hQ S H.first H.monotone H.scalar j] using H''

end Submodule
