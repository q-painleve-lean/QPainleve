/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.Flag.Surjectivity
public import QPainleve.RingTheory.Flat.LocallyFree

/-! # Descent of flag surjectivity by local ranks -/

public section

namespace Submodule

/-- Surjectivity descends from the last stage if each source grade is a quotient
of a finite flat module and the corresponding target grade is finite flat with
the same rank as that module at every maximal ideal. -/
theorem map_eq_of_map_last_of_rankAtStalk_eq {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] {n : ℕ}
    {C : Fin (n + 1) → Submodule R M} {D : Fin (n + 1) → Submodule R N}
    {f : M →ₗ[R] N} (hm : Monotone D) (hf : ∀ i, (C i).map f ≤ D i)
    (hp : (C (Fin.last n)).map f = D (Fin.last n))
    {X : Fin n → Type*} [∀ i, AddCommGroup (X i)] [∀ i, Module R (X i)]
    [∀ i, Module.Finite R (X i)] [∀ i, Module.Flat R (X i)]
    [∀ i : Fin n, Module.Finite R ((D i.succ).Subquotient (D i.castSucc))]
    [∀ i : Fin n, Module.Flat R ((D i.succ).Subquotient (D i.castSucc))]
    (π : ∀ i : Fin n, X i →ₗ[R] (C i.succ).Subquotient (C i.castSucc))
    (hπ : ∀ i, Function.Surjective (π i))
    (hr : ∀ (i : Fin n) (m : Ideal R) [m.IsMaximal],
      Module.rankAtStalk (X i) ⟨m, inferInstance⟩ =
        Module.rankAtStalk ((D i.succ).Subquotient (D i.castSucc)) ⟨m, inferInstance⟩)
    (j : Fin (n + 1)) : (C j).map f = D j :=
  map_eq_of_map_last hm hf hp (fun i _ hs ↦
    Module.injective_of_surjective_of_rankAtStalk_eq (hπ i) hs (hr i)) j

end Submodule
