/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Exchange.Flag
public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.BaseChange
public import QPainleve.RingTheory.Grassmannian.ScalarSteps.Interval.BaseChange

/-! # Exchange in a flag commutes with arbitrary scalar extension -/

public section

open Module Grassmannian
open scoped Module.Grassmannian

namespace Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {T : End R M}
    {a b : R} {r s : ℕ} {U L V : Submodule R M}

variable (S : Type*) [CommRing S] [Algebra R S]

/-- Even in the kernel case, exchange commutes with scalar extension
as soon as the upper endpoint of the two steps stays embedded. -/
theorem IsScalarStep.baseChange_exchangeStep
    (f : IsScalarStep T a r U L) (g : IsScalarStep T b s L V)
    (hv : V ≤ V.comap T) (hu : U ≤ U.comap T)
    (h : CanExchange (Subquotient.map T hv hu) a b r s)
    (hi : Function.Injective (V.subtype.lTensor S)) :
    (exchangeStep T a b r s U V).baseChange S =
      exchangeStep (T.baseChange S) (algebraMap R S a) (algebraMap R S b) r s
        (U.baseChange S) (V.baseChange S) := by
  have lower {Z : Submodule R M} {t : ℕ} {u : R} (k : IsScalarStep T u t Z V) :
      Function.Injective (Z.subtype.lTensor S) := by
    have := k.projective
    exact injective_lTensor_subtype_of_isPure_inclusion
      (isPure_inclusion_of_flat_subquotient k.le) hi
  have he := h.subquotient_baseChange S (f.le.trans g.le) hv hu hi
  obtain ⟨l, m⟩ := (f.exchange_iff g hv hu h _).mpr rfl
  exact ((f.baseChange S (fun _ ↦ lower g)).exchange_iff
    (g.baseChange S (fun _ ↦ hi)) _ _ he _).mp
    ⟨l.baseChange S (fun _ ↦ lower m), m.baseChange S (fun _ ↦ hi)⟩

namespace IsScalarFlag

variable {n : ℕ} {c : Fin n → R} {d : Fin n → ℕ} {Q P : Submodule R M}
    {F : Fin (n + 1) → Submodule R M}
    (H : IsScalarFlag T c d Q P F) {i j : Fin n} (hij : i.succ = j.castSucc)
    (hv : F j.succ ≤ (F j.succ).comap T) (hu : F i.castSucc ≤ (F i.castSucc).comap T)

include H hij

/-- The updated stage commutes with scalar extension even in the
kernel case. Only the top inclusion of the flag is required to stay monic. -/
theorem baseChange_exchangeStep
    (h : CanExchange (Subquotient.map T hv hu) (c i) (c j) (d i) (d j))
    (hp : Function.Injective (P.subtype.lTensor S)) :
    (exchangeStep T (c i) (c j) (d i) (d j) (F i.castSucc) (F j.succ)).baseChange S =
      exchangeStep (T.baseChange S) (algebraMap R S (c i)) (algebraMap R S (c j)) (d i) (d j)
        ((F i.castSucc).baseChange S) ((F j.succ).baseChange S) := by
  obtain ⟨f, g⟩ := H.adjacent hij
  exact f.baseChange_exchangeStep S g hv hu h (H.injective_lTensor_subtype hp j.succ)

end IsScalarFlag

end Submodule
