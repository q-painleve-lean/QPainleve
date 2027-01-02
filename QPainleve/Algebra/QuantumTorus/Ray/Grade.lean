/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Equivariant
public import TauCeti.LinearAlgebra.Quotient.Subquotient
import QPainleve.Algebra.QuantumTorus.Ray.Intertwiner

/-! # Injectivity and surjectivity on the grades of a primitive ray -/

public section

open scoped Pointwise
open Module TauCeti Multiplicative TwistedMonoidAlgebra Submodule Function

namespace QPainleve.IntegralTorus.IsRayEquivariant

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {R M M' : Type*} [CommRing R] {q : Rˣ}
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {b : OrientedTorus o h q →ₐ[R] Module.End R M'} {f : M →ₗ[R] M'}
    {v : N} {P : ℤ → Submodule R M} {Q : ℤ → Submodule R M'}
    (hp : IsRayEquivariant a v P) (hq : IsRayEquivariant b v Q)
    (hu : IsPrimitive v) (he : ∀ z, Semiconj f (a z) (b z))
    (hf : ∀ i, P i ≤ (Q i).comap f)

include hp hq hu he

/-- All grade maps of an intertwiner on a primitive ray are surjective
as soon as this holds in one degree. -/
theorem surjective_subquotient_map_of_surjective {k : ℤ}
    (hs : Surjective (Subquotient.map f (hf k) (hf (k + 1)))) (n : ℤ) :
    Surjective (Subquotient.map f (hf n) (hf (n + 1))) := by
  let B (i : ℤ) := (P i).map f ⊔ Q (i + 1)
  have hb : IsRayEquivariant b v B := by
    rw [isRayEquivariant_def]
    intro m i
    dsimp only [B]
    rw [Submodule.smul_sup', (isRayEquivariant_def _ _ _).mp (hp.map he) m i,
      (isRayEquivariant_def _ _ _).mp hq m, add_right_comm i 1]
  rw [Subquotient.map_surjective_iff] at hs ⊢
  simpa only [add_sub_cancel] using (hq.le_iff_add_of_equivariant hu hb k k (n - k)).mp hs

/-- Testing injectivity of one grade map likewise suffices, without
any dimension assumptions. -/
theorem injective_subquotient_map_of_injective {k : ℤ}
    (hi : Injective (Subquotient.map f (hf k) (hf (k + 1)))) (n : ℤ) :
    Injective (Subquotient.map f (hf n) (hf (n + 1))) := by
  obtain ⟨m, hm⟩ := isPrimitive_def.mp hu
  let l := (k - n) • m
  have hl : l v = k - n := by simp [l, hm]
  rw [Subquotient.map_injective_iff] at hi ⊢
  rintro x ⟨hx, hx'⟩
  apply (hp.smul_mem_iff l (n + 1) x).mp
  rw [show n + 1 + l v = k + 1 by omega]
  apply hi
  apply mem_inf.mpr
  constructor
  · simpa only [hl, add_sub_cancel] using (hp.smul_mem_iff l n x).mpr hx
  · apply mem_comap.mpr
    change f (a (of (ofAdd l)) x) ∈ _
    rw [he _ x]
    have ht := (hq.smul_mem_iff l (n + 1) (f x)).mpr hx'
    rwa [show n + 1 + l v = k + 1 by omega] at ht

end QPainleve.IntegralTorus.IsRayEquivariant
