/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.Grassmannian.Basic
import TauCeti.LinearAlgebra.LinearMap.Comp

/-! # Kernels, complements and split injections on quotient Grassmannians -/

public noncomputable section

open LinearMap
open scoped Module.Grassmannian

namespace Module.Grassmannian

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {s r : ℕ}
    {P : G(s, M; R)}

variable {N : Type*} [AddCommGroup N] [Module R N] [Module.Finite R M] [Module.Projective R M]
    (hd : ∀ p, rankAtStalk (R := R) M p = s + r)

/-- A subbundle image makes the kernel a subbundle of complementary rank. -/
def ofRangeEq (f : N →ₗ[R] M) (he : range f = P.toSubmodule) : G(r, N; R) :=
  ofSurjective (f.codRestrict P.toSubmodule (fun x ↦ he ▸ mem_range_self _ x))
    (by rw [← range_eq_top, range_codRestrict, he, Submodule.comap_subtype_self])
    (P.rankAtStalk_toSubmodule hd)

@[simp] theorem toSubmodule_ofRangeEq (f : N →ₗ[R] M) (he : range f = P.toSubmodule) :
    (ofRangeEq hd f he).toSubmodule = ker f := by
  rw [ofRangeEq, toSubmodule_ofSurjective, ker_codRestrict]

/-- A complement to a point of quotient rank s has quotient rank r. -/
def ofIsCompl (P : G(s, M; R)) (L : Submodule R M) (hc : IsCompl L P.toSubmodule) :
    G(r, M; R) where
  toSubmodule := L
  finite_quotient := Module.Finite.equiv (L.quotientEquivOfIsCompl _ hc).symm
  projective_quotient := Module.Projective.of_equiv (L.quotientEquivOfIsCompl _ hc).symm
  rankAtStalk_eq p := by
    rw [rankAtStalk_eq_of_equiv (L.quotientEquivOfIsCompl _ hc)]
    exact P.rankAtStalk_toSubmodule hd p

@[simp] theorem toSubmodule_ofIsCompl (P : G(s, M; R)) (L : Submodule R M)
    (hc : IsCompl L P.toSubmodule) : (ofIsCompl hd P L hc).toSubmodule = L := by rfl

variable [Module.Finite R N] [Module.Projective R N] (hn : ∀ p, rankAtStalk (R := R) N p = s)
    (f : N →ₗ[R] M) (g : M →ₗ[R] N) (hg : Function.LeftInverse g f)

/-- A split injection gives a subbundle with the expected quotient rank. -/
def ofLeftInverse : G(r, M; R) :=
  ofIsCompl hd (ofSurjective g hg.surjective hn) (range f) (by
    rw [toSubmodule_ofSurjective]
    exact isCompl_range_ker_of_leftInverse hg)

@[simp] theorem toSubmodule_ofLeftInverse :
    (ofLeftInverse hd hn f g hg).toSubmodule = range f := by
  rw [ofLeftInverse, toSubmodule_ofIsCompl]

end Module.Grassmannian
