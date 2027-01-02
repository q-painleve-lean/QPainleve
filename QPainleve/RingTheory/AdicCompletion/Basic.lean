/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.Algebra.Module.Submodule.Pointwise

/-! # Finite precision and extensionality on adic completions -/

public section

open AdicCompletion

variable {S T M N : Type*} [CommRing S] [CommRing T] [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module T N] {I : Ideal S} {J : Ideal T}

/-- To compare two outputs at a completed input, one may choose a representative
of that input separately at each precision. -/
theorem AdicCompletion.ext_of_val_mk (x : AdicCompletion I M)
    {u v : AdicCompletion J N}
    (h : ∀ n y, x.val n = Submodule.Quotient.mk y → u.val n = v.val n) : u = v := by
  apply AdicCompletion.ext
  intro n
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  exact h n y hy.symm

/-- Two maps of completions preserving every precision agree if they
agree on the original module. -/
theorem AdicCompletion.ext_of_val_eq {g h : AdicCompletion I M → AdicCompletion J N}
    (hg : ∀ n x y, x.val n = y.val n → (g x).val n = (g y).val n)
    (hh : ∀ n x y, x.val n = y.val n → (h x).val n = (h y).val n)
    (e : ∀ x, g (of I M x) = h (of I M x)) : g = h := by
  funext x
  apply AdicCompletion.ext_of_val_mk x
  intro n y hy
  rw [hg n x (of I M y) hy, hh n x (of I M y) hy, e]

namespace Ideal.FG

open Submodule

variable {R T N : Type*} [Semiring R] [CommRing T] [SMul R T]
    [AddCommGroup N] [Module R N] [Module T N] [IsScalarTower R T N]
    {J : Ideal T} {Q : Submodule R (AdicCompletion J N)} {n : ℕ} (hJ : J.FG)
    (hc : (J ^ n • ⊤ : Submodule T (AdicCompletion J N)).restrictScalars R ≤ Q)

include hJ hc in
/-- The order-`n` residue suffices to compute the quotient class. -/
theorem sub_of_mem_of_val_eq {x : AdicCompletion J N} {y : N}
    (hy : x.val n = Submodule.Quotient.mk y) :
    x - of J N y ∈ Q :=
  hc (SModEq.sub_mem.mp (hJ.smodEq_of_eval_eq N (n := n) (x := x) (m := y) hy))

include hJ hc in
/-- Modulo a submodule containing a power of the ideal, every completed element
has a representative in the original module. -/
theorem range_of_sup_eq_top_of_pow_smul_top_le :
    LinearMap.range ((of J N).restrictScalars R) ⊔ Q = ⊤ := by
  have hd := congrArg (Submodule.restrictScalars R)
    (sup_pow_smul_top_eq_top (AdicCompletion.range_of_sup_smul_top_eq_top hJ N) n)
  rw [restrictScalars_sup, restrictScalars_top, ← LinearMap.range_restrictScalars] at hd
  exact top_le_iff.mp (hd.ge.trans (sup_le_sup_left hc _))

end Ideal.FG
