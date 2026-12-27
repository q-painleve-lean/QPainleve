/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Charpoly.Semilinear
public import TauCeti.RingTheory.LaurentSeries.RatFunc
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Horizontal endomorphisms of a rational q-difference module

For a shift of infinite order the characteristic polynomial of a horizontal
endomorphism has constant coefficients. Over an algebraically closed constant
field one of its constant eigenspaces is nonzero and stable under the shift.
This gives the scalar endomorphism assertion of §3.3 for a simple module.
-/

public section

open scoped RatFunc Polynomial
open Module Polynomial

namespace QPainleve.ToricQConnection

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {K V : Type*} [Field K] [AddCommGroup V] [Module (RatFunc K) V]
  [FiniteDimensional (RatFunc K) V] {q : Kˣ}
  {F : V ≃ₛₗ[((TauCeti.RatFunc.rescale q).toRingEquiv : RatFunc K →+* RatFunc K)] V}
  {f : End (RatFunc K) V}

/-- All coefficients of a horizontal characteristic polynomial descend to constants. -/
theorem charpoly_mem_lifts_of_horizontal (hq : ¬IsOfFinOrder q) (h : Function.Commute F f) :
    f.charpoly ∈ Polynomial.lifts RatFunc.C := by
  apply (Polynomial.lifts_iff_coeff_lifts _).mpr
  intro i
  rw [← RatFunc.rescale_eq_self_iff_mem_range_C hq]
  have hh := Function.Semiconj.charpoly_map_of_semilinear (e := F) (f := f) (g := f) h
  simpa only [coeff_map] using! congrArg (fun p ↦ p.coeff i) hh

/-- Schur's lemma for a simple rational difference module over algebraically
closed constants. Simplicity is expressed by the absence of proper nonzero
shift-stable rational subspaces. -/
theorem exists_eq_smul_one_of_horizontal [IsAlgClosed K] (hq : ¬IsOfFinOrder q)
    (hs : ∀ W : Submodule (RatFunc K) V, Set.MapsTo F W W → W = ⊥ ∨ W = ⊤)
    (h : Function.Commute F f) : ∃ c : K, f = RatFunc.C c • (1 : End (RatFunc K) V) := by
  by_cases hv : Subsingleton V
  · exact ⟨0, Subsingleton.elim _ _⟩
  have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hv
  obtain ⟨p, hp⟩ := charpoly_mem_lifts_of_horizontal hq h
  change p.map RatFunc.C = f.charpoly at hp
  have hp0 : p.degree ≠ 0 := by
    intro he
    have hm := f.charpoly_natDegree
    rw [← hp, natDegree_map,
      show p.natDegree = 0 by simp [natDegree, he]] at hm
    exact (Module.finrank_pos (R := RatFunc K) (M := V)).ne hm
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root p hp0
  have he : f.HasEigenvalue (RatFunc.C c) := by
    rw [End.hasEigenvalue_iff_isRoot_charpoly, ← hp]
    exact hc.map _
  have hs' : Set.MapsTo F (f.eigenspace (RatFunc.C c)) (f.eigenspace (RatFunc.C c)) := by
    intro x hx
    rw [SetLike.mem_coe, End.mem_eigenspace_iff] at hx ⊢
    rw [← h, hx, map_smulₛₗ]
    simp
  have htop := (hs _ hs').resolve_left (End.hasEigenvalue_iff.mp he)
  exact ⟨c, LinearMap.ext fun x ↦ End.mem_eigenspace_iff.mp (htop ▸ Submodule.mem_top)⟩

end QPainleve.ToricQConnection
