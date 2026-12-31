/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Dual.Kernel.Projective
public import QPainleve.RingTheory.FittingIdeal.Invertible
import QPainleve.RingTheory.FittingIdeal.Rank

/-!
# A closed condition for the kernel of a system to be a line

Suppose the solution spaces on closed fibres have dimension at most one.
The zeroth Fitting ideal of the cokernel of the dual system cuts out the
test algebras over which the actual kernel is an invertible module.
The ideal records the equations on nonreduced test algebras as well.
-/

public section

open scoped TensorProduct
open Module TauCeti

namespace LinearMap

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R M] [Projective R M] [Projective R N]
    (d : M →ₗ[R] N)

local notation "C" => (Dual R M ⧸ range d.dualMap)

/-- A bound on the dimension of all closed-fibre kernels in terms of a
single Fitting ideal. -/
theorem fittingIdeal_coker_dualMap_eq_top_iff (k : ℕ) :
    fittingIdeal R C k = ⊤ ↔ ∀ (I : Ideal R) [I.IsMaximal],
      finrank I.ResidueField (ker (d.baseChange I.ResidueField)) ≤ k := by
  simp_rw [fittingIdeal_eq_top_iff_forall_finrank_fiber_le,
    finrank_ker_baseChange_eq_finrank_coker_dualMap]

/-- The kernel over a test algebra is a line exactly when the zeroth
Fitting ideal dies there, provided the first becomes the unit ideal. -/
theorem invertible_ker_baseChange_iff_fittingIdeal_le_ker_of_map_eq_top
    (S : Type*) [CommRing S] [Algebra R S]
    (h : Ideal.map (algebraMap R S) (fittingIdeal R C 1) = ⊤) :
    Module.Invertible S (ker (d.baseChange S)) ↔
      fittingIdeal R C 0 ≤ RingHom.ker (algebraMap R S) := by
  rw [← invertible_dual_baseChange_iff S h]
  exact ⟨fun _ ↦ Module.Invertible.congr (d.kerBaseChangeEquivDualCokerDualMap S),
    fun _ ↦ Module.Invertible.congr (d.kerBaseChangeEquivDualCokerDualMap S).symm⟩

/-- The kernel is a line after a given base change precisely when
that base change kills the zeroth Fitting ideal of the dual cokernel.
No constant-rank hypothesis on the source is necessary. -/
theorem invertible_ker_baseChange_iff_fittingIdeal_le_ker
    (hd : ∀ (I : Ideal R) [I.IsMaximal],
      finrank I.ResidueField (ker (d.baseChange I.ResidueField)) ≤ 1)
    (S : Type*) [CommRing S] [Algebra R S] :
    Module.Invertible S (ker (d.baseChange S)) ↔
      fittingIdeal R C 0 ≤ RingHom.ker (algebraMap R S) := by
  apply invertible_ker_baseChange_iff_fittingIdeal_le_ker_of_map_eq_top
  rw [(d.fittingIdeal_coker_dualMap_eq_top_iff 1).mpr hd, Ideal.map_top]

/-- Test an ideal defining the line locus after an injective extension
of the test algebra where the given presentation is available. -/
theorem invertible_ker_baseChange_iff_le_ker_of_map_eq_fittingIdeal
    {A : Type*} [CommRing A] [Algebra A R] {J : Ideal A}
    (hJ : J.map (algebraMap A R) = fittingIdeal R C 0)
    (hd : ∀ (I : Ideal R) [I.IsMaximal],
      finrank I.ResidueField (ker (d.baseChange I.ResidueField)) ≤ 1)
    {T U : Type*} [CommRing T] [CommRing U] [Algebra R U]
    (f : A →+* T) (g : T →+* U) (hg : Function.Injective g)
    (h : (algebraMap R U).comp (algebraMap A R) = g.comp f) :
    Module.Invertible U (ker (d.baseChange U)) ↔ J ≤ RingHom.ker f := by
  rw [d.invertible_ker_baseChange_iff_fittingIdeal_le_ker hd, ← hJ,
    Ideal.map_le_iff_le_comap, RingHom.comap_ker, h, RingHom.ker_comp_of_injective f hg]

variable (hd : ∀ (I : Ideal R) [I.IsMaximal],
    finrank I.ResidueField (ker (d.baseChange I.ResidueField)) ≤ 1)
    (S : Type*) [CommRing S] [Algebra R S]

/-- Every Fitting ideal of the dual cokernel is compatible with scalar
extension, even if the kernel itself fails to commute with it. -/
@[simp] theorem fittingIdeal_coker_dualMap_baseChange (k : ℕ) :
    fittingIdeal S (Dual S (S ⊗[R] M) ⧸ range (d.baseChange S).dualMap) k =
      Ideal.map (algebraMap R S) (fittingIdeal R C k) := by
  rw [← fittingIdeal_congr (d.cokerDualMapBaseChangeEquiv S), fittingIdeal_baseChange]

/-- The extended dual cokernel is a line precisely when the first Fitting ideal
extends to the unit ideal and the zeroth vanishes after base change. -/
theorem invertible_coker_dualMap_baseChange_iff :
    Module.Invertible S (Dual S (S ⊗[R] M) ⧸ range (d.baseChange S).dualMap) ↔
      Ideal.map (algebraMap R S) (fittingIdeal R C 1) = ⊤ ∧
        fittingIdeal R C 0 ≤ RingHom.ker (algebraMap R S) := by
  rw [invertible_iff_fittingIdeal, fittingIdeal_coker_dualMap_baseChange,
    fittingIdeal_coker_dualMap_baseChange, Ideal.map_eq_bot_iff_le_ker]

include hd

/-- The intrinsic ideal used for normalized solutions is the same ideal
that cuts out invertibility, without choosing a global coordinate. -/
theorem invertible_ker_baseChange_iff_annihilator_le_ker :
    Module.Invertible S (ker (d.baseChange S)) ↔
      Module.annihilator R C ≤ RingHom.ker (algebraMap R S) := by
  rw [invertible_ker_baseChange_iff_fittingIdeal_le_ker d hd,
    fittingIdeal_zero_eq_annihilator_of_fittingIdeal_one_eq_top
      ((d.fittingIdeal_coker_dualMap_eq_top_iff 1).mpr hd)]

/-- On the closed locus the dual cokernel of the extended system is
itself a line. -/
theorem invertible_coker_dualMap_baseChange
    (h : fittingIdeal R C 0 ≤ RingHom.ker (algebraMap R S)) :
    Module.Invertible S (Dual S (S ⊗[R] M) ⧸ range (d.baseChange S).dualMap) := by
  refine (d.invertible_coker_dualMap_baseChange_iff S).mpr ⟨?_, h⟩
  rw [(d.fittingIdeal_coker_dualMap_eq_top_iff 1).mpr hd, Ideal.map_top]

/-- Over any point of the closed locus, forming the solution line
commutes with every further base change. -/
theorem ker_baseChange_baseChange_of_fittingIdeal_le_ker
    (h : fittingIdeal R C 0 ≤ RingHom.ker (algebraMap R S))
    (T : Type*) [CommRing T] [Algebra S T] :
    ker ((d.baseChange S).baseChange T) = (ker (d.baseChange S)).baseChange T := by
  have := d.invertible_coker_dualMap_baseChange hd S h
  exact (d.baseChange S).ker_baseChange_of_projective_dual_coker T

end LinearMap
