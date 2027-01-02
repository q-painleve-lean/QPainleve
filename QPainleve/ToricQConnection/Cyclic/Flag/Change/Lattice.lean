/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Change.Basic
public import QPainleve.ToricQConnection.Cyclic.Flag.Lattice
import QPainleve.Algebra.Group.MonomialFiber
import QPainleve.RingTheory.LaurentSeries.Rescale.Semilinear
import Mathlib.RingTheory.AdicCompletion.Completeness
import TauCeti.RingTheory.AdicCompletion.Finite

/-!
# Transport of the projective lattice chain at a cyclic end

The comparison is only assumed linear over the coefficient ring.
Boundedness forces it to be semilinear for the change of variable, so
semilinearity of the new difference operator follows from that of the old one.
The cyclic condition reconstructs all the intermediate projective lattices.
-/

public noncomputable section

open scoped LaurentSeries PowerSeries Pointwise
open QPainleve.LaurentSeries TauCeti.LaurentSeries TauCeti Submodule

attribute [local instance] QPainleve.LaurentSeries.isScalarTower_of_powerSeries

namespace QPainleve.ToricQConnection.CyclicEndFlag

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module R⟦X⟧ M]
    [Module R⸨X⸩ M] [IsScalarTower R R⟦X⟧ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M]
    [AddCommGroup N] [Module R N] [Module R⟦X⟧ N]
    [Module R⸨X⸩ N] [IsScalarTower R R⟦X⟧ N] [IsScalarTower R⟦X⟧ R⸨X⸩ N]
    {p b c : Rˣ} {F : M ≃ₗ[R] M} {F' : N ≃ₗ[R] N} {m r : ℕ} {a a' k : ℤ}
    {t t' : Fin r → R} {d : Fin r → ℕ} {L : ProjectiveLattice R⟦X⟧ R⸨X⸩ M}
    {L' : ProjectiveLattice R⟦X⟧ R⸨X⸩ N} {e : M ≃ₗ[R] N}
    (h : IsCyclicCoordinateChange e k b c (coordinate R M) F (coordinate R N) F' m a a' t t'
      (L.toSubmodule.restrictScalars R) (L'.toSubmodule.restrictScalars R))
    (D : CyclicEndFlag p F m a t d L)

/-- A coefficient-linear map rescaling the coordinate and carrying a projective
lattice into a projective lattice is semilinear on the punctured modules. -/
theorem _root_.QPainleve.ToricQConnection.IsCyclicCoordinateChange.map_laurentSeries_smul
    {e : M →ₗ[R] N}
    (hc : ∀ x, e (coordinate R M x) = (b : R) • coordinate R N (e x))
    (he : Set.MapsTo e L.toSubmodule L'.toSubmodule)
    (r : R⸨X⸩) (x : M) : e (r • x) = rescale b r • e x := by
  refine e.map_laurentSeries_smul_of_mapsTo (b := b) ?_ L.span_eq_top
    (IsAdicComplete.of_finite_projective (Ideal.span {(PowerSeries.X : R⟦X⟧)})
      L'.toSubmodule).toIsHausdorff he r x
  intro w
  rw [← coordinate_apply_eq_X_smul, ← coordinate_apply_eq_X_smul]
  exact hc w

include h D in
private theorem semilinear_change (s : R⸨X⸩) (y : N) :
    F' (s • y) = rescale p s • F' y := by
  obtain ⟨x, rfl⟩ := e.surjective y
  obtain ⟨r, rfl⟩ := (rescale b).surjective s
  have hc : rescale b (rescale p r) = rescale p (rescale b r) :=
    DFunLike.congr_fun ((Commute.all b p).map rescale).eq r
  have ht : (coordinate R M ^ k * F) (r • x) =
      rescale p r • (coordinate R M ^ k * F) x := by
    change (coordinate R M ^ k) (F (r • x)) = rescale p r • (coordinate R M ^ k) (F x)
    rw [D.semilinear, coordinate_zpow_apply, coordinate_zpow_apply, Units.smul_def,
      Units.smul_def, smul_comm]
  have he : Set.MapsTo e L.toSubmodule L'.toSubmodule :=
    Submodule.map_le_iff_le_comap.mp h.lattice.le
  have hmap (s : R⸨X⸩) (x : M) : e (s • x) = rescale b s • e x :=
    IsCyclicCoordinateChange.map_laurentSeries_smul (e := e.toLinearMap) h.coord he s x
  apply c.isUnit.smul_left_cancel.mp
  rw [← hmap, ← h.shift, ht, hmap, hc, h.shift,
    smul_comm (c : R)]

include h in
private theorem exists_change :
    ∃ E : CyclicEndFlag p F' m a' t' d L', ∀ j,
      (E.stage j).toSubmodule.restrictScalars R =
        ((D.stage j).toSubmodule.restrictScalars R).map e.toLinearMap := by
  obtain ⟨_, _, H⟩ := h.exists_hasCyclicFlag_map_iff.mpr D.flag
  exact ⟨(stageEquiv D.m_pos (semilinear_change h D) t' d H.cyclic.bezout).symm ⟨_, H⟩,
    stageEquiv_symm_apply _ _ _ _ _ _⟩

/-- Transport a projective lattice flag across a change of complement and frame.
No target semilinearity or choice of parameter is required. -/
def change (D : CyclicEndFlag p F m a t d L)
    (h : IsCyclicCoordinateChange e k b c (coordinate R M) F (coordinate R N) F' m a a' t t'
      (L.toSubmodule.restrictScalars R) (L'.toSubmodule.restrictScalars R)) :
    CyclicEndFlag p F' m a' t' d L' :=
  (exists_change h D).choose

@[simp] theorem restrictScalars_stage_change (j : Fin (r + 1)) :
    ((D.change h).stage j).toSubmodule.restrictScalars R =
      ((D.stage j).toSubmodule.restrictScalars R).map e.toLinearMap :=
  (exists_change h D).choose_spec j

/-- At every integral cut the whole ordered refinement is carried to
the new refinement. The statement includes the intermediate lattices. -/
@[simp] theorem restrictScalars_lattice_change (n : ℤ) (j : Fin (r + 1)) :
    ((D.change h).lattice n j).toSubmodule.restrictScalars R =
      ((D.lattice n j).toSubmodule.restrictScalars R).map e.toLinearMap := by
  obtain ⟨u, v, H⟩ := D.flag
  have hb : (m : ℤ) * (u - k * v) + a' * v = 1 := by
    rw [h.numerator]
    exact MonomialFiber.shear_bezout H.cyclic.bezout k
  rw [restrictScalars_lattice _ hb, D.restrictScalars_lattice H.cyclic.bezout,
    restrictScalars_stage_change,
    IsCyclicCoordinateChange.map_parameter_zpow_smul (e := e.toLinearMap) h.coord h.shift
      H.relation]

@[simp] theorem mem_lattice_change {n : ℤ} {j : Fin (r + 1)} {x : M} :
    e x ∈ (D.change h).lattice n j ↔ x ∈ D.lattice n j := by
  change e x ∈ ((D.change h).lattice n j).toSubmodule.restrictScalars R ↔ _
  rw [restrictScalars_lattice_change, mem_map_equiv, e.symm_apply_apply]
  rfl

@[simp] theorem mem_stage_change {j : Fin (r + 1)} {x : M} :
    e x ∈ (D.change h).stage j ↔ x ∈ D.stage j := by
  simpa using D.mem_lattice_change h (n := 0) (j := j) (x := x)

@[simp] theorem change_refl :
    D.change IsCyclicCoordinateChange.refl = D := by
  apply ext_of_restrictScalars_stage
  intro j
  rw [restrictScalars_stage_change, LinearEquiv.refl_toLinearMap, Submodule.map_id]

/-- Consecutive changes act by their composite, without any further choices
of parameters or lifts to power series lattices. -/
theorem change_change {U : Type*} [AddCommGroup U] [Module R U] [Module R⟦X⟧ U]
    [Module R⸨X⸩ U] [IsScalarTower R R⟦X⟧ U] [IsScalarTower R⟦X⟧ R⸨X⸩ U]
    {b' c' : Rˣ} {F'' : U ≃ₗ[R] U} {a'' k' : ℤ} {t'' : Fin r → R}
    {L'' : ProjectiveLattice R⟦X⟧ R⸨X⸩ U} {f : N ≃ₗ[R] U}
    (g : IsCyclicCoordinateChange f k' b' c' (coordinate R N) F' (coordinate R U) F''
      m a' a'' t' t'' (L'.toSubmodule.restrictScalars R) (L''.toSubmodule.restrictScalars R)) :
    (D.change h).change g = D.change (h.trans g) := by
  apply ext_of_restrictScalars_stage
  intro j
  simp only [restrictScalars_stage_change, LinearEquiv.coe_trans, Submodule.map_comp]

/-- A reverse change over the inverse linear equivalence restores the flag,
even when the shear and units are chosen independently. -/
theorem change_change_of_symm {k' : ℤ} {b' c' : Rˣ}
    (g : IsCyclicCoordinateChange e.symm k' b' c' (coordinate R N) F' (coordinate R M) F
      m a' a t' t (L'.toSubmodule.restrictScalars R) (L.toSubmodule.restrictScalars R)) :
    (D.change h).change g = D := by
  apply ext_of_restrictScalars_stage
  intro j
  rw [restrictScalars_stage_change, restrictScalars_stage_change,
    ← Submodule.map_comp, LinearEquiv.symm_comp, Submodule.map_id]

@[simp] theorem change_symm_change :
    (D.change h).change h.symm = D :=
  D.change_change_of_symm h h.symm

@[simp] theorem change_change_symm (E : CyclicEndFlag p F' m a' t' d L') :
    (E.change h.symm).change h = E :=
  E.change_change_of_symm h.symm h

/-- A change of complement and frame identifies the types of projective
lattice flags on the two semilinear modules. -/
def changeEquiv (p : Rˣ) (d : Fin r → ℕ) :
    CyclicEndFlag p F m a t d L ≃ CyclicEndFlag p F' m a' t' d L' where
  toFun D := D.change h
  invFun E := E.change h.symm
  left_inv D := D.change_symm_change h
  right_inv E := E.change_change_symm h

@[simp] theorem changeEquiv_apply :
    changeEquiv h p d D = D.change h := by rfl

@[simp] theorem changeEquiv_symm_apply (E : CyclicEndFlag p F' m a' t' d L') :
    (changeEquiv h p d).symm E = E.change h.symm := by rfl

end QPainleve.ToricQConnection.CyclicEndFlag
