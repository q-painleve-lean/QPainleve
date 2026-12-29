/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Detection
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Geometric.Fiber
public import QPainleve.AlgebraicGeometry.VectorBundle.Field
import QPainleve.AlgebraicGeometry.Modules.Pushforward.FiniteSupport.Criterion
import QPainleve.AlgebraicGeometry.Modules.StalkSupport.GeometricFiber

/-! # The geometric and numerical criteria for graph lines

Over an arbitrary base, proper support and flatness suffice to turn
geometric graph presentations into a single graph over the original
scheme. The geometric tests can also be expressed without sections,
using finiteness of the support and dimension one of global sections.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- The presentation by a section on each geometric fibre is equivalent to
the intrinsic graph-line property there. Sections over a field are closed. -/
theorem hasGeometricGraphLines_iff_graphLineProperty {X S : Scheme.{u}} (M : X.Modules)
    (f : X ⟶ S) :
    M.HasGeometricGraphLines f ↔
      ∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ S),
        (Limits.pullback.snd f g).graphLineProperty
          ((pullback (Limits.pullback.fst f g)).core.obj ⟨M⟩) := by
  rw [M.hasGeometricGraphLines_iff]
  refine forall_congr' fun K ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun g ↦ ?_
  rw [Scheme.Hom.graphLineProperty_iff_exists_closed]
  exact ⟨fun ⟨σ, L, e⟩ ↦
    ⟨σ, isClosedImmersion_of_comp_eq_id _ σ.section_ σ.id, L, e⟩,
    fun ⟨σ, _, L, e⟩ ↦ ⟨σ, L, e⟩⟩

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S) (M : Core X.Modules)

/-- Recognition on geometric fibres. All the finiteness, properness and
flatness conditions here are necessary, including for nonseparated `f`. -/
theorem graphLineProperty_iff_geometric :
    f.graphLineProperty M ↔
      ∃ (_ : M.of.IsQuasicoherent)
        (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M.of, U)),
        IsProper ((M.of.annihilator hM).subschemeι ≫ f) ∧ M.of.IsFlatOver f ∧
        M.of.HasGeometricGraphLines f := by
  constructor
  · intro h
    obtain ⟨hQ, hM, -⟩ := (f.graphLineProperty_iff M).mp h
    have := h.isIso_support hM
    exact ⟨hQ, hM, inferInstance, h.isFlatOver,
      (M.of.hasGeometricGraphLines_iff_graphLineProperty f).mpr fun _ _ _ g ↦
        (IsPullback.of_hasPullback f g).graphLineProperty_pullback h⟩
  rintro ⟨hQ, hM, hp, hf, h⟩
  apply f.graphLineProperty_of_flat_of_exists M hM hf
  intro s
  let g := S.fromSpecAlgebraicClosure s
  exact ⟨_, _, g, _, _, ⟨default, S.fromSpecAlgebraicClosure_apply s _⟩,
    IsPullback.of_hasPullback f g, (M.of.hasGeometricGraphLines_iff_graphLineProperty f).mp h _ g⟩

/-- A numerical version of the fibre test. On a finite set of points
it suffices that the space of sections have dimension one. In particular
one does not have to identify the point, its residue field, or a basis. -/
theorem graphLineProperty_iff_geometric_finrank [M.of.IsQuasicoherent]
    (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M.of, U))
    [IsProper ((M.of.annihilator hM).subschemeι ≫ f)] :
    f.graphLineProperty M ↔ M.of.IsFlatOver f ∧
      ∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ S),
        ((pullback (Limits.pullback.fst f g)).obj M.of).stalkSupport.Finite ∧
          Module.finrank K (moduleSpecΓFunctor.obj ((pushforward (Limits.pullback.snd f g)).obj
            ((pullback (Limits.pullback.fst f g)).obj M.of))) = 1 := by
  constructor
  · intro h
    have := h.isIso_support hM
    refine ⟨h.isFlatOver, fun K _ _ g ↦ ⟨(M.of.isFinite_annihilator_comp_iff_geometric f hM).mp
      inferInstance K g, (isInvertible_iff_finrank_eq_one _).mp ?_⟩⟩
    exact ((IsPullback.of_hasPullback f g).graphLineProperty_pullback h).isInvertible_pushforward
  rintro ⟨hf, h⟩
  have := (M.of.isFinite_annihilator_comp_iff_geometric f hM).mpr fun K _ _ g ↦ (h K g).1
  refine (f.graphLineProperty_iff M).mpr ⟨inferInstance, hM, inferInstance, ?_⟩
  rw [← isVectorBundleOfRank_one, isVectorBundleOfRank_pushforward_iff f M.of hM]
  refine ⟨hf, fun K _ _ g ↦ ?_⟩
  rw [isVectorBundleOfRank_one, isInvertible_iff_finrank_eq_one]
  exact (h K g).2

end AlgebraicGeometry.Scheme.Hom
