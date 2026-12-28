/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.FiniteLocus
public import TauCeti.AlgebraicGeometry.ResidueField

/-! # Testing finite support at geometric points -/

public noncomputable section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

variable {X S T : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]
    (f : X ⟶ S)

/-- Every point of the original fibre support lifts to any geometric fibre
over that point. In particular a singleton support stays a singleton on
projection, without an assumption about the residue field. -/
theorem image_stalkSupport_fiber [Subsingleton T] (g : T ⟶ S) (t : T) :
    Limits.pullback.fst f g '' ((pullback (Limits.pullback.fst f g)).obj M).stalkSupport =
      f ⁻¹' {g t} ∩ M.stalkSupport := by
  have : Nonempty T := ⟨t⟩
  have he : Set.range g = {g t} := Set.range_eq_singleton fun u ↦ congrArg g (Subsingleton.elim u t)
  rw [M.image_stalkSupport_of_isPullback f (.of_hasPullback f g), he]

variable (hM : ∀ U : X.affineOpens, Module.Finite Γ(X, U.val) Γ(M, U.val))
    [IsProper ((M.annihilator hM).subschemeι ≫ f)]

include hM in
/-- A map from a one-point scheme lands in the finite support locus
exactly when the pulled back sheaf has finite support. -/
theorem mem_finiteSupportLocus_iff [Subsingleton T] (g : T ⟶ S) (t : T) :
    g t ∈ M.finiteSupportLocus f ↔
      ((pullback (Limits.pullback.fst f g)).obj M).stalkSupport.Finite := by
  have H := M.finiteSupportLocus_of_isPullback f (.of_hasPullback f g) _
    (M.range_subschemeι_annihilator hM)
  change t ∈ g ⁻¹' M.finiteSupportLocus f ↔ _
  rw [← H, mem_finiteSupportLocus]
  have h : (Limits.pullback.snd f g) ⁻¹' {t} = Set.univ :=
    Set.eq_univ_of_forall fun _ ↦ Subsingleton.elim _ _
  rw [h, Set.univ_inter]

/-- The scheme-theoretic support is finite over the base if and only if
the support of every geometric fibre is finite. -/
theorem isFinite_annihilator_comp_iff_geometric :
    IsFinite ((M.annihilator hM).subschemeι ≫ f) ↔
      ∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ S),
        ((pullback (Limits.pullback.fst f g)).obj M).stalkSupport.Finite := by
  rw [M.isFinite_annihilator_comp_iff f hM, Set.eq_univ_iff_forall]
  refine ⟨fun h K _ _ g ↦ ?_, fun h s ↦ ?_⟩
  · exact (M.mem_finiteSupportLocus_iff f hM g (IsLocalRing.closedPoint K)).mp (h _)
  obtain ⟨t, ht⟩ : s ∈ Set.range (S.fromSpecAlgebraicClosure s) := by simp
  have H := (M.mem_finiteSupportLocus_iff f hM (S.fromSpecAlgebraicClosure s) t).mpr (h _ _)
  rwa [ht] at H

end AlgebraicGeometry.Scheme.Modules
