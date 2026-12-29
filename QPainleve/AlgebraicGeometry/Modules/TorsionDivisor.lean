/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Basic
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk.FiniteLength
public import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
import TauCeti.AlgebraicGeometry.WeilDivisor.FiniteSum
import TauCeti.Topology.KrullDimension.Basic

/-!
# The divisor of a torsion sheaf

For a coherent module vanishing at the generic point of an irreducible
Noetherian scheme, the lengths at the codimension-one points form an
effective Weil divisor. It is additive in short exact sequences. On a
surface its vanishing forces the module to have finite support.
-/

public noncomputable section

universe u

open CategoryTheory TopologicalSpace Order TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [IrreducibleSpace X] [IsNoetherian X]
  (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType] (hM : genericPoint X ∉ M.stalkSupport)

omit [IsNoetherian X] in
include hM in
/-- Each codimension-one stalk of a torsion sheaf has finite length. -/
theorem length_stalk_ne_top_of_genericPoint_notMem [IsLocallyNoetherian X]
    (p : CodimensionOnePoint X) :
    Module.length (X.presheaf.stalk p) (M.presheaf.stalk p) ≠ ⊤ := by
  have hc : IsClosed M.stalkSupport := by
    simpa only [← mem_stalkSupport, Set.ofPred_mem_eq] using
      M.isClosed_setOf_nontrivial_stalk (fun U ↦ M.finite_sections_of_isAffineOpen _ U.property)
  let U : X.Opens := ⟨_, hc.isOpen_compl⟩
  apply Module.length_ne_top_iff.mpr
  apply M.isFiniteLength_stalk_of_forall_specializes
  exact fun _ hy h ↦ TauCeti.AlgebraicGeometry.Scheme.eq_of_specializes_of_notMem
    (U := U) ⟨_, hM⟩ p.property h (fun hn ↦ hn (mem_stalkSupport.mpr hy))

/-- The codimension-one cycle of a coherent torsion sheaf, with multiplicities
given by the generic lengths of its components. -/
def torsionDivisor : SchemeWeilDivisor X :=
  WeilDivisor.ofFinsupp <| Finsupp.ofSupportFinite (fun p : CodimensionOnePoint X ↦
    (Module.length (X.presheaf.stalk p) (M.presheaf.stalk p)).toNat) (by
      have hc : IsClosed M.stalkSupport := by
        simpa only [← mem_stalkSupport, Set.ofPred_mem_eq] using
          M.isClosed_setOf_nontrivial_stalk (fun U ↦ M.finite_sections_of_isAffineOpen _ U.property)
      refine (CodimensionOnePoint.finite_setOfPred_not_of_isOpen
        (p := fun x ↦ x ∉ M.stalkSupport) hc.isOpen_compl hM).subset ?_
      intro p hp h
      apply hp
      rw [mem_stalkSupport, not_nontrivial_iff_subsingleton] at h
      simp only [Module.length_eq_zero_iff.mpr h, ENat.toNat_zero])

/-- The coefficient of the divisor is the length at the generic point of the component. -/
@[simp] theorem coeff_torsionDivisor (p : CodimensionOnePoint X) :
    WeilDivisor.coeff (M.torsionDivisor hM) p =
      (Module.length (X.presheaf.stalk p) (M.presheaf.stalk p)).toNat := by
  rw [torsionDivisor, WeilDivisor.coeff_ofFinsupp, Finsupp.ofSupportFinite_coe]

/-- Every torsion sheaf has effective divisor. -/
theorem torsionDivisor_nonneg : 0 ≤ M.torsionDivisor hM :=
  WeilDivisor.ofFinsupp_nonneg _

/-- A prime divisor is absent exactly when its generic point is outside the support. -/
theorem coeff_torsionDivisor_eq_zero_iff (p : CodimensionOnePoint X) :
    WeilDivisor.coeff (M.torsionDivisor hM) p = 0 ↔ (p : X) ∉ M.stalkSupport := by
  rw [coeff_torsionDivisor, Nat.cast_eq_zero, ENat.toNat_eq_zero,
    or_iff_left (M.length_stalk_ne_top_of_genericPoint_notMem hM p), Module.length_eq_zero_iff,
    mem_stalkSupport, not_nontrivial_iff_subsingleton]

/-- The support of the divisor consists of the codimension-one points of the sheaf support. -/
@[simp high, grind =] theorem mem_support_torsionDivisor_iff (p : CodimensionOnePoint X) :
    p ∈ (M.torsionDivisor hM).support ↔ (p : X) ∈ M.stalkSupport := by
  rw [WeilDivisor.mem_support_iff, Ne, coeff_torsionDivisor_eq_zero_iff, not_not]

/-- Vanishing of the divisor means that the entire support has codimension at least two. -/
theorem torsionDivisor_eq_zero_iff :
    M.torsionDivisor hM = 0 ↔ ∀ x ∈ M.stalkSupport, 2 ≤ coheight x := by
  constructor
  · intro h x hx
    have hc : IsClosed M.stalkSupport := by
      simpa only [← mem_stalkSupport, Set.ofPred_mem_eq] using
        M.isClosed_setOf_nontrivial_stalk (fun U ↦ M.finite_sections_of_isAffineOpen _ U.property)
    let U : X.Opens := ⟨_, hc.isOpen_compl⟩
    refine TauCeti.AlgebraicGeometry.Scheme.two_le_coheight_of_notMem
      (U := U) ⟨_, hM⟩ (fun y hy ↦ ?_) (fun hn ↦ hn hx)
    apply (M.coeff_torsionDivisor_eq_zero_iff hM ⟨y, hy⟩).mp
    rw [h, WeilDivisor.coeff_zero]
  · intro h
    apply WeilDivisor.ext
    intro p
    rw [WeilDivisor.coeff_zero, coeff_torsionDivisor_eq_zero_iff]
    intro hp
    have := h p hp
    rw [p.property] at this
    exact absurd this (by norm_num)

/-- On a scheme of dimension at most two, a torsion sheaf with zero divisor
is supported on finitely many closed points. -/
theorem finite_stalkSupport_of_torsionDivisor_eq_zero (hX : ∀ x : X, coheight x ≤ 2)
    (h : M.torsionDivisor hM = 0) : M.stalkSupport.Finite := by
  have hc : IsClosed M.stalkSupport := by
    simpa only [← mem_stalkSupport, Set.ofPred_mem_eq] using
      M.isClosed_setOf_nontrivial_stalk (fun U ↦ M.finite_sections_of_isAffineOpen _ U.property)
  refine hc.finite_of_subset_closedPoints fun x hx ↦ ?_
  exact TauCeti.isClosed_singleton_of_forall_coheight_le_of_coheight_eq (n := 2) hX
    (le_antisymm (hX x) ((M.torsionDivisor_eq_zero_iff hM).mp h x hx))

/-- The torsion divisor is invariant under isomorphism. -/
theorem torsionDivisor_eq_of_iso {N : X.Modules} [N.IsQuasicoherent] [N.IsFiniteType]
    (e : M ≅ N) :
    M.torsionDivisor hM = N.torsionDivisor (by rwa [← stalkSupport_eq_of_iso e]) := by
  apply WeilDivisor.ext
  intro p
  rw [coeff_torsionDivisor, coeff_torsionDivisor]
  exact congrArg (fun n : ENat ↦ (n.toNat : ℤ))
    (PresheafOfModules.stalkLinearEquivCommRing (p : X)
      ((toPresheafOfModules X).mapIso e)).length_eq

/-- Additivity in a short exact sequence of coherent torsion sheaves. -/
theorem torsionDivisor_eq_add_of_shortExact {S : ShortComplex X.Modules}
    [S.X₁.IsQuasicoherent] [S.X₁.IsFiniteType] [S.X₂.IsQuasicoherent] [S.X₂.IsFiniteType]
    [S.X₃.IsQuasicoherent] [S.X₃.IsFiniteType] (hs : S.ShortExact)
    (h : genericPoint X ∉ S.X₂.stalkSupport) :
    letI := hs.mono_f
    letI := hs.epi_g
    S.X₂.torsionDivisor h = S.X₁.torsionDivisor
      (fun hx ↦ h (mem_stalkSupport.mpr
        (S.f.setOf_nontrivial_stalk_subset_of_mono (mem_stalkSupport.mp hx)))) +
      S.X₃.torsionDivisor
      (fun hx ↦ h (mem_stalkSupport.mpr
        (S.g.setOf_nontrivial_stalk_subset_of_epi (mem_stalkSupport.mp hx)))) := by
  have := hs.mono_f
  have := hs.epi_g
  apply WeilDivisor.ext
  intro p
  have he := Module.length_eq_add_of_exact _ _ (S.f.stalkₗ_injective_of_mono (p : X))
    (S.g.stalkₗ_surjective_of_epi (p : X)) (exact_stalkₗ_of_exact hs.exact p)
  have hfin := S.X₂.length_stalk_ne_top_of_genericPoint_notMem h p
  rw [he, Ne, ENat.add_eq_top, not_or] at hfin
  rw [WeilDivisor.coeff_add, coeff_torsionDivisor, coeff_torsionDivisor, coeff_torsionDivisor,
    he, ENat.toNat_add hfin.1 hfin.2, Nat.cast_add]

end AlgebraicGeometry.Scheme.Modules
