/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Quasicoherent.Exact
public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Exact
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk.FiniteLength
import TauCeti.AlgebraicGeometry.WeilDivisor.FiniteSum
import QPainleve.Topology.KrullDimension

/-!
# The divisor of a torsion sheaf

For a coherent module vanishing at the generic point of an irreducible
Noetherian scheme, the lengths at the codimension-one points form an
effective Weil divisor. It is additive in short exact sequences. On a
surface its vanishing forces the module to have finite support.
-/

public noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace Order TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [IrreducibleSpace X] [IsNoetherian X]
  (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType] (hM : genericPoint X ∉ M.stalkSupport)

omit [IsNoetherian X] in
include hM in
/-- Each codimension-one stalk of a torsion sheaf has finite length. -/
theorem length_stalk_ne_top_of_genericPoint_notMem [IsLocallyNoetherian X]
    (p : CodimensionOnePoint X) :
    Module.length (X.presheaf.stalk p) (M.presheaf.stalk p) ≠ ⊤ := by
  let U : X.Opens := ⟨M.stalkSupportᶜ, M.isClosed_stalkSupport.isOpen_compl⟩
  apply Module.length_ne_top_iff.mpr
  apply M.isFiniteLength_stalk_of_forall_specializes
  exact fun _ hy h ↦ TauCeti.AlgebraicGeometry.Scheme.eq_of_specializes_of_notMem
    (U := U) ⟨_, hM⟩ p.property h (fun hn ↦ hn (mem_stalkSupport.mpr hy))

/-- The codimension-one cycle of a coherent torsion sheaf, with multiplicities
given by the generic lengths of its components. -/
def torsionDivisor : SchemeWeilDivisor X :=
  WeilDivisor.ofFinsupp <| Finsupp.ofSupportFinite (fun p : CodimensionOnePoint X ↦
    (Module.length (X.presheaf.stalk p) (M.presheaf.stalk p)).toNat) (by
      refine (CodimensionOnePoint.finite_setOfPred_not_of_isOpen
        (p := fun x ↦ x ∉ M.stalkSupport) M.isClosed_stalkSupport.isOpen_compl hM).subset ?_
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
@[simp↓]
theorem coeff_torsionDivisor_eq_zero_iff (p : CodimensionOnePoint X) :
    WeilDivisor.coeff (M.torsionDivisor hM) p = 0 ↔ (p : X) ∉ M.stalkSupport := by
  rw [coeff_torsionDivisor, Nat.cast_eq_zero, ENat.toNat_eq_zero,
    or_iff_left (M.length_stalk_ne_top_of_genericPoint_notMem hM p), Module.length_eq_zero_iff,
    mem_stalkSupport, not_nontrivial_iff_subsingleton]

/-- The support of the divisor consists of the codimension-one points of the sheaf support. -/
@[simp high, grind =] theorem mem_support_torsionDivisor_iff (p : CodimensionOnePoint X) :
    p ∈ (M.torsionDivisor hM).support ↔ (p : X) ∈ M.stalkSupport := by
  rw [WeilDivisor.mem_support_iff, Ne, coeff_torsionDivisor_eq_zero_iff, not_not]

/-- A zero sheaf has no codimension-one multiplicities. -/
@[simp] theorem torsionDivisor_eq_zero_of_isZero (hz : IsZero M) : M.torsionDivisor hM = 0 := by
  apply WeilDivisor.ext
  intro p
  rw [WeilDivisor.coeff_zero, coeff_torsionDivisor_eq_zero_iff, mem_stalkSupport,
    not_nontrivial_iff_subsingleton]
  exact (isZero_iff_forall_subsingleton_stalk _).mp hz _

/-- Vanishing of the divisor means that the entire support has codimension at least two. -/
theorem torsionDivisor_eq_zero_iff :
    M.torsionDivisor hM = 0 ↔ ∀ x ∈ M.stalkSupport, 2 ≤ coheight x := by
  constructor
  · intro h x hx
    let U : X.Opens := ⟨M.stalkSupportᶜ, M.isClosed_stalkSupport.isOpen_compl⟩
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

/-- If the closed points of its support have codimension at most two,
a torsion sheaf with zero divisor is supported on closed points. -/
theorem stalkSupport_subset_closedPoints_of_torsionDivisor_eq_zero
    (hX : ∀ x : X, IsClosed ({x} : Set X) → x ∈ M.stalkSupport → coheight x ≤ 2)
    (h : M.torsionDivisor hM = 0) : M.stalkSupport ⊆ closedPoints X :=
  M.isClosed_stalkSupport.subset_closedPoints_of_coheight (n := 2)
    M.isClosed_stalkSupport.isCompact ((M.torsionDivisor_eq_zero_iff hM).mp h) hX

/-- If the closed points of its support have codimension at most two,
a torsion sheaf with zero divisor is supported on finitely many closed points. -/
theorem finite_stalkSupport_of_torsionDivisor_eq_zero
    (hX : ∀ x : X, IsClosed ({x} : Set X) → x ∈ M.stalkSupport → coheight x ≤ 2)
    (h : M.torsionDivisor hM = 0) : M.stalkSupport.Finite :=
  M.isClosed_stalkSupport.finite_of_subset_closedPoints
    (M.stalkSupport_subset_closedPoints_of_torsionDivisor_eq_zero hM hX h)

/-- A coherent torsion sheaf receiving no maps from coherent sheaves
supported on closed points is detected by its divisor if the closed points
of its support have codimension at most two. -/
theorem isZero_iff_torsionDivisor_eq_zero_of_subsingleton_hom
    (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]
    (hX : ∀ x : X, IsClosed ({x} : Set X) → x ∈ M.stalkSupport → coheight x ≤ 2)
    (ht : genericPoint X ∉ M.stalkSupport)
    (h : ∀ (N : X.Modules) [N.IsQuasicoherent] [N.IsFiniteType],
      N.stalkSupport ⊆ closedPoints X → Subsingleton (N ⟶ M)) :
    IsZero M ↔ M.torsionDivisor ht = 0 := by
  refine ⟨M.torsionDivisor_eq_zero_of_isZero ht, fun hd ↦ ?_⟩
  have := h M (M.stalkSupport_subset_closedPoints_of_torsionDivisor_eq_zero ht hX hd)
  exact (IsZero.iff_id_eq_zero M).mpr (Subsingleton.elim _ _)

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
    (hs : S.ShortExact)
    (h : genericPoint X ∉ S.X₂.stalkSupport) :
    letI := hs.epi_g
    letI := hs.exact.isQuasicoherent_and_isFiniteType_X₃.1
    letI := hs.exact.isQuasicoherent_and_isFiniteType_X₃.2
    S.X₂.torsionDivisor h = S.X₁.torsionDivisor (fun hx ↦
      h (by rw [stalkSupport_eq_union_of_shortExact hs]; exact Or.inl hx)) +
      S.X₃.torsionDivisor (fun hx ↦
        h (by rw [stalkSupport_eq_union_of_shortExact hs]; exact Or.inr hx)) := by
  have := hs.epi_g
  obtain ⟨_, _⟩ := hs.exact.isQuasicoherent_and_isFiniteType_X₃
  have := hs.mono_f
  apply WeilDivisor.ext
  intro p
  have he := Module.length_eq_add_of_exact _ _ (S.f.stalkₗ_injective_of_mono (p : X))
    (S.g.stalkₗ_surjective_of_epi (p : X)) (exact_stalkₗ_of_exact hs.exact p)
  have hfin := S.X₂.length_stalk_ne_top_of_genericPoint_notMem h p
  rw [he, Ne, ENat.add_eq_top, not_or] at hfin
  rw [WeilDivisor.coeff_add, coeff_torsionDivisor, coeff_torsionDivisor, coeff_torsionDivisor,
    he, ENat.toNat_add hfin.1 hfin.2, Nat.cast_add]

end AlgebraicGeometry.Scheme.Modules
