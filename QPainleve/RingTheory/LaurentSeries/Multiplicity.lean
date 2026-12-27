/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.InvariantComplement
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Multiplicity spaces of invariant Laurent subspaces

A commuting projection represented by a constant matrix acts on every Laurent
coefficient by the same matrix. Consequently its image is determined by one
multiplicity subspace per label, which also computes the intersection with the lattice.
-/

public section

open HahnSeries
open scoped LaurentSeries PowerSeries

namespace QPainleve

variable {α : Type*} {ι σ : α → Type*} {K : Type*} [Semiring K]

/-- Every label imposes its own constraint on its copies, uniformly across all
residues and Laurent degrees. Different labels may have different block ranks. -/
def HasMultiplicity (W : Submodule K⸨X⸩ (∀ t, ι t → σ t → K⸨X⸩))
    (V : ∀ t, Submodule K (ι t → K)) : Prop :=
  ∀ x, x ∈ W ↔ ∀ t j k, (fun i ↦ (x t i j).coeff k) ∈ V t

/-- Express multiplicities entirely in terms of coefficient membership. -/
theorem hasMultiplicity_iff {W : Submodule K⸨X⸩ (∀ t, ι t → σ t → K⸨X⸩)}
    {V : ∀ t, Submodule K (ι t → K)} :
    HasMultiplicity W V ↔ ∀ x, x ∈ W ↔ ∀ t j k, (fun i ↦ (x t i j).coeff k) ∈ V t := Iff.rfl

namespace HasMultiplicity

variable {W : Submodule K⸨X⸩ (∀ t, ι t → σ t → K⸨X⸩)}
    {V V' : ∀ t, Submodule K (ι t → K)}

/-- Test membership one Laurent coefficient at a time in each block. -/
theorem mem_iff (h : HasMultiplicity W V) (x) :
    x ∈ W ↔ ∀ t j k, (fun i ↦ (x t i j).coeff k) ∈ V t := h x

/-- Recover one label's multiplicity space by testing a constant section
supported on that label. -/
theorem constant_mem_iff [DecidableEq α] (h : HasMultiplicity W V)
    (t : α) [Nonempty (σ t)] (x : ι t → K) :
    (fun s i _ ↦ C ((Pi.single t x : ∀ s, ι s → K) s i)) ∈ W ↔ x ∈ V t := by
  rw [h.mem_iff]
  constructor
  · intro hx
    obtain ⟨j⟩ := ‹Nonempty (σ t)›
    simpa [C_apply] using hx t j 0
  · intro hx s j k
    by_cases hk : k = 0
    · by_cases hs : s = t
      · subst s
        simpa [hk, C_apply] using hx
      · simp only [hk, Pi.single_eq_of_ne hs, Pi.zero_apply, map_zero, coeff_zero]
        exact (V s).zero_mem
    · simp only [C_apply, coeff_single, ite_eq_right hk]
      exact (V s).zero_mem

/-- Constant sections determine each multiplicity space uniquely. -/
theorem unique [∀ t, Nonempty (σ t)] (h : HasMultiplicity W V) (h' : HasMultiplicity W V') :
    V = V' := by
  classical
  funext t
  ext x
  exact (h.constant_mem_iff t x).symm.trans (h'.constant_mem_iff t x)

/-- Intersecting with the power series lattice imposes the same constraints
on all nonnegative coefficients. -/
theorem lattice_mem_iff (h : HasMultiplicity W V) (x : ∀ t, ι t → σ t → K⟦X⟧) :
    (fun t i j ↦ (x t i j : K⸨X⸩)) ∈ W ↔
      ∀ t j k, (fun i ↦ PowerSeries.coeff k (x t i j)) ∈ V t := by
  rw [h.mem_iff]
  constructor
  · intro hx t j k
    simpa using hx t j k
  · intro hx t j k
    by_cases hk : 0 ≤ k
    · lift k to ℕ using hk
      simpa using hx t j k
    · simp only [PowerSeries.coeff_coe, ite_eq_left (not_le.mp hk)]
      exact (V t).zero_mem

variable {K : Type*} [CommSemiring K] [∀ t, Fintype (ι t)]

/-- A projection acting by a constant matrix on each multiplicity space cuts
out the fixed space of that matrix in each residue and degree. -/
theorem of_projection {P : Module.End K⸨X⸩ (∀ t, ι t → σ t → K⸨X⸩)}
    (hp : IsIdempotentElem P) {D : ∀ t, Matrix (ι t) (ι t) K}
    (hd : ∀ x t i, P x t i = ∑ j, D t i j • x t j) :
    HasMultiplicity (LinearMap.range P)
      (fun t ↦ (D t).mulVecLin.eqLocus LinearMap.id) := by
  intro x
  rw [LinearMap.IsIdempotentElem.mem_range_iff hp]
  simp only [LinearMap.mem_eqLocus, LinearMap.id_apply, Matrix.mulVecLin_apply,
    funext_iff, hd, Finset.sum_apply, Pi.smul_apply, Matrix.mulVec, dotProduct]
  constructor
  · intro h t j k i
    simpa [coeff_sum] using congrArg (fun y : K⸨X⸩ ↦ y.coeff k) (h t i j)
  · intro h t i j
    ext k
    simpa [coeff_sum] using h t j k i

end HasMultiplicity
variable {L : Type*} [CommRing L]

/-- Every invariant subspace of a finite sum of simple factors with a
blockwise constant commutant has a unique multiplicity space per label. -/
theorem existsUnique_multiplicity_of_stable [Finite α] [∀ t, Fintype (ι t)]
    [∀ t, Nonempty (σ t)]
    (F : ∀ t, ι t → (σ t → L⸨X⸩) →+ (σ t → L⸨X⸩))
    (hs : ∀ t i, ∀ U : Submodule L⸨X⸩ (σ t → L⸨X⸩),
      Set.MapsTo (F t i) U U → U = ⊥ ∨ U = ⊤)
    (hc : ∀ P : Module.End L⸨X⸩ (∀ t, ι t → σ t → L⸨X⸩),
      Function.Commute P (AddMonoidHom.piMap fun t ↦ AddMonoidHom.piMap (F t)) →
      ∃ D : ∀ t, Matrix (ι t) (ι t) L, ∀ x t i, P x t i = ∑ j, D t i j • x t j)
    (W : Submodule L⸨X⸩ (∀ t, ι t → σ t → L⸨X⸩))
    (hw : Set.MapsTo (AddMonoidHom.piMap fun t ↦ AddMonoidHom.piMap (F t)) W W) :
    ∃! V, HasMultiplicity W V := by
  let e := LinearEquiv.piCurry L⸨X⸩ (fun t (_ : ι t) ↦ σ t → L⸨X⸩)
  let f := fun p : Sigma ι ↦ F p.1 p.2
  obtain ⟨P, hp, hr, hcP⟩ := Submodule.exists_commuting_projection_pi f
    (fun p ↦ hs p.1 p.2) (W.comap e.toLinearMap) (fun _ hx ↦ hw hx)
  let Q := e.conj P
  have hQ : IsIdempotentElem Q := by
    refine LinearMap.ext fun x ↦ ?_
    change e (P (e.symm (e (P (e.symm x))))) = e (P (e.symm x))
    rw [e.symm_apply_apply]
    exact congrArg e (DFunLike.congr_fun hp.eq (e.symm x))
  have hW : LinearMap.range Q = W := by
    rw [show Q = e.toLinearMap ∘ₗ P ∘ₗ e.symm.toLinearMap by rfl, LinearMap.range_comp,
      LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr e.symm.surjective),
      hr, Submodule.map_comap_eq_of_surjective e.surjective W]
  obtain ⟨D, hd⟩ := hc Q (fun x ↦ congrArg e (hcP (e.symm x)))
  have h := HasMultiplicity.of_projection hQ hd
  rw [hW] at h
  exact ⟨_, h, fun _ h' ↦ h'.unique h⟩

/-- Extend a submodule of the copy space to all coefficients in all residues. -/
def multiplicitySubmodule [∀ t, Finite (ι t)] (σ : α → Type*) (V : ∀ t, Submodule K (ι t → K)) :
    Submodule K⸨X⸩ (∀ t, ι t → σ t → K⸨X⸩) where
  carrier := {x | ∀ t j k, (fun i ↦ (x t i j).coeff k) ∈ V t}
  zero_mem' := fun t _ _ ↦ by simp only [Pi.zero_apply, coeff_zero]; exact (V t).zero_mem
  add_mem' := by
    intro x y hx hy t j k
    simp only [Pi.add_apply, coeff_add]
    exact (V t).add_mem (hx t j k) (hy t j k)
  smul_mem' := by
    intro c x hx t j k
    have h : (⋃ i, (x t i j).support).IsPWO := by
      let := Fintype.ofFinite (ι t)
      simpa using (Finset.isPWO_bUnion Finset.univ (f := fun i ↦ (x t i j).support)).mpr
        (fun i _ ↦ (x t i j).isPWO_support)
    have he (i : ι t) := coeff_mul_right' (x := c) (y := x t i j) (a := k) h
      (Set.subset_iUnion (fun i ↦ (x t i j).support) i)
    simp only [Pi.smul_apply, smul_eq_mul, he]
    change (fun i ↦ ∑ b ∈ Finset.antidiagonal c.isPWO_support h k,
      (c.coeff b.1 • (fun r ↦ (x t r j).coeff b.2)) i) ∈ V t
    simp_rw [← Finset.sum_apply]
    exact (V t).sum_mem fun b _ ↦ (V t).smul_mem (c.coeff b.1) (hx t j b.2)

/-- The submodule constructed from a multiplicity space realizes that space. -/
theorem hasMultiplicity_multiplicitySubmodule [∀ t, Finite (ι t)] (σ : α → Type*)
    (V : ∀ t, Submodule K (ι t → K)) :
    HasMultiplicity (multiplicitySubmodule σ V) V := fun _ ↦ Iff.rfl

@[simp] theorem mem_multiplicitySubmodule_iff [∀ t, Finite (ι t)]
    {V : ∀ t, Submodule K (ι t → K)} {x : ∀ t, ι t → σ t → K⸨X⸩} :
    x ∈ multiplicitySubmodule σ V ↔ ∀ t j k, (fun i ↦ (x t i j).coeff k) ∈ V t :=
  (hasMultiplicity_multiplicitySubmodule σ V).mem_iff x

/-- Coefficientwise extension reflects inclusion by testing constant sections. -/
@[simp] theorem multiplicitySubmodule_le_iff [∀ t, Finite (ι t)] [∀ t, Nonempty (σ t)]
    {V V' : ∀ t, Submodule K (ι t → K)} :
    multiplicitySubmodule σ V ≤ multiplicitySubmodule σ V' ↔ V ≤ V' := by
  classical
  constructor
  · intro h t x hx
    exact ((hasMultiplicity_multiplicitySubmodule σ V').constant_mem_iff t x).mp
      (h (((hasMultiplicity_multiplicitySubmodule σ V).constant_mem_iff t x).mpr hx))
  · exact fun h _ hx t j k ↦ h t (hx t j k)

variable [Finite α] [∀ t, Fintype (ι t)] [∀ t, Nonempty (σ t)]
    (F : ∀ t, ι t → (σ t → L⸨X⸩) →+ (σ t → L⸨X⸩))
    (hs : ∀ t i, ∀ U : Submodule L⸨X⸩ (σ t → L⸨X⸩),
      Set.MapsTo (F t i) U U → U = ⊥ ∨ U = ⊤)
    (hc : ∀ P : Module.End L⸨X⸩ (∀ t, ι t → σ t → L⸨X⸩),
      Function.Commute P (AddMonoidHom.piMap fun t ↦ AddMonoidHom.piMap (F t)) →
      ∃ D : ∀ t, Matrix (ι t) (ι t) L, ∀ x t i, P x t i = ∑ j, D t i j • x t j)
    (ha : ∀ V : ∀ t, Submodule L (ι t → L),
      Set.MapsTo (AddMonoidHom.piMap fun t ↦ AddMonoidHom.piMap (F t))
        (multiplicitySubmodule σ V) (multiplicitySubmodule σ V))

/-- Classification by multiplicity spaces for simple factors with constant
blockwise commutant. The action must preserve the coefficient constraints. -/
noncomputable def multiplicityOrderIso :
    (∀ t, Submodule L (ι t → L)) ≃o
      {W : Submodule L⸨X⸩ (∀ t, ι t → σ t → L⸨X⸩) //
        Set.MapsTo (AddMonoidHom.piMap fun t ↦ AddMonoidHom.piMap (F t)) W W} := by
  refine OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff
    (fun V ↦ ⟨multiplicitySubmodule σ V, ha V⟩)
    (fun _ _ ↦ multiplicitySubmodule_le_iff)) ?_
  intro W
  obtain ⟨V, h, -⟩ := existsUnique_multiplicity_of_stable F hs hc W.val W.property
  exact ⟨V, Subtype.ext (Submodule.ext fun x ↦ (h x).symm)⟩

@[simp] theorem multiplicityOrderIso_apply (V : ∀ t, Submodule L (ι t → L)) :
    (multiplicityOrderIso F hs hc ha V).val = multiplicitySubmodule σ V := by rfl

/-- The inverse order isomorphism recovers the coefficient constraints of a stable space. -/
theorem hasMultiplicity_multiplicityOrderIso_symm
    (W : {W : Submodule L⸨X⸩ (∀ t, ι t → σ t → L⸨X⸩) //
      Set.MapsTo (AddMonoidHom.piMap fun t ↦ AddMonoidHom.piMap (F t)) W W}) :
    HasMultiplicity W.val ((multiplicityOrderIso F hs hc ha).symm W) := by
  have h := congrArg Subtype.val ((multiplicityOrderIso F hs hc ha).apply_symm_apply W)
  rw [multiplicityOrderIso_apply] at h
  exact h ▸ hasMultiplicity_multiplicitySubmodule σ _

end QPainleve
