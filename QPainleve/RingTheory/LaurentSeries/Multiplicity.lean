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
multiplicity subspace, which also computes the intersection with the lattice.
-/

public section

open HahnSeries
open scoped LaurentSeries PowerSeries

namespace QPainleve

variable {K ι σ : Type*} [Semiring K]

/-- Every residue and degree carries the same constraint on the copy index. -/
def HasMultiplicity (W : Submodule K⸨X⸩ (ι → σ → K⸨X⸩))
    (V : Submodule K (ι → K)) : Prop :=
  ∀ x, x ∈ W ↔ ∀ j k, (fun i ↦ (x i j).coeff k) ∈ V

/-- Express multiplicity entirely in terms of coefficient membership. -/
theorem hasMultiplicity_iff {W : Submodule K⸨X⸩ (ι → σ → K⸨X⸩)} {V : Submodule K (ι → K)} :
    HasMultiplicity W V ↔ ∀ x, x ∈ W ↔ ∀ j k, (fun i ↦ (x i j).coeff k) ∈ V := Iff.rfl

namespace HasMultiplicity

variable {W : Submodule K⸨X⸩ (ι → σ → K⸨X⸩)} {V V' : Submodule K (ι → K)}

/-- Test membership one Laurent coefficient at a time. -/
theorem mem_iff (h : HasMultiplicity W V) (x) :
    x ∈ W ↔ ∀ j k, (fun i ↦ (x i j).coeff k) ∈ V := h x

/-- Recover the multiplicity constraint by testing a constant section. -/
theorem constant_mem_iff [Nonempty σ] (h : HasMultiplicity W V) (x : ι → K) :
    (fun i _ ↦ C (x i)) ∈ W ↔ x ∈ V := by
  rw [h.mem_iff]
  constructor
  · intro hx
    obtain ⟨j⟩ := ‹Nonempty σ›
    simpa [C_apply] using hx j 0
  · intro hx j k
    by_cases hk : k = 0
    · simpa [hk, C_apply] using hx
    · simp only [C_apply, coeff_single, ite_eq_right hk]
      exact V.zero_mem

/-- Constant sections determine the multiplicity space uniquely. -/
theorem unique [Nonempty σ] (h : HasMultiplicity W V) (h' : HasMultiplicity W V') :
    V = V' := by
  ext x
  exact (h.constant_mem_iff x).symm.trans (h'.constant_mem_iff x)

/-- Intersecting with the power series lattice imposes the same constraint
on all nonnegative coefficients. -/
theorem lattice_mem_iff (h : HasMultiplicity W V) (x : ι → σ → K⟦X⟧) :
    (fun i j ↦ (x i j : K⸨X⸩)) ∈ W ↔
      ∀ j k, (fun i ↦ PowerSeries.coeff k (x i j)) ∈ V := by
  rw [h.mem_iff]
  constructor
  · intro hx j k
    simpa using hx j k
  · intro hx j k
    by_cases hk : 0 ≤ k
    · lift k to ℕ using hk
      simpa using hx j k
    · simp only [PowerSeries.coeff_coe, ite_eq_left (lt_of_not_ge hk)]
      exact V.zero_mem

variable {K : Type*} [CommSemiring K] [Fintype ι]

/-- The same idempotent acts on every coefficient, so its image is cut out
by the fixed space of the constant matrix. -/
theorem of_projection {P : Module.End K⸨X⸩ (ι → σ → K⸨X⸩)}
    (hp : IsIdempotentElem P) {D : Matrix ι ι K}
    (hd : ∀ x i, P x i = ∑ j, D i j • x j) :
    HasMultiplicity (LinearMap.range P) (D.mulVecLin.eqLocus LinearMap.id) := by
  intro x
  rw [LinearMap.IsIdempotentElem.mem_range_iff hp]
  simp only [LinearMap.mem_eqLocus, LinearMap.id_apply, Matrix.mulVecLin_apply,
    funext_iff, hd, Finset.sum_apply, Pi.smul_apply, Matrix.mulVec, dotProduct]
  constructor
  · intro h j k i
    simpa [coeff_sum] using congrArg (fun y : K⸨X⸩ ↦ y.coeff k) (h i j)
  · intro h i j
    ext k
    simpa [coeff_sum] using h j k i

end HasMultiplicity

/-- The multiplicity space splits by label. Multiplication by any function
of the label preserves it, in particular the indicator of each fiber. -/
def RespectsLabels {α : Type*} (u : ι → α) (V : Submodule K (ι → K)) : Prop :=
  ∀ x ∈ V, ∀ g : α → K, (fun i ↦ g (u i) * x i) ∈ V

variable {α : Type*} {u : ι → α}

/-- Label stability amounts to closure under all diagonal label multipliers. -/
theorem respectsLabels_iff {V : Submodule K (ι → K)} :
    RespectsLabels u V ↔ ∀ x ∈ V, ∀ g : α → K, (fun i ↦ g (u i) * x i) ∈ V := Iff.rfl

/-- A constant matrix with no off-label entries has a label-stable fixed space. -/
theorem respectsLabels_eqLocus {K : Type*} [CommSemiring K] [Fintype ι] {D : Matrix ι ι K}
    (hd : ∀ i j, u i ≠ u j → D i j = 0) :
    RespectsLabels u (D.mulVecLin.eqLocus LinearMap.id) := by
  intro x hx g
  rw [LinearMap.mem_eqLocus, Matrix.mulVecLin_apply, LinearMap.id_apply] at hx ⊢
  funext i
  calc
    _ = g (u i) * (D.mulVec x i) := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : u i = u j
      · rw [h, mul_left_comm]
      · simp [hd i j h]
    _ = _ := by rw [hx]

variable {L : Type*} [CommRing L]

/-- For simple factors with a label-separated constant commutant, invariant
subspaces admit unique multiplicity spaces split by label. -/
theorem existsUnique_multiplicity_of_stable [Fintype ι] [Nonempty σ]
    (F : ι → (σ → L⸨X⸩) →+ (σ → L⸨X⸩))
    (hs : ∀ i, ∀ U : Submodule L⸨X⸩ (σ → L⸨X⸩),
      Set.MapsTo (F i) U U → U = ⊥ ∨ U = ⊤)
    (hc : ∀ P : Module.End L⸨X⸩ (ι → σ → L⸨X⸩),
      Function.Commute P (AddMonoidHom.piMap F) →
      ∃ D : Matrix ι ι L, (∀ i j, u i ≠ u j → D i j = 0) ∧
        ∀ x i, P x i = ∑ j, D i j • x j)
    (W : Submodule L⸨X⸩ (ι → σ → L⸨X⸩)) (hw : Set.MapsTo (AddMonoidHom.piMap F) W W) :
    ∃! V, HasMultiplicity W V ∧ RespectsLabels u V := by
  obtain ⟨P, hp, rfl, hP⟩ := Submodule.exists_commuting_projection_pi F hs W hw
  obtain ⟨D, hu, hd⟩ := hc P hP
  have h := HasMultiplicity.of_projection hp hd
  exact ⟨_, ⟨h, respectsLabels_eqLocus hu⟩, fun _ h' ↦ h'.1.unique h⟩

/-- Extend a submodule of the copy space to all coefficients in all residues. -/
def multiplicitySubmodule [Finite ι] (σ : Type*) (V : Submodule K (ι → K)) :
    Submodule K⸨X⸩ (ι → σ → K⸨X⸩) where
  carrier := {x | ∀ j k, (fun i ↦ (x i j).coeff k) ∈ V}
  zero_mem' := fun _ _ ↦ by simp only [Pi.zero_apply, coeff_zero]; exact V.zero_mem
  add_mem' := by
    intro x y hx hy j k
    simp only [Pi.add_apply, coeff_add]
    exact V.add_mem (hx j k) (hy j k)
  smul_mem' := by
    intro c x hx j k
    have h : (⋃ i, (x i j).support).IsPWO := by
      let := Fintype.ofFinite ι
      simpa using (Finset.isPWO_bUnion Finset.univ (f := fun i ↦ (x i j).support)).mpr
        (fun i _ ↦ (x i j).isPWO_support)
    have he (i : ι) := coeff_mul_right' (x := c) (y := x i j) (a := k) h
      (Set.subset_iUnion (fun i ↦ (x i j).support) i)
    simp only [Pi.smul_apply, smul_eq_mul, he]
    change (fun i ↦ ∑ b ∈ Finset.antidiagonal c.isPWO_support h k,
      (c.coeff b.1 • (fun r ↦ (x r j).coeff b.2)) i) ∈ V
    simp_rw [← Finset.sum_apply]
    exact V.sum_mem fun b _ ↦ V.smul_mem (c.coeff b.1) (hx j b.2)

/-- The submodule constructed from a multiplicity space realizes that space. -/
theorem hasMultiplicity_multiplicitySubmodule [Finite ι] (σ : Type*)
    (V : Submodule K (ι → K)) :
    HasMultiplicity (multiplicitySubmodule σ V) V := fun _ ↦ Iff.rfl

@[simp] theorem mem_multiplicitySubmodule_iff [Finite ι]
    {V : Submodule K (ι → K)} {x : ι → σ → K⸨X⸩} :
    x ∈ multiplicitySubmodule σ V ↔ ∀ j k, (fun i ↦ (x i j).coeff k) ∈ V :=
  (hasMultiplicity_multiplicitySubmodule σ V).mem_iff x

/-- Coefficientwise extension reflects inclusion by testing constant sections. -/
@[simp] theorem multiplicitySubmodule_le_iff [Finite ι] [Nonempty σ]
    {V V' : Submodule K (ι → K)} :
    multiplicitySubmodule σ V ≤ multiplicitySubmodule σ V' ↔ V ≤ V' := by
  constructor
  · intro h x hx
    exact ((hasMultiplicity_multiplicitySubmodule σ V').constant_mem_iff x).mp
      (h (((hasMultiplicity_multiplicitySubmodule σ V).constant_mem_iff x).mpr hx))
  · exact fun h _ hx j k ↦ h (hx j k)

variable [Fintype ι] [Nonempty σ]
    (u : ι → α) (F : ι → (σ → L⸨X⸩) →+ (σ → L⸨X⸩))
    (hs : ∀ i, ∀ U : Submodule L⸨X⸩ (σ → L⸨X⸩),
      Set.MapsTo (F i) U U → U = ⊥ ∨ U = ⊤)
    (hc : ∀ P : Module.End L⸨X⸩ (ι → σ → L⸨X⸩),
      Function.Commute P (AddMonoidHom.piMap F) →
      ∃ D : Matrix ι ι L, (∀ i j, u i ≠ u j → D i j = 0) ∧
        ∀ x i, P x i = ∑ j, D i j • x j)
    (ha : ∀ V : Submodule L (ι → L), RespectsLabels u V →
      Set.MapsTo (AddMonoidHom.piMap F) (multiplicitySubmodule σ V)
        (multiplicitySubmodule σ V))

/-- Classification by multiplicity spaces for simple factors with a constant,
label-separated commutant. The last hypothesis says the action preserves
the coefficient constraints. -/
noncomputable def multiplicityOrderIso :
    {V : Submodule L (ι → L) // RespectsLabels u V} ≃o
      {W : Submodule L⸨X⸩ (ι → σ → L⸨X⸩) // Set.MapsTo (AddMonoidHom.piMap F) W W} := by
  refine OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff
    (fun V ↦ ⟨multiplicitySubmodule σ V.val, ha V.val V.property⟩)
    (fun _ _ ↦ multiplicitySubmodule_le_iff)) ?_
  intro W
  obtain ⟨V, ⟨h, hv⟩, -⟩ := existsUnique_multiplicity_of_stable F hs hc W.val W.property
  exact ⟨⟨V, hv⟩, Subtype.ext (Submodule.ext fun x ↦ (h x).symm)⟩

@[simp] theorem multiplicityOrderIso_apply
    (V : {V : Submodule L (ι → L) // RespectsLabels u V}) :
    (multiplicityOrderIso u F hs hc ha V).val = multiplicitySubmodule σ V.val := by rfl

/-- The inverse order isomorphism recovers the coefficient constraint of a stable space. -/
theorem hasMultiplicity_multiplicityOrderIso_symm
    (W : {W : Submodule L⸨X⸩ (ι → σ → L⸨X⸩) // Set.MapsTo (AddMonoidHom.piMap F) W W}) :
    HasMultiplicity W.val ((multiplicityOrderIso u F hs hc ha).symm W).val := by
  have h := congrArg Subtype.val ((multiplicityOrderIso u F hs hc ha).apply_symm_apply W)
  rw [multiplicityOrderIso_apply] at h
  exact h ▸ hasMultiplicity_multiplicitySubmodule σ _

end QPainleve
