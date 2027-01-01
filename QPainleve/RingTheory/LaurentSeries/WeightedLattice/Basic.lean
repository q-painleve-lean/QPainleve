/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.WeightedLattice
import QPainleve.RingTheory.LaurentSeries.Lattice.Basic
public import TauCeti.Data.Matrix.Basic
public import QPainleve.LinearAlgebra.Quotient.Pi.Basic
import all TauCeti.RingTheory.LaurentSeries.WeightedLattice
import TauCeti.LinearAlgebra.Dimension.Pi

/-!
# Operators and quotients of weighted lattices

Diagonal operators only require units in the allowed degrees. Reducing a weighted
lattice modulo another one gives a product of scalar jet spaces.
-/

public section

open scoped LaurentSeries Matrix
open HahnSeries

namespace TauCeti.LaurentSeries

variable {Γ : Type*} [Ring Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [FloorRing Γ]
  {R V : Type*} [Semiring R] [AddCommMonoid V] [Module R V]

/-- A map diagonal in the entry and Laurent degree is bijective on a
weighted lattice if every diagonal factor in its support range is a unit. -/
theorem bijective_weightedLattice_of_diagonal {ι : Type*} (w : ι → Γ) (c : Γ)
    (F : weightedLattice R V w c → weightedLattice R V w c) (d : ι → ℤ → R)
    (hF : ∀ (x : weightedLattice R V w c) i k,
      ((F x).val i).coeff k = d i k • (x.val i).coeff k)
    (hd : ∀ i (k : ℤ), c ≤ (k : Γ) + w i → IsUnit (d i k)) :
    Function.Bijective F := by
  constructor
  · intro x y he
    apply Subtype.ext
    funext i
    apply HahnSeries.ext
    funext k
    rcases lt_or_ge (k + w i) c with hk | hk
    · rw [(mem_weightedLattice_iff ..).mp x.property i k hk,
        (mem_weightedLattice_iff ..).mp y.property i k hk]
    apply (hd i k hk).smul_left_cancel.mp
    rw [← hF, ← hF, he]
  · intro y
    let x (i : ι) : HahnSeries ℤ V :=
      ⟨fun k ↦ (Ring.inverse (d i k)) • (y.val i).coeff k,
        (y.val i).isPWO_support.mono
          (Function.support_smul_subset_right (fun k ↦ Ring.inverse (d i k)) (y.val i).coeff)⟩
    have hx : x ∈ weightedLattice R V w c := by
      rw [mem_weightedLattice_iff]
      intro i k hk
      simp [x, (mem_weightedLattice_iff ..).mp y.property i k hk]
    refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
    funext i
    apply HahnSeries.ext
    funext k
    rw [hF]
    change d i k • (Ring.inverse (d i k) • (y.val i).coeff k) = _
    rcases lt_or_ge (k + w i) c with hk | hk
    · simp [(mem_weightedLattice_iff ..).mp y.property i k hk]
    rw [← mul_smul, Ring.mul_inverse_cancel _ (hd i k hk), one_smul]

/-- The order bound on a single row adds to the common order bound on a vector.
Other rows may have unrelated bounds. -/
theorem mulVec_mem_lattice {R ι κ : Type*} [Semiring R] [Fintype κ]
    {A : Matrix ι κ R⸨X⸩} {v : κ → R⸨X⸩} {i : ι} {a b : ℤ}
    (hA : ∀ j, A i j ∈ lattice R R a) (hv : ∀ j, v j ∈ lattice R R b) :
    (A *ᵥ v) i ∈ lattice R R (a + b) := by
  rw [Matrix.mulVec_apply, dotProduct]
  exact Submodule.sum_mem _ fun j _ ↦ mul_mem_lattice (hA j) (hv j)

/-- The weighted filtration is the product of ordinary filtrations at the
coordinatewise rounded cutoffs. -/
theorem weightedLattice_eq_pi {Γ ι : Type*} [Ring Γ] [LinearOrder Γ] [FloorRing Γ]
    (u : ι → Γ) (c : Γ) (R V : Type*) [Semiring R] [AddCommMonoid V] [Module R V] :
    weightedLattice R V u c = Submodule.pi Set.univ (fun i ↦ lattice R V ⌈c - u i⌉) := by
  ext x
  simp only [mem_weightedLattice_iff_forall_mem_lattice, Submodule.mem_pi, Set.mem_univ,
    forall_true_left]

section Quotient

variable {Γ ι : Type*} [Ring Γ] [LinearOrder Γ] [FloorRing Γ]
    (R V : Type*) [Ring R] [AddCommGroup V] [Module R V] (w : ι → Γ) (c d : Γ)

/-- The subquotient of two weighted lattices. It vanishes when `d ≤ c`. -/
abbrev weightedLatticeQuotient :=
  (weightedLattice R V w c).Subquotient (weightedLattice R V w d)

/-- Each coordinate contributes its own interval of Laurent coefficients,
even for an infinite family of weights. -/
noncomputable def weightedLatticeQuotientEquiv :
    weightedLatticeQuotient R V w c d ≃ₗ[R]
      ∀ i, latticeQuotient R V ⌈c - w i⌉ ⌈d - w i⌉ :=
  Submodule.Subquotient.piEquiv (fun i ↦ lattice R V ⌈c - w i⌉) (fun i ↦ lattice R V ⌈d - w i⌉)

/-- On representatives the equivalence takes the indicated component. -/
@[simp↓] theorem weightedLatticeQuotientEquiv_mk
    (x : weightedLattice R V w c) (i : ι) :
    weightedLatticeQuotientEquiv R V w c d (Submodule.Quotient.mk x) i =
      Submodule.Quotient.mk
        (⟨x.val i, (mem_weightedLattice_iff_forall_mem_lattice ..).mp x.property i⟩ :
          lattice R V ⌈c - w i⌉) :=
  Submodule.Subquotient.piEquiv_mk
    (fun i ↦ lattice R V ⌈c - w i⌉) (fun i ↦ lattice R V ⌈d - w i⌉) x i

/-- Assemble a family of component jets using any representatives of its entries. -/
@[simp] theorem weightedLatticeQuotientEquiv_symm_apply
    (x : ∀ i, lattice R V ⌈c - w i⌉) :
    (weightedLatticeQuotientEquiv R V w c d).symm (fun i ↦ Submodule.Quotient.mk (x i)) =
      Submodule.Quotient.mk
        (⟨fun i ↦ (x i).val, (mem_weightedLattice_iff_forall_mem_lattice ..).mpr
          fun i ↦ (x i).property⟩ : weightedLattice R V w c) :=
  Submodule.Subquotient.piEquiv_symm_apply
    (fun i ↦ lattice R V ⌈c - w i⌉) (fun i ↦ lattice R V ⌈d - w i⌉) x

/-- The subquotient for two independently weighted cutoffs records exactly the
visible coefficients, with no finiteness assumption on the index type. -/
noncomputable def weightedLatticeCoeffEquiv (u v : ι → Γ) (c d : Γ) :
    (weightedLattice R V u c).Subquotient (weightedLattice R V v d) ≃ₗ[R]
      ((Σ i, ↥(Finset.Ico ⌈c - u i⌉ ⌈d - v i⌉)) → V) :=
  (Submodule.Subquotient.piEquiv (fun i ↦ lattice R V ⌈c - u i⌉)
    (fun i ↦ lattice R V ⌈d - v i⌉)).trans <|
    (LinearEquiv.piCongrRight fun _ ↦ latticeQuotientEquiv R V _ _).trans
      (LinearEquiv.piCurry R fun _ (_ : Finset.Ico _ _) ↦ V).symm

/-- Each slot reads one coefficient from a weighted series representative. -/
@[simp] theorem weightedLatticeCoeffEquiv_mk (u v : ι → Γ) (c d : Γ)
    (x : weightedLattice R V u c) (z : Σ i, ↥(Finset.Ico ⌈c - u i⌉ ⌈d - v i⌉)) :
    weightedLatticeCoeffEquiv R V u v c d (Submodule.Quotient.mk x) z =
      (x.val z.1).coeff z.2 := by
  erw [weightedLatticeCoeffEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.piCurry_symm_apply, Sigma.uncurry, LinearEquiv.piCongrRight_apply,
    Submodule.Subquotient.piEquiv_mk, latticeQuotientEquiv_mk]

/-- Reading all the visible coefficients of a representative and assembling them
again recovers its class, even when some coordinate intervals are empty. -/
@[simp] theorem weightedLatticeCoeffEquiv_symm_apply (u v : ι → Γ) (c d : Γ)
    (x : weightedLattice R V u c) :
    (weightedLatticeCoeffEquiv R V u v c d).symm (fun z ↦ (x.val z.1).coeff z.2) =
      Submodule.Quotient.mk x := by
  rw [LinearEquiv.symm_apply_eq]
  funext z
  rw [weightedLatticeCoeffEquiv_mk]

instance [Finite ι] [Module.Free R V] :
    Module.Free R (weightedLatticeQuotient R V w c d) := by
  let := Fintype.ofFinite ι
  exact .of_equiv (weightedLatticeQuotientEquiv R V w c d).symm

instance [Finite ι] [Module.Finite R V] :
    Module.Finite R (weightedLatticeQuotient R V w c d) := by
  let := Fintype.ofFinite ι
  exact .equiv (weightedLatticeQuotientEquiv R V w c d).symm

/-- Each shifted interval contributes its length times the rank of the
coefficient module. The upper and lower cutoffs may occur in either order. -/
theorem finrank_weightedLatticeQuotient [Fintype ι] [StrongRankCondition R] [Module.Free R V] :
    Module.finrank R (weightedLatticeQuotient R V w c d) =
      (∑ i, (⌈d - w i⌉ - ⌈c - w i⌉).toNat) * Module.finrank R V := by
  rw [(weightedLatticeCoeffEquiv R V w w c d).finrank_eq, Module.finrank_fun_eq_nat_card_mul,
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_coe, Int.card_Ico]

end Quotient

section Matrix

noncomputable section

variable {Γ : Type*} [Ring Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ] [FloorRing Γ]
  {ι κ : Type*} (R V : Type*) [Semiring R] [AddCommMonoid V] [Module R V]

/-- Matrix lattice for an arbitrary table of entry weights. -/
def weightedMatrixLattice (w : ι × κ → Γ) (c : Γ) :
    Submodule R (Matrix ι κ (HahnSeries ℤ V)) :=
  (weightedLattice R V w c).comap (curryMatrixLinearEquiv R ι κ).symm.toLinearMap

omit [IsOrderedAddMonoid Γ] in
/-- The matrix lattice is the preimage of the product lattice under uncurrying. -/
theorem weightedMatrixLattice_def (w : ι × κ → Γ) (c : Γ) :
    weightedMatrixLattice R V w c =
      (weightedLattice R V w c).comap (curryMatrixLinearEquiv R ι κ).symm.toLinearMap := by rfl

variable {R V}

omit [IsOrderedAddMonoid Γ] in
theorem mem_weightedMatrixLattice_iff_uncurry {w : ι × κ → Γ} {c : Γ}
    {X : Matrix ι κ (HahnSeries ℤ V)} :
    X ∈ weightedMatrixLattice R V w c ↔ Function.uncurry X ∈ weightedLattice R V w c := by
  rw [weightedMatrixLattice_def, Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
    curryMatrixLinearEquiv_symm_apply]

theorem mem_weightedMatrixLattice_iff {w : ι × κ → Γ} {c : Γ}
    {X : Matrix ι κ (HahnSeries ℤ V)} :
    X ∈ weightedMatrixLattice R V w c ↔
      ∀ i j (k : ℤ), (k : Γ) + w (i, j) < c → (X i j).coeff k = 0 := by
  rw [mem_weightedMatrixLattice_iff_uncurry, mem_weightedLattice_iff, Prod.forall]
  rfl

omit [IsOrderedAddMonoid Γ] in
theorem mem_weightedMatrixLattice_iff_forall_mem_lattice {w : ι × κ → Γ} {c : Γ}
    {X : Matrix ι κ (HahnSeries ℤ V)} :
    X ∈ weightedMatrixLattice R V w c ↔ ∀ i j, X i j ∈ lattice R V ⌈c - w (i, j)⌉ := by
  rw [mem_weightedMatrixLattice_iff_uncurry, mem_weightedLattice_iff_forall_mem_lattice,
    Prod.forall]
  rfl

omit [IsOrderedAddMonoid Γ] in
/-- Comparison allowing simultaneous changes of weights and threshold. -/
theorem weightedLattice_le {w w' : ι → Γ} {c d : Γ}
    (h : ∀ i, d - w' i ≤ c - w i) :
    weightedLattice R V w c ≤ weightedLattice R V w' d := by
  rw [weightedLattice_eq_pi, weightedLattice_eq_pi]
  exact Submodule.pi_mono fun i _ ↦ lattice_antitone (Int.ceil_le_ceil (h i))

omit [IsOrderedAddMonoid Γ] in
/-- Comparison for matrices with independently varying entry bounds. -/
theorem weightedMatrixLattice_le {w w' : ι × κ → Γ} {c d : Γ}
    (h : ∀ i, d - w' i ≤ c - w i) :
    weightedMatrixLattice R V w c ≤ weightedMatrixLattice R V w' d :=
  Submodule.comap_mono (weightedLattice_le h)

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]

/-- Completeness along any increasing arithmetic progression of thresholds. -/
theorem isCompleteFiltration_weightedMatrixLattice [Archimedean Γ] {d : Γ} (hd : 0 < d)
    (w : ι × κ → Γ) (c : Γ) :
    IsCompleteFiltration fun n ↦ weightedMatrixLattice R V w (c + n * d) :=
  (isCompleteFiltration_weightedLattice hd w c).comap_linearEquiv
    (curryMatrixLinearEquiv R ι κ).symm

/-- Each path through an intermediate index must meet the requested output
cutoff. The three weight tables need not be differences of offsets. -/
theorem mul_mem_weightedMatrixLattice {S μ : Type*} [Semiring S] [Fintype κ]
    {u : ι × κ → Γ} {v : κ × μ → Γ} {w : ι × μ → Γ} {c d e : Γ}
    {X : Matrix ι κ S⸨X⸩} {Y : Matrix κ μ S⸨X⸩}
    (hx : X ∈ weightedMatrixLattice S S u c) (hy : Y ∈ weightedMatrixLattice S S v d)
    (h : ∀ i j t, e - w (i, j) ≤ (c - u (i, t)) + (d - v (t, j))) :
    X * Y ∈ weightedMatrixLattice S S w e := by
  rw [mem_weightedMatrixLattice_iff_forall_mem_lattice] at hx hy ⊢
  intro i j
  rw [Matrix.mul_apply]
  apply Submodule.sum_mem
  intro t _
  exact lattice_antitone (Int.ceil_le_ceil (h i j t)) (mul_mem_lattice_ceil (hx i t) (hy t j))

/-- When all weights are differences of offsets, the intermediate
offsets cancel and the thresholds add under multiplication. -/
theorem mul_mem_weightedMatrixLattice_sub {S μ : Type*} [Semiring S] [Fintype κ]
    {r : ι → Γ} {s : κ → Γ} {t : μ → Γ} {c d : Γ}
    {X : Matrix ι κ S⸨X⸩} {Y : Matrix κ μ S⸨X⸩}
    (hx : X ∈ weightedMatrixLattice S S (fun p ↦ r p.1 - s p.2) c)
    (hy : Y ∈ weightedMatrixLattice S S (fun p ↦ s p.1 - t p.2) d) :
    X * Y ∈ weightedMatrixLattice S S (fun p ↦ r p.1 - t p.2) (c + d) :=
  mul_mem_weightedMatrixLattice hx hy fun _ _ _ ↦ le_of_eq (by abel)

end

end Matrix

end TauCeti.LaurentSeries
