/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Subquotient.Basic

/-!
# Simultaneous restriction to a family of subquotients

Restriction is always injective. For a finite family it is bijective precisely
when each coordinate admits representatives vanishing at all the other coordinates.
-/

public noncomputable section

namespace Submodule.Subquotient

section Lifts

variable {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  (P Q : ι → Submodule R M)

/-- Every class has a representative lying in all numerators and in every
denominator except possibly its own. -/
def IndependentLifts : Prop :=
  ∀ i, P i ≤ ((⨅ k, P k) ⊓ ⨅ j, ⨅ _ : j ≠ i, Q j) ⊔ Q i

theorem independentLifts_iff : IndependentLifts P Q ↔
    ∀ i, P i ≤ ((⨅ k, P k) ⊓ ⨅ j, ⨅ _ : j ≠ i, Q j) ⊔ Q i := by rfl

/-- Enlarging the denominators preserves independent lifting, with no
containment assumptions between numerators and denominators. -/
theorem IndependentLifts.mono {P Q Q' : ι → Submodule R M}
    (h : IndependentLifts P Q) (hle : Q ≤ Q') : IndependentLifts P Q' :=
  fun i ↦ (h i).trans (sup_le_sup
    (inf_le_inf_left _ (iInf_mono fun j ↦ iInf_mono fun _ ↦ hle j)) (hle i))

/-- Independent lifts give representatives in the common intersection for
every class in a single subquotient. -/
theorem IndependentLifts.iInf_sup_eq {P Q : ι → Submodule R M}
    (h : IndependentLifts P Q) {i : ι} (hle : Q i ≤ P i) :
    (⨅ j, P j) ⊔ Q i = P i :=
  le_antisymm (sup_le (iInf_le P i) hle) ((h i).trans (sup_le_sup_right inf_le_left _))

end Lifts

variable {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M]
  (P Q : ι → Submodule R M)

/-- Send a common representative to all its classes. -/
def simultaneous :
    (⨅ i, P i).Subquotient (⨅ i, Q i) →ₗ[R] ∀ i, (P i).Subquotient (Q i) :=
  LinearMap.pi fun i ↦ map LinearMap.id (iInf_le P i) (iInf_le Q i)

@[simp] theorem simultaneous_mk (x : ↥(⨅ i, P i)) (i : ι) :
    simultaneous P Q (Quotient.mk x) i =
      Quotient.mk (⟨x.val, (mem_iInf P).mp x.property i⟩ : P i) := by
  simp [simultaneous]

/-- Triviality in each coordinate forces triviality in the common quotient. -/
theorem simultaneous_injective : Function.Injective (simultaneous P Q) := by
  rw [injective_iff_map_eq_zero, (mkQ_surjective _).forall]
  simp [funext_iff, mem_iInf]

/-- Finite generation of the common intersection and Noetherianity of the
comparison intervals give finite generation of the numerator intersection. -/
theorem finite_iInf_of_subquotient (h : Module.Finite R ↥((⨅ i, P i) ⊓ ⨅ i, Q i))
    [IsNoetherian R (∀ i, (P i).Subquotient (Q i))] :
    Module.Finite R ↥(⨅ i, P i) := by
  have := Module.Finite.of_injective _ (simultaneous_injective P Q)
  rw [← map_comap_subtype] at h
  have := Module.Finite.equiv
    (equivMapOfInjective _ (⨅ i, P i).subtype_injective
      ((⨅ i, Q i).comap (⨅ i, P i).subtype)).symm
  exact Module.Finite.of_submodule_quotient ((⨅ i, Q i).comap (⨅ i, P i).subtype)

/-- A preimage of a tuple supported at one index gives an isolated lift. -/
theorem independentLifts_of_surjective (hs : Function.Surjective (simultaneous P Q)) :
    IndependentLifts P Q := by
  classical
  intro i x hx
  obtain ⟨y, hy⟩ := hs (Pi.single i (Quotient.mk (⟨x, hx⟩ : P i)))
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective _ y
  have he := congrFun hy i
  rw [simultaneous_mk, Pi.single_eq_same, eq_comm, mk_eq_mk_iff] at he
  refine mem_sup.mpr ⟨z.val, ⟨z.property, ?_⟩, x - z.val, he, by abel⟩
  refine (mem_iInf _).mpr fun j ↦ (mem_iInf _).mpr fun hji ↦ ?_
  have hj := congrFun hy j
  rw [simultaneous_mk, Pi.single_eq_of_ne hji, mk_eq_zero_iff] at hj
  exact hj

/-- For a finite family the common lift is the sum of isolated lifts. -/
theorem simultaneous_surjective_iff [Finite ι] :
    Function.Surjective (simultaneous P Q) ↔ IndependentLifts P Q := by
  classical
  let := Fintype.ofFinite ι
  refine ⟨independentLifts_of_surjective P Q, fun h y ↦ ?_⟩
  have he (i : ι) : ∃ z, simultaneous P Q z = Pi.single i (y i) := by
    obtain ⟨x, hx⟩ := Quotient.mk_surjective _ (y i)
    obtain ⟨z, ⟨hz, hz'⟩, w, hw, hzw⟩ := mem_sup.mp (h i x.property)
    refine ⟨Quotient.mk (⟨z, hz⟩ : ↥(⨅ i, P i)), funext fun j ↦ ?_⟩
    rw [simultaneous_mk]
    by_cases hj : j = i
    · subst j
      rw [Pi.single_eq_same, ← hx, eq_comm, mk_eq_mk_iff]
      change x.val - z ∈ Q i
      rwa [← hzw, add_sub_cancel_left]
    · rw [Pi.single_eq_of_ne hj, mk_eq_zero_iff]
      exact (mem_iInf _).mp ((mem_iInf _).mp hz' j) hj
  choose z hz using he
  refine ⟨∑ i, z i, ?_⟩
  simpa only [map_sum, hz] using Finset.univ_sum_single y

/-- Simultaneous restriction as an isomorphism when the lifts exist. -/
def simultaneousEquiv [Finite ι] (h : IndependentLifts P Q) :
    (⨅ i, P i).Subquotient (⨅ i, Q i) ≃ₗ[R] ∀ i, (P i).Subquotient (Q i) :=
  LinearEquiv.ofBijective _ ⟨simultaneous_injective P Q, (simultaneous_surjective_iff P Q).mpr h⟩

@[simp] theorem simultaneousEquiv_apply [Finite ι] (h : IndependentLifts P Q) (x) :
    simultaneousEquiv P Q h x = simultaneous P Q x := by rfl

/-- Simultaneous restriction commutes with every linear map preserving the two
families. The index set can be infinite. -/
theorem simultaneous_natural {N : Type*} [AddCommGroup N] [Module R N]
    {P' Q' : ι → Submodule R N} (f : M →ₗ[R] N)
    (hp : ∀ i, P i ≤ (P' i).comap f) (hq : ∀ i, Q i ≤ (Q' i).comap f)
    (x : (⨅ i, P i).Subquotient (⨅ i, Q i)) (i : ι) :
    simultaneous P' Q' (map f
      (by rw [comap_iInf]; exact iInf_mono hp)
      (by rw [comap_iInf]; exact iInf_mono hq) x) i =
      map f (hp i) (hq i) (simultaneous P Q x i) := by
  obtain ⟨y, rfl⟩ := Quotient.mk_surjective _ x
  simp only [map_mk, simultaneous_mk]

/-- Reflection of the denominator intersection on common representatives
gives injectivity on each subquotient whenever the source admits
independent lifts. No lifting hypothesis on the target is needed. -/
theorem injective_map_of_inf_comap_iInf_le {N : Type*} [AddCommGroup N] [Module R N]
    {P₀ P₁ : ι → Submodule R M} {Q₁ : ι → Submodule R N} (f : M →ₗ[R] N)
    (hd : ∀ j, P₁ j ≤ (Q₁ j).comap f) (hl : IndependentLifts P₀ P₁)
    (hs : (⨅ j, P₀ j) ⊓ (⨅ j, Q₁ j).comap f ≤ ⨅ j, P₁ j)
    {i : ι} {Q₀ : Submodule R N} (hc : P₀ i ≤ Q₀.comap f) :
    Function.Injective (Subquotient.map f hc (hd i)) := by
  rw [Subquotient.map_injective_iff]
  rintro x ⟨hxc, hfx⟩
  obtain ⟨y, ⟨hyc, hyd⟩, z, hz, rfl⟩ :=
    mem_sup.mp (((independentLifts_iff _ _).mp hl i) hxc)
  have hyQ : y ∈ (⨅ j, Q₁ j).comap f := by
    rw [mem_comap, mem_iInf]
    intro j
    by_cases hj : j = i
    · subst hj
      simpa only [_root_.map_add, add_sub_cancel_right] using (Q₁ j).sub_mem hfx (hd j hz)
    · exact hd j ((mem_iInf _).mp ((mem_iInf _).mp hyd j) hj)
  exact (P₁ i).add_mem ((mem_iInf _).mp (hs ⟨hyc, hyQ⟩) i) hz

/-- Interpolation descends through a map of pairs that is onto on
each subquotient. Surjectivity on the numerators is not required. -/
theorem surjective_simultaneous_of_map {N : Type*} [AddCommGroup N] [Module R N]
    {P Q : ι → Submodule R M} {P' Q' : ι → Submodule R N} (f : M →ₗ[R] N)
    (hp : ∀ i, P i ≤ (P' i).comap f) (hq : ∀ i, Q i ≤ (Q' i).comap f)
    (hs : ∀ i, P' i ≤ (P i).map f ⊔ Q' i)
    (h : Function.Surjective (simultaneous P Q)) :
    Function.Surjective (simultaneous P' Q') := by
  have he := Function.Surjective.piMap fun i ↦
    (map_surjective_iff f (hp i) (hq i)).mpr (hs i)
  intro y
  obtain ⟨x, hx⟩ := (he.comp h) y
  exact ⟨_, funext fun i ↦ (simultaneous_natural P Q f hp hq x i).trans (congrFun hx i)⟩

/-- A bound on the common numerator allows simultaneous lifting precisely
when each tuple has representatives satisfying the bound. -/
theorem surjective_simultaneous_mk_iff (U : M → Prop) :
    Function.Surjective (fun x : {x : ↥(⨅ i, P i) // U x.val} ↦
      simultaneous P Q (Quotient.mk x.val)) ↔
      ∀ y : ∀ i, P i, ∃ x ∈ ⨅ i, P i, U x ∧ ∀ i, x - (y i).val ∈ Q i := by
  constructor
  · intro h y
    obtain ⟨x, hx⟩ := h (fun i ↦ Quotient.mk (y i))
    refine ⟨x.val.val, x.val.prop, x.prop, fun i ↦ ?_⟩
    have hi := congrFun hx i
    dsimp only at hi
    rw [simultaneous_mk, mk_eq_mk_iff] at hi
    exact hi
  · intro h y
    choose z hz using fun i ↦ Quotient.mk_surjective _ (y i)
    obtain ⟨x, hx, hu, he⟩ := h z
    refine ⟨⟨⟨x, hx⟩, hu⟩, funext fun i ↦ ?_⟩
    dsimp only
    rw [simultaneous_mk, ← hz, mk_eq_mk_iff]
    exact he i

/-- Simultaneous restriction is onto precisely when arbitrary representatives
in the individual numerators can be interpolated by a common representative.
No ordering between the two families is required. -/
theorem surjective_simultaneous_iff_exists {P Q : ι → Submodule R M} :
    Function.Surjective (simultaneous P Q) ↔
      ∀ y : ∀ i, P i, ∃ x ∈ ⨅ i, P i, ∀ i, x - (y i).val ∈ Q i := by
  have hs : Function.Surjective (fun x : {x : ↥(⨅ i, P i) // True} ↦
      (Quotient.mk x.val : (⨅ i, P i).Subquotient (⨅ i, Q i))) := by
    intro y
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ y
    exact ⟨⟨x, trivial⟩, rfl⟩
  rw [← Function.Surjective.of_comp_iff (simultaneous P Q) hs, Function.comp_def,
    surjective_simultaneous_mk_iff P Q (fun _ ↦ True)]
  simp only [true_and]

/-- Interpolation persists after discarding any collection of rows. -/
theorem surjective_simultaneous_subtype {P Q : ι → Submodule R M} (p : ι → Prop)
    (h : Function.Surjective (simultaneous P Q)) :
    Function.Surjective (simultaneous (fun i : Subtype p ↦ P i) (fun i ↦ Q i)) := by
  rw [surjective_simultaneous_iff_exists] at h ⊢
  intro y
  obtain ⟨u, hu⟩ := Subtype.surjective_restrict (β := fun i ↦ ↥(P i)) p y
  obtain ⟨x, hx, he⟩ := h u
  subst y
  exact ⟨x, (mem_iInf _).mpr fun i ↦ (mem_iInf _).mp hx i, fun i ↦ he i⟩

end Submodule.Subquotient
