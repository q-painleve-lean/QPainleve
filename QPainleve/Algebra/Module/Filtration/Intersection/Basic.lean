/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import TauCeti.LinearAlgebra.Quotient.Subquotient
public import Mathlib.RingTheory.Noetherian.Basic
import QPainleve.Order.Filter.NegativeStep
import TauCeti.Algebra.Group.Action.Pow
import QPainleve.Order.CompleteLattice
import QPainleve.Algebra.Module.Submodule.Directed.Basic

/-!
# Simultaneous lower bounds on decreasing filtrations

Increasing a single bound gives an exact pair with the projection to the grade.
The last lemma tests exactness of this pair after tensoring.
-/

public section

open Module TensorProduct LinearMap

namespace Submodule

section

variable {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  (F : ι → ℤ → Submodule R M)

/-- Impose a separate lower bound on each filtration. -/
def intersectionStep (h : ι → ℤ) : Submodule R M := ⨅ i, F i (h i)

/-- Expand simultaneous bounds into the infimum of the individual steps. -/
theorem intersectionStep_def (h : ι → ℤ) : intersectionStep F h = ⨅ i, F i (h i) := by rfl

/-- The selected submodules alone determine the simultaneous intersection. -/
theorem intersectionStep_eq_of_eq {G : ι → ℤ → Submodule R M} {c l : ι → ℤ}
    (h : ∀ i, F i (c i) = G i (l i)) : intersectionStep F c = intersectionStep G l :=
  iInf_congr h

@[simp] theorem mem_intersectionStep {h : ι → ℤ} {x : M} :
    x ∈ intersectionStep F h ↔ ∀ i, x ∈ F i (h i) := mem_iInf _

theorem intersectionStep_le {h : ι → ℤ} (i : ι) :
    intersectionStep F h ≤ F i (h i) := iInf_le _ i

theorem le_intersectionStep_iff {h : ι → ℤ} {N : Submodule R M} :
    N ≤ intersectionStep F h ↔ ∀ i, N ≤ F i (h i) := le_iInf_iff

/-- Raising lower bounds shrinks the intersection. -/
theorem antitone_intersectionStep (ha : ∀ i, Antitone (F i)) :
    Antitone (intersectionStep F) :=
  fun _ _ h ↦ iInf_mono fun i ↦ ha i (h i)

section Weighted

variable {F : ι → ℤ → Submodule R M} {b : ι → ℤ}

/-- Each antitone filtration increases along its nonpositive weight. -/
theorem monotone_steps_add_nsmul (ha : ∀ i, Antitone (F i))
    (hb : ∀ i, b i ≤ 0) (l : ι → ℤ) :
    Monotone fun k : ℕ ↦ fun i ↦ F i (l i + k • b i) :=
  fun _ _ h i ↦ (ha i).monotone_add_nsmul (hb i) (l i) h

/-- Nonpositive weights define an increasing sequence of simultaneous steps. -/
theorem monotone_intersectionStep_add_nsmul (ha : ∀ i, Antitone (F i))
    (hb : ∀ i, b i ≤ 0) (l : ι → ℤ) :
    Monotone fun k : ℕ ↦ intersectionStep F (l + k • b) :=
  fun _ _ h ↦ iInf_mono (monotone_steps_add_nsmul ha hb l h)

/-- Along strictly negative weights the simultaneous bounds exhaust the
intersection of the individual unions. The rows need not be exhaustive. -/
theorem iSup_intersectionStep_add_nsmul [Finite ι] (ha : ∀ i, Antitone (F i))
    (hb : ∀ i, b i < 0) (l : ι → ℤ) :
    (⨆ k : ℕ, intersectionStep F (l + k • b)) = ⨅ i, ⨆ n, F i n := by
  simp only [intersectionStep_def, Pi.add_apply, Pi.smul_apply]
  have hm := monotone_steps_add_nsmul ha (fun i ↦ (hb i).le) l
  rw [iSup_iInf_eq_iInf_iSup_of_monotone hm]
  exact iInf_congr fun i ↦ (ha i).iSup_add_nsmul (hb i) (l i)

/-- A shift of weight `b` reflects membership between consecutive weighted
bounds. No invertibility or sign condition is required here. -/
theorem mem_intersectionStep_add_succ_nsmul_iff {T : M → M}
    (hs : ∀ i n x, T x ∈ F i (n + b i) ↔ x ∈ F i n)
    (l : ι → ℤ) (k : ℕ) (x : M) :
    T x ∈ intersectionStep F (l + (k + 1) • b) ↔
      x ∈ intersectionStep F (l + k • b) := by
  rw [succ_nsmul, ← add_assoc]
  simp only [mem_intersectionStep, Pi.add_apply, hs]

end Weighted

/-- Translating every individual bound translates the intersection, including
the empty intersection. -/
theorem map_intersectionStep {F} {T : M ≃ₗ[R] M} {b : ι → ℤ}
    (ht : ∀ i s, (F i s).map T.toLinearMap = F i (s + b i))
    (h : ι → ℤ) :
    (intersectionStep F h).map T.toLinearMap = intersectionStep F (h + b) := by
  simpa only [intersectionStep, orderIsoMapComap_apply, ht, Pi.add_apply] using
    (Submodule.orderIsoMapComap T).map_iInf (fun i ↦ F i (h i))

/-- Translate every bound by the degree of the kth power. -/
theorem map_pow_intersectionStep {F} {T : M ≃ₗ[R] M} {b : ι → ℤ}
    (ht : ∀ i s, (F i s).map T.toLinearMap = F i (s + b i)) (a : ι → ℤ) (k : ℕ) :
    (intersectionStep F a).map (T.toLinearMap ^ k) = intersectionStep F (a + k • b) := by
  induction k with
  | zero => simp [Module.End.one_eq_id]
  | succ k ih =>
    rw [pow_succ', Module.End.mul_eq_comp, Submodule.map_comp, ih, map_intersectionStep ht,
      succ_nsmul, add_assoc]

/-- The intersection with a translate imposes the stronger bound at each label. -/
theorem inf_map_iInf_shift {F : ι → ℤ → Submodule R M} {T : M ≃ₗ[R] M} {b : ι → ℤ}
    (ht : ∀ i s, (F i s).map T.toLinearMap = F i (s + b i))
    (ha : ∀ i, Antitone (F i)) (l : ι → ℤ) :
    (⨅ i, F i (l i)) ⊓ (⨅ i, F i (l i)).map T.toLinearMap =
      ⨅ i, F i (l i + max 0 (b i)) := by
  rw [← intersectionStep_def, map_intersectionStep ht, intersectionStep_def,
    intersectionStep_def, iInf_inf_iInf_eq_iInf_max_of_antitone ha l (l + b)]
  simp [add_max]

/-- A section in the union of each filtration has simultaneous lower bounds. -/
theorem exists_mem_intersectionStep_of_mem_iSup {P : ι → ℤ → Submodule R M}
    (ha : ∀ i, Antitone (P i)) {x : M} (hx : ∀ i, x ∈ ⨆ n, P i n) :
    ∃ h : ι → ℤ, x ∈ intersectionStep P h := by
  simp only [mem_intersectionStep]
  exact Classical.axiomOfChoice fun i ↦
    (mem_iSup_of_directed _ (ha i).directed_le).mp (hx i)

/-- Exhaustive filtrations give simultaneous lower bounds for every element. -/
theorem exists_mem_intersectionStep_of_iSup_eq_top {P : ι → ℤ → Submodule R M}
    (ha : ∀ i, Antitone (P i)) (hex : ∀ i, ⨆ n, P i n = ⊤) (x : M) :
    ∃ h : ι → ℤ, x ∈ intersectionStep P h :=
  exists_mem_intersectionStep_of_mem_iSup ha (x := x) fun i ↦ by rw [hex]; exact mem_top

/-- The simultaneous intersections of any family of exhaustive decreasing
filtrations exhaust the ambient module. -/
theorem iSup_intersectionStep_eq_top {P : ι → ℤ → Submodule R M}
    (ha : ∀ i, Antitone (P i)) (hex : ∀ i, ⨆ n, P i n = ⊤) :
    ⨆ h, intersectionStep P h = ⊤ := by
  refine eq_top_iff.mpr fun x _ ↦ ?_
  obtain ⟨h, hx⟩ := exists_mem_intersectionStep_of_iSup_eq_top ha hex x
  exact le_iSup (intersectionStep P) h hx

end

section

variable {ι : Type*}

section

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  {F : ι → ℤ → Submodule R M} {b : ι → ℤ} {z : R}

/-- Multiplication by a parameter of weight `b i` raises the simultaneous
bounds by the full vector of weights, at every precision. -/
theorem pow_smul_mem_intersectionStep_iff
    (hs : ∀ i n x, z • x ∈ F i (n + b i) ↔ x ∈ F i n)
    (h : ι → ℤ) (n : ℕ) (x : M) :
    z ^ n • x ∈ intersectionStep F (h + n • b) ↔ x ∈ intersectionStep F h := by
  have he := Function.iterate_iff (f := Prod.map (· + b) (z • ·))
    (P := fun p : (ι → ℤ) × M ↦ p.2 ∈ intersectionStep F p.1)
    (fun p ↦ by simp only [Prod.map, mem_intersectionStep, Pi.add_apply, hs]) n (h, x)
  simpa only [Prod.map_iterate, Prod.map, add_right_iterate_apply, smul_iterate_apply] using he

end

section

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  {F : ι → ℤ → Submodule R M} {b : ι → ℤ} {z : R}

/-- The parameter-adic filtration equals the filtration by weighted bounds.
This identity also applies to an infinite family of endpoints. -/
theorem span_pow_smul_intersectionStep
    (hz : Function.Surjective (fun x : M ↦ z • x))
    (hs : ∀ i n x, z • x ∈ F i (n + b i) ↔ x ∈ F i n)
    (h : ι → ℤ) (n : ℕ) :
    Ideal.span {z} ^ n • intersectionStep F h = intersectionStep F (h + n • b) := by
  rw [Ideal.span_singleton_pow, ideal_span_singleton_smul, Submodule.pointwise_smul_def]
  let g := DistribSMul.toLinearMap R M (z ^ n)
  have he : (intersectionStep F (h + n • b)).comap g = intersectionStep F h := by
    ext x
    exact pow_smul_mem_intersectionStep_iff hs h n x
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨x, hx⟩ := hz.iterate n y
    exact ⟨x, by rwa [smul_iterate_apply] at hx⟩
  rw [← he, Submodule.map_comap_eq_of_surjective hg]

end

end

variable {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M]
  (F : ι → ℤ → Submodule R M)

namespace IntersectionStep

variable {F} {j : ι} {s : ℤ} {h : ι → ℤ}

/-- The projection of an intersection to one of the grades. -/
def toGrade (F : ι → ℤ → Submodule R M) (hj : h j = s) :
    intersectionStep F h →ₗ[R] (F j s).Subquotient (F j (s + 1)) :=
  ((F j (s + 1)).comap (F j s).subtype).mkQ ∘ₗ inclusion
    (show intersectionStep F h ≤ F j s by rw [← hj]; exact intersectionStep_le F j)

@[simp] theorem toGrade_apply (hj : h j = s) (x : intersectionStep F h) :
    toGrade F hj x = Submodule.Quotient.mk
      (⟨x.val, hj ▸ (mem_intersectionStep F).mp x.property j⟩ : F j s) := by rfl

/-- Lowering the other bounds enlarges the image in the fixed grade. -/
theorem range_toGrade_mono (ha : ∀ i, Antitone (F i)) {k : ι → ℤ}
    (hj : h j = s) (kj : k j = s) (hk : k ≤ h) :
    range (toGrade F hj) ≤ range (toGrade F kj) := by
  rintro _ ⟨x, rfl⟩
  exact ⟨inclusion (antitone_intersectionStep F ha hk) x, rfl⟩

section
variable [DecidableEq ι]

/-- Raising a single bound cuts out just one further filtration condition. -/
theorem add_single_eq_inf (ha : Antitone (F j)) (h : ι → ℤ) :
    intersectionStep F (h + Pi.single j 1) = intersectionStep F h ⊓ F j (h j + 1) := by
  ext x
  simp only [mem_intersectionStep, mem_inf, Pi.add_apply]
  constructor
  · intro hx
    have hj := hx j
    rw [Pi.single_eq_same] at hj
    refine ⟨fun i ↦ ?_, hj⟩
    by_cases e : i = j
    · subst i
      exact ha (by omega : h j ≤ h j + 1) hj
    · simpa [e] using hx i
  · rintro ⟨hx, hj⟩ i
    by_cases e : i = j
    · subst i
      simpa using hj
    · simpa [e] using hx i

/-- Inclusion when one lower bound increases by one. -/
def nextInclusion (ha : Antitone (F j)) (h : ι → ℤ) :
    intersectionStep F (h + Pi.single j 1) →ₗ[R] intersectionStep F h :=
  inclusion (by rw [add_single_eq_inf ha]; exact inf_le_left)

@[simp] theorem coe_nextInclusion (ha : Antitone (F j))
    (x : intersectionStep F (h + Pi.single j 1)) :
    (nextInclusion ha h x : M) = x := by rfl

/-- The kernel of projection is the intersection with one raised bound. -/
theorem exact_toGrade (ha : Antitone (F j)) (hj : h j = s) :
    Function.Exact (nextInclusion ha h) (toGrade F hj) := by
  subst s
  intro x
  rw [toGrade_apply, Subquotient.mk_eq_zero_iff]
  constructor
  · intro hx
    exact ⟨⟨x.val, by rw [add_single_eq_inf ha]; exact ⟨x.property, hx⟩⟩, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ((show y.val ∈ intersectionStep F h ⊓ F j (h j + 1) by
      rw [← add_single_eq_inf ha]; exact y.property)).2

section
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {F : ι → ℤ → Submodule R M}

/-- Tensoring preserves exactness if the old intersection embeds and the new one
contains every common image after tensoring. -/
theorem exact_lTensor_toGrade (ha : Antitone (F j)) (hj : h j = s)
    (K : Type*) [AddCommGroup K] [Module R K]
    (hi : Function.Injective ((intersectionStep F h).subtype.lTensor K))
    (he : range ((intersectionStep F h).subtype.lTensor K) ⊓
      range ((F j (s + 1)).subtype.lTensor K) ≤
      range ((intersectionStep F (h + Pi.single j 1)).subtype.lTensor K)) :
    Function.Exact ((nextInclusion ha h).lTensor K) ((toGrade F hj).lTensor K) := by
  subst s
  let L := F j (h j)
  let N := (F j (h j + 1)).comap L.subtype
  let u := inclusion (show intersectionStep F h ≤ L from intersectionStep_le F j)
  have hc : L.subtype ∘ₗ u = (intersectionStep F h).subtype := rfl
  have hn : (intersectionStep F h).subtype ∘ₗ nextInclusion ha h =
      (intersectionStep F (h + Pi.single j 1)).subtype := rfl
  intro x
  constructor
  · intro hx
    change ((N.mkQ ∘ₗ u).lTensor K) x = 0 at hx
    rw [lTensor_comp, comp_apply] at hx
    obtain ⟨z, hz⟩ := (lTensor_exact K (exact_subtype_mkQ N) N.mkQ_surjective _).mp hx
    let t := L.subtype.comp N.subtype
    let r := t.codRestrict (F j (h j + 1)) (fun y ↦ y.property)
    have ht : (F j (h j + 1)).subtype ∘ₗ r = t := rfl
    have hm : (intersectionStep F h).subtype.lTensor K x ∈
        range ((F j (h j + 1)).subtype.lTensor K) := by
      refine ⟨r.lTensor K z, ?_⟩
      rw [← comp_apply, ← lTensor_comp, ht]
      simp only [t, lTensor_comp, comp_apply, hz, ← hc]
    obtain ⟨w, hw⟩ := he (show _ ∈ _ ⊓ _ from ⟨⟨x, rfl⟩, hm⟩)
    exact ⟨w, hi (by rw [← comp_apply, ← lTensor_comp, hn]; exact hw)⟩
  · rintro ⟨y, rfl⟩
    rw [← comp_apply, ← lTensor_comp, (exact_toGrade ha rfl).linearMap_comp_eq_zero]
    simp


end

end

end IntersectionStep

open scoped Pointwise

section

variable {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  {P : ι → ℤ → Submodule R M} {F : M ≃ₗ[R] M} {a : ι → ℤ}
  (hf : ∀ i k, (P i k).map F.toLinearMap = P i (k + a i))

include hf

/-- Integer powers simultaneously translate the bounds by the degrees of the action. -/
theorem zpow_smul_intersectionStep (l : ι → ℤ) (k : ℤ) :
    F ^ k • intersectionStep P l = intersectionStep P (l + k • a) :=
  TauCeti.zpow_smul_eq_add_zsmul (g := F) (c := intersectionStep P)
    (fun h ↦ map_intersectionStep hf h) k l

omit hf in
/-- Intersecting two systems of bounds imposes their pointwise maximum. -/
theorem intersectionStep_inf (ha : ∀ i, Antitone (P i)) (u v : ι → ℤ) :
    intersectionStep P u ⊓ intersectionStep P v = intersectionStep P (u ⊔ v) := by
  rw [intersectionStep_def, intersectionStep_def, intersectionStep_def,
    iInf_inf_iInf_eq_iInf_max_of_antitone ha u v]
  rfl

end

section Translation

variable {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {F : ι → ℤ → Submodule R M} {T : Module.End R M} {d : ι → ℤ}

/-- An automorphism shifting each family by its own degree maps their
common intersection onto itself. -/
theorem map_iInf_iInf_eq_of_shift (ht : Function.Bijective T)
    (h : ∀ i j, (F i j).map T = F i (j + d i)) :
    (⨅ i, ⨅ j, F i j).map T = ⨅ i, ⨅ j, F i j := by
  let e := orderIsoMapComap (LinearEquiv.ofBijective T ht)
  refine (e.map_iInf _).trans (iInf_congr fun i ↦ ?_)
  refine (e.map_iInf _).trans ((iInf_congr fun j ↦ h i j).trans ?_)
  exact (Equiv.addRight (d i)).iInf_comp

/-- Forward shifts suffice for invariance of the common tail. -/
theorem iInf_iInf_le_comap_of_shift (h : ∀ i j, (F i j).map T ≤ F i (j + d i)) :
    (⨅ i, ⨅ j, F i j) ≤ (⨅ i, ⨅ j, F i j).comap T := by
  apply map_le_iff_le_comap.mp
  refine le_iInf fun i ↦ le_iInf fun j ↦ ?_
  have H := h i (j - d i)
  rw [sub_add_cancel] at H
  exact le_trans (map_mono (iInf_le_of_le i (iInf_le _ (j - d i)))) H

/-- A single Noetherian bound makes the common tail Noetherian. -/
theorem isNoetherian_iInf_iInf_of_intersectionStep (l : ι → ℤ)
    [IsNoetherian R (intersectionStep F l)] : IsNoetherian R ↥(⨅ i, ⨅ j, F i j) := by
  have hl : (⨅ i, ⨅ j, F i j) ≤ intersectionStep F l :=
    le_intersectionStep_iff F |>.mpr fun i ↦ iInf_le_of_le i (iInf_le _ (l i))
  exact isNoetherian_of_le hl

end Translation

end Submodule

namespace QPainleve

/-- Forward shift bounds carry the tightened simultaneous cut into the
original cut. -/
theorem intersectionStep_le_comap {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {P : ι → ℤ → Submodule R M} {T : Module.End R M} {b : ι → ℤ}
    (ha : ∀ i, Antitone (P i)) (ht : ∀ i n, (P i n).map T ≤ P i (n + b i)) (c : ι → ℤ) :
    Submodule.intersectionStep P (c ⊔ (c - b)) ≤ (Submodule.intersectionStep P c).comap T :=
  Submodule.map_le_iff_le_comap.mp <| (Submodule.le_intersectionStep_iff P).mpr fun i ↦
    (Submodule.map_mono ((Submodule.antitone_intersectionStep P ha le_sup_right).trans
      (Submodule.intersectionStep_le P i))).trans
      (by simpa only [Pi.sub_apply, sub_add_cancel] using ht i (c i - b i))

/-- The domain of a partial shift is a simultaneous cut whenever the
shift shifts each step's preimage by its weight. -/
theorem inf_comap_intersectionStep {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {P : ι → ℤ → Submodule R M} {T : Module.End R M} {b : ι → ℤ}
    (ha : ∀ i, Antitone (P i)) (ht : ∀ i n, (P i n).comap T = P i (n - b i)) (c : ι → ℤ) :
    Submodule.intersectionStep P c ⊓ (Submodule.intersectionStep P c).comap T =
      Submodule.intersectionStep P (c ⊔ (c - b)) := by
  rw [Submodule.intersectionStep_def, Submodule.comap_iInf]
  simp_rw [ht]
  change Submodule.intersectionStep P c ⊓ Submodule.intersectionStep P (c - b) = _
  exact Submodule.intersectionStep_inf ha c (c - b)

end QPainleve
