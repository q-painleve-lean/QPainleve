/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Coprime.Lemmas
public import TauCeti.Algebra.Module.Submodule.Modification.Glue
public import Mathlib.RingTheory.Jacobson.Ideal
import TauCeti.RingTheory.Ideal.Maps

/-!
# Simultaneous disjoint modifications of a submodule

Fix a reference submodule `L` and prescribe independent changes `M i` supported
along pairwise coprime ideals `I i`. The simultaneous change has the following
intrinsic characterisation. Away from the product of all the ideals it agrees with
`L`, and away from the product of the other ideals it agrees with `M i`.
The construction allows enlargements and shrinkages in the same family.

Tau Ceti's two-piece gluing gives existence. Its uniqueness makes the result independent
of the order and compatible with extension of scalars via submodule images.
-/

public section

open Finset

namespace Submodule

variable {ι R V : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
    {L N P : Submodule R V} {s : Finset ι} {I : ι → Ideal R}

/-- A modification is supported along a finite supremum of ideals exactly when it
is a modification along each of them. -/
@[simp] theorem isModificationAlong_finset_sup :
    IsModificationAlong (s.sup I) L N ↔ ∀ i ∈ s, IsModificationAlong (I i) L N := by
  refine ⟨fun h i hi ↦ h.anti (le_sup hi), ?_⟩
  exact Finset.sup_induction (p := fun J ↦ IsModificationAlong J L N) isModificationAlong_bot
    (fun _ ha _ hb ↦ ha.sup hb)

variable [DecidableEq ι] {M : ι → Submodule R V}

/-- `N` agrees with `L` off the specified sites and realises the prescribed
submodule `M i` at each site `i ∈ s`. Both conditions use a uniformly bounded
power of the indicated ideal as in `IsModificationAlong`. -/
structure GluesModifications (I : ι → Ideal R) (s : Finset ι) (L : Submodule R V)
    (M : ι → Submodule R V) (N : Submodule R V) : Prop where
  /-- Outside the chosen sites, the family agrees with the reference. -/
  total : IsModificationAlong (∏ i ∈ s, I i) L N
  /-- At one site only the ideals at the other sites can be discarded. -/
  site : ∀ i ∈ s, IsModificationAlong (∏ j ∈ s.erase i, I j) N (M i)

namespace GluesModifications

/-- Two families agreeing on all sites and off their union agree globally. -/
theorem unique (h : GluesModifications I s L M N) (h' : GluesModifications I s L M P)
    (hc : Set.Pairwise (↑s : Set ι) (fun i j ↦ IsCoprime (I i) (I j))) :
    N = P := by
  have hprod := hc.isCoprime_prod_erase
  let J := fun i ↦ ∏ j ∈ s.erase i, I j
  have ht : IsModificationAlong (s.sup J) N P :=
    isModificationAlong_finset_sup.mpr fun i hi ↦ (h.site i hi).trans (h'.site i hi).symm
  apply (h.total.symm.trans h'.total).eq_of_isCoprime ht
  refine Ideal.isCoprime_iff_sup_eq.mpr (Ideal.prod_sup_eq_top fun i hi ↦ ?_)
  exact top_unique ((Ideal.isCoprime_iff_sup_eq.mp (hprod i hi)).ge.trans
    (sup_le_sup_left (Finset.le_sup (f := J) hi) _))

/-- The modification at a single site is recovered from the global submodule
and the reference by the two-piece gluing construction. -/
theorem recover (h : GluesModifications I s L M N) (i : ι) (hi : i ∈ s)
    (hc : IsCoprime (I i) (∏ j ∈ s.erase i, I j)) (hm : IsModificationAlong (I i) L (M i)) :
    glue (I i) (∏ j ∈ s.erase i, I j) L N = M i :=
  glue_eq_of_isModificationAlong hc hm (h.site i hi).symm

/-- With no sites the lattice is unchanged. -/
@[simp] theorem empty : GluesModifications I ∅ L M N ↔ L = N := by
  constructor
  · intro h
    simpa [Ideal.one_eq_top, isModificationAlong_top] using h.total
  · rintro rfl
    exact ⟨.refl _ _, by simp⟩

/-- For a single site, gluing prescribes exactly its modification. -/
@[simp] theorem singleton {i : ι} :
    GluesModifications I {i} L M N ↔ IsModificationAlong (I i) L (M i) ∧ N = M i := by
  constructor
  · intro h
    have he : N = M i := by simpa [Ideal.one_eq_top] using h.site i (mem_singleton_self i)
    exact ⟨by simpa [he] using h.total, he⟩
  · rintro ⟨hm, rfl⟩
    exact ⟨by simpa using hm, by simp [Ideal.one_eq_top]⟩

/-- Insert one fresh modification. This is the induction step for the simultaneous
construction and fixes the orientation of the two-piece operation. -/
theorem insert (h : GluesModifications I s L M N) {i : ι} (hi : i ∉ s)
    (hc : ∀ j ∈ s, IsCoprime (I i) (I j)) (hm : IsModificationAlong (I i) L (M i)) :
    GluesModifications I (insert i s) L M (glue (I i) (∏ j ∈ s, I j) N (M i)) := by
  have hd : IsModificationAlong (I i * ∏ j ∈ s, I j) N (M i) := by
    rw [mul_comm]
    exact h.total.symm.mul hm
  have he := IsCoprime.prod_right hc
  constructor
  · rw [prod_insert hi, mul_comm]
    exact h.total.mul (hd.glue_left he)
  · intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · rw [erase_insert hi]
      exact hd.glue_right he
    · rw [erase_insert_of_ne (by rintro rfl; contradiction),
        prod_insert (fun hmem ↦ hi (mem_of_mem_erase hmem))]
      exact (hd.glue_left he).symm.mul (h.site j hj)

end GluesModifications

private theorem exists_gluesModifications_and
    (hc : Set.Pairwise (↑s : Set ι) (fun i j ↦ IsCoprime (I i) (I j)))
    (hm : ∀ i ∈ s, IsModificationAlong (I i) L (M i))
    (p : Submodule R V → Prop) (hL : p L) (hM : ∀ i ∈ s, p (M i))
    (step : ∀ {I J : Ideal R} {A B : Submodule R V},
      IsModificationAlong (I * J) A B → IsCoprime I J → p A → p B → p (glue I J A B)) :
    ∃ N, GluesModifications I s L M N ∧ p N := by
  induction s using Finset.induction_on with
  | empty => exact ⟨L, GluesModifications.empty.mpr rfl, hL⟩
  | insert i s hi ih =>
    obtain ⟨P, hP, hp⟩ := ih (hc.mono (coe_subset.mpr (subset_insert i s)))
      (fun j hj ↦ hm j (mem_insert_of_mem hj)) (fun j hj ↦ hM j (mem_insert_of_mem hj))
    have hi' := mem_insert_self i s
    have hc₀ : ∀ j ∈ s, IsCoprime (I i) (I j) :=
      fun j hj ↦ hc hi' (mem_insert_of_mem hj) (by rintro rfl; contradiction)
    refine ⟨_, hP.insert hi hc₀ (hm i hi'), step ?_ (IsCoprime.prod_right hc₀) hp (hM i hi')⟩
    rw [mul_comm]
    exact hP.total.symm.mul (hm i hi')

/-- Pairwise coprime sites with prescribed modifications of a common reference
admit a unique simultaneous global modification. -/
theorem existsUnique_gluesModifications
    (hc : Set.Pairwise (↑s : Set ι) (fun i j ↦ IsCoprime (I i) (I j)))
    (hm : ∀ i ∈ s, IsModificationAlong (I i) L (M i)) :
    ∃! N, GluesModifications I s L M N := by
  obtain ⟨N, hN, _⟩ := exists_gluesModifications_and hc hm (fun _ ↦ True) trivial
    (fun _ _ ↦ trivial) (fun _ _ _ _ ↦ trivial)
  exact ⟨N, hN, fun _ h ↦ h.unique hN hc⟩

/-- Any predicate preserved by two-piece coprime gluing passes to a simultaneous
modification. This eliminates the need to choose an ordering for induction. -/
theorem GluesModifications.induction_on (h : GluesModifications I s L M N)
    (hc : Set.Pairwise (↑s : Set ι) (fun i j ↦ IsCoprime (I i) (I j)))
    (hm : ∀ i ∈ s, IsModificationAlong (I i) L (M i))
    (p : Submodule R V → Prop) (hL : p L) (hM : ∀ i ∈ s, p (M i))
    (step : ∀ {I J : Ideal R} {A B : Submodule R V},
      IsModificationAlong (I * J) A B → IsCoprime I J → p A → p B → p (glue I J A B)) :
    p N := by
  obtain ⟨P, hP, hp⟩ := exists_gluesModifications_and hc hm p hL hM step
  exact hP.unique h hc ▸ hp

namespace GluesModifications

/-- Finite generation is preserved by simultaneous modification. -/
theorem fg (h : GluesModifications I s L M N)
    (hc : Set.Pairwise (↑s : Set ι) (fun i j ↦ IsCoprime (I i) (I j)))
    (hm : ∀ i ∈ s, IsModificationAlong (I i) L (M i)) (hL : L.FG)
    (hM : ∀ i ∈ s, (M i).FG) : N.FG :=
  h.induction_on hc hm Submodule.FG hL hM fun hg hp ↦ hg.fg_glue hp

/-- Projectivity is preserved over arbitrary commutative semirings. -/
theorem projective (h : GluesModifications I s L M N)
    (hc : Set.Pairwise (↑s : Set ι) (fun i j ↦ IsCoprime (I i) (I j)))
    (hm : ∀ i ∈ s, IsModificationAlong (I i) L (M i))
    [Module.Projective R L] (hM : ∀ i ∈ s, Module.Projective R (M i)) :
    Module.Projective R N := by
  apply h.induction_on hc hm (fun U ↦ Module.Projective R U) inferInstance hM
  intro I J A B hg hp _ _
  exact hg.projective_glue hp

variable {W : Type*} [AddCommMonoid W] [Module R W]

/-- Taking images under a linear map preserves the local prescriptions. -/
theorem map (h : GluesModifications I s L M N) (f : V →ₗ[R] W) :
    GluesModifications I s (L.map f) (fun i ↦ (M i).map f) (N.map f) :=
  ⟨h.total.map f, fun i hi ↦ (h.site i hi).map f⟩

/-- Pulling a family back along a linear map also transports the assembly. -/
theorem comap {L N : Submodule R W} {M : ι → Submodule R W}
    (h : GluesModifications I s L M N) (f : V →ₗ[R] W) :
    GluesModifications I s (L.comap f) (fun i ↦ (M i).comap f) (N.comap f) :=
  ⟨h.total.comap f, fun i hi ↦ (h.site i hi).comap f⟩

variable {A : Type*} [CommSemiring A] [Algebra R A] [Module A W] [IsScalarTower R A W]

/-- The submodule image over an arbitrary coefficient algebra realises the changed
local data, including for non-flat algebras. -/
theorem span_image (h : GluesModifications I s L M N) (f : V →ₗ[R] W) :
    GluesModifications (fun i ↦ (I i).map (algebraMap R A)) s
      (span A (f '' L)) (fun i ↦ span A (f '' M i)) (span A (f '' N)) := by
  constructor
  · simpa only [Ideal.map_finset_prod] using h.total.span_image (A := A) f
  · intro i hi
    simpa only [Ideal.map_finset_prod] using (h.site i hi).span_image (A := A) f

/-- In a chart inverting all the other sites, the simultaneous modification
generates exactly the prescribed submodule. -/
theorem span_image_eq_site (h : GluesModifications I s L M N) (f : V →ₗ[R] W)
    (i : ι) (hi : i ∈ s) (hI : ∀ j ∈ s, j ≠ i → (I j).map (algebraMap R A) = ⊤) :
    span A (f '' N) = span A (f '' M i) := by
  refine (h.site i hi).span_image_eq ?_ f
  rw [Ideal.map_finset_prod]
  exact (Finset.prod_eq_one fun j hj ↦
    (hI j (mem_of_mem_erase hj) (ne_of_mem_erase hj)).trans Ideal.one_eq_top.symm).trans
      Ideal.one_eq_top

/-- A chart sending one site ideal into its Jacobson radical recovers the prescribed
submodule there, provided that site is coprime to every other selected site. -/
theorem span_image_eq_site_of_le_jacobson {B : Type*} [CommRing B] [Algebra R B]
    [Module B W] [IsScalarTower R B W] (h : GluesModifications I s L M N)
    (f : V →ₗ[R] W) {i : ι} (hi : i ∈ s)
    (hc : ∀ j ∈ s, j ≠ i → IsCoprime (I i) (I j))
    (hI : (I i).map (algebraMap R B) ≤ Ring.jacobson B) :
    span B (f '' N) = span B (f '' M i) := by
  refine h.span_image_eq_site f i hi fun j hj hji ↦ ?_
  have hmap := (hc j hj hji).map (Ideal.mapHom (algebraMap R B))
  exact Ideal.jacobson_eq_top_iff.mp (eq_top_mono
    (sup_le (hI.trans Ideal.ringJacobson_le_jacobson) Ideal.le_jacobson) hmap.sup_eq)

section Order

variable {L' : Submodule R V} {M' : ι → Submodule R V}

/-- Simultaneous modification is compatible with sum of submodules, including
when both reference submodules vary. -/
theorem sup (h : GluesModifications I s L M N) (h' : GluesModifications I s L' M' P) :
    GluesModifications I s (L ⊔ L') (M ⊔ M') (N ⊔ P) :=
  ⟨h.total.sup_sup h'.total, fun i hi ↦ (h.site i hi).sup_sup (h'.site i hi)⟩

/-- Global inclusion follows from inclusion at every specified site together
with inclusion between the two reference submodules. -/
theorem le (h : GluesModifications I s L M N) (h' : GluesModifications I s L' M' P)
    (hc : Set.Pairwise (↑s : Set ι) (fun i j ↦ IsCoprime (I i) (I j)))
    (hL : L ≤ L') (hM : ∀ i ∈ s, M i ≤ M' i) : N ≤ P := by
  have he := h.sup h'
  rw [sup_eq_right.mpr hL] at he
  have hs : GluesModifications I s L' M' (N ⊔ P) := by
    refine ⟨he.total, fun i hi ↦ ?_⟩
    simpa only [Pi.sup_apply, sup_eq_right.mpr (hM i hi)] using he.site i hi
  exact sup_eq_right.mp (hs.unique h' hc)

end Order

end GluesModifications

section Decomposition

variable [Fintype ι] (I : ι → Ideal R) (L : Submodule R V)
    (hc : Pairwise fun i j ↦ IsCoprime (I i) (I j))

private theorem modification_mul_erase {I : ι → Ideal R}
    (h : IsModificationAlong (∏ i, I i) L N) (i : ι) :
    IsModificationAlong (I i * ∏ j ∈ univ.erase i, I j) L N := by
  rwa [univ.mul_prod_erase _ (mem_univ i)]

/-- The order on modifications along a product of pairwise coprime ideals
is the product of the orders at the individual sites. This works over any
commutative semiring and on an arbitrary ambient module. -/
noncomputable def modificationFamilyEquiv (hc : Pairwise fun i j ↦ IsCoprime (I i) (I j)) :
    {N : Submodule R V // IsModificationAlong (∏ i, I i) L N} ≃o
      (∀ i, {U : Submodule R V // IsModificationAlong (I i) L U}) := by
  have hc' : Set.Pairwise (↑(univ : Finset ι) : Set ι)
      (fun i j ↦ IsCoprime (I i) (I j)) := fun _ _ _ _ he ↦ hc he
  have hprod := hc'.isCoprime_prod_erase
  let split (N : {N : Submodule R V // IsModificationAlong (∏ i, I i) L N}) (i : ι) :
      {U : Submodule R V // IsModificationAlong (I i) L U} :=
    ⟨glue (I i) (∏ j ∈ univ.erase i, I j) L N, by
      have h := modification_mul_erase L N.property i
      exact h.glue_left (hprod i (mem_univ i))⟩
  have hs (N : {N : Submodule R V // IsModificationAlong (∏ i, I i) L N}) :
      GluesModifications I univ L (fun i ↦ (split N i).val) N := by
    refine ⟨N.property, fun i hi ↦ ?_⟩
    have h := modification_mul_erase L N.property i
    exact (h.glue_right (hprod i hi)).symm
  have hex (U : ∀ i, {U : Submodule R V // IsModificationAlong (I i) L U}) :=
    existsUnique_gluesModifications hc' (M := fun j ↦ (U j).val) (fun i _ ↦ (U i).property)
  refine
    { toFun := split
      invFun := fun U ↦ ⟨(hex U).choose, (hex U).choose_spec.1.total⟩
      left_inv := ?_
      right_inv := ?_
      map_rel_iff' := ?_ }
  · intro N
    exact Subtype.ext ((hex (split N)).choose_spec.1.unique (hs N) hc')
  · intro U
    funext i
    exact Subtype.ext ((hex U).choose_spec.1.recover i (mem_univ i)
      (hprod i (mem_univ i)) (U i).property)
  · intro N P
    exact ⟨fun h ↦ (hs N).le (hs P) hc' le_rfl (fun i _ ↦ h i),
      fun h _ ↦ glue_mono le_rfl h⟩

/-- The local component of the order isomorphism is gluing against the reference
at all complementary sites. -/
@[simp] theorem modificationFamilyEquiv_apply (N : {N : Submodule R V //
    IsModificationAlong (∏ i, I i) L N}) (i : ι) :
    (modificationFamilyEquiv I L hc N i).val =
      glue (I i) (∏ j ∈ univ.erase i, I j) L N := by rfl

/-- The inverse order isomorphism is the unique simultaneous modification. -/
theorem gluesModifications_modificationFamilyEquiv_symm
    (U : ∀ i, {U : Submodule R V // IsModificationAlong (I i) L U}) :
    GluesModifications I univ L (fun i ↦ (U i).val)
      ((modificationFamilyEquiv I L hc).symm U).val := by
  exact (existsUnique_gluesModifications (hc.set_pairwise ↑(univ : Finset ι))
    (M := fun j ↦ (U j).val) (fun i _ ↦ (U i).property)).choose_spec.1

end Decomposition

end Submodule
