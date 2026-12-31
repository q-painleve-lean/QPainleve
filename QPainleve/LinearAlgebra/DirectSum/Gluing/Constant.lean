/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.DirectSum.Gluing.Edge
public import QPainleve.LinearAlgebra.DirectSum.Gluing.Injective
import TauCeti.LinearAlgebra.Projection

/-!
# Gluing copies of one module along a discrete chain

When all vertex modules are equal and both maps from each edge agree,
summing the representatives has a section at any chosen vertex. Its kernel
is the external direct sum of the missing edge classes. No finite support
bound on the family of nontrivial edge quotients is required.
-/

public noncomputable section

open scoped DirectSum
open LinearMap Order
open _root_.DirectSum

namespace QPainleve.DirectSum

variable {ι R : Type*} [Ring R] (M : Type*) [AddCommGroup M] [Module R M]
    [LinearOrder ι] [SuccOrder ι] [IsSuccArchimedean ι]

local notation "H" => (fun _ : ι ↦ M)
local notation "I" => (fun _ : ι ↦ (LinearMap.id : M →ₗ[R] M))
variable {J : ι → Type*} [∀ i, AddCommGroup (J i)] [∀ i, Module R (J i)]
    (f : ∀ i, J i →ₗ[R] M)

omit [IsSuccArchimedean ι] in
/-- Only the loop at a possible maximum can contribute a cycle for the
identity legs. It lifts when the edge at that vertex is onto. -/
theorem ker_gluingBoundary_id_le_range_lmap
    (hmax : ∀ i, IsMax i → Function.Surjective (f i)) :
    ker (gluingBoundary H _root_.id succ I I) ≤ range (lmap f) := by
  intro z hz
  rw [range_lmap, Submodule.mem_comap, Submodule.mem_pi]
  intro i _
  by_cases hi : IsMax i
  · exact hmax i hi (z i)
  have he : z i = 0 := apply_eq_zero_of_gluingBoundary_eq_zero_of_source_lt
    H _root_.id succ I I (i := succ i)
    (fun j hj ↦ lt_succ_of_not_isMax ((le_succ j).trans_lt hj).not_isMax)
    Function.injective_id.injOn (fun _ _ ↦ Function.injective_id) (z := z)
    (fun a _ ↦ by rw [mem_ker.mp hz]; rfl) (e := i) (lt_succ_of_not_isMax hi)
  change z i ∈ LinearMap.range (f i)
  rw [he]
  exact Submodule.zero_mem _

namespace Gluing

local notation "W" => Gluing H _root_.id succ I I
local notation "v" => vertex H _root_.id succ I I

/-- With both legs the identity, the copy of the vertex module in the
gluing is independent of the vertex. -/
theorem vertex_id_eq (a b : ι) (x : M) : v a x = v b x := by
  refine (Succ.rec_linear (p := fun i ↦ v a x = v i x) ?_ a b).mp rfl
  intro i
  have he : v i x = v (succ i) x := vertex_left_eq_vertex_right H _root_.id succ I I i x
  rw [he]

/-- Summing all the representatives identifies the gluing along identity
maps with the common module. The inverse can use any single vertex. -/
def sumEquiv (a : ι) : W ≃ₗ[R] M :=
  LinearEquiv.ofLinearMap (lift H _root_.id succ I I I (fun _ _ ↦ rfl)) (v a)
    (LinearMap.ext fun x ↦ lift_vertex H _root_.id succ I I I _ a x)
    (by
      apply hom_ext
      intro i x
      rw [comp_apply, lift_vertex, LinearMap.id_apply, LinearMap.id_apply]
      exact vertex_id_eq M a i x)

@[simp] theorem sumEquiv_vertex (a i : ι) (x : M) : sumEquiv M a (v i x) = x :=
  lift_vertex H _root_.id succ I I I (fun _ _ ↦ rfl) i x

@[simp] theorem sumEquiv_symm_apply (a : ι) (x : M) : (sumEquiv M a).symm x = v a x := by
  rfl

local notation "π" => edgeFactor H _root_.id succ I I f
local notation "Q" => (fun i ↦ M ⧸ LinearMap.range (f i))
local notation "u" => vertex H _root_.id succ f f
local notation "G" => Gluing H _root_.id succ f f

omit [IsSuccArchimedean ι] in
/-- Sum the representatives to the left of the cut at `i` and take the
residue at that edge. The definition also works on finite chains. -/
def prefixResidue (i : ι) : G →ₗ[R] Q i :=
  lift H _root_.id succ f f (fun j ↦ if j ≤ i then (f i).range.mkQ else 0) (by
    intro j x
    change (if j ≤ i then (f i).range.mkQ else 0) (f j x) = _
    by_cases h : j = i
    · subst j
      have hz : (f i).range.mkQ (f i x) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr
        (mem_range_self _ _)
      split_ifs <;> simp only [hz, LinearMap.zero_apply]
    have he : succ j ≤ i ↔ j ≤ i :=
      ⟨le_trans (le_succ j), fun hji ↦ succ_le_of_lt (lt_of_le_of_ne hji h)⟩
    simp only [he])

omit [IsSuccArchimedean ι] in
@[simp] theorem prefixResidue_vertex (i j : ι) (x : M) :
    prefixResidue M f i (u j x) = if j ≤ i then (f i).range.mkQ x else 0 := by
  rw [prefixResidue, lift_vertex, DFunLike.ite_apply, LinearMap.zero_apply]

variable (hmax : ∀ i, IsMax i → Function.Surjective (f i))

local notation "hδ" => ker_gluingBoundary_id_le_range_lmap M f hmax
local notation "c" => cokerEquivKerEdgeFactor H _root_.id succ I I f (hδ)

/-- A chain of copies of a module glued along matching maps splits as the
common module and the direct sum of the edge cokernels. The section uses
the vertex `a`. At a maximum the edge is a loop and its cokernel must vanish. -/
def equivProdCoker (a : ι) : G ≃ₗ[R] M × (⨁ i, Q i) :=
  (equivProdKerOfRightInverse (π) ((u a).comp (sumEquiv M a).toLinearMap) (by
    intro z
    rw [comp_apply, LinearEquiv.coe_toLinearMap]
    change π (vertex H _root_.id succ (fun i ↦ LinearMap.id.comp (f i))
      (fun i ↦ LinearMap.id.comp (f i)) a _) = _
    rw [edgeFactor_vertex, ← sumEquiv_symm_apply, LinearEquiv.symm_apply_apply])).trans
    (LinearEquiv.prodCongr (sumEquiv M a) (c).symm)

local notation "E" => equivProdCoker M f hmax

@[simp] theorem equivProdCoker_symm_apply (a : ι) (z : M × (⨁ i, Q i)) :
    (E a).symm z = u a z.1 + ((c) z.2).val := by
  simp [equivProdCoker, equivProdKerOfRightInverse_symm_apply]

@[simp] theorem equivProdCoker_vertex (a : ι) (x : M) :
    E a (u a x) = (x, 0) := by
  apply (E a).eq_symm_apply.mp
  simp

/-- Each adjacent difference is supported on just its own edge. -/
theorem equivProdCoker_vertex_sub (a i : ι) (x : M) :
    E a (u i x - u (succ i) x) = (0, lof R ι Q i (Submodule.Quotient.mk x)) := by
  apply (E a).eq_symm_apply.mp
  rw [equivProdCoker_symm_apply, map_zero, zero_add]
  exact (coe_cokerEquivKerEdgeFactor_lof_mk H _root_.id succ I I f
    (hδ) i x).symm

/-- Changing the chosen vertex has no effect on the first coordinate. -/
@[simp] theorem fst_equivProdCoker (a : ι) (z : G) :
    (E a z).1 = lift H _root_.id succ f f I (fun _ _ ↦ rfl) z := by
  have he : (LinearMap.fst R M _).comp (E a).toLinearMap =
      lift H _root_.id succ f f I (fun _ _ ↦ rfl) := by
    apply hom_ext
    intro i x
    rw [comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.fst_apply, equivProdCoker,
      LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, equivProdKerOfRightInverse_apply_fst]
    change sumEquiv M a (π (vertex H _root_.id succ (fun i ↦ LinearMap.id.comp (f i))
      (fun i ↦ LinearMap.id.comp (f i)) i x)) = _
    rw [edgeFactor_vertex, sumEquiv_vertex, lift_vertex, LinearMap.id_apply]
  exact DFunLike.congr_fun he z

/-- Relative to a fixed vertex, only the edges between the two vertices
occur. Passing an edge in the opposite direction reverses the sign. -/
@[simp] theorem equivProdCoker_vertex_apply (a b i : ι) (x : M) :
    (E a (u b x)).2 i = (if b ≤ i then (f i).range.mkQ x else 0) -
      (if a ≤ i then (f i).range.mkQ x else 0) := by
  by_cases hi : IsMax i
  · have : Subsingleton (Q i) :=
      Submodule.Quotient.subsingleton_iff.mpr (range_eq_top.mpr (hmax i hi))
    exact Subsingleton.elim _ _
  let y (j : ι) := (E a (u j x)).2 i
  let z (j : ι) := if j ≤ i then (f i).range.mkQ x else 0
  have he : (fun j ↦ y j - z j) ∘ succ = fun j ↦ y j - z j := by
    funext j
    change y (succ j) - z (succ j) = y j - z j
    symm
    rw [sub_eq_sub_iff_sub_eq_sub]
    have hl := congrArg (fun w : M × (⨁ i, Q i) ↦ w.2 i) (equivProdCoker_vertex_sub M f hmax a j x)
    rw [map_sub] at hl
    change y j - y (succ j) = lof R ι Q j (Submodule.Quotient.mk x) i at hl
    rw [hl]
    by_cases hij : i = j
    · subst j
      simp [z, not_le.mpr (lt_succ_of_not_isMax hi)]
    · rw [show (lof R ι Q j (Submodule.Quotient.mk x)) i = 0 from
        of_eq_of_ne _ _ _ hij]
      simp [z, Order.succ_le_iff_of_not_isMax' hi, lt_iff_le_and_ne, Ne.symm hij]
  have h : y b - z b = y a - z a :=
    (Succ.rec_linear (p := fun i ↦ y b - z b = y i - z i) (fun i ↦ by
      rw [show y (succ i) - z (succ i) = y i - z i from congrFun he i]) b a).mp rfl
  have hy : y a = 0 := by simp [y]
  rw [sub_eq_sub_iff_sub_eq_sub, hy, sub_zero] at h
  exact h

/-- Two representatives agree if and only if their values agree and that
value belongs to the image of every edge between their vertices. -/
theorem vertex_eq_vertex_iff_forall_mem_range {a b : ι} (hab : a ≤ b) (x y : M) :
    u a x = u b y ↔ x = y ∧ ∀ i ∈ Set.Ico a b, x ∈ range (f i) := by
  constructor
  · intro h
    have he := congrArg (lift H _root_.id succ f f I (fun _ _ ↦ rfl)) h
    rw [lift_vertex, lift_vertex, LinearMap.id_apply, LinearMap.id_apply] at he
    refine ⟨he, fun i hi ↦ ?_⟩
    have hc := congrArg (prefixResidue M f i) h
    rw [prefixResidue_vertex, prefixResidue_vertex, ite_eq_left hi.1,
      ite_eq_right (not_le.mpr hi.2), Submodule.mkQ_apply] at hc
    exact (Submodule.Quotient.mk_eq_zero _).mp hc
  · rintro ⟨rfl, hx⟩
    revert hx
    refine Succ.rec (fun _ ↦ rfl) ?_ hab
    intro i hai ih h
    by_cases hi : IsMax i
    · rw [succ_eq_iff_isMax.mpr hi] at h ⊢
      exact ih h
    obtain ⟨z, hz⟩ := h i ⟨hai, lt_succ_of_not_isMax hi⟩
    refine (ih (fun j hj ↦ h j ⟨hj.1, hj.2.trans_le (le_succ i)⟩)).trans ?_
    rw [← hz]
    exact vertex_left_eq_vertex_right H _root_.id succ f f i z

end Gluing

end QPainleve.DirectSum
