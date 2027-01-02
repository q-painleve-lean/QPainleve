/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Iso
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.BaseChange
import QPainleve.AlgebraicGeometry.Sites.Fpqc
import QPainleve.AlgebraicGeometry.Modules.Subobject.Sup
import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Descent

/-! # The local diagonal index on arbitrary schemes

A nonempty affine test scheme has a single bound. Different tests may use
unrelated bounds. The index is local for fpqc covering sieves even if
the given arrows do not themselves preserve monomorphisms.
-/

public section

open CategoryTheory CategoryTheory.Subobject
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {Y T : Scheme.{u}} {M : Y.Modules} {I : Type*} [Fintype I]

/-- Every nonempty affine test admits a common bound for the index condition. -/
def HasLocalDiagonalIndex (P : I → ℤ → Subobject M) (d : I → ℕ) (e : ℤ) : Prop :=
  ∀ ⦃S : Scheme.{u}⦄ [IsAffine S] [Nonempty S] (f : S ⟶ Y),
    HasDiagonalIndex (fun i n ↦ pulled f (P i n)) d e

variable {P : I → ℤ → Subobject M} {d : I → ℕ} {e : ℤ}

theorem hasLocalDiagonalIndex_iff :
    HasLocalDiagonalIndex P d e ↔ ∀ ⦃S : Scheme.{u}⦄ [IsAffine S] [Nonempty S] (f : S ⟶ Y),
      HasDiagonalIndex (fun i n ↦ pulled f (P i n)) d e := by rfl

/-- The local index is stable under every base change by construction. -/
theorem HasLocalDiagonalIndex.baseChange (h : HasLocalDiagonalIndex P d e) (g : T ⟶ Y) :
    HasLocalDiagonalIndex (fun i n ↦ pulled g (P i n)) d e :=
  fun _ _ _ f ↦ (hasDiagonalIndex_pulled_comp f g).mpr (h (f ≫ g))

/-- The local index is invariant under isomorphism of filtered sheaves. -/
theorem hasLocalDiagonalIndex_iff_of_iso {N : Y.Modules} (a : M ≅ N)
    {Q : I → ℤ → Subobject N} (h : ∀ i n, mapIsoToOrderIso a (P i n) = Q i n) :
    HasLocalDiagonalIndex P d e ↔ HasLocalDiagonalIndex Q d e := by
  simp only [hasLocalDiagonalIndex_iff]
  refine forall_congr' fun S ↦ forall_congr' fun _ ↦
    forall_congr' fun _ ↦ forall_congr' fun f ↦ ?_
  exact hasDiagonalIndex_iff_of_iso ((pullback f).mapIso a) fun i n ↦ by
    rw [← pulled_mapIso, h]

@[simp] theorem hasLocalDiagonalIndex_pulled_id :
    HasLocalDiagonalIndex (fun i n ↦ pulled (𝟙 Y) (P i n)) d e ↔ HasLocalDiagonalIndex P d e :=
  hasLocalDiagonalIndex_iff_of_iso ((pullbackId Y).app M) fun i n ↦ pulled_id (P i n)

@[simp] theorem hasLocalDiagonalIndex_pulled_comp {S : Scheme.{u}} (g : S ⟶ T) (f : T ⟶ Y) :
    HasLocalDiagonalIndex (fun i n ↦ pulled g (pulled f (P i n))) d e ↔
      HasLocalDiagonalIndex (fun i n ↦ pulled (g ≫ f) (P i n)) d e :=
  hasLocalDiagonalIndex_iff_of_iso ((pullbackComp g f).app M) fun i n ↦ pulled_comp g f (P i n)

/-- An empty scheme has no nonempty affine tests. -/
@[simp] theorem hasLocalDiagonalIndex_of_isEmpty [IsEmpty Y] : HasLocalDiagonalIndex P d e :=
  fun _ _ h f ↦ isEmptyElim (f h.some)

/-- One epic witness with flat principal parts suffices for every affine test. -/
theorem hasLocalDiagonalIndex_of_isFlatOver {n r : ℕ}
    (hr : HasDiagonalRank (fun i ↦ P i (-(n : ℤ))) r)
    (hnr : (r : ℤ) = e + n * ∑ i, (d i : ℤ))
    (hf : ∀ i, IsFlatOver (cokernel (P i (-(n : ℤ))).arrow) (𝟙 Y)) :
    HasLocalDiagonalIndex P d e :=
  fun _ _ _ f ↦ hasDiagonalIndex_baseChange_of_isFlatOver hr hnr hf f

variable (ha : ∀ i, Antitone (P i)) (he : ∀ i, ⨆ n, P i n = ⊤)

include ha he in
/-- A common index bound suffices for the local condition when the grades
below zero are flat. -/
theorem HasDiagonalIndex.local (hf : ∀ i n, n < 0 → IsFlatOver
    (cokernel (ofLE _ _ (ha i (Int.le_add_one (le_refl n))))) (𝟙 Y))
    (h : HasDiagonalIndex P d e) : HasLocalDiagonalIndex P d e :=
  fun _ _ _ f ↦ h.baseChange ha he hf f

variable (hg : ∀ i n, n < 0 → isVectorBundleOfRank Y (d i)
      (cokernel (ofLE _ _ (ha i (Int.le_add_one (le_refl n))))))

include ha hg in
/-- For uniqueness, the second index only needs to work on flat affine tests. -/
theorem HasLocalDiagonalIndex.eq_of_forall_flat [Nonempty Y] {e' : ℤ}
    (h : HasLocalDiagonalIndex P d e)
    (h' : ∀ ⦃S : Scheme.{u}⦄ [IsAffine S] [Nonempty S] (f : S ⟶ Y) [Flat f],
      HasDiagonalIndex (fun i n ↦ pulled f (P i n)) d e') : e = e' := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  let j := Y.affineCover.idx y
  let f := Y.affineCover.f j
  obtain ⟨x, -⟩ := Y.affineCover.covers y
  have : Nonempty (Y.affineCover.X j) := ⟨x⟩
  exact (hasLocalDiagonalIndex_iff.mp h f).unique
    (fun i ↦ (pulled_mono f).comp_antitone (ha i))
    (fun i n hn ↦ isVectorBundleOfRank_pulledCokernel f (ha i (Int.le_add_one (le_refl n)))
      (by infer_instance) (hg i n hn))
    (h' f)

include ha hg in
/-- On a nonempty scheme one nonempty affine test determines the index. -/
theorem HasLocalDiagonalIndex.unique [Nonempty Y] {e' : ℤ}
    (h : HasLocalDiagonalIndex P d e) (h' : HasLocalDiagonalIndex P d e') : e = e' :=
  h.eq_of_forall_flat ha hg fun _ _ _ f _ ↦ hasLocalDiagonalIndex_iff.mp h' f

include ha hg

/-- On a nonempty quasi-compact scheme the local condition supplies
a single global bound. -/
theorem HasLocalDiagonalIndex.global [CompactSpace Y] [Nonempty Y]
    (h : HasLocalDiagonalIndex P d e) : HasDiagonalIndex P d e := by
  let 𝒰 := Y.affineCover.finiteSubcover
  obtain ⟨y⟩ := ‹Nonempty Y›
  obtain ⟨x, -⟩ := 𝒰.covers y
  have : Nonempty (𝒰.X (𝒰.idx y)) := ⟨x⟩
  obtain ⟨a, s, -, hs⟩ := hasDiagonalIndex_iff.mp (h (𝒰.f (𝒰.idx y)))
  obtain ⟨n, r, hr, hnr⟩ := exists_common_diagonal_rank ha hg 𝒰.f
    (e := e) ⟨a, hs ▸ Int.natCast_nonneg s⟩ (fun j _ ↦ h (𝒰.f j))
  exact hasDiagonalIndex_iff.mpr
    ⟨n, r, (hasDiagonalRank_iff_forall_openCover 𝒰).mpr hr, hnr⟩

variable [M.IsQuasicoherent]

include he

/-- Detection on a covering sieve. The input need only give global bounds
on the nonempty affine arrows of the sieve. -/
theorem hasLocalDiagonalIndex_iff_of_mem_fpqcTopology {R : Sieve Y}
    (hR : R ∈ Scheme.fpqcTopology Y) :
    HasLocalDiagonalIndex P d e ↔ ∀ ⦃S : Scheme.{u}⦄ [IsAffine S] [Nonempty S] (f : S ⟶ Y),
      R f → HasDiagonalIndex (fun i n ↦ pulled f (P i n)) d e := by
  refine ⟨fun h _ _ _ f _ ↦ h f, fun h S _ _ f ↦ ?_⟩
  obtain ⟨J, Z, p, hJ, hZ, hp, hc, hr⟩ :=
    Scheme.exists_affine_refinement_of_mem_fpqcTopology
      (Scheme.fpqcTopology.pullback_stable f hR)
  refine hasDiagonalIndex_of_forall_pulled_nonempty
    (fun i ↦ (pulled_mono f).comp_antitone (ha i))
    (fun i n hn ↦
      grade_rank_pulled_of_grade_rank (r := fun _ ↦ d i) (ha i) (he i) f n
        (fun j hj ↦ hg i j (by omega)))
    p hc fun j hj ↦ ?_
  exact (hasDiagonalIndex_pulled_comp (p j) f).mpr (h _ (hr j))

/-- The local index can be tested on any family generating an fpqc
covering sieve, with no compactness or flatness condition on its members. -/
theorem hasLocalDiagonalIndex_iff_forall_pulled {J : Type*} {Z : J → Scheme.{u}}
    (p : ∀ j, Z j ⟶ Y) (hp : Sieve.ofArrows Z p ∈ Scheme.fpqcTopology Y) :
    HasLocalDiagonalIndex P d e ↔ ∀ j, HasLocalDiagonalIndex
      (fun i n ↦ pulled (p j) (P i n)) d e := by
  refine ⟨fun h j ↦ h.baseChange (p j), fun h ↦ ?_⟩
  refine (hasLocalDiagonalIndex_iff_of_mem_fpqcTopology ha he hg hp).mpr ?_
  intro S _ _ f hf
  obtain ⟨j, g, rfl⟩ := Sieve.ofArrows.exists hf
  exact (hasDiagonalIndex_pulled_comp g (p j)).mp (h j g)

/-- Local witnesses on a quasi-compact covering family suffice. Different
members may use different bounds, and the family can be infinite. -/
theorem hasLocalDiagonalIndex_iff_forall_of_compactSpace {J : Type*} {Z : J → Scheme.{u}}
    [∀ j, CompactSpace (Z j)] (p : ∀ j, Z j ⟶ Y)
    (hp : Sieve.ofArrows Z p ∈ Scheme.fpqcTopology Y) :
    HasLocalDiagonalIndex P d e ↔ ∀ j, Nonempty (Z j) →
      HasDiagonalIndex (fun i n ↦ pulled (p j) (P i n)) d e := by
  rw [hasLocalDiagonalIndex_iff_forall_pulled ha he hg p hp]
  refine forall_congr' fun j ↦ ?_
  have ha' := fun i ↦ (pulled_mono (p j)).comp_antitone (ha i)
  have hg' := fun i n (hn : n < 0) ↦
    grade_rank_pulled_of_grade_rank (r := fun _ ↦ d i) (ha i) (he i) (p j) n
      (fun k hk ↦ hg i k (by omega))
  refine ⟨fun h _ ↦ h.global ha' hg', fun h ↦ ?_⟩
  cases isEmpty_or_nonempty (Z j) with
  | inl h₀ => exact hasLocalDiagonalIndex_of_isEmpty
  | inr h₁ =>
    exact (h h₁).local ha' (fun i ↦ by rw [← pulled_iSup, he, pulled_top]) fun i n hn ↦
      isFlatOver_of_isFiniteLocallyFree (𝟙 (Z j)) (isVectorBundleOfRank_iff.mp (hg' i n hn)).choose

end AlgebraicGeometry.Scheme.Modules.Filtration
