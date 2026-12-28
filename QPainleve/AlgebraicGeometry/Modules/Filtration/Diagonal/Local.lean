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
import QPainleve.AlgebraicGeometry.VectorBundle.Zero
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

variable (ha : ∀ i, Antitone (P i)) (he : ∀ i, ⨆ n, P i n = ⊤)
    (hg : ∀ i n, isVectorBundleOfRank Y (d i)
      (cokernel (ofLE _ _ (ha i (Int.le_add_one (le_refl n))))))

include ha he hg in
/-- For exhaustive filtrations by bundle grades, one common index
bound suffices for the local condition. -/
theorem HasDiagonalIndex.local (h : HasDiagonalIndex P d e) : HasLocalDiagonalIndex P d e :=
  fun _ _ _ f ↦ h.baseChange ha he hg f

/-- On the empty scheme every cut has every rank. The numerical
constraint on a global witness is the only remaining condition. -/
theorem hasDiagonalIndex_iff_of_isEmpty [IsEmpty Y] :
    HasDiagonalIndex P d e ↔ ∃ n : ℕ, 0 ≤ e + n * ∑ i, (d i : ℤ) := by
  rw [hasDiagonalIndex_iff]
  refine exists_congr fun n ↦ ⟨fun ⟨r, _, hr⟩ ↦ hr ▸ Int.natCast_nonneg r, fun hn ↦ ?_⟩
  refine ⟨_, ?_, Int.toNat_of_nonneg hn⟩
  refine ⟨(isZero_of_isEmpty _).epi _, ?_⟩
  exact isVectorBundleOfRank_of_isEmpty

variable [M.IsQuasicoherent]

include ha hg

/-- On a nonempty scheme, a finite flat fpqc family only needs to
provide index witnesses on its nonempty members. -/
theorem hasDiagonalIndex_of_forall_pulled_nonempty [Nonempty Y] {J : Type*} [Finite J]
    {S : J → Scheme.{u}} (p : ∀ j, S j ⟶ Y) [∀ j, Flat (p j)]
    (hp : Sieve.ofArrows S p ∈ Scheme.fpqcTopology Y)
    (h : ∀ j, Nonempty (S j) → HasDiagonalIndex (fun i n ↦ pulled (p j) (P i n)) d e) :
    HasDiagonalIndex P d e := by
  obtain ⟨x⟩ := ‹Nonempty Y›
  obtain ⟨j, y, -⟩ := TauCeti.AlgebraicGeometry.Scheme.jointlySurjective_of_mem_fpqcTopology hp x
  obtain ⟨n, r, -, hr⟩ := hasDiagonalIndex_iff.mp (h j ⟨y⟩)
  have hn : ∃ n : ℕ, 0 ≤ e + n * ∑ i, (d i : ℤ) := ⟨n, hr ▸ Int.natCast_nonneg r⟩
  refine hasDiagonalIndex_of_forall_pulled ha hg p hp hn fun k ↦ ?_
  cases isEmpty_or_nonempty (S k) with
  | inl h₀ => exact hasDiagonalIndex_iff_of_isEmpty.mpr hn
  | inr h₁ => exact h k h₁

/-- On a nonempty quasi-compact scheme the local condition supplies
a single global bound. -/
theorem HasLocalDiagonalIndex.global [CompactSpace Y] [Nonempty Y]
    (h : HasLocalDiagonalIndex P d e) : HasDiagonalIndex P d e := by
  let 𝒰 := Y.affineCover.finiteSubcover
  exact hasDiagonalIndex_of_forall_pulled_nonempty ha hg 𝒰.f
    (Scheme.zariskiTopology_le_fpqcTopology _ 𝒰.mem_grothendieckTopology)
    fun j _ ↦ h (𝒰.f j)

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
    (fun i ↦ grade_rank_pulled (r := fun _ ↦ d i) (ha i) (he i) (hg i) f)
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
  have hg' := fun i ↦ grade_rank_pulled (r := fun _ ↦ d i) (ha i) (he i) (hg i) (p j)
  refine ⟨fun h _ ↦ h.global ha' hg', fun h ↦ ?_⟩
  cases isEmpty_or_nonempty (Z j) with
  | inl h₀ =>
    intro S _ hs f
    exact isEmptyElim (f hs.some)
  | inr h₁ =>
    exact (h h₁).local ha' (fun i ↦ by rw [← pulled_iSup, he, pulled_top]) hg'

end AlgebraicGeometry.Scheme.Modules.Filtration
