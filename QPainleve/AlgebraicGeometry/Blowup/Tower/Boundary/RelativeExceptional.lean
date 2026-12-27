/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Boundary
public import QPainleve.AlgebraicGeometry.Blowup.Tower.Picard
public import TauCeti.AlgebraicGeometry.Blowup.Section.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus

import QPainleve.AlgebraicGeometry.Blowup.Exceptional.Class
import QPainleve.AlgebraicGeometry.Blowup.Tower.Boundary.Pullback
import QPainleve.AlgebraicGeometry.Blowup.Tower.Boundary.Split
import QPainleve.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import QPainleve.AlgebraicGeometry.IdealSheaf.BaseChange
import QPainleve.AlgebraicGeometry.IdealSheaf.ClosedImmersion
import QPainleve.AlgebraicGeometry.Morphisms.IsoLocus
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap

/-!
# Exceptional divisors of isolated boundary centers in families

If one center is disjoint from all others, the ordered blowup factors through
the blowup of this center by a morphism which is an isomorphism near the entire
exceptional divisor. Other centers may meet each other. In a smooth family of
surfaces the exceptional divisor of an isolated section is consequently a
relative effective Cartier divisor, Zariski locally a projective line over
the base. Sections are assumed closed since smoothness does not imply separatedness.
This gives the relative exceptional curves in ToricQConnection §1.3.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

variable {D S X : Scheme.{u}}

namespace TauCeti.AlgebraicGeometry.BlowupTower

open QPainleve

variable {i : D ⟶ X} [IsClosedImmersion i] {n : ℕ}
    (J : Fin n → {K : D.IdealSheafData // K.IsEffectiveCartier})

/-- An isolated boundary center may be blown up separately. The comparison
is an isomorphism near its exceptional divisor, even if other centers collide.
The total exceptional class with this label comes from the one-step blowup. -/
theorem exists_factor_alongBoundary_of_disjoint (k : Fin n)
    (hd : ∀ l, l ≠ k → Disjoint ((J l).val.support : Set D) ((J k).val.support : Set D)) :
    let I := (J k).val.map i
    ∃ q : (alongBoundary i J).1 ⟶ I.blowup,
      q ≫ I.blowupToBase = (alongBoundary i J).2.toTower.toBase ∧
      ((I.comap I.blowupToBase).support : Set I.blowup) ⊆ q.isoLocus ∧
      LineBundleClass.pullback q I.blowupExceptionalClass =
        (alongBoundary i J).2.toTower.exceptionalClass k := by
  cases n with
  | zero => exact Fin.elim0 k
  | succ n =>
    intro I
    let j := I.blowupLift i (by simpa [I] using (J k).property)
    have hj : j ≫ I.blowupToBase = i := I.blowupLift_blowupToBase _ _
    have : IsClosedImmersion (j ≫ I.blowupToBase) := by rw [hj]; infer_instance
    have := IsClosedImmersion.of_comp j I.blowupToBase
    obtain ⟨e, he, -, hpic⟩ := exists_iso_alongBoundary_split_at (i := i) J k
      (fun l hl ↦ hd l hl.ne) (I := I) rfl j hj
    refine ⟨e.hom ≫ (alongBoundary j (J ∘ k.succAbove)).2.toTower.toBase,
      by rw [Category.assoc]; exact he, ?_, ?_⟩
    swap
    · have hzero : (Pi.single k (1 : ℤ)) ∘ k.succAbove = 0 := by
        ext l
        simp [Fin.succAbove_ne]
      have hp := hpic 0 (Pi.single k 1)
      rw [hzero, picardHom_apply_zero_right, toMul_ofMul, picardHom_apply_single,
        toMul_ofMul, LineBundleClass.pullback_comp] at hp
      simpa only [picardHom_snoc_toMul, picardHom_nil, toMul_zero,
        LineBundleClass.pullback_one, one_mul, zpow_one, Pi.single_eq_same] using hp
    rw [Scheme.Hom.isoLocus_comp_of_isIso]
    intro x hx
    apply mem_isoLocus_toBase_alongBoundary
    rintro a ⟨z, hz, rfl⟩
    rw [SetLike.mem_coe, support_comap] at hx
    have hx' : I.blowupToBase (j z) ∈ (I.support : Set X) := hx
    change I.blowupToBase (j z) ∈ ((J k).val.map i).support at hx'
    rw [← Scheme.Hom.comp_apply, hj, ← SetLike.mem_coe, support_map_of_isClosedImmersion] at hx'
    obtain ⟨w, hw, hwz⟩ := hx'
    obtain rfl := i.isClosedEmbedding.injective hwz
    exact Set.disjoint_left.mp (hd _ (Fin.succAbove_ne k a)) hz hw

/-- The scheme-theoretic inverse image of an isolated boundary center is an
effective Cartier divisor representing the marked exceptional class. -/
theorem exists_isEffectiveCartier_comap_alongBoundary_of_disjoint (k : Fin n)
    (hd : ∀ l, l ≠ k → Disjoint ((J l).val.support : Set D) ((J k).val.support : Set D)) :
    let T := (alongBoundary i J).2.toTower
    ∃ h : (((J k).val.map i).comap T.toBase).IsEffectiveCartier,
      (LineBundleClass.mk h.toInvertibleSheaf)⁻¹ = T.exceptionalClass k := by
  obtain ⟨q, hq, hl, hp⟩ := exists_factor_alongBoundary_of_disjoint (i := i) J k hd
  let I := (J k).val.map i
  have hc := I.isEffectiveCartier_comap_blowupToBase.comap_of_support_subset_isoLocus q hl
  rw [← comap_comp, hq] at hc
  exact ⟨hc, (I.pullback_blowupExceptionalClass_of_comap_eq q hc
    (by rw [← comap_comp, hq])).symm.trans hp⟩

/-- The inverse image of an isolated section in a smooth family is relative
effective Cartier. The base need not be reduced. -/
theorem isRelativeEffectiveCartier_comap_alongBoundary_of_disjoint
    {f : X ⟶ S} [Smooth f] (k : Fin n)
    (hd : ∀ l, l ≠ k → Disjoint ((J l).val.support : Set D) ((J k).val.support : Set D))
    {s : S ⟶ D} [IsClosedImmersion s] (hs : s ≫ i ≫ f = 𝟙 S) (hk : (J k).val = s.ker) :
    let π := (alongBoundary i J).2.toTower.toBase
    (((J k).val.map i).comap π).IsRelativeEffectiveCartier (π ≫ f) := by
  obtain ⟨q, hq, hl, -⟩ := exists_factor_alongBoundary_of_disjoint (i := i) J k hd
  let I := (J k).val.map i
  have he : (I.comap I.blowupToBase).IsRelativeEffectiveCartier (I.blowupToBase ≫ f) := by
    dsimp only [I]
    rw [hk, map_ker]
    exact (s ≫ i).isRelativeEffectiveCartier_exceptional_of_comp_eq_id (f := f)
      (by rw [Category.assoc, hs])
  simpa only [I, ← comap_comp, ← Category.assoc, hq] using
    (isRelativeEffectiveCartier_comap_iff_of_support_subset_isoLocus _ q hl).mpr he

/-- In a smooth family of surfaces, the exceptional divisor of an isolated
section of the boundary is Zariski locally a projective line over the base. -/
theorem exists_isPullback_projectiveLine_alongBoundary_of_disjoint
    {f : X ⟶ S} [SmoothOfRelativeDimension 2 f] (k : Fin n)
    (hd : ∀ l, l ≠ k → Disjoint ((J l).val.support : Set D) ((J k).val.support : Set D))
    {s : S ⟶ D} [IsClosedImmersion s] (hs : s ≫ i ≫ f = 𝟙 S)
    (hk : (J k).val = s.ker) (y : S) :
    let π := (alongBoundary i J).2.toTower.toBase
    let E := ((J k).val.map i).comap π
    ∃ (W : S.affineOpens) (p : projectiveLine Γ(S, W) ⟶ E.subscheme),
      y ∈ W.val ∧ IsPullback p (projectiveLine Γ(S, W) ↘ Spec (.of Γ(S, W)))
        (E.subschemeι ≫ π ≫ f) W.property.fromSpec := by
  obtain ⟨q, hq, hl, -⟩ := exists_factor_alongBoundary_of_disjoint (i := i) J k hd
  let I := (J k).val.map i
  let F := I.comap I.blowupToBase
  have he : ∃ (W : S.affineOpens) (p : projectiveLine Γ(S, W) ⟶ F.subscheme),
      y ∈ W.val ∧ IsPullback p (projectiveLine Γ(S, W) ↘ Spec (.of Γ(S, W)))
        (F.subschemeι ≫ I.blowupToBase ≫ f) W.property.fromSpec := by
    dsimp only [F, I]
    rw [hk, map_ker]
    exact (s ≫ i).exists_isPullback_exceptional_projectiveLine_of_comp_eq_id
      (f := f) (by rw [Category.assoc, hs]) y
  obtain ⟨W, p, hy, hp⟩ := he
  let a := subschemeMap (F.comap q) F q (F.le_map_comap q)
  have : IsIso a := F.isIso_subschemeMap_comap_of_support_subset_isoLocus q hl
  dsimp only
  rw [← hq, comap_comp]
  refine ⟨W, p ≫ inv a, hy, ?_⟩
  have h : IsPullback (p ≫ inv a) (𝟙 _) a p :=
    IsPullback.of_vert_isIso ⟨by simp⟩
  simpa only [a, Category.assoc, subschemeMap_subschemeι_assoc, Category.id_comp] using
    h.paste_vert hp

end TauCeti.AlgebraicGeometry.BlowupTower
