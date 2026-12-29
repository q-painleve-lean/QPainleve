/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Picard
public import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.LineBundleClass
import QPainleve.AlgebraicGeometry.CartierDivisor.Comparison

/-!
# Ordering total exceptional divisors over nested boundary centers

At each stage the total transform of an earlier exceptional divisor cuts
out its original center on the boundary. If the next center is contained
in that cut, its exceptional divisor is a subdivisor of the earlier total
transform. This works for arbitrary Cartier centers on a fixed boundary.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData LineBundleClass

namespace TauCeti.AlgebraicGeometry.BlowupTower

open QPainleve

universe u

variable {D X : Scheme.{u}} (i : D ⟶ X) [IsClosedImmersion i] {n : ℕ}
    (J : Fin n → {I : D.IdealSheafData // I.IsEffectiveCartier})

/-- The total exceptional classes have simultaneous effective representatives
restricting to the prescribed center ideals. If a later center is a subscheme
of an earlier one on the boundary, their ideals retain the same inclusion
on the final model. -/
theorem exists_ordered_exceptional_ideals_alongBoundary :
    let M := alongBoundary i J
    ∃ E : Fin n → {I : M.1.IdealSheafData // I.IsEffectiveCartier},
      (∀ j, (E j).val.comap M.2.boundaryι = (J j).val) ∧
      (∀ j, (mk (E j).property.toInvertibleSheaf)⁻¹ = M.2.toTower.exceptionalClass j) ∧
      ∀ a b, a < b → (J a).val ≤ (J b).val → (E a).val ≤ (E b).val := by
  induction n with
  | zero =>
    exact ⟨fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0⟩
  | succ n ih =>
    rw [alongBoundary_succ]
    obtain ⟨E, hres, hclass, horder⟩ := ih (fun j ↦ J j.castSucc)
    let T := (alongBoundary i (fun j ↦ J j.castSucc)).2
    let C := J (Fin.last n)
    let I := C.val.map T.boundaryι
    let F (j : Fin n) : {L : I.blowup.IdealSheafData // L.IsEffectiveCartier} :=
      ⟨(E j).val.comap I.blowupToBase, (E j).property.comap_blowupToBase I⟩
    let B : {L : I.blowup.IdealSheafData // L.IsEffectiveCartier} :=
      ⟨_, I.isEffectiveCartier_comap_blowupToBase⟩
    refine ⟨Fin.snoc F B, ?_, ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ (fun k ↦ ?_) j
      · rw [Fin.snoc_last]
        exact T.comap_exceptional_boundaryι_snoc C.val C.property
      · rw [Fin.snoc_castSucc]
        change ((E k).val.comap I.blowupToBase).comap (T.snoc C.val C.property).boundaryι = _
        rw [← comap_comp, WithBoundary.boundaryι_snoc_blowupToBase]
        exact hres k
    · intro j
      refine Fin.lastCases ?_ (fun k ↦ ?_) j
      · rw [Fin.snoc_last]
        simp only [WithBoundary.toTower_snoc, exceptionalClass_snoc_last]
        exact I.blowupExceptionalClass_def.symm
      · rw [Fin.snoc_castSucc]
        simp only [WithBoundary.toTower_snoc, exceptionalClass_snoc_castSucc]
        rw [← hclass, pullback_inv]
        exact congrArg Inv.inv ((E k).property.pullback_mk_toInvertibleSheaf (F k).property).symm
    · intro a b
      refine Fin.lastCases (fun ha ↦ (not_lt_of_ge (Fin.le_last b) ha).elim)
        (fun k ↦ ?_) a
      rw [Fin.snoc_castSucc]
      refine Fin.lastCases ?_ (fun l ↦ ?_) b
      · intro _ h
        rw [Fin.snoc_last]
        exact comap_mono I.blowupToBase (le_map_iff_comap_le.mpr ((hres k).le.trans h))
      · intro hkl h
        rw [Fin.snoc_castSucc]
        exact comap_mono I.blowupToBase (horder k l (Fin.castSucc_lt_castSucc_iff.mp hkl) h)

/-- The earlier total exceptional class minus the later one is effective
for nested boundary centers. In particular this applies at a repeated point. -/
theorem sub_exceptionalClass_mem_effectiveClasses_alongBoundary
    [IsIntegral (alongBoundary i J).1] {a b : Fin n}
    (hab : a < b) (h : (J a).val ≤ (J b).val) :
    Additive.ofMul ((alongBoundary i J).2.toTower.exceptionalClass a) -
      Additive.ofMul ((alongBoundary i J).2.toTower.exceptionalClass b) ∈
        (alongBoundary i J).1.effectiveClasses := by
  obtain ⟨E, _, hc, ho⟩ := exists_ordered_exceptional_ideals_alongBoundary i J
  have he := ((E a).property.le_iff_isEffective_sub (E b).property).mp (ho a b hab h)
  have hs := Scheme.ofMul_toLineBundleClass_mem_effectiveClasses he
  rw [← Scheme.CartierDivisor.toLineBundleClassHom_apply, map_sub,
    Scheme.CartierDivisor.toLineBundleClassHom_apply,
    Scheme.CartierDivisor.toLineBundleClassHom_apply,
    (E a).property.toLineBundleClass_toCartierDivisor,
    (E b).property.toLineBundleClass_toCartierDivisor, hc, hc] at hs
  exact hs

/-- Injectivity of a tower marking precludes cancellation among distinct
total exceptional classes, even for infinitely near centers. -/
theorem linearIndependent_exceptionalClass {Y : Scheme.{u}} {T : BlowupTower X n Y}
    (hT : Function.Injective T.picardHom) :
    LinearIndependent ℤ (fun j ↦ Additive.ofMul (T.exceptionalClass j)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have he : T.picardHom (0, c) = 0 := by
    apply Additive.toMul.injective
    simpa [picardHom_apply_toMul, toMul_sum, toMul_zsmul] using congrArg Additive.toMul hc
  exact congrArg (fun x ↦ x.2 j) (hT (he.trans (map_zero _).symm))

end TauCeti.AlgebraicGeometry.BlowupTower
