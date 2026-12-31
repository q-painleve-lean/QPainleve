/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.HorizontalOperator.Basic

/-!
# Equivariant base change of the horizontal operator

The value of the operator itself, including on maps which are not horizontal,
commutes with further pullback. The affine bases need not coincide.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Descent Pseudofunctor Pseudofunctor.LocallyDiscreteOpToCat
open Functor.OplaxMonoidal Functor.LaxMonoidal

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {X Y Z : Scheme.{u}} {σ : X ⟶ X} {τ : Y ⟶ Y} {υ : Z ⟶ Z}
    {p : Y ⟶ X} {q : Z ⟶ Y} {r : Z ⟶ X}
    (R S : Type u) [CommRing R] [CommRing S]
    [Y.Over (Spec (.of R))] [τ.IsOver (Spec (.of R))]
    [Z.Over (Spec (.of S))] [υ.IsOver (Spec (.of S))]
    (hp : CommSq τ p p σ) (hr : CommSq υ r r σ) (hq : CommSq υ q q τ) (w : q ≫ p = r)
    {M N L : X.Modules} (a : M ⊗ L ⟶ (pullback σ).obj M) (b : N ⊗ L ⟶ (pullback σ).obj N)
    (g : (pullback p).obj M ⟶ (pullback p).obj N)

include hq

/-- The horizontal operator intertwines the two restrictions of module maps. -/
theorem modulesPullHom_horizontalOperator :
    modulesPullHom (horizontalOperator R hp a b g) q r r w w =
      horizontalOperator S hr a b (modulesPullHom g q r r w w) := by
  rw [horizontalOperator_apply, horizontalOperator_apply, modulesPullHom_sub]
  congr 1
  · have hv := (pullHom_pullHomMapObj (F := modulesPseudofunctor) σ g τ p p hp.w hp.w
      q r r w w).trans
      ((pullHomMapObj_congr (F := modulesPseudofunctor) σ g r r _ _ _ _ hq.w.symm).trans
        (pullHomMapObj_pullHom (F := modulesPseudofunctor) σ g q w w υ r r hr.w hr.w).symm)
    erw [modulesPullHom_comp _ _ _ _ r _ _ w, modulesPullHom_map]
    refine congrArg (fun m ↦ (pullback r).map a ≫ m) ?_
    erw [modulesPullHom_eq_pullHom, modulesPullHom_eq_pullHom]
    exact hv
  · rw [modulesPullHom_comp _ _ _ _ r _ _ w, modulesPullHom_map]
    have he := pullHom_δ_comp_tensorHom_comp_μ g (𝟙 ((pullback p).obj L)) q r r w w
    rw [← modulesPullHom_eq_pullHom g, ← modulesPullHom_eq_pullHom (𝟙 ((pullback p).obj L)),
      modulesPullHom_id] at he
    rw [← tensorHom_id, ← tensorHom_id, modulesPullHom_eq_pullHom]
    exact congrArg (· ≫ (pullback r).map b) he

/-- A map becomes a solution just when its defect vanishes after pullback. -/
theorem modulesPullHom_mem_ker_horizontalOperator_iff :
    modulesPullHom g q r r w w ∈ LinearMap.ker (horizontalOperator S hr a b) ↔
      (pullback q).map (horizontalOperator R hp a b g) = 0 := by
  rw [LinearMap.mem_ker, ← modulesPullHom_horizontalOperator R S hp hr hq w,
    modulesPullHom_eq_iff]
  conv_rhs =>
    rw [← cancel_mono ((pullbackComp q p).hom.app ((pullback σ).obj N) ≫
      (pullbackCongr w).hom.app ((pullback σ).obj N))]
  simp only [Limits.comp_zero, Limits.zero_comp]

omit hq in
/-- Membership in the kernel can be tested on a jointly faithful family
of equivariant pullbacks, in particular on an equivariant flat cover. -/
theorem mem_ker_horizontalOperator_iff_of_jointlyFaithful {ι : Type*}
    (T : ι → Type u) [∀ i, CommRing (T i)] {W : ι → Scheme.{u}}
    [∀ i, (W i).Over (Spec (.of (T i)))] {v : ∀ i, W i ⟶ W i}
    [∀ i, (v i).IsOver (Spec (.of (T i)))]
    {f : ∀ i, W i ⟶ Y} {k : ∀ i, W i ⟶ X}
    (hf : ∀ i, CommSq (v i) (f i) (f i) τ) (hk : ∀ i, CommSq (v i) (k i) (k i) σ)
    (hw : ∀ i, f i ≫ p = k i) (h : JointlyFaithful fun i ↦ pullback (f i)) :
    g ∈ LinearMap.ker (horizontalOperator R hp a b) ↔ ∀ i,
      modulesPullHom g (f i) (k i) (k i) (hw i) (hw i) ∈
        LinearMap.ker (horizontalOperator (T i) (hk i) a b) := by
  rw [LinearMap.mem_ker]
  refine ⟨fun hg i ↦ ?_, fun hg ↦ h.map_injective fun i ↦ ?_⟩
  · rw [modulesPullHom_mem_ker_horizontalOperator_iff R _ hp _ (hf i), hg, Functor.map_zero]
  · rw [Functor.map_zero]
    exact (modulesPullHom_mem_ker_horizontalOperator_iff R _ hp _ (hf i) (hw i) a b g).mp (hg i)

end AlgebraicGeometry.Scheme.Modules
