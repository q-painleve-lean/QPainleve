/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Fan.Mutation.Factorization
public import QPainleve.AlgebraicGeometry.RationalMap.Composition.Basic
public import QPainleve.Geometry.Toric.Fan.Picard.Mutation.Basic

import QPainleve.AlgebraicGeometry.Blowup.Tower.Boundary.Split
import QPainleve.AlgebraicGeometry.IdealSheaf.BaseChange
import QPainleve.Geometry.Toric.Fan.Picard.Mutation.Geometric

/-!
# The ordered target model of a specified elementary transformation

When an ordered internal blowup model resolves a toric elementary transformation,
the same surface has an ordered internal blowup presentation over the mutated fan.
The reverse pivot comes first. The remaining centers retain their relative order,
including when they are infinitely near points over the reverse pivot. In the
Picard markings, the elementary transformation acts on the two pivot blowups
and leaves the coordinates of the other total exceptional classes fixed.

The elementary transformation is that of Gross, Hacking and Keel,
[*Birational geometry of cluster algebras*, §3.1](https://arxiv.org/html/1309.2573v2#S3.SS1).
-/

public section

open AlgebraicGeometry CategoryTheory PointedCone
open QPainleve.BlowupTower TauCeti.AlgebraicGeometry
open LineBundleClass
open Scheme.IdealSheafData

namespace TauCeti.Toric.Fan

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i} [hΦ₀ : Nonempty Φ.cones]
  (b : Module.Basis (Fin 2) ℤ N) (ρ : Φ.Ray)
  (hOpp : hull ℝ {i (-ρ.primitiveGenerator)} ∈ Φ.cones) (c : ℂˣ)

local notation "v" => Ray.primitiveGenerator ρ
local notation "hv" => Ray.primitiveGenerator_ne_zero ρ
local notation "hp" => Ray.hull_primitiveGenerator_mem ρ
local notation "Ψ" => Φ.mutationFan b hv hp hOpp
local notation "hΨ₀" => Nonempty.intro (Φ.mutationFanConeEquiv b hv hp hOpp ρ.toCone)
local notation "shear" => Φ.mutationFanRayEquiv b hv hp hOpp
local notation "reverseRay" => Φ.mutationFanCenterRays b (fun _ : Unit ↦ ρ) () hOpp ()
local notation "I₁" => Ray.mutationTargetCenterIdeal b ρ hOpp c
local notation "f₀" => Fan.finiteFanSchemeComplexIso Φ
local notation "f₁" => Fan.finiteFanSchemeComplexIso (Ψ)
local notation "D₀" => Fan.boundarySubschemeComplexIso Φ hΦ₀
local notation "D₁" => Fan.boundarySubschemeComplexIso (Ψ) hΨ₀
local notation "P₁" => QPainleve.BlowupTower.nil.snoc (I₁)
local notation "j₁" => Ray.mutationTargetBoundaryι b ρ hOpp c

variable {n : ℕ}

local notation "targetModel(" t "," d ")" =>
  internalBlowupTower (h₀ := hΨ₀) b (Fin.cons reverseRay t) (Fin.cons c⁻¹ d)
local notation "center[" τ "," a "]" => Ray.internalCenter (h₀ := hΨ₀) b τ a
local notation "targetTail(" t "," d ")" => alongBoundary (j₁) (fun l ↦ center[t l,d l])

omit hΦ₀ in
private theorem exists_iso_targetModel_targetTail (t : Fin n → (Ψ).Ray) (d : Fin n → ℂˣ) :
    ∃ e : (targetModel(t,d)).1 ≅ (targetTail(t,d)).1,
      e.hom ≫ (targetTail(t,d)).2.toTower.toBase ≫ (I₁).blowupToBase =
        (targetModel(t,d)).2.toTower.toBase ≫ (f₁).inv ∧
      (targetModel(t,d)).2.boundaryι ≫ e.hom = (D₁).inv ≫ (targetTail(t,d)).2.boundaryι ∧
      ∀ a z x, pullback e.hom ((targetTail(t,d)).2.toTower.picardHom
        ((P₁).picardHom (Additive.ofMul (pullback (f₁).hom a.toMul), fun _ ↦ z), x)).toMul =
          ((targetModel(t,d)).2.toTower.picardHom (a, Fin.cons z x)).toMul := by
  let : Nonempty (Ψ).cones := hΨ₀
  let J := center[reverseRay,c⁻¹]
  let D := (Ψ).toricBoundaryIdeal ℂ hΨ₀
  let K := fun l : Fin n ↦ center[t l,d l]
  have hJ : J.val.map D.subschemeι = I₁ := by
    rw [Ray.mutationTargetCenterIdeal_eq, Ray.map_internalCenter_subschemeι]
  obtain ⟨p, hLift, hb⟩ := (Ψ).exists_isLift_internalBlowupTower_complexComparison b
    (Fin.cons reverseRay t) (Fin.cons c⁻¹ d)
  let rays : Fin (n + 1) → (Ψ).Ray := Fin.cons reverseRay t
  let params : Fin (n + 1) → ℂˣ := Fin.cons c⁻¹ d
  have h_centers : (fun l ↦ center[rays l, params l]) = Fin.cons J K := by
    funext l
    refine Fin.cases ?_ (fun _ ↦ ?_) l
    · simp only [rays, params, Fin.cons_zero, J]
    · simp only [rays, params, Fin.cons_succ, K]
  revert hLift hb
  generalize hLift' : alongBoundary D.subschemeι (fun l ↦ center[rays l, params l]) = A at p
  have hA : A = alongBoundary D.subschemeι (Fin.cons J K) := hLift'.symm.trans
    (congrArg (alongBoundary D.subschemeι) h_centers)
  clear hLift'
  subst A
  intro hLift hb
  obtain ⟨e, he, hj, hpic⟩ := exists_iso_alongBoundary_cons J hJ (j₁)
    (ρ.mutationTargetBoundaryι_blowupToBase b hOpp c) K
  refine ⟨p.symm ≪≫ e, ?_, ?_, ?_⟩
  · have hh := congrArg (p.inv ≫ ·) he
    simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc] using
      hh.trans hLift.symm.hom_toBase
  · have hh := congrArg (fun j ↦ (D₁).inv ≫ j ≫ p.inv) hb.symm
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] at hh
    have ht := congrArg (· ≫ e.hom) hh
    simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc, hj] using ht
  · intro a z x
    rw [Iso.trans_hom, Iso.symm_hom, ← pullback_comp, hpic]
    rw [← hLift.pullback_picardHom a (Fin.cons z x), pullback_comp, Iso.inv_hom_id, pullback_id]

variable (s : Fin (n + 1) → Φ.Ray) (d : Fin (n + 1) → ℂˣ)

local notation "A" => internalBlowupTower b s d
local notation "πA" => QPainleve.BlowupTower.toBase (WithBoundary.toTower (Sigma.snd A))
local notation "qn" => Scheme.PartialMap.toRationalMap
  (Fan.mutationPartialMap ℂ Φ b (c : ℂ) hv hp hOpp)
local notation "q" => Scheme.RationalMap.isoCongr qn f₀ f₁
local notation "rays(" k ")" => (fun l ↦ shear (s (Fin.succAbove k l)))
local notation "params(" k ")" => (fun l ↦
  d (Fin.succAbove k l) * c ^ max (b.det ![Ray.primitiveGenerator (s (Fin.succAbove k l)), v]) 0)

/-- A morphism resolving a specified toric mutation presents its source as the ordered
internal blowup tower over the mutated fan. The first occurrence of the source pivot is
replaced by the reverse pivot at the head of the target order. Every other center follows
the shear with its transformed parameter and keeps its relative place in the tail.
The presentation recovers the given morphism and identifies the full strict boundary via
the elementary transformation's boundary isomorphism. The pivot Picard equivalence
computes the two pivot coordinates (toric class and pivot coefficient), and each
other exceptional coefficient is carried back to its original label. -/
theorem Ray.exists_ordered_target_model_of_resolves (hΦ : Φ.IsRegular)
    (r : A.1 ⟶ (Ψ).algebraicRealization)
    (hr : have := isIntegral_internalBlowupTower b s d hΦ
          have := isModification_internalBlowupTower_toBase b s d hΦ
          (πA).toRationalMap.comp q = r.toRationalMap) :
    ∃ k : Fin (n + 1), s k = ρ ∧ d k = c ∧ (∀ l < k, (s l, d l) ≠ (ρ, c)) ∧
      let B := targetModel(rays(k),params(k))
      ∃ e : A.1 ≅ B.1, e.hom ≫ B.2.toTower.toBase = r ∧
        A.2.boundaryι ≫ e.hom =
          (D₀).inv ≫ (ρ.mutationBoundaryIso b hOpp c hΦ).hom ≫ (D₁).hom ≫ B.2.boundaryι ∧
        ∀ a z x,
          let y := mutationPicardEquiv b (fun _ : Fin 1 ↦ ρ) 0 hOpp hΦ (a, fun _ ↦ z)
          pullback e.hom (B.2.toTower.picardHom (a, Fin.cons z x)).toMul =
            (A.2.toTower.picardHom (y.1, k.insertNth (y.2 0) x)).toMul := by
  let : Nonempty (Ψ).cones := hΨ₀
  have : IsIntegral A.1 := isIntegral_internalBlowupTower b s d hΦ
  have : IsModification πA := isModification_internalBlowupTower_toBase b s d hΦ
  let An := alongBoundary (Φ.toricBoundaryIdeal ℂ hΦ₀).subschemeι
    (fun l ↦ (s l).internalCenter b (d l))
  obtain ⟨p, hLift, hb⟩ := Φ.exists_isLift_internalBlowupTower_complexComparison b s d
  let rn := p.hom ≫ r ≫ (f₁).inv
  have : IsIntegral An.1 := isIntegral_alongBoundary_internalCenter b s d hΦ
  have : IsModification An.2.toTower.toBase :=
    isModification_toBase_alongBoundary_internalCenter b s d hΦ
  have hres := (Scheme.RationalMap.comp_isoCongr_eq_toRationalMap_iff qn f₀ f₁ πA r).mp hr
  have hπ : p.hom ≫ πA ≫ (f₀).inv = An.2.toTower.toBase := by
    rw [← Category.assoc, hLift.hom_toBase, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hrn : An.2.toTower.toBase.toRationalMap.comp qn = rn.toRationalMap := by
    have hh := congrArg (p.hom.toRationalMap.comp ·) hres
    simpa only [rn, ← Scheme.RationalMap.comp_assoc, Scheme.RationalMap.comp_toRationalMap,
      Scheme.Hom.toRationalMap_compHom, hπ, Category.assoc] using hh
  obtain ⟨k, hk, hd, hfirst, f, g, hg, _, hfb, hr', hgb, hfPic⟩ :=
    ρ.exists_ordered_mutation_factorization_of_resolves ℂ b c s d hOpp hΦ rn hrn
  obtain ⟨u, hu, hub, huPic⟩ := exists_iso_targetModel_targetTail b ρ hOpp c (rays(k)) (params(k))
  refine ⟨k, hk, hd, hfirst, p.symm ≪≫ f ≪≫ g ≪≫ u.symm, ?_, ?_, ?_⟩
  · apply (cancel_mono (f₁).inv).mp
    simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc, ← hu, Iso.inv_hom_id_assoc, rn]
      using congrArg (p.inv ≫ ·) hr'
  · apply (cancel_mono u.hom).mp
    have hb' : (A).2.boundaryι ≫ p.inv = (D₀).inv ≫ An.2.boundaryι := by
      simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id]
        using congrArg (fun j ↦ (D₀).inv ≫ j ≫ p.inv) hb.symm
    have hub' := congrArg ((D₁).hom ≫ ·) hub
    simp only [Iso.hom_inv_id_assoc] at hub'
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      reassoc_of% hb', hub']
    have h₀ := congrArg (fun h ↦ (D₀).inv ≫ h ≫ g.hom) hfb
    have h₁ := congrArg ((D₀).inv ≫ ·) hgb
    simp only [Category.assoc] at h₀
    exact h₀.trans h₁
  · intro a z x
    dsimp only
    rw [← huPic a z x, pullback_comp]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
    rw [← pullback_comp, ← pullback_comp, hg.pullback_picardHom,
      ρ.pullback_mutationBlowupIso_picardHom_of_comparedBases b hOpp c hΦ (a, fun _ ↦ z),
      ofMul_toMul]
    let y := mutationPicardEquiv b (fun _ : Fin 1 ↦ ρ) 0 hOpp hΦ (a, fun _ ↦ z)
    let x₀ : Fin (n + 1) → ℤ := k.insertNth (y.2 0) x
    have hy : (fun _ : Fin 1 ↦ x₀ k) = y.2 := by
      funext j
      dsimp only [x₀]
      rw [Fin.insertNth_apply_same, Subsingleton.elim j 0]
    have hx : x₀ ∘ k.succAbove = x := Fin.insertNth_comp_succAbove k _ x
    have hP := hfPic (Additive.ofMul (pullback (f₀).hom y.1.toMul)) x₀
    rw [hy, hx] at hP
    rw [hP]
    simpa only [pullback_comp, Iso.symm_hom, Iso.inv_hom_id, pullback_id,
      toMul_ofMul, ofMul_toMul, x₀, y] using
      hLift.symm.pullback_picardHom (Additive.ofMul (pullback (f₀).hom y.1.toMul)) x₀

end TauCeti.Toric.Fan
