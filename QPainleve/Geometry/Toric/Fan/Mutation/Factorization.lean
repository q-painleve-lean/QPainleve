/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Fan.InternalBlowup
public import QPainleve.Geometry.Toric.Fan.Mutation.Indeterminacy
public import QPainleve.Geometry.Toric.Fan.Mutation.OrderedBlowup

import QPainleve.AlgebraicGeometry.Blowup.Tower.Boundary.Split
import QPainleve.AlgebraicGeometry.IdealSheaf.BaseChange
import QPainleve.AlgebraicGeometry.RationalMap.Composition.Basic
import QPainleve.Geometry.Toric.BaseChange.Fan.Basic
import QPainleve.Geometry.Toric.Fan.Separated

/-!
# Extracting the pivot of a specified toric mutation

If an ordered internal blowup tower resolves a toric elementary transformation,
the first occurrence of the pivot can be performed first, keeping every other
center in its original relative order. The projection through this pivot blowup
recovers the given morphism to the mutated toric surface. The ordered remaining
centers give a tower over the mutated pivot blowup, with the same boundary
comparison even over the pivot fiber.

The geometry is the elementary transformation of Gross, Hacking and Keel,
[*Birational geometry of cluster algebras*, §3.1](https://arxiv.org/html/1309.2573v2#S3.SS1).
The extraction combines `Ray.exists_first_internalBlowupTower_center_of_resolves` with
`exists_iso_alongBoundary_split_at`.
-/

public section

open AlgebraicGeometry CategoryTheory
open QPainleve.BlowupTower TauCeti.AlgebraicGeometry
open LineBundleClass

namespace TauCeti.Toric.Fan

variable (K : Type) [Field K] [PerfectField K]

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i} [hΦ : Nonempty Φ.cones]
  (b : Module.Basis (Fin 2) ℤ N) (ρ : Φ.Ray) (c : Kˣ)

local notation "v" => Ray.primitiveGenerator ρ
local notation "hv" => Ray.primitiveGenerator_ne_zero ρ
local notation "hp" => Ray.hull_primitiveGenerator_mem ρ
local notation "J₀" => Ray.mutationSourceCenterIdeal b ρ c
local notation "ι₀" => Ray.mutationSourceBoundaryι b ρ c

variable {n : ℕ} (s : Fin (n + 1) → Φ.Ray) (d : Fin (n + 1) → Kˣ)

local notation "D" => Φ.toricBoundaryIdeal K hΦ
local notation "J" => (fun j ↦ Ray.internalCenter b (s j) (d j))
local notation "M" => alongBoundary (Scheme.IdealSheafData.subschemeι D) J
local notation "F" => QPainleve.BlowupTower.toBase (WithBoundary.toTower (Sigma.snd M))
local notation "P₀" => QPainleve.BlowupTower.nil.snoc (J₀)
local notation "tail(" k ")" => alongBoundary (ι₀)
  (fun a ↦ Ray.internalCenter b (s (Fin.succAbove k a)) (d (Fin.succAbove k a)))

variable (hOpp : PointedCone.hull ℝ {i (-ρ.primitiveGenerator)} ∈ Φ.cones)

local notation "Ψ" => Φ.mutationFan b hv hp hOpp
local notation "J₁" => Ray.mutationTargetCenterIdeal b ρ hOpp c
local notation "E" => Ray.mutationBlowupIso b ρ hOpp c
local notation "q" =>
  Scheme.PartialMap.toRationalMap (Fan.mutationPartialMap K Φ b (c : K) hv hp hOpp)

omit [PerfectField K] in
include hOpp in
private theorem comp_mutationBlowupIso_eq_of_resolves
    {W : Scheme} [IsIntegral W] (p : W ⟶ (J₀).blowup)
    [IsDominant (p ≫ (J₀).blowupToBase)] (r : W ⟶ ((Ψ).finiteFanScheme K))
    (hr : (p ≫ (J₀).blowupToBase).toRationalMap.comp q = r.toRationalMap) :
    p ≫ (E).hom ≫ (J₁).blowupToBase = r := by
  let : Nonempty (Ψ).cones := ⟨Φ.mutationFanConeEquiv b hv hp hOpp ρ.toCone⟩
  let : Scheme.IsSeparated ((Ψ).finiteFanScheme K) := (Ψ).isSeparated_finiteFanScheme K
  apply Scheme.Hom.toRationalMap_injective
  exact (ρ.mutationPartialMap_resolved_of_comp_eq K b hOpp c p _ rfl).symm.trans hr

omit [PerfectField K] in
include hOpp in
/-- A specified morphism resolving a toric elementary transformation factors through the
first occurrence of the pivot. The remaining centers retain their original order, including
any repeated centers on the pivot fiber. The source projection, the fixed boundary embedding,
and the given morphism to the mutated fan all agree with those of the factored model.
Pullback identifies the two Picard markings with the pivot coordinate split off. -/
theorem Ray.exists_ordered_pivot_factorization_of_resolves
    [IsIntegral M.1] [IsDominant F] (r : M.1 ⟶ ((Ψ).finiteFanScheme K))
    (hr : (F).toRationalMap.comp q = r.toRationalMap) :
    ∃ k : Fin (n + 1), s k = ρ ∧ d k = c ∧
      (∀ a < k, (s a, d a) ≠ (ρ, c)) ∧
      ∃ e : M.1 ≅ (tail(k)).1,
        e.hom ≫ (tail(k)).2.toTower.toBase ≫ (J₀).blowupToBase = F ∧
        M.2.boundaryι ≫ e.hom = (tail(k)).2.boundaryι ∧
        e.hom ≫ (tail(k)).2.toTower.toBase ≫ (E).hom ≫ (J₁).blowupToBase = r ∧
        ∀ a x, pullback e.hom ((tail(k)).2.toTower.picardHom
          ((P₀).picardHom (a, fun _ ↦ x k), x ∘ k.succAbove)).toMul =
            (M.2.toTower.picardHom (a, x)).toMul := by
  obtain ⟨k, hk₀, hk₁, hfirst⟩ :=
    ρ.exists_first_internalBlowupTower_center_of_resolves K b hOpp c s d r hr
  have hI : ((s k).internalCenter b (d k)).val.map
      (Φ.toricBoundaryIdeal K hΦ).subschemeι = J₀ := by
    rw [hk₀, hk₁, Ray.mutationSourceCenterIdeal_eq, Ray.map_internalCenter_subschemeι]
  have hd (a : Fin (n + 1)) (ha : a < k) :
      Disjoint ((J a).val.support : Set (D).subscheme)
        ((J k).val.support : Set (D).subscheme) := by
    have hne : (s a, d a) ≠ (s k, d k) :=
      fun h ↦ hfirst a ha (h.trans (Prod.ext hk₀ hk₁))
    simpa only [Scheme.IdealSheafData.map_id] using
      (disjoint_support_map_internalCenter_iff b (𝟙 (D).subscheme) (s a) (s k) (d a) (d k)).mpr hne
  obtain ⟨e, he, hb, hpic⟩ := exists_iso_alongBoundary_split_at (i := (D).subschemeι)
    J k hd hI (ρ.mutationSourceBoundaryι b c) (ρ.mutationSourceBoundaryι_blowupToBase b c)
  refine ⟨k, hk₀, hk₁, hfirst, e, he, hb, ?_, hpic⟩
  let p := e.hom ≫ (tail(k)).2.toTower.toBase
  have hproj : p ≫ (J₀).blowupToBase = F := (Category.assoc _ _ _).trans he
  have : IsDominant (p ≫ (J₀).blowupToBase) := hproj ▸ inferInstanceAs (IsDominant F)
  simpa only [p, Category.assoc] using comp_mutationBlowupIso_eq_of_resolves K b ρ c hOpp p r
    (by simpa only [hproj] using hr)

local notation "ray(" a ")" => Φ.mutationFanRayEquiv b hv hp hOpp (s a)
local notation "param(" a ")" =>
  d a * c ^ max (Module.Basis.det b ![Ray.primitiveGenerator (s a), v]) 0
local notation "hΨ" => Nonempty.intro (Φ.mutationFanConeEquiv b hv hp hOpp (Subtype.mk _ hp))
local notation "targetTail(" k ")" => alongBoundary (ρ.mutationTargetBoundaryι b hOpp c)
  (fun a ↦ Ray.internalCenter (h₀ := hΨ) b (ray(Fin.succAbove k a)) (param(Fin.succAbove k a)))

omit [PerfectField K] in
/-- A specified morphism resolving the elementary transformation is the projection
of the transported tower followed by the target pivot projection. The first
source pivot is extracted and the remaining indices keep their relative order.
The isomorphism of the tails identifies their strict boundaries and matches the
actual center ideals, including infinitely near centers over the pivot fiber.
The source splitting retains the full Picard marking. -/
theorem Ray.exists_ordered_mutation_factorization_of_resolves
    (hΦreg : Φ.IsRegular) (r : M.1 ⟶ ((Ψ).finiteFanScheme K))
    (hr : have := isIntegral_alongBoundary_internalCenter b s d hΦreg
          have := isModification_toBase_alongBoundary_internalCenter b s d hΦreg
          (F).toRationalMap.comp q = r.toRationalMap) :
    ∃ k : Fin (n + 1), s k = ρ ∧ d k = c ∧
      (∀ a < k, (s a, d a) ≠ (ρ, c)) ∧
      ∃ (e : M.1 ≅ (tail(k)).1) (g : (tail(k)).1 ≅ (targetTail(k)).1),
        IsLift (E) (tail(k)).2.toTower (targetTail(k)).2.toTower g ∧
        e.hom ≫ (tail(k)).2.toTower.toBase ≫ (J₀).blowupToBase = F ∧
        M.2.boundaryι ≫ e.hom = (tail(k)).2.boundaryι ∧
        e.hom ≫ g.hom ≫ (targetTail(k)).2.toTower.toBase ≫ (J₁).blowupToBase = r ∧
        (tail(k)).2.boundaryι ≫ g.hom =
          (ρ.mutationBoundaryIso b hOpp c hΦreg).hom ≫ (targetTail(k)).2.boundaryι ∧
        ∀ a x, pullback e.hom ((tail(k)).2.toTower.picardHom
          ((P₀).picardHom (a, fun _ ↦ x k), x ∘ k.succAbove)).toMul =
            (M.2.toTower.picardHom (a, x)).toMul := by
  have := isIntegral_alongBoundary_internalCenter b s d hΦreg
  have := isModification_toBase_alongBoundary_internalCenter b s d hΦreg
  obtain ⟨k, hk₀, hk₁, hk, e, he, hb, hr', hpic⟩ :=
    ρ.exists_ordered_pivot_factorization_of_resolves K b c s d hOpp r hr
  obtain ⟨g, hg, hgb⟩ := ρ.exists_isLift_mutation_alongBoundary K b hOpp c
    (fun a ↦ s (Fin.succAbove k a)) (fun a ↦ d (Fin.succAbove k a)) hΦreg
  refine ⟨k, hk₀, hk₁, hk, e, g, hg, he, hb, ?_, hgb, hpic⟩
  rw [hg.hom_toBase_assoc, hr']

end TauCeti.Toric.Fan
