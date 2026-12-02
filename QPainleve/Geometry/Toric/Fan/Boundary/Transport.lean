/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Fan.Boundary.Equiv
public import QPainleve.Geometry.Toric.Fan.InternalBlowup
public import QPainleve.Geometry.Toric.Fan.TorusAction.Center

import QPainleve.AlgebraicGeometry.IdealSheaf.BaseChange

/-!
# Transport of ordered internal blowups along fan equivalences

A fan equivalence preserving the determinant pairings preserves the orbit coordinate
of every corresponding ray. The binomial center pullback comparison identifies the two
ideals with the same parameter. The ordered lift `BlowupTower.exists_isLift_alongBoundary`
then transports the entire tower and its strict boundary.
Combining transport with center reindexing compares the two orders over `ℂ`.
-/

public section

open AlgebraicGeometry CategoryTheory Multiplicative QPainleve.BlowupTower
open Scheme.IdealSheafData

local notation "boundaryTranslationAt[" F "," χ "]" =>
  (CategoryTheory.Iso.symm (TauCeti.Toric.Fan.boundarySubschemeComplexIso F inferInstance) ≪≫
    TauCeti.Toric.Fan.boundaryTranslation (Φ := F) ℂ χ ≪≫
    TauCeti.Toric.Fan.boundarySubschemeComplexIso F inferInstance)

namespace TauCeti.Toric.FanEquiv

variable {N N' V V' : Type} [AddCommGroup N] [AddCommGroup N']
  [AddCommGroup V] [AddCommGroup V'] [Module ℝ V] [Module ℝ V']
  {i : N →+ V} {i' : N' →+ V'} {Φ : Fan i} {Ψ : Fan i'}
  (e : FanEquiv Φ Ψ) [h₀ : Nonempty Φ.cones] [h₁ : Nonempty Ψ.cones]
  (b : Module.Basis (Fin 2) ℤ N) (b' : Module.Basis (Fin 2) ℤ N')
  (hdet : ∀ x y, b'.detDualEquiv (e.latticeEquiv x) (e.latticeEquiv y) = b.detDualEquiv x y)

local notation "d₀" => Φ.boundarySubschemeComplexIso h₀
local notation "d₁" => Ψ.boundarySubschemeComplexIso h₁
local notation "fD" => (Iso.symm d₀ ≪≫ e.boundaryIso ℂ h₀ h₁ ≪≫ d₁)
local notation "center[" d "," b "," ρ "," c "]" =>
  comapEffectiveCartier (Iso.inv d) (Fan.Ray.internalCenter b ρ c)

include hdet in
/-- The ideals of corresponding determinant-coordinate centers have the same parameter
under restriction of the toric isomorphism to the boundary. -/
theorem comap_internalCenter_boundaryIso (ρ : Φ.Ray) (c : ℂˣ) :
    center[d₁,b',e.rayEquiv ρ,c].val.comap (fD).hom = center[d₀,b,ρ,c].val := by
  have hchar : (b'.detDualEquiv (e.rayEquiv ρ).primitiveGenerator).toAddMonoidHom.comp
      (e.latticeEquiv : N →+ N') = (b.detDualEquiv ρ.primitiveGenerator).toAddMonoidHom := by
    ext x
    simpa only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
      primitiveGenerator_rayEquiv, AddMonoidHom.coe_ofClass] using hdet ρ.primitiveGenerator x
  have h := e.comap_ker_binomialCenterOnBoundary_boundaryIso ℂ ρ
    ((Module.finrank_eq_card_basis b).trans (Fintype.card_fin 2))
    ((Module.finrank_eq_card_basis b').trans (Fintype.card_fin 2))
    (b.detDualEquiv_self _) (b'.detDualEquiv_self _) (ρ.surjective_detCharacter b)
    ((e.rayEquiv ρ).surjective_detCharacter b') c hchar
  rw [comapEffectiveCartier_val, comapEffectiveCartier_val, Iso.trans_hom, Iso.symm_hom,
    Iso.trans_hom, comap_comp, comap_comp, ← comap_comp _ (d₁).hom (d₁).inv, Iso.hom_inv_id,
    comap_id, Fan.Ray.internalCenter_val, Fan.Ray.internalCenter_val, h]

include hdet in
/-- A fan equivalence followed by translation identifies the corresponding center ideals
exactly when the target parameter times the translating character equals the source one. -/
theorem comap_internalCenter_toricIso_eq_iff (ρ : Φ.Ray)
    (χ : Multiplicative (N' →+ ℤ) →* ℂˣ) (c d : ℂˣ) :
    center[d₁,b',e.rayEquiv ρ,d].val.comap ((fD).hom ≫ (boundaryTranslationAt[Ψ,χ]).hom) =
        center[d₀,b,ρ,c].val ↔
      d * χ (ofAdd (b'.detDualEquiv (e.rayEquiv ρ).primitiveGenerator).toAddMonoidHom) = c := by
  let a := χ (ofAdd (b'.detDualEquiv (e.rayEquiv ρ).primitiveGenerator).toAddMonoidHom)
  have ht : center[d₁,b',e.rayEquiv ρ,d].val.comap (boundaryTranslationAt[Ψ,χ]).hom =
      center[d₁,b',e.rayEquiv ρ,d * a].val := by
    simpa only [a, mul_div_cancel_right] using
      (e.rayEquiv ρ).comap_internalCenter_boundaryTranslation_complexComparison b' χ (d * a)
  rw [comap_comp, ht, e.comap_internalCenter_boundaryIso b b' hdet]
  constructor
  · intro h
    apply (ρ.internalCenter_injective b)
    simpa only [comapEffectiveCartier_val, ← comap_comp, Iso.hom_inv_id, comap_id] using
      congrArg (fun I : (Φ.boundaryIdeal h₀).subscheme.IdealSheafData ↦ I.comap (d₀).hom) h
  · intro h
    rw [h]

variable {n : ℕ} (s : Fin n → Φ.Ray) (c : Fin n → ℂˣ)

local notation "P" => Fan.internalBlowupTower b s c
local notation "P'" => Fan.internalBlowupTower b' (e.rayEquiv ∘ s) c

include hdet in
/-- The unique lift of a determinant-preserving fan equivalence through the ordered
internal blowups commutes with the blowup projections and the strict boundary embeddings,
including when centers repeat. -/
theorem existsUnique_isLift_internalBlowupTower :
    ∃! g : (P).1 ≅ (P').1,
      IsLift (asIso e.toFanHom.algebraicMap) (P).2.toTower (P').2.toTower g ∧
        (P).2.boundaryι ≫ g.hom = (fD).hom ≫ (P').2.boundaryι := by
  let Matches (L : Σ Z, WithBoundary (Φ.boundaryIdeal h₀).subschemeι n Z)
      (R : Σ Z, WithBoundary (Ψ.boundaryIdeal h₁).subschemeι n Z) : Prop :=
    ∃! g : L.1 ≅ R.1, IsLift (asIso e.toFanHom.algebraicMap) L.2.toTower R.2.toTower g ∧
      L.2.boundaryι ≫ g.hom = (fD).hom ≫ R.2.boundaryι
  suffices Matches (P) (P') from this
  rw [Fan.internalBlowupTower_eq_alongBoundary, Fan.internalBlowupTower_eq_alongBoundary]
  have hD : (fD).hom ≫ (Ψ.boundaryIdeal h₁).subschemeι =
      (Φ.boundaryIdeal h₀).subschemeι ≫ e.toFanHom.algebraicMap := by
    simpa only [Iso.trans_hom, Iso.symm_hom, Category.assoc] using
      e.boundarySubschemeComplexIso_naturality h₀ h₁
  obtain ⟨g, hg, hb⟩ :=
    exists_isLift_alongBoundary (asIso e.toFanHom.algebraicMap) fD hD.symm
      (fun j ↦ center[d₀,b,s j,c j]) (fun j ↦ center[d₁,b',e.rayEquiv (s j),c j])
      (fun j ↦ e.comap_internalCenter_boundaryIso b b' hdet (s j) (c j))
  exact ⟨g, ⟨hg, hb⟩, fun _ h ↦ h.1.unique hg⟩

include hdet in
/-- Transporting the internal blowups after reindexing the centers gives an isomorphism
over the toric schemes that restricts to the fan equivalence on the strict boundaries.
The centers may repeat. -/
theorem exists_iso_reindex_transport_internalBlowupTower
    (σ : Equiv.Perm (Fin n)) :
    let A := Fan.internalBlowupTower b s c
    let B := Fan.internalBlowupTower b' (e.rayEquiv ∘ s ∘ σ) (c ∘ σ)
    ∃ f : A.1 ≅ B.1,
      f.hom ≫ B.2.toTower.toBase = A.2.toTower.toBase ≫ e.toFanHom.algebraicMap ∧
      B.2.boundaryι.ker.comap f.hom = A.2.boundaryι.ker ∧
      A.2.boundaryι ≫ f.hom = (fD).hom ≫ B.2.boundaryι := by
  dsimp only
  let A := Fan.internalBlowupTower b s c
  let B := Fan.internalBlowupTower b' (e.rayEquiv ∘ s ∘ σ) (c ∘ σ)
  obtain ⟨f, hf, hfB⟩ := Fan.exists_iso_internalBlowupTower_reindex b s c σ
  obtain ⟨f', ⟨hf', hf'B⟩, -⟩ :=
    e.existsUnique_isLift_internalBlowupTower b b' hdet (s ∘ σ) (c ∘ σ)
  have hstrict : A.2.boundaryι ≫ (f ≪≫ f').hom = (fD).hom ≫ B.2.boundaryι := by
    rw [Iso.trans_hom, ← Category.assoc, hfB, hf'B]
  refine ⟨f ≪≫ f', ?_, ?_, hstrict⟩
  · simpa only [← Category.assoc, hf, asIso_hom, Iso.trans_hom] using
      congrArg (f.hom ≫ ·) hf'.hom_toBase
  · have hk : (A.2.boundaryι ≫ (f ≪≫ f').hom).ker = B.2.boundaryι.ker := by
      rw [hstrict, Scheme.Hom.ker_comp_of_isIso]
    rw [← hk, Scheme.Hom.comap_ker_comp_of_isClosedImmersion]

end TauCeti.Toric.FanEquiv

namespace TauCeti.Toric.FanEquiv

universe u

variable (k : Type u) [Field k] {N N' : Type u} {V V' : Type*}
  [AddCommGroup N] [AddCommGroup N']
  [AddCommGroup V] [AddCommGroup V'] [Module ℝ V] [Module ℝ V']
  {i : N →+ V} {i' : N' →+ V'} {Φ : Fan i} {Ψ : Fan i'}
  (e : FanEquiv Φ Ψ) [h₀ : Nonempty Φ.cones] [h₁ : Nonempty Ψ.cones]
  (b : Module.Basis (Fin 2) ℤ N) (b' : Module.Basis (Fin 2) ℤ N')
  (hdet : ∀ x y, b'.detDualEquiv (e.latticeEquiv x) (e.latticeEquiv y) = b.detDualEquiv x y)

include hdet in
/-- The ideals of corresponding determinant-coordinate centers have the same parameter
under restriction of the toric isomorphism to the boundary. -/
theorem comap_internalCenter_finiteBoundaryIso (ρ : Φ.Ray) (c : kˣ) :
    ((e.rayEquiv ρ).internalCenter b' c).val.comap (e.boundaryIso k h₀ h₁).hom =
      (ρ.internalCenter b c).val := by
  rw [Fan.Ray.internalCenter_val, Fan.Ray.internalCenter_val]
  apply e.comap_ker_binomialCenterOnBoundary_boundaryIso k ρ
    ((Module.finrank_eq_card_basis b).trans (Fintype.card_fin 2))
    ((Module.finrank_eq_card_basis b').trans (Fintype.card_fin 2))
    (b.detDualEquiv_self _) (b'.detDualEquiv_self _) (ρ.surjective_detCharacter b)
    ((e.rayEquiv ρ).surjective_detCharacter b') c
  ext x
  simpa only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
    primitiveGenerator_rayEquiv, AddMonoidHom.coe_ofClass] using hdet ρ.primitiveGenerator x

variable {n : ℕ} (s : Fin n → Φ.Ray) (c : Fin n → kˣ)

local notation "P" => Fan.internalBlowupModel b s c
local notation "P'" => Fan.internalBlowupModel b' (e.rayEquiv ∘ s) c

include hdet in
/-- The unique lift of a determinant-preserving fan equivalence through the ordered
internal blowups commutes with the blowup projections and the strict boundary embeddings,
including when centers repeat. -/
theorem existsUnique_isLift_internalBlowupModel :
    ∃! g : (P).1 ≅ (P').1,
      IsLift (e.finiteFanSchemeIso k) (P).2.toTower (P').2.toTower g ∧
        (P).2.boundaryι ≫ g.hom = (e.boundaryIso k h₀ h₁).hom ≫ (P').2.boundaryι := by
  let Matches (L : Σ Z, WithBoundary (Φ.toricBoundaryIdeal k h₀).subschemeι n Z)
      (R : Σ Z, WithBoundary (Ψ.toricBoundaryIdeal k h₁).subschemeι n Z) : Prop :=
    ∃! g : L.1 ≅ R.1, IsLift (e.finiteFanSchemeIso k) L.2.toTower R.2.toTower g ∧
      L.2.boundaryι ≫ g.hom = (e.boundaryIso k h₀ h₁).hom ≫ R.2.boundaryι
  suffices Matches (P) (P') from this
  rw [Fan.internalBlowupModel_eq_alongBoundary, Fan.internalBlowupModel_eq_alongBoundary]
  obtain ⟨g, hg, hb⟩ :=
    exists_isLift_alongBoundary (e.finiteFanSchemeIso k) (e.boundaryIso k h₀ h₁)
      (by rw [e.finiteFanSchemeIso_hom k, e.boundaryIso_hom_subschemeι k])
      (fun j ↦ (s j).internalCenter b (c j))
      (fun j ↦ (e.rayEquiv (s j)).internalCenter b' (c j))
      (fun j ↦ e.comap_internalCenter_finiteBoundaryIso k b b' hdet (s j) (c j))
  exact ⟨g, ⟨hg, hb⟩, fun _ h ↦ h.1.unique hg⟩

include hdet in
/-- Transporting the internal blowups after reindexing the centers gives an isomorphism
over the toric schemes that restricts to the fan equivalence on the strict boundaries.
The centers may repeat. -/
theorem exists_iso_reindex_transport_internalBlowupModel
    (σ : Equiv.Perm (Fin n)) :
    let A := Fan.internalBlowupModel b s c
    let B := Fan.internalBlowupModel b' (e.rayEquiv ∘ s ∘ σ) (c ∘ σ)
    ∃ f : A.1 ≅ B.1,
      f.hom ≫ B.2.toTower.toBase = A.2.toTower.toBase ≫ e.toFanHom.finiteFanSchemeHom k ∧
      B.2.boundaryι.ker.comap f.hom = A.2.boundaryι.ker ∧
      A.2.boundaryι ≫ f.hom = (e.boundaryIso k h₀ h₁).hom ≫ B.2.boundaryι := by
  dsimp only
  let A := Fan.internalBlowupModel b s c
  let B := Fan.internalBlowupModel b' (e.rayEquiv ∘ s ∘ σ) (c ∘ σ)
  obtain ⟨f, hf, hfB⟩ := Fan.exists_iso_internalBlowupModel_reindex b s c σ
  obtain ⟨f', ⟨hf', hf'B⟩, -⟩ :=
    e.existsUnique_isLift_internalBlowupModel k b b' hdet (s ∘ σ) (c ∘ σ)
  have hstrict : A.2.boundaryι ≫ (f ≪≫ f').hom = (e.boundaryIso k h₀ h₁).hom ≫ B.2.boundaryι := by
    rw [Iso.trans_hom, ← Category.assoc, hfB, hf'B]
  refine ⟨f ≪≫ f', ?_, ?_, hstrict⟩
  · simpa only [← Category.assoc, hf, Iso.trans_hom, finiteFanSchemeIso_hom k] using
      congrArg (f.hom ≫ ·) hf'.hom_toBase
  · have hk : (A.2.boundaryι ≫ (f ≪≫ f').hom).ker = B.2.boundaryι.ker := by
      rw [hstrict, Scheme.Hom.ker_comp_of_isIso]
    rw [← hk, Scheme.Hom.comap_ker_comp_of_isClosedImmersion]

end TauCeti.Toric.FanEquiv
