/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Fan.Boundary.Component
public import QPainleve.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
public import QPainleve.LinearAlgebra.Determinant.Dual

import QPainleve.AlgebraicGeometry.Morphisms.Smooth.Regular
import QPainleve.AlgebraicGeometry.IdealSheaf.BaseChange
import QPainleve.AlgebraicGeometry.IdealSheaf.ResidueField
import TauCeti.AlgebraicGeometry.IdealSheaf.Section
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap

/-!
# Internal centers on toric boundaries

An ordered basis of the rank-two lattice determines a primitive determinant character
for each ray. Over a reduced coefficient ring the binomial sections define Cartier ideals
on the reduced boundary. Over a field their supports in any closed embedding are disjoint
exactly when the ray or the parameter differs.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData

namespace TauCeti.Toric.Fan

universe u

variable {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ : Fan i}

variable {k : Type u} (b : Module.Basis (Fin 2) ℤ N)

local notation "rankTwo" => (Eq.trans (Module.finrank_eq_card_basis b) (Fintype.card_fin 2))

/-- Changing the lattice basis preserves a binomial section up to inverting its parameter:
its primitive determinant character changes at most by a sign. -/
theorem Ray.exists_binomialCenter_eq_of_basis [CommRing k] (ρ : Φ.Ray)
    (d : Module.Basis (Fin 2) ℤ N) (c : kˣ) :
    ∃ a : kˣ,
      ρ.binomialCenter rankTwo (b.detDualEquiv_self ρ.primitiveGenerator)
          (ρ.surjective_detCharacter b) a =
        ρ.binomialCenter rankTwo (d.detDualEquiv_self ρ.primitiveGenerator)
          (ρ.surjective_detCharacter d) c := by
  let v := ρ.primitiveGenerator
  let χ := (b.detDualEquiv v).toAddMonoidHom
  have transfer (m : N →+ ℤ) (hm : m v = 0) (hs : Function.Surjective m)
      (h : m = χ ∨ m = -χ) : ∃ a : kˣ,
      ρ.binomialCenter rankTwo (b.detDualEquiv_self v) (ρ.surjective_detCharacter b) a =
        ρ.binomialCenter rankTwo hm hs c := by
    rcases h with rfl | rfl
    · exact ⟨c, rfl⟩
    · refine ⟨c⁻¹, ?_⟩
      simpa only [inv_inv] using (ρ.binomialCenter_neg_inv rankTwo (b.detDualEquiv_self v)
        (ρ.surjective_detCharacter b) c⁻¹).symm
  apply transfer
  have hdet := d.det.eq_smul_basis_det b
  rcases Int.isUnit_eq_one_or (d.isUnit_det b) with h | h
  · left
    rw [h, one_smul] at hdet
    ext x
    change d.detDualEquiv v x = b.detDualEquiv v x
    simp only [Module.Basis.detDualEquiv_apply]
    exact congrArg (fun f ↦ f ![v, x]) hdet
  · right
    rw [h, neg_one_smul] at hdet
    ext x
    change d.detDualEquiv v x = -b.detDualEquiv v x
    simp only [Module.Basis.detDualEquiv_apply]
    exact congrArg (fun f ↦ f ![v, x]) hdet

variable [h₀ : Nonempty Φ.cones]

local notation "boundary" => Φ.toricBoundaryIdeal k h₀
local notation "χ(" ρ ")" => LinearMap.toAddMonoidHom (b.detDualEquiv (Ray.primitiveGenerator ρ))

section ReducedBase

variable [CommRing k] [_root_.IsReduced k]

/-- The Cartier ideal on the reduced boundary with orbit coordinate `z^v = -c⁻¹`,
where the character `z^v` has exponent `det(v, ·)` for the ray generator `v`. -/
def Ray.internalCenter (ρ : Φ.Ray) (c : kˣ) :
    {J : (boundary).subscheme.IdealSheafData // J.IsEffectiveCartier} :=
  ⟨(ρ.binomialCenterOnBoundary rankTwo (m := χ(ρ)) (b.detDualEquiv_self _)
      (ρ.surjective_detCharacter b) c).ker,
    ρ.isEffectiveCartier_ker_binomialCenterOnBoundary rankTwo (b.detDualEquiv_self _)
      (ρ.surjective_detCharacter b) c⟩

@[simp]
theorem Ray.internalCenter_val (ρ : Φ.Ray) (c : kˣ) :
    (ρ.internalCenter b c).val =
      (ρ.binomialCenterOnBoundary rankTwo (m := χ(ρ)) (b.detDualEquiv_self _)
        (ρ.surjective_detCharacter b) c).ker := (rfl)

/-- On an isomorphic boundary the transported center ideal is the kernel of the
transported binomial section. -/
theorem Ray.comapEffectiveCartier_internalCenter_val (ρ : Φ.Ray) (c : kˣ)
    {Y : Scheme.{u}} (e : (boundary).subscheme ≅ Y) :
    (comapEffectiveCartier e.inv (ρ.internalCenter b c)).val =
      (ρ.binomialCenterOnBoundary rankTwo (m := χ(ρ)) (b.detDualEquiv_self _)
        (ρ.surjective_detCharacter b) c ≫ e.hom).ker := by
  rw [comapEffectiveCartier_val, ← map_hom_eq_comap_inv, Ray.internalCenter_val, map_ker]

/-- Reversing the ordered basis and inverting the parameter gives the same Cartier
center on the reduced boundary. -/
@[simp]
theorem Ray.internalCenter_reindex_swap (ρ : Φ.Ray) (c : kˣ) :
    ρ.internalCenter (b.reindex (Equiv.swap 0 1)) c⁻¹ = ρ.internalCenter b c := by
  apply Subtype.ext
  simp only [internalCenter_val]
  have hχ :
      ((b.reindex (Equiv.swap 0 1)).detDualEquiv ρ.primitiveGenerator).toAddMonoidHom =
        -χ(ρ) := by
    ext x
    simp
  -- Generalize the orbit character so its vanishing and surjectivity proofs transport with it.
  have h (m : N →+ ℤ) (hm : m = -χ(ρ))
      (hz : m ρ.primitiveGenerator = 0) (hs : Function.Surjective m) :
      ρ.binomialCenterOnBoundary rankTwo hz hs c⁻¹ =
        ρ.binomialCenterOnBoundary rankTwo (m := χ(ρ)) (b.detDualEquiv_self _)
          (ρ.surjective_detCharacter b) c := by
    subst m
    exact ρ.binomialCenterOnBoundary_neg_inv rankTwo (b.detDualEquiv_self _)
      (ρ.surjective_detCharacter b) c
  exact congrArg Scheme.Hom.ker (h _ hχ _ _)

/-- In the original fan scheme, the center ideal is the kernel of the binomial point
in the primitive determinant character. -/
theorem Ray.map_internalCenter_subschemeι (ρ : Φ.Ray) (c : kˣ) :
    (ρ.internalCenter b c).val.map (boundary).subschemeι =
      (ρ.binomialCenter rankTwo (m := χ(ρ)) (b.detDualEquiv_self _)
        (ρ.surjective_detCharacter b) c).ker := by
  rw [Ray.internalCenter_val, Scheme.IdealSheafData.map_ker]
  exact congrArg Scheme.Hom.ker (ρ.binomialCenterOnBoundary_comp_subschemeι rankTwo
    (m := χ(ρ)) (b.detDualEquiv_self _) (ρ.surjective_detCharacter b) c)

/-- A change of lattice basis can be absorbed into the parameter of the same
Cartier center on the toric boundary. -/
theorem Ray.exists_internalCenter_eq_of_basis (ρ : Φ.Ray)
    (d : Module.Basis (Fin 2) ℤ N) (c : kˣ) :
    ∃ a : kˣ, ρ.internalCenter b a = ρ.internalCenter d c := by
  obtain ⟨a, ha⟩ := ρ.exists_binomialCenter_eq_of_basis b d c
  refine ⟨a, Subtype.ext ?_⟩
  let ι := (Φ.toricBoundaryIdeal k h₀).subschemeι
  have hpoint (e : Module.Basis (Fin 2) ℤ N) (u : kˣ) :
      let h := e.detDualEquiv_self ρ.primitiveGenerator
      let hs := ρ.surjective_detCharacter e
      ρ.binomialCenterOnBoundary rankTwo h hs u ≫ ι = ρ.binomialCenter rankTwo h hs u :=
    ρ.binomialCenterOnBoundary_comp_subschemeι _ _ _ _
  simp only [Ray.internalCenter_val]
  apply congrArg Scheme.Hom.ker
  apply (cancel_mono ι).mp
  rw [hpoint, hpoint]
  exact ha

/-- The internal center ideal on a fixed ray determines its parameter. -/
theorem Ray.internalCenter_injective (ρ : Φ.Ray) :
    Function.Injective (fun c : kˣ ↦ (ρ.internalCenter b c).val) := by
  intro c d h
  have hker := congrArg (fun J ↦ Scheme.IdealSheafData.map J (boundary).subschemeι) h
  rw [ρ.map_internalCenter_subschemeι, ρ.map_internalCenter_subschemeι] at hker
  let hc := b.detDualEquiv_self ρ.primitiveGenerator
  let hp := ρ.surjective_detCharacter b
  exact ρ.binomialCenter_injective k rankTwo hc hp
    (((ρ.binomialCenter rankTwo hc hp c).ker_eq_ker_iff_of_comp_eq_id
      (ρ.binomialCenter rankTwo hc hp d) (ρ.binomialCenter_comp_structureMap _ _ _ _)
      (ρ.binomialCenter_comp_structureMap _ _ _ _)).mp hker)

end ReducedBase

/-- The reduced toric boundary has a regular stalk at each binomial center. -/
theorem Ray.isRegularLocalRing_stalk_of_mem_support_internalCenter [CommRing k] [IsRegularRing k]
    (ρ : Φ.Ray) (c : kˣ)
    {p : (boundary).subscheme} (hp : p ∈ (ρ.internalCenter b c).val.support) :
    IsRegularLocalRing ((boundary).subscheme.presheaf.stalk p) := by
  let z := ρ.binomialCenterOnBoundary rankTwo (b.detDualEquiv_self ρ.primitiveGenerator)
    (ρ.surjective_detCharacter b) c
  have : IsClosedImmersion z := ρ.isClosedImmersion_binomialCenterOnBoundary rankTwo _ _ c
  have hz : p ∈ Set.range z := by
    rwa [Ray.internalCenter_val, ← SetLike.mem_coe, Scheme.Hom.support_ker,
      z.isClosedEmbedding.isClosed_range.closure_eq] at hp
  have hs := ρ.range_binomialCenterOnBoundary_subset_smoothLocus (k := k) rankTwo
    (b.detDualEquiv_self _) (ρ.surjective_detCharacter b) c hz
  exact Scheme.Hom.isRegularLocalRing_stalk_of_mem_smoothLocus _ hs

/-- An internal center restricts to an effective Cartier ideal on every ray divisor. -/
theorem Ray.isEffectiveCartier_comap_internalCenter [CommRing k] [IsDomain k] [IsNoetherianRing k]
    (ρ : Φ.Ray) (c : kˣ)
    (hΦ : Φ.IsRegular) (τ : Φ.Ray) :
    ((ρ.internalCenter b c).val.comap (τ.rayDivisorToBoundary k hΦ)).IsEffectiveCartier := by
  rw [Ray.internalCenter_val]
  exact ρ.isEffectiveCartier_comap_ker_binomialCenterOnBoundary k hΦ rankTwo
    (b.detDualEquiv_self _) (ρ.surjective_detCharacter b) c τ

variable [Field k]

/-- A binomial center is the reduced ideal of a closed point in the smooth
locus of the toric boundary. -/
theorem Ray.exists_closedPoint_formallySmooth_internalCenter (ρ : Φ.Ray) (c : kˣ) :
    ∃ p : (boundary).subscheme, IsClosed ({p} : Set (boundary).subscheme) ∧
      (((boundary).subschemeι ≫ Φ.finiteFanSchemeToSpec k).stalkMap p).hom.FormallySmooth ∧
      (ρ.internalCenter b c).val = ((boundary).subscheme.fromSpecResidueField p).ker := by
  let z := ρ.binomialCenterOnBoundary rankTwo (b.detDualEquiv_self ρ.primitiveGenerator)
    (ρ.surjective_detCharacter b) c
  have : IsClosedImmersion z := ρ.isClosedImmersion_binomialCenterOnBoundary rankTwo _ _ c
  obtain ⟨p, hp, hi⟩ := ρ.exists_closedPoint_ker_binomialCenterOnBoundary rankTwo
    (b.detDualEquiv_self _) (ρ.surjective_detCharacter b) c
  refine ⟨p, hp, ?_, (ρ.internalCenter_val b c).trans hi⟩
  have hzp : p ∈ Set.range z := by
    rw [← z.isClosedEmbedding.isClosed_range.closure_eq, ← z.support_ker, hi,
      Scheme.support_ker_fromSpecResidueField_of_isClosed hp]
    exact Set.mem_singleton _
  have hs := ρ.range_binomialCenterOnBoundary_subset_smoothLocus (k := k) rankTwo
    (b.detDualEquiv_self _) (ρ.surjective_detCharacter b) c hzp
  rw [← Φ.finiteFanScheme_over k, ← over_eq_subschemeι_comp]
  exact Scheme.Hom.mem_smoothLocus.mp hs

/-- Two ordered inputs give disjoint center supports on any embedded copy of the boundary
exactly when the ray or the parameter differs. In particular the test also applies on a
strict transform after any of the preceding internal blowups. -/
theorem disjoint_support_map_internalCenter_iff {Y : Scheme.{u}}
    (j : (boundary).subscheme ⟶ Y) [IsClosedImmersion j] (ρ τ : Φ.Ray) (c d : kˣ) :
    Disjoint (((ρ.internalCenter b c).val.map j).support : Set Y)
      (((τ.internalCenter b d).val.map j).support : Set Y) ↔ (ρ, c) ≠ (τ, d) := by
  let pt : Spec (.of k) := IsLocalRing.closedPoint k
  let center (ρ : Φ.Ray) (c : kˣ) :=
    ρ.binomialCenterOnBoundary rankTwo (m := χ(ρ)) (b.detDualEquiv_self _)
      (ρ.surjective_detCharacter b) c
  have hsupport (ρ : Φ.Ray) (c : kˣ) :
      (((ρ.internalCenter b c).val.map j).support : Set Y) = {j (center ρ c pt)} := by
    have : IsClosedImmersion (center ρ c) :=
      ρ.isClosedImmersion_binomialCenterOnBoundary rankTwo (b.detDualEquiv_self _)
        (ρ.surjective_detCharacter b) c
    rw [Ray.internalCenter_val, Scheme.IdealSheafData.map_ker, Scheme.Hom.support_ker,
      (center ρ c ≫ j).isClosedEmbedding.isClosed_range.closure_eq]
    exact Set.range_eq_singleton fun x ↦ congrArg (center ρ c ≫ j) (Subsingleton.elim x pt)
  rw [hsupport, hsupport, Set.disjoint_singleton, j.isClosedEmbedding.injective.ne_iff]
  apply not_congr
  constructor
  · intro h
    let p (ρ : Φ.Ray) (c : kˣ) :=
      ρ.binomialCenter rankTwo (m := χ(ρ)) (b.detDualEquiv_self _)
        (ρ.surjective_detCharacter b) c
    have hpc (ρ : Φ.Ray) (c : kˣ) : p ρ c pt = (boundary).subschemeι (center ρ c pt) :=
      congrArg (fun f : Spec (.of k) ⟶ (Φ.finiteFanScheme k) ↦ f pt)
        (ρ.binomialCenterOnBoundary_comp_subschemeι rankTwo (b.detDualEquiv_self _)
          (ρ.surjective_detCharacter b) c).symm
    have hpt : p ρ c pt = p τ d pt := by rw [hpc, hpc, h]
    have hker : (p ρ c).ker = (p τ d).ker :=
      (p ρ c).ker_eq_ker_fromSpecResidueField.trans
        ((congrArg (fun x ↦ ((Φ.finiteFanScheme k).fromSpecResidueField x).ker) hpt).trans
        (p τ d).ker_eq_ker_fromSpecResidueField.symm)
    have he : p ρ c = p τ d :=
      ((p ρ c).ker_eq_ker_iff_of_comp_eq_id (p τ d)
        (ρ.binomialCenter_comp_structureMap _ _ _ _)
        (τ.binomialCenter_comp_structureMap _ _ _ _)).mp hker
    have hρ := ρ.eq_of_binomialCenter_eq rankTwo (b.detDualEquiv_self _)
      (ρ.surjective_detCharacter b) c (b.detDualEquiv_self _)
      (τ.surjective_detCharacter b) d he
    subst τ
    exact Prod.ext rfl (ρ.binomialCenter_injective k _ _ _ he)
  · intro h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rfl

/-- Transport a closed center and its reduced ideal across an identification of the
toric boundary. -/
theorem Ray.exists_closedPoint_internalCenter_of_iso (ρ : Φ.Ray) (c : kˣ)
    {Y : Scheme.{u}} (e : (boundary).subscheme ≅ Y) :
    ∃ p : Y, IsClosed ({p} : Set Y) ∧
      ((ρ.internalCenter b c).val.comap e.inv) = (Y.fromSpecResidueField p).ker := by
  obtain ⟨q, hq, -, hker⟩ := ρ.exists_closedPoint_formallySmooth_internalCenter b c
  rw [← map_hom_eq_comap_inv]
  exact ⟨e.hom q, e.hom.isClosed_and_map_eq_ker_fromSpecResidueField hq hker⟩

/-- An isomorphism over the field transports the internal center to a smooth closed point. -/
theorem Ray.exists_closedPoint_formallySmooth_internalCenter_of_iso (ρ : Φ.Ray) (c : kˣ)
    {Y : Scheme.{u}} [Y.Over (Spec (.of k))] (e : (boundary).subscheme ≅ Y)
    [e.hom.IsOver (Spec (.of k))] :
    ∃ p : Y, IsClosed ({p} : Set Y) ∧ ((Y ↘ Spec (.of k)).stalkMap p).hom.FormallySmooth ∧
      (ρ.internalCenter b c).val.comap e.inv = (Y.fromSpecResidueField p).ker := by
  obtain ⟨q, hq, hs, hI⟩ := ρ.exists_closedPoint_formallySmooth_internalCenter b c
  obtain ⟨hp, hJ⟩ := e.hom.isClosed_and_map_eq_ker_fromSpecResidueField hq hI
  refine ⟨e.hom q, hp, ?_, (map_hom_eq_comap_inv _ e).symm.trans hJ⟩
  apply (RingHom.FormallySmooth.respectsIso.stalkMap_comp_isOpenImmersion_iff _ _ _).mp
  rwa [comp_over, over_eq_subschemeι_comp, Φ.finiteFanScheme_over k]

end TauCeti.Toric.Fan
