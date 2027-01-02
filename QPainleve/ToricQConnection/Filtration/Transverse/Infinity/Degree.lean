/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Transverse.Infinity.Twist
public import QPainleve.ToricQConnection.Filtration.Transverse.Stability
import QPainleve.ToricQConnection.Filtration.Transverse.Degree

/-! # The transverse index at the infinity-shifted cut -/

public section

open CategoryTheory MonoidalCategory Module Submodule
open AlgebraicGeometry LaurentPolynomial TauCeti
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.projectiveLine
open scoped TorusAtZero

universe u

namespace QPainleve.IntegralTorus

variable {ι : Type*} [Finite ι] {R M : Type u} [Field R]
    [AddCommGroup M] [Module R M] {q : Rˣ}
    {P : ι → ℤ → Submodule R M} {d : ι → ℤ}
    (ha : ∀ i, Antitone (P i)) (hex : ∀ i, ⨆ n, P i n = ⊤)
    (hD : Function.Surjective (filtrationDiagonal P d))
    [Module.Finite R (intersectionStep P d)]
    (hq : ∀ n : ℕ, 0 < n → IsUnit ((q : R) ^ n - 1))

variable {N : Type*} [AddCommGroup N] [Module.Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {v : ι → N} (he : ∀ i, IsRayEquivariant a (v i) (P i))
    (hu : ∀ i, IsPrimitive (v i))
    (hf : ∀ i, Module.Finite R ((P i 0).Subquotient (P i 1)))
    {x : Dual ℤ N} (hx : IsPrimitive x) (hb : ∀ i, x (v i) ≠ 0) (c : ι → ℤ)

local notation "E(" l ")" => transverseBundle ha hex hD hq he hu hf
  (fun _ ↦ Module.Projective.of_free) hx hb l
local notation "opX" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom a))
  (Orientation.projectionX o h q x)
local notation "act" => Module.compHom M (AlgHom.toRingHom (laurentEval (R := R) opX))

open FiniteLocallyFreeSheaf PolynomialLattices

variable (n : ℤ) {w : N} (hw : x w = 1) (S : InvariantSubmodule a)

local notation "c'" => twistCut (fun i ↦ x (v i)) c 0 n
local notation "hB" => rank_rationalInfinityLine R q (0 + n) (genericPoint (projectiveLine R))
local notation "G" => genericFiber (projectiveLine R)
local notation "W(" l ")" =>
  Subtype.val (transverseInvariantOrderIso ha hex hD hq he hu hf hx hb l hw S)
local notation "T" => genericFiberTensorOrderIso E(c) hB
local notation "τ" => transverseInfinityIso ha hex hD hq he hu hf hx hb c n

/-- The subspace obtained by localization after shifting the negative
bounds is the image of the twisted subspace under the infinity comparison. -/
theorem map_transverseInvariantOrderIso_twistCut :
    ((T) W(c)).map ((G).map (τ).hom).hom.hom = W(c') := by
  let := act
  rw [genericFiberTensorOrderIso_apply hB _ (rationalInfinityFrame R q (0 + n)),
    transverseInvariantOrderIso_apply, transverseInvariantOrderIso_apply,
    Submodule.map_span, Submodule.map_span, Set.image_image, Set.image_image]
  congr 1
  apply Set.image_congr
  intro m _
  exact genericFiber_map_transverseInfinityIso_hom ha hex hD hq he hu hf hx hb c n m

local notation "hX" => le_of_eq (Scheme.IsCurveOver.topologicalKrullDim_eq_one
  (X := projectiveLine R) R)
local notation "K" => Scheme.functionField (projectiveLine R)
local notation "sat(" l ")" => FiniteLocallyFreeSheaf.saturatedSubbundle E(l) W(l) hX

local notation "Jₙ" => RationalDifferenceConnection.bundle (rationalInfinityLine R q (0 + n))
local notation "ιₛ(" l ")" => FiniteLocallyFreeSheaf.saturatedSubbundleι E(l) W(l) hX

local instance : IsIso (τ).hom.hom :=
  inferInstanceAs (IsIso ((Scheme.Modules.isFiniteLocallyFree (projectiveLine R)).ι.map (τ).hom))

/-- The comparison restricts to the saturated subbundles themselves,
with the original inclusion on the common torus. -/
noncomputable def transverseSaturatedInfinityIso :
    (Jₙ ⊗ sat(c)).obj ≅ (sat(c')).obj := by
  have : Mono ((Jₙ ⊗ E(c)).saturatedSubbundleι
      (LinearMap.range ((G).map (Jₙ ◁ ιₛ(c))).hom.hom) hX ≫ (τ).hom).hom := by
    rw [ObjectProperty.FullSubcategory.comp_hom]
    exact mono_comp _ _
  exact whiskerLeftSaturatedIso hX W(c) Jₙ ≪≫
    isoSaturatedSubbundle hX
      ((Jₙ ⊗ E(c)).saturatedSubbundleι _ hX ≫ (τ).hom)
      (affineRange_saturatedSubbundleι_comp _ hX (τ).hom) ≪≫
    eqToIso (congrArg (fun W ↦ (E(c').saturatedSubbundle W hX).obj)
      (by
        rw [← genericFiberTensorOrderIso_eq_range hX W(c) hB]
        exact map_transverseInvariantOrderIso_twistCut ha hex hD hq he hu hf hx hb c n hw S))

local notation "ψ" => transverseSaturatedInfinityIso ha hex hD hq he hu hf hx hb c n hw S

private theorem eqToHom_saturatedSubbundleι {E : FiniteLocallyFreeSheaf (projectiveLine R)}
    {W₁ W₂ : Submodule K ((G).obj E).obj} (hW : W₁ = W₂) :
    eqToHom (congrArg (fun W ↦ (E.saturatedSubbundle W hX).obj) hW) ≫
        (E.saturatedSubbundleι W₂ hX).hom =
      (E.saturatedSubbundleι W₁ hX).hom := by
  subst hW
  exact Category.id_comp _

@[reassoc (attr := simp↓)]
theorem transverseSaturatedInfinityIso_hom_comp_ι :
    (ψ).hom ≫ (ιₛ(c')).hom = (Jₙ ◁ ιₛ(c)).hom ≫ (τ).hom.hom := by
  rw [transverseSaturatedInfinityIso, Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc,
    eqToIso.hom, eqToHom_saturatedSubbundleι (by
      rw [← genericFiberTensorOrderIso_eq_range hX W(c) hB]
      exact map_transverseInvariantOrderIso_twistCut ha hex hD hq he hu hf hx hb c n hw S),
    isoSaturatedSubbundle_hom_comp_ι, ObjectProperty.FullSubcategory.comp_hom,
    whiskerLeftSaturatedIso_hom_comp_ι_assoc]

@[reassoc (attr := simp↓)]
theorem transverseSaturatedInfinityIso_inv_comp_ι :
    (ψ).inv ≫ (Jₙ ◁ ιₛ(c)).hom = (ιₛ(c')).hom ≫ (τ).inv.hom := by
  rw [Iso.inv_comp_eq, ← Category.assoc, transverseSaturatedInfinityIso_hom_comp_ι,
    Category.assoc, ← ObjectProperty.FullSubcategory.comp_hom, Iso.hom_inv_id,
    ObjectProperty.FullSubcategory.id_hom, Category.comp_id]

/-- The change of saturated degree at infinity depends only on the
rational dimension and the order of the twist. Rays may repeat. -/
theorem degree_saturatedSubbundle_transverseInvariantOrderIso_twistCut :
    FiniteLocallyFreeSheaf.degree R sat(c') =
      FiniteLocallyFreeSheaf.degree R sat(c) + (finrank K ↥(W(c)) : ℤ) * n := by
  rw [← map_transverseInvariantOrderIso_twistCut ha hex hD hq he hu hf hx hb c n hw S,
    degree_saturatedSubbundle_map_of_isIso, degree_saturatedSubbundle_genericFiberTensorOrderIso,
    degree_rationalInfinityLine, zero_add]

local notation "l₁" => twistCut (fun i ↦ x (v i)) c 0 1
local notation "C(" l ")" => transverseRationalConnection ha hex hD hq he hu hf hx hb l hw
local notation "φ" => transverseRationalInfinityIso ha hex hD hq he hu hf hx hb c 1 hw
local notation "J" => rationalInfinityLine R q 1
local notation "hr" => rank_rationalInfinityLine R q 1 (genericPoint (projectiveLine R))
local notation "A" => fun i ↦ P i (c i)

/-- The original index is the degree of the bundle obtained directly
from the shifted bounds, without choosing an auxiliary line. -/
theorem index_filtrationDiagonal_eq_degree_twistCut :
    (filtrationDiagonal P c).index = FiniteLocallyFreeSheaf.degree R E(l₁) := by
  rw [index_filtrationDiagonal_eq_degree ha hex hD hq he hu hf hx hb c]
  exact FiniteLocallyFreeSheaf.degree_congr R
    ((β_ _ _) ≪≫ transverseTwistIso ha hex hD hq he hu hf (fun _ ↦ inferInstance) hx hb c 0 1)

open AlgebraicGeometry.Scheme.Modules

local notation "𝒪₋₁" => Proj.twistingSheaf
  (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (-1)

/-- Undoing one period at infinity after saturation recovers the
saturation at the original bounds. -/
theorem nonempty_iso_transverseSaturatedInfinityTwistDown :
    Nonempty ((sat(l₁)).obj ⊗ 𝒪₋₁ ≅ (sat(c)).obj) := by
  let i := β_ (rationalInfinityLine R q (0 + -1)).bundle sat(l₁) ≪≫
    eqToIso (congrArg (sat(l₁) ⊗ ·) (rationalInfinityLine_bundle R q (0 + -1)))
  have e := ((Scheme.Modules.isFiniteLocallyFree (projectiveLine R)).ι.mapIso i).symm ≪≫
    transverseSaturatedInfinityIso ha hex hD hq he hu hf hx hb l₁ (-1) hw S
  have hc : twistCut (fun i ↦ x (v i)) l₁ 0 (-1) = c := by
    rw [twistCut_add, zero_add, add_neg_cancel, twistCut_zero_zero]
  rw [hc] at e
  simp only [zero_add] at e
  exact ⟨e⟩

variable (hv : Function.Injective v)

include hv in
/-- Each invariant submodule has finite defects at the original bounds.
Its index is the saturated degree for the localized subspace at the
shifted bounds, including the zero and whole submodules. -/
theorem finite_and_diagonalIndex_eq_degree_twistCut :
    let b := LinearMap.pi fun i ↦ ((P i (c i)).comap S.val.subtype).mkQ
    Module.Finite R (LinearMap.ker b) ∧
    Module.Finite R ((∀ i, S.val ⧸ (P i (c i)).comap S.val.subtype) ⧸ LinearMap.range b) ∧
    diagonalIndex A S.val = eulerCharBelow R (projectiveLine R) ((sat(l₁)).obj ⊗ 𝒪₋₁) 2 ∧
    diagonalIndex A S.val = FiniteLocallyFreeSheaf.degree R sat(l₁) := by
  obtain ⟨hk, hc, -⟩ :=
    finite_and_diagonalIndex_eq_degree_transverse ha hex hD hq he hu hf hx hb c hw hv S
  obtain ⟨i⟩ :=
    nonempty_iso_transverseSaturatedInfinityTwistDown ha hex hD hq he hu hf hx hb c hw S
  refine ⟨hk, hc, ?_, ?_⟩
  · rw [eulerCharBelow_congr R i]
    exact diagonalIndex_eq_eulerCharBelow_transverse ha hex hD hq he hu hf hx hb c hw hv S
  rw [degree_saturatedSubbundle_transverseInvariantOrderIso_twistCut, mul_one]
  exact diagonalIndex_eq_degree_add_finrank_transverse ha hex hD hq he hu hf hx hb c hw hv S

include hv in
/-- Index stability is the invariant degree test on the rational
connection assembled using the shifted bounds. -/
theorem isIndexStable_iff_hasNonpositiveInvariantDegrees_twistCut :
    IsIndexStable a A ↔ (C(l₁)).HasNonpositiveInvariantDegrees R hX := by
  rw [isIndexStable_iff_hasNonpositiveInvariantDegrees_transverse ha hex hD hq he hu hf
    hx hb c hw hv J hr (degree_rationalInfinityLine 1 R q)]
  exact RationalDifferenceConnection.hasNonpositiveInvariantDegrees_iff_of_iso R hX φ

end QPainleve.IntegralTorus
