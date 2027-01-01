/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Opposite.Index.Saturation
public import QPainleve.AlgebraicGeometry.DifferenceConnection.LineTwist
import QPainleve.LinearAlgebra.Orientation.Primitive
import TauCeti.AlgebraicGeometry.VectorBundle.Saturated.Degree

/-! # Index-one stability and the degree condition on a twisted connection -/

public section

open scoped nonZeroDivisors
open CategoryTheory MonoidalCategory MonoidalLeftAction AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open Module Function Submodule Multiplicative TauCeti TwistedMonoidAlgebra LaurentPolynomial
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

namespace QPainleve.IntegralTorus

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.sectionsBaseModule

variable {ι N : Type*} [AddCommGroup N] [Module.Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {K : Type u} [Field K] {q : Kˣ} {M : Type*}
    [AddCommGroup M] [Module K M] {a : OrientedTorus o h q →ₐ[K] Module.End K M}
    {v : ι → N} {P : ι → ℤ → Submodule K M}
    (ha : ∀ i, Antitone (P i)) (he : ∀ i, IsRayEquivariant a (v i) (P i))
    (hex : ∀ i, ⨆ j, P i j = ⊤)
    (hp : ∀ i, ∃ d : Dual ℤ N, d (v i) = 1)
    (hf : ∀ i, Module.Finite K ((P i 0).Subquotient (P i 1)))
    {x : Dual ℤ N} {w : N} (hw : x w = 1)
    {σ : projectiveLine K ≅ projectiveLine K}
    {E : RationalDifferenceConnection σ}
    {U V : (projectiveLine K).Opens} [Nonempty (U ⊓ V : (projectiveLine K).Opens)]
    (hUV : U ⊔ V = ⊤) (hU : IsAffineOpen U) (hV : IsAffineOpen V)

local notation "B" => Function.extend v P (fun _ ↦ ⊤)
local notation "z" => o.transverse h x
local notation "H" => (B z 0 ⊓ B (-z) 0 : Submodule K M)
local notation "κ" => {i // x (v i) ≠ 0}
local notation "Q" => (fun i : κ ↦ P (Subtype.val i) 0)
local notation "P¹" => projectiveLine K
local notation "hX" => le_of_eq (Scheme.IsCurveOver.topologicalKrullDim_eq_one
  (X := projectiveLine K) K)

include ha he hex hp hf hw hUV hU hV

variable [Module K[T;T⁻¹] M] [IsScalarTower K K[T;T⁻¹] M]
    (hx : Algebra.lsmul K K M (T 1 : K[T;T⁻¹]) = a (of (ofAdd x)))
    [Algebra K[T;T⁻¹] (projectiveLine K).functionField]
    [IsLocalization K[T;T⁻¹]⁰ (projectiveLine K).functionField]
    [Module K[T;T⁻¹] ((genericFiber (projectiveLine K)).obj E.bundle).obj]
    [IsScalarTower K[T;T⁻¹] (projectiveLine K).functionField
      ((genericFiber (projectiveLine K)).obj E.bundle).obj]
    (f : M →ₗ[K[T;T⁻¹]] ((genericFiber (projectiveLine K)).obj E.bundle).obj)
    [IsLocalizedModule K[T;T⁻¹]⁰ f] [Finite ι] (hv : Injective v)
    (hg : Semiconj f (a (of (ofAdd (o.intersectionForm w)))) E.toFrobeniusModule.obj.frobenius)

variable
    (e : (Function.extend v P (fun _ ↦ ⊤) (o.transverse h x) 0 ⊓
      Function.extend v P (fun _ ↦ ⊤) (-o.transverse h x) 0 : Submodule K M) ≃ₗ[K]
        Γ(E.bundle.obj, U ⊓ V))
    (hl : ∀ y : (Function.extend v P (fun _ ↦ ⊤) (o.transverse h x) 0 ⊓
      Function.extend v P (fun _ ↦ ⊤) (-o.transverse h x) 0 : Submodule K M),
      (∀ i : {i // x (v i) ≠ 0}, 0 < x (v i.val) → y.val ∈ P i.val 0) ↔
      e y ∈ LinearMap.range (sectionsRestrictionLinear E.bundle.obj
        (homOfLE (inf_le_left : U ⊓ V ≤ U))))
    (hr : ∀ y : (Function.extend v P (fun _ ↦ ⊤) (o.transverse h x) 0 ⊓
      Function.extend v P (fun _ ↦ ⊤) (-o.transverse h x) 0 : Submodule K M),
      (∀ i : {i // x (v i) ≠ 0}, x (v i.val) < 0 → y.val ∈ P i.val 0) ↔
      e y ∈ LinearMap.range (sectionsRestrictionLinear E.bundle.obj
        (homOfLE (inf_le_right : U ⊓ V ≤ V))))

local notation "Matches" W:arg y:arg =>
  f (Subtype.val y) ∈ W ↔ E.bundle.sectionsToGenericFiber (U ⊓ V) (e y) ∈ W

include hx hv hg hl hr

local notation "D" W:arg => Submodule.restrictScalars K
  (Submodule.comap f (Submodule.restrictScalars K[T;T⁻¹] W))
local notation "A" => (fun i ↦ P i 0)

/-- The generic span of an invariant submodule, transported to the twist, is
invariant. Two finite defects measure the gap between its saturated degree and
the index. -/
theorem mapsTo_and_diagonalIndex_eq_degree_saturatedSubbundle_sub_sub
    (L : RationalDifferenceConnection σ)
    (hL : L.bundle.rank (genericPoint (P¹)) = 1)
    (hdL : FiniteLocallyFreeSheaf.degree K L.bundle = 1)
    {S : Submodule K M} (hs : ∀ l, S ∈ (a l).invtSubmodule)
    (hgen : ∀ y : H, Matches (span (P¹).functionField (f '' S)) y) :
    let W := span (P¹).functionField (f '' S)
    let Z := genericFiberTensorOrderIso E.bundle hL W
    let d := FiniteLocallyFreeSheaf.degree K ((L ⊗ E).bundle.saturatedSubbundle Z hX)
    let C := (H) ⊓ (D W)
    let J := comap S.subtype (B z 0) ⊔ comap S.subtype (B (-z) 0)
    Set.MapsTo (L ⊗ E).toFrobeniusModule.obj.frobenius Z Z ∧
      FiniteDimensional K (C ⧸ S.comap C.subtype) ∧ FiniteDimensional K (S ⧸ J) ∧
      diagonalIndex A S = d - finrank K (C ⧸ S.comap C.subtype) - finrank K (S ⧸ J) ∧
      (diagonalIndex A S = d ↔ C ≤ S ∧ S ⊓ B z 0 ⊔ S ⊓ B (-z) 0 = S) := by
  let W := span (P¹).functionField (f '' S)
  have hn (i : ι) := o.apply_ne_zero_of_ne_transverse_of_ne_neg_transverse h hw
    (v := v i) (fun _ ↦ isPrimitive_def.mpr (hp i))
  have hne : z ≠ -z := by
    intro heq
    have hh := congrArg (o.intersectionForm w) heq
    simp [hw] at hh
  have hW : W.comap E.toFrobeniusModule.obj.frobenius = W :=
    comap_span_image_eq_of_forall_mem_invtSubmodule hx f hg hs
  obtain ⟨hc, hj, hd, heq⟩ := finite_and_diagonalIndex_eq_degree_add_finrank_sub_sub
    ha he hex hp hf (show x z = 0 by simp) hUV hU hV hx f hv hn W e hl hr hgen hne hs rfl
  dsimp only
  erw [degree_saturatedSubbundle_genericFiberTensorOrderIso hX W K hL, hdL, mul_one]
  refine ⟨(RationalDifferenceConnection.mapsTo_frobenius_genericFiberTensorOrderIso_iff
    L E hL W).mpr ((mapsTo_iff_comap_eq_self_of_semiconj_character hx f hg W).mpr hW),
    hc, hj, hd, heq⟩

/-- For every invariant generic subspace of the twisted connection the largest
index is its saturated degree. The least representative attaining it is generated
by translates of the central intersection in its untwisted inverse image. -/
theorem isGreatest_diagonalIndex_degree_saturatedSubbundle
    (L : RationalDifferenceConnection σ)
    (hL : L.bundle.rank (genericPoint (P¹)) = 1)
    (hdL : FiniteLocallyFreeSheaf.degree K L.bundle = 1)
    (Z : Submodule (P¹).functionField ((genericFiber (P¹)).obj (L ⊗ E).bundle).obj)
    (hZ : Set.MapsTo (L ⊗ E).toFrobeniusModule.obj.frobenius Z Z)
    (hgen : ∀ y : H, Matches ((genericFiberTensorOrderIso E.bundle hL).symm Z) y) :
    let W := (genericFiberTensorOrderIso E.bundle hL).symm Z
    let S := {S : Submodule K M | (∀ l, S ∈ (a l).invtSubmodule) ∧
      span (P¹).functionField (f '' S) = W}
    let d := FiniteLocallyFreeSheaf.degree K ((L ⊗ E).bundle.saturatedSubbundle Z hX)
    IsGreatest (diagonalIndex A '' S) d ∧
      IsLeast {Y ∈ S | diagonalIndex A Y = d} (matchingIntersections (B z) (B (-z)) (D W)) := by
  obtain ⟨W, rfl⟩ := (genericFiberTensorOrderIso E.bundle hL).surjective Z
  erw [OrderIso.symm_apply_apply] at hgen
  have hm : o.intersectionForm w z = 1 := by simp [hw]
  have hn (i : ι) := o.apply_ne_zero_of_ne_transverse_of_ne_neg_transverse h hw
    (v := v i) (fun _ ↦ isPrimitive_def.mpr (hp i))
  have hW := (RationalDifferenceConnection.mapsTo_frobenius_genericFiberTensorOrderIso_iff
    L E hL W).mp hZ
  have hd := (forall_mem_invtSubmodule_comap_iff hw (r := (isUnit_T 1).unit) hx K[T;T⁻¹]⁰
    f hg W).mpr ((mapsTo_iff_comap_eq_self_of_semiconj_character hx f hg W).mp hW)
  dsimp only
  erw [OrderIso.symm_apply_apply, degree_saturatedSubbundle_genericFiberTensorOrderIso hX W K hL,
    hdL, mul_one]
  exact isGreatest_diagonalIndex_degree_add_finrank ha he hex hp hf (show x z = 0 by simp)
    hUV hU hV hx f hv hn W hd e hl hr hgen hm

/-- In a transverse direction the full inverse image is the unique invariant
representative of each invariant subspace of the twist. Its diagonal has finite
defects and its index is the saturated degree. -/
theorem span_image_eq_iff_eq_comap_and_diagonalIndex_eq_degree_saturatedSubbundle
    (htr : ∀ i, x (v i) ≠ 0) (hq : ¬ IsOfFinOrder (q : K))
    (L : RationalDifferenceConnection σ)
    (hL : L.bundle.rank (genericPoint (P¹)) = 1)
    (hdL : FiniteLocallyFreeSheaf.degree K L.bundle = 1)
    (Z : Submodule (P¹).functionField ((genericFiber (P¹)).obj (L ⊗ E).bundle).obj)
    (hZ : Set.MapsTo (L ⊗ E).toFrobeniusModule.obj.frobenius Z Z)
    (hgen : ∀ y : H, Matches ((genericFiberTensorOrderIso E.bundle hL).symm Z) y) :
    let W := (genericFiberTensorOrderIso E.bundle hL).symm Z
    let S := (D W)
    let d := LinearMap.pi fun i ↦ ((P i 0).comap S.subtype).mkQ
    (∀ l, S ∈ (a l).invtSubmodule) ∧
      (∀ T : Submodule K M, (∀ l, T ∈ (a l).invtSubmodule) →
        (genericFiberTensorOrderIso E.bundle hL (span (P¹).functionField (f '' T)) = Z ↔
          T = S)) ∧
      Module.Finite K (LinearMap.ker d) ∧
      Module.Finite K ((∀ i, S ⧸ (P i 0).comap S.subtype) ⧸ LinearMap.range d) ∧
      diagonalIndex A S =
        FiniteLocallyFreeSheaf.degree K ((L ⊗ E).bundle.saturatedSubbundle Z hX) := by
  have hk := finite_intersectionStep_zero_of_opposite (x := x) hUV e.toLinearMap e.injective
    (fun y ↦ (hl y).mp) (fun y ↦ (hr y).mp)
  let W := (genericFiberTensorOrderIso E.bundle hL).symm Z
  have ht (T : Submodule K M) (hi : ∀ l, T ∈ (a l).invtSubmodule)
      (hs : span (P¹).functionField (f '' T) = W) : (D W) = T :=
    comap_eq_of_span_image_eq_of_forall_ne_zero ha he hex hx f hi hs hp hf hv hk htr hq
  obtain ⟨S, ⟨hi, hs⟩, hd⟩ := (isGreatest_diagonalIndex_degree_saturatedSubbundle
    ha he hex hp hf hw hUV hU hV hx f hv hg e hl hr L hL hdL Z hZ hgen).1.1
  dsimp only
  rw [ht S hi hs]
  have hf' := finite_defects_comap_of_rayEquivariant he hi ha hex
    (fun i ↦ by have := hf i; infer_instance) hv hp (b := 0) (by infer_instance) 0
  rw [filtrationDiagonal_def] at hf'
  refine ⟨hi, ?_, hf'.1, hf'.2, hd⟩
  intro T hT
  erw [← OrderIso.eq_symm_apply]
  exact ⟨fun h ↦ (ht T hT h).symm.trans (ht S hi hs), by rintro rfl; exact hs⟩

/-- Index-one stability for the torus representation is equivalent to adjacent
covering and the degree-one stability test on the twisted connection. The overlap
identification and the two extension tests are required only for the ambient bundle. -/
theorem isIndexStable_and_diagonalIndex_eq_one_iff_hasNonpositiveInvariantDegrees
    (L : RationalDifferenceConnection σ)
    (hL : L.bundle.rank (genericPoint (P¹)) = 1)
    (hdL : FiniteLocallyFreeSheaf.degree K L.bundle = 1)
    (hgen : ∀ W : Submodule (P¹).functionField ((genericFiber (P¹)).obj E.bundle).obj,
      W.comap E.toFrobeniusModule.obj.frobenius = W → ∀ y : H, Matches W y) :
    IsIndexStable (fun l ↦ a l) A ∧ diagonalIndex A ⊤ = 1 ↔
      B z 1 ⊔ B (-z) 0 = ⊤ ∧ FiniteLocallyFreeSheaf.degree K (L ⊗ E).bundle = 1 ∧
        (L ⊗ E).HasNonpositiveInvariantDegrees K hX := by
  have hz : x z = 0 := by simp
  have hk := finite_intersectionStep_zero_of_opposite (x := x) hUV e.toLinearMap e.injective
    (fun y ↦ (hl y).mp) (fun y ↦ (hr y).mp)
  have hd (W : Submodule (P¹).functionField ((genericFiber (P¹)).obj E.bundle).obj)
      (hW : W.comap E.toFrobeniusModule.obj.frobenius = W) :
      diagonalIndex Q ((H) ⊓ (D W)) =
        FiniteLocallyFreeSheaf.degree K (E.bundle.saturatedSubbundle W hX) +
          finrank (P¹).functionField W := by
    have hw' := (forall_mem_invtSubmodule_comap_iff hw (r := (isUnit_T 1).unit)
      hx K[T;T⁻¹]⁰ f hg W).mpr hW
    exact (finite_and_diagonalIndex_inf_opposite_eq_degree_add_finrank ha he hex hp hf hz hUV hU hV
      hv.injOn hw' W e (fun _ ↦ 0) (fun y _ ↦ hl y) (fun y _ ↦ hr y) (hgen W hW)).2.2
  have htop : diagonalIndex Q (H) = FiniteLocallyFreeSheaf.degree K (L ⊗ E).bundle := by
    rw [RationalDifferenceConnection.tensorObj_bundle, degree_tensor K hX, hL, hdL,
      Nat.cast_one, one_mul, mul_one, add_comm]
    simpa only [Submodule.restrictScalars_top, Submodule.comap_top, inf_top_eq,
      degree_saturatedSubbundle_top, finrank_top, finrank_genericFiber] using hd ⊤ (comap_top _)
  rw [isIndexStable_and_diagonalIndex_eq_one_iff_forall_comap_eq_of_ne_top
    ha he hex hx f hp hf hv hk hw hg, htop,
    RationalDifferenceConnection.hasNonpositiveInvariantDegrees_tensor_iff L E hL]
  simp only [mapsTo_iff_comap_eq_self_of_semiconj_character hx f hg]
  refine and_congr_right' (and_congr_right' ⟨?_, ?_⟩)
  · intro test W hW _ ht
    rw [hdL, mul_one, ← hd W hW]
    exact test W hW ht
  · intro test W hW ht
    rw [hd W hW]
    by_cases h : W = ⊥
    · subst W
      simp [degree_saturatedSubbundle_bot]
    simpa only [hdL, mul_one] using test W hW h ht

end QPainleve.IntegralTorus
