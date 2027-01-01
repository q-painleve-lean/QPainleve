/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Opposite.Index.Degree
public import QPainleve.ToricQConnection.Filtration.Opposite.Index.Rational
import QPainleve.ToricQConnection.Filtration.Opposite.PrincipalParts

/-! # Index losses and the maximum at fixed generic fiber -/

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
    {x : Dual ℤ N} {u : N} (hu : x u = 0)
    {E : FiniteLocallyFreeSheaf (projectiveLine K)}
    {U V : (projectiveLine K).Opens} [Nonempty (U ⊓ V : (projectiveLine K).Opens)]
    (hUV : U ⊔ V = ⊤) (hU : IsAffineOpen U) (hV : IsAffineOpen V)

local notation "B" => Function.extend v P (fun _ ↦ ⊤)
local notation "H" => (B u 0 ⊓ B (-u) 0 : Submodule K M)
local notation "κ" => {i // x (v i) ≠ 0}
local notation "Q" => (fun i : κ ↦ P (Subtype.val i) 0)
local notation "P¹" => projectiveLine K
local notation "hX" => le_of_eq (Scheme.IsCurveOver.topologicalKrullDim_eq_one
  (X := projectiveLine K) K)

include ha he hex hp hf hu hUV hU hV

variable [Module K[T;T⁻¹] M] [IsScalarTower K K[T;T⁻¹] M]
    (hx : Algebra.lsmul K K M (T 1 : K[T;T⁻¹]) = a (of (ofAdd x)))
    [Algebra K[T;T⁻¹] (projectiveLine K).functionField]
    [IsLocalization K[T;T⁻¹]⁰ (projectiveLine K).functionField]
    [Module K[T;T⁻¹] ((genericFiber (projectiveLine K)).obj E).obj]
    [IsScalarTower K[T;T⁻¹] (projectiveLine K).functionField
      ((genericFiber (projectiveLine K)).obj E).obj]
    (f : M →ₗ[K[T;T⁻¹]] ((genericFiber (projectiveLine K)).obj E).obj)
    [IsLocalizedModule K[T;T⁻¹]⁰ f] [Finite ι] (hv : Injective v)
    (hn : ∀ i, v i ≠ u → v i ≠ -u → x (v i) ≠ 0)
    (Z : Submodule (projectiveLine K).functionField ((genericFiber (projectiveLine K)).obj E).obj)
    (hd : ∀ l, ((Z.restrictScalars K[T;T⁻¹]).comap f).restrictScalars K ∈ (a l).invtSubmodule)

variable
    (e : (Function.extend v P (fun _ ↦ ⊤) u 0 ⊓
      Function.extend v P (fun _ ↦ ⊤) (-u) 0 : Submodule K M) ≃ₗ[K] Γ(E.obj, U ⊓ V))
    (hl : ∀ y : (Function.extend v P (fun _ ↦ ⊤) u 0 ⊓
      Function.extend v P (fun _ ↦ ⊤) (-u) 0 : Submodule K M),
      (∀ i : {i // x (v i) ≠ 0}, 0 < x (v i.val) → y.val ∈ P i.val 0) ↔
      e y ∈ LinearMap.range (sectionsRestrictionLinear E.obj (homOfLE (inf_le_left : U ⊓ V ≤ U))))
    (hr : ∀ y : (Function.extend v P (fun _ ↦ ⊤) u 0 ⊓
      Function.extend v P (fun _ ↦ ⊤) (-u) 0 : Submodule K M),
      (∀ i : {i // x (v i) ≠ 0}, x (v i.val) < 0 → y.val ∈ P i.val 0) ↔
      e y ∈ LinearMap.range (sectionsRestrictionLinear E.obj
        (homOfLE (inf_le_right : U ⊓ V ≤ V))))
    (hgen : ∀ y : (Function.extend v P (fun _ ↦ ⊤) u 0 ⊓
      Function.extend v P (fun _ ↦ ⊤) (-u) 0 : Submodule K M),
      f y.val ∈ Z ↔ E.sectionsToGenericFiber (U ⊓ V) (e y) ∈ Z)

local notation "D" => Submodule.restrictScalars K
  (Submodule.comap f (Submodule.restrictScalars K[T;T⁻¹] Z))
local notation "A" => (fun i ↦ P i 0)
local notation "dZ" => FiniteLocallyFreeSheaf.degree K
  (saturatedSubbundle E Z hX) + finrank (Scheme.functionField (P¹)) Z

omit [Finite ι] [IsLocalization K[T;T⁻¹]⁰ (projectiveLine K).functionField]
    [IsLocalizedModule K[T;T⁻¹]⁰ f] in
include hd in
/-- The nonvertical defects have index equal to the saturated degree after
twisting by one. Here the submodule is the inverse image under localization. -/
theorem diagonalIndex_inf_comap_eq_degree_add_finrank [Finite κ]
    (hl : ∀ y : H, f y.val ∈ Z → ((∀ i : κ, 0 < x (v i.val) → y.val ∈ P i.val 0) ↔
      e y ∈ LinearMap.range (sectionsRestrictionLinear E.obj (homOfLE (inf_le_left : U ⊓ V ≤ U)))))
    (hr : ∀ y : H, f y.val ∈ Z → ((∀ i : κ, x (v i.val) < 0 → y.val ∈ P i.val 0) ↔
      e y ∈ LinearMap.range (sectionsRestrictionLinear E.obj
        (homOfLE (inf_le_right : U ⊓ V ≤ V)))))
    (hgen : ∀ y : H, f y.val ∈ Z ↔ E.sectionsToGenericFiber (U ⊓ V) (e y) ∈ Z)
    (hinj : Set.InjOn v {i | x (v i) ≠ 0}) :
    diagonalIndex Q ((H) ⊓ (D)) = dZ :=
  (finite_and_diagonalIndex_inf_opposite_eq_degree_add_finrank ha he hex hp hf hu
    hUV hU hV hinj hd Z e hl hr hgen).2.2

include hv hl hr hgen hx hn

/-- Two losses separate a representative from the saturated degree after twisting.
Both are finite. The upper bound is attained exactly when the representative contains
the central intersection and is covered by its two induced vertical steps. -/
theorem finite_and_diagonalIndex_eq_degree_add_finrank_sub_sub (hne : u ≠ -u)
    {S : Submodule K M} (hs : ∀ l, S ∈ (a l).invtSubmodule)
    (hS : span (P¹).functionField (f '' S) = Z) :
    let C := (H) ⊓ (D)
    let J := comap S.subtype (B u 0) ⊔ comap S.subtype (B (-u) 0)
    FiniteDimensional K (C ⧸ S.comap C.subtype) ∧ FiniteDimensional K (S ⧸ J) ∧
      diagonalIndex A S = dZ - finrank K (C ⧸ S.comap C.subtype) - finrank K (S ⧸ J) ∧
      (diagonalIndex A S = dZ ↔ C ≤ S ∧ S ⊓ B u 0 ⊔ S ⊓ B (-u) 0 = S) := by
  have hk := finite_intersectionStep_zero_of_opposite (x := x) hUV e
    (fun y ↦ (hl y).mp) (fun y ↦ (hr y).mp)
  have hd : ∀ l, (D) ∈ (a l).invtSubmodule := by
    subst Z
    rw [comap_span_image_eq_invariantSaturation hx f _ ⟨S, hs⟩]
    exact (invariantSaturation hx ⟨S, hs⟩).property
  rw [← diagonalIndex_inf_comap_eq_degree_add_finrank ha he hex hp hf hu hUV hU hV
    f Z hd e (fun y _ ↦ hl y) (fun y _ ↦ hr y) hgen hv.injOn]
  exact (finite_and_diagonalIndex_eq_sub_sub_of_span_image_eq ha he hex hx f hs hS hp hf
    hu hn hv hk hne).2.2

/-- Over algebraically closed constants, the first loss is the Laurent-module
length of the missing finite lattice. The second is the dimension of the quotient
by the two vertical steps. -/
theorem isFiniteLength_and_diagonalIndex_eq_degree_add_finrank_sub_length
    [IsAlgClosed K] (hne : u ≠ -u) {Y : Submodule K[T;T⁻¹] M}
    (hi : ∀ l, Y.restrictScalars K ∈ (a l).invtSubmodule)
    (hY : span (P¹).functionField (f '' Y) = Z) :
    let C := span K[T;T⁻¹] (SetLike.coe (H) : Set M) ⊓ (Z.restrictScalars K[T;T⁻¹]).comap f
    let S := Y.restrictScalars K
    IsFiniteLength K[T;T⁻¹] (C.Subquotient Y) ∧
    diagonalIndex A S = dZ - (Module.length K[T;T⁻¹] (C.Subquotient Y)).toNat -
      finrank K (S ⧸ (comap S.subtype (B u 0) ⊔ comap S.subtype (B (-u) 0))) := by
  have hk := finite_intersectionStep_zero_of_opposite (x := x) hUV e
    (fun y ↦ (hl y).mp) (fun y ↦ (hr y).mp)
  have hd : ∀ l, (D) ∈ (a l).invtSubmodule := by
    subst Z
    erw [comap_span_image_eq_invariantSaturation hx f _ ⟨Y.restrictScalars K, hi⟩]
    exact (invariantSaturation hx ⟨Y.restrictScalars K, hi⟩).property
  have ht := isFiniteLength_and_diagonalIndex_eq_sub_length_of_span_image_eq
    ha he hex hx f hp hf hu hn hv hk hne hi hY
  dsimp only at ht
  rw [restrictScalars_inf, restrictScalars_span_inf_opposite he hx hu,
    diagonalIndex_inf_comap_eq_degree_add_finrank ha he hex hp hf hu hUV hU hV
      f Z hd e (fun y _ ↦ hl y) (fun y _ ↦ hr y) hgen hv.injOn] at ht
  exact ht

include hd in
/-- At fixed generic fiber the full index attains its maximum, the saturated
degree after twisting by one. The translates of the central intersection give
the least submodule that attains the maximum. -/
theorem isGreatest_diagonalIndex_degree_add_finrank {m : Dual ℤ N} (hm : m u = 1) :
    let S := {S : Submodule K M | (∀ l, S ∈ (a l).invtSubmodule) ∧
      span (P¹).functionField (f '' S) = Z}
    IsGreatest (diagonalIndex A '' S) dZ ∧
      IsLeast {Y ∈ S | diagonalIndex A Y = dZ} (matchingIntersections (B u) (B (-u)) (D)) := by
  have hk := finite_intersectionStep_zero_of_opposite (x := x) hUV e
    (fun y ↦ (hl y).mp) (fun y ↦ (hr y).mp)
  obtain ⟨hmax, hmin, -⟩ := isGreatest_diagonalIndex_and_isLeast_of_span_image_eq
    ha he hex hx f hp hf hu hn hv hk hd hm
  rw [← diagonalIndex_inf_comap_eq_degree_add_finrank ha he hex hp hf hu hUV hU hV
    f Z hd e (fun y _ ↦ hl y) (fun y _ ↦ hr y) hgen hv.injOn]
  exact ⟨hmax, hmin⟩

end QPainleve.IntegralTorus
