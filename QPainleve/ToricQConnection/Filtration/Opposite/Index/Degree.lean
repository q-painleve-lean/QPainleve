/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Intersection.Basic
public import QPainleve.ToricQConnection.Filtration.Opposite.Degree
public import QPainleve.ToricQConnection.Filtration.Opposite.Jets
import QPainleve.AlgebraicGeometry.Cohomology.MayerVietoris.Zero.Noetherian
import TauCeti.Logic.Function.Extend

/-! # The maximum index and the saturated degree -/

public section

open scoped nonZeroDivisors
open CategoryTheory MonoidalCategory MonoidalLeftAction AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open Module Function Submodule Multiplicative TauCeti TwistedMonoidAlgebra
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

namespace QPainleve.IntegralTorus

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.sectionsBaseModule

section

variable {R : Type u} [CommRing R] [IsNoetherianRing R]
    {ι N M : Type*} [AddCommGroup N] [AddCommGroup M] [Module R M]
    {v : ι → N} {P : ι → ℤ → Submodule R M} {x : Dual ℤ N} {u : N}

local notation "B" => Function.extend v P (fun _ ↦ ⊤)
local notation "H" => (B u 0 ⊓ B (-u) 0 : Submodule R M)
local notation "κ" => {i // x (v i) ≠ 0}

/-- The extension tests force finite generation of the common zero step.
An embedding in the sections on the overlap suffices. No finiteness of
simultaneous intersections is assumed. -/
theorem finite_intersectionStep_zero_of_opposite
    {X : Scheme.{u}} [X.Over (Spec (.of R))] [IsProper (X ↘ Spec (.of R))]
    {F : X.Modules} [F.IsFinitePresentation] {A C : X.Opens} (hAC : A ⊔ C = ⊤)
    (e : H →ₗ[R] Γ(F, A ⊓ C)) (he : Injective e)
    (hl : ∀ y : H, (∀ i : κ, 0 < x (v i.val) → y.val ∈ P i.val 0) →
      e y ∈ LinearMap.range (sectionsRestrictionLinear F (homOfLE (inf_le_left : A ⊓ C ≤ A))))
    (hr : ∀ y : H, (∀ i : κ, x (v i.val) < 0 → y.val ∈ P i.val 0) →
      e y ∈ LinearMap.range (sectionsRestrictionLinear F (homOfLE (inf_le_right : A ⊓ C ≤ C)))) :
    Module.Finite R (intersectionStep P 0) := by
  have := finite_cohomology_of_isProper R F 0
  have ht (w : N) : intersectionStep P 0 ≤ B w 0 :=
    Function.extend_mem v (u := P) (v := fun _ ↦ ⊤)
      (S := fun _ ↦ {p | intersectionStep P 0 ≤ p 0})
      (fun i ↦ intersectionStep_le P i) (fun _ ↦ show intersectionStep P 0 ≤ ⊤ from le_top) w
  let j := Submodule.inclusion (show intersectionStep P 0 ≤ (H) from le_inf (ht u) (ht (-u)))
  have := isNoetherian_of_injective_of_mem_range_sectionsRestrictionLinear hAC
    (e.comp j) (he.comp (Submodule.inclusion_injective _))
    (fun y ↦ hl (j y) fun i _ ↦ intersectionStep_le P i.val y.property)
    (fun y ↦ hr (j y) fun i _ ↦ intersectionStep_le P i.val y.property)
  infer_instance

end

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
local notation "P¹" => projectiveLine K
local notation "hX" => le_of_eq (Scheme.IsCurveOver.topologicalKrullDim_eq_one
  (X := projectiveLine K) K)

include ha he hex hp hf hu hUV hU hV

/-- For a torus-invariant submodule detected by a generic subspace on the overlap,
the nonvertical index at cuts `c` is the saturated degree plus the dimension.
The vertical cuts may be absent. Finiteness of the ambient grades suffices. -/
theorem finite_and_diagonalIndex_inf_opposite_eq_degree_add_finrank [Finite κ]
    (hinj : Set.InjOn v {i | x (v i) ≠ 0})
    {D : Submodule K M} (hd : ∀ l, D ∈ (a l).invtSubmodule)
    (Z : Submodule (projectiveLine K).functionField ((genericFiber (projectiveLine K)).obj E).obj)
    (e : H ≃ₗ[K] Γ(E.obj, U ⊓ V))
    (c : κ → ℤ)
    (hl : ∀ y : H, y.val ∈ D → ((∀ i : κ, 0 < x (v i.val) → y.val ∈ P i.val (c i)) ↔
      e y ∈ LinearMap.range (sectionsRestrictionLinear E.obj (homOfLE (inf_le_left : U ⊓ V ≤ U)))))
    (hr : ∀ y : H, y.val ∈ D → ((∀ i : κ, x (v i.val) < 0 → y.val ∈ P i.val (c i)) ↔
      e y ∈ LinearMap.range (sectionsRestrictionLinear E.obj
        (homOfLE (inf_le_right : U ⊓ V ≤ V)))))
    (hz : ∀ y : H, y.val ∈ D ↔ E.sectionsToGenericFiber (U ⊓ V) (e y) ∈ Z) :
    let C := (H) ⊓ D
    let Q (i : κ) := P i.val (c i)
    let d := LinearMap.pi fun i ↦ ((Q i).comap C.subtype).mkQ
    Module.Finite K (LinearMap.ker d) ∧
    Module.Finite K ((∀ i, C ⧸ (Q i).comap C.subtype) ⧸ LinearMap.range d) ∧
    diagonalIndex Q C =
      FiniteLocallyFreeSheaf.degree K (E.saturatedSubbundle Z hX) +
        finrank (P¹).functionField Z := by
  have hh (m : Dual ℤ N) (hm : m = x ∨ m = -x) :
      ((H).comap D.subtype).HasPolynomialDenominators
        ((a (of (ofAdd m))).restrict (hd _)) := by
    have hm' : m u = 0 := by rcases hm with rfl | rfl <;> simp [hu]
    exact (hasPolynomialDenominators_inf_opposite he
      (fun i _ ↦ ⟨ha i, hex i, hp i, hf i⟩) hm' 0 0).comap rfl
  have hf' (i : ι) : Module.Finite K
      (((P i 0).comap D.subtype).Subquotient ((P i 1).comap D.subtype)) := by
    have := hf i
    have := Subquotient.isNoetherian_comap (P i 0) (P i 1) D.subtype
    infer_instance
  obtain ⟨hk, hc, ht⟩ := finite_and_diagonalIndex_inf_eq_degree_of_invariant (L := Z)
    hinj hUV hU hV hd hh (fun i _ ↦ ⟨he i, ha i, hex i, hp i, hf' i⟩)
    e hz c hl hr
  rw [degree_saturatedSubbundle_range_actionHomRight,
    projectiveLine.eulerDegree_twistingSheaf, mul_one] at ht
  exact ⟨hk, hc, ht⟩

end QPainleve.IntegralTorus
