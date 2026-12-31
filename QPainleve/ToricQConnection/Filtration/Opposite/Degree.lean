/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Diagonal.Opposite
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.DiagonalIndex.Saturated
import QPainleve.Algebra.QuantumTorus.Ray.Localized

/-! # The nonvertical index on a rational invariant subspace

We identify the module cut out by opposite rays with the sections of a
bundle on the overlap of two affine opens. The conditions at each end
describe extension to the corresponding open. Approximation on an end is
deduced from the torus action, including on the preimage of a rational
subspace invariant under a semilinear operator.
-/

public section

open CategoryTheory MonoidalCategory MonoidalLeftAction
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open Module Multiplicative TauCeti.TwistedMonoidAlgebra
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

namespace QPainleve.IntegralTorus

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.sectionsBaseModule

variable {R : Type u} [Field R] {E : FiniteLocallyFreeSheaf (projectiveLine R)}

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "O₁" => (ObjectProperty.FullSubcategory.mk
  (Proj.twistingSheaf 𝒜 1) inferInstance : InvertibleSheaf (projectiveLine R))
local notation "hX" => le_of_eq (Scheme.IsCurveOver.topologicalKrullDim_eq_one
  (X := projectiveLine R) R)

variable {ι N : Type*} [AddCommGroup N] [Module.Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {q : Rˣ} {M : Type*}
    [AddCommGroup M] [Module R M] {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {v : ι → N} {P : ι → ℤ → Submodule R M} {u w : N} {x : Dual ℤ N}
    (pos : Option {i // v i = u}) (neg : Option {i // v i = -u})
    (hu : x u = 0) (hw : x w = 1) (hinj : Set.InjOn v {i | x (v i) ≠ 0})
    {A : Type*} [CommSemiring A] [Algebra R A] [Module A M] [IsScalarTower R A M]
    {b : Aˣ} (hb : Algebra.lsmul R R M (b : A) = a (of (ofAdd x)))
    {W : Type*} [AddCommMonoid W] [Module A W]
    (p : Submonoid A) (f : M →ₗ[A] W) [IsLocalizedModule p f]
    {K : Type*} [CommSemiring K] [Algebra A K] [IsLocalization p K]
    [Module K W] [IsScalarTower A K W]
    {σ : K →+* K} {G : W →ₛₗ[σ] W}
    (hg : Function.Semiconj f (a (of (ofAdd (o.intersectionForm w)))) G)
    {Z : Submodule K W} (hZ : Z.comap G = Z)
    {L : Submodule (projectiveLine R).functionField
      ((genericFiber (projectiveLine R)).obj E).obj}
    {U V : (projectiveLine R).Opens}
    [Nonempty (U ⊓ V : (projectiveLine R).Opens)]
    (hUV : U ⊔ V = ⊤) (hU : IsAffineOpen U) (hV : IsAffineOpen V)

local notation "F₊" => Option.elim pos (⊤ : ℤ → Submodule R M) (fun i ↦ P (Subtype.val i))
local notation "F₋" => Option.elim neg (⊤ : ℤ → Submodule R M) (fun i ↦ P (Subtype.val i))
local notation "κ" => {i // x (v i) ≠ 0}
local notation "D₀" => Submodule.restrictScalars R
  (Submodule.comap f (Submodule.restrictScalars A Z))

variable {r s : ℤ}

include hinj hUV hU hV in
/-- For any torus-invariant submodule, denominators for both signs on that
submodule give the two chart approximations. The diagonal on its intersection
with the overlap module has finite defects and index equal to the degree
of the twisted saturation. -/
theorem finite_and_diagonalIndex_inf_eq_degree_of_invariant [Finite κ]
    {D H : Submodule R M} (hd : ∀ l, D ∈ (a l).invtSubmodule)
    (hh : ∀ m : Dual ℤ N, m = x ∨ m = -x →
      (H.comap D.subtype).HasPolynomialDenominators ((a (of (ofAdd m))).restrict (hd _)))
    (hn : ∀ i, x (v i) ≠ 0 → IsRayEquivariant a (v i) (P i) ∧
      Antitone (P i) ∧ (⨆ j, P i j) = ⊤ ∧
      (∃ d : Dual ℤ N, d (v i) = 1) ∧ Module.Finite R
        (((P i 0).comap D.subtype).Subquotient ((P i 1).comap D.subtype)))
    (e : H ≃ₗ[R] Γ(E.obj, U ⊓ V))
    (hD : ∀ y : H, y.val ∈ D ↔ E.sectionsToGenericFiber (U ⊓ V) (e y) ∈ L)
    (c : κ → ℤ)
    (hl : ∀ y : H, y.val ∈ D → ((∀ i : κ, 0 < x (v i.val) → y.val ∈ P i.val (c i)) ↔
      e y ∈ LinearMap.range (sectionsRestrictionLinear E.obj (homOfLE (inf_le_left : U ⊓ V ≤ U)))))
    (hr : ∀ y : H, y.val ∈ D → ((∀ i : κ, x (v i.val) < 0 → y.val ∈ P i.val (c i)) ↔
      e y ∈ LinearMap.range (sectionsRestrictionLinear E.obj (homOfLE
        (inf_le_right : U ⊓ V ≤ V))))) :
    let T := H ⊓ D
    let B (i : κ) := P i.val (c i)
    let d := LinearMap.pi fun i ↦ ((B i).comap T.subtype).mkQ
    Module.Finite R (LinearMap.ker d) ∧
    Module.Finite R ((∀ i, T ⧸ (B i).comap T.subtype) ⧸ LinearMap.range d) ∧
    Submodule.diagonalIndex B T =
      FiniteLocallyFreeSheaf.degree R (((O₁) ⊙ₗ E).saturatedSubbundle
        (LinearMap.range ((genericFiber (projectiveLine R)).map ((O₁) ⊴ₗ
          E.saturatedSubbundleι L hX)).hom.hom) hX) := by
  obtain ⟨sl, sr⟩ := surjective_pi_mkQ_inf_of_opposite_denominators hinj hd hn hh c
  refine projectiveLine.finite_and_diagonalIndex_inf_eq_degree L hUV hU hV
    (fun i : κ ↦ P i.val (c i)) (fun i ↦ 0 < x (v i.val)) (D := D) e hD hl ?_ sl sr
  intro y hy
  rw [← hr y hy]
  exact forall_congr' fun i ↦ imp_congr_left (lt_iff_le_and_ne.trans
    (and_iff_left i.property) |>.trans not_lt.symm).symm

local notation "H" => (F₊ r ⊓ F₋ s : Submodule R M)

include hu hw hinj hb hg p hZ hUV hU hV in
/-- The nonvertical diagonal on the full preimage of an invariant generic
subspace `Z`, subject to the two opposite cuts, has finite defects. Its
index is the degree of the saturation of the corresponding `L` in the
degree-one twist. The comparison with `L` only concerns membership on
the overlap and the extension tests only concern members of `Z`. -/
theorem finite_and_diagonalIndex_inf_opposite_eq_degree [Finite κ]
    (hv : ∀ i, i ∈ pos.map Subtype.val ∨ i ∈ neg.map Subtype.val →
      IsRayEquivariant a (v i) (P i) ∧ Antitone (P i) ∧ (⨆ j, P i j) = ⊤ ∧
      (∃ d : Dual ℤ N, d (v i) = 1) ∧ Module.Finite R
        (((P i 0).comap (D₀).subtype).Subquotient ((P i 1).comap (D₀).subtype)))
    (hn : ∀ i, x (v i) ≠ 0 → IsRayEquivariant a (v i) (P i) ∧
      Antitone (P i) ∧ (⨆ j, P i j) = ⊤ ∧
      (∃ d : Dual ℤ N, d (v i) = 1) ∧ Module.Finite R
        (((P i 0).comap (D₀).subtype).Subquotient ((P i 1).comap (D₀).subtype)))
    (e : H ≃ₗ[R] Γ(E.obj, U ⊓ V))
    (hD : ∀ y : H, f y.val ∈ Z ↔ E.sectionsToGenericFiber (U ⊓ V) (e y) ∈ L)
    (c : κ → ℤ)
    (hl : ∀ y : H, f y.val ∈ Z → ((∀ i : κ, 0 < x (v i.val) → y.val ∈ P i.val (c i)) ↔
      e y ∈ LinearMap.range (sectionsRestrictionLinear E.obj (homOfLE (inf_le_left : U ⊓ V ≤ U)))))
    (hr : ∀ y : H, f y.val ∈ Z → ((∀ i : κ, x (v i.val) < 0 → y.val ∈ P i.val (c i)) ↔
      e y ∈ LinearMap.range (sectionsRestrictionLinear E.obj (homOfLE
        (inf_le_right : U ⊓ V ≤ V))))) :
    let T := H ⊓ D₀
    let B (i : κ) := P i.val (c i)
    let d := LinearMap.pi fun i ↦ ((B i).comap T.subtype).mkQ
    Module.Finite R (LinearMap.ker d) ∧
    Module.Finite R ((∀ i, T ⧸ (B i).comap T.subtype) ⧸ LinearMap.range d) ∧
    Submodule.diagonalIndex B T =
      FiniteLocallyFreeSheaf.degree R (((O₁) ⊙ₗ E).saturatedSubbundle
        (LinearMap.range ((genericFiber (projectiveLine R)).map ((O₁) ⊴ₗ
          E.saturatedSubbundleι L hX)).hom.hom) hX) := by
  have hd := (forall_mem_invtSubmodule_comap_iff hw hb p f hg Z).mpr hZ
  refine finite_and_diagonalIndex_inf_eq_degree_of_invariant (L := L) hinj hUV hU hV
    hd (fun m hm ↦ ?_) hn e hD c hl hr
  have h : m u = 0 := by rcases hm with rfl | rfl <;> simp [hu]
  exact hasPolynomialDenominators_inf_selected_comap pos neg hd hv h r s

end QPainleve.IntegralTorus
