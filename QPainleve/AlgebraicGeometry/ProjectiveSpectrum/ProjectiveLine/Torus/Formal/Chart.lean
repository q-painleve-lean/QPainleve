/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Expansion
public import TauCeti.RingTheory.LaurentSeries.Basic
import QPainleve.RingTheory.LaurentSeries.Polynomial.Submodule
import TauCeti.Algebra.Module.LocalizedModule.Submodule
import TauCeti.Algebra.Module.Submodule.Map
import TauCeti.LinearAlgebra.TensorProduct.Tower
import TauCeti.RingTheory.Flat.IsBaseChange

/-! # Formal extension criterion for morphisms on the torus -/

public noncomputable section

open scoped PowerSeries LaurentSeries TensorProduct Pointwise
open AlgebraicGeometry CategoryTheory LaurentPolynomial
open AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

variable (R : Type u) [CommRing R]

local notation "P" => projectiveLine R
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)

attribute [local instance] Scheme.algebraOfOver

variable (M : (projectiveLine R).Modules)

variable (i : Fin 2)

/-- The module of Laurent expansions in the coordinate of chart `i`. -/
abbrev torusExpansionModule :=
  letI := laurentModuleAt R M i
  R⸨X⸩ ⊗[R[T;T⁻¹]] Γ(M, U)

/-- Canonical Laurent expansion of sections from the common open. -/
def torusExpansion : letI := laurentModuleAt R M i
    Γ(M, U) →ₗ[R[T;T⁻¹]] torusExpansionModule R M i :=
  letI := laurentModuleAt R M i
  TensorProduct.mk _ _ _ 1

/-- Expansion is the unit tensor in the chosen coordinate. -/
theorem torusExpansion_apply (x : Γ(M, U)) :
    letI := laurentModuleAt R M i
    torusExpansion R M i x = (1 : R⸨X⸩) ⊗ₜ[R[T;T⁻¹]] x := by rfl

open TauCeti.LaurentSeries in
/-- The parameter of the chosen chart becomes the local variable
in the Laurent expansion, including for negative powers. -/
@[simp] theorem torusExpansion_T_smul (n : ℤ) (x : Γ(M, U)) :
    torusExpansion R M i (torusCoordinateAlgEquiv R i (T n) • x) =
      (unitX : R⸨X⸩ˣ) ^ n • torusExpansion R M i x := by
  let := laurentModuleAt R M i
  rw [← laurentModuleAt_smul, _root_.map_smul, ← IsScalarTower.algebraMap_smul R⸨X⸩,
    algebraMap_eq_toLaurentSeries, toLaurentSeries_T, Units.smul_def, val_unitX_zpow]

section

local notation "X" => affineCoordinateUnit R (V := U) inf_le_left inf_le_right

open TauCeti.LaurentSeries in
/-- Expansion of a Laurent monomial in the local parameter at either endpoint. -/
theorem torusExpansion_affineCoordinateUnit_smul (a b : ℤ) (x : Γ(M, U)) :
    torusExpansion R M i (X ^ (if i = 0 then -a else b) • x) =
      (unitX : R⸨X⸩ˣ) ^ (if i = 0 then -a else -b) • torusExpansion R M i x := by
  rw [← torusExpansion_T_smul]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · simp only [ite_true, torusCoordinateAlgEquiv_zero_T, Units.smul_def]
  · simp only [one_ne_zero, ite_false, torusCoordinateAlgEquiv_one_T, neg_neg, Units.smul_def]

end

open TauCeti.LaurentSeries in
/-- The image of torus sections is stable in both directions under
the parameter of either chart. -/
@[simp] theorem unitX_smul_range_torusExpansion :
    (unitX : R⸨X⸩ˣ) • Set.range (torusExpansion R M i) = Set.range (torusExpansion R M i) := by
  let := laurentModuleAt R M i
  exact ((LinearMap.range (torusExpansion R M i)).restrictScalars R
    |>.exists_restrictScalars_laurentPolynomial_iff).mp ⟨_, rfl⟩

open TauCeti.LaurentSeries in
/-- Multiplication by the parameter restricted from the chart becomes
multiplication by the local variable. -/
@[simp] theorem torusExpansion_restrict_affineCoordinate_smul (x : Γ(M, U)) :
    torusExpansion R M i
      ((P).presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op (affineCoordinate R i) • x) =
        (unitX : R⸨X⸩ˣ) • torusExpansion R M i x := by
  rw [← torusCoordinateAlgEquiv_T_one, torusExpansion_T_smul, zpow_one]

/-- Expansion uses the whole module at this end. -/
theorem isBaseChange_torusExpansion : letI := laurentModuleAt R M i
    IsBaseChange R⸨X⸩ (torusExpansion R M i) :=
  letI := laurentModuleAt R M i
  TensorProduct.isBaseChange _ _ _

/-- Expansion at one end already separates torus sections of a flat Laurent module.
There is no requirement of faithful flatness for the Laurent series algebra. -/
theorem injective_torusExpansion
    (h : letI := laurentModuleAt R M i
         Module.Flat R[T;T⁻¹] Γ(M, U)) :
    Function.Injective (torusExpansion R M i) := by
  let := laurentModuleAt R M i
  have : FaithfulSMul R[T;T⁻¹] R⸨X⸩ := by
    rw [faithfulSMul_iff_algebraMap_injective]
    simpa only [funext algebraMap_eq_toLaurentSeries] using
      (toLaurentSeries_injective (R := R))
  exact (isBaseChange_torusExpansion R M i).injective_of_flat

/-- The submodule generated over the formal disc by regular sections. -/
def formalChart : Submodule R⟦X⟧ (torusExpansionModule R M i) :=
  Submodule.span R⟦X⟧ (torusExpansion R M i '' chartRange R M i)

namespace FormalChartQuotient

/-- Use the additive group of the formal chart with the same monoid projection
as its power series module. This keeps quotient inference from unfolding the
tensor product of Laurent series and torus sections. -/
scoped instance addCommGroup (V : (projectiveLine R).Modules)
    (i : Fin 2) : AddCommGroup (formalChart R V i) :=
  { (inferInstance : AddCommGroup (formalChart R V i)) with
    toAddCommMonoid := inferInstance }

end FormalChartQuotient

theorem formalChart_eq_span :
    formalChart R M i = Submodule.span R⟦X⟧ (torusExpansion R M i '' chartRange R M i) := by rfl

theorem torusExpansion_mem_formalChart {x : Γ(M, U)} (hx : x ∈ chartRange R M i) :
    torusExpansion R M i x ∈ formalChart R M i :=
  Submodule.subset_span ⟨x, hx, rfl⟩

@[simp] theorem torusExpansion_mem_formalChart_iff [M.IsQuasicoherent] (x : Γ(M, U)) :
    torusExpansion R M i x ∈ formalChart R M i ↔ x ∈ chartRange R M i :=
  (mem_chartRange_iff_mem_span_powerSeries R M i (isBaseChange_torusExpansion R M i) x).symm

open TauCeti.LaurentSeries in
/-- Every expansion is in the Laurent span of the formal chart. -/
theorem span_formalChart [M.IsQuasicoherent] :
    Submodule.span R⸨X⸩ (formalChart R M i : Set (torusExpansionModule R M i)) = ⊤ := by
  let := laurentModuleAt R M i
  apply top_unique
  rw [← (isBaseChange_torusExpansion R M i).span_range_eq_top]
  refine Submodule.span_le.mpr (Set.range_subset_iff.mpr fun x ↦ ?_)
  obtain ⟨n, hn⟩ := exists_T_smul_mem_chartRange R M i x
  have he := torusExpansion_mem_formalChart R M i hn
  rw [torusExpansion_T_smul, Units.smul_def] at he
  exact (Submodule.smul_mem_iff_of_isUnit _ ((unitX : R⸨X⸩ˣ) ^ (n : ℤ)).isUnit).mp
    (Submodule.subset_span he)

/-- Inverting the parameter of a formal chart recovers the full module
of Laurent expansions. -/
theorem isBaseChange_formalChart [M.IsQuasicoherent] :
    IsBaseChange R⸨X⸩ (formalChart R M i).subtype :=
  (formalChart R M i).isBaseChange_subtype_of_span_eq_top
    (Submonoid.powers (PowerSeries.X : R⟦X⟧)) (span_formalChart R M i)

/-- Semilinear maps on the punctured disc agree if and only if they agree
on the expansions of all torus sections. -/
theorem eq_iff_comp_torusExpansion {S : Type*} [Semiring S] {σ : R⸨X⸩ →+* S}
    {W : Type*} [AddCommMonoid W] [Module S W]
    (g h : torusExpansionModule R M i →ₛₗ[σ] W) :
    g = h ↔ ∀ x, g (torusExpansion R M i x) = h (torusExpansion R M i x) := by
  let := laurentModuleAt R M i
  exact ⟨fun e x ↦ DFunLike.congr_fun e _, fun e ↦ LinearMap.ext_one_tmul e⟩

/-- After a surjective linear projection, a semilinear map to any target
is determined by its values on expansions of torus sections. -/
theorem eq_of_comp_torusExpansion_eq {M : (projectiveLine R).Modules}
    {S : Type*} [Semiring S] {σ : R⸨X⸩ →+* S}
    {A : Type*} [AddCommMonoid A] [Module R⸨X⸩ A]
    {B : Type*} [AddCommMonoid B] [Module S B]
    {π : torusExpansionModule R M i →ₗ[R⸨X⸩] A} (hp : Function.Surjective π)
    {E : Type*} [FunLike E A B] [AddMonoidHomClass E A B] {F G : E}
    (hF : ∀ c : R⸨X⸩, ∀ x, F (c • x) = σ c • F x)
    (hG : ∀ c : R⸨X⸩, ∀ x, G (c • x) = σ c • G x)
    (he : ∀ x, F (π (torusExpansion R M i x)) = G (π (torusExpansion R M i x))) :
    F = G := by
  let f : A →ₛₗ[σ] B := { toFun := F, map_add' := map_add F, map_smul' := hF }
  let g : A →ₛₗ[σ] B := { toFun := G, map_add' := map_add G, map_smul' := hG }
  have h := (eq_iff_comp_torusExpansion R M i (f.comp π) (g.comp π)).mpr he
  exact DFunLike.ext F G fun x ↦ LinearMap.congr_fun ((LinearMap.cancel_right hp).mp h) x

section

open TauCeti.LaurentSeries
open scoped TorusAtZero

variable {M} {V : Type*} [AddCommMonoid V] [Module R⸨X⸩ V]

local notation "ε" => ite (i = 0) (1 : ℤ) (-1)
local notation "z" => (unitX : R⸨X⸩ˣ)

/-- Evaluating the global coordinate at the signed local variable
is the same as changing chart and then taking the Laurent expansion. -/
theorem laurentEval_unitX_zpow_eq_torusCoordinateAlgEquiv_symm (a : R[T;T⁻¹]) :
    TauCeti.laurentEval (z ^ ε) a =
      algebraMap R[T;T⁻¹] R⸨X⸩ ((torusCoordinateAlgEquiv R i).symm
        (torusCoordinateAlgEquiv R 0 a)) := by
  have ha : (HahnSeries.powerSeriesAlgebra ℤ R : Algebra R R⸨X⸩) = HahnSeries.instAlgebra :=
    Algebra.algebra_ext _ _ fun r ↦ DFunLike.congr_fun (algebraMap_eq_C R) r
  rw [ha]
  let : Algebra R R⸨X⸩ := HahnSeries.instAlgebra
  let e := (torusCoordinateAlgEquiv R 0).trans (torusCoordinateAlgEquiv R i).symm
  let g := LaurentPolynomial.toLaurentSeriesAlgHom (R := R) R
  let f := g.comp e.toAlgHom
  have he : torusCoordinateAlgEquiv R i (T ε) = torusCoordinateAlgEquiv R 0 (T 1) := by
    fin_cases i
    · rfl
    · simp [torusCoordinateAlgEquiv_one_T]
  have hf : f (T 1) = (z ^ ε).val := by
    change g ((torusCoordinateAlgEquiv R i).symm
      (torusCoordinateAlgEquiv R 0 (T 1))) = _
    dsimp only [g]
    rw [← he, AlgEquiv.symm_apply_apply, coe_toLaurentSeriesAlgHom,
      toLaurentSeries_T, val_unitX_zpow]
  rw [algebraMap_eq_toLaurentSeries, ← coe_toLaurentSeriesAlgHom (R := R) R]
  exact DFunLike.congr_fun (TauCeti.laurentEval_unique _ f hf).symm a

/-- A map on sections is induced by a unique map on the punctured disc
if and only if it respects the signed Laurent evaluation. -/
theorem existsUnique_comp_torusExpansion_iff {H : Type*}
    [FunLike H Γ(M, U) V] [AddMonoidHomClass H Γ(M, U) V] (u : H) :
    (∃! π : torusExpansionModule R M i →ₗ[R⸨X⸩] V, ∀ x, π (torusExpansion R M i x) = u x) ↔
      ∀ a : R[T;T⁻¹], ∀ x, u (a • x) = TauCeti.laurentEval (z ^ ε) a • u x := by
  simp only [laurentModuleAt_smul R M 0,
    laurentEval_unitX_zpow_eq_torusCoordinateAlgEquiv_symm R i]
  rw [((torusCoordinateAlgEquiv R i).trans (torusCoordinateAlgEquiv R 0).symm).surjective.forall]
  simp only [AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply, AlgEquiv.symm_apply_apply]
  let := laurentModuleAt R M i
  let := Module.compHom V (algebraMap R[T;T⁻¹] R⸨X⸩)
  have := IsScalarTower.of_compHom R[T;T⁻¹] R⸨X⸩ V
  simp only [← laurentModuleAt_smul R M i, IsScalarTower.algebraMap_smul]
  constructor
  · rintro ⟨π, h, _⟩ a x
    rw [← h, ← h, _root_.map_smul, π.map_smul_of_tower]
  · intro hu
    let g : Γ(M, U) →ₗ[R[T;T⁻¹]] V :=
      { toFun := u, map_add' := map_add u, map_smul' := hu }
    simpa only [LinearMap.ext_iff, LinearMap.liftBaseChangeEquiv_symm_apply, torusExpansion_apply]
      using! (LinearMap.liftBaseChangeEquiv R⸨X⸩).symm.bijective.existsUnique g

end

variable {M} {N : (projectiveLine R).Modules}

/-- The induced map on the two modules of expansions at a given end. -/
def torusExpansionMap (f : Γ(M, U) →ₗ[Γ(P, U)] Γ(N, U)) :
    torusExpansionModule R M i →ₗ[R⸨X⸩] torusExpansionModule R N i := by
  let := laurentModuleAt R M i
  let := laurentModuleAt R N i
  have := compatibleSMul_laurentModuleAt R M N i
  exact (f.restrictScalars R[T;T⁻¹]).baseChange R⸨X⸩

/-- The extension is scalar extension of the map in the local Laurent coordinate. -/
theorem torusExpansionMap_eq_baseChange (f : Γ(M, U) →ₗ[Γ(P, U)] Γ(N, U)) :
    letI := laurentModuleAt R M i
    letI := laurentModuleAt R N i
    letI := compatibleSMul_laurentModuleAt R M N i
    torusExpansionMap R i f = (f.restrictScalars R[T;T⁻¹]).baseChange R⸨X⸩ := by rfl

@[simp] theorem torusExpansionMap_tmul (f : Γ(M, U) →ₗ[Γ(P, U)] Γ(N, U))
    (a : R⸨X⸩) (x : Γ(M, U)) :
    letI := laurentModuleAt R M i
    letI := laurentModuleAt R N i
    torusExpansionMap R i f (a ⊗ₜ[R[T;T⁻¹]] x) = a ⊗ₜ[R[T;T⁻¹]] f x := by
  let := laurentModuleAt R M i
  let := laurentModuleAt R N i
  rw [torusExpansionMap_eq_baseChange, LinearMap.baseChange_tmul, LinearMap.restrictScalars_apply]

@[simp] theorem torusExpansionMap_torusExpansion (f : Γ(M, U) →ₗ[Γ(P, U)] Γ(N, U))
    (x : Γ(M, U)) :
    torusExpansionMap R i f (torusExpansion R M i x) = torusExpansion R N i (f x) := by
  let := laurentModuleAt R M i
  let := laurentModuleAt R N i
  rw [torusExpansion_apply, torusExpansion_apply, torusExpansionMap_tmul]

@[simp] theorem torusExpansionMap_zero :
    torusExpansionMap R i (0 : Γ(M, U) →ₗ[Γ(P, U)] Γ(N, U)) = 0 := by
  let := laurentModuleAt R M i
  let := laurentModuleAt R N i
  simp only [torusExpansionMap, LinearMap.restrictScalars_zero, LinearMap.baseChange_zero]

@[simp] theorem torusExpansionMap_add (f g : Γ(M, U) →ₗ[Γ(P, U)] Γ(N, U)) :
    torusExpansionMap R i (f + g) = torusExpansionMap R i f + torusExpansionMap R i g := by
  let := laurentModuleAt R M i
  let := laurentModuleAt R N i
  simp only [torusExpansionMap, LinearMap.restrictScalars_add, LinearMap.baseChange_add]

@[simp] theorem torusExpansionMap_id :
    torusExpansionMap R i (LinearMap.id : Γ(M, U) →ₗ[Γ(P, U)] Γ(M, U)) = LinearMap.id := by
  let := laurentModuleAt R M i
  simp only [torusExpansionMap, LinearMap.restrictScalars_id, LinearMap.baseChange_id]

/-- Laurent expansion respects composition of maps on the common open. -/
@[simp] theorem torusExpansionMap_comp {L : (projectiveLine R).Modules}
    (g : Γ(N, U) →ₗ[Γ(P, U)] Γ(L, U)) (f : Γ(M, U) →ₗ[Γ(P, U)] Γ(N, U)) :
    torusExpansionMap R i (g.comp f) =
      (torusExpansionMap R i g).comp (torusExpansionMap R i f) := by
  let := laurentModuleAt R M i
  let := laurentModuleAt R N i
  let := laurentModuleAt R L i
  have := compatibleSMul_laurentModuleAt R M N i
  have := compatibleSMul_laurentModuleAt R N L i
  simp only [torusExpansionMap, LinearMap.restrictScalars_comp, LinearMap.baseChange_comp]

/-- Laurent expansion of a torus equivalence is bijective at either end. -/
theorem bijective_torusExpansionMap
    (e : Γ(M, U) ≃ₗ[Γ(P, U)] Γ(N, U)) :
    Function.Bijective (torusExpansionMap R i e.toLinearMap) := by
  let := laurentModuleAt R M i
  let := laurentModuleAt R N i
  have := compatibleSMul_laurentModuleAt R M N i
  have := compatibleSMul_laurentModuleAt R N M i
  rw [torusExpansionMap_eq_baseChange]
  exact (LinearEquiv.baseChange R[T;T⁻¹] R⸨X⸩ _ _ (e.restrictScalars R[T;T⁻¹])).bijective

/-- The formal image is generated by the expansions of the ordinary
image, including when the map has a kernel on the torus. -/
theorem map_formalChart (f : Γ(M, U) →ₗ[Γ(P, U)] Γ(N, U)) :
    (formalChart R M i).map ((torusExpansionMap R i f).restrictScalars R⟦X⟧) =
      Submodule.span R⟦X⟧ (torusExpansion R N i '' (f '' chartRange R M i)) := by
  rw [formalChart, Submodule.map_span, Set.image_image, Set.image_image]
  simp only [LinearMap.restrictScalars_apply, torusExpansionMap_torusExpansion]

/-- Preservation of the formal lattices detects preservation of the
ordinary chart images. Only the target needs to be quasicoherent. -/
theorem map_formalChart_le_iff [N.IsQuasicoherent] (f : Γ(M, U) →ₗ[Γ(P, U)] Γ(N, U)) :
    (formalChart R M i).map ((torusExpansionMap R i f).restrictScalars R⟦X⟧) ≤
      formalChart R N i ↔ Set.MapsTo f (chartRange R M i) (chartRange R N i) := by
  rw [map_formalChart, Submodule.span_le]
  simp only [Set.subset_def, Set.forall_mem_image, SetLike.mem_coe,
    torusExpansion_mem_formalChart_iff]
  rfl

/-- A morphism on the torus extends uniquely precisely when its expansions
preserve the two formal charts. -/
theorem existsUnique_appₗ_inf_eq_iff_map_formalChart_le [M.IsQuasicoherent] [N.IsQuasicoherent]
    (hn : ∀ i, Function.Injective (N.presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op))
    (f : Γ(M, U) →ₗ[Γ(P, U)] Γ(N, U)) :
    (∃! φ : M ⟶ N, φ.appₗ U = f) ↔
      ∀ i, (formalChart R M i).map ((torusExpansionMap R i f).restrictScalars R⟦X⟧) ≤
        formalChart R N i := by
  simp only [map_formalChart_le_iff, existsUnique_appₗ_inf_eq_iff_mapsTo_chartRange R hn]

/-- A torus isomorphism carries one formal chart onto the other exactly
when it is bijective on the corresponding ordinary chart images. -/
theorem map_formalChart_eq_iff [M.IsQuasicoherent] [N.IsQuasicoherent]
    (e : Γ(M, U) ≃ₗ[Γ(P, U)] Γ(N, U)) :
    (formalChart R M i).map
      ((torusExpansionMap R i e.toLinearMap).restrictScalars R⟦X⟧) = formalChart R N i ↔
      Set.BijOn e (chartRange R M i) (chartRange R N i) := by
  constructor
  · intro h
    let := laurentModuleAt R M i
    let := laurentModuleAt R N i
    have := compatibleSMul_laurentModuleAt R M N i
    have := compatibleSMul_laurentModuleAt R N M i
    let e' := (LinearEquiv.baseChange R[T;T⁻¹] R⸨X⸩ _ _
      (e.restrictScalars R[T;T⁻¹])).restrictScalars R⟦X⟧
    obtain ⟨hp, hq⟩ := (Submodule.map_equiv_eq_iff_mapsTo e' _ _).mp h
    exact e.toEquiv.bijOn'
      ((map_formalChart_le_iff R i e.toLinearMap).mp (Submodule.map_le_iff_le_comap.mpr hp))
      ((map_formalChart_le_iff R i e.symm.toLinearMap).mp (Submodule.map_le_iff_le_comap.mpr hq))
  · intro h
    rw [map_formalChart, LinearEquiv.coe_toLinearMap, h.image_eq, formalChart]

/-- A torus isomorphism extends uniquely exactly when the two formal
lattices are carried onto their counterparts. -/
theorem existsUnique_iso_appₗ_inf_eq_iff_map_formalChart_eq
    [M.IsQuasicoherent] [N.IsQuasicoherent]
    (hm : ∀ i, Function.Injective (M.presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op))
    (hn : ∀ i, Function.Injective (N.presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op))
    (e : Γ(M, U) ≃ₗ[Γ(P, U)] Γ(N, U)) :
    (∃! φ : M ≅ N, φ.hom.appₗ U = e.toLinearMap) ↔
      ∀ i, (formalChart R M i).map
        ((torusExpansionMap R i e.toLinearMap).restrictScalars R⟦X⟧) = formalChart R N i := by
  simp only [map_formalChart_eq_iff, existsUnique_iso_appₗ_inf_eq_iff_bijOn_chartRange R hm hn,
    LinearEquiv.coe_toLinearMap]

end TauCeti.AlgebraicGeometry.projectiveLine
