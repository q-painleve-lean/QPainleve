/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.PowerSeries.BaseChange
public import TauCeti.RingTheory.LaurentSeries.Basic
import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Simultaneous
import QPainleve.RingTheory.LaurentSeries.PrincipalParts.Recovery
import TauCeti.LinearAlgebra.Span.ScalarTower
import TauCeti.Algebra.Module.LinearMap.CompHom
import QPainleve.LinearAlgebra.Pi.Span
import TauCeti.LinearAlgebra.Pi
import QPainleve.RingTheory.Pure.Basic
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.Algebra.Module.LocalizedModule.Submodule
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Coefficient extension of a simultaneous Laurent bound

The target lattice is the power series span after changing coefficients.
Its preimage in the new space of sections is the ordinary coefficient
span of the old preimage. This uses no finiteness of the lattices or
injectivity of the expansion. For projective lattices the restriction
itself exhibits scalar extension.
-/

public section

open scoped PowerSeries LaurentSeries Pointwise
open TauCeti.LaurentSeries LinearMap Submodule

namespace LinearMap

variable {R S ι : Type*} [CommRing R] [CommRing S]
    {M N : ι → Type*} [∀ a, AddCommGroup (M a)] [∀ a, AddCommGroup (N a)]
    [∀ a, Module R (M a)] [∀ a, Module R⟦X⟧ (M a)] [∀ a, Module R⸨X⸩ (M a)]
    [∀ a, IsScalarTower R R⟦X⟧ (M a)] [∀ a, IsScalarTower R⟦X⟧ R⸨X⸩ (M a)]
    [∀ a, Module S (N a)] [∀ a, Module S⟦X⟧ (N a)] [∀ a, Module S⸨X⸩ (N a)]
    [∀ a, IsScalarTower S S⟦X⟧ (N a)] [∀ a, IsScalarTower S⟦X⟧ S⸨X⸩ (N a)]
    {W W' : Type*} [AddCommMonoid W] [Module R W] [AddCommMonoid W'] [Module S W']
    {j : W →ₗ[R] ∀ a, M a} {j' : W' →ₗ[S] ∀ a, N a}
    {P : ∀ a, Submodule R⟦X⟧ (M a)} {Q : ∀ a, Submodule S⟦X⟧ (N a)}

/-- Generation of the simultaneous bound detects generation of each
local bound. It suffices that the two product lattices have the same
Laurent spans as the corresponding expansions. The maps of sections
and of factors need not be base changes. -/
theorem span_image_eq_of_comap_pi_eq_span_image
    {σ : R⟦X⟧ →+* S⟦X⟧} {f : ∀ a, M a →ₛₗ[σ] N a} {i : W → W'}
    (h : ∀ w a, j' (i w) a = f a (j w a))
    (hz : (unitX : R⸨X⸩ˣ) • Set.range j = Set.range j)
    (hz' : (unitX : S⸨X⸩ˣ) • Set.range j' = Set.range j')
    (hp : span R⸨X⸩ (Submodule.pi Set.univ P : Set (∀ a, M a)) = span R⸨X⸩ (Set.range j))
    (hq : span S⸨X⸩ (Submodule.pi Set.univ Q : Set (∀ a, N a)) = span S⸨X⸩ (Set.range j'))
    (he : (Submodule.pi Set.univ fun a ↦ (Q a).restrictScalars S).comap j' =
      span S (i '' (Submodule.pi Set.univ fun a ↦ (P a).restrictScalars R).comap j)) (a : ι) :
    span S⟦X⟧ (f a '' P a) = Q a := by
  let e := (LinearMap.proj a).comp j'
  have hu : ((Submodule.pi Set.univ fun a ↦ (P a).restrictScalars R).comap j : Set W) =
      {w | ∀ a, j w a ∈ P a} := by ext; simp
  have hv : ((Submodule.pi Set.univ fun a ↦ (Q a).restrictScalars S).comap j' : Set W') =
      {w | ∀ a, j' w a ∈ Q a} := by ext; simp
  rw [← j.span_image_proj_forall_mem hz hp a, ← j'.span_image_proj_forall_mem hz' hq a,
    ← hv, he, hu, span_image_span]
  change _ = span S⟦X⟧ (e '' (span S (i '' {w | ∀ a, j w a ∈ P a}) : Set W'))
  rw [span_image_span, Set.image_image, Set.image_image]
  simp only [e, LinearMap.comp_apply, LinearMap.proj_apply, h]

end LinearMap

namespace IsBaseChange

variable {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S] [Finite ι]
    {M N : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, AddCommGroup (N i)]
    [∀ i, Module R (M i)] [∀ i, Module R⟦X⟧ (M i)] [∀ i, Module R⸨X⸩ (M i)]
    [∀ i, IsScalarTower R R⟦X⟧ (M i)] [∀ i, IsScalarTower R⟦X⟧ R⸨X⸩ (M i)]
    [∀ i, Module S (N i)]
    [∀ i, Module R⟦X⟧ (N i)] [∀ i, Module S⟦X⟧ (N i)]
    [∀ i, IsScalarTower S S⟦X⟧ (N i)]
    [∀ i, IsScalarTower R⟦X⟧ S⟦X⟧ (N i)]
    {W W' : Type*} [AddCommGroup W] [Module R W] [AddCommMonoid W']
    [Module R W'] [Module S W'] [IsScalarTower R S W']
    {i : W →ₗ[R] W'} {f : ∀ a, M a →ₗ[R⟦X⟧] N a}
    {j : W →ₗ[R] ∀ a, M a} {j' : W' →ₗ[S] ∀ a, N a}
    {P : ∀ a, Submodule R⟦X⟧ (M a)} {Q : ∀ a, Submodule S⟦X⟧ (N a)}
    (hi : IsBaseChange S i) (hf : ∀ a, IsBaseChange S⟦X⟧ (f a))
    (h : ∀ w a, j' (i w) a = f a (j w a))
    (hz : (unitX : R⸨X⸩ˣ) • Set.range j = Set.range j)
    (hj : span R⸨X⸩ (Set.range j) = ⊤)
    (hp : ∀ a, span R⸨X⸩ (P a : Set (M a)) = ⊤)
    (hq : ∀ a, span S⟦X⟧ (f a '' P a) = Q a)

local notation "U" => Submodule.comap j (Submodule.pi Set.univ fun a ↦
  Submodule.restrictScalars R (P a))
local notation "V" => Submodule.comap j' (Submodule.pi Set.univ fun a ↦
  Submodule.restrictScalars S (Q a))

include hi hf h hz hj hp hq

/-- A simultaneous formal bound after extending the power series scalars
cuts out the span over the new coefficient ring. -/
theorem comap_pi_restrictScalars_eq_span_image :
    V = span S (i '' U) := by
  let L := Submodule.pi Set.univ P
  let g := LinearMap.pi fun a ↦ (f a).comp (proj a)
  have ht : Module.IsTorsion' ((∀ a, M a) ⧸ L) (Submonoid.powers (PowerSeries.X : R⟦X⟧)) := by
    rw [isTorsion'_quotient_iff, ← span_eq_top_iff_forall_exists_smul_mem
      (F := R⸨X⸩) (Submonoid.powers (PowerSeries.X : R⟦X⟧))]
    exact span_pi_eq_top hp
  have he : span S⟦X⟧ (g '' L) = Submodule.pi Set.univ Q := by
    rw [coe_pi]
    change span S⟦X⟧ (Pi.map (fun a ↦ ⇑(f a)) '' _) = _
    rw [Set.piMap_image_univ_pi, span_pi_of_zero_mem
      (A := fun a ↦ f a '' P a) (fun a ↦ ⟨0, (P a).zero_mem, map_zero (f a)⟩)]
    simp only [hq]
  have hc := (IsBaseChange.pi f hf).comap_span_image_eq_of_isTorsion'_X hi
    (j := j) (j' := j') (fun w ↦ funext (h w)) ht
    (range_sup_pi_restrictScalars_eq_top hz hj hp)
  rw [show span S⟦X⟧ (g '' L) = _ from he] at hc
  exact hc

/-- When the original lattices are projective, a map between the
constrained spaces induced by coefficient extension is a base change. -/
theorem restrict_comap_pi_of_projective [∀ a, Module.Projective R⟦X⟧ (P a)]
    {g : U →ₗ[R] V} (hg : ∀ w, (g w : W') = i w) :
    IsBaseChange S g := by
  have := projective_quotient_comap_pi_restrictScalars hz hj hp
  exact (restrict_iff_injective_and_injOn_and_eq_span hg).mpr
    ⟨(isPure_subtype_restrictScalars_of_flat_quotient U).lTensor_injective S,
      hi.liftBaseChange_injective.injOn, hi.comap_pi_restrictScalars_eq_span_image hf h hz hj hp hq⟩

omit hq in
/-- If the proposed bounds span on the punctured disc, generation
of the new simultaneous cut is equivalent to generation of each local
bound. Stability and spanning of the target expansion follow by base change. -/
theorem comap_pi_restrictScalars_eq_span_image_iff
    [∀ a, Module S⸨X⸩ (N a)] [∀ a, IsScalarTower S⟦X⟧ S⸨X⸩ (N a)]
    (hq' : ∀ a, span S⸨X⸩ (Q a : Set (N a)) = ⊤) :
    V = span S (i '' U) ↔ ∀ a, span S⟦X⟧ (f a '' P a) = Q a := by
  let g (a : ι) := (f a).toSemilinearMapOfCompHom (σ := algebraMap R⟦X⟧ S⟦X⟧)
    (fun c x ↦ (algebraMap_smul S⟦X⟧ c x).symm)
  refine ⟨fun he a ↦ ?_, hi.comap_pi_restrictScalars_eq_span_image hf h hz hj hp⟩
  let F := LinearMap.pi fun a ↦ (f a).comp (proj a)
  have heF : F '' Set.range j = j' '' Set.range i := by
    rw [← Set.range_comp, ← Set.range_comp]
    exact congrArg Set.range (funext fun w ↦ funext fun a ↦ (h w a).symm)
  have hr : span S (F '' Set.range j) = LinearMap.range j' := by
    rw [heF, ← Submodule.map_span, hi.span_range_eq_top, Submodule.map_top]
  have hz' : (unitX : S⸨X⸩ˣ) • Set.range j' = Set.range j' := by
    have := IsScalarTower.to₁₃₄ S S⟦X⟧ S⸨X⸩ (∀ a, N a)
    have hX : (unitX : S⸨X⸩ˣ) • (F '' Set.range j) = F '' Set.range j := by
      conv_rhs => rw [← hz]
      change (fun z ↦ (unitX : S⸨X⸩ˣ) • z) '' (F '' Set.range j) =
        F '' ((fun z ↦ (unitX : R⸨X⸩ˣ) • z) '' Set.range j)
      rw [Set.image_image, Set.image_image]
      apply congrArg (· '' Set.range j)
      funext z
      rw [Units.smul_def, Units.smul_def, ← algebraMap_isUnit_X_unit_eq_unitX,
        ← algebraMap_isUnit_X_unit_eq_unitX, IsUnit.unit_spec, IsUnit.unit_spec,
        algebraMap_smul, algebraMap_smul, map_smul,
        ← algebraMap_smul S⟦X⟧ (PowerSeries.X : R⟦X⟧),
        PowerSeries.algebraMap_X]
    rw [← LinearMap.coe_range, ← hr, ← coe_pointwise_smul, smul_span, hX]
  have hj' : span S⸨X⸩ (Set.range j') = ⊤ := by
    have htop : span R⟦X⟧ (Set.range j) = ⊤ := by
      simpa using j.span_image_preimage_eq_of_span_eq (L := ⊤) hz (by simp [hj])
    have hspan : span S⟦X⟧ (F '' Set.range j) = ⊤ := by
      rw [← span_image_span, htop, top_coe, Set.image_univ]
      exact (IsBaseChange.pi f hf).span_range_eq_top
    apply span_eq_top_of_span_eq_top (R := S⟦X⟧)
    rw [← LinearMap.coe_range, ← hr, span_span_of_tower, hspan]
  have hg (a : ι) : ⇑(g a) = f a := coe_toSemilinearMapOfCompHom _ _
  rw [← hg]
  exact span_image_eq_of_comap_pi_eq_span_image (f := g) (i := i)
    (by simpa only [hg] using h) hz hz' ((span_pi_eq_top hp).trans hj.symm)
    ((span_pi_eq_top hq').trans hj'.symm) he a

end IsBaseChange
