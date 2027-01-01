/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.LatticeSlope.BaseChange
import QPainleve.LinearAlgebra.Span.Basic

/-!
# Scalar extension of an entire slope decomposition

Starting with a decomposition over the original Laurent ring, one can
use any realizations of the scalar extensions of the total space and
the individual factors. The induced identification is unique and
horizontal. Repeated slopes are allowed, since the original splitting
is given.
-/

public section

open scoped PowerSeries LaurentSeries
open TauCeti.LaurentSeries Function

namespace QPainleve.LaurentSeries.HasLatticeSlope

variable {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S] [Finite ι]
    [Algebra R⸨X⸩ S⸨X⸩] [IsScalarTower R⟦X⟧ R⸨X⸩ S⸨X⸩]
    {M N : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, AddCommGroup (N i)]
    [∀ i, Module R⟦X⟧ (M i)] [∀ i, Module R⸨X⸩ (M i)]
    [∀ i, IsScalarTower R⟦X⟧ R⸨X⸩ (M i)] [∀ i, Module.Projective R⸨X⸩ (M i)]
    [∀ i, Module S (N i)] [∀ i, Module S⟦X⟧ (N i)] [∀ i, Module S⸨X⸩ (N i)]
    [∀ i, IsScalarTower S⟦X⟧ S⸨X⸩ (N i)] [∀ i, IsScalarTower S S⸨X⸩ (N i)]
    [∀ i, Module R⸨X⸩ (N i)] [∀ i, IsScalarTower R⸨X⸩ S⸨X⸩ (N i)]
    {V W : Type*} [AddCommMonoid V] [Module R⸨X⸩ V]
    [AddCommMonoid W] [Module S⸨X⸩ W] [Module R⸨X⸩ W] [IsScalarTower R⸨X⸩ S⸨X⸩ W]
    {p : Rˣ} {s : ι → ℚ} {E : ι → Type*}
    [∀ i, EquivLike (E i) (M i) (M i)] [∀ i, AddEquivClass (E i) (M i) (M i)]
    {F : ∀ i, E i}
    {A : V → V} {Ψ : Type*} [FunLike Ψ W W] [AddHomClass Ψ W W] {B : Ψ}
    {e : (∀ i, M i) ≃ₗ[R⸨X⸩] V} {f : V →ₗ[R⸨X⸩] W} {g : ∀ i, M i →ₗ[R⸨X⸩] N i}

local notation "q" => Units.map (algebraMap R S : R →* S) p

/-- Scalar extension of a given horizontal splitting into pure factors.
The maps on the factors and the total space need only be compatible on
the original module. No target decomposition or target slopes are inputs. -/
theorem existsUnique_decomposition_of_isBaseChange
    (hs : ∀ i, HasLatticeSlope R (F i) (s i))
    (hF : ∀ i (a : R⸨X⸩) x, F i (a • x) = rescale p a • F i x)
    (he : Semiconj e (fun x i ↦ F i (x i)) A)
    (hf : IsBaseChange S⸨X⸩ f) (hg : ∀ i, IsBaseChange S⸨X⸩ (g i))
    (hB : ∀ b : S⸨X⸩, ∀ y, B (b • y) = rescale q b • B y)
    (hc : Semiconj f A B) :
    ∃! d : (∀ i, N i) ≃ₗ[S⸨X⸩] W, (∀ x, d (fun i ↦ g i (x i)) = f (e x)) ∧
      ∃ G : ∀ i, N i ≃ₗ[S] N i, Semiconj d (fun y i ↦ G i (y i)) B ∧
        ∀ i, (∀ b : S⸨X⸩, ∀ y, G i (b • y) = rescale q b • G i y) ∧
          Semiconj (g i) (F i) (G i) ∧ HasLatticeSlope S (G i) (s i) := by
  choose G hG using fun i ↦
    ((hs i).existsUnique_rescale_operator_of_isBaseChange (hg i) (hF i)).exists
  have hp := IsBaseChange.pi g hg
  let d := hp.semilinearEquiv hf (τ := RingHom.id S⸨X⸩) (fun _ ↦ rfl) e
  have hd (x : ∀ i, M i) : d (fun i ↦ g i (x i)) = f (e x) :=
    hp.semilinearEquiv_apply hf (τ := RingHom.id S⸨X⸩) (fun _ ↦ rfl) e x
  refine ⟨d, ⟨hd, G, ?_, hG⟩, fun d' hd' ↦ ?_⟩
  · let τ := ((rescale q).toRingEquiv : S⸨X⸩ →+* S⸨X⸩)
    let T : W →ₛₗ[τ] W := { toFun := B, map_add' := map_add B, map_smul' := hB }
    let D : (∀ i, N i) →ₛₗ[τ] (∀ i, N i) :=
      { (LinearEquiv.piCongrRight G).toAddEquiv.toAddMonoidHom with
        map_smul' := fun b y ↦ funext fun i ↦ (hG i).1 b (y i) }
    exact (LinearMap.comp_eq_iff_on_generators_of_span_range_eq_top
      (D := D) (T := T) (u := d.toLinearMap) (v := d.toLinearMap)
      (e := fun (x : ∀ i, M i) i ↦ F i (x i)) (e' := A) (b := e) (c := e)
      (j := fun (x : ∀ i, M i) i ↦ g i (x i))
      (i' := f) (j' := f) hp.span_range_eq_top
      (fun x ↦ funext fun i ↦ ((hG i).2.1 (x i)).symm) (fun x ↦ (hc x).symm)
      hd hd).mpr fun x ↦ congrArg f (he x)
  · exact (hp.eq_semilinearEquiv_iff hf (τ := RingHom.id S⸨X⸩) (fun _ ↦ rfl) e d').mpr hd'.1

end QPainleve.LaurentSeries.HasLatticeSlope
