/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.LatticeSlope.BaseChange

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
    ((hs i).existsUnique_rescale_of_isBaseChange (hg i) (hF i)).exists
  have hp := IsBaseChange.pi g hg
  have hv : IsBaseChange S⸨X⸩ (f.comp e.toLinearMap) :=
    (IsBaseChange.ofEquiv e).comp hf
  let d := hp.equiv.symm.trans hv.equiv
  have hd (x : ∀ i, M i) : d (fun i ↦ g i (x i)) = f (e x) := by
    change hv.equiv (hp.equiv.symm ((LinearMap.pi fun i ↦ g i ∘ₗ LinearMap.proj i) x)) = _
    rw [hp.equiv_symm_apply, hv.equiv_tmul, one_smul]
    rfl
  refine ⟨d, ⟨hd, G, ?_, hG⟩, fun d' hd' ↦ ?_⟩
  · let τ := ((rescale q).toRingEquiv : S⸨X⸩ →+* S⸨X⸩)
    let T : W →ₛₗ[τ] W := { toFun := B, map_add' := map_add B, map_smul' := hB }
    let D : (∀ i, N i) →ₛₗ[τ] (∀ i, N i) :=
      { (LinearEquiv.piCongrRight G).toAddEquiv.toAddMonoidHom with
        map_smul' := fun b y ↦ funext fun i ↦ (hG i).1 b (y i) }
    suffices h : d.toLinearMap.comp D = T.comp d.toLinearMap from LinearMap.congr_fun h
    apply LinearMap.ext_on_range hp.span_range_eq_top
    intro x
    have h₁ : (fun i ↦ G i (g i (x i))) = fun i ↦ g i (F i (x i)) :=
      funext fun i ↦ ((hG i).2.1 (x i)).symm
    change d (fun i ↦ G i (g i (x i))) = B (d (fun i ↦ g i (x i)))
    rw [h₁, hd, hd, he, hc]
  · exact LinearEquiv.toLinearMap_injective (hp.algHom_ext _ _ fun x ↦
      (hd'.1 x).trans (hd x).symm)

end QPainleve.LaurentSeries.HasLatticeSlope
