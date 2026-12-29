/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Stage
public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.BaseChange
import QPainleve.RingTheory.Pure.Basic

/-!
# Scalar flags on the images of the unrolled stages

The reverse arrows give the scalar congruence before extension. The
layers supply finite projectivity and the prescribed ranks. Each finite
initial segment then gives a scalar flag on every new base.
-/

public noncomputable section

open CategoryTheory Limits Pretriangulated DerivedCategory LinearMap TensorProduct

namespace CategoryTheory.Limits.IsColimit

universe u v w

variable {R : Type u} [CommRing R] {d : ℤ}
    [HasDerivedCategory.{w} (ModuleCat.{v} R)]
    {W : DerivedCategory (ModuleCat.{v} R)}
    {D : ℕ ⥤ CochainComplex (ModuleCat.{v} R) ℤ} {c : Cocone D}
    (hc : IsColimit c) (e : Q.obj c.pt ≅ W)
    (ht : ∀ n, (flatInDegree R d).trW (Q.map (D.map (homOfLE (Nat.le_succ n)))))
    (h₀ : IsZero ((homologyFunctor _ (d + 1)).obj (Q.obj (D.obj 0))))

local notation "H" => homologyFunctor (ModuleCat R) d
local notation "p" n:arg =>
  ModuleCat.Hom.hom (CategoryTheory.Functor.map (H)
    (CategoryTheory.Functor.map Q (NatTrans.app (Cocone.ι c) n) ≫ Iso.hom e))

variable {m : ℕ} (T : Module.End R ((homologyFunctor (ModuleCat.{v} R) d).obj W))
    (a : Fin m → R) (r : Fin m → ℕ)
    (S : Type*) [CommRing S] [Algebra R S]

local notation "P" n:arg => LinearMap.range (LinearMap.baseChange S (p n))

include hc ht h₀ in
/-- The images in the new common module form a scalar flag, with equal
successive scalars allowed and without choosing bases for the layers. -/
theorem isScalarFlag_of_layers
    (hL : ∀ j : Fin m, (homologyFiniteProjectiveOfRank R d (r j)).trW
      (Q.map (D.map (homOfLE (Nat.le_succ j.val)))))
    (hs : ∀ (j : Fin m) x, T ((p j.succ.val) x) - a j • (p j.succ.val) x ∈
      LinearMap.range (p j.val)) :
    Submodule.IsScalarFlag (T.baseChange S) (fun j ↦ algebraMap R S (a j)) r
      (P 0) (P m) (fun j ↦ P j.val) := by
  have hf : Submodule.IsScalarFlag T a r (LinearMap.range (p 0)) (LinearMap.range (p m))
      (fun j ↦ LinearMap.range (p j.val)) := by
    refine Submodule.isScalarFlag_iff_forall_step.mpr ⟨rfl, rfl, fun j ↦ ?_⟩
    obtain ⟨Z, g, β, hZ, hr⟩ := hL j
    obtain ⟨hfin, hproj, hdim⟩ := homologyFiniteProjectiveOfRank_iff.mp hr
    let f := Q.map (D.map (homOfLE (Nat.le_succ j.val)))
    have he : Function.Exact ((H).map f).hom ((H).map g).hom :=
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
        (HomologySequence.exact₂ _ hZ d)
    have hcomp : (p (j.val + 1)) ∘ₗ ((H).map f).hom = p j.val := by
      rw [← ModuleCat.hom_comp, ← CategoryTheory.Functor.map_comp,
        show f ≫ (Q.map (c.ι.app (j.val + 1)) ≫ e.hom) = Q.map (c.ι.app j.val) ≫ e.hom from
          ((Q.mapCocone c).extend e.hom).w (homOfLE (Nat.le_succ j.val))]
    let E := he.rangeSubquotientEquiv (flatInDegree.surjective_layer ht h₀ j.val hZ)
      (hc.isPure_stage e ht h₀ (j.val + 1)).injective hcomp
    refine ⟨?_, Module.Finite.equiv E, Module.Projective.of_equiv E, ?_, ?_⟩
    · change LinearMap.range (p j.val) ≤ LinearMap.range (p (j.val + 1))
      rw [← hcomp]
      exact range_comp_le_range _ _
    · exact fun x ↦ (congrFun (Module.rankAtStalk_eq_of_equiv E) x).symm.trans (hdim x)
    · rintro _ ⟨y, rfl⟩
      exact hs j y
  simp only [range_baseChange]
  exact hf.baseChange S fun _ ↦ (hc.isPure_stage e ht h₀ m).range_subtype.lTensor_injective S

end CategoryTheory.Limits.IsColimit
