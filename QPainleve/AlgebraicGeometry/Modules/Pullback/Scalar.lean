/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Linear
import QPainleve.CategoryTheory.Linear.MapScalar
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom

/-! # Relative scalar multiplication in a commuting square -/

public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace CategoryTheory.CommSq

variable {X Y S T : Scheme.{u}} {p : Y ⟶ X} {q : Y ⟶ T} {f : X ⟶ S} {g : T ⟶ S}

/-- In a commuting square the two restrictions of a global function agree. -/
theorem appTop_apply (H : CommSq p q f g) (r : Γ(S, ⊤)) :
    p.appTop (f.appTop r) = q.appTop (g.appTop r) := by
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, H.w,
    Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

/-- A commuting square transports scalars by the map on functions,
even when the base change is not flat. -/
theorem pullback_map_globalSectionsSmul (H : CommSq p q f g)
    (M : X.Modules) (r : Γ(S, ⊤)) :
    (pullback p).map (globalSectionsSmul M (f.appTop r)) =
      globalSectionsSmul ((pullback p).obj M) (q.appTop (g.appTop r)) := by
  rw [Scheme.Modules.pullback_map_globalSectionsSmul, H.appTop_apply]

end CategoryTheory.CommSq

namespace AlgebraicGeometry.Scheme.Modules

variable {R S : Type u} [CommRing R] [CommRing S]
    {X Y : Scheme.{u}} [X.Over (Spec (.of R))] [Y.Over (Spec (.of S))]
    {g : Y ⟶ X} {φ : R →+* S}

/-- Pullback carries multiplication by a base scalar to multiplication by its image. -/
theorem pullback_map_smul_of_comp_eq
    (h : g ≫ X ↘ Spec (.of R) = Y ↘ Spec (.of S) ≫ Spec.map (CommRingCat.ofHom φ))
    {M N : X.Modules} (r : R) (f : M ⟶ N) :
    (pullback g).map (r • f) = φ r • (pullback g).map f := by
  rw [smul_eq_comp_globalSectionsSmul, Functor.map_comp, pullback_map_globalSectionsSmul,
    Scheme.Hom.appTop_baseRingToGlobalSections_of_comp_eq h, smul_eq_comp_globalSectionsSmul]

/-- Pullback along a morphism over a fixed affine base preserves scalar multiplication. -/
@[simp] theorem pullback_map_smul {W : Scheme.{u}} [W.Over (Spec (.of R))]
    (k : W ⟶ X) [k.IsOver (Spec (.of R))] {M N : X.Modules} (r : R) (f : M ⟶ N) :
    (pullback k).map (r • f) = r • (pullback k).map f := by
  have h : k ≫ X ↘ Spec (.of R) = W ↘ Spec (.of R) ≫ Spec.map
      (CommRingCat.ofHom (RingHom.id R)) := by simp
  exact pullback_map_smul_of_comp_eq h r f

end AlgebraicGeometry.Scheme.Modules

namespace CategoryTheory.IsPullback

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {M N : X.Modules} {f g : M ⟶ N}
    {A B : Type u} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    {Y Z : Scheme.{u}} [Y.Over (Spec (.of A))] [Z.Over (Spec (.of B))]
    {p : Y ⟶ X} {q : Z ⟶ X}

/-- A scalar relation over a base change pulls back along an algebra map.
The second test scheme only needs a commutative square. -/
theorem smul_pullback_map_eq
    (hp : IsPullback p (Y ↘ Spec (.of A)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R A))))
    (hq : q ≫ X ↘ Spec (.of R) =
      Z ↘ Spec (.of B) ≫ Spec.map (CommRingCat.ofHom (algebraMap R B)))
    (φ : A →ₐ[R] B) {a : A} (h : a • (pullback p).map f = (pullback p).map g) :
    φ a • (pullback q).map f = (pullback q).map g := by
  let k := Z ↘ Spec (.of B) ≫ Spec.map (CommRingCat.ofHom (φ : A →+* B))
  have he : q ≫ X ↘ Spec (.of R) = k ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) := by
    dsimp only [k]
    rw [hq, Category.assoc, Spec.map_algHom_comp_map_algebraMap φ]
  let i := hp.lift q k he
  have hi : i ≫ Y ↘ Spec (.of A) = k := hp.lift_snd _ _ _
  have hc : i ≫ p = q := hp.lift_fst _ _ _
  let e := pullbackComp i p ≪≫ pullbackCongr hc
  have H := congrArg (pullback i).map h
  rw [pullback_map_smul_of_comp_eq (φ := φ.toRingHom) hi] at H
  exact (e.smul_map_eq_map_iff (φ a) f g).mp H

end CategoryTheory.IsPullback
