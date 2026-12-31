/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Big.Module
public import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange

/-! # Restriction and change of the coefficient ring on the big site -/

public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y Z : Scheme.{u}} (M : X.Modules) {g : Y ⟶ X} {g' : Z ⟶ X}
  (f : Z ⟶ Y) (w : f ≫ g = g') (U : Y.Opens) (V : Z.Opens) (hV : V ≤ f ⁻¹ᵁ U)

@[simp]
theorem presheaf_map_bigSectionsRestrictLE {W : Z.Opens} (j : W ⟶ V)
    (s : Γ((pullback g).obj M, U)) :
    ((pullback g').obj M).presheaf.map j.op (bigSectionsRestrictLE M f w U V hV s) =
      bigSectionsRestrictLE M f w U W (j.le.trans hV) s := by
  let p := (pullbackComp f g).hom.app M ≫ (pullbackCongr w).hom.app M
  rw [bigSectionsRestrictLE_apply, bigSectionsRestrictLE_apply]
  exact (PresheafOfModules.naturality_apply p.val j.op _).symm.trans <|
    congrArg (p.app W) (f.presheaf_map_pullbackSectionsLE _ U V hV j s)

variable {S T : Type u} [CommRing S] [CommRing T] [Algebra S T]
  [Y.Over (Spec (.of S))] [Z.Over (Spec (.of T))]

/-- Local restriction over a morphism of affine bases is semilinear for
the induced change of scalars on sections. -/
def bigSectionsRestrictLESemilinear
    (H : CommSq f (Z ↘ Spec (.of T)) (Y ↘ Spec (.of S))
      (Spec.map (CommRingCat.ofHom (algebraMap S T)))) :
    ((sectionsBasePresheafFunctor S).obj ((pullback g).obj M)).obj (op U) →ₛₗ[algebraMap S T]
      ((sectionsBasePresheafFunctor T).obj ((pullback g').obj M)).obj (op V) :=
  let N := (pullback g).obj M
  let p := (pullbackComp f g).hom.app M ≫ (pullbackCongr w).hom.app M
  let q := (sectionsPullbackExtend H N).app (op U) ≫
    ((sectionsBasePresheafFunctor T).obj ((pullback f).obj N)).map (homOfLE hV).op ≫
    ((sectionsBasePresheafFunctor T).map p).app (op V)
  q.hom.comp (ModuleCat.ExtendScalars.oneTmul (algebraMap S T) _)

@[simp]
theorem bigSectionsRestrictLESemilinear_apply
    (H : CommSq f (Z ↘ Spec (.of T)) (Y ↘ Spec (.of S))
      (Spec.map (CommRingCat.ofHom (algebraMap S T)))) (s : Γ((pullback g).obj M, U)) :
    bigSectionsRestrictLESemilinear M f w U V hV H s =
      bigSectionsRestrictLE M f w U V hV s := by
  let p := (pullbackComp f g).hom.app M ≫ (pullbackCongr w).hom.app M
  rw [bigSectionsRestrictLE_apply, Scheme.Hom.pullbackSectionsLE_apply]
  exact congrArg (fun x ↦ p.app V (((pullback f).obj ((pullback g).obj M)).presheaf.map
    (homOfLE hV).op x)) (sectionsPullbackExtend_app_oneTmul H _ (op U) s)

end AlgebraicGeometry.Scheme.Modules
