/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pullback.AffineOpen.Hom
public import QPainleve.AlgebraicGeometry.Modules.Pullback.SectionMap
import TauCeti.AlgebraicGeometry.Modules.Sheaf

/-! # Transporting a morphism between affine opens -/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {X Y : Scheme.{u}} (p : Y ⟶ X) {U : X.Opens} {V : Y.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ p ⁻¹ᵁ U)
    {M N : X.Modules} [M.IsQuasicoherent]

local notation "T" => pullback (Scheme.Hom.resLE p U V h)
local notation "B" => pullback p
local notation "sq" => CommSq.mk (Scheme.Hom.resLE_comp_ι p h)
local notation "δ" => pullbackCompIsoOfCommSq sq
local notation "res(" W "," E ")" =>
  Scheme.Hom.pullbackSectionsLE (Scheme.Opens.ι W) E W ⊤ (ge_of_eq (Scheme.Opens.ι_preimage_self W))

/-- Pull a map on an affine open back to any affine open lying over it.
The induced map of sections is the scalar extension of the original map. -/
theorem affineOpenHomEquiv_pullback_resLE
    (f : (pullback U.ι).obj M ⟶ (pullback U.ι).obj N) :
    affineOpenHomEquiv hV ((B).obj M) ((B).obj N)
      ((δ).inv.app M ≫ (T).map f ≫ (δ).hom.app N) =
      p.pullbackSectionsHom hU hV h (affineOpenHomEquiv hU M N f) := by
  apply (p.eq_pullbackSectionsHom_iff hU hV h _ _).mpr
  intro x
  apply (((B).obj N).bijective_pullbackSectionsLE_ι V ⊤ rfl).injective
  have he (L : X.Modules) (s : Γ(L, U)) :
      ((δ).hom.app L).app ⊤
        ((p.resLE U V h).pullbackSectionsLE _ ⊤ ⊤ (p.resLE U V h).preimage_top.ge (res(U,L) s)) =
      res(V, (B).obj L) (p.pullbackSectionsLE L U V h s) :=
    pullbackCompIsoOfCommSq_hom_app_pullbackSectionsLE sq L _ _ _ _ _ _ _ _ s
  rw [pullbackSectionsLE_affineOpenHomEquiv, Hom.comp_app_apply, Hom.comp_app_apply,
    ← he M]
  rw [← Hom.comp_app_apply ((δ).hom.app M) ((δ).inv.app M), Iso.hom_inv_id_app,
    ← Hom.comp_app_apply _ ((T).map f), Category.id_comp,
    Scheme.Hom.pullbackSectionsLE_naturality,
    ← pullbackSectionsLE_affineOpenHomEquiv hU, he]

end AlgebraicGeometry.Scheme.Modules
