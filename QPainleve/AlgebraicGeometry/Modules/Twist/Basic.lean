/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Monoidal.FactorSet
public import TauCeti.AlgebraicGeometry.Modules.Tensor.GlobalSections

/-!
# Twisting graded sheaves by global units

The tensor-unit action of a global section acts on any module by multiplication.
Consequently the factor set in a twisted multiplication pulls back along the map
on global sections, over any morphism of schemes.
-/

public noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal TauCeti

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {M : Type*} {X Y : Scheme.{u}}

/-- The categorical action of a scalar on the tensor unit recovers
multiplication by the given global section on every module. -/
theorem scalarRightHom_globalSectionsAction (L : X.Modules) (r : Γ(X, ⊤)) :
    (scalarRightHom L (globalSectionsAction (𝟙_ X.Modules) r)).asHom = L.globalSectionsSmul r := by
  rw [scalarRightHom_apply_asHom]
  rw [globalSectionsAction_apply]
  change (ρ_ L).inv ≫ L ◁ globalSectionsSmul _ r ≫ _ = _
  rw [whiskerLeft_globalSectionsSmul, globalSectionsSmul_naturality, Iso.inv_hom_id_assoc]

variable (F : Discrete M ⥤ Y.Modules) (a : M → M → Γ(Y, ⊤)ˣ)

/-- The twist of a graded family of modules by a factor set of global units. -/
abbrev twist : Discrete M ⥤ Y.Modules :=
  F.twist (globalSectionsAction (𝟙_ Y.Modules)).toMonoidHom a

section Multiplication

variable [Monoid M] [IsFactorSet a]

/-- The factor set multiplies the ordinary product on its target. -/
@[reassoc] theorem twist_μ [F.LaxMonoidal] (m n : Discrete M) :
    μ (twist F a) m n =
      μ F m n ≫ (F.obj (m ⊗ n)).globalSectionsSmul (a m.as n.as) := by
  rw [Functor.twist_μ]
  exact congrArg (μ F m n ≫ ·) (scalarRightHom_globalSectionsAction _ _)

/-- An inverse product first removes the factor of the two weights. -/
@[reassoc] theorem twist_δ [F.Monoidal] (m n : Discrete M) :
    δ (twist F a) m n =
      (F.obj (m ⊗ n)).globalSectionsSmul ↑(a m.as n.as)⁻¹ ≫ δ F m n := by
  rw [Functor.twist_δ]
  exact congrArg (· ≫ δ F m n) (scalarRightHom_globalSectionsAction _ _)

variable (f : X ⟶ Y)

/-- Pullback carries the twisting scalar to the corresponding restricted unit. -/
@[reassoc] theorem pullback_map_twist_μ [F.LaxMonoidal] (m n : Discrete M) :
    (pullback f).map (μ (twist F a) m n) =
      (pullback f).map (μ F m n) ≫ ((pullback f).obj (F.obj (m ⊗ n))).globalSectionsSmul
        (f.appTop (a m.as n.as)) := by
  erw [twist_μ, Functor.map_comp, pullback_map_globalSectionsSmul]
  rfl

/-- The inverse multiplication pulls back with the inverse scalar. -/
@[reassoc] theorem pullback_map_twist_δ [F.Monoidal] (m n : Discrete M) :
    (pullback f).map (δ (twist F a) m n) =
      ((pullback f).obj (F.obj (m ⊗ n))).globalSectionsSmul (f.appTop ↑(a m.as n.as)⁻¹) ≫
        (pullback f).map (δ F m n) := by
  erw [twist_δ, Functor.map_comp, pullback_map_globalSectionsSmul]
  rfl

end Multiplication

variable (f : X ⟶ Y) (b : M → M → Γ(X, ⊤)ˣ)

/-- The canonical identification of the underlying families after pulling
back and twisting in either order. -/
def pullbackTwistIso : twist F a ⋙ pullback f ≅ twist (F ⋙ pullback f) b :=
  Iso.refl _

@[simp] theorem pullbackTwistIso_hom_app (m : Discrete M) :
    (pullbackTwistIso F a f b).hom.app m = 𝟙 ((pullback f).obj (F.obj m)) := by rfl

@[simp] theorem pullbackTwistIso_inv_app (m : Discrete M) :
    (pullbackTwistIso F a f b).inv.app m = 𝟙 ((pullback f).obj (F.obj m)) := by rfl

/-- If the factor sets agree after restriction, the comparison preserves multiplication. -/
theorem pullbackTwistIso_isMonoidal [Monoid M] [F.LaxMonoidal] [IsFactorSet a] [IsFactorSet b]
    (h : ∀ i j, f.appTop (a i j) = (b i j : Γ(X, ⊤))) :
    NatTrans.IsMonoidal (pullbackTwistIso F a f b).hom where
  unit := by
    change ε (twist F a ⋙ pullback f) ≫ 𝟙 _ = _
    rw [Category.comp_id, comp_ε, Functor.twist_ε, Functor.twist_ε, comp_ε]
    rfl
  tensor m n := by
    change μ (twist F a ⋙ pullback f) m n ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ μ (twist (F ⋙ pullback f) b) m n
    rw [Category.comp_id, tensorHom_id, id_whiskerRight, Category.id_comp,
      comp_μ, pullback_map_twist_μ, twist_μ, h, comp_μ]
    rfl

end AlgebraicGeometry.Scheme.Modules
