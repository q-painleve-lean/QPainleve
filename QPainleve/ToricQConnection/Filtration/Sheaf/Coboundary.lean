/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Restriction
public import QPainleve.AlgebraicGeometry.Modules.Twist.Comparison.Basic

/-!
# Rescaling filtered actions of a twisted sum

A cochain rescales each generator family by a unit. The sections
specifying scalar action on graded quotients are transported together
with the twist. Steps and all their intersections are unchanged.
-/

public noncomputable section

open CategoryTheory MonoidalCategory Multiplicative TauCeti
open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.Scheme.Modules.Filtration.Filtered

universe u

variable {X : Scheme.{u}} {I : Type*} [Fintype I]

section

variable {D : Type*} {A B : X.Modules} [MonObj A] [MonObj B]
    {L K : D → X.Modules} {j : ∀ m, L m ⟶ A} {k : ∀ m, K m ⟶ B} {w : D → I → ℤ}
    {q : Γ(X, ⊤)ˣ} {c : I → (𝟙_ X.Modules ⟶ A)} {b : I → (𝟙_ X.Modules ⟶ B)}
    {d : I → ℤ} {e : ℤ} (s : B ≅ A) [IsMonHom s.hom] (p : ∀ m, K m ⟶ L m)
    [∀ m, Epi (p m)] (hp : ∀ m, k m ≫ s.hom = p m ≫ j m) (hc : ∀ i, b i ≫ s.hom = c i)

private theorem unit_hom_of_restrict (V : Filtered j w q c d e)
    (G : Filtered j w q c d e ≌ Filtered k w q b d e) (hG : G = restrictEquivalence s p hp hc)
    (hV : V.obj.W.X = (G.inverse.obj (G.functor.obj V)).obj.W.X) :
    (G.unitIso.hom.app V).hom.iso.hom.hom = eqToHom hV := by
  subst G
  rw [restrictEquivalence_unitIso_hom_app_hom]
  rfl

private theorem unit_inv_of_restrict (V : Filtered j w q c d e)
    (G : Filtered j w q c d e ≌ Filtered k w q b d e) (hG : G = restrictEquivalence s p hp hc)
    (hV : (G.inverse.obj (G.functor.obj V)).obj.W.X = V.obj.W.X) :
    (G.unitIso.inv.app V).hom.iso.hom.hom = eqToHom hV := by
  subst G
  rw [restrictEquivalence_unitIso_inv_app_hom]
  rfl

private theorem counit_hom_of_restrict (V : Filtered k w q b d e)
    (G : Filtered j w q c d e ≌ Filtered k w q b d e) (hG : G = restrictEquivalence s p hp hc)
    (hV : (G.functor.obj (G.inverse.obj V)).obj.W.X = V.obj.W.X) :
    (G.counitIso.hom.app V).hom.iso.hom.hom = eqToHom hV := by
  subst G
  rw [restrictEquivalence_counitIso_hom_app_hom]
  rfl

private theorem counit_inv_of_restrict (V : Filtered k w q b d e)
    (G : Filtered j w q c d e ≌ Filtered k w q b d e) (hG : G = restrictEquivalence s p hp hc)
    (hV : V.obj.W.X = (G.functor.obj (G.inverse.obj V)).obj.W.X) :
    (G.counitIso.inv.app V).hom.iso.hom.hom = eqToHom hV := by
  subst G
  rw [restrictEquivalence_counitIso_inv_app_hom]
  rfl

end

variable {M : Type} [AddMonoid M] [DecidableEq M]
    (F : Discrete M ⥤ X.Modules) [F.LaxMonoidal]
    (a b : Multiplicative M → Multiplicative M → Γ(X, ⊤)ˣ) [IsFactorSet a] [IsFactorSet b]
    (c : Multiplicative M → Γ(X, ⊤)ˣ)
    (hc : ∀ i j, a i j * c (i * j) = b i j * (c i * c j))
    (p : I → (𝟙_ X.Modules ⟶ (twistedTotal F a).X))
    (r : I → (𝟙_ X.Modules ⟶ (twistedTotal F b).X))
    (hr : ∀ i, p i ≫ (twistedTotalIsoOfCoboundary F a b c hc).hom.hom = r i)
    (w : M → I → ℤ) (q : Γ(X, ⊤)ˣ) (d : I → ℤ) (e : ℤ)

local notation "φ" => twistedTotalIsoOfCoboundary F a b c hc
local notation "Src" => Filtered (ιTwistedTotal F b) w q r d e
local notation "Dst" => Filtered (ιTwistedTotal F a) w q p d e

local notation "sφ" => @id (Mon.X (twistedTotal F a) ≅ Mon.X (twistedTotal F b))
  (Functor.mapIso (Mon.forget X.Modules) φ)
local notation "pφ" => (fun m ↦ globalSectionsSmul (Functor.obj F (Discrete.mk m))
  (Units.val (c (ofAdd m))))
local notation "hφ" => ιTwistedTotal_isoOfCoboundary_hom F a b c hc

local instance : IsMonHom (sφ).hom := (φ).hom.isMonHom_hom

/-- Restricting along the rescaling gives an equivalence whenever it
identifies the distinguished sections. -/
def coboundaryEquivalence : Src ≌ Dst := by
  exact restrictEquivalence sφ pφ hφ hr

local notation "E" => coboundaryEquivalence F a b c hc p r hr w q d e

@[simp] theorem coboundaryEquivalence_module (V : Src) :
    ((E).functor.obj V).obj.W = (Mod.comap (φ).hom.hom).obj V.obj.W := by
  exact restrictEquivalence_module sφ pφ hφ hr V

@[simp] theorem coboundaryEquivalence_map_iso {V W : Src} (f : V ⟶ W) :
    ((E).functor.map f).hom.iso =
      eqToIso (coboundaryEquivalence_module F a b c hc p r hr w q d e V) ≪≫
        (Mod.comap (φ).hom.hom).mapIso f.hom.iso ≪≫
        (eqToIso (coboundaryEquivalence_module F a b c hc p r hr w q d e W)).symm := by
  unfold coboundaryEquivalence
  erw [eqToIso_refl, Iso.refl_trans, eqToIso_refl, Iso.refl_symm, Iso.trans_refl]
  exact restrictEquivalence_map_iso sφ pφ hφ hr f

@[simp] theorem coboundaryEquivalence_inverse_module (V : Dst) :
    ((E).inverse.obj V).obj.W = (Mod.comap (φ).inv.hom).obj V.obj.W := by
  exact restrictEquivalence_inverse_module sφ pφ hφ hr V

@[simp] theorem coboundaryEquivalence_inverse_map_iso {V W : Dst} (f : V ⟶ W) :
    ((E).inverse.map f).hom.iso =
      eqToIso (coboundaryEquivalence_inverse_module F a b c hc p r hr w q d e V) ≪≫
        (Mod.comap (φ).inv.hom).mapIso f.hom.iso ≪≫
        (eqToIso (coboundaryEquivalence_inverse_module F a b c hc p r hr w q d e W)).symm := by
  unfold coboundaryEquivalence
  erw [eqToIso_refl, Iso.refl_trans, eqToIso_refl, Iso.refl_symm, Iso.trans_refl]
  exact restrictEquivalence_inverse_map_iso sφ pφ hφ hr f

@[simp] theorem coboundaryEquivalence_steps (V : Src) :
    underlyingSteps ((E).functor.obj V) = underlyingSteps V := by
  exact restrictEquivalence_underlyingSteps sφ pφ hφ hr V

@[simp] theorem coboundaryEquivalence_inverse_steps (V : Dst) :
    underlyingSteps ((E).inverse.obj V) = underlyingSteps V := by
  exact restrictEquivalence_inverse_underlyingSteps sφ pφ hφ hr V

@[simp] theorem coboundaryEquivalence_unitIso_hom_app_hom (V : Src) :
    ((E).unitIso.hom.app V).hom.iso.hom.hom = eqToHom (by
      simp only [Functor.id_obj, Functor.comp_obj, coboundaryEquivalence_module,
        coboundaryEquivalence_inverse_module, Mod.comap_obj_X]) := by
  exact unit_hom_of_restrict sφ pφ hφ hr V E rfl _

@[simp] theorem coboundaryEquivalence_unitIso_inv_app_hom (V : Src) :
    ((E).unitIso.inv.app V).hom.iso.hom.hom = eqToHom (by
      simp only [Functor.id_obj, Functor.comp_obj, coboundaryEquivalence_module,
        coboundaryEquivalence_inverse_module, Mod.comap_obj_X]) := by
  exact unit_inv_of_restrict sφ pφ hφ hr V E rfl _

@[simp] theorem coboundaryEquivalence_counitIso_hom_app_hom (V : Dst) :
    ((E).counitIso.hom.app V).hom.iso.hom.hom = eqToHom (by
      simp only [Functor.id_obj, Functor.comp_obj, coboundaryEquivalence_module,
        coboundaryEquivalence_inverse_module, Mod.comap_obj_X]) := by
  exact counit_hom_of_restrict sφ pφ hφ hr V E rfl _

@[simp] theorem coboundaryEquivalence_counitIso_inv_app_hom (V : Dst) :
    ((E).counitIso.inv.app V).hom.iso.hom.hom = eqToHom (by
      simp only [Functor.id_obj, Functor.comp_obj, coboundaryEquivalence_module,
        coboundaryEquivalence_inverse_module, Mod.comap_obj_X]) := by
  exact counit_inv_of_restrict sφ pφ hφ hr V E rfl _

@[simp] theorem coboundaryEquivalence_window (V : Src) (t : I → ℤ) :
    (⟨((E).functor.obj V).obj.W.X, window ((E).functor.obj V) t⟩ :
      Σ T : X.Modules, Subobject T) = ⟨V.obj.W.X, window V t⟩ := by
  apply window_of_underlyingSteps
  apply coboundaryEquivalence_steps

@[simp] theorem coboundaryEquivalence_inverse_window (V : Dst) (t : I → ℤ) :
    (⟨((E).inverse.obj V).obj.W.X, window ((E).inverse.obj V) t⟩ :
      Σ T : X.Modules, Subobject T) = ⟨V.obj.W.X, window V t⟩ := by
  apply window_of_underlyingSteps
  apply coboundaryEquivalence_inverse_steps

end AlgebraicGeometry.Scheme.Modules.Filtration.Filtered
