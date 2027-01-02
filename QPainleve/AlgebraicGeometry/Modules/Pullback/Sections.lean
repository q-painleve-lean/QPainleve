/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

/-!
# Pullback of sections

The equivalence between global sections of a sheaf of modules and morphisms from
the structure sheaf commutes with pullback. The counit recovers a section over
an inverse image open from its pullback as a section of the pushforward.
-/

public section

open CategoryTheory MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- For an open immersion, sections pull back bijectively on opens contained in its image. -/
theorem bijective_pullbackSectionsLE_of_le_opensRange
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] (N : Y.Modules)
    {W : Y.Opens} {V : X.Opens} (hW : W ≤ f.opensRange) (h : f ⁻¹ᵁ W = V) :
    Function.Bijective (f.pullbackSectionsLE N W V h.ge) := by
  subst V
  rw [funext (f.pullbackSectionsLE_self N W)]
  exact f.bijective_pullbackSections_of_le_opensRange N W hW

open Scheme.Modules in
/-- Evaluation on the pullback of a section of the pushforward recovers the original section. -/
@[simp]
theorem counit_app_pullbackSections {X Y : Scheme.{u}} (f : X ⟶ Y) (M : X.Modules)
    (U : Y.Opens) (s : Γ(M, f ⁻¹ᵁ U)) :
    dsimp% only [Functor.comp_obj, Functor.id_obj, pushforward_obj_obj]
      (((pullbackPushforwardAdjunction f).counit.app M).app (f ⁻¹ᵁ U)
        (f.pullbackSections ((pushforward f).obj M) U s)) = s := by
  have h := pullbackPushforwardAdjunction_homEquiv_app_apply f
    ((pullbackPushforwardAdjunction f).counit.app M) U s
  rw [Adjunction.homEquiv_unit, Adjunction.right_triangle_components] at h
  exact h.symm

/-- Pulling back the morphism of a global section gives the morphism of its pullback. -/
theorem unitHomEquivTop_pullback {X Y : Scheme.{u}} (f : X ⟶ Y)
    {M : Y.Modules} (s : 𝟙_ Y.Modules ⟶ M) :
    ((Modules.pullback f).obj M).unitHomEquivTop
        ((Modules.pullbackObjUnitIso f).inv ≫ (Modules.pullback f).map s) =
      f.pullbackSections M ⊤ (M.unitHomEquivTop s) :=
  ((Equiv.symm_apply_eq _).mp ((Modules.unitHomEquivTop_symm_pullbackSections f M _).trans
    (congrArg (fun t ↦ (Modules.pullbackObjUnitIso f).inv ≫ (Modules.pullback f).map t)
      (M.unitHomEquivTop.symm_apply_apply s)))).symm

open Scheme.Modules in
/-- Transport a comparison of pulled-back sections across a map of sources and
an isomorphism of targets, over any open of the base. -/
theorem app_pullbackSections_of_iso {X Y : Scheme.{u}} (p : Y ⟶ X)
    {M M' : X.Modules} {N N' : Y.Modules} (U : X.Opens) (a : M ⟶ M') (b : N ≅ N')
    (i : (pullback p).obj M' ⟶ N') (s : Γ(M, U)) (t : Γ(N, p ⁻¹ᵁ U))
    (h : i.app (p ⁻¹ᵁ U) (p.pullbackSections M' U (a.app U s)) = b.hom.app (p ⁻¹ᵁ U) t) :
    ((pullback p).map a ≫ i ≫ b.inv).app (p ⁻¹ᵁ U) (p.pullbackSections M U s) = t := by
  erw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    p.pullbackSections_naturality M U a s, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, h, Iso.modules_hom_inv_id_app_apply]

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme.Modules

section

variable {X : Scheme.{u}}

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

local notation "φ(" V ")" =>
  CategoryTheory.Iso.commRingCatIsoToRingEquiv
    (asIso (Scheme.Hom.appLE (Scheme.Opens.ι V) V ⊤ (ge_of_eq (Scheme.Opens.ι_preimage_self V))))

/-- Sections on an open identify semilinearly with global sections of the
pullback along its inclusion, over the canonical isomorphism of rings. -/
noncomputable def pullbackSectionsEquiv (U : X.Opens) (M : X.Modules) :
    Γ(M, U) ≃ₛₗ[(φ(U) : Γ(X, U) →+* Γ(U.toScheme, ⊤))] Γ((pullback U.ι).obj M, ⊤) :=
  LinearEquiv.ofBijective
    (σ₁₂ := (φ(U) : Γ(X, U) →+* Γ(U.toScheme, ⊤)))
    (U.ι.pullbackSectionsLE M U ⊤ U.ι_preimage_self.ge) (M.bijective_pullbackSectionsLE_ι U ⊤ rfl)

@[simp↓] theorem pullbackSectionsEquiv_apply (U : X.Opens) (M : X.Modules) (s : Γ(M, U)) :
    pullbackSectionsEquiv U M s = U.ι.pullbackSectionsLE M U ⊤ U.ι_preimage_self.ge s := by
  rfl

@[simp↓] theorem pullbackSectionsEquiv_symm_pullbackSectionsLE
    (U : X.Opens) (M : X.Modules) (s : Γ(M, U)) :
    (pullbackSectionsEquiv U M).symm (U.ι.pullbackSectionsLE M U ⊤ U.ι_preimage_self.ge s) = s :=
  (pullbackSectionsEquiv U M).symm_apply_apply s

@[simp↓] theorem pullbackSectionsLE_pullbackSectionsEquiv_symm
    (U : X.Opens) (M : X.Modules) (s : Γ((pullback U.ι).obj M, ⊤)) :
    U.ι.pullbackSectionsLE M U ⊤ U.ι_preimage_self.ge ((pullbackSectionsEquiv U M).symm s) = s :=
  (pullbackSectionsEquiv U M).apply_symm_apply s

end

/-- Compose two comparisons of pulled-back sections after transporting the first section
and identifying the two parenthesizations of the composite. -/
theorem pullback_step {A B C D : Scheme.{u}} (s : A ⟶ B) (g : B ⟶ C)
    (f : C ⟶ D) (N : D.Modules) {R Q : B.Modules} {K : C.Modules}
    {t : R ⟶ Q} {u : Q ⟶ (pullback g).obj K} {v : K ⟶ (pullback f).obj N}
    {r : 𝟙_ A.Modules ⟶ (pullback s).obj R} {q : 𝟙_ A.Modules ⟶ (pullback s).obj Q}
    {k : 𝟙_ A.Modules ⟶ (pullback (s ≫ g)).obj K}
    {l : 𝟙_ A.Modules ⟶ (pullback ((s ≫ g) ≫ f)).obj N}
    {l' : 𝟙_ A.Modules ⟶ (pullback (s ≫ g ≫ f)).obj N}
    (ht : r ≫ (pullback s).map t = q)
    (hu : q ≫ (pullback s).map u = k ≫ (pullbackComp s g).inv.app K)
    (hv : k ≫ (pullback (s ≫ g)).map v = l ≫ (pullbackComp (s ≫ g) f).inv.app N)
    (hl : l ≫ eqToHom (congrArg (fun z ↦ (pullback z).obj N) (Category.assoc s g f)) = l') :
    r ≫ (pullback s).map (t ≫ u ≫ (pullback g).map v ≫ (pullbackComp g f).hom.app N) =
      l' ≫ (pullbackComp s (g ≫ f)).inv.app N := by
  simp only [Functor.map_comp]
  rw [← Category.assoc, ht, ← Category.assoc, hu, Category.assoc]
  erw [← (pullbackComp s g).inv.naturality_assoc v,
    pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app]
  rw [← Category.assoc, hv, Category.assoc, Iso.inv_hom_id_app_assoc, ← Category.assoc, hl]

end AlgebraicGeometry.Scheme.Modules
