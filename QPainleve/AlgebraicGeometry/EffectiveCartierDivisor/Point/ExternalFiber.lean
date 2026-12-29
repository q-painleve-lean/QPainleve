/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Ext.PointLift.Basic
public import QPainleve.AlgebraicGeometry.IdealSheaf.Image.Pencil
public import QPainleve.AlgebraicGeometry.EffectiveCartierDivisor.Pencil
public import QPainleve.AlgebraicGeometry.EffectiveCartierDivisor.Point.Pencil

/-! # The external fibre of a normalized pencil through a closed rational point -/

public section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Pretriangulated MonoidalCategory
open DerivedCategory TauCeti.AlgebraicGeometry IsLocalRing
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier

variable {X : Scheme.{u}} [IsLocallyNoetherian X] [IsIntegral X] {I : X.IdealSheafData}

/-- A fixed complementary section determines the unique member through each
interior rational point of depth at least two, together with the point extension
and its scheme-theoretic annihilator. -/
theorem existsUnique_mem_support_imageIdealSheaf_sub_smul_of_sup_eq_top
    (R : Type u) [CommRing R] [X.Over (Spec (.of R))]
    (hI : I.IsEffectiveCartier) (hne : I ≠ ⊤)
    (s : I.sheaf ⟶ Modules.unit X) (hs : s.imageIdealSheaf ⊔ I = ⊤) :
      ∀ (x : X), IsClosed ({x} : Set X) → x ∉ I.support →
      Function.Bijective (algebraMap R (X.residueField x)) →
      2 ≤ depth (ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x)) →
      ∃! c : R,
        let b : I.sheaf ⟶ Modules.unit X := I.sheafι
        let t := s - c • b
        x ∈ t.imageIdealSheaf.support ∧ t.imageIdealSheaf ⊔ I = ⊤ ∧
        ∃ _ht : Mono t, ∀ δ : Ext.{u} (skyscraperResidueField x) I.sheaf 2, δ ≠ 0 →
          ∃ (M : X.Modules) (f : t.imageIdealSheaf.pushforwardSubscheme ⟶ M)
            (g : M ⟶ skyscraperResidueField x) (w : f ≫ g = 0)
            (h : (ShortComplex.mk f g w).ShortExact),
            h.extClass.comp t.shortExact_toPushforwardSubscheme_imageIdealSheaf.extClass
              (show 1 + 1 = 2 from rfl) = -δ ∧
            (∃ (hqc : M.IsQuasicoherent)
              (hf : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M, U)),
              @Modules.annihilator X M hqc hf = t.imageIdealSheaf) ∧
            ∀ U : X.Opens, Ideal.torsionOf Γ(X, U) Γ(M, U)
              (f.app U (t.imageIdealSheaf.toPushforwardSubscheme.app U (1 : Γ(X, U)))) =
                t.imageIdealSheaf.sections U := by
  intro x hx hb hr hd
  have := hI.isInvertible_sheaf
  let frame := (nonempty_linearEquiv_stalk_of_isInvertible I.sheaf x).some
  let b : I.sheaf ⟶ Modules.unit X := I.sheafι
  have he : b.imageIdealSheaf = I := I.imageIdealSheaf_sheafι
  obtain ⟨c, hc, hu⟩ :=
    Hom.existsUnique_mem_support_imageIdealSheaf_sub_smul R frame s b hr (he.symm ▸ hb)
  let t := s - c • b
  have ht : t.imageIdealSheaf ⊔ I = ⊤ := by
    simpa only [he, hs] using Hom.imageIdealSheaf_sub_smul_sup s b c
  have : Mono t := by
    apply InvertibleSheaf.mono_of_ne_zero_to_unit ⟨I.sheaf, inferInstance⟩ t
    intro hz
    rw [t.imageIdealSheaf_eq_bot_iff.mpr hz, bot_sup_eq] at ht
    exact hne ht
  refine ⟨c, ⟨hc, ht, ‹Mono t›, ?_⟩, fun d hd ↦ hu d hd.1⟩
  intro δ hδ
  let := HasDerivedCategory.standard X.Modules
  obtain ⟨A, i, p, hA⟩ := distinguished_cocone_triangle₂ (δ.hom ≫
    (shiftFunctorAdd' (DerivedCategory X.Modules) (1 : ℤ) 1 2 rfl).hom.app
      ((singleFunctor X.Modules 0).obj I.sheaf))
  obtain ⟨a, ha⟩ :=
    (exists_comp_eq_shift_map_iff_mem_support_imageIdealSheaf frame hx hδ hA t).mpr hc
  obtain ⟨G, u, π, hG⟩ := distinguished_cocone_triangle₂ a
  obtain ⟨M, e, f, g, w, h, _, _, hclass, _, hM, hv⟩ :=
    exists_shortExact_annihilator_eq_imageIdealSheaf_of_comp_eq_shift_map hδ hA hx hd t hG ha
  exact ⟨M, f, g, w, h, hclass, hM, hv⟩

/-- Start with a boundary with trivial normal bundle and an interior point
class. A single choice of complementary section works for every point. For
any nonzero class, splicing the extension with the Cartier sequence
recovers its negative. The ordinary sheaf and its unit section detect the member
of the pencil through the point with its full scheme structure. -/
theorem exists_pencil_annihilator_eq_imageIdealSheaf
    (R : Type u) [CommRing R] [X.Over (Spec (.of R))]
    (hI : I.IsEffectiveCartier) (hne : I ≠ ⊤)
    (hvan : Subsingleton (Cohomology (𝟙_ X.Modules) 1))
    (hn : LineBundleClass.mk
      ((InvertibleSheaf.pullback I.subschemeι).obj hI.toInvertibleSheaf.dual) = 1) :
    ∃ s : I.sheaf ⟶ Modules.unit X, s.imageIdealSheaf ⊔ I = ⊤ ∧
      ∀ (x : X), IsClosed ({x} : Set X) → x ∉ I.support →
      Function.Bijective (algebraMap R (X.residueField x)) →
      2 ≤ depth (ModuleCat.of (X.presheaf.stalk x) (X.presheaf.stalk x)) →
      ∃! c : R,
        let b : I.sheaf ⟶ Modules.unit X := I.sheafι
        let t := s - c • b
        x ∈ t.imageIdealSheaf.support ∧ t.imageIdealSheaf ⊔ I = ⊤ ∧
        ∃ _ht : Mono t, ∀ δ : Ext.{u} (skyscraperResidueField x) I.sheaf 2, δ ≠ 0 →
          ∃ (M : X.Modules) (f : t.imageIdealSheaf.pushforwardSubscheme ⟶ M)
            (g : M ⟶ skyscraperResidueField x) (w : f ≫ g = 0)
            (h : (ShortComplex.mk f g w).ShortExact),
            h.extClass.comp t.shortExact_toPushforwardSubscheme_imageIdealSheaf.extClass
              (show 1 + 1 = 2 from rfl) = -δ ∧
            (∃ (hqc : M.IsQuasicoherent)
              (hf : ∀ U : X.affineOpens, Module.Finite Γ(X, U) Γ(M, U)),
              @Modules.annihilator X M hqc hf = t.imageIdealSheaf) ∧
            ∀ U : X.Opens, Ideal.torsionOf Γ(X, U) Γ(M, U)
              (f.app U (t.imageIdealSheaf.toPushforwardSubscheme.app U (1 : Γ(X, U)))) =
                t.imageIdealSheaf.sections U := by
  obtain ⟨s, hs⟩ := hI.exists_imageIdealSheaf_sup_eq_top hvan hn
  exact ⟨s, hs, hI.existsUnique_mem_support_imageIdealSheaf_sub_smul_of_sup_eq_top R hne s hs⟩

end AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier
