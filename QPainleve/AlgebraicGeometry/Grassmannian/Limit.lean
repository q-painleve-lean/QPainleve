/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Grassmannian.Relative.Functor
import Mathlib.AlgebraicGeometry.AffineTransitionLimit

/-!
# Vector bundle quotients over cofiltered limits

A fixed-rank locally free quotient descends together with the quotient
map. The source is pulled back from a finitely presented module on the
base of the system, so its relative Grassmannian is locally of finite
presentation. A factorization of the classifying morphism then supplies
both the descended quotient and its comparison with the given one.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

universe u

namespace CategoryTheory.Limits.IsLimit

variable {I : Type u} [Category.{u} I] [IsCofiltered I] {D : I ⥤ Scheme.{u}}
    [∀ {i j : I} (a : i ⟶ j), IsAffineHom (D.map a)]
    [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    {c : Cone D} (hc : IsLimit c)

include hc

/-- A locally free quotient of fixed rank on a cofiltered limit of qcqs
schemes with affine transition maps descends to a stage. The identification
of the quotient on the limit preserves the given projection. -/
theorem exists_epi_pullback_of_isConstantRank
    {S : Scheme.{u}} (t : D ⟶ (Functor.const I).obj S) {g : c.pt ⟶ S}
    (ht : c.π ≫ t = (Functor.const I).map g)
    {E : S.Modules} [E.IsFinitePresentation] {Q : FiniteLocallyFreeSheaf c.pt}
    (p : (Scheme.Modules.pullback g).obj E ⟶ Q.obj) [Epi p] {r : ℕ}
    (hr : ∀ x, Q.rank x = r) :
    ∃ (i : I) (V : FiniteLocallyFreeSheaf (D.obj i)) (_ : ∀ x, V.rank x = r)
      (q : (Scheme.Modules.pullback (t.app i)).obj E ⟶ V.obj) (_ : Epi q)
      (e : Q.obj ≅ (Scheme.Modules.pullback (c.π.app i)).obj V.obj),
      p ≫ e.hom = (pullbackCongr (show c.π.app i ≫ t.app i = g from
        congr_app ht i).symm).hom.app E ≫ (pullbackComp _ _).inv.app E ≫
          (Scheme.Modules.pullback (c.π.app i)).map q := by
  let a := p.grassmannianClassifyingHom hr
  have ha := p.grassmannianClassifyingHom_toBase hr
  obtain ⟨i, b, hb, hb'⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    D t (E.grassmannianToBase r) c hc a (by rw [show a ≫ _ = g from ha, ht])
  have hi : c.π.app i ≫ t.app i = g := congr_app ht i
  let e := Scheme.Hom.grassmannianClassifiedQuotientPullbackIso (c.π.app i) hi b hb' ha hb
  refine ⟨i, (t.app i).grassmannianClassifiedQuotient b hb',
    (t.app i).rank_grassmannianClassifiedQuotient b hb',
    (t.app i).grassmannianClassifiedQuotientπ b hb', inferInstance,
    (p.grassmannianClassifiedQuotientIso hr).symm ≪≫ e, ?_⟩
  have h := p.grassmannianClassifiedQuotientπ_grassmannianClassifiedQuotientIso_hom hr
  rw [Iso.trans_hom, Iso.symm_hom, ← Category.assoc, (Iso.comp_inv_eq _).mpr h.symm]
  exact Scheme.Hom.grassmannianClassifiedQuotientπ_grassmannianClassifiedQuotientPullbackIso_hom
    (c.π.app i) hi b hb' ha hb

/-- A fixed-rank bundle with finitely many generating sections on a
cofiltered limit comes from a bundle of the same rank at a finite stage. -/
theorem exists_pullback_obj_iso_of_generatingSections
    (Q : FiniteLocallyFreeSheaf c.pt) {r : ℕ} (hr : ∀ x, Q.rank x = r)
    (σ : Q.obj.GeneratingSections) [hσ : σ.IsFiniteType] :
    ∃ (i : I) (V : FiniteLocallyFreeSheaf (D.obj i)), (∀ x, V.rank x = r) ∧
      Nonempty ((Scheme.Modules.pullback (c.π.app i)).obj V.obj ≅ Q.obj) := by
  let S := ⊤_ Scheme.{u}
  let g : c.pt ⟶ S := terminal.from _
  let t : D ⟶ (Functor.const I).obj S :=
    { app i := terminal.from _
      naturality _ _ _ := terminal.hom_ext _ _ }
  have ht : c.π ≫ t = (Functor.const I).map g := by
    ext i : 2
    exact terminal.hom_ext _ _
  let M : S.Modules := SheafOfModules.free σ.I
  let N : c.pt.Modules := SheafOfModules.free σ.I
  have : Finite σ.I := hσ.finite
  have : M.IsFinitePresentation := (isFiniteLocallyFree_free S σ.I).2
  let a : (Scheme.Modules.pullback g).obj M ≅ N :=
    SheafOfModules.pullbackObjFreeIso g.toRingCatSheafHom σ.I
  let q : N ⟶ Q.obj := σ.π
  have : Epi q := σ.epi
  obtain ⟨i, V, hV, _, _, e, _⟩ :=
    hc.exists_epi_pullback_of_isConstantRank t ht (a.hom ≫ q) hr
  exact ⟨i, V, hV, ⟨e.symm⟩⟩

end CategoryTheory.Limits.IsLimit
