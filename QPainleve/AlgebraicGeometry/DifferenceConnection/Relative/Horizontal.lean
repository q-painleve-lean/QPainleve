/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.DifferenceConnection.Relative.Pullback
public import QPainleve.AlgebraicGeometry.Modules.Descent.PullHom
import QPainleve.AlgebraicGeometry.Modules.PoleBound
import TauCeti.AlgebraicGeometry.VectorBundle.DenseOpen

/-!
# A global equation for horizontal maps after change of base

Given a common denominator for two relative connections, an equation
between maps of modules on the entire scheme detects horizontal morphisms
on every equivariant test scheme with schematically dense pole complement.
There is no flatness hypothesis on the change of base.
-/

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.RelativeDifferenceConnection

variable {X Y : Scheme.{u}} {σ : X ⟶ X} {τ : Y ⟶ Y} {I : X.IdealSheafData}
    (p : Y ⟶ X) (e : p ≫ σ = τ ≫ p) (E : RelativeDifferenceConnection σ I)

open TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf (toModuleHom pullback_obj_obj)

open Functor.OplaxMonoidal Functor.LaxMonoidal
open TauCeti.AlgebraicGeometry.Descent Pseudofunctor

variable {D : X.IdealSheafData} (F : RelativeDifferenceConnection σ I)
    (a : E.sheaf.obj ⊗ D.sheaf ⟶ (Scheme.Modules.pullback σ).obj E.sheaf.obj)
    (b : F.sheaf.obj ⊗ D.sheaf ⟶ (Scheme.Modules.pullback σ).obj F.sheaf.obj)

/-- The equation on the full scheme for a map of pulled-back modules. -/
def IsClearedHorizontal
    (g : (Scheme.Modules.pullback p).obj E.sheaf.obj ⟶
      (Scheme.Modules.pullback p).obj F.sheaf.obj) : Prop :=
  let P := Scheme.Modules.pullback p
  P.map a ≫ pullHomMapObj (F := modulesPseudofunctor) σ g τ p p e.symm e.symm =
    (δ P E.sheaf.obj D.sheaf ≫ (g ▷ P.obj D.sheaf) ≫ μ P F.sheaf.obj D.sheaf) ≫ P.map b

/-- The cleared horizontal square compares the two composites on the test scheme. -/
theorem isClearedHorizontal_iff
    (g : (Scheme.Modules.pullback p).obj E.sheaf.obj ⟶
      (Scheme.Modules.pullback p).obj F.sheaf.obj) :
    IsClearedHorizontal p e E F (D := D) a b g ↔
      let P := Scheme.Modules.pullback p
      P.map a ≫ pullHomMapObj (F := modulesPseudofunctor) σ g τ p p e.symm e.symm =
        (δ P E.sheaf.obj D.sheaf ≫ (g ▷ P.obj D.sheaf) ≫ μ P F.sheaf.obj D.sheaf) ≫ P.map b :=
  Iff.rfl

/-- The underlying map of pulled-back modules, including for a horizontal
map which exists only after the change of base. -/
def underlyingMap
    (h : (pullback p e I).obj E ⟶ (pullback p e I).obj F) :=
  toModuleHom (j := p) (E := E.sheaf) (F := F.sheaf) h.hom.hom

/-- Compute the module map by forgetting the connection and the bundle structure. -/
theorem underlyingMap_def (h : (pullback p e I).obj E ⟶ (pullback p e I).obj F) :
    underlyingMap p e E F h =
      toModuleHom (j := p) (E := E.sheaf) (F := F.sheaf) h.hom.hom := (rfl)

/-- The underlying module map determines a morphism of connections. -/
theorem underlyingMap_injective : Function.Injective (underlyingMap p e E F) :=
  fun _ _ h ↦ hom_ext (FiniteLocallyFreeSheaf.hom_ext_of_toModuleHom_eq
    (j := p) (E := E.sheaf) (F := F.sheaf) h)

/-- Invertibility is detected on the underlying module map. -/
@[simp] theorem isIso_underlyingMap_iff
    (h : (pullback p e I).obj E ⟶ (pullback p e I).obj F) :
    IsIso (underlyingMap p e E F h) ↔ IsIso h := by
  rw [underlyingMap_def]
  erw [FiniteLocallyFreeSheaf.toModuleHom_def, isIso_comp_left_iff, isIso_comp_right_iff]
  exact isIso_iff_of_reflects_iso h
    (forget τ (I.comap p) ⋙ (Scheme.Modules.isFiniteLocallyFree Y).ι)

variable (hD : Epi ((Scheme.Modules.pullback (Scheme.Opens.ι (I.comap p).support.compl)).map
      ((Scheme.Modules.pullback p).map (D.tensorSheafι E.sheaf.obj))))
    (ha : E.ClearsPoles (D := D) a) (hb : F.ClearsPoles (D := D) b)

include ha hb

include hD in
/-- Every solution of the global equation lifts uniquely to a morphism of
connections, even if the pole complement is no longer dense on the new base. -/
theorem existsUnique_of_isClearedHorizontal
    {g : (Scheme.Modules.pullback p).obj E.sheaf.obj ⟶
      (Scheme.Modules.pullback p).obj F.sheaf.obj}
    (hg : IsClearedHorizontal p e E F (D := D) a b g) :
    ∃! h, underlyingMap p e E F h = g := by
  obtain ⟨f, rfl⟩ := FiniteLocallyFreeSheaf.toModuleHom_surjective
    (j := p) (E := E.sheaf) (F := F.sheaf) g
  let sq := (⟨Scheme.Hom.resLE_comp_ι p (I.compl_support_comap p).le⟩ :
    CommSq (p.resLE _ _ (I.compl_support_comap p).le) _ _ p)
  refine ⟨homMk (E := (pullback p e I).obj E) (F := (pullback p e I).obj F) f ?_,
    rfl, fun _ hh ↦ underlyingMap_injective p e E F hh⟩
  simp only [pullback_obj_iso]
  apply (pullbackIso_comm_iff p e E F f).mpr
  rw [isClearedHorizontal_iff] at hg
  rw [pullHomMapObj_eq_pullbackCompIsoOfCommSq (⟨e.symm⟩ : CommSq τ p p σ)] at hg
  exact pullback_comm_of_cleared_eq sq D a b E.openMap F.openMap
    ((clearsPoles_iff ..).mp ha) ((clearsPoles_iff ..).mp hb) _ _ hg

variable [QuasiCompact (Scheme.Opens.ι (I.comap p).support.compl)]
    [IsSchemeTheoreticallyDominant (Scheme.Opens.ι (I.comap p).support.compl)]

/-- On a schematically dense pole complement every morphism solves the
global equation. This direction works for any common ideal twist. -/
theorem isClearedHorizontal_underlyingMap
    (h : (pullback p e I).obj E ⟶ (pullback p e I).obj F) :
    IsClearedHorizontal p e E F (D := D) a b (underlyingMap p e E F h) := by
  have hh := comm h
  simp only [pullback_obj_iso] at hh
  rw [isClearedHorizontal_iff, underlyingMap_def]
  rw [pullHomMapObj_eq_pullbackCompIsoOfCommSq (⟨e.symm⟩ : CommSq τ p p σ)]
  apply hom_ext_of_pullback_map_eq (Scheme.Opens.ι (I.comap p).support.compl)
    (isFiniteLocallyFree_pullback p (isFiniteLocallyFree_pullback σ F.sheaf.property))
  exact pullback_map_cleared_eq_of_comm
    ⟨Scheme.Hom.resLE_comp_ι p (I.compl_support_comap p).le⟩
    D a b E.openMap F.openMap
    ((clearsPoles_iff ..).mp ha) ((clearsPoles_iff ..).mp hb) _ _
    ((pullbackIso_comm_iff p e E F h.hom.hom).mp hh)

include hD

/-- The solutions are exactly the underlying maps of morphisms of connections. -/
theorem isClearedHorizontal_iff_existsUnique
    (g : (Scheme.Modules.pullback p).obj E.sheaf.obj ⟶
      (Scheme.Modules.pullback p).obj F.sheaf.obj) :
    IsClearedHorizontal p e E F (D := D) a b g ↔ ∃! h, underlyingMap p e E F h = g := by
  refine ⟨existsUnique_of_isClearedHorizontal p e E F a b hD ha hb, ?_⟩
  rintro ⟨h, rfl, _⟩
  exact isClearedHorizontal_underlyingMap p e E F a b ha hb h

/-- Existence of an isomorphism is equivalent to an invertible solution. -/
theorem nonempty_iso_iff_exists_isClearedHorizontal :
    Nonempty ((pullback p e I).obj E ≅ (pullback p e I).obj F) ↔
      ∃ g, IsClearedHorizontal p e E F (D := D) a b g ∧ IsIso g := by
  constructor
  · rintro ⟨i⟩
    exact ⟨_, isClearedHorizontal_underlyingMap p e E F a b ha hb i.hom,
      (isIso_underlyingMap_iff ..).mpr inferInstance⟩
  · rintro ⟨g, hg, hi⟩
    obtain ⟨h, rfl, _⟩ := (isClearedHorizontal_iff_existsUnique p e E F a b hD ha hb g).mp hg
    have := (isIso_underlyingMap_iff ..).mp hi
    exact ⟨asIso h⟩

end TauCeti.AlgebraicGeometry.RelativeDifferenceConnection
