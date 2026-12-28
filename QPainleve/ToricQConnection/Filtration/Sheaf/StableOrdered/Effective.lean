/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Descent.Labelled.Restriction
public import QPainleve.ToricQConnection.Filtration.Sheaf.StableOrdered.Descent
import QPainleve.AlgebraicGeometry.Modules.Descent.Labelled.Property

/-! # Effective descent in the stable ordered groupoid -/

public noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.Limits (imageSubobject)
open CategoryTheory.Mod.Labelled
open CategoryTheory.Functor.LaxMonoidal
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.Scheme.Modules.Filtration.StableOrdered

universe u v

variable {Y : Scheme.{u}} {J : Type v} {T : J → Scheme.{u}} {f : ∀ l, T l ⟶ Y}
    {I D : Type*} [Fintype I] {n : I → ℕ} {A : Y.Modules} [MonObj A]
    {B : ∀ l, (T l).Modules} [∀ l, MonObj (B l)]
    (a : ∀ l, B l ⟶ (pullback (f l)).obj A) [∀ l, IsMonHom (a l)]
    {L : D → Y.Modules} {K : ∀ l, D → (T l).Modules}
    {j : ∀ m, L m ⟶ A} {k : ∀ l m, K l m ⟶ B l}
    {b : I → (𝟙_ Y.Modules ⟶ A)} {c : ∀ l, I → (𝟙_ (T l).Modules ⟶ B l)}
    {t : ∀ i, Fin (n i) → Γ(Y, ⊤)} {s : ∀ l i, Fin (n i) → Γ(T l, ⊤)}
    (hp : ∀ l m, imageSubobject (k l m ≫ a l) =
      imageSubobject ((pullback (f l)).map (j m)))
    (hbt : ∀ l i, ∃ u : Γ(T l, ⊤)ˣ,
      c l i ≫ a l = globalSectionsSmul _ ↑u ≫ ε (pullback (f l)) ≫ (pullback (f l)).map (b i) ∧
        ∀ r, s l i r = (f l).appTop (t i r) * ↑u)
    (w : D → I → ℤ) (d : ∀ i, Fin (n i) → ℕ)
    {Δ : qcohPseudofunctor.DescentData f}
    [∀ l, Flat (f l)] [∀ l, IsIso (a l)] (hf : Sieve.ofArrows T f ∈ Scheme.fppfTopology Y)

local notation "P" => IsStableOrdered j w b t d
local notation "Q[" l "]" => IsStableOrdered (k l) w (c l) (s l) d
local notation "H[" l "]" => fun i ↦
  Exists.intro (Units.val (Exists.choose (hbt l i))) (Exists.choose_spec (hbt l i))
local notation "F[" l "]" => baseChange (w := w) (d := d) (f l) (a l) (hp l) (H[l])

include hp hbt hf

/-- Glue stable diagrams with compatible action and labels. The grade
rank hypothesis concerns the ambient ordered theory, independently of
stability. The lifts of the given identifications are unique on the
chosen realization of the quasicoherent sheaf. -/
theorem effective
    (hg : ∀ X : Ordered j w b t d, ∀ i r, isVectorBundleOfRank Y (∑ z, d i z)
      (Limits.cokernel (Subobject.ofLE _ _
        (X.property.steps.antitone i (Int.le_add_one (le_refl r))))))
    (Z : LocalStructures (RayIndex n) Unit B Δ)
    (hZ : ∀ l, Q[l] (Z l).labelled) (h : HasDescentStructure a Z) :
    ∃ (M : QuasicoherentSheaf Y) (v : (qcohPseudofunctor.toDescentData f).obj M ≅ Δ),
      ∃! X : OnObject (RayIndex n) Unit A (M.obj : Y.Modules), ∃ hX : P X.labelled, ∀ l,
        ∃! t : (⟨(Z l).labelled, hZ l⟩ : StableOrdered (k l) w (c l) (s l) d) ⟶
          (F[l]).obj ⟨X.labelled, hX⟩,
            t.hom.iso.hom.hom ≫ eqToHom (congrArg (fun U ↦ U.W.X)
              (baseChange_obj (w := w) (d := d) (f l) (a l) (hp l) (H[l])
                ⟨X.labelled, hX⟩)) = (qcohPullbackIsoOfToDescentDataIso v l).inv := by
  have detect (M : QuasicoherentSheaf Y) (v : (qcohPseudofunctor.toDescentData f).obj M ≅ Δ)
      (X : OnObject (RayIndex n) Unit A (M.obj : Y.Modules))
      (hX : ∀ l, Q[l] (restrictDescentStructure a v X l).labelled) : P X.labelled := by
    have : X.labelled.W.X.IsQuasicoherent := M.property
    apply (isStableOrdered_iff_forall_baseChange f hf a hp hbt w d X.labelled
      (fun h ↦ hg ⟨X.labelled, h⟩)).mpr
    exact (forall_mapLabelled_iff_restrictDescentStructure a v X (fun l ↦ Q[l])).mpr hX
  obtain ⟨M, v, H⟩ := HasDescentStructure.effective_of_property a
    (Scheme.fppfTopology_le_fpqcTopology _ hf) P (fun l ↦ Q[l])
    (fun l M ↦ M.property.baseChange (f l) (a l) (hp l) (H[l]))
    Z hZ (fun l ↦ (hZ l).quasi_label) h detect
  refine ⟨M, v, ?_⟩
  refine (existsUnique_congr fun X ↦ exists_congr fun hX ↦ forall_congr' fun l ↦ ?_).mpr H
  let V : StableOrdered (k l) w (c l) (s l) d :=
    ⟨_, hX.baseChange (f l) (a l) (hp l) (H[l])⟩
  suffices ∀ (U : StableOrdered (k l) w (c l) (s l) d) (he : U.obj = V.obj),
      (∃! t : (⟨(Z l).labelled, hZ l⟩ : StableOrdered (k l) w (c l) (s l) d) ⟶ U,
        t.hom.iso.hom.hom ≫ eqToHom (congrArg (fun D ↦ D.W.X) he) =
          (qcohPullbackIsoOfToDescentDataIso v l).inv) ↔ _ from
    this _ (baseChange_obj (f l) (a l) (hp l) (H[l]) ⟨X.labelled, hX⟩)
  intro U he
  obtain rfl : U = V := ObjectProperty.FullSubcategory.ext he
  simp only [eqToHom_refl, Category.comp_id]
  exact Iff.rfl

end AlgebraicGeometry.Scheme.Modules.Filtration.StableOrdered
