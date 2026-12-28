/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Descent.Labelled.Restriction
public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Descent
import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Arrows
import QPainleve.AlgebraicGeometry.Modules.Descent.Labelled.Property

/-!
# Effective fpqc descent of ordered ray filtrations

The transitions on the ambient quasicoherent sheaves must be linear
and identify the integer steps and the intermediate flag steps. Both
kinds of steps descend under the same identifications. The scalar and
rank conditions are then detected on the cover, also at collisions.
The operator and scalar list may be rescaled by a unit for each local ray.
-/

public noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.Limits (imageSubobject)
open CategoryTheory.Mod.Labelled
open CategoryTheory.Functor.LaxMonoidal
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent
open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.Scheme.Modules.Filtration.Ordered

universe u v

variable {Y : Scheme.{u}} {J : Type v} {T : J → Scheme.{u}} {f : ∀ l, T l ⟶ Y}
    {I D : Type*} {n : I → ℕ} {A : Y.Modules} [MonObj A]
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
    {Δ : qcohPseudofunctor.DescentData f} {W : QuasicoherentSheaf Y}
    (u : (qcohPseudofunctor.toDescentData f).obj W ≅ Δ)

local notation "E[" l "]" => qcohPullbackIsoOfToDescentDataIso u l
local notation "S" => OnObject (RayIndex n) Unit A
  (ObjectProperty.FullSubcategory.obj W : Y.Modules)
local notation "P" => IsOrdered j w b t d
local notation "Q[" l "]" => IsOrdered (k l) w (c l) (s l) d
local notation "F[" l "]" =>
  baseChange (w := w) (d := d) (f l) (a l) (hp l)
    (fun i ↦ Exists.elim (hbt l i) fun u hu ↦ Exists.intro (Units.val u) hu)

variable [∀ l, Flat (f l)] (hf : Sieve.ofArrows T f ∈ Scheme.fpqcTopology Y)

include hp hbt hf

/-- The ordered conditions can be tested on any realization. -/
theorem isOrdered_iff_restrictDescentStructure
    (X : OnObject (RayIndex n) Unit A (W.obj : Y.Modules)) :
    P X.labelled ↔ ∀ l, Q[l] (restrictDescentStructure a u X l).labelled := by
  let : X.labelled.W.X.IsQuasicoherent := W.property
  refine (isOrdered_iff_forall_baseChange f hf a hp hbt w d X.labelled).trans ?_
  exact forall_mapLabelled_iff_restrictDescentStructure a u X (fun l ↦ Q[l])

variable [∀ l, IsIso (a l)]

/-- For any realization, compatibility on overlaps is equivalent to unique
descent on its ambient sheaf, with the global filtration conditions. -/
theorem hasDescentStructure_iff_existsUnique (Z : LocalStructures (RayIndex n) Unit B Δ)
    (hZ : ∀ l, Q[l] (Z l).labelled) :
    HasDescentStructure a Z ↔
      ∃! X : S, P X.labelled ∧ Z = restrictDescentStructure a u X := by
  exact hasDescentStructure_iff_existsUnique_of_property a u hf P (fun l ↦ Q[l])
    (fun X ↦ (isOrdered_iff_restrictDescentStructure a hp hbt w d u hf X).mpr)
    Z hZ (fun l ↦ (hZ l).quasi_label)

/-- For a fixed realization, global ordered structures correspond bijectively
to compatible local ordered structures. -/
def descentEquiv :
    {X : S // P X.labelled} ≃
      {Z : LocalStructures (RayIndex n) Unit B Δ //
        (∀ l, Q[l] (Z l).labelled) ∧ HasDescentStructure a Z} := by
  exact descentStructureEquiv a u hf P (fun l ↦ Q[l])
    (fun X ↦ isOrdered_iff_restrictDescentStructure a hp hbt w d u hf X)
    (fun _ _ h ↦ h.quasi_label)

local notation "Φ" => descentEquiv a hp hbt w d u hf

@[simp] theorem descentEquiv_apply (X : {X : S // P X.labelled}) :
    (Φ X).val = restrictDescentStructure a u X.val := by
  unfold descentEquiv
  exact descentStructureEquiv_apply ..

@[simp] theorem restrictDescentStructure_symm
    (Z : {Z : LocalStructures (RayIndex n) Unit B Δ //
      (∀ l, Q[l] (Z l).labelled) ∧ HasDescentStructure a Z}) :
    restrictDescentStructure a u ((Φ).symm Z).val = Z.val := by
  unfold descentEquiv
  exact restrictDescentStructure_descentStructureEquiv_symm ..

/-- Descent on a prescribed realization, expressed by unique lifts of the
underlying identifications to ordered isomorphisms. -/
theorem hasDescentStructure_iff_lifts (Z : LocalStructures (RayIndex n) Unit B Δ)
    (hZ : ∀ l, Q[l] (Z l).labelled) :
    HasDescentStructure a Z ↔ ∃! X : S, ∃ hX : P X.labelled, ∀ l,
      ∃! t : (⟨(Z l).labelled, hZ l⟩ : Ordered (k l) w (c l) (s l) d) ⟶
        (F[l]).obj ⟨X.labelled, hX⟩, t.hom.iso.hom.hom = (E[l]).inv := by
  exact hasDescentStructure_iff_full_lifts a u hf P (fun l ↦ Q[l])
    (fun X ↦ (isOrdered_iff_restrictDescentStructure a hp hbt w d u hf X).mpr)
    (fun l M ↦ ((F[l]).obj M).property) Z hZ
    (fun l ↦ (hZ l).quasi_label)

/-- Effective descent including the construction of the underlying quasicoherent
sheaf. The action and the steps are unique on this realization, and the prescribed
local maps lift uniquely to the ordered groupoids. -/
theorem effective (Z : LocalStructures (RayIndex n) Unit B Δ)
    (hZ : ∀ l, Q[l] (Z l).labelled) (h : HasDescentStructure a Z) :
    ∃ (M : QuasicoherentSheaf Y) (v : (qcohPseudofunctor.toDescentData f).obj M ≅ Δ),
      ∃! X : OnObject (RayIndex n) Unit A (M.obj : Y.Modules), ∃ hX : P X.labelled, ∀ l,
        ∃! t : (⟨(Z l).labelled, hZ l⟩ : Ordered (k l) w (c l) (s l) d) ⟶
          (F[l]).obj ⟨X.labelled, hX⟩,
            t.hom.iso.hom.hom = (qcohPullbackIsoOfToDescentDataIso v l).inv := by
  exact HasDescentStructure.effective_of_property a hf P (fun l ↦ Q[l])
    (fun l M ↦ ((F[l]).obj M).property) Z hZ
    (fun l ↦ (hZ l).quasi_label) h
    (fun _ v X ↦ (isOrdered_iff_restrictDescentStructure a hp hbt w d v hf X).mpr)

end AlgebraicGeometry.Scheme.Modules.Filtration.Ordered
