/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Groupoid
public import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Comap

/-!
# Restriction of scalars with the same homogeneous images
-/

public noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.Mod (Labelled)

namespace AlgebraicGeometry.Scheme.Modules.Filtration

universe u

variable {Y : Scheme.{u}} {I D : Type*} {A B : Y.Modules} [MonObj A] [MonObj B]
    {L K : D → Y.Modules} {j : ∀ m, L m ⟶ A} {k : ∀ m, K m ⟶ B} {w : D → I → ℤ}
    {q : Γ(Y, ⊤)ˣ} {c : I → (𝟙_ Y.Modules ⟶ A)} {b : I → (𝟙_ Y.Modules ⟶ B)}

section

variable (a : B ⟶ A) [IsMonHom a] (p : ∀ m, K m ⟶ L m) [∀ m, Epi (p m)]
    (hp : ∀ m, k m ≫ a = p m ≫ j m) (hc : ∀ i, b i ≫ a = c i)

include hp hc in
/-- Equality of homogeneous images and of distinguished sections suffices to
preserve and reflect the action conditions under restriction of scalars. -/
theorem Compatible.restrict_iff (X : Labelled I ℤ A) :
    Compatible k w q b ((Labelled.restrict a).obj X) ↔ Compatible j w q c X := by
  let W := (Mod.comap a).obj X.W
  have hm (m : D) (U : Subobject X.W.X) :
      Action.actionImage W (k m) U = Action.actionImage X.W (j m) U :=
    Action.actionImage_restrict X.W a (p m) (hp m) U
  have hs (i : I) : Action.operator W (b i) = Action.operator X.W (c i) :=
    (Action.operator_restrict X.W a (b i)).trans (congrArg (Action.operator X.W) (hc i))
  constructor
  · intro h
    refine ⟨h.quasi, h.universal, fun m i n ↦ (hm m _).symm.trans (h.homogeneous m i n), ?_⟩
    intro i n
    rw [← hs]
    exact h.scalar i n
  · intro h
    refine ⟨h.quasi, h.universal, fun m i n ↦ (hm m _).trans (h.homogeneous m i n), ?_⟩
    intro i n
    have H := h.scalar i n
    rw [← hs] at H
    exact H

end

variable [Fintype I] {d : I → ℤ} {e : ℤ}
    (a : B ≅ A) [IsMonHom a.hom] (p : ∀ m, K m ⟶ L m) [∀ m, Epi (p m)]
    (hp : ∀ m, k m ≫ a.hom = p m ≫ j m) (hc : ∀ i, b i ≫ a.hom = c i)

/-- Transport along an algebra isomorphism by restricting the labelled objects.
Both step and arrow equalities below need the module projections to reduce. -/
@[expose] def Filtered.restrictEquivalence :
    Filtered j w q c d e ≌ Filtered k w q b d e :=
  (Labelled.restrictEquivalence a).congrFullSubcategory (by
    funext X
    apply propext
    change filteredAt k w q b d e ((Labelled.restrict a.hom).obj X) ↔ _
    rw [filteredAt_iff, filteredAt_iff]
    exact and_congr (Compatible.restrict_iff a.hom p hp hc X) Iff.rfl)

local notation "R" => Filtered.restrictEquivalence (w := w) (d := d) (e := e) (q := q) a p hp hc

namespace Filtered

/-- The forward action is obtained by restriction along the algebra map. -/
@[simp] theorem restrictEquivalence_module (X : Filtered j w q c d e) :
    ((R).functor.obj X).obj.W = (Mod.comap a.hom).obj X.obj.W := by rfl

/-- Restriction of scalars keeps each step. -/
@[simp] theorem restrictEquivalence_step (X : Filtered j w q c d e) (i : I) (n : ℤ) :
    ((R).functor.obj X).obj.step i n = X.obj.step i n := by rfl

/-- Restriction preserves the full system of steps with its carrier. -/
@[simp] theorem restrictEquivalence_underlyingSteps (V : Filtered j w q c d e) :
    underlyingSteps ((R).functor.obj V) = underlyingSteps V := by
  rw [underlyingSteps_eq, underlyingSteps_eq]
  rfl

/-- The forward functor restricts module isomorphisms. -/
@[simp] theorem restrictEquivalence_map_iso {X Z : Filtered j w q c d e} (f : X ⟶ Z) :
    ((R).functor.map f).hom.iso = (Mod.comap a.hom).mapIso f.hom.iso := by rfl

/-- Keeping every step also keeps its intersection at every multi-index. -/
@[simp] theorem restrictEquivalence_window (X : Filtered j w q c d e) (t : I → ℤ) :
    window ((R).functor.obj X) t = window X t := by
  simp only [window_eq_iInf, restrictEquivalence_step]
  rfl

/-- The inverse restricts the action along the inverse algebra map. -/
@[simp] theorem restrictEquivalence_inverse_module (X : Filtered k w q b d e) :
    ((R).inverse.obj X).obj.W = (Mod.comap a.inv).obj X.obj.W := by rfl

/-- The inverse functor keeps each step. -/
@[simp] theorem restrictEquivalence_inverse_step (X : Filtered k w q b d e) (i : I) (n : ℤ) :
    ((R).inverse.obj X).obj.step i n = X.obj.step i n := by rfl

/-- So does restriction along the inverse. -/
@[simp] theorem restrictEquivalence_inverse_underlyingSteps (V : Filtered k w q b d e) :
    underlyingSteps ((R).inverse.obj V) = underlyingSteps V := by
  rw [underlyingSteps_eq, underlyingSteps_eq]
  rfl


/-- The inverse functor restricts isomorphisms along the inverse algebra map. -/
@[simp] theorem restrictEquivalence_inverse_map_iso {X Z : Filtered k w q b d e} (f : X ⟶ Z) :
    ((R).inverse.map f).hom.iso = (Mod.comap a.inv).mapIso f.hom.iso := by rfl

/-- Keeping every step also keeps its intersection at every multi-index. -/
@[simp] theorem restrictEquivalence_inverse_window (X : Filtered k w q b d e) (t : I → ℤ) :
    window ((R).inverse.obj X) t = window X t := by
  simp only [window_eq_iInf, restrictEquivalence_inverse_step]
  rfl

@[simp] theorem restrictEquivalence_unitIso_hom_app_hom (X : Filtered j w q c d e) :
    ((R).unitIso.hom.app X).hom.iso.hom.hom = 𝟙 X.obj.W.X :=
  Labelled.restrictEquivalence_unitIso_hom_app_hom a X.obj

@[simp] theorem restrictEquivalence_unitIso_inv_app_hom (X : Filtered j w q c d e) :
    ((R).unitIso.inv.app X).hom.iso.hom.hom = 𝟙 X.obj.W.X :=
  Labelled.restrictEquivalence_unitIso_inv_app_hom a X.obj

@[simp] theorem restrictEquivalence_counitIso_hom_app_hom (X : Filtered k w q b d e) :
    ((R).counitIso.hom.app X).hom.iso.hom.hom = 𝟙 X.obj.W.X :=
  Labelled.restrictEquivalence_counitIso_hom_app_hom a X.obj

@[simp] theorem restrictEquivalence_counitIso_inv_app_hom (X : Filtered k w q b d e) :
    ((R).counitIso.inv.app X).hom.iso.hom.hom = 𝟙 X.obj.W.X :=
  Labelled.restrictEquivalence_counitIso_inv_app_hom a X.obj

section

variable {D : Type*} {A B : Y.Modules} [MonObj A] [MonObj B]
    {L K : D → Y.Modules} {j : ∀ m, L m ⟶ A} {k : ∀ m, K m ⟶ B} {w : D → I → ℤ}
    {q : Γ(Y, ⊤)ˣ} {c : I → (𝟙_ Y.Modules ⟶ A)} {b : I → (𝟙_ Y.Modules ⟶ B)}
    {d : I → ℤ} {e : ℤ} (s : B ≅ A) [IsMonHom s.hom] (p : ∀ m, K m ⟶ L m)
    [∀ m, Epi (p m)] (hp : ∀ m, k m ≫ s.hom = p m ≫ j m) (hc : ∀ i, b i ≫ s.hom = c i)

/-- The hom component of the unit of an equivalence identified with restriction
is the identity after transport along the carrier equality. -/
theorem restrictEquivalence_unit_hom_of_eq (V : Filtered j w q c d e)
    (G : Filtered j w q c d e ≌ Filtered k w q b d e) (hG : G = restrictEquivalence s p hp hc)
    (hV : V.obj.W.X = (G.inverse.obj (G.functor.obj V)).obj.W.X) :
    (G.unitIso.hom.app V).hom.iso.hom.hom = eqToHom hV := by
  subst G
  rw [restrictEquivalence_unitIso_hom_app_hom]
  rfl

/-- The inv component of the unit of an equivalence identified with restriction
is the identity after transport along the carrier equality. -/
theorem restrictEquivalence_unit_inv_of_eq (V : Filtered j w q c d e)
    (G : Filtered j w q c d e ≌ Filtered k w q b d e) (hG : G = restrictEquivalence s p hp hc)
    (hV : (G.inverse.obj (G.functor.obj V)).obj.W.X = V.obj.W.X) :
    (G.unitIso.inv.app V).hom.iso.hom.hom = eqToHom hV := by
  subst G
  rw [restrictEquivalence_unitIso_inv_app_hom]
  rfl

/-- The hom component of the counit of an equivalence identified with restriction
is the identity after transport along the carrier equality. -/
theorem restrictEquivalence_counit_hom_of_eq (V : Filtered k w q b d e)
    (G : Filtered j w q c d e ≌ Filtered k w q b d e) (hG : G = restrictEquivalence s p hp hc)
    (hV : (G.functor.obj (G.inverse.obj V)).obj.W.X = V.obj.W.X) :
    (G.counitIso.hom.app V).hom.iso.hom.hom = eqToHom hV := by
  subst G
  rw [restrictEquivalence_counitIso_hom_app_hom]
  rfl

/-- The inv component of the counit of an equivalence identified with restriction
is the identity after transport along the carrier equality. -/
theorem restrictEquivalence_counit_inv_of_eq (V : Filtered k w q b d e)
    (G : Filtered j w q c d e ≌ Filtered k w q b d e) (hG : G = restrictEquivalence s p hp hc)
    (hV : V.obj.W.X = (G.functor.obj (G.inverse.obj V)).obj.W.X) :
    (G.counitIso.inv.app V).hom.iso.hom.hom = eqToHom hV := by
  subst G
  rw [restrictEquivalence_counitIso_inv_app_hom]
  rfl

end

end Filtered

end AlgebraicGeometry.Scheme.Modules.Filtration
