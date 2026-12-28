/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.BaseChange
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Descent.Hom
import QPainleve.AlgebraicGeometry.Modules.Filtration.Descent.FullHom

/-!
# Gluing arrows in the ordered groupoids

It suffices to check agreement of the underlying forward sheaf maps on
pairwise overlaps. Individual covering maps need not be flat and the
algebra comparisons need only be epimorphisms.
-/

public noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.Limits (imageSubobject)
open CategoryTheory.Functor.LaxMonoidal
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
    (hb : ∀ l i, c l i ≫ a l = ε (pullback (f l)) ≫ (pullback (f l)).map (b i))
    (ht : ∀ l i r, (f l).appTop (t i r) = s l i r)
    {w : D → I → ℤ} {d : ∀ i, Fin (n i) → ℕ}
    {X Z : Ordered j w b t d}

local notation "F[" l "]" => baseChange (w := w) (d := d) (f l) (a l) (hp l) (hb l) (ht l)

variable [∀ l, Epi (a l)] (hf : Sieve.ofArrows T f ∈ Scheme.fpqcTopology Y)

include hf

/-- The overlap criterion for a unique global ordered arrow. -/
theorem existsUnique_hom_of_cover (g' : ∀ l, (F[l]).obj X ⟶ (F[l]).obj Z)
    (hg : MapsAgreeOnOverlaps f (M := X.obj.W.X) (N := Z.obj.W.X)
      (fun l ↦ (g' l).hom.iso.hom.hom)) :
    ∃! g : X ⟶ Z, ∀ l, (F[l]).map g = g' l := by
  let : Z.obj.W.X.IsQuasicoherent := Z.property.quasi
  exact existsUnique_fullHom_of_cover a (IsOrdered j w b t d)
    (fun l ↦ IsOrdered (k l) w (c l) (s l) d)
    (fun l M ↦ ((F[l]).obj M).property) hf (X := X) (Z := Z) g' hg

/-- The hom set of the global groupoid as the set of compatible families. -/
def homDescentEquiv (X Z : Ordered j w b t d) :
    (X ⟶ Z) ≃ {t : ∀ l, (F[l]).obj X ⟶ (F[l]).obj Z //
      MapsAgreeOnOverlaps f (M := X.obj.W.X) (N := Z.obj.W.X)
        (fun l ↦ (t l).hom.iso.hom.hom)} := by
  let : Z.obj.W.X.IsQuasicoherent := Z.property.quasi
  exact fullHomDescentEquiv a (IsOrdered j w b t d)
    (fun l ↦ IsOrdered (k l) w (c l) (s l) d)
    (fun l M ↦ ((F[l]).obj M).property) hf X Z

local notation "Φ" => homDescentEquiv a hp hb ht hf X Z

@[simp] theorem homDescentEquiv_apply (g : X ⟶ Z) (l : J) :
    (Φ g).val l = (F[l]).map g := by
  let : Z.obj.W.X.IsQuasicoherent := Z.property.quasi
  unfold homDescentEquiv
  exact fullHomDescentEquiv_apply ..

@[simp] theorem baseChange_homDescentEquiv_symm
    (t : {t : ∀ l, (F[l]).obj X ⟶ (F[l]).obj Z //
      MapsAgreeOnOverlaps f (M := X.obj.W.X) (N := Z.obj.W.X)
        (fun l ↦ (t l).hom.iso.hom.hom)}) (l : J) :
    (F[l]).map ((Φ).symm t) = t.val l := by
  rw [← homDescentEquiv_apply a hp hb ht hf, Equiv.apply_symm_apply]

end AlgebraicGeometry.Scheme.Modules.Filtration.Ordered
