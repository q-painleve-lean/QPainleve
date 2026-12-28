/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.BaseChange
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Descent.Hom
import QPainleve.AlgebraicGeometry.Modules.Filtration.Descent.FullHom

/-!
# Gluing arrows in the filtered groupoids

It suffices to check agreement of the underlying forward sheaf maps on
pairwise overlaps. Individual covering maps need not be flat and the
algebra comparisons need only be epimorphisms.
-/

public noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.Functor.LaxMonoidal
open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.Scheme.Modules.Filtration.Filtered

universe u v

variable {Y : Scheme.{u}} {J : Type v} {T : J → Scheme.{u}} {f : ∀ l, T l ⟶ Y}
    {I D : Type*} {A : Y.Modules} [MonObj A] {B : ∀ l, (T l).Modules} [∀ l, MonObj (B l)]
    (a : ∀ l, B l ⟶ (pullback (f l)).obj A) [∀ l, IsMonHom (a l)]
    {L : D → Y.Modules} {K : ∀ l, D → (T l).Modules}
    {j : ∀ m, L m ⟶ A} {k : ∀ l m, K l m ⟶ B l}
    {q : Γ(Y, ⊤)ˣ} {r : ∀ l, Γ(T l, ⊤)ˣ}
    {c : I → (𝟙_ Y.Modules ⟶ A)} {b : ∀ l, I → (𝟙_ (T l).Modules ⟶ B l)}
    (p : ∀ l m, K l m ⟶ (pullback (f l)).obj (L m)) [∀ l m, Epi (p l m)]
    (hp : ∀ l m, k l m ≫ a l = p l m ≫ (pullback (f l)).map (j m))
    (hq : ∀ l, (f l).appTop ↑q = ↑(r l))
    (hc : ∀ l i, b l i ≫ a l = ε (pullback (f l)) ≫ (pullback (f l)).map (c i))
    {w : D → I → ℤ} [Fintype I] {d : I → ℤ} {e : ℤ}
    {X Z : Filtered j w q c d e}

local notation "F[" l "]" => Filtered.baseChange (w := w) (d := d) (e := e) (f l) (a l)
  (p l) (hp l) (hq l) (hc l)

variable [∀ l, Epi (a l)] (hf : Sieve.ofArrows T f ∈ Scheme.fpqcTopology Y)

include hf

/-- The overlap criterion for a unique global filtered arrow. -/
theorem existsUnique_hom_of_cover (t : ∀ l, (F[l]).obj X ⟶ (F[l]).obj Z)
    (ht : MapsAgreeOnOverlaps f (M := X.obj.W.X) (N := Z.obj.W.X)
      (fun l ↦ (t l).hom.iso.hom.hom)) :
    ∃! g : X ⟶ Z, ∀ l, (F[l]).map g = t l := by
  let : Z.obj.W.X.IsQuasicoherent := (filteredAt_iff.mp Z.property).1.quasi
  exact existsUnique_fullHom_of_cover a (filteredAt j w q c d e)
    (fun l ↦ filteredAt (k l) w (r l) (b l) d e)
    (fun l M ↦ ((F[l]).obj M).property) hf (X := X) (Z := Z) t ht

/-- The hom set of the global groupoid as the set of compatible families. -/
def homDescentEquiv (X Z : Filtered j w q c d e) :
    (X ⟶ Z) ≃ {t : ∀ l, (F[l]).obj X ⟶ (F[l]).obj Z //
      MapsAgreeOnOverlaps f (M := X.obj.W.X) (N := Z.obj.W.X)
        (fun l ↦ (t l).hom.iso.hom.hom)} := by
  let : Z.obj.W.X.IsQuasicoherent := (filteredAt_iff.mp Z.property).1.quasi
  exact fullHomDescentEquiv a (filteredAt j w q c d e)
    (fun l ↦ filteredAt (k l) w (r l) (b l) d e)
    (fun l M ↦ ((F[l]).obj M).property) hf X Z

local notation "Φ" => homDescentEquiv a p hp hq hc hf X Z

@[simp] theorem homDescentEquiv_apply (g : X ⟶ Z) (l : J) :
    (Φ g).val l = (F[l]).map g := by
  let : Z.obj.W.X.IsQuasicoherent := (filteredAt_iff.mp Z.property).1.quasi
  unfold homDescentEquiv
  exact fullHomDescentEquiv_apply ..

@[simp] theorem baseChange_homDescentEquiv_symm
    (t : {t : ∀ l, (F[l]).obj X ⟶ (F[l]).obj Z //
      MapsAgreeOnOverlaps f (M := X.obj.W.X) (N := Z.obj.W.X)
        (fun l ↦ (t l).hom.iso.hom.hom)}) (l : J) :
    (F[l]).map ((Φ).symm t) = t.val l := by
  rw [← homDescentEquiv_apply a p hp hq hc hf, Equiv.apply_symm_apply]

end AlgebraicGeometry.Scheme.Modules.Filtration.Filtered
