/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module


public import QPainleve.LinearAlgebra.Quotient.Pi.Basic

/-!
# Subquotients computed by simultaneous approximation

If a map to a product fills each tuple of classes in the product of
subquotients, the induced subquotient of its domain computes that product.
The map need not be injective and the denominators need not be contained
in the numerators.
-/

public noncomputable section

namespace Submodule.Subquotient

variable {R W ι : Type*} [Ring R] [AddCommGroup W] [Module R W]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (f : W →ₗ[R] ∀ i, M i) {P : Submodule R W} {S L : ∀ i, Submodule R (M i)}
    (hp : P ≤ (Submodule.pi Set.univ S).comap f)
    (hs : Submodule.pi Set.univ S ≤ P.map f ⊔ Submodule.pi Set.univ L)

/-- Representatives in the domain of a linear map compute the product of
the local subquotients when they approximate all tuples simultaneously. -/
def piEquivOfLeSup :
    P.Subquotient ((Submodule.pi Set.univ L).comap f) ≃ₗ[R] ∀ i, (S i).Subquotient (L i) :=
  (LinearEquiv.ofBijective (map f hp (le_refl ((Submodule.pi Set.univ L).comap f)))
    ⟨(map_injective_iff ..).mpr inf_le_right, (map_surjective_iff ..).mpr hs⟩).trans
    (piEquiv S L)

@[simp↓] theorem piEquivOfLeSup_mk (x : P) (i : ι) :
    piEquivOfLeSup f hp hs (Quotient.mk x) i =
      Quotient.mk (⟨f x i, mem_pi.mp (hp x.property) i (Set.mem_univ _)⟩ : S i) := by
  change piEquiv S L (map f hp (le_refl ((Submodule.pi Set.univ L).comap f)) (Quotient.mk x)) i = _
  rw [map_mk, piEquiv_mk]

/-- A common representative recovers the class in the domain. -/
@[simp] theorem piEquivOfLeSup_symm_apply (x : P) :
    (piEquivOfLeSup f hp hs).symm (fun i ↦
      Quotient.mk (⟨f x i, mem_pi.mp (hp x.property) i (Set.mem_univ _)⟩ : S i)) =
      Quotient.mk x := by
  apply (piEquivOfLeSup f hp hs).symm_apply_eq.mpr
  funext i
  rw [piEquivOfLeSup_mk]

/-- Compatibility with maps between spaces of representatives inducing
coordinatewise maps on the local subquotients. The two ways of evaluating
a representative only have to agree modulo the target denominators. -/
theorem piEquivOfLeSup_map {W' : Type*} [AddCommGroup W'] [Module R W']
    {N : ι → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    (g : W' →ₗ[R] ∀ i, N i) {P' : Submodule R W'} {S' L' : ∀ i, Submodule R (N i)}
    (hp' : P' ≤ (Submodule.pi Set.univ S').comap g)
    (hs' : Submodule.pi Set.univ S' ≤ P'.map g ⊔ Submodule.pi Set.univ L')
    (a : W →ₗ[R] W') (b : ∀ i, M i →ₗ[R] N i) (ha : P ≤ P'.comap a)
    (hb : ∀ i, S i ≤ (S' i).comap (b i)) (hl : ∀ i, L i ≤ (L' i).comap (b i))
    (he : ∀ x ∈ P, ∀ i, g (a x) i - b i (f x i) ∈ L' i)
    (x : P.Subquotient ((Submodule.pi Set.univ L).comap f)) (i : ι) :
    piEquivOfLeSup g hp' hs' (mapQ _ _ (a.restrict fun _ hx ↦ ha hx) (by
      intro y hy
      change g (a y) ∈ Submodule.pi Set.univ L'
      change f y ∈ Submodule.pi Set.univ L at hy
      refine mem_pi.mpr fun j hj ↦ ?_
      simpa using (L' j).add_mem (he y y.property j) (hl j (mem_pi.mp hy j hj))) x) i =
      map (b i) (hb i) (hl i) (piEquivOfLeSup f hp hs x i) := by
  obtain ⟨y, rfl⟩ := Quotient.mk_surjective _ x
  rw [mapQ_apply, piEquivOfLeSup_mk, piEquivOfLeSup_mk, map_mk]
  exact (mk_eq_mk_iff ..).mpr (he y y.property i)

end Submodule.Subquotient
