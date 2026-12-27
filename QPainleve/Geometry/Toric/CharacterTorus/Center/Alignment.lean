/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.GroupTheory.Divisible
public import TauCeti.Algebra.Group.FreeAbelianCharacter
import TauCeti.Algebra.Group.Hom.Lift
import TauCeti.GroupTheory.Divisible.Extension

/-!
# Center alignment for character tori

For a charge map `v : A →+ N`, translation acts on a center character by multiplying it by
the pullback of a character of `N`. Over an algebraically closed field its orbits are the
fibers of restriction to the charge kernel. The translation stabilizer is the character
group of the quotient by the charge image, with free unit coordinates and root-of-unity
coordinates in a Smith basis, as described in
`QPainleve.LinearAlgebra.SmithQuotientCharacters`.
Mathlib's `MonoidHom.domRestrictHomKerEquiv` identifies the stabilizer with these
quotient characters.

The ratio of two center characters agreeing on the charge kernel descends to the charge image
by `MonoidHom.existsUnique_comp_eq_iff_ker_le`. For rootable values the full translation
criterion uses `MonoidHom.exists_comp_eq_iff_ker_le_ker_of_isRootableBy` directly.
-/

public noncomputable section

open Multiplicative TauCeti

namespace QPainleve.CharacterTorus

variable (k : Type*) {A : Type*} [CommGroup k] [AddGroup A]

section
variable {N : Type*} [AddGroup N]

/-- The translations fixing the center coordinates are the characters trivial on the
charge image. -/
theorem translationKernel_eq (v : A →+ N) :
    (v.toMultiplicative.compHom' (P := k)).ker =
      (MonoidHom.domRestrictHom v.range.toSubgroup k).ker := by
  ext z
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, MonoidHom.domRestrictHom_apply,
    MonoidHom.domRestrict_eq_one_iff]
  exact (MonoidHom.range_le_ker_iff v.toMultiplicative z).symm

end

section
variable {N : Type*} [AddCommGroup N]

/-- With a reference translation `z₀`, all translations having the same action on the centers
form a torsor for the characters of the charge quotient. -/
def translationFiberEquiv (v : A →+ N) (z₀ : Multiplicative N →* k) :
    {z : Multiplicative N →* k // z.comp v.toMultiplicative = z₀.comp v.toMultiplicative} ≃
      (Multiplicative (N ⧸ v.range) →* k) :=
  ((v.toMultiplicative.compHom' (P := k)).fiberEquivKer z₀).trans
    ((MulEquiv.subgroupCongr (translationKernel_eq k v)).toEquiv.trans
      (MonoidHom.domRestrictHomKerEquiv k v.range.toSubgroup).toEquiv)

@[simp]
theorem translationFiberEquiv_apply (v : A →+ N) (z₀ : Multiplicative N →* k)
    (z : {z : Multiplicative N →* k // z.comp v.toMultiplicative = z₀.comp v.toMultiplicative})
    (x : N) :
    translationFiberEquiv k v z₀ z (ofAdd (x : N ⧸ v.range)) =
      (z₀ (ofAdd x))⁻¹ * z.val (ofAdd x) := (rfl)

@[simp]
theorem translationFiberEquiv_symm_apply (v : A →+ N) (z₀ : Multiplicative N →* k)
    (j : Multiplicative (N ⧸ v.range) →* k) (x : N) :
    ((translationFiberEquiv k v z₀).symm j).val (ofAdd x) =
      z₀ (ofAdd x) * j (ofAdd (x : N ⧸ v.range)) := (rfl)

end

section
variable {N : Type*} [AddGroup N]

private theorem ker_le_ratio_iff {G : Type*} [CommGroup G]
    (v : A →+ N) (c₁ c₂ : Multiplicative A →* G) :
    v.toMultiplicative.ker ≤ (c₂ / c₁).ker ↔
      ∀ a ∈ v.ker, c₁ (ofAdd a) = c₂ (ofAdd a) := by
  constructor
  · intro h a ha
    exact (div_eq_one.mp (show c₂ (ofAdd a) / c₁ (ofAdd a) = 1 from h ha)).symm
  · intro h a ha
    exact div_eq_one.mpr (h a.toAdd ha).symm

/-- If the charges generate the ambient group, equality of periods determines
a unique translation over the original group of values. -/
theorem existsUnique_center_translation_iff {G : Type*} [CommGroup G]
    (v : A →+ N) (hv : Function.Surjective v) (c₁ c₂ : Multiplicative A →* G) :
    (∃! z : Multiplicative N →* G, c₁ * z.comp v.toMultiplicative = c₂) ↔
      ∀ a ∈ v.ker, c₁ (ofAdd a) = c₂ (ofAdd a) := by
  have hs : Function.Surjective v.toMultiplicative := fun n ↦ by
    obtain ⟨a, ha⟩ := hv n.toAdd
    exact ⟨ofAdd a, congrArg ofAdd ha⟩
  refine (existsUnique_congr fun z : Multiplicative N →* G ↦
    (eq_div_iff_mul_eq'' (a := z.comp v.toMultiplicative) (b := c₂) (c := c₁)).symm).trans ?_
  rw [MonoidHom.existsUnique_comp_eq_iff_ker_le _ _ hs]
  exact ker_le_ratio_iff v c₁ c₂

/-- Coordinate form of translating a tuple after applying a coefficient homomorphism. -/
theorem eq_translation_iff {N : Type*} [AddCommGroup N] {ι G H : Type*} [Finite ι] [DecidableEq ι]
    [CommGroup G]
    [CommGroup H] (v : (ι → ℤ) →ₗ[ℤ] N) (s t : ι → G) (f : G →* H)
    (z : Multiplicative N →* H) :
    f.comp (freeAbelianPiCharEquiv.symm s) * z.comp v.toAddMonoidHom.toMultiplicative =
      f.comp (freeAbelianPiCharEquiv.symm t) ↔
    ∀ i, f (s i) * z (ofAdd (v (Pi.single i 1))) = f (t i) := by
  rw [← freeAbelianPiCharEquiv.injective.eq_iff, funext_iff]
  have hx (x : ι → G) (i : ι) :
      freeAbelianPiCharEquiv.symm x (ofAdd (Pi.single i 1)) = x i := by
    rw [← freeAbelianPiCharEquiv_apply, MulEquiv.apply_symm_apply]
  simp only [freeAbelianPiCharEquiv_apply, mul_apply, MonoidHom.comp_apply, hx,
    AddMonoidHom.coe_toMultiplicative, Function.comp_apply, toAdd_ofAdd,
    LinearMap.toAddMonoidHom_coe]

/-- Equal periods give a canonical ratio on the image of the charge map. -/
theorem exists_ratio_on_image {G : Type*} [CommGroup G]
    (v : A →+ N) (c₁ c₂ : Multiplicative A →* G)
    (h : ∀ a ∈ v.ker, c₁ (ofAdd a) = c₂ (ofAdd a)) :
    ∃! χ : Multiplicative v.range →* G,
      ∀ a : A, χ (ofAdd (v.rangeRestrict a)) = c₂ (ofAdd a) / c₁ (ofAdd a) := by
  obtain ⟨χ, hχ, hu⟩ := (existsUnique_center_translation_iff v.rangeRestrict
    v.rangeRestrict_surjective c₁ c₂).mpr (by rwa [AddMonoidHom.ker_rangeRestrict])
  refine ⟨χ, fun a ↦ ?_, fun ψ hψ ↦ hu ψ ?_⟩
  · apply eq_div_of_mul_eq'
    rw [mul_comm]
    exact DFunLike.congr_fun hχ (ofAdd a)
  · exact MonoidHom.ext fun a ↦ mul_eq_of_eq_div' (hψ a.toAdd)

/-- An alignment over any injective change of coefficient groups determines
the periods in the original group. -/
theorem periods_eq_of_center_translation {G H : Type*} [CommGroup G] [CommGroup H]
    (v : A →+ N) (c₁ c₂ : Multiplicative A →* G) (f : G →* H) (hf : Function.Injective f)
    (z : Multiplicative N →* H)
    (hz : f.comp c₁ * z.comp v.toMultiplicative = f.comp c₂) :
    ∀ a ∈ v.ker, c₁ (ofAdd a) = c₂ (ofAdd a) := by
  intro a ha
  apply hf
  simpa [AddMonoidHom.mem_ker.mp ha] using DFunLike.congr_fun hz (ofAdd a)

end

variable {N : Type*} [AddCommGroup N]

/-- Two centers are related by a translation exactly when their characters agree on the
charge kernel. The existence direction extends their ratio from the charge image to the
ambient group for any rootable commutative group of character values. -/
theorem exists_center_translation_iff {G : Type*} [CommGroup G] [IsRootableBy G ℕ]
    (v : A →+ N) (c₁ c₂ : Multiplicative A →* G) :
    (∃ z : Multiplicative N →* G, c₁ * z.comp v.toMultiplicative = c₂) ↔
      ∀ a ∈ v.ker, c₁ (ofAdd a) = c₂ (ofAdd a) := by
  refine (exists_congr fun z : Multiplicative N →* G ↦
    (eq_div_iff_mul_eq'' (a := z.comp v.toMultiplicative) (b := c₂) (c := c₁)).symm).trans ?_
  rw [MonoidHom.exists_comp_eq_iff_ker_le_ker_of_isRootableBy]
  exact ker_le_ratio_iff v c₁ c₂

variable {N : Type*} [AddCommGroup N] {ι : Type*} [Fintype ι] (v : ι → N)
  {R : Type*} [CommGroup R]

local notation "V" => Fintype.linearCombination ℤ v

variable (s t : ι → R)

private theorem eq_translation_iff_on_vectors {G H : Type*} [CommGroup G] [CommGroup H]
    (x y : ι → G) (f : G →* H) (z : Multiplicative N →* H) :
    f.comp (freeAbelianPiCharEquiv.symm x) * z.comp (V).toAddMonoidHom.toMultiplicative =
      f.comp (freeAbelianPiCharEquiv.symm y) ↔
    ∀ i, f (x i) * z (ofAdd (v i)) = f (y i) := by
  classical
  simpa using eq_translation_iff V x y f z

variable (z₀ : Multiplicative N →* R) (hz₀ : ∀ i, s i * z₀ (ofAdd (v i)) = t i)

/-- After choosing one alignment, the possible alignments are exactly the points
of the diagonalizable group of the charge quotient. -/
def centerAlignmentEquiv (hz₀ : ∀ i, s i * z₀ (ofAdd (v i)) = t i) :
    {z : Multiplicative N →* R // ∀ i, s i * z (ofAdd (v i)) = t i} ≃
      (Multiplicative (N ⧸ (V).range) →* R) :=
  (Equiv.subtypeEquivRight fun z ↦ by
    refine (eq_translation_iff_on_vectors v s t (MonoidHom.id R) z).symm.trans ?_
    rw [← (eq_translation_iff_on_vectors v s t (MonoidHom.id R) z₀).mpr hz₀, mul_right_inj]).trans
    (translationFiberEquiv R (V).toAddMonoidHom z₀)

@[simp] theorem centerAlignmentEquiv_apply
    (z : {z : Multiplicative N →* R // ∀ i, s i * z (ofAdd (v i)) = t i}) (n : N) :
    centerAlignmentEquiv v s t z₀ hz₀ z (ofAdd (Submodule.Quotient.mk n : N ⧸ (V).range)) =
      (z₀ (ofAdd n))⁻¹ * z.val (ofAdd n) := by
  unfold centerAlignmentEquiv
  exact translationFiberEquiv_apply R (V).toAddMonoidHom z₀ _ n

@[simp] theorem centerAlignmentEquiv_symm_apply
    (χ : Multiplicative (N ⧸ (V).range) →* R) (n : N) :
    ((centerAlignmentEquiv v s t z₀ hz₀).symm χ).val (ofAdd n) =
      z₀ (ofAdd n) * χ (ofAdd (Submodule.Quotient.mk n : N ⧸ (V).range)) :=
    translationFiberEquiv_symm_apply R (V).toAddMonoidHom z₀ χ n

/-- The quotient character of an alignment commutes with changing the coefficients of
both centers and both translations. -/
@[simp] theorem centerAlignmentEquiv_map {S : Type*} [CommGroup S] (f : R →* S)
    (z : {z : Multiplicative N →* R // ∀ i, s i * z (ofAdd (v i)) = t i}) :
    centerAlignmentEquiv v (f ∘ s) (f ∘ t) (f.comp z₀)
      (fun i ↦ by simpa using congrArg f (hz₀ i))
      ⟨f.comp z.val, fun i ↦ by simpa using congrArg f (z.property i)⟩ =
      f.comp (centerAlignmentEquiv v s t z₀ hz₀ z) := by
  apply MonoidHom.ext
  intro x
  obtain ⟨n, hn⟩ := Submodule.mkQ_surjective (V).range x.toAdd
  rw [← ofAdd_toAdd x, ← hn]
  simp [Submodule.mkQ_apply]

end QPainleve.CharacterTorus
