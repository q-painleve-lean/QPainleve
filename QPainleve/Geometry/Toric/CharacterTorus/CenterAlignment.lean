/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import TauCeti.FieldTheory.IsAlgClosed.Units
import Mathlib.Algebra.Category.Grp.Injective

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
by `AddMonoidHom.liftOfSurjective`. Mathlib's Baer criterion extends it to the ambient group,
using Tau Ceti's divisibility of units for algebraically closed fields.
-/

public noncomputable section

open Multiplicative

namespace QPainleve.CharacterTorus

variable (k : Type*) {A N : Type*} [CommMonoid k] [AddCommGroup A] [AddCommGroup N]

/-- The translations fixing the center coordinates are the characters trivial on the
charge image. -/
theorem translationKernel_eq (v : A →+ N) :
    (v.toMultiplicative.compHom' (P := kˣ)).ker =
      (MonoidHom.domRestrictHom v.range.toSubgroup kˣ).ker := by
  ext z
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, MonoidHom.domRestrictHom_apply,
    MonoidHom.domRestrict_eq_one_iff]
  exact (MonoidHom.range_le_ker_iff v.toMultiplicative z).symm

/-- With a reference translation `z₀`, all translations having the same action on the centers
form a torsor for the characters of the charge quotient. -/
def translationFiberEquiv (v : A →+ N) (z₀ : Multiplicative N →* kˣ) :
    {z : Multiplicative N →* kˣ // z.comp v.toMultiplicative = z₀.comp v.toMultiplicative} ≃
      (Multiplicative (N ⧸ v.range) →* kˣ) :=
  ((v.toMultiplicative.compHom' (P := kˣ)).fiberEquivKer z₀).trans
    ((MulEquiv.subgroupCongr (translationKernel_eq k v)).toEquiv.trans
      (MonoidHom.domRestrictHomKerEquiv kˣ v.range.toSubgroup).toEquiv)

@[simp]
theorem translationFiberEquiv_apply (v : A →+ N) (z₀ : Multiplicative N →* kˣ)
    (z : {z : Multiplicative N →* kˣ // z.comp v.toMultiplicative = z₀.comp v.toMultiplicative})
    (x : N) :
    translationFiberEquiv k v z₀ z (ofAdd (x : N ⧸ v.range)) =
      (z₀ (ofAdd x))⁻¹ * z.val (ofAdd x) := (rfl)

@[simp]
theorem translationFiberEquiv_symm_apply (v : A →+ N) (z₀ : Multiplicative N →* kˣ)
    (j : Multiplicative (N ⧸ v.range) →* kˣ) (x : N) :
    ((translationFiberEquiv k v z₀).symm j).val (ofAdd x) =
      z₀ (ofAdd x) * j (ofAdd (x : N ⧸ v.range)) := (rfl)

/-- If the charges generate the ambient group, equality of periods determines
a unique translation over the original group of values. -/
theorem existsUnique_center_translation_iff {G : Type*} [CommGroup G]
    (v : A →+ N) (hv : Function.Surjective v) (c₁ c₂ : Multiplicative A →* G) :
    (∃! z : Multiplicative N →* G, c₁ * z.comp v.toMultiplicative = c₂) ↔
      ∀ a ∈ v.ker, c₁ (ofAdd a) = c₂ (ofAdd a) := by
  constructor
  · rintro ⟨z, rfl, _⟩ a ha
    simp [AddMonoidHom.mem_ker.mp ha]
  · intro h
    let ratio := (c₂ / c₁).toAdditiveRight
    have hker : v.ker ≤ ratio.ker := by
      intro a ha
      simp [ratio, h a ha]
    let u := v.liftOfSurjective hv ⟨ratio, hker⟩
    have hu : c₁ * (MonoidHom.toAdditiveRight.symm u).comp v.toMultiplicative = c₂ := by
      apply MonoidHom.ext
      intro a
      apply mul_eq_of_eq_div'
      change (u (v a.toAdd)).toMul = _
      simp [u, AddMonoidHom.liftOfSurjective, ratio]
    refine ⟨_, hu, fun z hz ↦ ?_⟩
    have hcomp := mul_left_cancel (hz.trans hu.symm)
    apply MonoidHom.ext
    intro n
    obtain ⟨a, ha⟩ := hv n.toAdd
    simpa [ha] using DFunLike.congr_fun hcomp (ofAdd a)

/-- Equal periods give a canonical ratio on the image of the charge map. -/
theorem exists_ratio_on_image {G : Type*} [CommGroup G]
    (v : A →+ N) (c₁ c₂ : Multiplicative A →* G)
    (h : ∀ a ∈ v.ker, c₁ (ofAdd a) = c₂ (ofAdd a)) :
    ∃ χ : Multiplicative v.range →* G,
      ∀ a : A, χ (ofAdd (v.rangeRestrict a)) = c₂ (ofAdd a) / c₁ (ofAdd a) := by
  obtain ⟨χ, hχ, _⟩ := (existsUnique_center_translation_iff v.rangeRestrict
    v.rangeRestrict_surjective c₁ c₂).mpr (by rwa [AddMonoidHom.ker_rangeRestrict])
  refine ⟨χ, fun a ↦ ?_⟩
  apply eq_div_of_mul_eq'
  rw [mul_comm]
  exact DFunLike.congr_fun hχ (ofAdd a)

/-- Two centers are related by a translation exactly when their characters agree on the
charge kernel. The existence direction extends their ratio from the charge image to the
ambient group for any rootable commutative group of character values. -/
theorem exists_center_translation_iff {G : Type*} [CommGroup G] [IsRootableBy G ℕ]
    (v : A →+ N) (c₁ c₂ : Multiplicative A →* G) :
    (∃ z : Multiplicative N →* G, c₁ * z.comp v.toMultiplicative = c₂) ↔
      ∀ a ∈ v.ker, c₁ (ofAdd a) = c₂ (ofAdd a) := by
  constructor
  · rintro ⟨z, rfl⟩ a ha
    simp [AddMonoidHom.mem_ker.mp ha]
  · intro h
    obtain ⟨χ, hχ⟩ := exists_ratio_on_image v c₁ c₂ h
    have : IsDivisibleBy (Additive G) ℕ :=
      ⟨fun a _ hn ↦ (IsRootableBy.exists_root a.toMul hn).imp fun _ h ↦ congrArg Additive.ofMul h⟩
    obtain ⟨u, hu⟩ :=
      (Module.Baer.of_isDivisibleBy (A := Additive G)).extension_property_addMonoidHom
      v.range.subtype Subtype.val_injective χ.toAdditiveRight
    refine ⟨MonoidHom.toAdditiveRight.symm u, ?_⟩
    apply MonoidHom.ext
    intro a
    apply mul_eq_of_eq_div'
    exact (congrArg Additive.toMul (DFunLike.congr_fun hu (v.rangeRestrict a.toAdd))).trans
      (hχ a.toAdd)

end QPainleve.CharacterTorus
