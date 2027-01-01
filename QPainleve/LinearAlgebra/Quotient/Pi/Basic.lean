/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Pi.Map
public import TauCeti.Algebra.Exact.Pi
public import TauCeti.LinearAlgebra.Quotient.Basic
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Basic
import TauCeti.LinearAlgebra.Pi

/-!
# Products of quotients of left modules

We specialize `LinearMap.cokerPiMapEquiv` to the coordinate inclusions.
This extends Mathlib's `Submodule.quotientPi` to noncommutative rings
and arbitrary index types.
-/

public section

/-- The negative product map has image exactly the kernel of reduction modulo
the coordinate images. Neither the source nor the target family needs to be constant. -/
theorem LinearMap.exact_neg_piMap_mkQ {R ι : Type*} [Ring R] {M N : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)] (p : ∀ i, M i →ₗ[R] N i) :
    Function.Exact (-(LinearMap.piMap p))
      (LinearMap.piMap fun i ↦ (LinearMap.range (p i)).mkQ) := by
  rw [LinearMap.exact_iff, LinearMap.range_neg, ← LinearMap.exact_iff, LinearMap.exact_piMap_iff]
  exact fun i ↦ LinearMap.exact_map_mkQ_range (p i)

namespace LinearMap

variable {R W ι : Type*} [Ring R] [AddCommGroup W] [Module R W]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (g : ∀ i, W →ₗ[R] M i) {Q : ∀ i, Submodule R (M i)}

local notation "P(" i ")" => Submodule.comap (g i) (Q i)
local notation "Δ" => (LinearMap.pi fun i : ι ↦ Submodule.mkQ (Q i) ∘ₗ g i)
local notation "d" => (LinearMap.pi fun i : ι ↦ Submodule.mkQ P(i))

/-- Classes modulo the preimages are exactly tuples of local classes. -/
noncomputable def piQuotientComapEquiv (h : ∀ i, range (g i) ⊔ Q i = ⊤) :
    (∀ i, W ⧸ P(i)) ≃ₗ[R] ∀ i, M i ⧸ Q i :=
  LinearEquiv.piCongrRight fun i ↦
    quotientComapEquivOfSupEqTop _ _ (h i)

variable (h : ∀ i, range (g i) ⊔ Q i = ⊤)

theorem piQuotientComapEquiv_def :
    piQuotientComapEquiv g h =
      LinearEquiv.piCongrRight fun i ↦ quotientComapEquivOfSupEqTop _ _ (h i) := by rfl

@[simp] theorem piQuotientComapEquiv_apply (x : ∀ i, W ⧸ P(i)) (i : ι) :
    piQuotientComapEquiv g h x i = quotientComapEquivOfSupEqTop _ _ (h i) (x i) := by
  rfl

@[simp] theorem piQuotientComapEquiv_symm_apply (y : ∀ i, M i ⧸ Q i) (i : ι) :
    (piQuotientComapEquiv g h).symm y i =
      (quotientComapEquivOfSupEqTop _ _ (h i)).symm (y i) := by
  rfl

theorem piQuotientComapEquiv_mk (w : ι → W) (i : ι) :
    piQuotientComapEquiv g h (fun j ↦ Submodule.Quotient.mk (w j)) i =
      Submodule.Quotient.mk (g i (w i)) :=
  quotientComapEquivOfSupEqTop_mk _ _ (h i) _

@[simp] theorem piQuotientComapEquiv_symm_mk (w : ι → W) :
    (piQuotientComapEquiv g h).symm (fun i ↦ Submodule.Quotient.mk (g i (w i))) =
      fun i ↦ Submodule.Quotient.mk (w i) := by
  apply (piQuotientComapEquiv g h).symm_apply_eq.mpr
  funext i
  exact (piQuotientComapEquiv_mk g h w i).symm

/-- The comparison sends the source diagonal to componentwise reduction. -/
theorem piQuotientComapEquiv_comp_pi_mkQ :
    (piQuotientComapEquiv g h).toLinearMap ∘ₗ d = Δ := by
  apply LinearMap.ext
  intro x
  funext i
  exact piQuotientComapEquiv_mk g h (fun _ ↦ x) i

end LinearMap

namespace Submodule

variable {R ι : Type*} [Ring R] {M : ι → Type*} [∀ i, AddCommGroup (M i)]
  [∀ i, Module R (M i)]

open LinearMap in
/-- A linear map surjecting onto each quotient induces an equivalence on products
of quotients commuting with the two diagonal maps. -/
theorem exists_pi_mkQ_comap_equiv {A B : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (P : ι → Submodule R A)
    (f : B →ₗ[R] A) (hf : ∀ i, range f ⊔ P i = ⊤) :
    ∃ b : (∀ i, B ⧸ (P i).comap f) ≃ₗ[R] ∀ i, A ⧸ P i,
      (LinearMap.pi fun i ↦ (P i).mkQ) ∘ₗ f =
        b.toLinearMap ∘ₗ (LinearMap.pi fun i ↦ ((P i).comap f).mkQ) :=
  ⟨_, (piQuotientComapEquiv_comp_pi_mkQ (fun _ ↦ f) hf).symm⟩

/-- Surjectivity of the diagonal is unchanged by pullback along a map
whose image spans the ambient module modulo the intersection of the rows. -/
theorem surjective_pi_mkQ_comap_iff {A B : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (P : ι → Submodule R A) {f : B →ₗ[R] A}
    (hf : LinearMap.range f ⊔ ⨅ i, P i = ⊤) :
    Function.Surjective (LinearMap.pi fun i ↦ ((P i).comap f).mkQ) ↔
      Function.Surjective (LinearMap.pi fun i ↦ (P i).mkQ) := by
  obtain ⟨b, hb⟩ := exists_pi_mkQ_comap_equiv P f
    (fun i ↦ top_unique (hf.ge.trans (sup_le_sup_left (iInf_le P i) _)))
  let d := LinearMap.pi fun i ↦ (P i).mkQ
  have hr : LinearMap.range (d ∘ₗ f) = LinearMap.range d := by
    rw [LinearMap.range_comp, map_eq_range_iff, codisjoint_iff]
    simpa only [d, LinearMap.ker_pi, ker_mkQ] using hf
  rw [← Function.Surjective.of_comp_iff' b.bijective]
  change Function.Surjective (b.toLinearMap ∘ₗ _) ↔ _
  rw [← hb, ← LinearMap.range_eq_top, ← LinearMap.range_eq_top, hr]

/-- Pulling a family back along a surjection preserves and reflects
surjectivity of the simultaneous quotient map. -/
theorem surjective_pi_mkQ_comap_iff_of_surjective {A B : Type*} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (P : ι → Submodule R A) {f : B →ₗ[R] A}
    (hf : Function.Surjective f) :
    Function.Surjective (LinearMap.pi fun i ↦ ((P i).comap f).mkQ) ↔
      Function.Surjective (LinearMap.pi fun i ↦ (P i).mkQ) := by
  exact surjective_pi_mkQ_comap_iff P (by rw [LinearMap.range_eq_top.mpr hf, top_sup_eq])

section Maps

open Function

variable {L N : ι → Type*} [∀ i, AddCommGroup (L i)] [∀ i, Module R (L i)]
    [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    (P : ∀ i, Submodule R (M i)) {f : ∀ i, L i →ₗ[R] M i} {g : ∀ i, M i →ₗ[R] N i}

/-- Products of the quotient maps induced by pulling back submodules
are injective, even if the original maps have kernels. -/
theorem injective_piMap_mapQ_comap (f : ∀ i, L i →ₗ[R] M i) :
    Injective (LinearMap.piMap fun i ↦ mapQ ((P i).comap (f i)) (P i) (f i) le_rfl) :=
  Injective.piMap fun i ↦ (mapQ_injective_iff _ (P i) (f i) le_rfl).mpr le_rfl

/-- A family of surjections induces a surjection on products of quotients
by the given submodules and their images. -/
theorem surjective_piMap_mapQ_map (hg : ∀ i, Surjective (g i)) :
    Surjective (LinearMap.piMap fun i ↦
      mapQ (P i) ((P i).map (g i)) (g i) (le_comap_map _ _)) :=
  Surjective.piMap fun i ↦ mapQ_surjective (P i) _ (g i) (le_comap_map _ _) (hg i)

/-- Given an exact pair in each coordinate, quotienting by the inverse image,
the middle step and the direct image gives an exact pair on products. -/
theorem exact_piMap_mapQ (he : ∀ i, Exact (f i) (g i)) :
    Exact (LinearMap.piMap fun i ↦ mapQ ((P i).comap (f i)) (P i) (f i) le_rfl)
      (LinearMap.piMap fun i ↦ mapQ (P i) ((P i).map (g i)) (g i) (le_comap_map _ _)) :=
  LinearMap.exact_piMap_iff.mpr fun i ↦
    ((he i).exact_mapQ_iff (q := P i) le_rfl (le_comap_map _ _)).mpr inf_le_right

end Maps

/-- Coordinatewise reduction identifies the quotient of a product by the product
of submodules with the product of the quotients, for arbitrary left modules. -/
noncomputable def quotientPiEquiv (p : ∀ i, Submodule R (M i)) :
    ((∀ i, M i) ⧸ Submodule.pi Set.univ p) ≃ₗ[R] ∀ i, M i ⧸ p i :=
  (Submodule.quotEquivOfEq _ _ (by
    simp only [LinearMap.range_piMap, Submodule.range_subtype])).trans
    ((LinearMap.cokerPiMapEquiv fun i ↦ (p i).subtype).trans
      (LinearEquiv.piCongrRight fun i ↦ Submodule.quotEquivOfEq _ _ (p i).range_subtype))

/-- Coordinatewise reduction on representatives. -/
@[simp] theorem quotientPiEquiv_mk (p : ∀ i, Submodule R (M i)) (x : ∀ i, M i) (j : ι) :
    quotientPiEquiv p (Submodule.Quotient.mk x) j = Submodule.Quotient.mk (x j) := by
  simp only [quotientPiEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.cokerPiMapEquiv_mk, LinearEquiv.piCongrRight_apply]

/-- The inverse assembles any family of representatives into its product class. -/
@[simp] theorem quotientPiEquiv_symm_apply (p : ∀ i, Submodule R (M i)) (x : ∀ i, M i) :
    (quotientPiEquiv p).symm (fun i ↦ Submodule.Quotient.mk (x i)) =
      Submodule.Quotient.mk x := by
  rw [LinearEquiv.symm_apply_eq]
  funext i
  rw [quotientPiEquiv_mk]

namespace Subquotient

variable (p q : ∀ i, Submodule R (M i))

/-- Taking the subquotient of two products reduces to the individual coordinates,
with no finiteness assumption or inclusion between the two families. -/
noncomputable def piEquiv :
    (Submodule.pi Set.univ p).Subquotient (Submodule.pi Set.univ q) ≃ₗ[R]
      ∀ i, (p i).Subquotient (q i) := by
  let v (i : ι) := (q i).comap (p i).subtype
  refine (Submodule.Quotient.equiv _ (Submodule.pi Set.univ v) (Submodule.piEquiv p) ?_).trans
    (Submodule.quotientPiEquiv v)
  rw [Submodule.map_equiv_eq_comap_symm]
  ext x
  simp only [Submodule.mem_comap, Submodule.mem_pi, Set.mem_univ, forall_true_left,
    LinearEquiv.coe_toLinearMap, Submodule.subtype_apply, Submodule.coe_piEquiv_symm_apply, v]

/-- A product class reduces to its coordinate classes. -/
@[simp↓] theorem piEquiv_mk (x : Submodule.pi Set.univ p) (i : ι) :
    piEquiv p q (Submodule.Quotient.mk x) i =
      Submodule.Quotient.mk
        (⟨x.val i, Submodule.mem_pi.mp x.property i (Set.mem_univ _)⟩ : p i) := by
  let v (i : ι) := (q i).comap (p i).subtype
  change Submodule.quotientPiEquiv v (Submodule.Quotient.mk (Submodule.piEquiv p x)) i = _
  rw [Submodule.quotientPiEquiv_mk]
  congr 1
  apply Subtype.ext
  rw [Submodule.coe_piEquiv_apply]

/-- The inverse assembles arbitrary representatives of the coordinate classes. -/
@[simp] theorem piEquiv_symm_apply (x : ∀ i, p i) :
    (piEquiv p q).symm (fun i ↦ Submodule.Quotient.mk (x i)) =
      Submodule.Quotient.mk
        (⟨fun i ↦ (x i).val, Submodule.mem_pi.mpr fun i _ ↦ (x i).property⟩ :
          Submodule.pi Set.univ p) := by
  rw [LinearEquiv.symm_apply_eq]
  funext i
  rw [piEquiv_mk]

section

open LinearMap

variable (P Q : ∀ i, Submodule R (M i))

/-- The kernel of the product of quotient projections consists of the
individual intervals. -/
noncomputable def kerPiFactorEquiv (h : Q ≤ P) :
    ↥(ker (LinearMap.piMap fun i ↦ factor (h i))) ≃ₗ[R] ∀ i, (P i).Subquotient (Q i) := by
  refine (kerPiMapEquiv _).trans (LinearEquiv.piCongrRight fun i ↦
    (LinearEquiv.ofEq _ _ ?_).trans ((P i).quotientComapSubtypeEquivMapMkQ (Q i)).symm)
  rw [factor, ker_mapQ, comap_id]

@[simp] theorem toQuotient_kerPiFactorEquiv (h : Q ≤ P)
    (x : ↥(ker (LinearMap.piMap fun i ↦ factor (h i)))) (i : ι) :
    toQuotient (P i) (Q i) (kerPiFactorEquiv P Q h x i) = x.val i := by
  rw [toQuotient_eq_coe_quotientComapSubtypeEquivMapMkQ]
  simp [kerPiFactorEquiv]

end

end Subquotient

end Submodule
