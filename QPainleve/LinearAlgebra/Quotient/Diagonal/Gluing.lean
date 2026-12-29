/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.LinearMap.Gluing
public import QPainleve.LinearAlgebra.Quotient.Diagonal.Image
import QPainleve.Algebra.Module.LinearMap.Restriction
import TauCeti.Algebra.Exact.Coprod

/-!
# Gluing and simultaneous quotients

Projecting a section to its common value gives a surjection from the
kernel of the gluing difference to the kernel of the quotient diagonal.
Its kernel is the product of the local kernels. The two cokernels are
canonically isomorphic. These comparisons work for arbitrary families.

For inverse images of a submodule the kernel correction is unchanged.
The quotient maps are injective, so their gluing index is just the index
of the diagonal on the quotient. With finite defects the indices add.
-/

public noncomputable section

open Function Module Submodule

namespace LinearMap

section

universe u v w z

variable {ι : Type z} {R : Type u} {W : Type v} [Ring R] [AddCommGroup W] [Module R W]
    {M : ι → Type w} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (p : ∀ i, M i →ₗ[R] W)

local notation "D" => (LinearMap.pi fun i ↦ mkQ (LinearMap.range (p i)))
local notation "G" => gluingDifference p

local notation "Δ" => (LinearMap.const : W →ₗ[R] (ι → W))

/-- A tuple represents zero in the simultaneous obstruction space exactly
when it is the difference of a common value and local restrictions. -/
theorem exact_gluingDifference_mkQ :
    Exact (G) ((range D).mkQ ∘ₗ piMap fun i ↦ (range (p i)).mkQ) := by
  rw [LinearMap.exact_iff, ker_comp, ker_mkQ, gluingDifference_eq_coprod]
  exact ((exact_neg_piMap_mkQ p).range_coprod_eq_comap
    (f₂ := LinearMap.id) (i₃ := D) (i₂ := Δ) Function.surjective_id rfl).symm

/-- Componentwise reduction modulo the local images identifies the
obstructions to gluing with the cokernel of the quotient diagonal. -/
def cokernelGluingDifferenceEquiv :
    ((ι → W) ⧸ range (G)) ≃ₗ[R] (∀ i, W ⧸ range (p i)) ⧸ range D :=
  (Submodule.quotEquivOfEq _ _ (congrArg LinearMap.range (gluingDifference_eq_coprod p))).trans
    ((exact_neg_piMap_mkQ p).cokerCoprodEquiv (f₂ := LinearMap.id) (i₃ := D)
      Function.surjective_id (Surjective.piMap fun i ↦ (range (p i)).mkQ_surjective) rfl)

@[simp] theorem cokernelGluingDifferenceEquiv_mk (y : ι → W) :
    cokernelGluingDifferenceEquiv p (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (fun i ↦ Submodule.Quotient.mk (p := range (p i)) (y i)) := by
  rw [cokernelGluingDifferenceEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk]
  exact (exact_neg_piMap_mkQ p).cokerCoprodEquiv_mk (f₂ := LinearMap.id) (i₃ := D)
    (i₂ := Δ) Function.surjective_id (Surjective.piMap fun i ↦ (range (p i)).mkQ_surjective) rfl y

@[simp] theorem cokernelGluingDifferenceEquiv_symm_mk (y : ι → W) :
    (cokernelGluingDifferenceEquiv p).symm
      (Submodule.Quotient.mk (fun i ↦ Submodule.Quotient.mk (p := range (p i)) (y i))) =
        Submodule.Quotient.mk y :=
  (cokernelGluingDifferenceEquiv p).symm_apply_eq.mpr (cokernelGluingDifferenceEquiv_mk p y).symm

/-- The gluing equation is solvable for every right hand side precisely when
the simultaneous quotient map is surjective, even for noninjective edges. -/
theorem surjective_gluingDifference_iff :
    Surjective (gluingDifference p) ↔ Surjective (LinearMap.pi fun i ↦ (range (p i)).mkQ) := by
  rw [← range_eq_top, ← range_eq_top,
    ← Submodule.Quotient.subsingleton_iff, ← Submodule.Quotient.subsingleton_iff]
  exact (cokernelGluingDifferenceEquiv p).toEquiv.subsingleton_congr

/-- Project a global section to its value in the simultaneous kernel. -/
def gluingProjection : ker (G) →ₗ[R] ker D :=
  (exact_neg_piMap_mkQ p).kerCoprodToKer (f₂ := LinearMap.id) (i₂ := Δ) (i₃ := D) rfl ∘ₗ
    (LinearEquiv.ofEq _ _ (congrArg ker (gluingDifference_eq_coprod p))).toLinearMap

@[simp] theorem coe_gluingProjection (x : ker (G)) :
    (gluingProjection p x).val = x.val.1 := by
  erw [gluingProjection, comp_apply, Exact.coe_kerCoprodToKer_apply]
  rfl

theorem surjective_gluingProjection : Surjective (gluingProjection p) :=
  ((exact_neg_piMap_mkQ p).kerCoprodToKer_surjective (f₂ := LinearMap.id) (i₂ := Δ) (i₃ := D)
    Function.surjective_id rfl).comp
      (LinearEquiv.ofEq _ _ (congrArg ker (gluingDifference_eq_coprod p))).surjective

/-- A family contained in the local images has finitely generated intersection
whenever the module of compatible lifts is Noetherian. -/
theorem _root_.Submodule.finite_ker_pi_mkQ_of_le_range
    {p : ∀ i, M i →ₗ[R] W} {S : ι → Submodule R W}
    (h : S ≤ fun i ↦ range (p i)) [IsNoetherian R (ker (gluingDifference p))] :
    Module.Finite R (ker (LinearMap.pi fun i ↦ mkQ (S i))) := by
  have hr := isNoetherian_of_surjective (gluingProjection p)
    (range_eq_top.mpr (surjective_gluingProjection p))
  have := isNoetherian_of_le (Subquotient.ker_pi_mkQ_le_of_le h)
  exact IsNoetherian.finite _ _

/-- All ambiguity in the choice of local lifts comes from local kernels. -/
theorem exact_gluingKerInclusion_gluingProjection :
    Exact (gluingKerInclusion p) (gluingProjection p) := by
  intro x
  constructor
  · intro hx
    have hz : x.val.1 = 0 := by simpa using congrArg Subtype.val hx
    have hv (i : ι) : x.val.2 i ∈ ker (p i) :=
      mem_ker.mpr (((mem_ker_gluingDifference p).mp x.property i).symm.trans hz)
    refine ⟨fun i ↦ ⟨_, hv i⟩, Subtype.ext ?_⟩
    rw [coe_gluingKerInclusion]
    exact Prod.ext hz.symm rfl
  · rintro ⟨y, rfl⟩
    apply Subtype.ext
    simp

@[simp] theorem gluingProjection_gluingKerInclusion (x : ∀ i, ker (p i)) :
    gluingProjection p (gluingKerInclusion p x) = 0 :=
  (exact_gluingKerInclusion_gluingProjection p).apply_apply_eq_zero x

/-- If all restrictions are injective the common value alone determines the section. -/
def kerGluingDifferenceEquiv (hp : ∀ i, Injective (p i)) :
    ker (G) ≃ₗ[R] ker D :=
  LinearEquiv.ofBijective (gluingProjection p) ⟨by
    apply (injective_iff_eq_zero_of_exact (exact_gluingKerInclusion_gluingProjection p)).2
    have (i : ι) : Subsingleton (ker (p i)) :=
      Submodule.subsingleton_iff_eq_bot.mpr (ker_eq_bot.mpr (hp i))
    exact Subsingleton.elim _ _, surjective_gluingProjection p⟩

@[simp] theorem kerGluingDifferenceEquiv_apply (hp : ∀ i, Injective (p i)) (x : ker (G)) :
    kerGluingDifferenceEquiv p hp x = gluingProjection p x := by rfl

@[simp] theorem fst_kerGluingDifferenceEquiv_symm_apply (hp : ∀ i, Injective (p i)) (w : ker D) :
    ((kerGluingDifferenceEquiv p hp).symm w).val.1 = w.val := by
  rw [← coe_gluingProjection, ← kerGluingDifferenceEquiv_apply p hp, LinearEquiv.apply_symm_apply]

@[simp] theorem apply_snd_kerGluingDifferenceEquiv_symm_apply
    (hp : ∀ i, Injective (p i)) (w : ker D) (i : ι) :
    p i (((kerGluingDifferenceEquiv p hp).symm w).val.2 i) = w.val := by
  rw [← (mem_ker_gluingDifference p).mp ((kerGluingDifferenceEquiv p hp).symm w).property,
    fst_kerGluingDifferenceEquiv_symm_apply]

/-- An injective gluing problem has the common intersection as its solution module. -/
def kerGluingDifferenceEquivIInf (hp : ∀ i, Injective (p i)) :
    ker (gluingDifference p) ≃ₗ[R] ↥(⨅ i, range (p i)) :=
  kerGluingDifferenceEquiv p hp ≪≫ₗ LinearEquiv.ofEq _ _ (by simp [ker_pi])

@[simp] theorem kerGluingDifferenceEquivIInf_apply (hp : ∀ i, Injective (p i))
    (x : ker (gluingDifference p)) :
    (kerGluingDifferenceEquivIInf p hp x).val = x.val.1 := by
  simp [kerGluingDifferenceEquivIInf]

@[simp] theorem fst_kerGluingDifferenceEquivIInf_symm_apply (hp : ∀ i, Injective (p i))
    (x : ↥(⨅ i, range (p i))) :
    ((kerGluingDifferenceEquivIInf p hp).symm x).val.1 = x.val :=
  fst_kerGluingDifferenceEquiv_symm_apply p hp _

@[simp] theorem apply_snd_kerGluingDifferenceEquivIInf_symm_apply (hp : ∀ i, Injective (p i))
    (x : ↥(⨅ i, range (p i))) (i : ι) :
    p i (((kerGluingDifferenceEquivIInf p hp).symm x).val.2 i) = x.val :=
  apply_snd_kerGluingDifferenceEquiv_symm_apply p hp _ i

/-- For injections, replacing gluing with the simultaneous quotient
preserves the index without any finiteness hypothesis. -/
theorem index_gluingDifference_of_injective (hp : ∀ i, Injective (p i)) :
    (G).index = (D).index := by
  rw [index_eq_finrank_sub, index_eq_finrank_sub, (kerGluingDifferenceEquiv p hp).finrank_eq,
    (cokernelGluingDifferenceEquiv p).finrank_eq]

/-- Without injectivity the product of the local kernels contributes
exactly its rank to the index. The obstruction space need not be finite. -/
theorem index_gluingDifference_eq_add_finrank_ker [StrongRankCondition R]
    [HasRankNullity.{max v w z, u} R] [Module.Finite R (ker (G))] :
    (G).index = (D).index + finrank R (∀ i, ker (p i)) := by
  rw [index_eq_finrank_sub, index_eq_finrank_sub,
    (exact_gluingKerInclusion_gluingProjection p).finrank_eq_add (injective_gluingKerInclusion p)
      (surjective_gluingProjection p), (cokernelGluingDifferenceEquiv p).finrank_eq]
  omega

/-- Restricting to inverse images retains the entire local kernel term.
It can be nonzero even on the zero subspace. -/
theorem index_gluingDifference_submoduleComap (S : Submodule R W) [StrongRankCondition R]
    [HasRankNullity.{max v w z, u} R]
    [Module.Finite R (ker (gluingDifference (fun i ↦ (p i).submoduleComap S)))] :
    (gluingDifference (fun i ↦ (p i).submoduleComap S)).index =
      diagonalIndex (fun i ↦ LinearMap.range (p i)) S + finrank R (∀ i, ker (p i)) := by
  have he := LinearEquiv.piCongrRight fun i ↦ kerSubmoduleComapEquiv (p i) S
  rw [index_gluingDifference_eq_add_finrank_ker, he.finrank_eq, diagonalIndex_def]
  congr 1
  exact congrArg (fun P : ι → Submodule R S ↦ (LinearMap.pi fun i ↦ (P i).mkQ).index)
    (funext fun i ↦ range_submoduleComap (p i) S)

end

section

variable {ι W R : Type*} [Ring R] [AddCommGroup W] [Module R W]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (p : ∀ i, M i →ₗ[R] W)

local notation "G" => gluingDifference p
local notation "D" => (LinearMap.pi fun i ↦ mkQ (LinearMap.range (p i)))

/-- Finite generation of global sections is detected by the simultaneous
kernel and the space of choices of local lifts. -/
theorem finite_ker_gluingDifference_iff [IsNoetherianRing R] :
    Module.Finite R (ker (G)) ↔
      Module.Finite R (ker D) ∧ Module.Finite R (∀ i, ker (p i)) := by
  constructor
  · intro h
    exact ⟨Module.Finite.of_surjective _ (surjective_gluingProjection p),
      Module.Finite.of_injective _ (injective_gluingKerInclusion p)⟩
  · rintro ⟨hk, hl⟩
    exact Module.Finite.of_exact (exact_gluingKerInclusion_gluingProjection p)
      (surjective_gluingProjection p)

/-- Finiteness of the two comparison defects in terms of any prescribed
family of image submodules. -/
theorem finite_defects_gluingDifference_iff [IsNoetherianRing R]
    (P : ι → Submodule R W) (hP : ∀ i, LinearMap.range (p i) = P i) :
    Module.Finite R (ker (G)) ∧ Module.Finite R ((ι → W) ⧸ range (G)) ↔
      Module.Finite R (ker (LinearMap.pi fun i ↦ (P i).mkQ)) ∧
      Module.Finite R ((∀ i, W ⧸ P i) ⧸ range (LinearMap.pi fun i ↦ (P i).mkQ)) ∧
      Module.Finite R (∀ i, ker (p i)) := by
  rw [← funext hP, finite_ker_gluingDifference_iff,
    Module.Finite.equiv_iff (cokernelGluingDifferenceEquiv p), and_assoc]
  exact and_congr_right fun _ ↦ and_comm

end

section

variable {ι W K : Type*} [Ring K] [AddCommGroup W] [Module K W]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
    (p : ∀ i, M i →ₗ[K] W) (S : Submodule K W)

local notation "quot" => (fun i ↦ Submodule.mapQ (Submodule.comap (p i) S) S (p i) le_rfl)
local notation "G" a:arg => gluingDifference a

/-- The quotient gluing index is the diagonal index of the image
steps, even for non-injective local maps. -/
theorem index_gluingDifference_mapQ :
    (G quot).index = (LinearMap.pi fun i ↦ ((LinearMap.range (p i)).map S.mkQ).mkQ).index := by
  rw [index_gluingDifference_of_injective _ fun i ↦
    (mapQ_injective_iff _ _ _ le_rfl).mpr le_rfl]
  exact congrArg (fun U : ι → Submodule K (W ⧸ S) ↦ (LinearMap.pi fun i ↦ (U i).mkQ).index)
    (funext fun i ↦ range_mapQ (S.comap (p i)) S (p i) le_rfl)

end

section

variable {ι W K : Type*} [Field K] [AddCommGroup W] [Module K W]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
    (p : ∀ i, M i →ₗ[K] W) (S : Submodule K W)

local notation "res" => (fun i ↦ LinearMap.submoduleComap (p i) S)
local notation "quot" => (fun i ↦ Submodule.mapQ (Submodule.comap (p i) S) S (p i) le_rfl)
local notation "G" a:arg => gluingDifference a
local notation "P" => (fun i ↦ LinearMap.range (p i))

variable [hk₀ : Module.Finite K (ker (gluingDifference p))]
    [hc₀ : Module.Finite K ((ι → W) ⧸ range (gluingDifference p))]
    [ht₀ : Module.Finite K ((∀ i, S ⧸ (LinearMap.range (p i)).comap S.subtype) ⧸
      range (LinearMap.pi fun i ↦ ((LinearMap.range (p i)).comap S.subtype).mkQ))]

/-- Finiteness of all four induced defects. Only the diagonal cokernel
on the subspace is needed in addition to the ambient hypotheses.
The local kernel terms cancel in the index identity. -/
theorem finite_and_index_gluingDifference_submoduleComap_mapQ :
    Module.Finite K (ker (G res)) ∧ Module.Finite K ((ι → S) ⧸ range (G res)) ∧
    Module.Finite K (ker (G quot)) ∧ Module.Finite K ((ι → W ⧸ S) ⧸ range (G quot)) ∧
    (G p).index = (G res).index + (G quot).index := by
  obtain ⟨hk, hc, hl⟩ := (finite_defects_gluingDifference_iff p (P) (fun _ ↦ rfl)).mp
    ⟨hk₀, hc₀⟩
  have he := exact_subtype_mkQ S
  have hq := (finite_cokernel_iff_finite_kernel_pi_mkQ (P) he S.mkQ_surjective).mp ht₀
  obtain ⟨_, _, _⟩ := finite_pi_mkQ_of_exact (P) he S.injective_subtype S.mkQ_surjective
  have hsub := (finite_defects_gluingDifference_iff res
    (fun i ↦ (LinearMap.range (p i)).comap S.subtype)
    (fun i ↦ (p i).range_submoduleComap S)).mpr
      ⟨inferInstance, ht₀,
        Module.Finite.equiv (LinearEquiv.piCongrRight fun i ↦
          (kerSubmoduleComapEquiv (p i) S).symm)⟩
  have (i : ι) : Subsingleton (ker ((quot) i)) :=
    subsingleton_iff_eq_bot.mpr (ker_eq_bot.mpr
      ((mapQ_injective_iff _ _ _ le_rfl).mpr le_rfl))
  have hquot := (finite_defects_gluingDifference_iff quot
    (fun i ↦ (LinearMap.range (p i)).map S.mkQ) (fun i ↦ range_mapQ _ _ _ _)).mpr
      ⟨hq, inferInstance, inferInstance⟩
  refine ⟨hsub.1, hsub.2, hquot.1, hquot.2, ?_⟩
  have := hsub.1
  rw [index_gluingDifference_submoduleComap, index_gluingDifference_mapQ,
    index_gluingDifference_eq_add_finrank_ker, diagonalIndex_def,
    index_pi_mkQ_of_exact (P) he S.injective_subtype S.mkQ_surjective, add_right_comm]

end

end LinearMap

open LinearMap Module Function

namespace Submodule

variable {ι K W V : Type*} [Field K] [AddCommGroup W] [Module K W]
    [AddCommGroup V] [Module K V] {P : ι → Submodule K W}
    {g : W →ₗ[K] V} {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
    {p : ∀ i, M i →ₗ[K] V}

local notation "D" => (LinearMap.pi fun i ↦ mkQ (P i))
local notation "Q" => (fun i ↦ map g (P i))
local notation "R" => (fun i ↦ LinearMap.range (p i))

/-- The diagonal index decomposes as the index on the kernel plus the gluing
index on the target, less the two defects at the local spaces. -/
theorem diagonalIndex_ker_add_index_gluingDifference
    (hg : Surjective g) (h : Q ≤ R)
    [FiniteDimensional K ((∀ i, W ⧸ P i) ⧸ LinearMap.range D)]
    [FiniteDimensional K (ker (gluingDifference p))]
    [FiniteDimensional K (ker D)] :
    diagonalIndex P (ker g) + (gluingDifference p).index =
      (D).index + finrank K (∀ i, ((R) i).Subquotient ((Q) i)) +
        finrank K (∀ i, ker (p i)) := by
  have := ((finite_ker_gluingDifference_iff p).mp inferInstance).1
  rw [index_gluingDifference_eq_add_finrank_ker, ← add_assoc,
    diagonalIndex_ker_add_of_surjective P (R) g h hg]

end Submodule
