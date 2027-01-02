/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.RayModule.Equations
import QPainleve.ToricQConnection.Filtration.RayModule.Rigidity
import QPainleve.Algebra.Module.Filtration.Diagonal.Finiteness
import QPainleve.Algebra.Module.Filtration.Diagonal.Projective
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.TensorProduct.Projective
import TauCeti.Algebra.Module.Projective.LinearMap

/-!
# Finite projective terms for the equations of ray module morphisms

The same bound works for every looser cut. We assert finite projectivity
of the two terms, without asserting flatness of their kernel.
-/

public section

open CategoryTheory Module Submodule TauCeti Function

namespace QPainleve.IntegralTorus.RayModule

universe u w

variable {ι L : Type*} [AddCommGroup L] [Free ℤ L] {R : Type u} [CommRing R]
    {o : Orientation ℤ L (Fin 2)} {h : finrank ℤ L = 2} {q : Rˣ} {v : ι → L}
    (X Y : RayModule.{u, w} o h q v)

variable [Finite ι] (hu : ∀ i, IsPrimitive (v i))

local notation "H(" Z "," t ")" => intersectionStep (step Z) t

include hu in
/-- Simultaneous sections on all sufficiently loose cuts are finite
projective, and the same bound works for the diagonal lifting property. -/
theorem exists_forall_surjective_finite_projective :
    ∃ d, ∀ c ≤ d, Surjective (filtrationDiagonal X.step c) ∧
      Module.Finite R H(X,c) ∧ Projective R H(X,c) := by
  obtain ⟨d, hs, hf, hp⟩ := X.exists_cut
  refine ⟨d, fun c hc ↦ ⟨?_, ?_⟩⟩
  · rw [filtrationDiagonal_def] at hs ⊢
    exact Subquotient.surjective_pi_mkQ_of_le _ _ (fun i ↦ X.antitone i (hc i)) hs
  have ha (i : ι) (j : ℤ) (_ : c i ≤ j) (_ : j < d i) :=
    X.antitone i (show j ≤ j + 1 by omega)
  refine ⟨finite_intersectionStep_of_surjective ha hc hs hf
    (fun i j _ ↦ X.finite_grade (hu i) j),
    projective_intersectionStep_of_surjective ha hc hs hp (fun i j _ ↦ ?_)⟩
  have := X.projective i
  exact Projective.of_equiv (X.nonempty_gradeEquiv (hu i) j).some

private theorem finite_projective_hom {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    (hM : Module.Finite R M ∧ Projective R M) (hN : Module.Finite R N ∧ Projective R N) :
    Module.Finite R (M →ₗ[R] N) ∧ Projective R (M →ₗ[R] N) := by
  obtain ⟨_, _⟩ := hM
  obtain ⟨_, _⟩ := hN
  exact ⟨inferInstance, Projective.of_equiv (dualTensorHomEquiv R M N)⟩

variable {u₀ : L} {m : Dual ℤ L} (hm : m u₀ = 1)

local notation "a" => m ∘ v
local notation "b" => o.intersectionForm u₀ ∘ v
local notation "A(" c ")" => H(X,c) →ₗ[R] H(Y,c)
local notation "B(" c "," t ")" => H(X,c ⊔ (c - t)) →ₗ[R] H(Y,c ⊓ (c + t))

include hu in
/-- For any transverse shift and any complementary coordinate, the two
overlap equations on sufficiently loose cuts give a two-term complex of
finite projective modules with kernel the filtered morphism module. -/
theorem exists_forall_finite_projective_homEquations
    (hv : Injective v) (hb : ∀ i, b i ≠ 0) :
    ∃ k : ι → ℤ, ∀ c ≤ k,
      Module.Finite R A(c) ∧ Projective R A(c) ∧
      Module.Finite R (B(c,a) × B(c,b)) ∧ Projective R (B(c,a) × B(c,b)) ∧
      ∃ E : (X ⟶ Y) ≃ₗ[R] LinearMap.ker (homEquations X Y hm c),
        ∀ g, (E g).val = restrictHom X Y c g := by
  obtain ⟨d, hX⟩ := X.exists_forall_surjective_finite_projective hu
  obtain ⟨d', hY⟩ := Y.exists_forall_surjective_finite_projective hu
  have hs := (hX d le_rfl).1
  let e := d ⊓ (d - b)
  have he : e ≤ d := inf_le_left
  have hd : e ⊔ (e + b) ≤ d := sup_le he (le_sub_iff_add_le.mp inf_le_right)
  refine ⟨(e ⊓ (e + a)) ⊓ ((d + b) ⊓ d'), fun c hc ↦ ?_⟩
  obtain ⟨⟨hc₁, hc₂⟩, hc₃, hc₄⟩ := by simpa only [le_inf_iff] using hc
  have hx := hc₁.trans he
  obtain ⟨hf, hp⟩ := finite_projective_hom (hX c hx).2 (hY c hc₄).2
  have terms (t : ι → ℤ) (ht : c - t ≤ d) :
      Module.Finite R B(c,t) ∧ Projective R B(c,t) :=
    finite_projective_hom (hX _ (sup_le hx ht)).2 (hY _ (inf_le_left.trans hc₄)).2
  obtain ⟨_, _⟩ := terms a ((sub_le_iff_le_add.mpr hc₂).trans he)
  obtain ⟨_, _⟩ := terms b (sub_le_iff_le_add.mpr hc₃)
  exact ⟨hf, hp, inferInstance, inferInstance, homEquivKer X Y hm c hv hu hb hs hc₁ hc₂ hd,
    homEquivKer_apply X Y hm c hv hu hb hs hc₁ hc₂ hd⟩

end QPainleve.IntegralTorus.RayModule
