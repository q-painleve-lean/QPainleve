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
import QPainleve.Algebra.Module.Filtration.Grade.Lattice
import QPainleve.Algebra.Module.Projective.LinearMap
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
theorem exists_forall_surjective_filtrationDiagonal_and_finite_projective_intersectionStep :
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
  exact projective_grade_of_lattice_shifts
    (fun m ↦ (exists_ray_shift X.equivariant m).imp fun _ h ↦ h.1 i)
    (isPrimitive_def.mp (hu i)) j

variable {u₀ : L} {m : Dual ℤ L} (hm : m u₀ = 1)

local notation "a" => m ∘ v
local notation "b" => o.intersectionForm u₀ ∘ v
local notation "A(" c ")" => H(X,c) →ₗ[R] H(Y,c)
local notation "B(" c "," t ")" => H(X,c ⊔ (c - t)) →ₗ[R] H(Y,c ⊓ (c + t))

include hu in
/-- For any transverse shift and any complementary coordinate, the two
overlap equations on sufficiently loose cuts give a two-term complex of
finite projective modules with kernel the filtered morphism module. -/
theorem exists_forall_finite_projective_homEquations_terms
    (hv : Injective v) (hb : ∀ i, b i ≠ 0) :
    ∃ k : ι → ℤ, ∀ c ≤ k,
      Module.Finite R A(c) ∧ Projective R A(c) ∧
      Module.Finite R (B(c,a) × B(c,b)) ∧ Projective R (B(c,a) × B(c,b)) ∧
      ∃ E : (X ⟶ Y) ≃ₗ[R] LinearMap.ker (homEquations X Y hm c),
        ∀ g, (E g).val = restrictHom X Y c g := by
  obtain ⟨d, hX⟩ :=
    X.exists_forall_surjective_filtrationDiagonal_and_finite_projective_intersectionStep hu
  obtain ⟨d', hY⟩ :=
    Y.exists_forall_surjective_filtrationDiagonal_and_finite_projective_intersectionStep hu
  have hs := (hX d le_rfl).1
  let e := d ⊓ (d - b)
  have he : e ≤ d := inf_le_left
  have hd : e ⊔ (e + b) ≤ d := sup_le he (le_sub_iff_add_le.mp inf_le_right)
  refine ⟨(e ⊓ (e + a)) ⊓ ((d + b) ⊓ d'), fun c hc ↦ ?_⟩
  obtain ⟨⟨hc₁, hc₂⟩, hc₃, hc₄⟩ := by simpa only [le_inf_iff] using hc
  have hx := hc₁.trans he
  have ⟨_, _⟩ := (hX c hx).2
  have ⟨_, _⟩ := (hY c hc₄).2
  have terms (t : ι → ℤ) (ht : c - t ≤ d) :
      Module.Finite R B(c,t) ∧ Projective R B(c,t) := by
    have ⟨_, _⟩ := (hX (c ⊔ (c - t)) (sup_le hx ht)).2
    have ⟨_, _⟩ := (hY (c ⊓ (c + t)) (inf_le_left.trans hc₄)).2
    exact ⟨inferInstance, Projective.linearMap⟩
  obtain ⟨_, _⟩ := terms a ((sub_le_iff_le_add.mpr hc₂).trans he)
  obtain ⟨_, _⟩ := terms b (sub_le_iff_le_add.mpr hc₃)
  exact ⟨inferInstance, Projective.linearMap, inferInstance, inferInstance,
    homEquivKer X Y hm c hv hu hb hs hc₁ hc₂ hd,
    homEquivKer_apply X Y hm c hv hu hb hs hc₁ hc₂ hd⟩

end QPainleve.IntegralTorus.RayModule
