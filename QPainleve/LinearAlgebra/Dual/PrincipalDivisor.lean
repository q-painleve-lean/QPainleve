/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.ElementaryModification
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Algebra.Module.Projective

/-!
# Duality along a principal divisor

Let f and g factor multiplication by x in both orders. Evaluation of a functional
on g, reduced modulo x, pairs the cokernel of the transpose of f with that of f.
-/

public noncomputable section

open Module

namespace LinearMap

variable {R S U M : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup U] [AddCommGroup M] [Module S U] [Module S M]
  {f : U →ₗ[S] M} {g : M →ₗ[S] U} {x : S}

/-- A factorization of multiplication by a regular element gives an injection
of duals in the opposite direction. -/
theorem injective_dualMap_of_comp_smul (h : ∀ y, f (g y) = x • y)
    (hx : IsLeftRegular x) : Function.Injective f.dualMap := by
  intro l r e
  ext y
  apply hx
  simpa only [dualMap_apply, h, map_smul, smul_eq_mul] using
    LinearMap.congr_fun e (g y)

/-- The complementary factor to an injection whose cokernel is killed by x. -/
theorem exists_mul_factor_of_injective (hf : Function.Injective f)
    (h : ∀ y, x • y ∈ range f) :
    ∃ g : M →ₗ[S] U, (∀ y, f (g y) = x • y) ∧ ∀ z, g (f z) = x • z := by
  let g := (LinearEquiv.ofInjective f hf).symm.toLinearMap.comp
    ((x • LinearMap.id : M →ₗ[S] M).codRestrict (range f) h)
  have hg (y : M) : f (g y) = x • y := by
    exact congrArg Subtype.val ((LinearEquiv.ofInjective f hf).apply_symm_apply ⟨_, h y⟩)
  exact ⟨g, hg, fun z ↦ hf (by rw [hg, map_smul])⟩

variable [Module R M] [IsScalarTower R S M]
  (ε : S →ₐ[R] R) (hx : ε x = 0) (hg : ∀ z, g (f z) = x • z)

/-- Restrict a functional to the complementary factor and evaluate on the divisor. -/
def divisorPairing (hx : ε x = 0) (hg : ∀ z, g (f z) = x • z) :
    Dual S U →ₗ[R] Dual R (M ⧸ range f) where
  toFun l := ((range f).restrictScalars R).liftQ
    (ε.toLinearMap.comp ((l.comp g).restrictScalars R)) (by
      rintro _ ⟨z, rfl⟩
      change ε (l (g (f z))) = 0
      rw [hg, map_smul, smul_eq_mul, map_mul, hx, zero_mul])
  map_add' l r := by
    ext m
    exact map_add ε (l (g m)) (r (g m))
  map_smul' t l := by
    ext m
    exact map_smul ε.toLinearMap t (l (g m))

@[simp] theorem divisorPairing_apply_mk (l : Dual S U) (m : M) :
    divisorPairing ε hx hg l (Submodule.Quotient.mk m) = ε (l (g m)) := by rfl

private theorem exists_div_of_regular {l : Dual S U} (hr : IsLeftRegular x)
    (h : ∀ z, x ∣ l z) : ∃ r : Dual S U, ∀ z, x * r z = l z := by
  choose r he using h
  refine ⟨{ toFun := r
            map_add' := fun a b ↦ hr (by dsimp only; rw [mul_add, ← he, ← he, ← he, map_add])
            map_smul' := fun s z ↦ hr (by
              change x * r (s • z) = x * (s * r z)
              rw [mul_left_comm, ← he, ← he, map_smul, smul_eq_mul]) }, fun z ↦ (he z).symm⟩

variable (hdiv : ∀ s, x ∣ s ↔ ε s = 0) (hr : IsLeftRegular x)
  (hf : ∀ y, f (g y) = x • y)

include hdiv hr hf in
/-- The pairing kills precisely the functionals extending over the larger lattice. -/
theorem divisorPairing_eq_zero_iff (l : Dual S U) :
    divisorPairing ε hx hg l = 0 ↔ l ∈ range f.dualMap := by
  constructor
  · intro h
    obtain ⟨r, he⟩ := exists_div_of_regular (l := l.comp g) hr fun y ↦
      (hdiv _).mpr (by
        rw [comp_apply, ← divisorPairing_apply_mk ε hx hg, h]
        rfl)
    refine ⟨r, ?_⟩
    ext z
    apply hr
    change x * r (f z) = x * l z
    rw [he, comp_apply, hg, map_smul, smul_eq_mul]
  · rintro ⟨r, rfl⟩
    apply LinearMap.ext
    intro m
    obtain ⟨y, rfl⟩ := (range f).mkQ_surjective m
    rw [Submodule.mkQ_apply, divisorPairing_apply_mk, dualMap_apply]
    change ε (r (f (g y))) = 0
    rw [hf, map_smul, smul_eq_mul, map_mul, hx, zero_mul]

include hdiv hr hf in
/-- For projective ambient module every functional on the quotient lifts
through the divisor pairing. -/
theorem surjective_divisorPairing [Module.Projective S M] :
    Function.Surjective (divisorPairing ε hx hg) := by
  intro l
  let : Module S R := Module.compHom R ε.toRingHom
  let p : S →ₗ[S] R :=
    { toFun := ε
      map_add' := map_add ε
      map_smul' := fun s t ↦ map_mul ε s t }
  let q : M →ₗ[S] R :=
    { toFun := fun y ↦ l ((range f).mkQ y)
      map_add' := by intros; simp
      map_smul' := fun s y ↦ by
        rw [Submodule.mkQ_smul_of_section ε (range f) x (fun t ↦ (hdiv t).mpr)
          (fun m ↦ ⟨g m, hf m⟩), map_smul]
        rfl }
  obtain ⟨r, he⟩ := Module.projective_lifting_property p q
    (fun t ↦ ⟨algebraMap R S t, ε.commutes t⟩)
  have he' (y : M) : ε (r y) = l ((range f).mkQ y) := LinearMap.congr_fun he y
  obtain ⟨t, ht⟩ := exists_div_of_regular (l := r.comp f) hr fun z ↦ (hdiv _).mpr (by
    rw [comp_apply, he', Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr
      (mem_range_self f z), map_zero])
  refine ⟨t, ?_⟩
  apply LinearMap.ext
  intro m
  obtain ⟨y, rfl⟩ := (range f).mkQ_surjective m
  rw [Submodule.mkQ_apply, divisorPairing_apply_mk]
  have ht' : t (g y) = r y := hr (by dsimp only; rw [ht, comp_apply, hf, map_smul, smul_eq_mul])
  change ε (t (g y)) = l ((range f).mkQ y)
  rw [ht', he']

end LinearMap
