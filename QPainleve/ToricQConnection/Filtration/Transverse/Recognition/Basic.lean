/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.RayModule

/-!
# Transverse filtrations on a fixed module of sections

The data to be tested are a pair of operators, two chart images and a cut.
Only two translations per ray are needed. Neither a choice of basis of the
module nor an action of the oriented torus is part of the test.
-/

public noncomputable section

open Module Submodule TauCeti
open scoped Pointwise

namespace QPainleve.IntegralTorus

variable {ι R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {q : Rˣ}
    {B : Operators q (Module.End R M)} {c : ι → ℤ}
    {L : Fin 2 → Set M} {P Q : ι → ℤ → Submodule R M}

/-- A system of integral ray filtrations on a given representation of the
two generators, realizing the prescribed chart images. The functions `b`
and `a` record the degrees of the coordinate and shift, respectively. -/
structure IsTransverseFiltration (B : Operators q (Module.End R M))
    (b a c : ι → ℤ) (L : Fin 2 → Set M) (P : ι → ℤ → Submodule R M) : Prop where
  antitone : ∀ i, Antitone (P i)
  exhaustive : ∀ i, ⨆ n, P i n = ⊤
  coord : ∀ i n, B.X • P i n = P i (n + b i)
  shift : ∀ i n, B.F • P i n = P i (n + a i)
  finite : ∀ i, Module.Finite R ((P i 0).Subquotient (P i 1))
  projective : ∀ i, Projective R ((P i 0).Subquotient (P i 1))
  exists_cut : ∃ d, Function.Surjective (filtrationDiagonal P d) ∧
    Module.Finite R (intersectionStep P d) ∧ Projective R (intersectionStep P d)
  chart : ∀ i, L i = if i = 0 then {s | ∀ j, 0 < b j → s ∈ P j (c j)}
    else {s | ∀ j, b j < 0 → s ∈ P j (c j)}

namespace IsTransverseFiltration

variable {N : Type*} [AddCommGroup N] [Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {v : ι → N} {x y : Dual ℤ N}

variable (H : IsTransverseFiltration B (x ∘ v) (y ∘ v) c L P)

include H in
/-- The two shift equations suffice for equivariance under all monomials. -/
theorem equivariant {w : N} (hw : x w = 1) (he : o.intersectionForm w = y) (i : ι) :
    IsRayEquivariant ((rayOperatorEquiv o h q hw).symm B) (v i) (P i) := by
  rw [isRayEquivariant_iff_forall_smul _ hw, Equiv.apply_symm_apply, he]
  exact ⟨H.coord i, H.shift i⟩

/-- Recover a ray module on the given carrier. The action is expressed
in the basis dual to the projection and complementary character. -/
@[expose] def rayModule (H : IsTransverseFiltration B (x ∘ v) (y ∘ v) c L P)
    {w : N} (hw : x w = 1) (he : o.intersectionForm w = y) : RayModule o h q v where
  carrier := ModuleCat.of R M
  action := (rayOperatorEquiv o h q hw).symm B
  step := P
  antitone := H.antitone
  exhaustive := H.exhaustive
  equivariant := H.equivariant hw he
  finite := H.finite
  projective := H.projective
  exists_cut := H.exists_cut

variable {w : N} (hw : x w = 1) (he : o.intersectionForm w = y)

@[simp] theorem rayModule_carrier :
    (H.rayModule (h := h) hw he).carrier = ModuleCat.of R M := by rfl

@[simp] theorem rayModule_step :
    (H.rayModule (h := h) hw he).step = P := by rfl

@[simp] theorem rayModule_action :
    (H.rayModule (h := h) hw he).action = (rayOperatorEquiv o h q hw).symm B := by rfl

end IsTransverseFiltration

end QPainleve.IntegralTorus
