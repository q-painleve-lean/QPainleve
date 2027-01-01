/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Lattice
import QPainleve.Algebra.Group.Action.Pow
import QPainleve.RingTheory.LaurentSeries.Rescale.Expansion

/-! # Transporting power series spans through cyclic translations -/

public section

open scoped PowerSeries LaurentSeries Pointwise
open TauCeti TauCeti.LaurentSeries Submodule QPainleve.LaurentSeries

namespace QPainleve.ToricQConnection.CyclicEndFlag

section

variable {R S M N : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [Module R⟦X⟧ M] [Module R⸨X⸩ M]
    [IsScalarTower R R⟦X⟧ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M]
    [AddCommGroup N] [Module S N] [Module S⟦X⟧ N] [Module S⸨X⸩ N]
    [IsScalarTower S S⟦X⟧ N] [IsScalarTower S⟦X⟧ S⸨X⸩ N]
    {p : Rˣ} {q : Sˣ} {F : M ≃ₗ[R] M} {G : N ≃ₗ[S] N}
    {m r r' : ℕ} {a : ℤ} {t : Fin r → R} {d : Fin r → ℕ}
    {t' : Fin r' → S} {d' : Fin r' → ℕ}
    {L : ProjectiveLattice R⟦X⟧ R⸨X⸩ M} {L' : ProjectiveLattice S⟦X⟧ S⸨X⸩ N}
    (D : CyclicEndFlag p F m a t d L) (E : CyclicEndFlag q G m a t' d' L')

/-- Generation at independently chosen stages of two flags can be tested at any
one degree. The lengths and coefficient rings may differ. Only equivariance of
the underlying function is used. -/
theorem span_image_lattice_eq_iff {b : M → N}
    (hz : ∀ x, b ((unitX : R⸨X⸩ˣ) • x) = (unitX : S⸨X⸩ˣ) • b x)
    (hf : ∀ x, b (F x) = G (b x)) (k : ℤ) (j : Fin (r + 1)) (j' : Fin (r' + 1)) :
    span S⟦X⟧ (b '' (D.lattice k j : Set M)) = (E.lattice k j').toSubmodule ↔
      span S⟦X⟧ (b '' (D.stage j : Set M)) = (E.stage j').toSubmodule := by
  have := IsScalarTower.to₁₃₄ R R⟦X⟧ R⸨X⸩ M
  have := IsScalarTower.to₁₃₄ S S⟦X⟧ S⸨X⸩ N
  let H (U : Set M) := (span S⟦X⟧ (b '' U) : Set N)
  have hc (U : Set M) : H (coordinate R M • U) = coordinate S N • H U := by
    change (span S⟦X⟧ (b '' (coordinate R M '' U)) : Set N) =
      coordinate S N '' (span S⟦X⟧ (b '' U) : Set N)
    rw [show ⇑(coordinate R M) = fun x ↦ (unitX : R⸨X⸩ˣ) • x from funext coordinate_apply,
      show ⇑(coordinate S N) = fun x ↦ (unitX : S⸨X⸩ˣ) • x from funext coordinate_apply,
      Set.image_comm hz, Set.image_smul, Set.image_smul, span_smul, coe_pointwise_smul]
  have hg (U : Set M) : H (F • U) = G • H U := by
    let g : N →ₛₗ[((rescale q).toRingEquiv : S⸨X⸩ →+* S⸨X⸩)] N :=
      { G.toAddEquiv.toAddMonoidHom with map_smul' := E.semilinear }
    change (span S⟦X⟧ (b '' (F '' U)) : Set N) = G '' (span S⟦X⟧ (b '' U) : Set N)
    rw [Set.image_comm hf]
    exact (image_span_powerSeries q g _).symm
  obtain ⟨u, v, h⟩ := D.flag
  have e := TauCeti.apply_zpow_smul (MulAction.apply_ordered_smul hc hg u v) k
  conv_lhs => rw [← SetLike.coe_set_eq]
  conv_rhs => rw [← SetLike.coe_set_eq]
  change H ((D.lattice k j).toSubmodule.restrictScalars R) =
    ((E.lattice k j').toSubmodule.restrictScalars S : Set N) ↔ H (D.stage j) = (E.stage j' : Set N)
  rw [D.restrictScalars_lattice h.cyclic.bezout, E.restrictScalars_lattice h.cyclic.bezout,
    coe_pointwise_smul, coe_pointwise_smul, e]
  exact (MulAction.injective ((coordinate S N ^ u * G ^ v) ^ k)).eq_iff

end

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module R⟦X⟧ M]
    [Module R⸨X⸩ M] [IsScalarTower R R⟦X⟧ M] [IsScalarTower R⟦X⟧ R⸨X⸩ M]
    [AddCommGroup N] [Module R N] [Module R⟦X⟧ N] [Module R⸨X⸩ N]
    [IsScalarTower R R⟦X⟧ N] [IsScalarTower R⟦X⟧ R⸨X⸩ N]
    {p q : Rˣ} {F : M ≃ₗ[R] M} {G : N ≃ₗ[R] N} {m r r' : ℕ} {a : ℤ}
    {t : Fin r → R} {d : Fin r → ℕ} {t' : Fin r' → R} {d' : Fin r' → ℕ}
    {L : ProjectiveLattice R⟦X⟧ R⸨X⸩ M} {K : ProjectiveLattice R⟦X⟧ R⸨X⸩ N}
    (D : CyclicEndFlag p F m a t d L) (E : CyclicEndFlag q G m a t' d' K)

/-- For a power series linear intertwiner, equality of images between
two chosen steps propagates to all their simultaneous translates. -/
theorem map_lattice_eq_iff {f : M →ₗ[R⟦X⟧] N} (hF : ∀ x, f (F x) = G (f x))
    (k : ℤ) (i : Fin (r + 1)) (j : Fin (r' + 1)) :
    (D.lattice k i).toSubmodule.map f = (E.lattice k j).toSubmodule ↔
      (D.stage i).toSubmodule.map f = (E.stage j).toSubmodule := by
  have := IsScalarTower.to₁₃₄ R R⟦X⟧ R⸨X⸩ M
  have := IsScalarTower.to₁₃₄ R R⟦X⟧ R⸨X⸩ N
  have ht := D.span_image_lattice_eq_iff E (b := f)
    (fun x ↦ by simpa only [coordinate_apply] using f.map_laurentSeries_coordinate x) hF k i j
  change span R⟦X⟧ (f '' (D.lattice k i).toSubmodule) = _ ↔
    span R⟦X⟧ (f '' (D.stage i).toSubmodule) = _ at ht
  simpa only [← map_span, span_eq] using ht

end QPainleve.ToricQConnection.CyclicEndFlag
