/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Projection.Basic
public import QPainleve.Algebra.QuantumTorus.Ray.Equivariant
import QPainleve.LinearAlgebra.Dual.Primitive

/-! # The projection character acting on an equivariant ray -/

public section

open scoped Pointwise
open Module TauCeti

namespace QPainleve.IntegralTorus

/-- The normalized projection translates a ray filtration by its signed weight. -/
theorem projectionX_smul_step {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {q : Rˣ} {N : Type*} [AddCommGroup N] [Module.Free ℤ N] {o : Orientation ℤ N (Fin 2)}
    {h : finrank ℤ N = 2} {a : OrientedTorus o h q →ₐ[R] Module.End R M}
    {v : N} {P : ℤ → Submodule R M} (he : IsRayEquivariant a v P)
    {x : Dual ℤ N} (hx : IsPrimitive x) (n : ℤ) :
    Units.map a.toMonoidHom (o.projectionX h q x) • P n = P (n + x v) := by
  obtain ⟨w, hw⟩ := Dual.isPrimitive_iff_exists_apply_eq_one.mp hx
  erw [← o.rayOperatorEquiv_X_eq_map_projectionX h q hw a]
  exact he.X_smul a hw n

end QPainleve.IntegralTorus
