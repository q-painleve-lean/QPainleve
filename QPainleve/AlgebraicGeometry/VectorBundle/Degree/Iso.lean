/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.Degree
import TauCeti.AlgebraicGeometry.VectorBundle.LocalLattice.Degree

/-! # Monomorphisms on proper integral curves -/

public section

open CategoryTheory
open scoped AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

universe u

variable (k : Type u) [Field k] {X : Scheme.{u}} [IsIntegral X] [X.Over (Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))] (hX : topologicalKrullDim X ≤ 1)
    {E F : FiniteLocallyFreeSheaf X}

include hX in
/-- A monomorphism of bundles on a proper integral curve is invertible
precisely when neither the rank nor the degree increases. Normality of
the curve is not needed. -/
theorem isIso_iff_rank_le_and_degree_le_of_mono (f : E ⟶ F) [Mono f.hom] :
    IsIso f ↔ F.rank (genericPoint X) ≤ E.rank (genericPoint X) ∧ degree k F ≤ degree k E := by
  constructor
  · intro hf
    let e := (Scheme.Modules.isFiniteLocallyFree X).ι.mapIso (asIso f)
    exact ⟨(DFunLike.congr_fun (rank_eq_of_iso e) (genericPoint X)).ge, (degree_congr k e).ge⟩
  rintro ⟨hr, hd⟩
  have hr' := LinearMap.finrank_le_finrank_of_injective (f := ((genericFiber X).map f).hom.hom)
    (genericFiber_map_injective f)
  rw [finrank_genericFiber, finrank_genericFiber] at hr'
  have heq := le_antisymm hr' hr
  have : IsNoetherian X := isNoetherian_of_finiteType (X ↘ Spec (.of k))
  have hi : IsIso ((genericFiber X).map f) := by
    have : IsIso ((finiteProjectiveModules _).ι.map ((genericFiber X).map f)) :=
      (ConcreteCategory.isIso_iff_bijective ((genericFiber X).map f).hom).mpr
        (genericFiber_map_bijective f heq)
    exact isIso_of_reflects_iso _ (finiteProjectiveModules _).ι
  let g := asIso ((genericFiber X).map f)
  have hc (x : X) : Order.coheight x ≤ 1 :=
    WithBot.coe_le_coe.mp ((TauCeti.coheight_le_topologicalKrullDim x).trans hX)
  have hpos (p : CodimensionOnePoint X) : 0 < ((X ↘ Spec (.of k)).residueDegree p : ℤ) := by
    have hclosed := TauCeti.isClosed_singleton_of_forall_coheight_le_one_of_coheight_eq_one
      hc p.property
    exact_mod_cast Nat.pos_of_ne_zero
      (Scheme.Hom.residueDegree_ne_zero_of_isClosed (X ↘ Spec (.of k)) hclosed)
  have he := relativeDegree_determinantDivisor g k hX
  rw [le_antisymm hd (degree_le_of_mono k hX f heq), sub_self] at he
  obtain ⟨e, he', -⟩ := (existsUnique_genericFiber_mapIso_eq_iff_weightedDegree_eq_zero g
    (fun p _ hv ↦ genericFiber_map_mem_localLattice f p hv) hc
    (w := fun p ↦ (X ↘ Spec (.of k)).residueDegree p) (fun p _ ↦ hpos p)).mpr (by
      simpa only [SchemeWeilDivisor.relativeDegree_apply, WeilDivisor.weightedDegree_apply]
        using he)
  have h : e.hom = f := (genericFiber X).map_injective (congrArg Iso.hom he')
  rw [← h]
  infer_instance

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
