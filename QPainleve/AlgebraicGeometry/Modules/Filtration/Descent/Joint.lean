/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Joint.Affine
public import QPainleve.AlgebraicGeometry.Modules.Subobject.Descent
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import TauCeti.AlgebraicGeometry.ResidueField

/-! # Joint separation is local for jointly surjective families -/

public noncomputable section

open CategoryTheory
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {Y : Scheme.{u}} {J : Type*} {T : J → Scheme.{u}} (f : ∀ j, T j ⟶ Y)
    {M : Y.Modules} {I : Type*}

/-- A geometric point lifts to one member of a jointly surjective family
after possibly extending the algebraically closed field. Zero intersection
descends along that field extension by containment, with no assertion that
an arbitrary intersection commutes with pullback. -/
theorem iInf_pulled_eq_bot_iff_forall_pulled (hf : ∀ y : Y, ∃ j, y ∈ Set.range (f j))
    {D : Type*} (U : D → Subobject M) :
    (∀ {K : Type u} [Field K] [IsAlgClosed K] (x : Spec (.of K) ⟶ Y),
      (⨅ d, pulled x (U d)) = ⊥) ↔
      ∀ j {K : Type u} [Field K] [IsAlgClosed K] (x : Spec (.of K) ⟶ T j),
        (⨅ d, pulled x (pulled (f j) (U d))) = ⊥ := by
  constructor
  · intro h j K _ _ x
    apply (Subobject.mapIsoToOrderIso ((pullbackComp x (f j)).app M)).injective
    rw [pulled_comp_iInf, OrderIso.map_bot, h]
  intro h K _ _ x
  obtain ⟨u⟩ := (inferInstance : Nonempty (Spec (.of K)))
  obtain ⟨j, v, hv⟩ := hf (x u)
  obtain ⟨z, -⟩ := Scheme.Pullback.exists_preimage_pullback u v hv.symm
  let Z := Limits.pullback x (f j)
  let a := Z.fromSpecAlgebraicClosure z
  let p := a ≫ pullback.fst x (f j)
  let q := a ≫ pullback.snd x (f j)
  have sq : CommSq p q x (f j) :=
    ⟨by simp only [p, q, Category.assoc, pullback.condition]⟩
  apply iInf_eq_bot_of_pulled_eq_bot _ p.ofArrows_mem_fpqcTopology
  intro _
  simp only [← pulled_eq_imageSubobject]
  apply (Subobject.mapIsoToOrderIso ((pullbackCompIsoOfCommSq sq).app M)).injective
  simp only [OrderIso.map_iInf, pulled_commSq _ sq, OrderIso.map_bot]
  exact h j q

/-- Joint separation can be checked after a jointly surjective base change. -/
theorem jointlySeparated_iff_forall_pulled (hf : ∀ y : Y, ∃ j, y ∈ Set.range (f j))
    (P : I → ℤ → Subobject M) :
    JointlySeparated P ↔ ∀ j, JointlySeparated (fun i n ↦ pulled (f j) (P i n)) := by
  simpa only [jointlySeparated_iff, iInf_prod] using
    iInf_pulled_eq_bot_iff_forall_pulled f hf (fun a : I × ℤ ↦ P a.1 a.2)

/-- A jointly surjective family of affine charts suffices to check geometric
vanishing of an arbitrary family of subobjects by scalar extension.
Flatness of the charts and global quasi-coherence on `Y` are unnecessary. -/
theorem iInf_pulled_eq_bot_iff_forall_affine_baseChange {N : Y.Modules}
    {D : Type*} {U : D → Subobject N} {A : J → CommRingCat.{u}} (p : ∀ j, Spec (A j) ⟶ Y)
    (hp : ∀ y : Y, ∃ j, y ∈ Set.range (p j))
    (hN : ∀ j, ((pullback (p j)).obj N).IsQuasicoherent)
    (hU : ∀ j d, (pulled (p j) (U d) : (Spec (A j)).Modules).IsQuasicoherent) :
    (∀ {K : Type u} [Field K] [IsAlgClosed K] (x : Spec (.of K) ⟶ Y),
      (⨅ d, pulled x (U d)) = ⊥) ↔
      ∀ j (K : Type u) [Field K] [IsAlgClosed K] [Algebra (A j) K],
        (⨅ d, (LinearMap.range
          (moduleSpecΓFunctor.map (pulled (p j) (U d)).arrow).hom).baseChange K) = ⊥ := by
  rw [iInf_pulled_eq_bot_iff_forall_pulled p hp]
  exact forall_congr' fun j ↦ have := hN j; iInf_pulled_eq_bot_iff_baseChange (hU j)

/-- A jointly surjective family of affine charts suffices to check joint
separation by scalar extension. Flatness of the charts and global
quasi-coherence on `Y` are unnecessary. -/
theorem jointlySeparated_iff_forall_affine_baseChange {N : Y.Modules}
    {Q : I → ℤ → Subobject N} {A : J → CommRingCat.{u}} (p : ∀ j, Spec (A j) ⟶ Y)
    (hp : ∀ y : Y, ∃ j, y ∈ Set.range (p j))
    (hN : ∀ j, ((pullback (p j)).obj N).IsQuasicoherent)
    (hQ : ∀ j i n, (pulled (p j) (Q i n) : (Spec (A j)).Modules).IsQuasicoherent) :
    JointlySeparated Q ↔ ∀ j (K : Type u) [Field K] [IsAlgClosed K] [Algebra (A j) K],
      (⨅ i, ⨅ n, (LinearMap.range
        (moduleSpecΓFunctor.map (pulled (p j) (Q i n)).arrow).hom).baseChange K) = ⊥ := by
  simpa only [jointlySeparated_iff, iInf_prod] using
    iInf_pulled_eq_bot_iff_forall_affine_baseChange p hp hN
      (U := fun a : I × ℤ ↦ Q a.1 a.2) (fun j a ↦ hQ j a.1 a.2)

end AlgebraicGeometry.Scheme.Modules.Filtration
