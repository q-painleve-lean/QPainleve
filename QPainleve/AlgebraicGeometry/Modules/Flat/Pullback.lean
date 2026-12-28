/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Flat.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
public import TauCeti.AlgebraicGeometry.Sites.Fpqc

/-! # Stalkwise detection of flatness by pullback -/

public section

open CategoryTheory
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (M : Y.Modules) (f : X ⟶ Y) (x : X)

open TauCeti.SheafOfModules

/-- Flatness at a point passes to every point over it. -/
theorem flat_stalk_pullback
    (h : Module.Flat (Y.presheaf.stalk (f x)) (M.presheaf.stalk (f x))) :
    Module.Flat (X.presheaf.stalk x) (((pullback f).obj M).presheaf.stalk x) := by
  let : Algebra (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) :=
    stalkAlgebra f.toRingCatSheafHom x
  refine (Module.Flat.equiv_iff (pullbackStalkEquiv f.toRingCatSheafHom M x)).mp ?_
  exact Module.Flat.baseChange (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)
    (M.presheaf.stalk (f x))

/-- A flat stalk map suffices to reflect flatness at one point.
No quasi-coherence or global flatness of the morphism is needed. -/
theorem flat_stalk_pullback_iff (hf : (f.stalkMap x).hom.Flat) :
    Module.Flat (X.presheaf.stalk x) (((pullback f).obj M).presheaf.stalk x) ↔
      Module.Flat (Y.presheaf.stalk (f x)) (M.presheaf.stalk (f x)) := by
  let := stalkAlgebra f.toRingCatSheafHom x
  have hh : (ringStalkMap f.toRingCatSheafHom x).hom.FaithfullyFlat := by
    rw [Scheme.Hom.ringStalkMap_toRingCatSheafHom]
    exact f.faithfullyFlat_stalkMap x hf
  have : Module.FaithfullyFlat _ _ := hh
  exact (Module.Flat.equiv_iff (pullbackStalkEquiv f.toRingCatSheafHom M x).symm).trans
    (Module.Flat.iff_flat_tensorProduct _ _ _)

/-- Pullback preserves flatness over the local rings. -/
theorem IsFlatOver.pullback_id {M : Y.Modules} (h : M.IsFlatOver (𝟙 Y)) :
    ((pullback f).obj M).IsFlatOver (𝟙 X) :=
  isFlatOver_id_iff.mpr fun x ↦ flat_stalk_pullback M f x (isFlatOver_id_iff.mp h _)

/-- Flatness over the local rings can be checked on any fpqc covering
family, including families whose arrows need not all be flat. -/
theorem isFlatOver_id_iff_of_mem_fpqcTopology {J : Type*} {Z : J → Scheme.{u}}
    (p : ∀ j, Z j ⟶ Y) (hp : Sieve.ofArrows Z p ∈ Scheme.fpqcTopology Y) :
    M.IsFlatOver (𝟙 Y) ↔ ∀ j, ((pullback (p j)).obj M).IsFlatOver (𝟙 (Z j)) := by
  refine ⟨fun h j ↦ h.pullback_id (p j), fun h ↦ isFlatOver_id_iff.mpr fun y ↦ ?_⟩
  obtain ⟨T, g, hg, hr, z, rfl⟩ :=
    TauCeti.AlgebraicGeometry.Scheme.exists_flat_mem_range_of_mem_fpqcTopology hp y
  apply (flat_stalk_pullback_iff M g z (Flat.stalkMap g z)).mp
  obtain ⟨j, a, rfl⟩ := Sieve.ofArrows.exists hr
  exact isFlatOver_id_iff.mp (IsFlatOver.of_iso ((pullbackComp a (p j)).app M)
    ((h j).pullback_id a)) z

/-- The kernel inclusion of a surjection remains monic after base change
when its target is flat at the image points. -/
theorem mono_pullback_kernelSubobject_of_flat {M N : Y.Modules}
    (p : M ⟶ N) [Epi p] (g : X ⟶ Y)
    (hf : ∀ x : X, Module.Flat (Y.presheaf.stalk (g x)) (N.presheaf.stalk (g x))) :
    Mono ((pullback g).map (kernelSubobject p).arrow) := by
  have : Mono ((pullback g).map (kernel.ι p)) :=
    (shortExact_map_pullback_of_flat_X₃ g (TauCeti.kernelSequence_shortExact p) hf).mono_f
  rw [← kernelSubobject_arrow, Functor.map_comp]
  infer_instance

end AlgebraicGeometry.Scheme.Modules
