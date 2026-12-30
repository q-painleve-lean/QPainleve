/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.Modules.Derived.DQCoh.Basic

/-! # Derived twists by line bundles -/

public noncomputable section

open CategoryTheory DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Coherent
open CategoryTheory.MonoidalCategory TauCeti.AlgebraicGeometry

universe u v

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{v} X.Modules] (L : InvertibleSheaf X)

/-- Twisting complexes by a line bundle using the exact tensor functor. -/
abbrev derivedTensorRight : DerivedCategory X.Modules ⥤ DerivedCategory X.Modules :=
  (tensorRight L.obj).mapDerivedCategory

/-- A line bundle twist preserves quasi-coherence of cohomology in every degree. -/
theorem _root_.TauCeti.AlgebraicGeometry.Coherent.DQCoh.derivedTensorRight
    {K : DerivedCategory X.Modules} (hK : DQCoh X K) :
    DQCoh X ((derivedTensorRight L).obj K) := by
  rw [DQCoh.mem_iff] at hK ⊢
  exact (homologyIn_iff (P := Scheme.Modules.isQuasicoherent X) _).mp
    (homologyIn_mapDerivedCategory_obj (P := Scheme.Modules.isQuasicoherent X)
      (tensorRight L.obj) (fun M (_ : M.IsQuasicoherent) ↦
        isQuasicoherent_tensorObj X M L.obj) ((homologyIn_iff K).mpr hK))

end AlgebraicGeometry.Scheme.Modules
