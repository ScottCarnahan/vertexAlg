/-
Copyright (c) 2026 Scott Carnahan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Carnahan
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Order.BourbakiWitt
public import Mathlib.RingTheory.FilteredAlgebra.Basic

import Mathlib.Algebra.Algebra.Operations

/-!
Remove when merged
-/

@[expose] public section

variable {ι R A σ : Type*}

section filtration

variable [AddCommMonoid ι] [PartialOrder ι] [CommSemiring R]
  [Semiring A] [Algebra R A] (F : ι → Submodule R A)

lemma isRingFiltration_of_graded [AddLeftMono ι] [SetLike.GradedMonoid F] :
    IsRingFiltration (fun i ↦ ⨆ j ≤ i, F j) (fun i ↦ ⨆ j < i, F j) where
  mono _ _ h := biSup_mono fun _ hk ↦ hk.trans h
  is_le h := biSup_mono fun _ hk ↦ hk.trans_lt h
  is_sup _ _ h :=
    iSup₂_le fun k hk ↦ (le_iSup₂ (f := fun j (_ : j ≤ k) ↦ F j) k le_rfl).trans (h k hk)
  one_mem := le_iSup₂ (f := fun j (_ : j ≤ 0) ↦ F j) 0 le_rfl (SetLike.one_mem_graded F)
  mul_mem {i j} _ _ hx hy := by
    suffices (⨆ k ≤ i, F k) * (⨆ l ≤ j, F l) ≤ ⨆ m ≤ i + j, F m from
      this (Submodule.mul_mem_mul hx hy)
    simp_rw [Submodule.iSup_mul, Submodule.mul_iSup, iSup_le_iff]
    exact fun k hk l hl ↦ le_iSup₂_of_le (k + l) (add_le_add hk hl)
      (Submodule.mul_le.mpr fun _ ha _ hb ↦ SetLike.mul_mem_graded ha hb)

end filtration


section

variable [Preorder ι] [CompleteLattice σ] [SetLike σ A]
  (F : ι → σ) (F_lt : outParam <| ι → σ) [IsFiltration F F_lt]

lemma IsFiltration.f_lt_eq_sup (i : ι) :
    F_lt i = ⨆ j < i, F j :=
  le_antisymm_iff.mpr ⟨IsFiltration.is_sup (F := F) (⨆ j < i, F j) i fun j h ↦
    le_iSup₂_of_le j h (le_refl F j),
    iSup₂_le fun _ h ↦ IsFiltration.is_le h⟩

end
