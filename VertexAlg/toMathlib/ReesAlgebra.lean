/-
Copyright (c) 2026 Scott Carnahan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Carnahan
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.DFinsupp
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.FilteredAlgebra.Basic
public import Mathlib.RingTheory.Ideal.Defs

import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Bound
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.ReduceModChar
import VertexAlg.toMathlib.DirectSum
import VertexAlg.toMathlib.Filtration
/-!
Remove when merged
-/

@[expose] public section

variable {ι N R A σ : Type*}

namespace Submodule

variable [Semiring R] [AddCommMonoid N] [Module R N]

open DFinsupp

variable [DecidableEq ι]

theorem biSup_eq_range_dfinsupp_lsum' (R' : Type*) [Semiring R'] [Module R' N]
    [SMulCommClass R R' N] (p : ι → Prop) [DecidablePred p] (S : ι → Submodule R N) :
    ⨆ (i) (_ : p i), S i =
      LinearMap.range (LinearMap.comp
        (DFinsupp.lsum R' (fun i => (S i).subtype))
          (DFinsupp.filterLinearMap R _ p)) := by
  apply le_antisymm
  · refine iSup₂_le fun i hi y hy => ⟨DFinsupp.single i ⟨y, hy⟩, ?_⟩
    rw [LinearMap.comp_apply, filterLinearMap_apply, filter_single_pos _ _ hi]
    simp only [lsum_apply_apply, sumAddHom_single, LinearMap.toAddMonoidHom_coe, coe_subtype]
  · rintro x ⟨v, rfl⟩
    refine dfinsuppSumAddHom_mem _ _ _ fun i _ => ?_
    refine mem_iSup_of_mem i ?_
    by_cases hp : p i
    · simp [hp]
    · simp [hp]

theorem mem_biSup_iff_exists_dfinsupp' (R' : Type*) [Semiring R'] [Module R' N]
    [SMulCommClass R R' N] (p : ι → Prop) [DecidablePred p] (S : ι → Submodule R N)
    (x : N) :
    (x ∈ ⨆ (i) (_ : p i), S i) ↔
      ∃ f : Π₀ i, S i,
        DFinsupp.lsum R' (fun i => (S i).subtype) (f.filter p) = x :=
  SetLike.ext_iff.mp (biSup_eq_range_dfinsupp_lsum' R' p S) x

end Submodule

section

variable [CommSemiring R] [Semiring A] [Algebra R A]

lemma mul_mem_f_lt_right [PartialOrder ι] [AddMonoid ι] [AddLeftStrictMono ι]
    (F : ι → Submodule R A) (F_lt : ι → Submodule R A) [IsRingFiltration F F_lt] (i j : ι)
    {x y : A} (hx : x ∈ F i) (hy : y ∈ F_lt j) :
    x * y ∈ F_lt (i + j) := by
  classical
  rw [IsFiltration.f_lt_eq_sup F F_lt j, Submodule.mem_biSup_iff_exists_dfinsupp' R] at hy
  obtain ⟨f, hf⟩ := hy
  rw [← hf, DFinsupp.lsum_subtype_coe F _, DFinsupp.sum, Finset.mul_sum]
  refine Submodule.sum_mem (F_lt (i + j)) ?_
  intro k _
  by_cases hk : k < j
  · simp only [hk, ↓reduceIte]
    suffices F (i + k) ≤ F_lt (i + j) from
      this (SetLike.mul_mem_graded hx (Submodule.coe_mem (f k)))
    exact IsFiltration.is_le <| add_lt_add_right hk i
  · simp [hk]

end

section

variable [CommSemiring R] [Semiring A] [Algebra R A] (F : ι → Submodule R A)

/-- The Rees Algebra of a filtration on a ring. -/
def reesAlgebra1 [AddMonoid ι] [SetLike.GradedMonoid F] :
    Subalgebra R (AddMonoidAlgebra A ι) where
  carrier := {f : AddMonoidAlgebra A ι | ∀ i, f.coeff i ∈ F i}
  mul_mem' {a b} ha hb i := by
    classical
    rw [AddMonoidAlgebra.coeff_mul]
    refine Submodule.finsuppSum_mem R (F i) a.coeff _ fun j _ ↦
      Submodule.finsuppSum_mem R (F i) b.coeff _ fun k _ ↦ ?_
    by_cases h : j + k = i
    · simp_all only [Set.mem_ofPred_eq, ↓reduceIte]
      rw [← h]
      exact SetLike.GradedMul.mul_mem (ha j) (hb k)
    · simp [h]
  add_mem' ha hb i := by
    simp_all only [Set.mem_ofPred_eq, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]
    exact Submodule.add_mem (F i) (ha i) (hb i)
  algebraMap_mem' r i := by
    by_cases h : i = 0
    · simp only [h, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
      AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
      exact SetLike.algebraMap_mem_graded F r
    · simp [h]

lemma mem_reesAlgebra1_iff [AddMonoid ι] [SetLike.GradedMonoid F] (a : AddMonoidAlgebra A ι) :
    a ∈ reesAlgebra1 F ↔ ∀ i, a.coeff i ∈ F i := Iff.of_eq rfl

theorem mem_reesAlgebra1_iff_support [AddMonoid ι] [SetLike.GradedMonoid F]
    (a : AddMonoidAlgebra A ι) :
    a ∈ reesAlgebra1 F ↔ ∀ i ∈ a.coeff.support, a.coeff i ∈ F i := by
  rw [mem_reesAlgebra1_iff]
  refine ⟨fun h i hi ↦ h i, fun h i ↦ ?_⟩
  by_cases hi : i ∈ a.coeff.support; · exact h i hi
  rw [Finsupp.notMem_support_iff.mp hi]
  exact Submodule.zero_mem (F i)

/-- The canonical ideal of a Rees Algebra, whose `i`th piece is the supremum of all pieces of degree
strictly less than `i`. -/
def reesIdeal [PartialOrder ι] [AddMonoid ι] [AddLeftStrictMono ι] (F_lt : ι → Submodule R A)
    [IsRingFiltration F F_lt] :
    Ideal (reesAlgebra1 F) where
  carrier := {f : reesAlgebra1 F | ∀ i, f.val.coeff i ∈ F_lt i}
  add_mem' ha hb i := by
    simp_all only [Set.mem_ofPred_eq, AddMemClass.coe_add, AddMonoidAlgebra.coeff_add,
      Finsupp.coe_add, Pi.add_apply]
    exact Submodule.add_mem (F_lt i) (ha i) (hb i)
  zero_mem' i := by by_cases h : i = 0 <;> simp [h]
  smul_mem' a b hb i := by
    simp_all only [Set.mem_ofPred_eq, smul_eq_mul, MulMemClass.coe_mul]
    classical
    rw [AddMonoidAlgebra.coeff_mul]
    refine Submodule.finsuppSum_mem R (F_lt i) a.val.coeff _ fun j _ ↦
      Submodule.finsuppSum_mem R (F_lt i) b.val.coeff _ fun k _ ↦ ?_
    by_cases h : j + k = i
    · simp only [← h, ↓reduceIte]
      obtain ⟨a, ha⟩ := a
      have : a.coeff j ∈ F j := (Submodule.mem_toAddSubmonoid (F j) (a.coeff j)).mp (ha j)
      exact mul_mem_f_lt_right F F_lt j k this (hb k)
    · simp [h]





end
