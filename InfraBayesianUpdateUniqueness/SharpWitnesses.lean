/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import InfraBayesianUpdateUniqueness.ScaleAndPostUpdate
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp Strict-Preference Witness Families (Parts 1.1, 1.2, 2, 4.2)

Constructs the unified `3k`-state, `4k`-state, and `(3k + 1)`-state witness families proving:
- `crisp_dynamic_inconsistency_sharp` (Part 1.1)
- `gbr_and_mlu_total_collapse` (Part 1.2)
- `unified_scaleL_sharp` (Part 2)
- `unitScale_basic_bound` (Part 2(a))
- `weak_pref_constant_one_abandonment` (Part 2(a) weak tie)
- `kosoy_scaleL_collapse_threshold` (Part 2(b))
- `post_update_conservation_and_inconsistency` (Part 4.2)
-/

@[expose] public section

namespace InfraBayesianUpdateUniqueness

/-! ### Helper: strict glued inequality implies positive update width and strict conditional preference -/

lemma strict_glue_to_twoAct_pref {n r k : ℕ} (h : BasicInfra n r)
    (dp : DecisionProblem n k 2) {α : ℝ}
    (hstrict_glue : ∀ j : Fin k,
      eval h (glue (dp.event j) (dp.util 1) (fun _ => α)) <
        eval h (glue (dp.event j) (dp.util 0) (fun _ => α))) :
    ∃ hD : ∀ j, 0 < updateWidth h (dp.event j) (fun _ => α),
      StrictCondPref h dp α hD (fun _ => 0) := by
  have hD : ∀ j : Fin k, 0 < updateWidth h (dp.event j) (fun _ => α) := fun j => by
    unfold updateWidth
    have hlo : eval h (glue (dp.event j) (fun _ => 0) (fun _ => α)) ≤
        eval h (glue (dp.event j) (dp.util 1) (fun _ => α)) :=
      eval_mono h fun i => by
        unfold glue; split_ifs
        · exact (dp.util_bounds 1 i).1
        · exact le_rfl
    have hhi : eval h (glue (dp.event j) (dp.util 0) (fun _ => α)) ≤
        eval h (glue (dp.event j) (fun _ => 1) (fun _ => α)) :=
      eval_mono h fun i => by
        unfold glue; split_ifs
        · exact (dp.util_bounds 0 i).2
        · exact le_rfl
    linarith [hstrict_glue j]
  refine ⟨hD, fun j a ha => ?_⟩
  fin_cases a
  · exact absurd rfl ha
  · rw [eval_update, eval_update]
    exact div_lt_div_of_pos_right (sub_lt_sub_right (hstrict_glue j) _) (hD j)

/-! ### Unified `3k`-State Parameterized Family (`threeKInfra`) -/

/-- State decomposition `Fin 3 × Fin k ≃ Fin (3 * k)`:
block `0` = `B_j`, block `1` = `Z_j`, block `2` = `G_j`. -/
def threeKEquiv (k : ℕ) : Fin 3 × Fin k ≃ Fin (3 * k) :=
  finProdFinEquiv

lemma sum_threeK {k : ℕ} (F : Fin (3 * k) → ℝ) :
    (∑ i : Fin (3 * k), F i) =
      (∑ j : Fin k, F (threeKEquiv k (0, j))) +
      (∑ j : Fin k, F (threeKEquiv k (1, j))) +
      (∑ j : Fin k, F (threeKEquiv k (2, j))) := by
  rw [← Equiv.sum_comp (threeKEquiv k), Fintype.sum_prod_type, Fin.sum_univ_three]

lemma sum_ite_ne_const {k : ℕ} (hk : 1 ≤ k) (r : Fin k) (c : ℝ) :
    (∑ j : Fin k, if j ≠ r then c else 0) = ((k : ℝ) - 1) * c := by
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin k))
    (fun j => if j ≠ r then c else 0) (Finset.mem_univ r)
  rw [← hsplit]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
  have hrest : (∑ j ∈ Finset.univ.erase r, if j ≠ r then c else 0) =
      ∑ _j ∈ Finset.univ.erase r, c := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : j ≠ r := (Finset.mem_erase.mp hj).1
    simp [hne]
  rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hk, Nat.cast_one]

/-- The `k + 1` rows of the unified `3k`-state basic infradistribution. -/
noncomputable def threeKRows (k : ℕ) (S b v : ℝ) : Fin (k + 1) → AMeasure (3 * k) :=
  Fin.cases
    { m := fun i =>
        match (threeKEquiv k).symm i with
        | (0, _) => (S - b) / (k : ℝ)
        | _ => 0
      b := b }
    (fun r : Fin k =>
      { m := fun i =>
          match (threeKEquiv k).symm i with
          | (1, j) => if j = r then 1 - v else 0
          | (2, j) => if j ≠ r then v / ((k : ℝ) - 1) else 0
          | _ => 0
        b := 0 })

lemma evalRow_threeK_zero {k : ℕ} (S b v : ℝ) (f : Fin (3 * k) → ℝ) :
    evalRow (threeKRows k S b v 0) f =
      ((S - b) / (k : ℝ)) * (∑ j : Fin k, f (threeKEquiv k (0, j))) + b := by
  unfold evalRow threeKRows
  simp only [Fin.cases_zero]
  rw [sum_threeK]
  simp only [Equiv.symm_apply_apply, zero_mul, Finset.sum_const_zero, add_zero, ← Finset.mul_sum]

lemma evalRow_threeK_succ {k : ℕ} (S b v : ℝ) (r : Fin k) (f : Fin (3 * k) → ℝ) :
    evalRow (threeKRows k S b v r.succ) f =
      (1 - v) * f (threeKEquiv k (1, r)) +
        (v / ((k : ℝ) - 1)) * (∑ j : Fin k, if j ≠ r then f (threeKEquiv k (2, j)) else 0) := by
  unfold evalRow threeKRows
  simp only [Fin.cases_succ, add_zero]
  rw [sum_threeK]
  simp only [Equiv.symm_apply_apply, zero_mul, Finset.sum_const_zero, zero_add]
  congr 1
  · simp [ite_mul]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring

lemma threeKRows_m_nonneg {k : ℕ} (hk : 2 ≤ k) {S b v : ℝ}
    (hbS : b ≤ S) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (idx : Fin (k + 1)) (i : Fin (3 * k)) :
    0 ≤ (threeKRows k S b v idx).m i := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  refine Fin.cases ?_ (fun r => ?_) idx
  · dsimp only [threeKRows, Fin.cases_zero]
    rcases (threeKEquiv k).symm i with ⟨blk, j⟩
    fin_cases blk
    · exact div_nonneg (by linarith) hk_pos.le
    · exact le_rfl
    · exact le_rfl
  · dsimp only [threeKRows, Fin.cases_succ]
    rcases (threeKEquiv k).symm i with ⟨blk, j⟩
    fin_cases blk
    · exact le_rfl
    · change 0 ≤ if j = r then 1 - v else 0
      split_ifs <;> linarith
    · change 0 ≤ if j ≠ r then v / ((k : ℝ) - 1) else 0
      split_ifs
      · exact div_nonneg hv0 hkm1_pos.le
      · exact le_rfl

lemma threeKRows_b_nonneg {k : ℕ} {S b v : ℝ} (hb0 : 0 ≤ b) (idx : Fin (k + 1)) :
    0 ≤ (threeKRows k S b v idx).b :=
  Fin.cases hb0 (fun _ => le_rfl) idx

lemma threeKRows_norm_zero {k : ℕ} (hk : 2 ≤ k) {S b v : ℝ} (hb0 : 0 ≤ b) :
    evalRows (threeKRows k S b v) (Nat.succ_pos k) (fun _ => 0) = 0 := by
  apply le_antisymm
  · exact (Finset.inf'_le _ (Finset.mem_univ (Fin.succ ⟨0, by omega⟩))).trans_eq (by
      rw [evalRow_threeK_succ]; simp)
  · refine Finset.le_inf' _ _ fun idx _ => ?_
    refine Fin.cases ?_ (fun r => ?_) idx
    · rw [evalRow_threeK_zero]; simp [hb0]
    · rw [evalRow_threeK_succ]; simp

lemma threeKRows_norm_one {k : ℕ} (hk : 2 ≤ k) {S b v : ℝ} (hS : 1 ≤ S) :
    evalRows (threeKRows k S b v) (Nat.succ_pos k) (fun _ => 1) = 1 := by
  have hk1 : 1 ≤ k := by omega
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  apply le_antisymm
  · exact (Finset.inf'_le _ (Finset.mem_univ (Fin.succ ⟨0, by omega⟩))).trans_eq (by
      rw [evalRow_threeK_succ, sum_ite_ne_const hk1]
      have hne : (k : ℝ) - 1 ≠ 0 := hkm1_pos.ne'
      field_simp; ring)
  · refine Finset.le_inf' _ _ fun idx _ => ?_
    refine Fin.cases ?_ (fun r => ?_) idx
    · rw [evalRow_threeK_zero]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have hne : (k : ℝ) ≠ 0 := hk_pos.ne'
      have heq : (S - b) / (k : ℝ) * (k : ℝ) + b = S := by field_simp; ring
      linarith
    · rw [evalRow_threeK_succ, sum_ite_ne_const hk1]
      have hne : (k : ℝ) - 1 ≠ 0 := hkm1_pos.ne'
      have heq : (1 - v) * 1 + v / ((k : ℝ) - 1) * (((k : ℝ) - 1) * 1) = 1 := by
        field_simp; ring
      linarith

/-- Construct the unified `3k`-state `BasicInfra (3 * k) (k + 1)`. -/
noncomputable def threeKInfra {k : ℕ} (hk : 2 ≤ k) {S b v : ℝ}
    (hS : 1 ≤ S) (hb0 : 0 ≤ b) (hbS : b ≤ S) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    BasicInfra (3 * k) (k + 1) where
  rows := threeKRows k S b v
  rows_pos := Nat.succ_pos k
  m_nonneg := threeKRows_m_nonneg hk hbS hv0 hv1
  b_nonneg := threeKRows_b_nonneg hb0
  norm_zero := threeKRows_norm_zero hk hb0
  norm_one := threeKRows_norm_one hk hS

lemma threeKInfra_upperScale {k : ℕ} (hk : 2 ≤ k) {S b v : ℝ}
    (hS : 1 ≤ S) (hb0 : 0 ≤ b) (hbS : b ≤ S) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    upperScale (threeKInfra hk hS hb0 hbS hv0 hv1) = S := by
  have hk1 : 1 ≤ k := by omega
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_ne : (k : ℝ) ≠ 0 := by linarith
  have hkm1_ne : (k : ℝ) - 1 ≠ 0 := by linarith
  have hsc0 : rowScale ((threeKInfra hk hS hb0 hbS hv0 hv1).rows 0) = S := by
    have h1 : rowScale ((threeKInfra hk hS hb0 hbS hv0 hv1).rows 0) =
        evalRow (threeKRows k S b v 0) (fun _ => 1) := by
      unfold rowScale evalRow threeKInfra; simp
    rw [h1, evalRow_threeK_zero]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp; ring
  have hsc_succ : ∀ r : Fin k, rowScale ((threeKInfra hk hS hb0 hbS hv0 hv1).rows r.succ) = 1 :=
    fun r => by
      have h1 : rowScale ((threeKInfra hk hS hb0 hbS hv0 hv1).rows r.succ) =
          evalRow (threeKRows k S b v r.succ) (fun _ => 1) := by
        unfold rowScale evalRow threeKInfra; simp
      rw [h1, evalRow_threeK_succ, sum_ite_ne_const hk1]
      field_simp; ring
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun idx _ => ?_
    refine Fin.cases (by rw [hsc0]) (fun r => by rw [hsc_succ r]; exact hS) idx
  · exact hsc0.symm.le.trans (rowScale_le_upperScale _ 0)

lemma threeKInfra_isCrisp {k : ℕ} (hk : 2 ≤ k) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    IsCrisp (threeKInfra hk (S := 1) (b := 0) le_rfl le_rfl zero_le_one hv0 hv1) := fun idx => by
  have hk1 : 1 ≤ k := by omega
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_ne : (k : ℝ) ≠ 0 := by linarith
  have hkm1_ne : (k : ℝ) - 1 ≠ 0 := by linarith
  refine Fin.cases ?_ (fun r => ?_) idx
  · refine ⟨rfl, ?_⟩
    have h1 := evalRow_threeK_zero (k := k) 1 0 v (fun _ => 1)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      sub_zero, add_zero] at h1
    have h2 : (1 : ℝ) / (k : ℝ) * (k : ℝ) = 1 := by field_simp
    unfold evalRow at h1
    have hb0 : (threeKRows k 1 0 v 0).b = 0 := rfl
    rw [hb0, add_zero, h2] at h1
    simpa [threeKInfra, rowMass] using h1
  · refine ⟨rfl, ?_⟩
    have h1 := evalRow_threeK_succ (k := k) 1 0 v r (fun _ => 1)
    rw [sum_ite_ne_const hk1] at h1
    have h2 : (1 - v) * 1 + v / ((k : ℝ) - 1) * (((k : ℝ) - 1) * 1) = 1 := by field_simp; ring
    unfold evalRow at h1
    have hb0 : (threeKRows k 1 0 v r.succ).b = 0 := rfl
    rw [hb0, add_zero, h2] at h1
    simpa [threeKInfra, rowMass] using h1

lemma threeKDP_util_bounds (k : ℕ) (xB yZ : ℝ)
    (hxB : 0 ≤ xB ∧ xB ≤ 1) (hyZ : 0 ≤ yZ ∧ yZ ≤ 1)
    (a : Fin 2) (i : Fin (3 * k)) :
    0 ≤ (![fun i => match (threeKEquiv k).symm i with | (0, _) => xB | _ => 1,
           fun i => match (threeKEquiv k).symm i with | (1, _) => yZ | _ => 1] a i) ∧
    (![fun i => match (threeKEquiv k).symm i with | (0, _) => xB | _ => 1,
       fun i => match (threeKEquiv k).symm i with | (1, _) => yZ | _ => 1] a i) ≤ 1 := by
  fin_cases a
  · dsimp; rcases (threeKEquiv k).symm i with ⟨blk, j⟩
    fin_cases blk
    · exact hxB
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨zero_le_one, le_rfl⟩
  · dsimp; rcases (threeKEquiv k).symm i with ⟨blk, j⟩
    fin_cases blk
    · exact ⟨zero_le_one, le_rfl⟩
    · exact hyZ
    · exact ⟨zero_le_one, le_rfl⟩

/-- Two-act `k`-cell decision problem on `Fin (3 * k)`:
act `0` (`x`) pays `xB` on `B_j` and `1` on `Z_j, G_j`;
act `1` (`y`) pays `yZ` on `Z_j` and `1` on `B_j, G_j`. -/
def threeKDP (k : ℕ) (xB yZ : ℝ) (hxB : 0 ≤ xB ∧ xB ≤ 1) (hyZ : 0 ≤ yZ ∧ yZ ≤ 1) :
    DecisionProblem (3 * k) k 2 where
  cell := fun i => (threeKEquiv k).symm i |>.2
  acts_pos := Nat.zero_lt_two
  util := ![
    fun i => match (threeKEquiv k).symm i with | (0, _) => xB | _ => 1,
    fun i => match (threeKEquiv k).symm i with | (1, _) => yZ | _ => 1]
  util_bounds := threeKDP_util_bounds k xB yZ hxB hyZ

lemma threeK_eval_x {k : ℕ} (hk : 2 ≤ k) {S b v xB yZ : ℝ}
    (hS : 1 ≤ S) (hb0 : 0 ≤ b) (hbS : b ≤ S) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hxB : 0 ≤ xB ∧ xB ≤ 1) (hyZ : 0 ≤ yZ ∧ yZ ≤ 1)
    (hle1 : (S - b) * xB + b ≤ 1) :
    eval (threeKInfra hk hS hb0 hbS hv0 hv1) ((threeKDP k xB yZ hxB hyZ).util 0) =
      (S - b) * xB + b := by
  have hk1 : 1 ≤ k := by omega
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_ne : (k : ℝ) ≠ 0 := by linarith
  have hkm1_ne : (k : ℝ) - 1 ≠ 0 := by linarith
  have hr0 : evalRow (threeKRows k S b v 0) ((threeKDP k xB yZ hxB hyZ).util 0) =
      (S - b) * xB + b := by
    rw [evalRow_threeK_zero]
    simp only [threeKDP, Matrix.cons_val_zero, Equiv.symm_apply_apply,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hrs : ∀ r : Fin k,
      evalRow (threeKRows k S b v r.succ) ((threeKDP k xB yZ hxB hyZ).util 0) = 1 := fun r => by
    rw [evalRow_threeK_succ]
    simp only [threeKDP, Matrix.cons_val_zero, Equiv.symm_apply_apply, sum_ite_ne_const hk1]
    field_simp; ring
  apply le_antisymm
  · exact (eval_le_row _ _ 0).trans_eq hr0
  · refine le_eval _ _ fun idx => ?_
    refine Fin.cases (hr0.ge) (fun r => ?_) idx
    change _ ≤ evalRow (threeKRows k S b v r.succ) _
    rw [hrs r]; exact hle1

lemma threeK_eval_y_zero {k : ℕ} (hk : 2 ≤ k) {S b v xB : ℝ}
    (hS : 1 ≤ S) (hb0 : 0 ≤ b) (hbS : b ≤ S) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hxB : 0 ≤ xB ∧ xB ≤ 1) :
    eval (threeKInfra hk hS hb0 hbS hv0 hv1)
      ((threeKDP k xB 0 hxB ⟨le_rfl, zero_le_one⟩).util 1) = v := by
  have hk1 : 1 ≤ k := by omega
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_ne : (k : ℝ) ≠ 0 := by linarith
  have hkm1_ne : (k : ℝ) - 1 ≠ 0 := by linarith
  have hr0 : evalRow (threeKRows k S b v 0)
      ((threeKDP k xB 0 hxB ⟨le_rfl, zero_le_one⟩).util 1) = S := by
    rw [evalRow_threeK_zero]
    simp only [threeKDP, Matrix.cons_val_one, Matrix.cons_val_fin_one, Equiv.symm_apply_apply,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp; ring
  have hrs : ∀ r : Fin k, evalRow (threeKRows k S b v r.succ)
      ((threeKDP k xB 0 hxB ⟨le_rfl, zero_le_one⟩).util 1) = v := fun r => by
    rw [evalRow_threeK_succ]
    simp only [threeKDP, Matrix.cons_val_one, Matrix.cons_val_fin_one, Equiv.symm_apply_apply,
      mul_zero, zero_add, sum_ite_ne_const hk1]
    field_simp
  apply le_antisymm
  · exact (eval_le_row _ _ (Fin.succ ⟨0, by omega⟩)).trans_eq (hrs ⟨0, by omega⟩)
  · refine le_eval _ _ fun idx => ?_
    refine Fin.cases ?_ (fun r => (hrs r).ge) idx
    change _ ≤ evalRow (threeKRows k S b v 0) _
    rw [hr0]; linarith

lemma threeK_glue_x_row0 {k : ℕ} (hk : 2 ≤ k) (S b v xB yZ α : ℝ)
    (hxB : 0 ≤ xB ∧ xB ≤ 1) (hyZ : 0 ≤ yZ ∧ yZ ≤ 1) (j : Fin k) :
    evalRow (threeKRows k S b v 0)
      (glue ((threeKDP k xB yZ hxB hyZ).event j)
        ((threeKDP k xB yZ hxB hyZ).util 0) (fun _ => α)) =
      ((S - b) / (k : ℝ)) * (xB + ((k : ℝ) - 1) * α) + b := by
  have hk1 : 1 ≤ k := by omega
  rw [evalRow_threeK_zero]
  congr 2
  have hsum : (∑ i : Fin k,
      glue ((threeKDP k xB yZ hxB hyZ).event j)
        ((threeKDP k xB yZ hxB hyZ).util 0) (fun _ => α) (threeKEquiv k (0, i))) =
      ∑ i : Fin k, if j = i then xB else α := by
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold glue DecisionProblem.event threeKDP
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply,
      Matrix.cons_val_zero]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  rw [hsum, sum_ite_eq_add_const hk1 j xB α]

lemma threeK_glue_x_succ_ge {k : ℕ} (hk : 2 ≤ k) {S b v xB yZ α : ℝ}
    (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hα1 : α ≤ 1)
    (hxB : 0 ≤ xB ∧ xB ≤ 1) (hyZ : 0 ≤ yZ ∧ yZ ≤ 1) (j r : Fin k) :
    α ≤ evalRow (threeKRows k S b v r.succ)
      (glue ((threeKDP k xB yZ hxB hyZ).event j)
        ((threeKDP k xB yZ hxB hyZ).util 0) (fun _ => α)) := by
  have hk1 : 1 ≤ k := by omega
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hkm1_ne : (k : ℝ) - 1 ≠ 0 := hkm1_pos.ne'
  rw [evalRow_threeK_succ]
  have h1 : α ≤ glue ((threeKDP k xB yZ hxB hyZ).event j)
      ((threeKDP k xB yZ hxB hyZ).util 0) (fun _ => α) (threeKEquiv k (1, r)) := by
    unfold glue DecisionProblem.event threeKDP
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply,
      Matrix.cons_val_zero]
    split_ifs <;> linarith
  have h2 : (∑ i : Fin k, if i ≠ r then α else 0) ≤
      ∑ i : Fin k, if i ≠ r then
        glue ((threeKDP k xB yZ hxB hyZ).event j)
          ((threeKDP k xB yZ hxB hyZ).util 0) (fun _ => α) (threeKEquiv k (2, i)) else 0 := by
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with hir
    · unfold glue DecisionProblem.event threeKDP
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply,
        Matrix.cons_val_zero]
      split_ifs <;> linarith
    · exact le_rfl
  rw [sum_ite_ne_const hk1] at h2
  have hterm1 : (1 - v) * α ≤ (1 - v) *
      glue ((threeKDP k xB yZ hxB hyZ).event j)
        ((threeKDP k xB yZ hxB hyZ).util 0) (fun _ => α) (threeKEquiv k (1, r)) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have hterm2 : (v / ((k : ℝ) - 1)) * (((k : ℝ) - 1) * α) ≤
      (v / ((k : ℝ) - 1)) * (∑ i : Fin k, if i ≠ r then
        glue ((threeKDP k xB yZ hxB hyZ).event j)
          ((threeKDP k xB yZ hxB hyZ).util 0) (fun _ => α) (threeKEquiv k (2, i)) else 0) :=
    mul_le_mul_of_nonneg_left h2 (div_nonneg hv0 hkm1_pos.le)
  have hident : (1 - v) * α + (v / ((k : ℝ) - 1)) * (((k : ℝ) - 1) * α) = α := by
    field_simp; ring
  linarith

lemma threeK_glue_y_zero_rowj {k : ℕ} (hk : 2 ≤ k) (S b v xB α : ℝ)
    (hxB : 0 ≤ xB ∧ xB ≤ 1) (j : Fin k) :
    evalRow (threeKRows k S b v j.succ)
      (glue ((threeKDP k xB 0 hxB ⟨le_rfl, zero_le_one⟩).event j)
        ((threeKDP k xB 0 hxB ⟨le_rfl, zero_le_one⟩).util 1) (fun _ => α)) = α * v := by
  have hk1 : 1 ≤ k := by omega
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkm1_ne : (k : ℝ) - 1 ≠ 0 := by linarith
  rw [evalRow_threeK_succ]
  have hz : glue ((threeKDP k xB 0 hxB ⟨le_rfl, zero_le_one⟩).event j)
      ((threeKDP k xB 0 hxB ⟨le_rfl, zero_le_one⟩).util 1) (fun _ => α)
      (threeKEquiv k (1, j)) = 0 := by
    unfold glue DecisionProblem.event threeKDP
    simp
  have hg : (∑ i : Fin k, if i ≠ j then
      glue ((threeKDP k xB 0 hxB ⟨le_rfl, zero_le_one⟩).event j)
        ((threeKDP k xB 0 hxB ⟨le_rfl, zero_le_one⟩).util 1) (fun _ => α)
        (threeKEquiv k (2, i)) else 0) = ((k : ℝ) - 1) * α := by
    have hpt : (∑ i : Fin k, if i ≠ j then
        glue ((threeKDP k xB 0 hxB ⟨le_rfl, zero_le_one⟩).event j)
          ((threeKDP k xB 0 hxB ⟨le_rfl, zero_le_one⟩).util 1) (fun _ => α)
          (threeKEquiv k (2, i)) else 0) =
        ∑ i : Fin k, if i ≠ j then α else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with hij
      · unfold glue DecisionProblem.event threeKDP
        simp [hij]
      · rfl
    rw [hpt, sum_ite_ne_const hk1]
  rw [hz, hg]
  field_simp; ring

/-- Helper for `α = 0` strict-preference witness (crisp, hence also unit-scale and scale-`L`). -/
lemma alpha_zero_crisp_sharp {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n r m : ℕ) (h : BasicInfra n r) (dp : DecisionProblem n k m)
      (hD : ∀ j, 0 < updateWidth h (dp.event j) (fun _ => 0))
      (π : Fin k → Fin m),
      IsCrisp h ∧
      StrictCondPref h dp 0 hD π ∧
      1 - ε ≤ V_blind h dp - V_alpha h dp π := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  set δ := min (ε / 2) (1 / 4)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_le_eps : δ ≤ ε / 2 := min_le_left _ _
  have hδ_le_q : δ ≤ 1 / 4 := min_le_right _ _
  let h := threeKInfra hk (S := 1) (b := 0) (v := 1 - δ) le_rfl le_rfl zero_le_one
    (by linarith) (by linarith)
  have hcrisp : IsCrisp h := threeKInfra_isCrisp hk (by linarith) (by linarith)
  let dp := threeKDP k δ 0 ⟨hδ_pos.le, by linarith⟩ ⟨le_rfl, zero_le_one⟩
  have hstrict : ∀ j : Fin k,
      eval h (glue (dp.event j) (dp.util 1) (fun _ => 0)) <
        eval h (glue (dp.event j) (dp.util 0) (fun _ => 0)) := fun j => by
    have hy : eval h (glue (dp.event j) (dp.util 1) (fun _ => 0)) ≤ 0 := by
      have h1 := eval_le_row h (glue (dp.event j) (dp.util 1) (fun _ => 0)) j.succ
      have h2 := threeK_glue_y_zero_rowj hk 1 0 (1 - δ) δ 0 ⟨hδ_pos.le, by linarith⟩ j
      simpa [h, dp] using h1.trans_eq h2
    have hx_pos : 0 < eval h (glue (dp.event j) (dp.util 0) (fun _ => 0)) := by
      have hmin_pos : 0 < min (δ / (k : ℝ)) (min δ ((1 - δ) / ((k : ℝ) - 1))) :=
        lt_min (div_pos hδ_pos hk_pos) (lt_min hδ_pos (div_pos (by linarith) hkm1_pos))
      refine lt_of_lt_of_le hmin_pos (le_eval h _ fun idx => ?_)
      refine Fin.cases ?_ (fun r => ?_) idx
      · have h0 := threeK_glue_x_row0 hk 1 0 (1 - δ) δ 0 0
          ⟨hδ_pos.le, by linarith⟩ ⟨le_rfl, zero_le_one⟩ j
        change _ ≤ evalRow (threeKRows k 1 0 (1 - δ) 0) _
        rw [h0]
        have heq : (1 - 0) / (k : ℝ) * (δ + ((k : ℝ) - 1) * 0) + 0 = δ / (k : ℝ) := by ring
        rw [heq]
        exact min_le_left _ _
      · change _ ≤ evalRow (threeKRows k 1 0 (1 - δ) r.succ) _
        rw [evalRow_threeK_succ]
        by_cases hrj : r = j
        · subst hrj
          have h1 : glue (dp.event r) (dp.util 0) (fun _ => 0) (threeKEquiv k (1, r)) = 1 := by
            unfold glue DecisionProblem.event dp threeKDP; simp
          have hsum_nn : 0 ≤ ∑ i : Fin k, if i ≠ r then
              glue (dp.event r) (dp.util 0) (fun _ => 0) (threeKEquiv k (2, i)) else 0 :=
            Finset.sum_nonneg fun i _ => by
              split_ifs
              · unfold glue DecisionProblem.event dp threeKDP; split_ifs <;> norm_num
              · exact le_rfl
          rw [h1]
          have hterm2_nn : 0 ≤ (1 - δ) / ((k : ℝ) - 1) * (∑ i : Fin k, if i ≠ r then
              glue (dp.event r) (dp.util 0) (fun _ => 0) (threeKEquiv k (2, i)) else 0) :=
            mul_nonneg (div_nonneg (by linarith) hkm1_pos.le) hsum_nn
          have hle : min (δ / (k : ℝ)) (min δ ((1 - δ) / ((k : ℝ) - 1))) ≤ δ :=
            (min_le_right _ _).trans (min_le_left _ _)
          linarith
        · have h1_nn : 0 ≤ (1 - (1 - δ)) *
              glue (dp.event j) (dp.util 0) (fun _ => 0) (threeKEquiv k (1, r)) := by
            unfold glue DecisionProblem.event dp threeKDP
            simp [hrj]
          have hsum_ge : (1 : ℝ) ≤ ∑ i : Fin k, if i ≠ r then
              glue (dp.event j) (dp.util 0) (fun _ => 0) (threeKEquiv k (2, i)) else 0 := by
            have hj_mem : j ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ j
            have hj_val : (if j ≠ r then
                glue (dp.event j) (dp.util 0) (fun _ => 0) (threeKEquiv k (2, j)) else 0) = 1 := by
              unfold glue DecisionProblem.event dp threeKDP
              simp [Ne.symm hrj]
            rw [← hj_val]
            refine Finset.single_le_sum
              (f := fun i : Fin k => if i ≠ r then
                glue (dp.event j) (dp.util 0) (fun _ => 0) (threeKEquiv k (2, i)) else 0)
              (fun i _ => ?_) hj_mem
            split_ifs
            · unfold glue DecisionProblem.event dp threeKDP; split_ifs <;> norm_num
            · exact le_rfl
          have hterm2 : (1 - δ) / ((k : ℝ) - 1) ≤ (1 - δ) / ((k : ℝ) - 1) *
              (∑ i : Fin k, if i ≠ r then
                glue (dp.event j) (dp.util 0) (fun _ => 0) (threeKEquiv k (2, i)) else 0) := by
            simpa [mul_one] using mul_le_mul_of_nonneg_left hsum_ge (div_nonneg (by linarith) hkm1_pos.le)
          have hle : min (δ / (k : ℝ)) (min δ ((1 - δ) / ((k : ℝ) - 1))) ≤
              (1 - δ) / ((k : ℝ) - 1) :=
            (min_le_right _ _).trans (min_le_right _ _)
          linarith
    linarith
  obtain ⟨hD, hpref⟩ := strict_glue_to_twoAct_pref h dp hstrict
  have hx_val : V_alpha h dp (fun _ => 0) = δ := by
    have hp : dp.policyPayoff (fun _ => 0) = dp.util 0 := rfl
    unfold V_alpha; rw [hp]
    have h1 := threeK_eval_x hk (S := 1) (b := 0) (v := 1 - δ) (xB := δ) (yZ := 0)
      le_rfl le_rfl zero_le_one (by linarith) (by linarith)
      ⟨hδ_pos.le, by linarith⟩ ⟨le_rfl, zero_le_one⟩ (by linarith)
    simpa [h, dp] using h1
  have hy_val : 1 - δ ≤ V_blind h dp := by
    have h1 := threeK_eval_y_zero hk (S := 1) (b := 0) (v := 1 - δ) (xB := δ)
      le_rfl le_rfl zero_le_one (by linarith) (by linarith) ⟨hδ_pos.le, by linarith⟩
    have hle : eval h (dp.util 1) ≤ V_blind h dp :=
      Finset.le_sup' (fun a : Fin 2 => eval h (dp.util a)) (Finset.mem_univ (1 : Fin 2))
    linarith
  exact ⟨3 * k, k + 1, 2, h, dp, hD, fun _ => 0, hcrisp, hpref, by linarith⟩

/-- Part 1.1 Sharpness: for every `k ≥ 2`, `α ∈ [0, 1]`, and `ε > 0`, there is a crisp strict-preference
witness among listed acts achieving `V_blind - V_α ≥ max (1 - α) (1 - 1 / k) - ε`. -/
theorem crisp_dynamic_inconsistency_sharp {k : ℕ} (hk : 2 ≤ k)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n r m : ℕ) (h : BasicInfra n r) (dp : DecisionProblem n k m)
      (hD : ∀ j, 0 < updateWidth h (dp.event j) (fun _ => α))
      (π : Fin k → Fin m),
      IsCrisp h ∧
      StrictCondPref h dp α hD π ∧
      max (1 - α) (1 - 1 / (k : ℝ)) - ε ≤ V_blind h dp - V_alpha h dp π := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  rcases hα0.eq_or_lt with rfl | hα_pos
  · obtain ⟨n, r, m, h, dp, hD, π, hcrisp, hpref, hgap⟩ := alpha_zero_crisp_sharp hk hε
    have hmax : max (1 - (0 : ℝ)) (1 - 1 / (k : ℝ)) = 1 := by
      have hpos : (0 : ℝ) < 1 / (k : ℝ) := by positivity
      rw [sub_zero, max_eq_left (by linarith)]
    exact ⟨n, r, m, h, dp, hD, π, hcrisp, hpref, by linarith⟩
  · by_cases hbranch : 1 - 1 / (k : ℝ) ≤ 1 - α
    · -- Low-α branch: max = 1 - α
      set δ := min ε (1 / 2)
      have hδ_pos : 0 < δ := lt_min hε (by norm_num)
      have hδ_le_eps : δ ≤ ε := min_le_left _ _
      have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
      let h := threeKInfra hk (S := 1) (b := 0) (v := 1 - δ) le_rfl le_rfl zero_le_one
        (by linarith) (by linarith)
      have hcrisp : IsCrisp h := threeKInfra_isCrisp hk (by linarith) (by linarith)
      let dp := threeKDP k α 0 ⟨hα_pos.le, hα1⟩ ⟨le_rfl, zero_le_one⟩
      have hstrict : ∀ j : Fin k,
          eval h (glue (dp.event j) (dp.util 1) (fun _ => α)) <
            eval h (glue (dp.event j) (dp.util 0) (fun _ => α)) := fun j => by
        have hy : eval h (glue (dp.event j) (dp.util 1) (fun _ => α)) ≤ α * (1 - δ) := by
          have h1 := eval_le_row h (glue (dp.event j) (dp.util 1) (fun _ => α)) j.succ
          have h2 := threeK_glue_y_zero_rowj hk 1 0 (1 - δ) α α ⟨hα_pos.le, hα1⟩ j
          simpa [h, dp] using h1.trans_eq h2
        have hx : α ≤ eval h (glue (dp.event j) (dp.util 0) (fun _ => α)) := by
          refine le_eval h _ fun idx => ?_
          refine Fin.cases ?_ (fun r => ?_) idx
          · have h0 := threeK_glue_x_row0 hk 1 0 (1 - δ) α 0 α
              ⟨hα_pos.le, hα1⟩ ⟨le_rfl, zero_le_one⟩ j
            change _ ≤ evalRow (threeKRows k 1 0 (1 - δ) 0) _
            rw [h0]
            have heq : (1 - 0) / (k : ℝ) * (α + ((k : ℝ) - 1) * α) + 0 = α := by
              field_simp; ring
            linarith
          · exact threeK_glue_x_succ_ge hk (S := 1) (b := 0) (by linarith) (by linarith) hα1
              ⟨hα_pos.le, hα1⟩ ⟨le_rfl, zero_le_one⟩ j r
        nlinarith
      obtain ⟨hD, hpref⟩ := strict_glue_to_twoAct_pref h dp hstrict
      have hx_val : V_alpha h dp (fun _ => 0) = α := by
        unfold V_alpha
        have hp : dp.policyPayoff (fun _ => 0) = dp.util 0 := rfl
        rw [hp]
        have h1 := threeK_eval_x hk (S := 1) (b := 0) (v := 1 - δ) (xB := α) (yZ := 0)
          le_rfl le_rfl zero_le_one (by linarith) (by linarith)
          ⟨hα_pos.le, hα1⟩ ⟨le_rfl, zero_le_one⟩ (by linarith)
        simpa [h, dp] using h1
      have hy_val : 1 - δ ≤ V_blind h dp := by
        have h1 := threeK_eval_y_zero hk (S := 1) (b := 0) (v := 1 - δ) (xB := α)
          le_rfl le_rfl zero_le_one (by linarith) (by linarith) ⟨hα_pos.le, hα1⟩
        have hle : eval h (dp.util 1) ≤ V_blind h dp :=
          Finset.le_sup' (fun a : Fin 2 => eval h (dp.util a)) (Finset.mem_univ (1 : Fin 2))
        linarith
      rw [max_eq_left hbranch]
      exact ⟨3 * k, k + 1, 2, h, dp, hD, fun _ => 0, hcrisp, hpref, by linarith⟩
    · -- High-α branch: max = 1 - 1 / k
      push Not at hbranch
      set v0 := 1 - 1 / (k : ℝ)
      have hv0_ge : 1 / 2 ≤ v0 := by
        have : 1 / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk2
        linarith
      have hv0_lt1 : v0 < 1 := by
        have : (0 : ℝ) < 1 / (k : ℝ) := by positivity
        linarith
      set δ := min ε (1 / 4)
      have hδ_pos : 0 < δ := lt_min hε (by norm_num)
      have hδ_le_eps : δ ≤ ε := min_le_left _ _
      have hδ_le_q : δ ≤ 1 / 4 := min_le_right _ _
      set v := v0 - δ
      let h := threeKInfra hk (S := 1) (b := 0) (v := v) le_rfl le_rfl zero_le_one
        (by linarith) (by linarith)
      have hcrisp : IsCrisp h := threeKInfra_isCrisp hk (by linarith) (by linarith)
      let dp := threeKDP k 0 0 ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩
      have hstrict : ∀ j : Fin k,
          eval h (glue (dp.event j) (dp.util 1) (fun _ => α)) <
            eval h (glue (dp.event j) (dp.util 0) (fun _ => α)) := fun j => by
        have hy : eval h (glue (dp.event j) (dp.util 1) (fun _ => α)) ≤ α * v := by
          have h1 := eval_le_row h (glue (dp.event j) (dp.util 1) (fun _ => α)) j.succ
          have h2 := threeK_glue_y_zero_rowj hk 1 0 v 0 α ⟨le_rfl, zero_le_one⟩ j
          simpa [h, dp] using h1.trans_eq h2
        have hx : α * v0 ≤ eval h (glue (dp.event j) (dp.util 0) (fun _ => α)) := by
          refine le_eval h _ fun idx => ?_
          refine Fin.cases ?_ (fun r => ?_) idx
          · have h0 := threeK_glue_x_row0 hk 1 0 v 0 0 α
              ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩ j
            change _ ≤ evalRow (threeKRows k 1 0 v 0) _
            rw [h0]
            have heq : (1 - 0) / (k : ℝ) * (0 + ((k : ℝ) - 1) * α) + 0 = α * v0 := by
              dsimp [v0]; field_simp; ring
            linarith
          · have hr := threeK_glue_x_succ_ge hk (S := 1) (b := 0) (v := v) (xB := 0) (yZ := 0)
              (by linarith) (by linarith) hα1 ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩ j r
            have hle : α * v0 ≤ α := by nlinarith
            exact hle.trans hr
        nlinarith
      obtain ⟨hD, hpref⟩ := strict_glue_to_twoAct_pref h dp hstrict
      have hx_val : V_alpha h dp (fun _ => 0) = 0 := by
        unfold V_alpha
        have hp : dp.policyPayoff (fun _ => 0) = dp.util 0 := rfl
        rw [hp]
        have h1 := threeK_eval_x hk (S := 1) (b := 0) (v := v) (xB := 0) (yZ := 0)
          le_rfl le_rfl zero_le_one (by linarith) (by linarith)
          ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩ (by norm_num)
        simpa [h, dp] using h1
      have hy_val : v ≤ V_blind h dp := by
        have h1 := threeK_eval_y_zero hk (S := 1) (b := 0) (v := v) (xB := 0)
          le_rfl le_rfl zero_le_one (by linarith) (by linarith) ⟨le_rfl, zero_le_one⟩
        have hle : eval h (dp.util 1) ≤ V_blind h dp :=
          Finset.le_sup' (fun a : Fin 2 => eval h (dp.util a)) (Finset.mem_univ (1 : Fin 2))
        linarith
      rw [max_eq_right hbranch.le]
      exact ⟨3 * k, k + 1, 2, h, dp, hD, fun _ => 0, hcrisp, hpref, by linarith⟩

/-- Part 2 Sharpness: unified scale-`L` strict-preference witness among listed acts achieving within `ε` of
`min 1 (max ((k * (1 - α) + α * (k - 1) * (L - 1)) / (k - (k - 1) * α)) (((k - 1) / k) * L))`. -/
theorem unified_scaleL_sharp {k : ℕ} (hk : 2 ≤ k)
    {α L : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hL : 1 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n r m : ℕ) (h : BasicInfra n r) (dp : DecisionProblem n k m)
      (hD : ∀ j, 0 < updateWidth h (dp.event j) (fun _ => α))
      (π : Fin k → Fin m),
      upperScale h ≤ L ∧
      StrictCondPref h dp α hD π ∧
      min 1 (max (((k : ℝ) * (1 - α) + α * ((k : ℝ) - 1) * (L - 1)) /
          ((k : ℝ) - ((k : ℝ) - 1) * α))
        ((((k : ℝ) - 1) / (k : ℝ)) * L)) - ε ≤ V_blind h dp - V_alpha h dp π := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hkm1_ne : (k : ℝ) - 1 ≠ 0 := hkm1_pos.ne'
  rcases hα0.eq_or_lt with rfl | hα_pos
  · obtain ⟨n, r, m, h, dp, hD, π, hcrisp, hpref, hgap⟩ := alpha_zero_crisp_sharp hk hε
    have hsc : upperScale h ≤ L :=
      ((isUnitScale_iff_upperScale_le_one h).mp (isCrisp_imp_isUnitScale hcrisp)).trans hL
    have hmin_le : min 1 (max (((k : ℝ) * (1 - (0 : ℝ)) + (0 : ℝ) * ((k : ℝ) - 1) * (L - 1)) /
        ((k : ℝ) - ((k : ℝ) - 1) * (0 : ℝ))) ((((k : ℝ) - 1) / (k : ℝ)) * L)) ≤ 1 :=
      min_le_left _ _
    exact ⟨n, r, m, h, dp, hD, π, hsc, hpref, by linarith⟩
  · by_cases hLcrit : (k : ℝ) / ((k : ℝ) - 1) ≤ L
    · -- Collapse regime: bound = 1, S = k / (k - 1) ≤ L
      set S := (k : ℝ) / ((k : ℝ) - 1)
      have hS1 : 1 ≤ S := by rw [le_div_iff₀ hkm1_pos]; linarith
      set δ := min ε (1 / 2)
      have hδ_pos : 0 < δ := lt_min hε (by norm_num)
      have hδ_le_eps : δ ≤ ε := min_le_left _ _
      have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
      set v := 1 - δ
      let h := threeKInfra hk (S := S) (b := 0) (v := v) hS1 le_rfl (by linarith)
        (by linarith) (by linarith)
      have hsc : upperScale h ≤ L := by
        rw [threeKInfra_upperScale]; exact hLcrit
      let dp := threeKDP k 0 0 ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩
      have hstrict : ∀ j : Fin k,
          eval h (glue (dp.event j) (dp.util 1) (fun _ => α)) <
            eval h (glue (dp.event j) (dp.util 0) (fun _ => α)) := fun j => by
        have hy : eval h (glue (dp.event j) (dp.util 1) (fun _ => α)) ≤ α * v := by
          have h1 := eval_le_row h (glue (dp.event j) (dp.util 1) (fun _ => α)) j.succ
          have h2 := threeK_glue_y_zero_rowj hk S 0 v 0 α ⟨le_rfl, zero_le_one⟩ j
          simpa [h, dp] using h1.trans_eq h2
        have hx : α ≤ eval h (glue (dp.event j) (dp.util 0) (fun _ => α)) := by
          refine le_eval h _ fun idx => ?_
          refine Fin.cases ?_ (fun r => ?_) idx
          · have h0 := threeK_glue_x_row0 hk S 0 v 0 0 α
              ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩ j
            change _ ≤ evalRow (threeKRows k S 0 v 0) _
            rw [h0]
            have heq : (S - 0) / (k : ℝ) * (0 + ((k : ℝ) - 1) * α) + 0 = α := by
              rw [show S = (k : ℝ) / ((k : ℝ) - 1) from rfl]
              field_simp [hk_ne, hkm1_ne]
              ring
            linarith
          · exact threeK_glue_x_succ_ge hk (S := S) (b := 0) (by linarith) (by linarith) hα1
              ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩ j r
        nlinarith
      obtain ⟨hD, hpref⟩ := strict_glue_to_twoAct_pref h dp hstrict
      have hx_val : V_alpha h dp (fun _ => 0) = 0 := by
        unfold V_alpha
        have hp : dp.policyPayoff (fun _ => 0) = dp.util 0 := rfl
        rw [hp]
        have h1 := threeK_eval_x hk (S := S) (b := 0) (v := v) (xB := 0) (yZ := 0)
          hS1 le_rfl (by linarith) (by linarith) (by linarith)
          ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩ (by norm_num)
        simpa [h, dp] using h1
      have hy_val : v ≤ V_blind h dp := by
        have h1 := threeK_eval_y_zero hk (S := S) (b := 0) (v := v) (xB := 0)
          hS1 le_rfl (by linarith) (by linarith) (by linarith) ⟨le_rfl, zero_le_one⟩
        have hle : eval h (dp.util 1) ≤ V_blind h dp :=
          Finset.le_sup' (fun a : Fin 2 => eval h (dp.util a)) (Finset.mem_univ (1 : Fin 2))
        linarith
      have hmin_le : min 1 (max (((k : ℝ) * (1 - α) + α * ((k : ℝ) - 1) * (L - 1)) /
          ((k : ℝ) - ((k : ℝ) - 1) * α)) ((((k : ℝ) - 1) / (k : ℝ)) * L)) ≤ 1 :=
        min_le_left _ _
      exact ⟨3 * k, k + 1, 2, h, dp, hD, fun _ => 0, hsc, hpref, by linarith⟩
    · -- Sub-critical regime: L < k / (k - 1), S = L
      push Not at hLcrit
      have hd_pos : 0 < (k : ℝ) - ((k : ℝ) - 1) * α := by nlinarith
      have hd_ne : (k : ℝ) - ((k : ℝ) - 1) * α ≠ 0 := hd_pos.ne'
      have hfactor : 0 < (k : ℝ) - ((k : ℝ) - 1) * L := by
        have := (lt_div_iff₀ hkm1_pos).mp hLcrit
        linarith
      by_cases hα_branch : α ≤ (k : ℝ) / (2 * (k : ℝ) - 1)
      · -- Low-α branch: H = H1 = ((k*(1-α) + α*(k-1)*(L-1)) / d)
        set H1 := ((k : ℝ) * (1 - α) + α * ((k : ℝ) - 1) * (L - 1)) /
          ((k : ℝ) - ((k : ℝ) - 1) * α)
        set w := α * ((k : ℝ) - ((k : ℝ) - 1) * L) / ((k : ℝ) - ((k : ℝ) - 1) * α)
        have hw_pos : 0 < w := div_pos (mul_pos hα_pos hfactor) hd_pos
        have hw_eq : 1 - w = H1 := by
          rw [show w = α * ((k : ℝ) - ((k : ℝ) - 1) * L) / ((k : ℝ) - ((k : ℝ) - 1) * α) from rfl,
              show H1 = ((k : ℝ) * (1 - α) + α * ((k : ℝ) - 1) * (L - 1)) /
                ((k : ℝ) - ((k : ℝ) - 1) * α) from rfl,
              sub_eq_iff_eq_add, ← add_div, eq_div_iff hd_ne]
          ring
        have hw_le1 : w ≤ 1 := by
          have hH1_nn : 0 ≤ H1 := div_nonneg (by nlinarith) hd_pos.le
          linarith
        have hbranch_le : (((k : ℝ) - 1) / (k : ℝ)) * L ≤ H1 :=
          (scaleL_crossing_iff hk hα_pos.le hα1 hLcrit).mpr hα_branch
        set δ := min ε (1 / 2)
        have hδ_pos : 0 < δ := lt_min hε (by norm_num)
        have hδ_le_eps : δ ≤ ε := min_le_left _ _
        have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
        set v := 1 - δ
        let h := threeKInfra hk (S := L) (b := w) (v := v) hL hw_pos.le (hw_le1.trans hL)
          (by linarith) (by linarith)
        have hsc : upperScale h ≤ L := by rw [threeKInfra_upperScale]
        let dp := threeKDP k 0 0 ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩
        have hstrict : ∀ j : Fin k,
            eval h (glue (dp.event j) (dp.util 1) (fun _ => α)) <
              eval h (glue (dp.event j) (dp.util 0) (fun _ => α)) := fun j => by
          have hy : eval h (glue (dp.event j) (dp.util 1) (fun _ => α)) ≤ α * v := by
            have h1 := eval_le_row h (glue (dp.event j) (dp.util 1) (fun _ => α)) j.succ
            have h2 := threeK_glue_y_zero_rowj hk L w v 0 α ⟨le_rfl, zero_le_one⟩ j
            simpa [h, dp] using h1.trans_eq h2
          have hx : α ≤ eval h (glue (dp.event j) (dp.util 0) (fun _ => α)) := by
            refine le_eval h _ fun idx => ?_
            refine Fin.cases ?_ (fun r => ?_) idx
            · have h0 := threeK_glue_x_row0 hk L w v 0 0 α
                ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩ j
              change _ ≤ evalRow (threeKRows k L w v 0) _
              rw [h0]
              have heq : (L - w) / (k : ℝ) * (0 + ((k : ℝ) - 1) * α) + w = α := by
                have hdw : ((k : ℝ) - ((k : ℝ) - 1) * α) * w =
                    α * ((k : ℝ) - ((k : ℝ) - 1) * L) := by
                  rw [show w = α * ((k : ℝ) - ((k : ℝ) - 1) * L) /
                    ((k : ℝ) - ((k : ℝ) - 1) * α) from rfl, mul_div_cancel₀ _ hd_ne]
                have hmul : (k : ℝ) * ((L - w) / (k : ℝ) * (0 + ((k : ℝ) - 1) * α) + w) =
                    (k : ℝ) * α := by
                  have h1 : (k : ℝ) * ((L - w) / (k : ℝ) * (0 + ((k : ℝ) - 1) * α) + w) =
                      (L - w) * ((k : ℝ) - 1) * α + (k : ℝ) * w := by
                    field_simp [hk_ne]; ring
                  linarith
                exact mul_left_cancel₀ hk_ne hmul
              linarith
            · exact threeK_glue_x_succ_ge hk (S := L) (b := w) (by linarith) (by linarith) hα1
                ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩ j r
          nlinarith
        obtain ⟨hD, hpref⟩ := strict_glue_to_twoAct_pref h dp hstrict
        have hx_val : V_alpha h dp (fun _ => 0) = w := by
          unfold V_alpha
          have hp : dp.policyPayoff (fun _ => 0) = dp.util 0 := rfl
          rw [hp]
          have h1 := threeK_eval_x hk (S := L) (b := w) (v := v) (xB := 0) (yZ := 0)
            hL hw_pos.le (hw_le1.trans hL) (by linarith) (by linarith)
            ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩ (by linarith)
          simpa [h, dp] using h1
        have hy_val : v ≤ V_blind h dp := by
          have h1 := threeK_eval_y_zero hk (S := L) (b := w) (v := v) (xB := 0)
            hL hw_pos.le (hw_le1.trans hL) (by linarith) (by linarith) ⟨le_rfl, zero_le_one⟩
          have hle : eval h (dp.util 1) ≤ V_blind h dp :=
            Finset.le_sup' (fun a : Fin 2 => eval h (dp.util a)) (Finset.mem_univ (1 : Fin 2))
          linarith
        have hmin_eq : min 1 (max H1 ((((k : ℝ) - 1) / (k : ℝ)) * L)) = H1 := by
          rw [max_eq_left hbranch_le, min_eq_right (by linarith)]
        refine ⟨3 * k, k + 1, 2, h, dp, hD, fun _ => 0, hsc, hpref, ?_⟩
        rw [hmin_eq]
        linarith
      · -- High-α branch: H = H2 = ((k - 1) / k) * L
        set H1 := ((k : ℝ) * (1 - α) + α * ((k : ℝ) - 1) * (L - 1)) /
          ((k : ℝ) - ((k : ℝ) - 1) * α)
        set v0 := (((k : ℝ) - 1) / (k : ℝ)) * L
        have hH1_lt : H1 < v0 := by
          by_contra hle
          push Not at hle
          exact hα_branch ((scaleL_crossing_iff hk hα_pos.le hα1 hLcrit).mp hle)
        have hv0_ge : 1 / 2 ≤ v0 := by
          have hc : 1 / 2 ≤ ((k : ℝ) - 1) / (k : ℝ) := by
            rw [div_le_div_iff₀ (by norm_num) hk_pos]; linarith
          nlinarith
        have hv0_lt1 : v0 < 1 := by
          dsimp [v0]; rw [div_mul_eq_mul_div, div_lt_one hk_pos]; linarith
        set δ := min ε (1 / 4)
        have hδ_pos : 0 < δ := lt_min hε (by norm_num)
        have hδ_le_eps : δ ≤ ε := min_le_left _ _
        have hδ_le_q : δ ≤ 1 / 4 := min_le_right _ _
        set v := v0 - δ
        let h := threeKInfra hk (S := L) (b := 0) (v := v) hL le_rfl (by linarith)
          (by linarith) (by linarith)
        have hsc : upperScale h ≤ L := by rw [threeKInfra_upperScale]
        let dp := threeKDP k 0 0 ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩
        have hstrict : ∀ j : Fin k,
            eval h (glue (dp.event j) (dp.util 1) (fun _ => α)) <
              eval h (glue (dp.event j) (dp.util 0) (fun _ => α)) := fun j => by
          have hy : eval h (glue (dp.event j) (dp.util 1) (fun _ => α)) ≤ α * v := by
            have h1 := eval_le_row h (glue (dp.event j) (dp.util 1) (fun _ => α)) j.succ
            have h2 := threeK_glue_y_zero_rowj hk L 0 v 0 α ⟨le_rfl, zero_le_one⟩ j
            simpa [h, dp] using h1.trans_eq h2
          have hx : α * v0 ≤ eval h (glue (dp.event j) (dp.util 0) (fun _ => α)) := by
            refine le_eval h _ fun idx => ?_
            refine Fin.cases ?_ (fun r => ?_) idx
            · have h0 := threeK_glue_x_row0 hk L 0 v 0 0 α
                ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩ j
              change _ ≤ evalRow (threeKRows k L 0 v 0) _
              rw [h0]
              have heq : (L - 0) / (k : ℝ) * (0 + ((k : ℝ) - 1) * α) + 0 = α * v0 := by
                dsimp [v0]; field_simp; ring
              linarith
            · have hr := threeK_glue_x_succ_ge hk (S := L) (b := 0) (v := v) (xB := 0) (yZ := 0)
                (by linarith) (by linarith) hα1 ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩ j r
              have hle : α * v0 ≤ α := by nlinarith
              exact hle.trans hr
          nlinarith
        obtain ⟨hD, hpref⟩ := strict_glue_to_twoAct_pref h dp hstrict
        have hx_val : V_alpha h dp (fun _ => 0) = 0 := by
          unfold V_alpha
          have hp : dp.policyPayoff (fun _ => 0) = dp.util 0 := rfl
          rw [hp]
          have h1 := threeK_eval_x hk (S := L) (b := 0) (v := v) (xB := 0) (yZ := 0)
            hL le_rfl (by linarith) (by linarith) (by linarith)
            ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩ (by norm_num)
          simpa [h, dp] using h1
        have hy_val : v ≤ V_blind h dp := by
          have h1 := threeK_eval_y_zero hk (S := L) (b := 0) (v := v) (xB := 0)
            hL le_rfl (by linarith) (by linarith) (by linarith) ⟨le_rfl, zero_le_one⟩
          have hle : eval h (dp.util 1) ≤ V_blind h dp :=
            Finset.le_sup' (fun a : Fin 2 => eval h (dp.util a)) (Finset.mem_univ (1 : Fin 2))
          linarith
        have hmin_eq : min 1 (max H1 v0) = v0 := by
          rw [max_eq_right hH1_lt.le, min_eq_right hv0_lt1.le]
        refine ⟨3 * k, k + 1, 2, h, dp, hD, fun _ => 0, hsc, hpref, ?_⟩
        rw [hmin_eq]
        linarith

/-! ### Part 2(a) and Part 2(b) Packaged Specializations -/

/-- Part 2(a): Unit-scale (`L = 1`) specialization, sharp critical threshold
`α*_basic = k / (2k - 1)`, and strict crisp-vs-unit-scale separation on `(0, k / (2k - 1))`. -/
theorem unitScale_basic_bound {k : ℕ} (hk : 2 ≤ k)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (∀ {n r r' m : ℕ} (h : BasicInfra n r) (h' : BasicInfra n r')
        (_ : Represents h' h) (_ : IsUnitScale h')
        (dp : DecisionProblem n k m)
        (hD : ∀ j, 0 < updateWidth h (dp.event j) (fun _ => α))
        (π : Fin k → Fin m) (_ : IsCondOpt h dp α hD π),
        V_ex h dp - V_alpha h dp π ≤
          max (((k : ℝ) * (1 - α)) / ((k : ℝ) - ((k : ℝ) - 1) * α))
            (1 - 1 / (k : ℝ))) ∧
    (∀ {ε : ℝ}, 0 < ε →
        ∃ (n r m : ℕ) (h : BasicInfra n r) (dp : DecisionProblem n k m)
          (hD : ∀ j, 0 < updateWidth h (dp.event j) (fun _ => α))
          (π : Fin k → Fin m),
          IsUnitScale h ∧
          StrictCondPref h dp α hD π ∧
          max (((k : ℝ) * (1 - α)) / ((k : ℝ) - ((k : ℝ) - 1) * α))
            (1 - 1 / (k : ℝ)) - ε ≤ V_blind h dp - V_alpha h dp π) ∧
    (1 - 1 / (k : ℝ) ≤ ((k : ℝ) * (1 - α)) / ((k : ℝ) - ((k : ℝ) - 1) * α) ↔
        α ≤ (k : ℝ) / (2 * (k : ℝ) - 1)) ∧
    (0 < α → α < (k : ℝ) / (2 * (k : ℝ) - 1) →
        max (1 - α) (1 - 1 / (k : ℝ)) <
          max (((k : ℝ) * (1 - α)) / ((k : ℝ) - ((k : ℝ) - 1) * α))
            (1 - 1 / (k : ℝ))) := by
  have heq := unitScale_formula_eq hk hα0 hα1
  refine ⟨?_, ?_, unitScale_threshold_iff hk hα0 hα1, fun h1 h2 => crisp_vs_unitScale_strict_sep hk h1 h2⟩
  · intro n r r' m h h' hrep hu dp hD π hopt
    have hsc := (isUnitScale_iff_upperScale_le_one h').mp hu
    have hub := unified_scaleL_upper hk hα0 hα1 le_rfl h h' hrep hsc dp hD π hopt
    linarith
  · intro ε hε
    obtain ⟨n, r, m, h, dp, hD, π, hsc, hpref, hgap⟩ :=
      unified_scaleL_sharp hk hα0 hα1 le_rfl hε
    exact ⟨n, r, m, h, dp, hD, π, (isUnitScale_iff_upperScale_le_one h).mpr hsc, hpref, by linarith⟩

/-- Part 2(a) Weak Constant-1 Abandonment: for every `k ≥ 2` and `α ∈ (0, k / (2k - 1)]`,
a unit-scale basic infradistribution admits a weakly conditionally optimal policy abandoning
the constant-`1` act with exact loss `k * (1 - α) / (k - (k - 1) * α)`. -/
theorem weak_pref_constant_one_abandonment {k : ℕ} (hk : 2 ≤ k)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ (k : ℝ) / (2 * (k : ℝ) - 1)) :
    ∃ (n r m : ℕ) (h : BasicInfra n r) (dp : DecisionProblem n k m)
      (hD : ∀ j, 0 < updateWidth h (dp.event j) (fun _ => α))
      (a₀ : Fin m) (π : Fin k → Fin m),
      IsUnitScale h ∧
      (∀ i, dp.util a₀ i = 1) ∧
      IsCondOpt h dp α hD π ∧
      V_blind h dp = 1 ∧
      V_blind h dp - V_alpha h dp π =
        ((k : ℝ) * (1 - α)) / ((k : ℝ) - ((k : ℝ) - 1) * α) := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) - 1 := by linarith
  have hα_lt1 : α < 1 := by
    have : (k : ℝ) / (2 * (k : ℝ) - 1) < 1 := by
      rw [div_lt_one h2k_pos]; linarith
    linarith
  have hd_pos : 0 < (k : ℝ) - ((k : ℝ) - 1) * α := by nlinarith
  have hd_ne : (k : ℝ) - ((k : ℝ) - 1) * α ≠ 0 := hd_pos.ne'
  set w := α / ((k : ℝ) - ((k : ℝ) - 1) * α)
  have hw_pos : 0 < w := div_pos hα0 hd_pos
  have hw_le1 : w ≤ 1 := by rw [div_le_one hd_pos]; nlinarith
  let h := threeKInfra hk (S := 1) (b := w) (v := 0) le_rfl hw_pos.le hw_le1 le_rfl zero_le_one
  have hu : IsUnitScale h := (isUnitScale_iff_upperScale_le_one h).mpr (by rw [threeKInfra_upperScale])
  let dp := threeKDP k 0 1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have ha1 : ∀ i : Fin (3 * k), dp.util 1 i = 1 := fun i => by
    dsimp [dp, threeKDP]
    rcases (threeKEquiv k).symm i with ⟨blk, _⟩
    fin_cases blk <;> rfl
  have hrow0_x : ∀ j : Fin k,
      evalRow (threeKRows k 1 w 0 0)
        (glue (dp.event j) (dp.util 0) (fun _ => α)) = α := fun j => by
    have h0 := threeK_glue_x_row0 hk 1 w 0 0 1 α ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ j
    change evalRow (threeKRows k 1 w 0 0) _ = α
    rw [h0]
    have hdw : ((k : ℝ) - ((k : ℝ) - 1) * α) * w = α := by
      rw [show w = α / ((k : ℝ) - ((k : ℝ) - 1) * α) from rfl, mul_div_cancel₀ _ hd_ne]
    have hmul : (k : ℝ) * ((1 - w) / (k : ℝ) * (0 + ((k : ℝ) - 1) * α) + w) = (k : ℝ) * α := by
      have h1 : (k : ℝ) * ((1 - w) / (k : ℝ) * (0 + ((k : ℝ) - 1) * α) + w) =
          (1 - w) * ((k : ℝ) - 1) * α + (k : ℝ) * w := by
        field_simp [hk_ne]; ring
      linarith
    exact mul_left_cancel₀ hk_ne hmul
  have hlow_j : ∀ j : Fin k, eval h (glue (dp.event j) (fun _ => 0) (fun _ => α)) = 0 := fun j => by
    apply le_antisymm
    · refine (eval_le_row h _ j.succ).trans_eq ?_
      change evalRow (threeKRows k 1 w 0 j.succ) _ = 0
      rw [evalRow_threeK_succ]
      have hz : glue (dp.event j) (fun _ => (0 : ℝ)) (fun _ => α) (threeKEquiv k (1, j)) = 0 := by
        unfold glue DecisionProblem.event dp threeKDP; simp
      rw [hz]; ring
    · exact eval_nonneg h fun i => by unfold glue; split_ifs <;> linarith
  have hhi_j : ∀ j : Fin k, eval h (glue (dp.event j) (fun _ => 1) (fun _ => α)) = α := fun j => by
    have hother : ∃ r : Fin k, r ≠ j := by
      by_cases hj0 : j = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by intro heq; rw [hj0] at heq; simp only [Fin.mk.injEq] at heq; omega⟩
      · exact ⟨⟨0, by omega⟩, Ne.symm hj0⟩
    obtain ⟨r, hrj⟩ := hother
    apply le_antisymm
    · refine (eval_le_row h _ r.succ).trans_eq ?_
      change evalRow (threeKRows k 1 w 0 r.succ) _ = α
      rw [evalRow_threeK_succ]
      have hz : glue (dp.event j) (fun _ => (1 : ℝ)) (fun _ => α) (threeKEquiv k (1, r)) = α := by
        unfold glue DecisionProblem.event dp threeKDP; simp [hrj]
      rw [hz]; ring
    · refine le_eval h _ fun idx => ?_
      refine Fin.cases ?_ (fun r' => ?_) idx
      · have hle := evalRow_mono (h.m_nonneg 0) (f := glue (dp.event j) (dp.util 0) (fun _ => α))
          (g := glue (dp.event j) (fun _ => 1) (fun _ => α)) fun i => by
            unfold glue; split_ifs
            · exact (dp.util_bounds 0 i).2
            · exact le_rfl
        have h0 := hrow0_x j
        exact (h0.symm.le).trans hle
      · change α ≤ evalRow (threeKRows k 1 w 0 r'.succ) _
        rw [evalRow_threeK_succ]
        have hz : α ≤ glue (dp.event j) (fun _ => (1 : ℝ)) (fun _ => α) (threeKEquiv k (1, r')) := by
          unfold glue DecisionProblem.event dp threeKDP; split_ifs <;> linarith
        simp only [sub_zero, one_mul, zero_div, zero_mul, add_zero]
        exact hz
  have hD : ∀ j : Fin k, 0 < updateWidth h (dp.event j) (fun _ => α) := fun j => by
    unfold updateWidth; rw [hhi_j j, hlow_j j, sub_zero]; exact hα0
  have hx_glue : ∀ j : Fin k, eval h (glue (dp.event j) (dp.util 0) (fun _ => α)) = α := fun j => by
    apply le_antisymm
    · exact (eval_le_row h _ 0).trans_eq (hrow0_x j)
    · refine le_eval h _ fun idx => ?_
      refine Fin.cases (hrow0_x j).ge (fun r => ?_) idx
      exact threeK_glue_x_succ_ge hk (S := 1) (b := w) le_rfl zero_le_one hα_lt1.le
        ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ j r
  have hopt : IsCondOpt h dp α hD (fun _ => 0) := fun j a => by
    rw [eval_update, eval_update]
    apply div_le_div_of_nonneg_right _ (hD j).le
    apply sub_le_sub_right
    fin_cases a
    · exact le_rfl
    · change eval h (glue (dp.event j) (dp.util 1) (fun _ => α)) ≤
        eval h (glue (dp.event j) (dp.util 0) (fun _ => α))
      have haeq : dp.util 1 = fun _ => 1 := funext ha1
      rw [haeq, hhi_j j, hx_glue j]
  have hVb : V_blind h dp = 1 := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun a _ => eval_le_one h fun i => (dp.util_bounds a i).2
    · have h1 : eval h (dp.util 1) = 1 := by rw [funext ha1, eval_one]
      rw [← h1]
      exact Finset.le_sup' (fun a : Fin 2 => eval h (dp.util a)) (Finset.mem_univ (1 : Fin 2))
  have hVa : V_alpha h dp (fun _ => 0) = w := by
    unfold V_alpha
    have hp : dp.policyPayoff (fun _ => 0) = dp.util 0 := rfl
    rw [hp]
    have h1 := threeK_eval_x hk (S := 1) (b := w) (v := 0) (xB := 0) (yZ := 1)
      le_rfl hw_pos.le hw_le1 le_rfl zero_le_one
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ (by linarith)
    simpa [h, dp] using h1
  have hdiff : 1 - w = ((k : ℝ) * (1 - α)) / ((k : ℝ) - ((k : ℝ) - 1) * α) := by
    rw [show w = α / ((k : ℝ) - ((k : ℝ) - 1) * α) from rfl,
        sub_eq_iff_eq_add, ← add_div, eq_div_iff hd_ne]
    ring
  exact ⟨3 * k, k + 1, 2, h, dp, hD, 1, fun _ => 0, hu, ha1, hopt, hVb, by rw [hVb, hVa, hdiff]⟩

/-- Part 2(b): The one-padded (`α = 1`) scale-`L` bound `min 1 (((k - 1) / k) * L)`, collapse threshold
`L* = k / (k - 1)`, and `L`-invariance of the crossing threshold `α*_basic = k / (2k - 1)` for
all `1 ≤ L < k / (k - 1)`. -/
theorem kosoy_scaleL_collapse_threshold {k : ℕ} (hk : 2 ≤ k)
    {L : ℝ} (hL : 1 ≤ L) :
    (∀ {n r r' m : ℕ} (h : BasicInfra n r) (h' : BasicInfra n r')
        (_ : Represents h' h) (_ : upperScale h' ≤ L)
        (dp : DecisionProblem n k m)
        (hD : ∀ j, 0 < updateWidth h (dp.event j) (fun _ => 1))
        (π : Fin k → Fin m) (_ : IsCondOpt h dp 1 hD π),
        V_ex h dp - V_alpha h dp π ≤ min 1 ((((k : ℝ) - 1) / (k : ℝ)) * L)) ∧
    (∀ {ε : ℝ}, 0 < ε →
        ∃ (n r m : ℕ) (h : BasicInfra n r) (dp : DecisionProblem n k m)
          (hD : ∀ j, 0 < updateWidth h (dp.event j) (fun _ => 1))
          (π : Fin k → Fin m),
          upperScale h ≤ L ∧
          StrictCondPref h dp 1 hD π ∧
          min 1 ((((k : ℝ) - 1) / (k : ℝ)) * L) - ε ≤ V_blind h dp - V_alpha h dp π) ∧
    (min 1 ((((k : ℝ) - 1) / (k : ℝ)) * L) = 1 ↔ (k : ℝ) / ((k : ℝ) - 1) ≤ L) ∧
    (L < (k : ℝ) / ((k : ℝ) - 1) →
        ∀ {α : ℝ}, 0 ≤ α → α ≤ 1 →
          ((((k : ℝ) - 1) / (k : ℝ)) * L ≤
              ((k : ℝ) * (1 - α) + α * ((k : ℝ) - 1) * (L - 1)) /
                ((k : ℝ) - ((k : ℝ) - 1) * α) ↔
            α ≤ (k : ℝ) / (2 * (k : ℝ) - 1))) := by
  have heq := kosoy_formula_eq hk hL
  refine ⟨?_, ?_, kosoy_collapse_threshold_iff hk,
    fun hL_lt α hα0 hα1 => scaleL_crossing_iff hk hα0 hα1 hL_lt⟩
  · intro n r r' m h h' hrep hsc dp hD π hopt
    have hub := unified_scaleL_upper hk zero_le_one le_rfl hL h h' hrep hsc dp hD π hopt
    linarith
  · intro ε hε
    obtain ⟨n, r, m, h, dp, hD, π, hsc, hpref, hgap⟩ :=
      unified_scaleL_sharp hk zero_le_one le_rfl hL hε
    exact ⟨n, r, m, h, dp, hD, π, hsc, hpref, by linarith⟩

/-! ### Part 1.2: Simultaneous GBR and MLU Total Collapse (`4k`-State Crisp Family) -/

/-- State decomposition `Fin 4 × Fin k ≃ Fin (4 * k)`:
`0` = `B_j`, `1` = `Z_j`, `2` = `G_j`, `3` = `M_j`. -/
def fourKEquiv (k : ℕ) : Fin 4 × Fin k ≃ Fin (4 * k) :=
  finProdFinEquiv

/-- Row decomposition `(Fin 1 ⊕ (Fin k ⊕ Fin k)) ≃ Fin (1 + (k + k))`. -/
def gbrMluRowEquiv (k : ℕ) : Fin 1 ⊕ (Fin k ⊕ Fin k) ≃ Fin (1 + (k + k)) :=
  (Equiv.refl (Fin 1) |>.sumCongr finSumFinEquiv).trans finSumFinEquiv

lemma sum_fourK {k : ℕ} (F : Fin (4 * k) → ℝ) :
    (∑ i : Fin (4 * k), F i) =
      (∑ j : Fin k, F (fourKEquiv k (0, j))) +
      (∑ j : Fin k, F (fourKEquiv k (1, j))) +
      (∑ j : Fin k, F (fourKEquiv k (2, j))) +
      (∑ j : Fin k, F (fourKEquiv k (3, j))) := by
  rw [← Equiv.sum_comp (fourKEquiv k), Fintype.sum_prod_type, Fin.sum_univ_four]

/-- Part 1.2: Existence of a finite crisp credal set, finite nonempty action menu, and
deterministic policy achieving simultaneous total collapse (`V_blind - V ≥ 1 - ε`) of BOTH
Walley's GBR and Gilboa-Schmeidler's MLU with strictly positive `p(E_j) > 0` for all priors and
cells and strict conditional preference in every cell. The theorem quantifies `n, r, m`
existentially; the proof constructs a `4k`-state, `2`-act witness. -/
theorem gbr_and_mlu_total_collapse {k : ℕ} (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n r m : ℕ) (h : BasicInfra n r) (dp : DecisionProblem n k m)
      (π : Fin k → Fin m),
      IsCrisp h ∧
      (∀ idx j, 0 < eventMass (h.rows idx) (dp.event j)) ∧
      (∀ j a, a ≠ π j →
        gbrEval h (dp.event j) (dp.util a) < gbrEval h (dp.event j) (dp.util (π j))) ∧
      (∀ j a, a ≠ π j →
        mluEval h (dp.event j) (dp.util a) < mluEval h (dp.event j) (dp.util (π j))) ∧
      1 - ε ≤ V_blind h dp - V_alpha h dp π := by
  have hk1 : 1 ≤ k := by omega
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hkm1_ne : (k : ℝ) - 1 ≠ 0 := hkm1_pos.ne'
  set δ := min (ε / 2) (1 / 8)
  have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ_le_eps : δ ≤ ε / 2 := min_le_left _ _
  have hδ_le_eig : δ ≤ 1 / 8 := min_le_right _ _
  let rowOf : Fin 1 ⊕ (Fin k ⊕ Fin k) → AMeasure (4 * k)
    | Sum.inl _ =>
      { m := fun i => match (fourKEquiv k).symm i with | (0, _) => 1 / (k : ℝ) | _ => 0
        b := 0 }
    | Sum.inr (Sum.inl r) =>
      { m := fun i => match (fourKEquiv k).symm i with
          | (1, j) => if j = r then δ else 0
          | (2, j) => if j ≠ r then (1 - δ) / ((k : ℝ) - 1) else 0
          | _ => 0
        b := 0 }
    | Sum.inr (Sum.inr r) =>
      { m := fun i => match (fourKEquiv k).symm i with
          | (3, j) => if j = r then 1 - δ / 2 else 0
          | (2, j) => if j ≠ r then (δ / 2) / ((k : ℝ) - 1) else 0
          | _ => 0
        b := 0 }
  let rows : Fin (1 + (k + k)) → AMeasure (4 * k) := fun idx => rowOf ((gbrMluRowEquiv k).symm idx)
  have heval_B : ∀ f : Fin (4 * k) → ℝ,
      evalRow (rowOf (Sum.inl 0)) f = (1 / (k : ℝ)) * ∑ j : Fin k, f (fourKEquiv k (0, j)) := by
    intro f; unfold evalRow rowOf; rw [add_zero, sum_fourK]
    simp only [Equiv.symm_apply_apply, zero_mul, Finset.sum_const_zero, add_zero, ← Finset.mul_sum]
  have heval_Z : ∀ (r : Fin k) (f : Fin (4 * k) → ℝ),
      evalRow (rowOf (Sum.inr (Sum.inl r))) f =
        δ * f (fourKEquiv k (1, r)) +
          ((1 - δ) / ((k : ℝ) - 1)) * ∑ j : Fin k, if j ≠ r then f (fourKEquiv k (2, j)) else 0 := by
    intro r f; unfold evalRow rowOf; rw [add_zero, sum_fourK]
    simp only [Equiv.symm_apply_apply, zero_mul, Finset.sum_const_zero, zero_add, add_zero]
    congr 1
    · simp [ite_mul]
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; split_ifs <;> ring
  have heval_M : ∀ (r : Fin k) (f : Fin (4 * k) → ℝ),
      evalRow (rowOf (Sum.inr (Sum.inr r))) f =
        (1 - δ / 2) * f (fourKEquiv k (3, r)) +
          ((δ / 2) / ((k : ℝ) - 1)) * ∑ j : Fin k, if j ≠ r then f (fourKEquiv k (2, j)) else 0 := by
    intro r f; unfold evalRow rowOf; rw [add_zero, sum_fourK]
    simp only [Equiv.symm_apply_apply, zero_mul, Finset.sum_const_zero, zero_add]
    rw [add_comm]
    congr 1
    · simp [ite_mul]
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; split_ifs <;> ring
  have hrow_one : ∀ idx : Fin (1 + (k + k)), evalRow (rows idx) (fun _ => 1) = 1 := fun idx => by
    dsimp [rows]
    rcases (gbrMluRowEquiv k).symm idx with u | (r | r)
    · fin_cases u; rw [heval_B]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      field_simp
    · rw [heval_Z, sum_ite_ne_const hk1]; field_simp; ring
    · rw [heval_M, sum_ite_ne_const hk1]; field_simp; ring
  have hrow_zero : ∀ idx : Fin (1 + (k + k)), evalRow (rows idx) (fun _ => 0) = 0 := fun idx => by
    dsimp [rows]
    rcases (gbrMluRowEquiv k).symm idx with u | (r | r)
    · fin_cases u; rw [heval_B]; simp
    · rw [heval_Z]; simp
    · rw [heval_M]; simp
  let h : BasicInfra (4 * k) (1 + (k + k)) :=
    { rows := rows
      rows_pos := by omega
      m_nonneg := fun idx i => by
        dsimp [rows]
        rcases (gbrMluRowEquiv k).symm idx with u | (r | r)
        · dsimp [rowOf]; rcases (fourKEquiv k).symm i with ⟨blk, _⟩
          fin_cases blk
          · exact div_nonneg zero_le_one hk_pos.le
          · exact le_rfl
          · exact le_rfl
          · exact le_rfl
        · dsimp [rowOf]; rcases (fourKEquiv k).symm i with ⟨blk, j⟩
          fin_cases blk
          · exact le_rfl
          · change 0 ≤ if j = r then δ else 0
            split_ifs <;> linarith
          · change 0 ≤ if j ≠ r then (1 - δ) / ((k : ℝ) - 1) else 0
            split_ifs
            · exact div_nonneg (by linarith) hkm1_pos.le
            · exact le_rfl
          · exact le_rfl
        · dsimp [rowOf]; rcases (fourKEquiv k).symm i with ⟨blk, j⟩
          fin_cases blk
          · exact le_rfl
          · exact le_rfl
          · change 0 ≤ if j ≠ r then (δ / 2) / ((k : ℝ) - 1) else 0
            split_ifs
            · exact div_nonneg (by linarith) hkm1_pos.le
            · exact le_rfl
          · change 0 ≤ if j = r then 1 - δ / 2 else 0
            split_ifs <;> linarith
      b_nonneg := fun idx => by
        dsimp [rows]; rcases (gbrMluRowEquiv k).symm idx with _ | (_ | _) <;> exact le_rfl
      norm_zero := by
        apply le_antisymm
        · exact (Finset.inf'_le _ (Finset.mem_univ ⟨0, by omega⟩)).trans_eq (hrow_zero _)
        · exact Finset.le_inf' _ _ fun idx _ => (hrow_zero idx).ge
      norm_one := by
        apply le_antisymm
        · exact (Finset.inf'_le _ (Finset.mem_univ ⟨0, by omega⟩)).trans_eq (hrow_one _)
        · exact Finset.le_inf' _ _ fun idx _ => (hrow_one idx).ge }
  have hcrisp : IsCrisp h := fun idx => by
    have hb : (h.rows idx).b = 0 := by
      dsimp [h, rows]; rcases (gbrMluRowEquiv k).symm idx with _ | (_ | _) <;> rfl
    have hm : rowMass (h.rows idx) = 1 := by
      have h1 := hrow_one idx
      unfold evalRow at h1
      have hb' : (rows idx).b = 0 := hb
      rw [hb', add_zero] at h1
      simpa [h, rowMass] using h1
    exact ⟨hb, hm⟩
  let dp : DecisionProblem (4 * k) k 2 :=
    { cell := fun i => ((fourKEquiv k).symm i).2
      acts_pos := by omega
      util := ![
        fun i => match (fourKEquiv k).symm i with | (0, _) => δ | _ => 1,
        fun i => match (fourKEquiv k).symm i with | (1, _) => 0 | (3, _) => 1 - δ | _ => 1]
      util_bounds := fun a i => by
        fin_cases a
        · dsimp; rcases (fourKEquiv k).symm i with ⟨blk, _⟩
          fin_cases blk
          · change 0 ≤ δ ∧ δ ≤ 1; exact ⟨hδ_pos.le, by linarith⟩
          · exact ⟨zero_le_one, le_rfl⟩
          · exact ⟨zero_le_one, le_rfl⟩
          · exact ⟨zero_le_one, le_rfl⟩
        · dsimp; rcases (fourKEquiv k).symm i with ⟨blk, _⟩
          fin_cases blk
          · exact ⟨zero_le_one, le_rfl⟩
          · exact ⟨le_rfl, zero_le_one⟩
          · exact ⟨zero_le_one, le_rfl⟩
          · change 0 ≤ 1 - δ ∧ 1 - δ ≤ 1; exact ⟨by linarith, by linarith⟩ }
  -- Helper: compute ∑_{i ∈ dp.event j} μ.m i * f i for each row type
  have hsum_event : ∀ (μ : AMeasure (4 * k)) (j : Fin k) (f : Fin (4 * k) → ℝ),
      (∑ i ∈ dp.event j, μ.m i * f i) =
        μ.m (fourKEquiv k (0, j)) * f (fourKEquiv k (0, j)) +
        μ.m (fourKEquiv k (1, j)) * f (fourKEquiv k (1, j)) +
        μ.m (fourKEquiv k (2, j)) * f (fourKEquiv k (2, j)) +
        μ.m (fourKEquiv k (3, j)) * f (fourKEquiv k (3, j)) := fun μ j f => by
    have hfilt : (∑ i ∈ dp.event j, μ.m i * f i) =
        ∑ i : Fin (4 * k), if ((fourKEquiv k).symm i).2 = j then μ.m i * f i else 0 := by
      unfold DecisionProblem.event dp
      rw [Finset.sum_filter]
    rw [hfilt, sum_fourK]
    simp only [Equiv.symm_apply_apply]
    simp [Finset.sum_ite_eq']
  have hmass_event : ∀ (μ : AMeasure (4 * k)) (j : Fin k),
      eventMass μ (dp.event j) =
        μ.m (fourKEquiv k (0, j)) + μ.m (fourKEquiv k (1, j)) +
        μ.m (fourKEquiv k (2, j)) + μ.m (fourKEquiv k (3, j)) := fun μ j => by
    have h1 := hsum_event μ j (fun _ => 1)
    simpa [eventMass] using h1
  -- Compute eventMass for every row type
  have hmass_B : ∀ j : Fin k, eventMass (rowOf (Sum.inl 0)) (dp.event j) = 1 / (k : ℝ) := fun j => by
    rw [hmass_event]; simp [rowOf]
  have hmass_Z : ∀ r j : Fin k,
      eventMass (rowOf (Sum.inr (Sum.inl r))) (dp.event j) =
        if j = r then δ else (1 - δ) / ((k : ℝ) - 1) := fun r j => by
    rw [hmass_event]; dsimp [rowOf]; simp only [Equiv.symm_apply_apply]
    by_cases hjr : j = r <;> simp [hjr]
  have hmass_M : ∀ r j : Fin k,
      eventMass (rowOf (Sum.inr (Sum.inr r))) (dp.event j) =
        if j = r then 1 - δ / 2 else (δ / 2) / ((k : ℝ) - 1) := fun r j => by
    rw [hmass_event]; dsimp [rowOf]; simp only [Equiv.symm_apply_apply]
    by_cases hjr : j = r <;> simp [hjr]
  have hpos_mass : ∀ idx j, 0 < eventMass (h.rows idx) (dp.event j) := fun idx j => by
    dsimp [h, rows]
    rcases (gbrMluRowEquiv k).symm idx with u | (r | r)
    · fin_cases u; rw [hmass_B]; positivity
    · rw [hmass_Z]; split_ifs
      · exact hδ_pos
      · exact div_pos (by linarith) hkm1_pos
    · rw [hmass_M]; split_ifs
      · linarith
      · exact div_pos (by linarith) hkm1_pos
  -- GBR strict preference: gbrEval x ≥ δ > 0 ≥ gbrEval y
  have hgbr : ∀ j : Fin k, ∀ a : Fin 2, a ≠ 0 →
      gbrEval h (dp.event j) (dp.util a) < gbrEval h (dp.event j) (dp.util 0) := fun j a ha => by
    fin_cases a
    · exact absurd rfl ha
    · change gbrEval h (dp.event j) (dp.util 1) < gbrEval h (dp.event j) (dp.util 0)
      have hy_le : gbrEval h (dp.event j) (dp.util 1) ≤ 0 := by
        let idx_z := gbrMluRowEquiv k (Sum.inr (Sum.inl j))
        refine (Finset.inf'_le (fun idx => condExp (h.rows idx) (dp.event j) (dp.util 1))
          (Finset.mem_univ idx_z)).trans_eq ?_
        unfold condExp
        have hr_eq : h.rows idx_z = rowOf (Sum.inr (Sum.inl j)) := by
          dsimp [h, rows, idx_z]; rw [Equiv.symm_apply_apply]
        rw [hr_eq, hsum_event]
        simp [rowOf, dp]
      have hx_ge : δ ≤ gbrEval h (dp.event j) (dp.util 0) := by
        refine Finset.le_inf' _ _ fun idx _ => ?_
        unfold condExp
        have hm_pos := hpos_mass idx j
        rw [le_div_iff₀ hm_pos]
        dsimp [h, rows]
        rcases (gbrMluRowEquiv k).symm idx with u | (r | r)
        · fin_cases u; rw [hmass_B, hsum_event]; simp [rowOf, dp]; ring_nf; exact le_rfl
        · rw [hmass_Z, hsum_event]; dsimp [rowOf, dp]; simp only [Equiv.symm_apply_apply]
          by_cases hjr : j = r
          · simp [hjr]; nlinarith
          · simp [hjr]
            have : (0 : ℝ) < (1 - δ) / ((k : ℝ) - 1) := div_pos (by linarith) hkm1_pos
            nlinarith
        · rw [hmass_M, hsum_event]; dsimp [rowOf, dp]; simp only [Equiv.symm_apply_apply]
          by_cases hjr : j = r
          · simp [hjr]; nlinarith
          · simp [hjr]
            have : (0 : ℝ) < (δ / 2) / ((k : ℝ) - 1) := div_pos (by linarith) hkm1_pos
            nlinarith
      linarith
  -- MLU strict preference: unique max-likelihood row is M-prior j with mass 1 - δ / 2
  have hmlu : ∀ j : Fin k, ∀ a : Fin 2, a ≠ 0 →
      mluEval h (dp.event j) (dp.util a) < mluEval h (dp.event j) (dp.util 0) := fun j a ha => by
    fin_cases a
    · exact absurd rfl ha
    · change mluEval h (dp.event j) (dp.util 1) < mluEval h (dp.event j) (dp.util 0)
      let idx_m := gbrMluRowEquiv k (Sum.inr (Sum.inr j))
      have hrm_eq : h.rows idx_m = rowOf (Sum.inr (Sum.inr j)) := by
        dsimp [h, rows, idx_m]; rw [Equiv.symm_apply_apply]
      have hmass_max_eq : eventMass (h.rows idx_m) (dp.event j) = 1 - δ / 2 := by
        rw [hrm_eq, hmass_M]; simp
      have hstrict_other : ∀ idx : Fin (1 + (k + k)), idx ≠ idx_m →
          eventMass (h.rows idx) (dp.event j) < 1 - δ / 2 := fun idx hne => by
        dsimp [h, rows]
        rcases hsym : (gbrMluRowEquiv k).symm idx with u | (r | r)
        · fin_cases u; rw [hmass_B]
          have : 1 / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk2
          linarith
        · rw [hmass_Z]; split_ifs
          · linarith
          · have h1 : (1 - δ) / ((k : ℝ) - 1) ≤ 1 - δ :=
              div_le_self (by linarith) (by linarith)
            linarith
        · have hrj : j ≠ r := by
            intro heq; subst heq; apply hne
            exact (gbrMluRowEquiv k).symm.injective (by simp [hsym, idx_m])
          rw [hmass_M]; simp only [hrj, ↓reduceIte]
          have h1 : (δ / 2) / ((k : ℝ) - 1) ≤ δ / 2 :=
            div_le_self (by linarith) (by linarith)
          linarith
      have hup : upperEventProb h (dp.event j) = 1 - δ / 2 := by
        apply le_antisymm
        · refine Finset.sup'_le _ _ fun idx _ => ?_
          by_cases heq : idx = idx_m
          · subst heq; exact hmass_max_eq.le
          · exact (hstrict_other idx heq).le
        · rw [← hmass_max_eq]
          exact eventMass_le_upperEventProb h idx_m (dp.event j)
      have hfilt_eq : Finset.univ.filter
          (fun idx : Fin (1 + (k + k)) =>
            eventMass (h.rows idx) (dp.event j) = upperEventProb h (dp.event j)) = {idx_m} := by
        ext idx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hup]
        constructor
        · intro heq
          by_contra hne
          linarith [hstrict_other idx hne]
        · rintro rfl; exact hmass_max_eq
      have hmlu_eq : ∀ f : Fin (4 * k) → ℝ,
          mluEval h (dp.event j) f = condExp (h.rows idx_m) (dp.event j) f := fun f => by
        unfold mluEval
        simp only [hfilt_eq, Finset.inf'_singleton]
      rw [hmlu_eq, hmlu_eq]
      unfold condExp
      rw [hmass_max_eq, hrm_eq, hsum_event, hsum_event]
      dsimp [rowOf, dp]
      simp only [Equiv.symm_apply_apply, ↓reduceIte, not_true_eq_false, zero_mul,
        zero_add, add_zero, mul_one]
      have hden_pos : 0 < 1 - δ / 2 := by linarith
      apply div_lt_div_of_pos_right _ hden_pos
      nlinarith
  -- Compute V_alpha (x) = δ and V_blind ≥ eval h y = 1 - δ
  have hx_val : V_alpha h dp (fun _ => 0) = δ := by
    unfold V_alpha
    have hp : dp.policyPayoff (fun _ => 0) = dp.util 0 := rfl
    rw [hp]
    apply le_antisymm
    · let idx0 := gbrMluRowEquiv k (Sum.inl 0)
      refine (eval_le_row h _ idx0).trans_eq ?_
      have hr0 : h.rows idx0 = rowOf (Sum.inl 0) := by
        dsimp [h, rows, idx0]; rw [Equiv.symm_apply_apply]
      rw [hr0, heval_B]
      simp only [dp, Matrix.cons_val_zero, Equiv.symm_apply_apply,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    · refine le_eval h _ fun idx => ?_
      dsimp [h, rows]
      rcases (gbrMluRowEquiv k).symm idx with u | (r | r)
      · fin_cases u; rw [heval_B]
        simp only [dp, Matrix.cons_val_zero, Equiv.symm_apply_apply,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        have : 1 / (k : ℝ) * ((k : ℝ) * δ) = δ := by field_simp
        linarith
      · rw [heval_Z]
        simp only [dp, Matrix.cons_val_zero, Equiv.symm_apply_apply, mul_one, sum_ite_ne_const hk1]
        have : δ + (1 - δ) / ((k : ℝ) - 1) * (((k : ℝ) - 1) * 1) = 1 := by field_simp; ring
        linarith
      · rw [heval_M]
        simp only [dp, Matrix.cons_val_zero, Equiv.symm_apply_apply, mul_one, sum_ite_ne_const hk1]
        have : 1 - δ / 2 + δ / 2 / ((k : ℝ) - 1) * (((k : ℝ) - 1) * 1) = 1 := by field_simp; ring
        linarith
  have hy_val : 1 - δ ≤ V_blind h dp := by
    have hev : 1 - δ ≤ eval h (dp.util 1) := by
      refine le_eval h _ fun idx => ?_
      dsimp [h, rows]
      rcases (gbrMluRowEquiv k).symm idx with u | (r | r)
      · fin_cases u; rw [heval_B]
        simp only [dp, Matrix.cons_val_one, Matrix.cons_val_fin_one, Equiv.symm_apply_apply,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        have : 1 / (k : ℝ) * (k : ℝ) = 1 := by field_simp
        linarith
      · rw [heval_Z]
        simp only [dp, Matrix.cons_val_one, Matrix.cons_val_fin_one, Equiv.symm_apply_apply,
          mul_zero, zero_add, sum_ite_ne_const hk1]
        have : (1 - δ) / ((k : ℝ) - 1) * (((k : ℝ) - 1) * 1) = 1 - δ := by field_simp
        linarith
      · rw [heval_M]
        simp only [dp, Matrix.cons_val_one, Matrix.cons_val_fin_one, Equiv.symm_apply_apply,
          sum_ite_ne_const hk1]
        have : (1 - δ / 2) * (1 - δ) + δ / 2 / ((k : ℝ) - 1) * (((k : ℝ) - 1) * 1) =
            1 - δ + δ * δ / 2 := by field_simp; ring
        nlinarith
    exact hev.trans (Finset.le_sup' (fun a : Fin 2 => eval h (dp.util a))
      (Finset.mem_univ (1 : Fin 2)))
  exact ⟨4 * k, 1 + (k + k), 2, h, dp, fun _ => 0, hcrisp, hpos_mass, hgbr, hmlu, by linarith⟩

/-! ### Part 4.2: Exact Post-Update Conservation, Upper Bound, and Sharpness (`(3k + 1)`-State Crisp Family) -/

/-- Part 4.2 Sharpness Witness: existence of a finite crisp credal set and `t`-step history `F`
achieving `V_blind - V_α ≥ min 1 ((k - 1) / (k * α)) - ε` under strict conditional preference
after updating on `⋂_s F_s` (quantifying `n, r, m` existentially; the proof constructs a
`(3k + 1)`-state witness). -/
lemma post_update_inconsistency_sharp {k t : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n r m : ℕ) (h : BasicInfra n r) (F : Fin t → Finset (Fin n))
      (hDF : 0 < updateWidth h (interEvents F) (fun _ => α))
      (dp : DecisionProblem n k m)
      (hD : ∀ j, 0 < updateWidth (update h (interEvents F) (fun _ => α) hDF)
        (dp.event j) (fun _ => α))
      (π : Fin k → Fin m),
      IsCrisp h ∧
      StrictCondPref (update h (interEvents F) (fun _ => α) hDF) dp α hD π ∧
      min 1 (((k : ℝ) - 1) / ((k : ℝ) * α)) - ε ≤
        V_blind (update h (interEvents F) (fun _ => α) hDF) dp -
          V_alpha (update h (interEvents F) (fun _ => α) hDF) dp π := by
  have hk1 : 1 ≤ k := by omega
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hkm1_ne : (k : ℝ) - 1 ≠ 0 := hkm1_pos.ne'
  have hα_ne : α ≠ 0 := hα0.ne'
  set v0 := min 1 (((k : ℝ) - 1) / ((k : ℝ) * α))
  have hv0_ge : 1 / 2 ≤ v0 := by
    refine le_min (by norm_num) ?_
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have hv0_le1 : v0 ≤ 1 := min_le_left _ _
  have hv0_le_ratio : v0 ≤ ((k : ℝ) - 1) / ((k : ℝ) * α) := min_le_right _ _
  set δ := min ε (1 / 4)
  have hδ_pos : 0 < δ := lt_min hε (by norm_num)
  have hδ_le_eps : δ ≤ ε := min_le_left _ _
  have hδ_le_q : δ ≤ 1 / 4 := min_le_right _ _
  set v := v0 - δ
  have hv_pos : 0 < v := by linarith
  have hv_lt1 : v < 1 := by linarith
  have hαv_lt1 : α * v < 1 := by nlinarith
  -- State space: Fin (3 * k + 1), rows: Fin (k + 2) via Fin.cases twice
  -- Row 0 = B-prior, Row 1 = ω_out-prior, Row (r.succ.succ) = Z_r/G-prior
  let rows : Fin (k + 2) → AMeasure (3 * k + 1) :=
    Fin.cases
      { m := Fin.lastCases 0 (fun i : Fin (3 * k) =>
          match (threeKEquiv k).symm i with | (0, _) => 1 / (k : ℝ) | _ => 0)
        b := 0 }
      (Fin.cases
        { m := Fin.lastCases 1 (fun _ : Fin (3 * k) => 0)
          b := 0 }
        (fun r : Fin k =>
          { m := Fin.lastCases 0 (fun i : Fin (3 * k) =>
              match (threeKEquiv k).symm i with
              | (1, j) => if j = r then 1 - α * v else 0
              | (2, j) => if j ≠ r then (α * v) / ((k : ℝ) - 1) else 0
              | _ => 0)
            b := 0 }))
  have heval_r0 : ∀ f : Fin (3 * k + 1) → ℝ,
      evalRow (rows 0) f =
        (1 / (k : ℝ)) * ∑ j : Fin k, f ((threeKEquiv k (0, j)).castSucc) := fun f => by
    unfold evalRow rows
    simp only [Fin.cases_zero, add_zero]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.lastCases_last, zero_mul, add_zero, Fin.lastCases_castSucc]
    rw [sum_threeK]
    simp only [Equiv.symm_apply_apply, zero_mul, Finset.sum_const_zero, add_zero, ← Finset.mul_sum]
  have heval_r1 : ∀ f : Fin (3 * k + 1) → ℝ,
      evalRow (rows (Fin.succ 0)) f = f (Fin.last (3 * k)) := fun f => by
    unfold evalRow rows
    simp only [Fin.cases_succ, Fin.cases_zero, add_zero]
    rw [Fin.sum_univ_castSucc]
    simp
  have heval_rs : ∀ (r : Fin k) (f : Fin (3 * k + 1) → ℝ),
      evalRow (rows r.succ.succ) f =
        (1 - α * v) * f ((threeKEquiv k (1, r)).castSucc) +
          ((α * v) / ((k : ℝ) - 1)) *
            ∑ j : Fin k, if j ≠ r then f ((threeKEquiv k (2, j)).castSucc) else 0 := fun r f => by
    unfold evalRow rows
    simp only [Fin.cases_succ, add_zero]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.lastCases_last, zero_mul, add_zero, Fin.lastCases_castSucc]
    rw [sum_threeK]
    simp only [Equiv.symm_apply_apply, zero_mul, Finset.sum_const_zero, zero_add]
    congr 1
    · simp [ite_mul]
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; split_ifs <;> ring
  have hrow_one : ∀ idx : Fin (k + 2), evalRow (rows idx) (fun _ => 1) = 1 := fun idx => by
    refine Fin.cases ?_ (Fin.cases ?_ fun r => ?_) idx
    · rw [heval_r0]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      field_simp
    · rw [heval_r1]
    · rw [heval_rs, sum_ite_ne_const hk1]; field_simp; ring
  have hrow_zero : ∀ idx : Fin (k + 2), evalRow (rows idx) (fun _ => 0) = 0 := fun idx => by
    refine Fin.cases ?_ (Fin.cases ?_ fun r => ?_) idx
    · rw [heval_r0]; simp
    · rw [heval_r1]
    · rw [heval_rs]; simp
  let h : BasicInfra (3 * k + 1) (k + 2) :=
    { rows := rows
      rows_pos := by omega
      m_nonneg := fun idx i => by
        refine Fin.cases ?_ (Fin.cases ?_ fun r => ?_) idx
        · dsimp [rows]; refine Fin.lastCases (by simp) (fun i' => ?_) i
          simp only [Fin.lastCases_castSucc]
          rcases (threeKEquiv k).symm i' with ⟨blk, _⟩
          fin_cases blk
          · exact div_nonneg zero_le_one hk_pos.le
          · exact le_rfl
          · exact le_rfl
        · simp only [rows, show (1 : Fin (k + 2)) = Fin.succ 0 from rfl, Fin.cases_succ, Fin.cases_zero]
          refine Fin.lastCases ?_ (fun _ => ?_) i
          · simp
          · simp
        · dsimp [rows]; refine Fin.lastCases (by simp) (fun i' => ?_) i
          simp only [Fin.lastCases_castSucc]
          rcases (threeKEquiv k).symm i' with ⟨blk, j⟩
          fin_cases blk
          · exact le_rfl
          · change 0 ≤ if j = r then 1 - α * v else 0
            split_ifs <;> linarith
          · change 0 ≤ if j ≠ r then (α * v) / ((k : ℝ) - 1) else 0
            split_ifs
            · exact div_nonneg (by positivity) hkm1_pos.le
            · exact le_rfl
      b_nonneg := fun idx => by
        refine Fin.cases le_rfl (Fin.cases le_rfl fun _ => le_rfl) idx
      norm_zero := by
        apply le_antisymm
        · exact (Finset.inf'_le _ (Finset.mem_univ (0 : Fin (k + 2)))).trans_eq (hrow_zero 0)
        · exact Finset.le_inf' _ _ fun idx _ => (hrow_zero idx).ge
      norm_one := by
        apply le_antisymm
        · exact (Finset.inf'_le _ (Finset.mem_univ (0 : Fin (k + 2)))).trans_eq (hrow_one 0)
        · exact Finset.le_inf' _ _ fun idx _ => (hrow_one idx).ge }
  have hcrisp : IsCrisp h := fun idx => by
    have hb : (h.rows idx).b = 0 := by
      refine Fin.cases rfl (Fin.cases rfl fun _ => rfl) idx
    have hm : rowMass (h.rows idx) = 1 := by
      have h1 := hrow_one idx
      unfold evalRow at h1
      have hb' : (rows idx).b = 0 := hb
      rw [hb', add_zero] at h1
      simpa [h, rowMass] using h1
    exact ⟨hb, hm⟩
  -- Event history F_s = inside states {i | i ≠ last}
  let Fset : Finset (Fin (3 * k + 1)) := Finset.univ.filter (fun i => i ≠ Fin.last (3 * k))
  let F : Fin t → Finset (Fin (3 * k + 1)) := fun _ => Fset
  have hF_eq : interEvents F = Fset := by
    ext i
    simp only [interEvents, F, Fset, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hall => hall ⟨0, ht⟩, fun hi _ => hi⟩
  have hmem_F_cast : ∀ i : Fin (3 * k), i.castSucc ∈ Fset := fun i => by
    simp [Fset, Fin.castSucc_ne_last]
  have hnmem_F_last : Fin.last (3 * k) ∉ Fset := by simp [Fset]
  -- Compute eventMass on Fset
  have hmass_F_eq : ∀ idx : Fin (k + 2),
      eventMass (h.rows idx) Fset = evalRow (rows idx) (glue Fset (fun _ => 1) (fun _ => 0)) := by
    intro idx
    have hb : (h.rows idx).b = 0 := (hcrisp idx).1
    unfold eventMass evalRow glue
    change (∑ i ∈ Fset, (rows idx).m i) = (∑ i, (rows idx).m i * if i ∈ Fset then 1 else 0) + (rows idx).b
    rw [show (rows idx).b = 0 from hb, add_zero]
    rw [show (∑ i ∈ Fset, (rows idx).m i) =
        ∑ i : Fin (3 * k + 1), if i ∈ Fset then (rows idx).m i else 0 by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  have hlowF : lowerEventProb h (interEvents F) = 0 := by
    rw [hF_eq]
    apply le_antisymm
    · refine (lowerEventProb_le_eventMass h (Fin.succ 0) Fset).trans_eq ?_
      rw [hmass_F_eq, heval_r1]; simp [glue, hnmem_F_last]
    · exact lowerEventProb_nonneg h Fset
  have hhiF : upperEventProb h (interEvents F) = 1 := by
    rw [hF_eq]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun idx _ => ?_
      have hle : eventMass (h.rows idx) Fset ≤ rowMass (h.rows idx) :=
        Finset.sum_le_univ_sum_of_nonneg (h.m_nonneg idx)
      linarith [(hcrisp idx).2]
    · refine le_trans ?_ (eventMass_le_upperEventProb h 0 Fset)
      rw [hmass_F_eq, heval_r0]
      simp only [glue, hmem_F_cast, ↓reduceIte, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      have : 1 / (k : ℝ) * (k : ℝ) = 1 := by field_simp
      linarith
  have hWF : updateWidth h (interEvents F) (fun _ => α) = α := by
    rw [crisp_updateWidth hcrisp (interEvents F) hα0.le hα1, hlowF, hhiF]
    ring
  have hDF : 0 < updateWidth h (interEvents F) (fun _ => α) := by rw [hWF]; exact hα0
  let h' := update h (interEvents F) (fun _ => α) hDF
  -- Evaluate h' via eval_update: eval h' f = (eval h (glue Fset f α) - 0) / α
  have hlF : eval h (glue (interEvents F) (fun _ => 0) (fun _ => α)) = 0 := by
    rw [crisp_eval_glue_zero hcrisp (interEvents F) hα0.le, hhiF]; ring
  have heval_h' : ∀ f : Fin (3 * k + 1) → ℝ,
      eval h' f = eval h (glue Fset f (fun _ => α)) / α := fun f => by
    dsimp [h']
    rw [eval_update, hlF, hWF, hF_eq, sub_zero]
  -- Define 2-act decision problem dp on Fin (3 * k + 1)
  let dp : DecisionProblem (3 * k + 1) k 2 :=
    { cell := Fin.lastCases ⟨0, by omega⟩ (fun i : Fin (3 * k) => ((threeKEquiv k).symm i).2)
      acts_pos := by omega
      util := ![
        Fin.lastCases 0 (fun i : Fin (3 * k) =>
          match (threeKEquiv k).symm i with | (0, _) => 0 | _ => 1),
        Fin.lastCases 1 (fun i : Fin (3 * k) =>
          match (threeKEquiv k).symm i with | (1, _) => 0 | _ => 1)]
      util_bounds := fun a i => by
        fin_cases a
        · dsimp; refine Fin.lastCases (by simp) (fun i' => ?_) i
          simp only [Fin.lastCases_castSucc]
          rcases (threeKEquiv k).symm i' with ⟨blk, _⟩
          fin_cases blk
          · exact ⟨le_rfl, zero_le_one⟩
          · exact ⟨zero_le_one, le_rfl⟩
          · exact ⟨zero_le_one, le_rfl⟩
        · dsimp; refine Fin.lastCases (by simp) (fun i' => ?_) i
          simp only [Fin.lastCases_castSucc]
          rcases (threeKEquiv k).symm i' with ⟨blk, _⟩
          fin_cases blk
          · exact ⟨zero_le_one, le_rfl⟩
          · exact ⟨le_rfl, zero_le_one⟩
          · exact ⟨zero_le_one, le_rfl⟩ }
  -- Strict glued preference under h' for every cell j
  have hstrict : ∀ j : Fin k,
      eval h' (glue (dp.event j) (dp.util 1) (fun _ => α)) <
        eval h' (glue (dp.event j) (dp.util 0) (fun _ => α)) := fun j => by
    rw [heval_h', heval_h']
    apply div_lt_div_of_pos_right _ hα0
    -- Upper bound on y via row j.succ.succ: value = α * (α * v)
    have hy : eval h (glue Fset (glue (dp.event j) (dp.util 1) (fun _ => α)) (fun _ => α)) ≤
        α * (α * v) := by
      refine (eval_le_row h _ j.succ.succ).trans_eq ?_
      change evalRow (rows j.succ.succ) _ = α * (α * v)
      rw [heval_rs]
      have hz : glue Fset (glue (dp.event j) (dp.util 1) (fun _ => α)) (fun _ => α)
          ((threeKEquiv k (1, j)).castSucc) = 0 := by
        unfold glue DecisionProblem.event dp
        simp [hmem_F_cast]
      have hg : (∑ i : Fin k, if i ≠ j then
          glue Fset (glue (dp.event j) (dp.util 1) (fun _ => α)) (fun _ => α)
            ((threeKEquiv k (2, i)).castSucc) else 0) = ((k : ℝ) - 1) * α := by
        have hpt : (∑ i : Fin k, if i ≠ j then
            glue Fset (glue (dp.event j) (dp.util 1) (fun _ => α)) (fun _ => α)
              ((threeKEquiv k (2, i)).castSucc) else 0) =
            ∑ i : Fin k, if i ≠ j then α else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs with hij
          · unfold glue DecisionProblem.event dp; simp [hmem_F_cast, hij]
          · rfl
        rw [hpt, sum_ite_ne_const hk1]
      rw [hz, hg]; field_simp; ring
    -- Lower bound on x across all rows: ≥ α * ((k - 1) / k)
    have hx : α * (((k : ℝ) - 1) / (k : ℝ)) ≤
        eval h (glue Fset (glue (dp.event j) (dp.util 0) (fun _ => α)) (fun _ => α)) := by
      refine le_eval h _ fun idx => ?_
      refine Fin.cases ?_ (Fin.cases ?_ fun r => ?_) idx
      · change _ ≤ evalRow (rows 0) _
        rw [heval_r0]
        have hsum : (∑ i : Fin k,
            glue Fset (glue (dp.event j) (dp.util 0) (fun _ => α)) (fun _ => α)
              ((threeKEquiv k (0, i)).castSucc)) = ((k : ℝ) - 1) * α := by
          have hpt : (∑ i : Fin k,
              glue Fset (glue (dp.event j) (dp.util 0) (fun _ => α)) (fun _ => α)
                ((threeKEquiv k (0, i)).castSucc)) =
              ∑ i : Fin k, if i ≠ j then α else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            unfold glue DecisionProblem.event dp
            by_cases hij : i = j
            · subst hij; simp [hmem_F_cast]
            · simp [hmem_F_cast, hij]
          rw [hpt, sum_ite_ne_const hk1]
        rw [hsum]; ring_nf; exact le_rfl
      · change _ ≤ evalRow (rows (Fin.succ 0)) _
        rw [heval_r1]
        have hlast : glue Fset (glue (dp.event j) (dp.util 0) (fun _ => α)) (fun _ => α)
            (Fin.last (3 * k)) = α := by
          unfold glue; simp [hnmem_F_last]
        rw [hlast]
        have hc1 : ((k : ℝ) - 1) / (k : ℝ) ≤ 1 := by
          rw [div_le_one hk_pos]; linarith
        nlinarith
      · change _ ≤ evalRow (rows r.succ.succ) _
        rw [heval_rs]
        have hpt1 : α ≤ glue Fset (glue (dp.event j) (dp.util 0) (fun _ => α)) (fun _ => α)
            ((threeKEquiv k (1, r)).castSucc) := by
          unfold glue DecisionProblem.event dp
          simp only [hmem_F_cast, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and,
            Fin.lastCases_castSucc, Equiv.symm_apply_apply, Matrix.cons_val_zero]
          split_ifs <;> linarith
        have hpt2 : ((k : ℝ) - 1) * α ≤ ∑ i : Fin k, if i ≠ r then
            glue Fset (glue (dp.event j) (dp.util 0) (fun _ => α)) (fun _ => α)
              ((threeKEquiv k (2, i)).castSucc) else 0 := by
          rw [← sum_ite_ne_const hk1 r α]
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs with hir
          · unfold glue DecisionProblem.event dp
            simp only [hmem_F_cast, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and,
              Fin.lastCases_castSucc, Equiv.symm_apply_apply, Matrix.cons_val_zero]
            split_ifs <;> linarith
          · exact le_rfl
        have h1 : (1 - α * v) * α ≤ (1 - α * v) *
            glue Fset (glue (dp.event j) (dp.util 0) (fun _ => α)) (fun _ => α)
              ((threeKEquiv k (1, r)).castSucc) :=
          mul_le_mul_of_nonneg_left hpt1 (by linarith)
        have h2 : (α * v) / ((k : ℝ) - 1) * (((k : ℝ) - 1) * α) ≤
            (α * v) / ((k : ℝ) - 1) * (∑ i : Fin k, if i ≠ r then
              glue Fset (glue (dp.event j) (dp.util 0) (fun _ => α)) (fun _ => α)
                ((threeKEquiv k (2, i)).castSucc) else 0) :=
          mul_le_mul_of_nonneg_left hpt2 (div_nonneg (by positivity) hkm1_pos.le)
        have hident : (1 - α * v) * α + (α * v) / ((k : ℝ) - 1) * (((k : ℝ) - 1) * α) = α := by
          field_simp; ring
        have hc1 : ((k : ℝ) - 1) / (k : ℝ) ≤ 1 := by
          rw [div_le_one hk_pos]; linarith
        nlinarith
    have hlt : α * (α * v) < α * (((k : ℝ) - 1) / (k : ℝ)) := by
      have hαv_lt : α * v < ((k : ℝ) - 1) / (k : ℝ) := by
        have hmul : α * v0 ≤ ((k : ℝ) - 1) / (k : ℝ) := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) * α)).mp hv0_le_ratio
          rw [le_div_iff₀ hk_pos]
          nlinarith
        nlinarith
      exact mul_lt_mul_of_pos_left hαv_lt hα0
    linarith
  obtain ⟨hD_cells, hpref⟩ := strict_glue_to_twoAct_pref h' dp hstrict
  -- Compute V_alpha h' dp (fun _ => 0) = 0 and V_blind h' dp ≥ v
  have hx_val : V_alpha h' dp (fun _ => 0) = 0 := by
    unfold V_alpha
    have hp : dp.policyPayoff (fun _ => 0) = dp.util 0 := rfl
    rw [hp, heval_h']
    have hzero : eval h (glue Fset (dp.util 0) (fun _ => α)) = 0 := by
      apply le_antisymm
      · refine (eval_le_row h _ 0).trans_eq ?_
        change evalRow (rows 0) _ = 0
        rw [heval_r0]
        simp [glue, hmem_F_cast, dp]
      · exact eval_nonneg h fun i => by
          unfold glue; split_ifs
          · exact (dp.util_bounds 0 i).1
          · exact hα0.le
    rw [hzero, zero_div]
  have hy_val : v ≤ V_blind h' dp := by
    have hev : v ≤ eval h' (dp.util 1) := by
      rw [heval_h', le_div_iff₀ hα0]
      refine le_eval h _ fun idx => ?_
      refine Fin.cases ?_ (Fin.cases ?_ fun r => ?_) idx
      · change _ ≤ evalRow (rows 0) _
        rw [heval_r0]
        simp only [glue, hmem_F_cast, ↓reduceIte, dp, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Fin.lastCases_castSucc, Equiv.symm_apply_apply, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
        have : 1 / (k : ℝ) * (k : ℝ) = 1 := by field_simp
        nlinarith
      · change _ ≤ evalRow (rows (Fin.succ 0)) _
        rw [heval_r1]
        simp only [glue, hnmem_F_last, ↓reduceIte]
        nlinarith
      · change _ ≤ evalRow (rows r.succ.succ) _
        rw [heval_rs]
        simp only [glue, hmem_F_cast, ↓reduceIte, dp, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Fin.lastCases_castSucc, Equiv.symm_apply_apply, mul_zero, zero_add, sum_ite_ne_const hk1]
        have : α * v / ((k : ℝ) - 1) * (((k : ℝ) - 1) * 1) = α * v := by field_simp
        linarith
    exact hev.trans (Finset.le_sup' (fun a : Fin 2 => eval h' (dp.util a))
      (Finset.mem_univ (1 : Fin 2)))
  exact ⟨3 * k + 1, k + 2, 2, h, F, hDF, dp, hD_cells, fun _ => 0, hcrisp, hpref, by linarith⟩

/-- Part 4.2: Exact Post-Update Conservation Law, Upper Bound, and Sharpness across arbitrary
`t ≥ 1` sequential updates (`SeqUpdate`) from a crisp credal set (the sharpness clause quantifies
`n, r, m` existentially; the proof constructs a `(3k + 1)`-state witness). -/
theorem post_update_conservation_and_inconsistency {k t : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (∀ {n r : ℕ} (h : BasicInfra n r) (_ : IsCrisp h) (F : Fin t → Finset (Fin n))
        (h' : BasicInfra n r) (_ : SeqUpdate (fun _ => α) h F h') (idx : Fin r),
        α * rowMass (h'.rows idx) + (h'.rows idx).b = α * upperScale h' ∧
        α * upperScale h' ≤ 1) ∧
    (∀ {n r m : ℕ} (h : BasicInfra n r) (_ : IsCrisp h) (F : Fin t → Finset (Fin n))
        (h' : BasicInfra n r) (_ : SeqUpdate (fun _ => α) h F h')
        (dp : DecisionProblem n k m)
        (hD : ∀ j, 0 < updateWidth h' (dp.event j) (fun _ => α))
        (π : Fin k → Fin m)
        (_ : IsCondOpt h' dp α hD π),
        V_ex h' dp - V_alpha h' dp π ≤ min 1 (((k : ℝ) - 1) / ((k : ℝ) * α))) ∧
    (∀ {ε : ℝ}, 0 < ε →
        ∃ (n r m : ℕ) (h : BasicInfra n r) (F : Fin t → Finset (Fin n))
          (h' : BasicInfra n r)
          (dp : DecisionProblem n k m)
          (hD : ∀ j, 0 < updateWidth h' (dp.event j) (fun _ => α))
          (π : Fin k → Fin m),
          IsCrisp h ∧
          SeqUpdate (fun _ => α) h F h' ∧
          StrictCondPref h' dp α hD π ∧
          min 1 (((k : ℝ) - 1) / ((k : ℝ) * α)) - ε ≤
            V_blind h' dp - V_alpha h' dp π) := by
  have hg : ∀ {n : ℕ} (_ : Fin n), 0 ≤ α ∧ α ≤ 1 := fun _ => ⟨hα0.le, hα1⟩
  refine ⟨?_, ?_, ?_⟩
  · intro n r h hcrisp F h' hseq idx
    obtain ⟨hDF, rfl, _, _⟩ := (seqUpdate_eq_interEvents h F (fun _ => α) hg).1 h' hseq
    exact crisp_update_conservation hcrisp (interEvents F) hα0.le hα1 hDF idx
  · intro n r m h hcrisp F h' hseq dp hD π hopt
    obtain ⟨hDF, rfl, _, _⟩ := (seqUpdate_eq_interEvents h F (fun _ => α) hg).1 h' hseq
    have hcons : ∀ idx : Fin r,
        α * rowMass ((update h (interEvents F) (fun _ => α) hDF).rows idx) +
          ((update h (interEvents F) (fun _ => α) hDF).rows idx).b ≤ 1 := fun idx => by
      have hc := crisp_update_conservation hcrisp (interEvents F) hα0.le hα1 hDF idx
      linarith
    exact post_update_upper_of_conservation hk hα0 hα1 _ hcons dp hD π hopt
  · intro ε hε
    obtain ⟨n, r, m, h, F, hDF, dp, hD, π, hcrisp, hpref, hloss⟩ :=
      post_update_inconsistency_sharp hk ht hα0 hα1 hε
    obtain ⟨h_seq, hseq, heq, _, _⟩ := (seqUpdate_eq_interEvents h F (fun _ => α) hg).2 hDF
    rw [heq] at hseq
    exact ⟨n, r, m, h, F, update h (interEvents F) (fun _ => α) hDF, dp, hD, π, hcrisp, hseq, hpref, hloss⟩

/-- Supporting algebraic verification of the exact peak of the unit-scale minus crisp
dynamic-inconsistency gap across `α ∈ [0, 1]`: it is globally bounded by
`(k - 1)^2 / (k * (k^2 - k + 1))`, with equality if and only if `α = 1 / k`. -/
lemma unitScale_crisp_sep_peak {k : ℕ} (hk : 2 ≤ k) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    max (((k : ℝ) * (1 - α)) / ((k : ℝ) - ((k : ℝ) - 1) * α)) (1 - 1 / (k : ℝ)) -
        max (1 - α) (1 - 1 / (k : ℝ)) ≤
      (((k : ℝ) - 1) ^ 2) / ((k : ℝ) * ((k : ℝ) ^ 2 - (k : ℝ) + 1)) ∧
    (max (((k : ℝ) * (1 - α)) / ((k : ℝ) - ((k : ℝ) - 1) * α)) (1 - 1 / (k : ℝ)) -
        max (1 - α) (1 - 1 / (k : ℝ)) =
      (((k : ℝ) - 1) ^ 2) / ((k : ℝ) * ((k : ℝ) ^ 2 - (k : ℝ) + 1)) ↔ α = 1 / (k : ℝ)) := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
  have hd : (0 : ℝ) < (k : ℝ) - ((k : ℝ) - 1) * α := by nlinarith
  have hq : (0 : ℝ) < (k : ℝ) ^ 2 - (k : ℝ) + 1 := by nlinarith
  have hpeak_pos : 0 < (((k : ℝ) - 1) ^ 2) / ((k : ℝ) * ((k : ℝ) ^ 2 - (k : ℝ) + 1)) :=
    div_pos (by nlinarith) (mul_pos hk0 hq)
  by_cases hle : α ≤ 1 / (k : ℝ)
  · have hcrisp : max (1 - α) (1 - 1 / (k : ℝ)) = 1 - α :=
      max_eq_left (by linarith)
    have hunit : max (((k : ℝ) * (1 - α)) / ((k : ℝ) - ((k : ℝ) - 1) * α)) (1 - 1 / (k : ℝ)) =
        ((k : ℝ) * (1 - α)) / ((k : ℝ) - ((k : ℝ) - 1) * α) := by
      apply max_eq_left
      rw [le_div_iff₀ hd]
      have h1 : α ≤ (k : ℝ) / (2 * (k : ℝ) - 1) := by
        have : 1 / (k : ℝ) ≤ (k : ℝ) / (2 * (k : ℝ) - 1) := by
          rw [div_le_div_iff₀ hk0 (by linarith)]
          nlinarith
        linarith
      have h2 : α * (2 * (k : ℝ) - 1) ≤ (k : ℝ) :=
        (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (k : ℝ) - 1)).mp h1
      have h3 : (1 - 1 / (k : ℝ)) * ((k : ℝ) - ((k : ℝ) - 1) * α) =
          (((k : ℝ) - 1) / (k : ℝ)) * ((k : ℝ) - ((k : ℝ) - 1) * α) := by
        have : 1 - 1 / (k : ℝ) = ((k : ℝ) - 1) / (k : ℝ) := by
          rw [sub_div, div_self hk0.ne']
        rw [this]
      rw [h3, div_mul_eq_mul_div, div_le_iff₀ hk0]
      nlinarith
    rw [hcrisp, hunit]
    have hsub : ((k : ℝ) * (1 - α)) / ((k : ℝ) - ((k : ℝ) - 1) * α) - (1 - α) =
        (((k : ℝ) - 1) * α * (1 - α)) / ((k : ℝ) - ((k : ℝ) - 1) * α) := by
      rw [div_sub' hd.ne']
      congr 1; ring
    rw [hsub]
    have hka : (k : ℝ) * α ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hle hk0.le
      rwa [mul_one_div_cancel hk0.ne'] at this
    have hfac1 : 0 ≤ 1 - (k : ℝ) * α := by linarith
    have hfac2 : 0 < (k : ℝ) * ((k : ℝ) - 1) - ((k : ℝ) ^ 2 - (k : ℝ) + 1) * α := by
      have hmul : ((k : ℝ) ^ 2 - (k : ℝ) + 1) * α ≤ ((k : ℝ) ^ 2 - (k : ℝ) + 1) * (1 / (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hle hq.le
      have hcmp : ((k : ℝ) ^ 2 - (k : ℝ) + 1) * (1 / (k : ℝ)) < (k : ℝ) * ((k : ℝ) - 1) := by
        rw [mul_one_div, div_lt_iff₀ hk0]
        nlinarith
      linarith
    have hident : (((k : ℝ) - 1) ^ 2) * ((k : ℝ) - ((k : ℝ) - 1) * α) -
        (((k : ℝ) - 1) * α * (1 - α)) * ((k : ℝ) * ((k : ℝ) ^ 2 - (k : ℝ) + 1)) =
        ((k : ℝ) - 1) * (1 - (k : ℝ) * α) *
          ((k : ℝ) * ((k : ℝ) - 1) - ((k : ℝ) ^ 2 - (k : ℝ) + 1) * α) := by ring
    constructor
    · rw [div_le_div_iff₀ hd (mul_pos hk0 hq)]
      have hnn : 0 ≤ ((k : ℝ) - 1) * (1 - (k : ℝ) * α) *
          ((k : ℝ) * ((k : ℝ) - 1) - ((k : ℝ) ^ 2 - (k : ℝ) + 1) * α) :=
        mul_nonneg (mul_nonneg (by linarith) hfac1) hfac2.le
      linarith
    · rw [div_eq_div_iff hd.ne' (mul_pos hk0 hq).ne']
      constructor
      · intro heq
        have hzero : ((k : ℝ) - 1) * (1 - (k : ℝ) * α) *
            ((k : ℝ) * ((k : ℝ) - 1) - ((k : ℝ) ^ 2 - (k : ℝ) + 1) * α) = 0 := by linarith
        have hka1 : 1 - (k : ℝ) * α = 0 := by
          rcases mul_eq_zero.mp hzero with hleft | hright
          · rcases mul_eq_zero.mp hleft with hk1 | h1ka
            · linarith
            · exact h1ka
          · linarith
        have hmul1 : (k : ℝ) * α = 1 := by linarith
        exact (eq_div_iff hk0.ne').mpr (by linarith)
      · intro hαeq
        have hka1 : 1 - (k : ℝ) * α = 0 := by
          rw [hαeq, mul_one_div_cancel hk0.ne', sub_self]
        have hzero : ((k : ℝ) - 1) * (1 - (k : ℝ) * α) *
            ((k : ℝ) * ((k : ℝ) - 1) - ((k : ℝ) ^ 2 - (k : ℝ) + 1) * α) = 0 := by
          rw [hka1]; ring
        linarith
  · push Not at hle
    have hcrisp : max (1 - α) (1 - 1 / (k : ℝ)) = 1 - 1 / (k : ℝ) :=
      max_eq_right (by linarith)
    rw [hcrisp]
    by_cases hbranch : ((k : ℝ) * (1 - α)) / ((k : ℝ) - ((k : ℝ) - 1) * α) ≤ 1 - 1 / (k : ℝ)
    · rw [max_eq_right hbranch, sub_self]
      exact ⟨hpeak_pos.le, ⟨fun heq => by linarith, fun hαeq => by linarith⟩⟩
    · push Not at hbranch
      rw [max_eq_left hbranch.le]
      have h1k : 1 - 1 / (k : ℝ) = ((k : ℝ) - 1) / (k : ℝ) := by
        rw [sub_div, div_self hk0.ne']
      rw [h1k, div_sub_div _ _ hd.ne' hk0.ne']
      have hka : 1 < (k : ℝ) * α := by
        have := mul_lt_mul_of_pos_left hle hk0
        rwa [mul_one_div_cancel hk0.ne'] at this
      have hident : (((k : ℝ) - 1) ^ 2) * (((k : ℝ) - ((k : ℝ) - 1) * α) * (k : ℝ)) -
          (((k : ℝ) * (1 - α)) * (k : ℝ) - ((k : ℝ) - ((k : ℝ) - 1) * α) * ((k : ℝ) - 1)) *
            ((k : ℝ) * ((k : ℝ) ^ 2 - (k : ℝ) + 1)) =
          (k : ℝ) ^ 3 * ((k : ℝ) * α - 1) := by ring
      have hpos : 0 < (k : ℝ) ^ 3 * ((k : ℝ) * α - 1) :=
        mul_pos (pow_pos hk0 3) (by linarith)
      have hlt : (((k : ℝ) * (1 - α)) * (k : ℝ) -
            ((k : ℝ) - ((k : ℝ) - 1) * α) * ((k : ℝ) - 1)) /
            (((k : ℝ) - ((k : ℝ) - 1) * α) * (k : ℝ)) <
          (((k : ℝ) - 1) ^ 2) / ((k : ℝ) * ((k : ℝ) ^ 2 - (k : ℝ) + 1)) := by
        rw [div_lt_div_iff₀ (mul_pos hd hk0) (mul_pos hk0 hq)]
        linarith
      exact ⟨hlt.le, ⟨fun heq => by linarith, fun hαeq => by linarith⟩⟩

/-- Supporting algebraic verification of the exact strict-improvement domain of the
post-update conservation law over directly substituting `L = 1 / α` into the unified
scale-`L` bound: conservation is always at least as tight, and strictly tighter if and
only if `k = 2` and `1 / 2 < α < 2 / 3`. -/
lemma post_update_strict_improvement_iff {k : ℕ} (hk : 2 ≤ k) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) :
    min 1 (((k : ℝ) - 1) / ((k : ℝ) * α)) ≤
      min 1 (max (((k : ℝ) * (1 - α) + α * ((k : ℝ) - 1) * (1 / α - 1)) /
          ((k : ℝ) - ((k : ℝ) - 1) * α))
        ((((k : ℝ) - 1) / (k : ℝ)) * (1 / α))) ∧
    (min 1 (((k : ℝ) - 1) / ((k : ℝ) * α)) <
      min 1 (max (((k : ℝ) * (1 - α) + α * ((k : ℝ) - 1) * (1 / α - 1)) /
          ((k : ℝ) - ((k : ℝ) - 1) * α))
        ((((k : ℝ) - 1) / (k : ℝ)) * (1 / α))) ↔
      k = 2 ∧ 1 / 2 < α ∧ α < 2 / 3) := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
  have hd : (0 : ℝ) < (k : ℝ) - ((k : ℝ) - 1) * α := by nlinarith
  have hH2_eq : (((k : ℝ) - 1) / (k : ℝ)) * (1 / α) = ((k : ℝ) - 1) / ((k : ℝ) * α) := by
    field_simp
  rw [hH2_eq]
  have hH1_simpl : ((k : ℝ) * (1 - α) + α * ((k : ℝ) - 1) * (1 / α - 1)) /
      ((k : ℝ) - ((k : ℝ) - 1) * α) =
      (2 * (k : ℝ) - 1) * (1 - α) / ((k : ℝ) - ((k : ℝ) - 1) * α) := by
    have hαne : α ≠ 0 := hα0.ne'
    congr 1; field_simp; ring
  rw [hH1_simpl]
  set P := ((k : ℝ) - 1) / ((k : ℝ) * α)
  set H1 := (2 * (k : ℝ) - 1) * (1 - α) / ((k : ℝ) - ((k : ℝ) - 1) * α)
  have hle : min 1 P ≤ min 1 (max H1 P) :=
    min_le_min le_rfl (le_max_right H1 P)
  refine ⟨hle, ?_⟩
  have hdiff : H1 - P =
      ((k : ℝ) * α - ((k : ℝ) - 1)) * ((k : ℝ) - (2 * (k : ℝ) - 1) * α) /
        (((k : ℝ) - ((k : ℝ) - 1) * α) * ((k : ℝ) * α)) := by
    dsimp only [H1, P]
    have hka_ne : (k : ℝ) * α ≠ 0 := (mul_pos hk0 hα0).ne'
    rw [div_sub_div _ _ hd.ne' hka_ne]
    congr 1; ring
  constructor
  · intro hlt
    have hP_lt1 : P < 1 := by
      by_contra hge
      push Not at hge
      have h1 : min 1 P = 1 := min_eq_left hge
      have h2 : min 1 (max H1 P) = 1 := min_eq_left (hge.trans (le_max_right H1 P))
      linarith
    have hP_lt_H1 : P < H1 := by
      by_contra hle'
      push Not at hle'
      rw [max_eq_right hle'] at hlt
      exact lt_irrefl _ hlt
    have hka_gt : (k : ℝ) - 1 < (k : ℝ) * α := by
      dsimp only [P] at hP_lt1
      rwa [div_lt_one (mul_pos hk0 hα0)] at hP_lt1
    have hprod_pos : 0 < ((k : ℝ) * α - ((k : ℝ) - 1)) * ((k : ℝ) - (2 * (k : ℝ) - 1) * α) := by
      have hpos : 0 < H1 - P := sub_pos.mpr hP_lt_H1
      rw [hdiff, div_pos_iff] at hpos
      have hden : 0 < ((k : ℝ) - ((k : ℝ) - 1) * α) * ((k : ℝ) * α) :=
        mul_pos hd (mul_pos hk0 hα0)
      rcases hpos with ⟨hnum, _⟩ | ⟨_, hden_neg⟩
      · exact hnum
      · linarith
    have h2_pos : 0 < (k : ℝ) - (2 * (k : ℝ) - 1) * α := by
      nlinarith
    have hk_lt3 : (k : ℝ) < 3 := by nlinarith
    have hk_eq2 : k = 2 := by
      have : k < 3 := by exact_mod_cast hk_lt3
      omega
    subst hk_eq2
    norm_num at hka_gt h2_pos
    exact ⟨rfl, by linarith, by linarith⟩
  · rintro ⟨rfl, hlo, hhi⟩
    have hP_lt1 : P < 1 := by
      dsimp only [P]
      rw [div_lt_one (by norm_num; linarith)]
      norm_num; linarith
    have hP_lt_H1 : P < H1 := by
      have hpos : 0 < H1 - P := by
        rw [hdiff]
        apply div_pos
        · norm_num; nlinarith
        · exact mul_pos hd (by norm_num; linarith)
      linarith
    rw [min_eq_right hP_lt1.le]
    exact lt_min hP_lt1 (lt_max_of_lt_left hP_lt_H1)

end InfraBayesianUpdateUniqueness
