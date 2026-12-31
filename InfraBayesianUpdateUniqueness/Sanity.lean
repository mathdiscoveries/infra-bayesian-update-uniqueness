/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import InfraBayesianUpdateUniqueness
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Sanity Tests and Hypothesis-Satisfiability Witnesses (`InfraBayesianUpdateUniqueness.Sanity`)

Affirmative and negative unit tests for every public definition in `Challenge.lean`, plus
explicit hypothesis-satisfiability witnesses for every binder-bearing compared theorem in `Challenge.lean`.
-/

@[expose] public section

namespace InfraBayesianUpdateUniqueness.Sanity

open InfraBayesianUpdateUniqueness

/-! ### Reusable concrete fixtures -/

/-- Single-row crisp infradistribution on `Fin 2` with uniform probability vector `(1/2, 1/2)`
and zero offset. -/
noncomputable def uniformTwo : BasicInfra 2 1 where
  rows := fun _ => ⟨![1 / 2, 1 / 2], 0⟩
  rows_pos := Nat.zero_lt_one
  m_nonneg := fun _ i => by fin_cases i <;> norm_num
  b_nonneg := fun _ => le_rfl
  norm_zero := by
    apply le_antisymm
    · exact (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 1))).trans_eq (by simp [evalRow])
    · exact Finset.le_inf' _ _ fun _ _ => by simp [evalRow]
  norm_one := by
    apply le_antisymm
    · exact (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 1))).trans_eq
        (by simp [evalRow, Fin.sum_univ_two]; norm_num)
    · exact Finset.le_inf' _ _ fun _ _ => by simp [evalRow, Fin.sum_univ_two]; norm_num

/-- Non-crisp unit-scale basic infradistribution on `Fin 2`:
row 0 = `((1/2, 0), 1/2)` (offset `b = 1/2 > 0`, scale `1`),
row 1 = `((1, 0), 0)` (offset `b = 0`, scale `1`). -/
noncomputable def unitScaleNonCrispTwo : BasicInfra 2 2 where
  rows := ![⟨![1 / 2, 0], 1 / 2⟩, ⟨![1, 0], 0⟩]
  rows_pos := Nat.zero_lt_two
  m_nonneg := fun idx i => by fin_cases idx <;> fin_cases i <;> norm_num
  b_nonneg := fun idx => by fin_cases idx <;> norm_num
  norm_zero := by
    apply le_antisymm
    · exact (Finset.inf'_le _ (Finset.mem_univ (1 : Fin 2))).trans_eq (by simp [evalRow])
    · refine Finset.le_inf' _ _ fun idx _ => ?_
      fin_cases idx
      · simp [evalRow]
      · simp [evalRow]
  norm_one := by
    apply le_antisymm
    · exact (Finset.inf'_le _ (Finset.mem_univ (1 : Fin 2))).trans_eq
        (by simp [evalRow, Fin.sum_univ_two])
    · refine Finset.le_inf' _ _ fun idx _ => ?_
      fin_cases idx
      · simp [evalRow, Fin.sum_univ_two]; norm_num
      · simp [evalRow, Fin.sum_univ_two]

/-- Two-state two-cell decision problem with constant acts `0` and `1`. -/
def simpleDP : DecisionProblem 2 2 2 where
  cell := fun i => i
  acts_pos := Nat.zero_lt_two
  util := ![fun _ => 0, fun _ => 1]
  util_bounds := fun a i => by fin_cases a <;> simp

lemma uniformTwo_isCrisp : IsCrisp uniformTwo := fun idx => by
  refine ⟨rfl, ?_⟩
  simp [uniformTwo, rowMass, Fin.sum_univ_two]
  norm_num

lemma uniformTwo_width_pos (j : Fin 2) :
    0 < updateWidth uniformTwo (simpleDP.event j) (fun _ => 1 / 2) := by
  have hW := crisp_updateWidth uniformTwo_isCrisp (simpleDP.event j)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hm : ∀ idx : Fin 1, eventMass (uniformTwo.rows idx) (simpleDP.event j) = 1 / 2 := fun _ => by
    have hev : simpleDP.event j = {j} := by
      unfold DecisionProblem.event simpleDP; fin_cases j <;> decide
    rw [hev]
    fin_cases j <;> simp [uniformTwo, eventMass]
  have hlo : lowerEventProb uniformTwo (simpleDP.event j) = 1 / 2 := by
    apply le_antisymm
    · exact (lowerEventProb_le_eventMass uniformTwo 0 _).trans_eq (hm 0)
    · exact Finset.le_inf' _ _ fun idx _ => (hm idx).ge
  have hhi : upperEventProb uniformTwo (simpleDP.event j) = 1 / 2 := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun idx _ => (hm idx).le
    · exact (hm 0).symm.le.trans (eventMass_le_upperEventProb uniformTwo 0 _)
  rw [hW, hlo, hhi]
  norm_num

lemma uniformTwo_width_zero_pos (j : Fin 2) :
    0 < updateWidth uniformTwo (simpleDP.event j) (fun _ => 0) := by
  have hW := crisp_updateWidth uniformTwo_isCrisp (simpleDP.event j) le_rfl zero_le_one
  have hm : ∀ idx : Fin 1, eventMass (uniformTwo.rows idx) (simpleDP.event j) = 1 / 2 := fun _ => by
    have hev : simpleDP.event j = {j} := by
      unfold DecisionProblem.event simpleDP; fin_cases j <;> decide
    rw [hev]
    fin_cases j <;> simp [uniformTwo, eventMass]
  have hlo : lowerEventProb uniformTwo (simpleDP.event j) = 1 / 2 := by
    apply le_antisymm
    · exact (lowerEventProb_le_eventMass uniformTwo 0 _).trans_eq (hm 0)
    · exact Finset.le_inf' _ _ fun idx _ => (hm idx).ge
  rw [hW, hlo]
  norm_num

/-! ### 1. Affirmative & negative tests for every public definition -/

theorem evalRow_and_scale_affirmative :
    evalRow (⟨![1 / 2, 1 / 2], 0⟩ : AMeasure 2) ![0, 1] = 1 / 2 ∧
    rowMass (⟨![1 / 2, 1 / 2], 0⟩ : AMeasure 2) = 1 ∧
    rowScale (⟨![1 / 2, 0], 1 / 2⟩ : AMeasure 2) = 1 ∧
    eventMass (⟨![1 / 2, 1 / 2], 0⟩ : AMeasure 2) {0} = 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [evalRow, Fin.sum_univ_two]
  · simp [rowMass, Fin.sum_univ_two]; norm_num
  · simp [rowScale, Fin.sum_univ_two]; norm_num
  · simp [eventMass]

theorem evalRow_negative :
    evalRow (⟨![1 / 2, 1 / 2], 0⟩ : AMeasure 2) ![0, 1] ≠ 1 := by
  simp [evalRow, Fin.sum_univ_two]

theorem isCrisp_affirmative_and_negative :
    IsCrisp uniformTwo ∧ ¬ IsCrisp unitScaleNonCrispTwo := by
  refine ⟨uniformTwo_isCrisp, fun hc => ?_⟩
  have h0 := (hc 0).1
  simp [unitScaleNonCrispTwo] at h0

theorem isUnitScale_affirmative_and_negative :
    IsUnitScale unitScaleNonCrispTwo ∧
    ∃ (h : BasicInfra 2 2) (F : Finset (Fin 2)) (hD : 0 < updateWidth h F (fun _ => 0)),
      ¬ IsUnitScale (update h F (fun _ => 0) hD) := by
  refine ⟨fun idx => ?_, ?_⟩
  · fin_cases idx
    · simp [unitScaleNonCrispTwo, rowScale, Fin.sum_univ_two]; norm_num
    · simp [unitScaleNonCrispTwo, rowScale, Fin.sum_univ_two]
  · obtain ⟨h, F, hD, _, _, _, hsc, _, _⟩ := alpha_zero_scale_drop_and_attainment.1
    refine ⟨h, F, hD, fun hu => ?_⟩
    have hle := (isUnitScale_iff_upperScale_le_one _).mp hu
    linarith

theorem eval_and_upperScale_tests :
    eval uniformTwo ![0, 1] = 1 / 2 ∧
    eval uniformTwo ![0, 1] ≠ 0 ∧
    upperScale uniformTwo = 1 ∧
    upperScale uniformTwo ≠ 2 := by
  have hev : eval uniformTwo ![0, 1] = 1 / 2 := by
    apply le_antisymm
    · exact (eval_le_row uniformTwo _ 0).trans_eq (by simp [uniformTwo, evalRow, Fin.sum_univ_two])
    · exact le_eval uniformTwo _ fun _ => by simp [uniformTwo, evalRow, Fin.sum_univ_two]
  have hsc : upperScale uniformTwo = 1 :=
    le_antisymm ((isUnitScale_iff_upperScale_le_one uniformTwo).mp
      (isCrisp_imp_isUnitScale uniformTwo_isCrisp)) (one_le_upperScale uniformTwo)
  exact ⟨hev, by rw [hev]; norm_num, hsc, by rw [hsc]; norm_num⟩

theorem represents_affirmative_and_negative :
    Represents uniformTwo uniformTwo ∧ ¬ Represents uniformTwo unitScaleNonCrispTwo := by
  refine ⟨Represents.refl uniformTwo, fun hrep => ?_⟩
  have h01 := hrep ![0, 1] (fun i => by fin_cases i <;> norm_num)
  have h1 : eval uniformTwo ![0, 1] = 1 / 2 := eval_and_upperScale_tests.1
  have h2 : eval unitScaleNonCrispTwo ![0, 1] = 0 := by
    apply le_antisymm
    · exact (eval_le_row unitScaleNonCrispTwo _ 1).trans_eq
        (by simp [unitScaleNonCrispTwo, evalRow, Fin.sum_univ_two])
    · exact eval_nonneg unitScaleNonCrispTwo fun i => by fin_cases i <;> norm_num
  linarith

theorem glue_and_interEvents_tests :
    glue ({0} : Finset (Fin 2)) ![1, 1] ![0, 0] 0 = 1 ∧
    glue ({0} : Finset (Fin 2)) ![1, 1] ![0, 0] 1 = 0 ∧
    interEvents (n := 2) (t := 2) ![{0}, {0, 1}] = {0} ∧
    interEvents (n := 2) (t := 2) ![{0}, {1}] = ∅ := by
  refine ⟨by simp [glue], by simp [glue], ?_, ?_⟩
  · ext i; fin_cases i <;> simp [interEvents]
  · ext i; fin_cases i <;> simp [interEvents]

theorem updateWidth_and_update_tests :
    updateWidth uniformTwo {0} (fun _ => 1 / 2) = 1 / 2 ∧
    updateWidth uniformTwo ∅ (fun _ => 1 / 2) = 0 ∧
    (∀ hD : 0 < updateWidth uniformTwo {0} (fun _ => 1 / 2),
      eval (update uniformTwo {0} (fun _ => 1 / 2) hD) ![1, 0] = 1) := by
  have hW : updateWidth uniformTwo {0} (fun _ => 1 / 2) = 1 / 2 := by
    have h1 := crisp_updateWidth uniformTwo_isCrisp ({0} : Finset (Fin 2))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    have hlo : lowerEventProb uniformTwo {0} = 1 / 2 := by
      apply le_antisymm
      · exact (lowerEventProb_le_eventMass uniformTwo 0 _).trans_eq (by simp [uniformTwo, eventMass])
      · exact Finset.le_inf' _ _ fun _ _ => by simp [uniformTwo, eventMass]
    have hhi : upperEventProb uniformTwo {0} = 1 / 2 := by
      apply le_antisymm
      · exact Finset.sup'_le _ _ fun _ _ => by simp [uniformTwo, eventMass]
      · exact (by simp [uniformTwo, eventMass] : (1 / 2 : ℝ) ≤ _).trans
          (eventMass_le_upperEventProb uniformTwo 0 _)
    rw [h1, hlo, hhi]; norm_num
  have hWe : updateWidth uniformTwo ∅ (fun _ => 1 / 2) = 0 := by
    unfold updateWidth
    have h0 : glue (∅ : Finset (Fin 2)) (fun _ => (1 : ℝ)) (fun _ => 1 / 2) =
        glue (∅ : Finset (Fin 2)) (fun _ => (0 : ℝ)) (fun _ => 1 / 2) := by
      funext i; simp [glue]
    rw [h0, sub_self]
  refine ⟨hW, hWe, fun hD => ?_⟩
  rw [eval_update, hW]
  have hgl1 : eval uniformTwo (glue {0} ![1, 0] (fun _ => 1 / 2)) = 3 / 4 := by
    apply le_antisymm
    · exact (eval_le_row uniformTwo _ 0).trans_eq
        (by simp [uniformTwo, evalRow, glue, Fin.sum_univ_two]; norm_num)
    · exact le_eval uniformTwo _ fun _ => by
        simp [uniformTwo, evalRow, glue, Fin.sum_univ_two]; norm_num
  have hgl0 : eval uniformTwo (glue {0} (fun _ => 0) (fun _ => 1 / 2)) = 1 / 4 := by
    apply le_antisymm
    · exact (eval_le_row uniformTwo _ 0).trans_eq
        (by simp [uniformTwo, evalRow, glue, Fin.sum_univ_two]; norm_num)
    · exact le_eval uniformTwo _ fun _ => by
        simp [uniformTwo, evalRow, glue, Fin.sum_univ_two]; norm_num
  rw [hgl1, hgl0]; norm_num

theorem values_and_condOpt_tests :
    V_ex uniformTwo simpleDP = 1 ∧
    V_blind uniformTwo simpleDP = 1 ∧
    V_alpha uniformTwo simpleDP (fun _ => 0) = 0 ∧
    V_alpha uniformTwo simpleDP (fun _ => 1) = 1 ∧
    StrictCondPref uniformTwo simpleDP (1 / 2) uniformTwo_width_pos (fun _ => 1) ∧
    ¬ IsCondOpt uniformTwo simpleDP (1 / 2) uniformTwo_width_pos (fun _ => 0) := by
  have hVa0 : V_alpha uniformTwo simpleDP (fun _ => 0) = 0 := by
    unfold V_alpha
    have hp : simpleDP.policyPayoff (fun _ => 0) = fun _ => 0 := by
      funext i; simp [DecisionProblem.policyPayoff, simpleDP]
    rw [hp, eval_zero]
  have hVa1 : V_alpha uniformTwo simpleDP (fun _ => 1) = 1 := by
    unfold V_alpha
    have hp : simpleDP.policyPayoff (fun _ => 1) = fun _ => 1 := by
      funext i; simp [DecisionProblem.policyPayoff, simpleDP]
    rw [hp, eval_one]
  have hVb : V_blind uniformTwo simpleDP = 1 := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun a _ => eval_le_one uniformTwo fun i => (simpleDP.util_bounds a i).2
    · have hu1 : simpleDP.util 1 = fun _ => 1 := by funext i; simp [simpleDP]
      have h1 : eval uniformTwo (simpleDP.util 1) = 1 := by rw [hu1, eval_one]
      rw [← h1]
      exact Finset.le_sup' (fun a : Fin 2 => eval uniformTwo (simpleDP.util a)) (Finset.mem_univ 1)
  have hVex : V_ex uniformTwo simpleDP = 1 :=
    le_antisymm (V_ex_le_one uniformTwo simpleDP) (hVb.symm.le.trans (V_blind_le_V_ex uniformTwo simpleDP))
  have hstrict : StrictCondPref uniformTwo simpleDP (1 / 2) uniformTwo_width_pos (fun _ => 1) := by
    intro j a ha
    have hu0 : simpleDP.util 0 = fun _ => 0 := by funext i; simp [simpleDP]
    have hu1 : simpleDP.util 1 = fun _ => 1 := by funext i; simp [simpleDP]
    fin_cases a
    · change eval (update uniformTwo (simpleDP.event j) (fun _ => 1 / 2) _) (simpleDP.util 0) <
        eval (update uniformTwo (simpleDP.event j) (fun _ => 1 / 2) _) (simpleDP.util 1)
      rw [hu0, hu1, eval_zero, eval_one]
      norm_num
    · exact absurd rfl ha
  have hnot : ¬ IsCondOpt uniformTwo simpleDP (1 / 2) uniformTwo_width_pos (fun _ => 0) := by
    intro hopt
    have h01 := hopt 0 1
    have hlt := hstrict 0 0 (by decide)
    linarith
  exact ⟨hVex, hVb, hVa0, hVa1, hstrict, hnot⟩

theorem gbr_and_mlu_tests :
    gbrEval uniformTwo {0} ![1, 0] = 1 ∧
    mluEval uniformTwo {0} ![1, 0] = 1 ∧
    gbrEval uniformTwo {0} ![0, 1] = 0 ∧
    mluEval uniformTwo {0} ![0, 1] = 0 := by
  have hce1 : ∀ idx : Fin 1, condExp (uniformTwo.rows idx) {0} ![1, 0] = 1 := fun _ => by
    simp [condExp, uniformTwo, eventMass]
  have hce0 : ∀ idx : Fin 1, condExp (uniformTwo.rows idx) {0} ![0, 1] = 0 := fun _ => by
    simp [condExp, uniformTwo, eventMass]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply le_antisymm
    · exact (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 1))).trans_eq (hce1 0)
    · exact Finset.le_inf' _ _ fun idx _ => (hce1 idx).ge
  · apply le_antisymm
    · have h0mem : (0 : Fin 1) ∈ Finset.univ.filter
          (fun idx : Fin 1 => eventMass (uniformTwo.rows idx) {0} = upperEventProb uniformTwo {0}) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        apply le_antisymm (eventMass_le_upperEventProb uniformTwo 0 _)
        exact Finset.sup'_le _ _ fun idx _ => by fin_cases idx; exact le_rfl
      exact (Finset.inf'_le _ h0mem).trans_eq (hce1 0)
    · exact Finset.le_inf' _ _ fun idx _ => (hce1 idx).ge
  · apply le_antisymm
    · exact (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 1))).trans_eq (hce0 0)
    · exact Finset.le_inf' _ _ fun idx _ => (hce0 idx).ge
  · apply le_antisymm
    · have h0mem : (0 : Fin 1) ∈ Finset.univ.filter
          (fun idx : Fin 1 => eventMass (uniformTwo.rows idx) {0} = upperEventProb uniformTwo {0}) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        apply le_antisymm (eventMass_le_upperEventProb uniformTwo 0 _)
        exact Finset.sup'_le _ _ fun idx _ => by fin_cases idx; exact le_rfl
      exact (Finset.inf'_le _ h0mem).trans_eq (hce0 0)
    · exact Finset.le_inf' _ _ fun idx _ => (hce0 idx).ge

/-! ### 1b. Standalone affirmative and negative tests for every public definition -/

lemma uniformTwo_zero_width_pos : 0 < updateWidth uniformTwo {0} (fun _ => 1 / 2) := by
  rw [updateWidth_and_update_tests.1]; norm_num

theorem rowMass_neg : rowMass (⟨![1 / 2, 1 / 2], 0⟩ : AMeasure 2) ≠ 0 := by
  rw [evalRow_and_scale_affirmative.2.1]; norm_num

theorem rowScale_neg : rowScale (⟨![1 / 2, 0], 1 / 2⟩ : AMeasure 2) ≠ 0 := by
  rw [evalRow_and_scale_affirmative.2.2.1]; norm_num

theorem eventMass_neg : eventMass (⟨![1 / 2, 1 / 2], 0⟩ : AMeasure 2) {0} ≠ 1 := by
  rw [evalRow_and_scale_affirmative.2.2.2]; norm_num

theorem evalRows_pos : evalRows uniformTwo.rows uniformTwo.rows_pos ![0, 1] = 1 / 2 :=
  eval_and_upperScale_tests.1

theorem evalRows_neg : evalRows uniformTwo.rows uniformTwo.rows_pos ![0, 1] ≠ 0 :=
  eval_and_upperScale_tests.2.1

theorem basicInfra_zero_states_false : BasicInfra 0 1 → False := fun h => by
  have h0 := h.norm_zero
  have h1 := h.norm_one
  have heq : evalRows h.rows h.rows_pos (fun _ => 0) =
      evalRows h.rows h.rows_pos (fun _ => 1) := by
    unfold evalRows evalRow
    simp
  linarith

theorem decisionProblem_zero_acts_false : DecisionProblem 2 2 0 → False := fun dp =>
  Nat.not_lt_zero 0 dp.acts_pos

theorem eval_neg : eval uniformTwo ![0, 1] ≠ 0 :=
  eval_and_upperScale_tests.2.1

theorem upperScale_neg : upperScale uniformTwo ≠ 2 :=
  eval_and_upperScale_tests.2.2.2

theorem represents_neg : ¬ Represents uniformTwo unitScaleNonCrispTwo :=
  represents_affirmative_and_negative.2

theorem isCrisp_neg : ¬ IsCrisp unitScaleNonCrispTwo :=
  isCrisp_affirmative_and_negative.2

theorem isUnitScale_neg :
    ¬ (∀ (h : BasicInfra 2 2) (F : Finset (Fin 2))
        (hD : 0 < updateWidth h F (fun _ => 0)), IsUnitScale (update h F (fun _ => 0) hD)) := by
  intro hall
  obtain ⟨h, F, hD, hnot⟩ := isUnitScale_affirmative_and_negative.2
  exact hnot (hall h F hD)

theorem glue_neg : glue ({0} : Finset (Fin 2)) ![1, 1] ![0, 0] 1 ≠ 1 := by
  rw [glue_and_interEvents_tests.2.1]; norm_num

theorem lowerEventProb_pos : lowerEventProb uniformTwo {0} = 1 / 2 := by
  apply le_antisymm
  · exact (lowerEventProb_le_eventMass uniformTwo 0 _).trans_eq (by simp [uniformTwo, eventMass])
  · exact Finset.le_inf' _ _ fun _ _ => by simp [uniformTwo, eventMass]

theorem lowerEventProb_neg : lowerEventProb uniformTwo {0} ≠ 1 := by
  rw [lowerEventProb_pos]; norm_num

theorem upperEventProb_pos : upperEventProb uniformTwo {0} = 1 / 2 := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun _ _ => by simp [uniformTwo, eventMass]
  · exact (by simp [uniformTwo, eventMass] : (1 / 2 : ℝ) ≤ _).trans
      (eventMass_le_upperEventProb uniformTwo 0 _)

theorem upperEventProb_neg : upperEventProb uniformTwo {0} ≠ 1 := by
  rw [upperEventProb_pos]; norm_num

theorem interEvents_neg : interEvents (n := 2) (t := 2) ![{0}, {1}] ≠ {0} := by
  rw [glue_and_interEvents_tests.2.2.2]
  decide

theorem updateWidth_neg : updateWidth uniformTwo {0} (fun _ => 1 / 2) ≠ 0 := by
  rw [updateWidth_and_update_tests.1]; norm_num

theorem updateRows_pos : (updateRows uniformTwo {0} (fun _ => 1 / 2) 0).m 0 = 1 := by
  dsimp only [updateRows]
  rw [updateWidth_and_update_tests.1]
  simp [uniformTwo]

theorem updateRows_neg : (updateRows uniformTwo {0} (fun _ => 1 / 2) 0).m 1 ≠ 1 := by
  dsimp only [updateRows]
  simp

theorem update_neg :
    eval (update uniformTwo {0} (fun _ => 1 / 2) uniformTwo_zero_width_pos) ![1, 0] ≠ 0 := by
  rw [updateWidth_and_update_tests.2.2 uniformTwo_zero_width_pos]; norm_num

theorem decisionProblem_event_neg : DecisionProblem.event simpleDP 0 ≠ {1} := by
  unfold DecisionProblem.event simpleDP; decide

theorem decisionProblem_policyPayoff_pos :
    DecisionProblem.policyPayoff simpleDP (fun _ => 1) 0 = 1 := by
  simp [DecisionProblem.policyPayoff, simpleDP]

theorem decisionProblem_policyPayoff_neg :
    DecisionProblem.policyPayoff simpleDP (fun _ => 0) 0 ≠ 1 := by
  simp [DecisionProblem.policyPayoff, simpleDP]

theorem V_ex_neg : V_ex uniformTwo simpleDP ≠ 0 := by
  rw [values_and_condOpt_tests.1]; norm_num

theorem V_blind_neg : V_blind uniformTwo simpleDP ≠ 0 := by
  rw [values_and_condOpt_tests.2.1]; norm_num

theorem V_alpha_neg : V_alpha uniformTwo simpleDP (fun _ => 0) ≠ 1 := by
  rw [values_and_condOpt_tests.2.2.1]; norm_num

theorem isCondOpt_neg :
    ¬ IsCondOpt uniformTwo simpleDP (1 / 2) uniformTwo_width_pos (fun _ => 0) :=
  values_and_condOpt_tests.2.2.2.2.2

theorem strictCondPref_neg :
    ¬ StrictCondPref uniformTwo simpleDP (1 / 2) uniformTwo_width_pos (fun _ => 0) :=
  fun h => isCondOpt_neg h.isCondOpt

theorem condExp_pos : condExp (uniformTwo.rows 0) {0} ![1, 0] = 1 := by
  simp [condExp, uniformTwo, eventMass]

theorem condExp_neg : condExp (uniformTwo.rows 0) {0} ![1, 0] ≠ 0 := by
  rw [condExp_pos]; norm_num

theorem gbrEval_neg : gbrEval uniformTwo {0} ![1, 0] ≠ 0 := by
  rw [gbr_and_mlu_tests.1]; norm_num

theorem mluEval_neg : mluEval uniformTwo {0} ![1, 0] ≠ 0 := by
  rw [gbr_and_mlu_tests.2.1]; norm_num

theorem seqUpdate_pos :
    SeqUpdate (fun _ => (1 / 2 : ℝ)) uniformTwo (Fin.elim0 : Fin 0 → Finset (Fin 2)) uniformTwo :=
  SeqUpdate.nil uniformTwo Fin.elim0

theorem seqUpdate_neg :
    ¬ ∃ h_out : BasicInfra 2 1,
        SeqUpdate (fun _ => (1 / 2 : ℝ)) uniformTwo (fun _ : Fin 1 => (∅ : Finset (Fin 2))) h_out := by
  rintro ⟨h_out, hseq⟩
  obtain ⟨hD, _⟩ := seqUpdate_to_interEvents hseq
  have hemp : interEvents (fun _ : Fin 1 => (∅ : Finset (Fin 2))) = ∅ := by
    ext i; simp [interEvents]
  rw [hemp] at hD
  have hzero : updateWidth uniformTwo (∅ : Finset (Fin 2)) (fun _ => (1 / 2 : ℝ)) = 0 := by
    unfold updateWidth glue
    simp
  linarith

/-! ### 2. Hypothesis-satisfiability witnesses for all binder-bearing compared theorems -/

theorem crisp_dynamic_inconsistency_upper_nonvacuous :
    ∃ (n r k m : ℕ) (_ : 2 ≤ k) (α : ℝ) (_ : 0 ≤ α) (_ : α ≤ 1)
      (h : BasicInfra n r) (_ : IsCrisp h) (dp : DecisionProblem n k m)
      (hD : ∀ j, 0 < updateWidth h (dp.event j) (fun _ => α))
      (π : Fin k → Fin m) (_ : IsCondOpt h dp α hD π), True :=
  ⟨2, 1, 2, 2, le_rfl, 1 / 2, by norm_num, by norm_num, uniformTwo, uniformTwo_isCrisp,
    simpleDP, uniformTwo_width_pos, fun _ => 1, values_and_condOpt_tests.2.2.2.2.1.isCondOpt, trivial⟩

theorem crisp_dynamic_inconsistency_sharp_nonvacuous :
    ∃ (k : ℕ) (_ : 2 ≤ k) (α : ℝ) (_ : 0 ≤ α) (_ : α ≤ 1) (ε : ℝ) (_ : 0 < ε), True :=
  ⟨2, le_rfl, 1 / 2, by norm_num, by norm_num, 1 / 10, by norm_num, trivial⟩

theorem gbr_and_mlu_total_collapse_nonvacuous :
    ∃ (k : ℕ) (_ : 2 ≤ k) (ε : ℝ) (_ : 0 < ε), True :=
  ⟨2, le_rfl, 1 / 10, by norm_num, trivial⟩

theorem unified_scaleL_upper_nonvacuous :
    ∃ (n r r' k m : ℕ) (_ : 2 ≤ k) (α L : ℝ) (_ : 0 ≤ α) (_ : α ≤ 1) (_ : 1 ≤ L)
      (h : BasicInfra n r) (h' : BasicInfra n r') (_ : Represents h' h) (_ : upperScale h' ≤ L)
      (dp : DecisionProblem n k m) (hD : ∀ j, 0 < updateWidth h (dp.event j) (fun _ => α))
      (π : Fin k → Fin m) (_ : IsCondOpt h dp α hD π), True :=
  ⟨2, 1, 1, 2, 2, le_rfl, 1 / 2, 1, by norm_num, by norm_num, le_rfl, uniformTwo, uniformTwo,
    Represents.refl uniformTwo, eval_and_upperScale_tests.2.2.1.le, simpleDP, uniformTwo_width_pos,
    fun _ => 1, values_and_condOpt_tests.2.2.2.2.1.isCondOpt, trivial⟩

theorem unified_scaleL_sharp_nonvacuous :
    ∃ (k : ℕ) (_ : 2 ≤ k) (α L : ℝ) (_ : 0 ≤ α) (_ : α ≤ 1) (_ : 1 ≤ L) (ε : ℝ) (_ : 0 < ε), True :=
  ⟨2, le_rfl, 1 / 2, 3 / 2, by norm_num, by norm_num, by norm_num, 1 / 10, by norm_num, trivial⟩

theorem unitScale_basic_bound_nonvacuous :
    ∃ (k : ℕ) (_ : 2 ≤ k) (α : ℝ) (_ : 0 ≤ α) (_ : α ≤ 1), True :=
  ⟨2, le_rfl, 1 / 2, by norm_num, by norm_num, trivial⟩

theorem weak_pref_constant_one_abandonment_nonvacuous :
    ∃ (k : ℕ) (_ : 2 ≤ k) (α : ℝ) (_ : 0 < α) (_ : α ≤ (k : ℝ) / (2 * (k : ℝ) - 1)), True :=
  ⟨2, le_rfl, 1 / 2, by norm_num, by norm_num, trivial⟩

theorem alpha_zero_nonattainment_nonvacuous :
    ∃ (n r k m : ℕ) (_ : 2 ≤ k) (h : BasicInfra n r) (dp : DecisionProblem n k m)
      (hD : ∀ j, 0 < updateWidth h (dp.event j) (fun _ => 0))
      (a₀ : Fin m) (_ : ∀ i, dp.util a₀ i = 1) (π : Fin k → Fin m)
      (_ : IsCondOpt h dp 0 hD π), True := by
  have hu0 : simpleDP.util 0 = fun _ => 0 := by funext i; simp [simpleDP]
  have hu1 : simpleDP.util 1 = fun _ => 1 := by funext i; simp [simpleDP]
  refine ⟨2, 1, 2, 2, le_rfl, uniformTwo, simpleDP, uniformTwo_width_zero_pos, 1,
    fun i => by simp [simpleDP], fun _ => 1, fun j a => ?_, trivial⟩
  fin_cases a
  · change eval (update uniformTwo (simpleDP.event j) (fun _ => 0) _) (simpleDP.util 0) ≤
      eval (update uniformTwo (simpleDP.event j) (fun _ => 0) _) (simpleDP.util 1)
    rw [hu0, hu1, eval_zero, eval_one]; exact zero_le_one
  · exact le_rfl

theorem kosoy_scaleL_collapse_threshold_nonvacuous :
    ∃ (k : ℕ) (_ : 2 ≤ k) (L : ℝ) (_ : 1 ≤ L), True :=
  ⟨2, le_rfl, 3 / 2, by norm_num, trivial⟩

theorem update_preserves_basic_infra_nonvacuous :
    ∃ (n r : ℕ) (h : BasicInfra n r) (E : Finset (Fin n)) (g : Fin n → ℝ)
      (_ : 0 < updateWidth h E g), True :=
  ⟨2, 1, uniformTwo, {0}, fun _ => 1 / 2, by rw [updateWidth_and_update_tests.1]; norm_num, trivial⟩

theorem updateWidth_inter_le_min_nonvacuous :
    ∃ (n r : ℕ) (_ : BasicInfra n r) (_ _ : Finset (Fin n)) (g : Fin n → ℝ)
      (_ : ∀ i, 0 ≤ g i ∧ g i ≤ 1), True :=
  ⟨2, 1, uniformTwo, {0}, {0, 1}, fun _ => 1 / 2, fun _ => ⟨by norm_num, by norm_num⟩, trivial⟩

theorem updateWidth_compose_nonvacuous :
    ∃ (n r : ℕ) (h : BasicInfra n r) (E₁ : Finset (Fin n)) (_ : Finset (Fin n)) (g : Fin n → ℝ)
      (_ : 0 < updateWidth h E₁ g), True :=
  ⟨2, 1, uniformTwo, {0}, {0, 1}, fun _ => 1 / 2,
    by rw [updateWidth_and_update_tests.1]; norm_num, trivial⟩

theorem update_commutes_rows_and_eval_nonvacuous :
    ∃ (n r : ℕ) (h : BasicInfra n r) (E₁ E₂ : Finset (Fin n)) (g : Fin n → ℝ)
      (_ : ∀ i, 0 ≤ g i ∧ g i ≤ 1) (_ : 0 < updateWidth h (E₁ ∩ E₂) g), True :=
  ⟨2, 1, uniformTwo, {0}, {0, 1}, fun _ => 1 / 2, fun _ => ⟨by norm_num, by norm_num⟩,
    by
      have hi : ({0} : Finset (Fin 2)) ∩ {0, 1} = {0} := by decide
      rw [hi, updateWidth_and_update_tests.1]; norm_num,
    trivial⟩

theorem seqUpdate_eq_interEvents_nonvacuous :
    ∃ (n r t : ℕ) (_ : BasicInfra n r) (_ : Fin t → Finset (Fin n)) (g : Fin n → ℝ)
      (_ : ∀ i, 0 ≤ g i ∧ g i ≤ 1), True :=
  ⟨2, 1, 1, uniformTwo, fun _ => {0}, fun _ => 1 / 2, fun _ => ⟨by norm_num, by norm_num⟩, trivial⟩

theorem crisp_update_scale_evolution_and_intrinsic_nonvacuous :
    ∃ (n r : ℕ) (h : BasicInfra n r) (_ : IsCrisp h) (F : Finset (Fin n))
      (α : ℝ) (_ : 0 ≤ α) (_ : α ≤ 1) (_ : 0 < updateWidth h F (fun _ => α)), True :=
  ⟨2, 1, uniformTwo, uniformTwo_isCrisp, {0}, 1 / 2, by norm_num, by norm_num,
    by rw [updateWidth_and_update_tests.1]; norm_num, trivial⟩

theorem post_update_conservation_and_inconsistency_nonvacuous :
    ∃ (k t : ℕ) (_ : 2 ≤ k) (_ : 1 ≤ t) (α : ℝ) (_ : 0 < α) (_ : α ≤ 1), True :=
  ⟨2, 1, le_rfl, le_rfl, 1 / 2, by norm_num, by norm_num, trivial⟩

end InfraBayesianUpdateUniqueness.Sanity
