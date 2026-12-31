/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import InfraBayesianUpdateUniqueness.MasterUpper
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scale Evolution, Post-Update Conservation, and Uniqueness of the One-Padded Update (Parts 4.1, 4.2 conservation, 4.3)

Proves:
- `crisp_update_scale_evolution_and_intrinsic` (Part 4.1)
- `alpha_zero_scale_drop_and_attainment` (Part 4.1 `α = 0` witness & attainment)
- `crisp_update_conservation` (Part 4.2). The upper bound follows in `SharpWitnesses.lean` using
  `post_update_upper_of_conservation` from `MasterUpper.lean`.
- `kosoy_one_padded_uniqueness` (Part 4.3)
-/

@[expose] public section

namespace InfraBayesianUpdateUniqueness

/-! ### Helper lemmas for crisp event probabilities -/

lemma eventMass_nonneg {n r : ℕ} (h : BasicInfra n r) (idx : Fin r) (F : Finset (Fin n)) :
    0 ≤ eventMass (h.rows idx) F :=
  Finset.sum_nonneg fun i _ => h.m_nonneg idx i

lemma lowerEventProb_nonneg {n r : ℕ} (h : BasicInfra n r) (F : Finset (Fin n)) :
    0 ≤ lowerEventProb h F :=
  Finset.le_inf' (univ_fin_nonempty h.rows_pos) _ fun idx _ => eventMass_nonneg h idx F

lemma eventMass_le_upperEventProb {n r : ℕ} (h : BasicInfra n r) (idx : Fin r)
    (F : Finset (Fin n)) :
    eventMass (h.rows idx) F ≤ upperEventProb h F :=
  Finset.le_sup' (fun j => eventMass (h.rows j) F) (Finset.mem_univ idx)

lemma lowerEventProb_le_eventMass {n r : ℕ} (h : BasicInfra n r) (idx : Fin r)
    (F : Finset (Fin n)) :
    lowerEventProb h F ≤ eventMass (h.rows idx) F :=
  Finset.inf'_le (fun j => eventMass (h.rows j) F) (Finset.mem_univ idx)

lemma exists_row_eq_lowerEventProb {n r : ℕ} (h : BasicInfra n r) (F : Finset (Fin n)) :
    ∃ idx : Fin r, eventMass (h.rows idx) F = lowerEventProb h F := by
  obtain ⟨idx, _, hidx⟩ := Finset.exists_mem_eq_inf' (univ_fin_nonempty h.rows_pos)
    (fun j => eventMass (h.rows j) F)
  exact ⟨idx, hidx.symm⟩

lemma exists_row_eq_upperEventProb {n r : ℕ} (h : BasicInfra n r) (F : Finset (Fin n)) :
    ∃ idx : Fin r, eventMass (h.rows idx) F = upperEventProb h F := by
  obtain ⟨idx, _, hidx⟩ := Finset.exists_mem_eq_sup' (univ_fin_nonempty h.rows_pos)
    (fun j => eventMass (h.rows j) F)
  exact ⟨idx, hidx.symm⟩

lemma crisp_evalRow_glue_const {n r : ℕ} {h : BasicInfra n r} (hcrisp : IsCrisp h)
    (F : Finset (Fin n)) (c α : ℝ) (idx : Fin r) :
    evalRow (h.rows idx) (glue F (fun _ => c) (fun _ => α)) =
      c * eventMass (h.rows idx) F + α * (1 - eventMass (h.rows idx) F) := by
  rcases hcrisp idx with ⟨hb, hm⟩
  unfold evalRow glue eventMass
  rw [hb, add_zero]
  have hsplit : (∑ i : Fin n, (h.rows idx).m i * if i ∈ F then c else α) =
      (∑ i ∈ F, (h.rows idx).m i * c) + ∑ i ∈ Fᶜ, (h.rows idx).m i * α := by
    rw [← Finset.sum_add_sum_compl F]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => by simp [hi]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hni : i ∉ F := Finset.mem_compl.mp hi
      simp [hni]
  have hcompl : (∑ i ∈ Fᶜ, (h.rows idx).m i) = 1 - ∑ i ∈ F, (h.rows idx).m i := by
    have htot : (∑ i ∈ F, (h.rows idx).m i) + ∑ i ∈ Fᶜ, (h.rows idx).m i = 1 := by
      rw [Finset.sum_add_sum_compl]
      exact hm
    linarith
  rw [hsplit, ← Finset.sum_mul, ← Finset.sum_mul, hcompl]
  ring

lemma crisp_eval_glue_zero {n r : ℕ} {h : BasicInfra n r} (hcrisp : IsCrisp h)
    (F : Finset (Fin n)) {α : ℝ} (hα0 : 0 ≤ α) :
    eval h (glue F (fun _ => 0) (fun _ => α)) = α * (1 - upperEventProb h F) := by
  apply le_antisymm
  · obtain ⟨idx, hidx⟩ := exists_row_eq_upperEventProb h F
    calc eval h (glue F (fun _ => 0) (fun _ => α))
        ≤ evalRow (h.rows idx) (glue F (fun _ => 0) (fun _ => α)) := eval_le_row h _ idx
      _ = α * (1 - upperEventProb h F) := by
            rw [crisp_evalRow_glue_const hcrisp F 0 α idx, hidx]; ring
  · refine le_eval h _ fun idx => ?_
    rw [crisp_evalRow_glue_const hcrisp F 0 α idx]
    have hle := eventMass_le_upperEventProb h idx F
    nlinarith

lemma crisp_eval_glue_one {n r : ℕ} {h : BasicInfra n r} (hcrisp : IsCrisp h)
    (F : Finset (Fin n)) {α : ℝ} (hα1 : α ≤ 1) :
    eval h (glue F (fun _ => 1) (fun _ => α)) = (1 - α) * lowerEventProb h F + α := by
  apply le_antisymm
  · obtain ⟨idx, hidx⟩ := exists_row_eq_lowerEventProb h F
    calc eval h (glue F (fun _ => 1) (fun _ => α))
        ≤ evalRow (h.rows idx) (glue F (fun _ => 1) (fun _ => α)) := eval_le_row h _ idx
      _ = (1 - α) * lowerEventProb h F + α := by
            rw [crisp_evalRow_glue_const hcrisp F 1 α idx, hidx]; ring
  · refine le_eval h _ fun idx => ?_
    rw [crisp_evalRow_glue_const hcrisp F 1 α idx]
    have hle := lowerEventProb_le_eventMass h idx F
    nlinarith

lemma crisp_updateWidth {n r : ℕ} {h : BasicInfra n r} (hcrisp : IsCrisp h)
    (F : Finset (Fin n)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    updateWidth h F (fun _ => α) =
      (1 - α) * lowerEventProb h F + α * upperEventProb h F := by
  unfold updateWidth
  rw [crisp_eval_glue_one hcrisp F hα1, crisp_eval_glue_zero hcrisp F hα0]
  ring

lemma crisp_update_rowMass {n r : ℕ} (h : BasicInfra n r)
    (F : Finset (Fin n)) (g : Fin n → ℝ) (hD : 0 < updateWidth h F g) (idx : Fin r) :
    rowMass ((update h F g hD).rows idx) = eventMass (h.rows idx) F / updateWidth h F g := by
  change (∑ i : Fin n, if i ∈ F then (h.rows idx).m i / updateWidth h F g else 0) =
    (∑ i ∈ F, (h.rows idx).m i) / updateWidth h F g
  rw [Finset.sum_div, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hf : Finset.univ.filter (fun i : Fin n => i ∈ F) = F := by
    ext i; simp
  rw [hf]

lemma crisp_update_row_b {n r : ℕ} {h : BasicInfra n r} (hcrisp : IsCrisp h)
    (F : Finset (Fin n)) {α : ℝ} (hα0 : 0 ≤ α) (hD : 0 < updateWidth h F (fun _ => α))
    (idx : Fin r) :
    ((update h F (fun _ => α) hD).rows idx).b =
      α * (upperEventProb h F - eventMass (h.rows idx) F) /
        updateWidth h F (fun _ => α) := by
  change (evalRow (h.rows idx) (glue F (fun _ => 0) (fun _ => α)) -
      eval h (glue F (fun _ => 0) (fun _ => α))) / updateWidth h F (fun _ => α) = _
  rw [crisp_evalRow_glue_const hcrisp F 0 α idx, crisp_eval_glue_zero hcrisp F hα0]
  ring

lemma crisp_update_upperScale {n r : ℕ} {h : BasicInfra n r} (hcrisp : IsCrisp h)
    (F : Finset (Fin n)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hD : 0 < updateWidth h F (fun _ => α)) :
    upperScale (update h F (fun _ => α) hD) =
      upperEventProb h F / ((1 - α) * lowerEventProb h F + α * upperEventProb h F) := by
  have hW := crisp_updateWidth hcrisp F hα0 hα1
  rw [← hW]
  have hrowScale : ∀ idx : Fin r,
      rowScale ((update h F (fun _ => α) hD).rows idx) =
        ((1 - α) * eventMass (h.rows idx) F + α * upperEventProb h F) /
          updateWidth h F (fun _ => α) := fun idx => by
    have hrm := crisp_update_rowMass h F (fun _ => α) hD idx
    have hrb := crisp_update_row_b hcrisp F hα0 hD idx
    unfold rowScale
    change rowMass ((update h F (fun _ => α) hD).rows idx) +
        ((update h F (fun _ => α) hD).rows idx).b = _
    rw [hrm, hrb]
    ring
  apply le_antisymm
  · refine Finset.sup'_le (univ_fin_nonempty h.rows_pos) _ fun idx _ => ?_
    rw [hrowScale idx]
    apply div_le_div_of_nonneg_right _ hD.le
    have hle := eventMass_le_upperEventProb h idx F
    nlinarith
  · obtain ⟨idx, hidx⟩ := exists_row_eq_upperEventProb h F
    have hle := rowScale_le_upperScale (update h F (fun _ => α) hD) idx
    rw [hrowScale idx, hidx] at hle
    have heq : ((1 - α) * upperEventProb h F + α * upperEventProb h F) /
        updateWidth h F (fun _ => α) =
        upperEventProb h F / updateWidth h F (fun _ => α) := by ring
    linarith

/-- Conservation law for every row pushed forward from a crisp credal set:
`α * m'(Ω) + b' = α * upperScale h' ≤ 1`. -/
lemma crisp_update_conservation {n r : ℕ} {h : BasicInfra n r} (hcrisp : IsCrisp h)
    (F : Finset (Fin n)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hD : 0 < updateWidth h F (fun _ => α)) (idx : Fin r) :
    α * rowMass ((update h F (fun _ => α) hD).rows idx) +
        ((update h F (fun _ => α) hD).rows idx).b =
      α * upperScale (update h F (fun _ => α) hD) ∧
    α * upperScale (update h F (fun _ => α) hD) ≤ 1 := by
  have hW := crisp_updateWidth hcrisp F hα0 hα1
  have hL := crisp_update_upperScale hcrisp F hα0 hα1 hD
  have hrm := crisp_update_rowMass h F (fun _ => α) hD idx
  have hrb := crisp_update_row_b hcrisp F hα0 hD idx
  have heq : α * rowMass ((update h F (fun _ => α) hD).rows idx) +
      ((update h F (fun _ => α) hD).rows idx).b =
      α * upperScale (update h F (fun _ => α) hD) := by
    rw [hrm, hrb, hL, ← hW]
    ring
  have hle1 : α * upperScale (update h F (fun _ => α) hD) ≤ 1 := by
    rw [hL, ← hW, mul_div_assoc', div_le_one hD, hW]
    have hlow := lowerEventProb_nonneg h F
    nlinarith
  exact ⟨heq, hle1⟩

/-- Part 4.1: Exact scale evolution `L'(F, α)` from a crisp credal set and finite-algebra
proof of intrinsic-scale equality `∀ h', Represents h' (update ...) → L'(F, α) ≤ upperScale h'`
for every `α ∈ (0, 1]`. -/
theorem crisp_update_scale_evolution_and_intrinsic {n r : ℕ}
    (h : BasicInfra n r) (hcrisp : IsCrisp h) (F : Finset (Fin n))
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hD : 0 < updateWidth h F (fun _ => α)) :
    updateWidth h F (fun _ => α) =
      (1 - α) * lowerEventProb h F + α * upperEventProb h F ∧
    upperScale (update h F (fun _ => α) hD) =
      upperEventProb h F / ((1 - α) * lowerEventProb h F + α * upperEventProb h F) ∧
    1 ≤ upperScale (update h F (fun _ => α) hD) ∧
    (0 < α → upperScale (update h F (fun _ => α) hD) ≤ 1 / α) ∧
    (0 < α → ∀ t : ℝ, 0 ≤ t → t ≤ α →
      eval (update h F (fun _ => α) hD) (fun _ => t) =
        upperScale (update h F (fun _ => α) hD) * t) ∧
    (0 < α → ∀ {r' : ℕ} (h' : BasicInfra n r'),
      Represents h' (update h F (fun _ => α) hD) →
        upperEventProb h F / ((1 - α) * lowerEventProb h F + α * upperEventProb h F) ≤
          upperScale h') := by
  have hW := crisp_updateWidth hcrisp F hα0 hα1
  have hL := crisp_update_upperScale hcrisp F hα0 hα1 hD
  have h1 : 1 ≤ upperScale (update h F (fun _ => α) hD) := one_le_upperScale _
  have hle_inv : 0 < α → upperScale (update h F (fun _ => α) hD) ≤ 1 / α := fun hαpos => by
    have hcons := (crisp_update_conservation hcrisp F hα0 hα1 hD ⟨0, h.rows_pos⟩).2
    rw [le_div_iff₀ hαpos]
    linarith
  have hconst : 0 < α → ∀ t : ℝ, 0 ≤ t → t ≤ α →
      eval (update h F (fun _ => α) hD) (fun _ => t) =
        upperScale (update h F (fun _ => α) hD) * t := fun _ t _ htα => by
    have hrow : ∀ idx : Fin r,
        evalRow ((update h F (fun _ => α) hD).rows idx) (fun _ => t) =
          (α * upperEventProb h F - (α - t) * eventMass (h.rows idx) F) /
            updateWidth h F (fun _ => α) := fun idx => by
      have hrm := crisp_update_rowMass h F (fun _ => α) hD idx
      have hrb := crisp_update_row_b hcrisp F hα0 hD idx
      unfold evalRow
      rw [← Finset.sum_mul]
      change rowMass ((update h F (fun _ => α) hD).rows idx) * t +
          ((update h F (fun _ => α) hD).rows idx).b = _
      rw [hrm, hrb]
      ring
    apply le_antisymm
    · obtain ⟨idx, hidx⟩ := exists_row_eq_upperEventProb h F
      calc eval (update h F (fun _ => α) hD) (fun _ => t)
          ≤ evalRow ((update h F (fun _ => α) hD).rows idx) (fun _ => t) := eval_le_row _ _ idx
        _ = upperScale (update h F (fun _ => α) hD) * t := by
              rw [hrow idx, hidx, hL, ← hW]; ring
    · refine le_eval _ _ fun idx => ?_
      rw [hrow idx, hL, ← hW]
      have hle := eventMass_le_upperEventProb h idx F
      have hnum : upperEventProb h F * t ≤
          α * upperEventProb h F - (α - t) * eventMass (h.rows idx) F := by nlinarith
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hnum hD.le
  have hint : 0 < α → ∀ {r' : ℕ} (h' : BasicInfra n r'),
      Represents h' (update h F (fun _ => α) hD) →
        upperEventProb h F / ((1 - α) * lowerEventProb h F + α * upperEventProb h F) ≤
          upperScale h' := fun hαpos r' h' hrep => by
    rw [← hL]
    set L' := upperScale (update h F (fun _ => α) hD) with hL'_def
    have hL'_pos : 0 < L' := lt_of_lt_of_le zero_lt_one h1
    set S_pos := Finset.univ.filter (fun idx : Fin r' => 0 < (h'.rows idx).b)
    have ht_exists : ∃ t : ℝ, 0 < t ∧ t ≤ α ∧
        ∀ idx : Fin r', 0 < (h'.rows idx).b → L' * t < (h'.rows idx).b := by
      by_cases hS : S_pos.Nonempty
      · set bmin := S_pos.inf' hS (fun idx => (h'.rows idx).b)
        have hbmin_pos : 0 < bmin := by
          obtain ⟨idx, hidxS, hidx⟩ := Finset.exists_mem_eq_inf' hS (fun idx => (h'.rows idx).b)
          rw [show bmin = (h'.rows idx).b from hidx]
          exact (Finset.mem_filter.mp hidxS).2
        refine ⟨min α (bmin / (2 * L')), lt_min hαpos (by positivity), min_le_left _ _, ?_⟩
        intro idx hidx_pos
        have hidx_mem : idx ∈ S_pos := Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hidx_pos⟩
        have hb_le : bmin ≤ (h'.rows idx).b := Finset.inf'_le _ hidx_mem
        have ht_le : min α (bmin / (2 * L')) ≤ bmin / (2 * L') := min_le_right _ _
        have hmul : L' * min α (bmin / (2 * L')) ≤ bmin / 2 := by
          have h1' : L' * (bmin / (2 * L')) = bmin / 2 := by field_simp
          nlinarith
        linarith
      · refine ⟨α, hαpos, le_rfl, fun idx hidx_pos => ?_⟩
        exfalso
        exact hS ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hidx_pos⟩⟩
    obtain ⟨t, ht_pos, htα, ht_lt⟩ := ht_exists
    have ht_unit : ∀ _ : Fin n, 0 ≤ t ∧ t ≤ 1 := fun _ => ⟨ht_pos.le, htα.trans hα1⟩
    have heval : eval h' (fun _ => t) = L' * t := by
      rw [hrep (fun _ => t) ht_unit]
      exact hconst hαpos t ht_pos.le htα
    obtain ⟨idx, hidx⟩ := exists_row_eq_eval h' (fun _ => t)
    rw [heval] at hidx
    have hsum_nn : 0 ≤ ∑ i : Fin n, (h'.rows idx).m i * t :=
      Finset.sum_nonneg fun i _ => mul_nonneg (h'.m_nonneg idx i) ht_pos.le
    have hb_le : (h'.rows idx).b ≤ L' * t := by
      unfold evalRow at hidx
      linarith
    have hb_eq : (h'.rows idx).b = 0 := by
      rcases (h'.b_nonneg idx).eq_or_lt with h0 | hpos
      · exact h0.symm
      · exfalso; linarith [ht_lt idx hpos]
    have hmass_mul : rowMass (h'.rows idx) * t = L' * t := by
      unfold evalRow at hidx
      unfold rowMass
      rw [← Finset.sum_mul, hb_eq, add_zero] at hidx
      exact hidx
    have hmass_eq : rowMass (h'.rows idx) = L' := mul_right_cancel₀ ht_pos.ne' hmass_mul
    have hsc : rowScale (h'.rows idx) = L' := by
      unfold rowScale
      unfold rowMass at hmass_eq
      linarith
    rw [← hsc]
    exact rowScale_le_upperScale h' idx
  exact ⟨hW, hL, h1, hle_inv, hconst, hint⟩

/-! ### Part 4.1 `α = 0` strict-drop witness (`|F| = 1`) and exact attainment (`|F| = 2`) -/

/-- Part 4.1 (`α = 0` edge cases):
(1) On `|F| = 1`, `α = 0` updating can produce pushed-forward scale `9` while the updated
functional is represented by a unit-scale infradistribution (`upperScale = 1`).
(2) On `|F| = 2`, `α = 0` updating achieves intrinsic scale `3 = P_bar(F) / P_under(F)`. -/
theorem alpha_zero_scale_drop_and_attainment :
    (∃ (h : BasicInfra 2 2) (F : Finset (Fin 2))
        (hD : 0 < updateWidth h F (fun _ => 0)) (h' : BasicInfra 2 1),
        IsCrisp h ∧ F.card = 1 ∧
        upperScale (update h F (fun _ => 0) hD) = 9 ∧
        Represents h' (update h F (fun _ => 0) hD) ∧
        upperScale h' = 1) ∧
    (∃ (h : BasicInfra 3 2) (F : Finset (Fin 3))
        (hD : 0 < updateWidth h F (fun _ => 0)),
        IsCrisp h ∧ F.card = 2 ∧
        upperScale (update h F (fun _ => 0) hD) = 3 ∧
        ∀ {r' : ℕ} (h' : BasicInfra 3 r'),
          Represents h' (update h F (fun _ => 0) hD) → 3 ≤ upperScale h') := by
  constructor
  · -- Witness 1: 2 states, priors (9/10, 1/10) and (1/10, 9/10), F = {0}
    let r0 : AMeasure 2 := ⟨![9 / 10, 1 / 10], 0⟩
    let r1 : AMeasure 2 := ⟨![1 / 10, 9 / 10], 0⟩
    let rows : Fin 2 → AMeasure 2 := ![r0, r1]
    have hm_nn : ∀ idx : Fin 2, ∀ i : Fin 2, 0 ≤ (rows idx).m i := fun idx i => by
      fin_cases idx <;> fin_cases i <;> norm_num [rows, r0, r1]
    have hb_nn : ∀ idx : Fin 2, 0 ≤ (rows idx).b := fun idx => by
      fin_cases idx <;> norm_num [rows, r0, r1]
    have hrow0 : ∀ idx : Fin 2, evalRow (rows idx) (fun _ => 0) = 0 := fun idx => by
      fin_cases idx <;> simp [rows, r0, r1, evalRow]
    have hrow1 : ∀ idx : Fin 2, evalRow (rows idx) (fun _ => 1) = 1 := fun idx => by
      fin_cases idx <;> simp [rows, r0, r1, evalRow, Fin.sum_univ_two] <;> norm_num
    let h : BasicInfra 2 2 :=
      { rows := rows
        rows_pos := by omega
        m_nonneg := hm_nn
        b_nonneg := hb_nn
        norm_zero := by
          apply le_antisymm
          · exact (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))).trans_eq (hrow0 0)
          · exact Finset.le_inf' _ _ fun idx _ => (hrow0 idx).ge
        norm_one := by
          apply le_antisymm
          · exact (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))).trans_eq (hrow1 0)
          · exact Finset.le_inf' _ _ fun idx _ => (hrow1 idx).ge }
    have hcrisp : IsCrisp h := fun idx => by
      fin_cases idx <;>
        exact ⟨rfl, by simp [h, rows, r0, r1, rowMass, Fin.sum_univ_two]; norm_num⟩
    let F : Finset (Fin 2) := {0}
    have hlow : lowerEventProb h F = 1 / 10 := by
      apply le_antisymm
      · exact (Finset.inf'_le _ (Finset.mem_univ (1 : Fin 2))).trans_eq
          (by simp [h, rows, r1, F, eventMass])
      · refine Finset.le_inf' _ _ fun idx _ => ?_
        fin_cases idx
        · simp [h, rows, r0, F, eventMass]; norm_num
        · simp [h, rows, r1, F, eventMass]
    have hhi : upperEventProb h F = 9 / 10 := by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun idx _ => ?_
        fin_cases idx
        · simp [h, rows, r0, F, eventMass]
        · simp [h, rows, r1, F, eventMass]; norm_num
      · exact (by simp [h, rows, r0, F, eventMass] : (9 / 10 : ℝ) ≤ eventMass (h.rows 0) F).trans
          (Finset.le_sup' (fun j => eventMass (h.rows j) F) (Finset.mem_univ (0 : Fin 2)))
    have hW : updateWidth h F (fun _ => 0) = 1 / 10 := by
      rw [crisp_updateWidth hcrisp F le_rfl zero_le_one, hlow, hhi]; norm_num
    have hD : 0 < updateWidth h F (fun _ => 0) := by rw [hW]; norm_num
    have hsc : upperScale (update h F (fun _ => 0) hD) = 9 := by
      rw [crisp_update_upperScale hcrisp F le_rfl zero_le_one hD, hlow, hhi]; norm_num
    let h' : BasicInfra 2 1 :=
      { rows := fun _ => ⟨![1, 0], 0⟩
        rows_pos := by omega
        m_nonneg := fun _ i => by fin_cases i <;> norm_num
        b_nonneg := fun _ => le_rfl
        norm_zero := by
          apply le_antisymm
          · exact (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 1))).trans_eq
              (by simp [evalRow])
          · exact Finset.le_inf' _ _ fun idx _ => by simp [evalRow]
        norm_one := by
          apply le_antisymm
          · exact (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 1))).trans_eq
              (by simp [evalRow, Fin.sum_univ_two])
          · exact Finset.le_inf' _ _ fun idx _ => by simp [evalRow, Fin.sum_univ_two] }
    have hrep : Represents h' (update h F (fun _ => 0) hD) := fun f hf => by
      have he1 : eval h' f = f 0 := by
        apply le_antisymm
        · exact (eval_le_row h' f 0).trans_eq (by simp [h', evalRow, Fin.sum_univ_two])
        · exact le_eval h' f fun idx => by simp [h', evalRow, Fin.sum_univ_two]
      have he2 : eval (update h F (fun _ => 0) hD) f = f 0 := by
        rw [eval_update, crisp_eval_glue_zero hcrisp F le_rfl, hW]
        simp only [zero_mul, sub_zero]
        have hgl : eval h (glue F f (fun _ => 0)) = (1 / 10) * f 0 := by
          apply le_antisymm
          · exact (eval_le_row h _ (1 : Fin 2)).trans_eq
              (by simp [h, rows, r1, F, evalRow, glue])
          · refine le_eval h _ fun idx => ?_
            fin_cases idx
            · simp [h, rows, r0, F, evalRow, glue]
              nlinarith [(hf 0).1]
            · simp [h, rows, r1, F, evalRow, glue]
        rw [hgl]; ring
      rw [he1, he2]
    have hsc' : upperScale h' = 1 := by
      apply le_antisymm
      · exact Finset.sup'_le _ _ fun idx _ => by simp [h', rowScale, Fin.sum_univ_two]
      · exact one_le_upperScale h'
    exact ⟨h, F, hD, h', hcrisp, rfl, hsc, hrep, hsc'⟩
  · -- Witness 2: 3 states, priors (1/4, 0, 3/4) and (0, 3/4, 1/4), F = {0, 1}
    let r0 : AMeasure 3 := ⟨![1 / 4, 0, 3 / 4], 0⟩
    let r1 : AMeasure 3 := ⟨![0, 3 / 4, 1 / 4], 0⟩
    let rows : Fin 2 → AMeasure 3 := ![r0, r1]
    have hm_nn : ∀ idx : Fin 2, ∀ i : Fin 3, 0 ≤ (rows idx).m i := fun idx i => by
      fin_cases idx <;> fin_cases i <;> norm_num [rows, r0, r1]
    have hb_nn : ∀ idx : Fin 2, 0 ≤ (rows idx).b := fun idx => by
      fin_cases idx <;> norm_num [rows, r0, r1]
    have hrow0 : ∀ idx : Fin 2, evalRow (rows idx) (fun _ => 0) = 0 := fun idx => by
      fin_cases idx <;> simp [rows, r0, r1, evalRow]
    have hrow1 : ∀ idx : Fin 2, evalRow (rows idx) (fun _ => 1) = 1 := fun idx => by
      fin_cases idx <;> simp [rows, r0, r1, evalRow, Fin.sum_univ_three] <;> norm_num
    let h : BasicInfra 3 2 :=
      { rows := rows
        rows_pos := by omega
        m_nonneg := hm_nn
        b_nonneg := hb_nn
        norm_zero := by
          apply le_antisymm
          · exact (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))).trans_eq (hrow0 0)
          · exact Finset.le_inf' _ _ fun idx _ => (hrow0 idx).ge
        norm_one := by
          apply le_antisymm
          · exact (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))).trans_eq (hrow1 0)
          · exact Finset.le_inf' _ _ fun idx _ => (hrow1 idx).ge }
    have hcrisp : IsCrisp h := fun idx => by
      fin_cases idx <;>
        exact ⟨rfl, by simp [h, rows, r0, r1, rowMass, Fin.sum_univ_three]; norm_num⟩
    let F : Finset (Fin 3) := {0, 1}
    have hcard : F.card = 2 := by decide
    have hlow : lowerEventProb h F = 1 / 4 := by
      apply le_antisymm
      · exact (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))).trans_eq
          (by simp [h, rows, r0, F, eventMass])
      · refine Finset.le_inf' _ _ fun idx _ => ?_
        fin_cases idx
        · simp [h, rows, r0, F, eventMass]
        · simp [h, rows, r1, F, eventMass]; norm_num
    have hhi : upperEventProb h F = 3 / 4 := by
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun idx _ => ?_
        fin_cases idx
        · simp [h, rows, r0, F, eventMass]; norm_num
        · simp [h, rows, r1, F, eventMass]
      · exact (by simp [h, rows, r1, F, eventMass] : (3 / 4 : ℝ) ≤ eventMass (h.rows 1) F).trans
          (Finset.le_sup' (fun j => eventMass (h.rows j) F) (Finset.mem_univ (1 : Fin 2)))
    have hW : updateWidth h F (fun _ => 0) = 1 / 4 := by
      rw [crisp_updateWidth hcrisp F le_rfl zero_le_one, hlow, hhi]; norm_num
    have hD : 0 < updateWidth h F (fun _ => 0) := by rw [hW]; norm_num
    have hsc : upperScale (update h F (fun _ => 0) hD) = 3 := by
      rw [crisp_update_upperScale hcrisp F le_rfl zero_le_one hD, hlow, hhi]; norm_num
    refine ⟨h, F, hD, hcrisp, hcard, hsc, ?_⟩
    intro r' h' hrep
    set S_pos := Finset.univ.filter (fun idx : Fin r' => 0 < (h'.rows idx).m 0 + (h'.rows idx).b)
    have ht_exists : ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 3 ∧
        ∀ idx : Fin r', 0 < (h'.rows idx).m 0 + (h'.rows idx).b →
          3 * t < (h'.rows idx).m 0 + (h'.rows idx).b := by
      by_cases hS : S_pos.Nonempty
      · set cmin := S_pos.inf' hS (fun idx => (h'.rows idx).m 0 + (h'.rows idx).b)
        have hcmin_pos : 0 < cmin := by
          obtain ⟨idx, hidxS, hidx⟩ := Finset.exists_mem_eq_inf' hS
            (fun idx => (h'.rows idx).m 0 + (h'.rows idx).b)
          rw [show cmin = (h'.rows idx).m 0 + (h'.rows idx).b from hidx]
          exact (Finset.mem_filter.mp hidxS).2
        refine ⟨min (1 / 3) (cmin / 6), lt_min (by norm_num) (by linarith), min_le_left _ _, ?_⟩
        intro idx hidx_pos
        have hc_le : cmin ≤ (h'.rows idx).m 0 + (h'.rows idx).b :=
          Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hidx_pos⟩)
        have ht_le : min (1 / 3) (cmin / 6) ≤ cmin / 6 := min_le_right _ _
        linarith
      · refine ⟨1 / 3, by norm_num, le_rfl, fun idx hidx_pos => ?_⟩
        exfalso
        exact hS ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hidx_pos⟩⟩
    obtain ⟨t, ht_pos, ht_le, ht_lt⟩ := ht_exists
    let ft : Fin 3 → ℝ := ![1, t, 0]
    have hft_unit : ∀ i : Fin 3, 0 ≤ ft i ∧ ft i ≤ 1 := fun i => by
      fin_cases i <;> constructor <;> norm_num [ft] <;> linarith
    have heval_upd : eval (update h F (fun _ => 0) hD) ft = 3 * t := by
      rw [eval_update, crisp_eval_glue_zero hcrisp F le_rfl, hW]
      simp only [zero_mul, sub_zero]
      have hgl : eval h (glue F ft (fun _ => 0)) = (3 / 4) * t := by
        apply le_antisymm
        · exact (eval_le_row h _ (1 : Fin 2)).trans_eq
            (by simp [h, rows, r1, F, ft, evalRow, glue, Fin.sum_univ_three])
        · refine le_eval h _ fun idx => ?_
          fin_cases idx
          · simp [h, rows, r0, F, ft, evalRow, glue, Fin.sum_univ_three]
            linarith
          · simp [h, rows, r1, F, ft, evalRow, glue, Fin.sum_univ_three]
      rw [hgl]; ring
    have heval' : eval h' ft = 3 * t := (hrep ft hft_unit).trans heval_upd
    obtain ⟨idx, hidx⟩ := exists_row_eq_eval h' ft
    rw [heval'] at hidx
    have hrow_eq : (h'.rows idx).m 0 + (h'.rows idx).m 1 * t + (h'.rows idx).b = 3 * t := by
      simpa [evalRow, ft, Fin.sum_univ_three] using hidx
    have hm1_nn : 0 ≤ (h'.rows idx).m 1 * t := mul_nonneg (h'.m_nonneg idx 1) ht_pos.le
    have hcb_nn : 0 ≤ (h'.rows idx).m 0 + (h'.rows idx).b :=
      add_nonneg (h'.m_nonneg idx 0) (h'.b_nonneg idx)
    have hcb_zero : (h'.rows idx).m 0 + (h'.rows idx).b = 0 := by
      rcases hcb_nn.eq_or_lt with h0 | hpos
      · exact h0.symm
      · exfalso; linarith [ht_lt idx hpos]
    have hm1_eq : (h'.rows idx).m 1 = 3 := by
      have : (h'.rows idx).m 1 * t = 3 * t := by linarith
      exact mul_right_cancel₀ ht_pos.ne' this
    have hsc_ge : 3 ≤ rowScale (h'.rows idx) := by
      unfold rowScale
      rw [Fin.sum_univ_three]
      linarith [h'.m_nonneg idx 0, h'.m_nonneg idx 2, h'.b_nonneg idx]
    exact hsc_ge.trans (rowScale_le_upperScale h' idx)

/-! ### Part 4.3: Closure and uniqueness of the one-padded `g ≡ 1` / `α = 1` update -/

lemma update_one_preserves_isUnitScale {n r : ℕ} {h : BasicInfra n r} (hu : IsUnitScale h)
    (E : Finset (Fin n)) (hD : 0 < updateWidth h E (fun _ => 1)) :
    IsUnitScale (update h E (fun _ => 1) hD) := fun idx => by
  have hgl1 : glue E (fun _ => (1 : ℝ)) (fun _ => 1) = fun _ => 1 := by
    funext i; unfold glue; split_ifs <;> rfl
  have hW : updateWidth h E (fun _ => 1) = 1 - eval h (glue E (fun _ => 0) (fun _ => 1)) := by
    unfold updateWidth; rw [hgl1, eval_one]
  have hrow : rowScale ((update h E (fun _ => 1) hD).rows idx) =
      evalRow (updateRows h E (fun _ => 1) idx) (fun _ => 1) := by
    change rowScale (updateRows h E (fun _ => 1) idx) = _
    unfold rowScale evalRow
    simp
  rw [hrow, evalRow_updateRows, hgl1]
  have hsc1 : evalRow (h.rows idx) (fun _ => 1) = 1 := by
    have h1 := hu idx
    unfold rowScale at h1
    simpa [evalRow] using h1
  rw [hsc1, ← hW, div_self hD.ne']

/-- For `n ≥ 2`, unit-range `g` and `g z < 1`, the proof chooses `i ≠ z` and constructs a two-row
crisp example with positive width and pushed scale `2 / (1 + g z) > 1`. The lemma excludes unit
scale for the update and, if `0 < g z`, for every equivalent finite representation. -/
lemma non_one_breaks_unitScale {n : ℕ} (hn : 2 ≤ n) {g : Fin n → ℝ}
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1) {z : Fin n} (hz : g z < 1) :
    ∃ (h : BasicInfra n 2) (E : Finset (Fin n)) (hD : 0 < updateWidth h E g),
      IsCrisp h ∧ ¬ IsUnitScale (update h E g hD) ∧
      (0 < g z → ∀ {r' : ℕ} (h' : BasicInfra n r'),
        Represents h' (update h E g hD) → ¬ IsUnitScale h') := by
  have hi_exists : ∃ i : Fin n, i ≠ z := by
    by_cases hz0 : z = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by intro heq; rw [hz0] at heq; simp only [Fin.mk.injEq] at heq; omega⟩
    · exact ⟨⟨0, by omega⟩, Ne.symm hz0⟩
  obtain ⟨i, hiz⟩ := hi_exists
  let r0 : AMeasure n := ⟨fun x => if x = i then 1 else 0, 0⟩
  let r1 : AMeasure n := ⟨fun x => if x = i then 1 / 2 else if x = z then 1 / 2 else 0, 0⟩
  let rows : Fin 2 → AMeasure n := ![r0, r1]
  have hsum_r0 : ∀ f : Fin n → ℝ, evalRow r0 f = f i := fun f => by
    unfold evalRow r0
    simp
  have hsum_r1 : ∀ f : Fin n → ℝ, evalRow r1 f = (1 / 2) * f i + (1 / 2) * f z := fun f => by
    unfold evalRow r1
    rw [add_zero]
    have hpt : (∑ x : Fin n, (if x = i then (1 / 2 : ℝ) else if x = z then 1 / 2 else 0) * f x) =
        (∑ x : Fin n, if x = i then (1 / 2) * f x else 0) +
        (∑ x : Fin n, if x = z then (1 / 2) * f x else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hxi : x = i
      · subst hxi; simp [hiz]
      · by_cases hxz : x = z
        · subst hxz; simp [hxi]
        · simp [hxi, hxz]
    rw [hpt]
    simp
  have hm_nn : ∀ idx : Fin 2, ∀ x : Fin n, 0 ≤ (rows idx).m x := fun idx x => by
    fin_cases idx
    · dsimp [rows, r0]; split_ifs <;> norm_num
    · dsimp [rows, r1]; split_ifs <;> norm_num
  have hb_nn : ∀ idx : Fin 2, 0 ≤ (rows idx).b := fun idx => by
    fin_cases idx <;> rfl
  let h : BasicInfra n 2 :=
    { rows := rows
      rows_pos := by omega
      m_nonneg := hm_nn
      b_nonneg := hb_nn
      norm_zero := by
        apply le_antisymm
        · exact (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))).trans_eq (by simp [rows, hsum_r0])
        · refine Finset.le_inf' _ _ fun idx _ => ?_
          fin_cases idx <;> simp [rows, hsum_r0, hsum_r1]
      norm_one := by
        apply le_antisymm
        · exact (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))).trans_eq (by simp [rows, hsum_r0])
        · refine Finset.le_inf' _ _ fun idx _ => ?_
          fin_cases idx
          · simp [rows, hsum_r0]
          · simp [rows, hsum_r1]; norm_num }
  have hcrisp : IsCrisp h := fun idx => by
    fin_cases idx
    · refine ⟨rfl, ?_⟩
      simp [h, rows, rowMass, r0]
    · refine ⟨rfl, ?_⟩
      have h1 := hsum_r1 (fun _ => 1)
      norm_num at h1
      simpa [h, rows, rowMass, evalRow, r1] using h1
  let E : Finset (Fin n) := {i}
  have hl0 : eval h (glue E (fun _ => 0) g) = 0 := by
    apply le_antisymm
    · exact (eval_le_row h _ (0 : Fin 2)).trans_eq (by simp [h, rows, hsum_r0, glue, E])
    · refine le_eval h _ fun idx => ?_
      fin_cases idx
      · simp [h, rows, hsum_r0, glue, E]
      · simp [h, rows, hsum_r1, glue, E, hiz.symm]
        nlinarith [(hg z).1]
  have hu1 : eval h (glue E (fun _ => 1) g) = (1 + g z) / 2 := by
    apply le_antisymm
    · exact (eval_le_row h _ (1 : Fin 2)).trans_eq (by
        simp [h, rows, hsum_r1, glue, E, hiz.symm]
        ring)
    · refine le_eval h _ fun idx => ?_
      fin_cases idx
      · simp [h, rows, hsum_r0, glue, E]
        linarith
      · simp [h, rows, hsum_r1, glue, E, hiz.symm]
        linarith
  have hW : updateWidth h E g = (1 + g z) / 2 := by
    unfold updateWidth; rw [hu1, hl0, sub_zero]
  have hD : 0 < updateWidth h E g := by rw [hW]; linarith [(hg z).1]
  have hsc0 : rowScale ((update h E g hD).rows 0) = 2 / (1 + g z) := by
    have h1 : rowScale ((update h E g hD).rows 0) =
        evalRow (updateRows h E g 0) (fun _ => 1) := by
      change rowScale (updateRows h E g 0) = _
      unfold rowScale evalRow; simp
    rw [h1, evalRow_updateRows, hl0, hW, sub_zero]
    simp [h, rows, hsum_r0, glue, E]
  have hgt1 : 1 < 2 / (1 + g z) := by
    rw [one_lt_div (by linarith [(hg z).1])]
    linarith
  have hnot_u : ¬ IsUnitScale (update h E g hD) := fun hu => by
    have := hu 0
    linarith
  refine ⟨h, E, hD, hcrisp, hnot_u, ?_⟩
  intro hgz_pos r' h' hrep hu'
  set L' := 2 / (1 + g z)
  have hL'_pos : 0 < L' := by linarith
  set S_pos := Finset.univ.filter (fun idx : Fin r' => 0 < (h'.rows idx).b)
  have ht_exists : ∃ t : ℝ, 0 < t ∧ t ≤ g z ∧
      ∀ idx : Fin r', 0 < (h'.rows idx).b → L' * t < (h'.rows idx).b := by
    by_cases hS : S_pos.Nonempty
    · set bmin := S_pos.inf' hS (fun idx => (h'.rows idx).b)
      have hbmin_pos : 0 < bmin := by
        obtain ⟨idx, hidxS, hidx⟩ := Finset.exists_mem_eq_inf' hS (fun idx => (h'.rows idx).b)
        rw [show bmin = (h'.rows idx).b from hidx]
        exact (Finset.mem_filter.mp hidxS).2
      refine ⟨min (g z) (bmin / (2 * L')), lt_min hgz_pos (by positivity), min_le_left _ _, ?_⟩
      intro idx hidx_pos
      have hb_le : bmin ≤ (h'.rows idx).b :=
        Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hidx_pos⟩)
      have ht_le : min (g z) (bmin / (2 * L')) ≤ bmin / (2 * L') := min_le_right _ _
      have h1' : L' * (bmin / (2 * L')) = bmin / 2 := by field_simp
      nlinarith
    · refine ⟨g z, hgz_pos, le_rfl, fun idx hidx_pos => ?_⟩
      exfalso
      exact hS ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hidx_pos⟩⟩
  obtain ⟨t, ht_pos, ht_gz, ht_lt⟩ := ht_exists
  let ft : Fin n → ℝ := fun x => if x = i then t else 0
  have hft_unit : ∀ x : Fin n, 0 ≤ ft x ∧ ft x ≤ 1 := fun x => by
    dsimp [ft]; split_ifs
    · exact ⟨ht_pos.le, ht_gz.trans (hg z).2⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have heval_upd : eval (update h E g hD) ft = L' * t := by
    rw [eval_update, hl0, hW, sub_zero]
    have hgl : eval h (glue E ft g) = t := by
      apply le_antisymm
      · exact (eval_le_row h _ (0 : Fin 2)).trans_eq (by simp [h, rows, hsum_r0, glue, E, ft])
      · refine le_eval h _ fun idx => ?_
        fin_cases idx
        · simp [h, rows, hsum_r0, glue, E, ft]
        · simp [h, rows, hsum_r1, glue, E, ft, hiz.symm]
          linarith
    rw [hgl]
    dsimp [L']
    field_simp
  have heval' : eval h' ft = L' * t := (hrep ft hft_unit).trans heval_upd
  obtain ⟨idx, hidx⟩ := exists_row_eq_eval h' ft
  rw [heval'] at hidx
  have hrow_eq : (h'.rows idx).m i * t + (h'.rows idx).b = L' * t := by
    have hsum : (∑ x : Fin n, (h'.rows idx).m x * ft x) = (h'.rows idx).m i * t := by
      dsimp [ft]
      simp [mul_ite]
    unfold evalRow at hidx
    rw [hsum] at hidx
    exact hidx
  have hb_zero : (h'.rows idx).b = 0 := by
    rcases (h'.b_nonneg idx).eq_or_lt with h0 | hpos
    · exact h0.symm
    · exfalso
      have hm_nn : 0 ≤ (h'.rows idx).m i * t := mul_nonneg (h'.m_nonneg idx i) ht_pos.le
      linarith [ht_lt idx hpos]
  have hmi_eq : (h'.rows idx).m i = L' := by
    have : (h'.rows idx).m i * t = L' * t := by linarith
    exact mul_right_cancel₀ ht_pos.ne' this
  have hsc_ge : L' ≤ rowScale (h'.rows idx) := by
    unfold rowScale
    have hle_sum : (h'.rows idx).m i ≤ ∑ x : Fin n, (h'.rows idx).m x :=
      Finset.single_le_sum (fun x _ => h'.m_nonneg idx x) (Finset.mem_univ i)
    linarith [h'.b_nonneg idx]
  have h1 := hu' idx
  linarith

/-- For `n ≥ 3` and `g z = 0`, the lemma gives a crisp update with no equivalent unit-scale
representation. The proof forces a row of scale at least 2 in any equivalent representation. -/
lemma zero_entry_breaks_intrinsic_unitScale {n : ℕ} (hn : 3 ≤ n) {g : Fin n → ℝ}
    {z : Fin n} (hz : g z = 0) :
    ∃ (h : BasicInfra n 2) (E : Finset (Fin n)) (hD : 0 < updateWidth h E g),
      IsCrisp h ∧ ∀ {r' : ℕ} (h' : BasicInfra n r'),
        Represents h' (update h E g hD) → ¬ IsUnitScale h' := by
  have hij_exists : ∃ i j : Fin n, i ≠ z ∧ j ≠ z ∧ i ≠ j := by
    have hcard : 2 ≤ (Finset.univ.erase z).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.erase z).card)
    exact ⟨i, j, (Finset.mem_erase.mp hi).1, (Finset.mem_erase.mp hj).1, hij⟩
  obtain ⟨i, j, hiz, hjz, hij⟩ := hij_exists
  let r0 : AMeasure n := ⟨fun x => if x = i then 1 else 0, 0⟩
  let r1 : AMeasure n := ⟨fun x => if x = j then 1 / 2 else if x = z then 1 / 2 else 0, 0⟩
  let rows : Fin 2 → AMeasure n := ![r0, r1]
  have hsum_r0 : ∀ f : Fin n → ℝ, evalRow r0 f = f i := fun f => by
    unfold evalRow r0; simp
  have hsum_r1 : ∀ f : Fin n → ℝ, evalRow r1 f = (1 / 2) * f j + (1 / 2) * f z := fun f => by
    unfold evalRow r1
    rw [add_zero]
    have hpt : (∑ x : Fin n, (if x = j then (1 / 2 : ℝ) else if x = z then 1 / 2 else 0) * f x) =
        (∑ x : Fin n, if x = j then (1 / 2) * f x else 0) +
        (∑ x : Fin n, if x = z then (1 / 2) * f x else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hxj : x = j
      · subst hxj; simp [hjz]
      · by_cases hxz : x = z
        · subst hxz; simp [hxj]
        · simp [hxj, hxz]
    rw [hpt]; simp
  let h : BasicInfra n 2 :=
    { rows := rows
      rows_pos := by omega
      m_nonneg := fun idx x => by
        fin_cases idx
        · dsimp [rows, r0]; split_ifs <;> norm_num
        · dsimp [rows, r1]; split_ifs <;> norm_num
      b_nonneg := fun idx => by fin_cases idx <;> rfl
      norm_zero := by
        apply le_antisymm
        · exact (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))).trans_eq (by simp [rows, hsum_r0])
        · refine Finset.le_inf' _ _ fun idx _ => ?_
          fin_cases idx <;> simp [rows, hsum_r0, hsum_r1]
      norm_one := by
        apply le_antisymm
        · exact (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))).trans_eq (by simp [rows, hsum_r0])
        · refine Finset.le_inf' _ _ fun idx _ => ?_
          fin_cases idx
          · simp [rows, hsum_r0]
          · simp [rows, hsum_r1]; norm_num }
  have hcrisp : IsCrisp h := fun idx => by
    fin_cases idx
    · refine ⟨rfl, ?_⟩
      simp [h, rows, rowMass, r0]
    · refine ⟨rfl, ?_⟩
      have h1 := hsum_r1 (fun _ => 1)
      norm_num at h1
      simpa [h, rows, rowMass, evalRow, r1] using h1
  let E : Finset (Fin n) := {i, j}
  have hzE : z ∉ E := by simp [E, hiz.symm, hjz.symm]
  have hl0 : eval h (glue E (fun _ => 0) g) = 0 := by
    apply le_antisymm
    · exact (eval_le_row h _ (0 : Fin 2)).trans_eq (by simp [h, rows, hsum_r0, glue, E])
    · refine le_eval h _ fun idx => ?_
      fin_cases idx
      · simp [h, rows, hsum_r0, glue, E]
      · simp [h, rows, hsum_r1, glue, E, hzE, hz]
  have hu1 : eval h (glue E (fun _ => 1) g) = 1 / 2 := by
    apply le_antisymm
    · exact (eval_le_row h _ (1 : Fin 2)).trans_eq (by
        simp [h, rows, hsum_r1, glue, E, hzE, hz])
    · refine le_eval h _ fun idx => ?_
      fin_cases idx
      · simp [h, rows, hsum_r0, glue, E]; norm_num
      · simp [h, rows, hsum_r1, glue, E, hzE, hz]
  have hW : updateWidth h E g = 1 / 2 := by
    unfold updateWidth; rw [hu1, hl0, sub_zero]
  have hD : 0 < updateWidth h E g := by rw [hW]; norm_num
  refine ⟨h, E, hD, hcrisp, ?_⟩
  intro r' h' hrep hu'
  set S_pos := Finset.univ.filter (fun idx : Fin r' => 0 < (h'.rows idx).m j + (h'.rows idx).b)
  have ht_exists : ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 2 ∧
      ∀ idx : Fin r', 0 < (h'.rows idx).m j + (h'.rows idx).b →
        2 * t < (h'.rows idx).m j + (h'.rows idx).b := by
    by_cases hS : S_pos.Nonempty
    · set cmin := S_pos.inf' hS (fun idx => (h'.rows idx).m j + (h'.rows idx).b)
      have hcmin_pos : 0 < cmin := by
        obtain ⟨idx, hidxS, hidx⟩ := Finset.exists_mem_eq_inf' hS
          (fun idx => (h'.rows idx).m j + (h'.rows idx).b)
        rw [show cmin = (h'.rows idx).m j + (h'.rows idx).b from hidx]
        exact (Finset.mem_filter.mp hidxS).2
      refine ⟨min (1 / 2) (cmin / 4), lt_min (by norm_num) (by linarith), min_le_left _ _, ?_⟩
      intro idx hidx_pos
      have hc_le : cmin ≤ (h'.rows idx).m j + (h'.rows idx).b :=
        Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hidx_pos⟩)
      have ht_le : min (1 / 2) (cmin / 4) ≤ cmin / 4 := min_le_right _ _
      linarith
    · refine ⟨1 / 2, by norm_num, le_rfl, fun idx hidx_pos => ?_⟩
      exfalso
      exact hS ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hidx_pos⟩⟩
  obtain ⟨t, ht_pos, ht_le, ht_lt⟩ := ht_exists
  let ft : Fin n → ℝ := fun x => if x = i then t else if x = j then 1 else 0
  have hft_unit : ∀ x : Fin n, 0 ≤ ft x ∧ ft x ≤ 1 := fun x => by
    dsimp [ft]; split_ifs
    · exact ⟨ht_pos.le, by linarith⟩
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have heval_upd : eval (update h E g hD) ft = 2 * t := by
    rw [eval_update, hl0, hW, sub_zero]
    have hgl : eval h (glue E ft g) = t := by
      apply le_antisymm
      · exact (eval_le_row h _ (0 : Fin 2)).trans_eq (by simp [h, rows, hsum_r0, glue, E, ft])
      · refine le_eval h _ fun idx => ?_
        fin_cases idx
        · simp [h, rows, hsum_r0, glue, E, ft]
        · simp [h, rows, hsum_r1, glue, E, ft, hzE, hz, hij.symm]
          linarith
    rw [hgl]; ring
  have heval' : eval h' ft = 2 * t := (hrep ft hft_unit).trans heval_upd
  obtain ⟨idx, hidx⟩ := exists_row_eq_eval h' ft
  rw [heval'] at hidx
  have hsum_ft : (∑ x : Fin n, (h'.rows idx).m x * ft x) =
      (h'.rows idx).m i * t + (h'.rows idx).m j := by
    have hpt : (∑ x : Fin n, (h'.rows idx).m x * ft x) =
        (∑ x : Fin n, if x = i then (h'.rows idx).m x * t else 0) +
        (∑ x : Fin n, if x = j then (h'.rows idx).m x else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp [ft]
      by_cases hxi : x = i
      · subst hxi; simp [hij]
      · by_cases hxj : x = j
        · subst hxj; simp [hxi]
        · simp [hxi, hxj]
    rw [hpt]; simp
  unfold evalRow at hidx
  rw [hsum_ft] at hidx
  have hmi_nn : 0 ≤ (h'.rows idx).m i * t := mul_nonneg (h'.m_nonneg idx i) ht_pos.le
  have hjb_nn : 0 ≤ (h'.rows idx).m j + (h'.rows idx).b :=
    add_nonneg (h'.m_nonneg idx j) (h'.b_nonneg idx)
  have hjb_zero : (h'.rows idx).m j + (h'.rows idx).b = 0 := by
    rcases hjb_nn.eq_or_lt with h0 | hpos
    · exact h0.symm
    · exfalso; linarith [ht_lt idx hpos]
  have hmi_eq : (h'.rows idx).m i = 2 := by
    have : (h'.rows idx).m i * t = 2 * t := by linarith
    exact mul_right_cancel₀ ht_pos.ne' this
  have hsc_ge : 2 ≤ rowScale (h'.rows idx) := by
    unfold rowScale
    have hle_sum : (h'.rows idx).m i ≤ ∑ x : Fin n, (h'.rows idx).m x :=
      Finset.single_le_sum (fun x _ => h'.m_nonneg idx x) (Finset.mem_univ i)
    linarith [h'.b_nonneg idx]
  have h1 := hu' idx
  linarith

/-- For `n ≥ 2`, unit-range `g` and `g z < 1`, choose `i ≠ z`. Updating the unit-scale rows
`(δ_i, 0)` and `((1/2) δ_z, 1/2)` on `{i}` gives width `(1 + g z)/2 ∈ [1/2, 1)` and admits no
equivalent unit-scale finite representation on the utility cube. -/
lemma non_one_breaks_intrinsic_unitScale_two {n : ℕ} (hn : 2 ≤ n) {g : Fin n → ℝ}
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1) {z : Fin n} (hz : g z < 1) :
    ∃ (h : BasicInfra n 2) (E : Finset (Fin n)) (hD : 0 < updateWidth h E g),
      IsUnitScale h ∧
      ∀ {r' : ℕ} (h' : BasicInfra n r'),
        Represents h' (update h E g hD) → ¬ IsUnitScale h' := by
  have hi_exists : ∃ i : Fin n, i ≠ z := by
    by_cases hz0 : z = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by intro heq; rw [hz0] at heq; simp only [Fin.mk.injEq] at heq; omega⟩
    · exact ⟨⟨0, by omega⟩, Ne.symm hz0⟩
  obtain ⟨i, hiz⟩ := hi_exists
  let r0 : AMeasure n := ⟨fun x => if x = i then 1 else 0, 0⟩
  let r1 : AMeasure n := ⟨fun x => if x = z then 1 / 2 else 0, 1 / 2⟩
  let rows : Fin 2 → AMeasure n := ![r0, r1]
  have hsum_r0 : ∀ f : Fin n → ℝ, evalRow r0 f = f i := fun f => by
    unfold evalRow r0; simp
  have hsum_r1 : ∀ f : Fin n → ℝ, evalRow r1 f = (1 / 2) * f z + 1 / 2 := fun f => by
    unfold evalRow r1; simp
  have hm_nn : ∀ idx : Fin 2, ∀ x : Fin n, 0 ≤ (rows idx).m x := fun idx x => by
    fin_cases idx
    · dsimp [rows, r0]; split_ifs <;> norm_num
    · dsimp [rows, r1]; split_ifs <;> norm_num
  have hb_nn : ∀ idx : Fin 2, 0 ≤ (rows idx).b := fun idx => by
    fin_cases idx <;> dsimp [rows, r0, r1] <;> norm_num
  let h : BasicInfra n 2 :=
    { rows := rows
      rows_pos := by omega
      m_nonneg := hm_nn
      b_nonneg := hb_nn
      norm_zero := by
        apply le_antisymm
        · exact (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))).trans_eq (by simp [rows, hsum_r0])
        · refine Finset.le_inf' _ _ fun idx _ => ?_
          fin_cases idx <;> simp [rows, hsum_r0, hsum_r1] <;> norm_num
      norm_one := by
        apply le_antisymm
        · exact (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))).trans_eq (by simp [rows, hsum_r0])
        · refine Finset.le_inf' _ _ fun idx _ => ?_
          fin_cases idx <;> simp [rows, hsum_r0, hsum_r1] <;> norm_num }
  have hu : IsUnitScale h := fun idx => by
    fin_cases idx
    · change rowScale r0 = 1
      have := hsum_r0 (fun _ => 1)
      simpa [rowScale, rowMass, evalRow] using this
    · change rowScale r1 = 1
      have := hsum_r1 (fun _ => 1)
      norm_num at this
      simpa [rowScale, rowMass, evalRow] using this
  let E : Finset (Fin n) := {i}
  have hl0 : eval h (glue E (fun _ => 0) g) = 0 := by
    apply le_antisymm
    · exact (eval_le_row h _ (0 : Fin 2)).trans_eq (by simp [h, rows, hsum_r0, glue, E])
    · refine le_eval h _ fun idx => ?_
      fin_cases idx
      · simp [h, rows, hsum_r0, glue, E]
      · simp [h, rows, hsum_r1, glue, E, hiz.symm]
        linarith [(hg z).1]
  have hu1 : eval h (glue E (fun _ => 1) g) = (1 + g z) / 2 := by
    apply le_antisymm
    · exact (eval_le_row h _ (1 : Fin 2)).trans_eq (by
        simp [h, rows, hsum_r1, glue, E, hiz.symm]; ring)
    · refine le_eval h _ fun idx => ?_
      fin_cases idx
      · simp [h, rows, hsum_r0, glue, E]; linarith
      · simp [h, rows, hsum_r1, glue, E, hiz.symm]; linarith
  have hW : updateWidth h E g = (1 + g z) / 2 := by
    unfold updateWidth; rw [hu1, hl0, sub_zero]
  have hD : 0 < updateWidth h E g := by rw [hW]; linarith [(hg z).1]
  have hD_lt_one : updateWidth h E g < 1 := by rw [hW]; linarith
  refine ⟨h, E, hD, hu, ?_⟩
  intro r' h' hrep hu'
  let D := updateWidth h E g
  let fD : Fin n → ℝ := fun x => if x = i then D else 0
  have hfD_unit : ∀ x, 0 ≤ fD x ∧ fD x ≤ 1 := fun x => by
    dsimp [fD]
    split_ifs
    · exact ⟨hD.le, hD_lt_one.le⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hgl : eval h (glue E fD g) = D := by
    apply le_antisymm
    · exact (eval_le_row h _ (0 : Fin 2)).trans_eq (by simp [h, rows, hsum_r0, glue, E, fD])
    · refine le_eval h _ fun idx => ?_
      fin_cases idx
      · simp [h, rows, hsum_r0, glue, E, fD]
      · simp [h, rows, hsum_r1, glue, E, hiz.symm, D, hW]; linarith
  have heval_upd : eval (update h E g hD) fD = 1 := by
    rw [eval_update, hl0, sub_zero, hgl]
    exact div_self hD.ne'
  have heval' : eval h' fD = 1 := (hrep fD hfD_unit).trans heval_upd
  obtain ⟨idx0, hidx0⟩ := exists_row_eq_eval h' (fun _ => 0)
  rw [eval_zero] at hidx0
  have hb0 : (h'.rows idx0).b = 0 := by
    simpa [evalRow] using hidx0
  have hmass0 : rowMass (h'.rows idx0) = 1 := by
    have hsc := hu' idx0
    unfold rowScale at hsc
    unfold rowMass
    linarith
  have hmi_le : (h'.rows idx0).m i ≤ 1 := by
    have hle_sum : (h'.rows idx0).m i ≤ rowMass (h'.rows idx0) :=
      Finset.single_le_sum (fun x _ => h'.m_nonneg idx0 x) (Finset.mem_univ i)
    linarith
  have hle_eval : eval h' fD ≤ (h'.rows idx0).m i * D := by
    have h1 := eval_le_row h' fD idx0
    unfold evalRow at h1
    rw [hb0, add_zero] at h1
    have hsum : (∑ x : Fin n, (h'.rows idx0).m x * fD x) = (h'.rows idx0).m i * D := by
      simp [fD]
    rwa [hsum] at h1
  nlinarith

/-- Part 4.3: Uniqueness of the one-padded (`g ≡ 1` / `α = 1`) update:
(1) On every `n ≥ 2`, `g ≡ 1` is the unique unit-range continuation preserving `IsUnitScale`.
(2) On every `n ≥ 2`, `g ≡ 1` is likewise unique for intrinsic unit-scale closure.
(3) Among constant `α ∈ [0, 1]`, `α = 1` is the unique value simultaneously closing
`IsUnitScale`, eliminating the crisp-vs-unit-scale separation for all `k ≥ 2`, and preserving
the time-uniform `1 - 1 / k` dynamic-inconsistency bound across all `t ≥ 0` sequential updates
(`SeqUpdate`) starting from any unit-scale basic infradistribution. -/
theorem kosoy_one_padded_uniqueness :
    (∀ {n : ℕ} (_ : 2 ≤ n) (g : Fin n → ℝ) (_ : ∀ i, 0 ≤ g i ∧ g i ≤ 1),
      (g = fun _ => 1) ↔
        ∀ {r : ℕ} (h : BasicInfra n r) (_ : IsUnitScale h) (E : Finset (Fin n))
          (hD : 0 < updateWidth h E g), IsUnitScale (update h E g hD)) ∧
    (∀ {n : ℕ} (_ : 2 ≤ n) (g : Fin n → ℝ) (_ : ∀ i, 0 ≤ g i ∧ g i ≤ 1),
      (g = fun _ => 1) ↔
        ∀ {r : ℕ} (h : BasicInfra n r) (_ : IsUnitScale h) (E : Finset (Fin n))
          (hD : 0 < updateWidth h E g),
          ∃ (r' : ℕ) (h' : BasicInfra n r'),
            Represents h' (update h E g hD) ∧ IsUnitScale h') ∧
    (∀ {α : ℝ} (_ : 0 ≤ α) (_ : α ≤ 1),
      α = 1 ↔
        (∀ {n r : ℕ} (h : BasicInfra n r) (_ : IsUnitScale h) (E : Finset (Fin n))
          (hD : 0 < updateWidth h E (fun _ => α)), IsUnitScale (update h E (fun _ => α) hD)) ∧
        (∀ {k : ℕ}, 2 ≤ k →
          max (((k : ℝ) * (1 - α)) / ((k : ℝ) - ((k : ℝ) - 1) * α)) (1 - 1 / (k : ℝ)) =
            max (1 - α) (1 - 1 / (k : ℝ))) ∧
        (∀ {n r k m t : ℕ} (_ : 2 ≤ k) (h : BasicInfra n r) (_ : IsUnitScale h)
          (F : Fin t → Finset (Fin n))
          (h' : BasicInfra n r) (_ : SeqUpdate (fun _ => α) h F h')
          (dp : DecisionProblem n k m)
          (hD : ∀ j, 0 < updateWidth h' (dp.event j) (fun _ => α))
          (π : Fin k → Fin m)
          (_ : IsCondOpt h' dp α hD π),
          V_ex h' dp - V_alpha h' dp π ≤ 1 - 1 / (k : ℝ))) := by
  have hpart1 : ∀ {n : ℕ} (_ : 2 ≤ n) (g : Fin n → ℝ) (_ : ∀ i, 0 ≤ g i ∧ g i ≤ 1),
      (g = fun _ => 1) ↔
        ∀ {r : ℕ} (h : BasicInfra n r) (_ : IsUnitScale h) (E : Finset (Fin n))
          (hD : 0 < updateWidth h E g), IsUnitScale (update h E g hD) := by
    intro n hn g hg
    constructor
    · rintro rfl r h hu E hD
      exact update_one_preserves_isUnitScale hu E hD
    · intro hclosed
      funext z
      by_contra hne
      have hz_lt : g z < 1 := lt_of_le_of_ne (hg z).2 hne
      obtain ⟨h, E, hD, hcrisp, hnot_u, _⟩ := non_one_breaks_unitScale hn hg hz_lt
      exact hnot_u (hclosed h (isCrisp_imp_isUnitScale hcrisp) E hD)
  have hpart2 : ∀ {n : ℕ} (_ : 2 ≤ n) (g : Fin n → ℝ) (_ : ∀ i, 0 ≤ g i ∧ g i ≤ 1),
      (g = fun _ => 1) ↔
        ∀ {r : ℕ} (h : BasicInfra n r) (_ : IsUnitScale h) (E : Finset (Fin n))
          (hD : 0 < updateWidth h E g),
          ∃ (r' : ℕ) (h' : BasicInfra n r'),
            Represents h' (update h E g hD) ∧ IsUnitScale h' := by
    intro n hn g hg
    constructor
    · rintro rfl r h hu E hD
      exact ⟨r, update h E (fun _ => 1) hD, Represents.refl _,
        update_one_preserves_isUnitScale hu E hD⟩
    · intro hclosed
      funext z
      by_contra hne
      have hz_lt : g z < 1 := lt_of_le_of_ne (hg z).2 hne
      obtain ⟨h, E, hD, hu, hnot⟩ := non_one_breaks_intrinsic_unitScale_two hn hg hz_lt
      obtain ⟨r', h', hrep, hu'⟩ := hclosed h hu E hD
      exact hnot h' hrep hu'
  refine ⟨hpart1, hpart2, ?_⟩
  intro α hα0 hα1
  constructor
  · rintro rfl
    refine ⟨?_, ?_, ?_⟩
    · intro n r h hu E hD
      exact update_one_preserves_isUnitScale hu E hD
    · intro k hk
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h0 : ((k : ℝ) * (1 - (1 : ℝ))) / ((k : ℝ) - ((k : ℝ) - 1) * (1 : ℝ)) = 0 := by
        simp
      rw [h0, sub_self]
    · intro n r k m t hk h hu F h' hseq dp hD π hopt
      obtain ⟨hDF, rfl, _, _⟩ :=
        (seqUpdate_eq_interEvents h F (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩)).1 h' hseq
      have hu' : IsUnitScale (update h (interEvents F) (fun _ => 1) hDF) :=
        update_one_preserves_isUnitScale hu (interEvents F) hDF
      have hsc' : upperScale (update h (interEvents F) (fun _ => 1) hDF) ≤ 1 :=
        (isUnitScale_iff_upperScale_le_one _).mp hu'
      have hbound := unified_scaleL_upper_self hk zero_le_one le_rfl le_rfl
        (update h (interEvents F) (fun _ => 1) hDF) hsc' dp hD π hopt
      have hsimp : min 1 (max (((k : ℝ) * (1 - (1 : ℝ)) + (1 : ℝ) * ((k : ℝ) - 1) * ((1 : ℝ) - 1)) /
            ((k : ℝ) - ((k : ℝ) - 1) * (1 : ℝ)))
          ((((k : ℝ) - 1) / (k : ℝ)) * 1)) = 1 - 1 / (k : ℝ) := by
        rw [unitScale_formula_eq hk zero_le_one le_rfl]
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hpos : (0 : ℝ) ≤ 1 - 1 / (k : ℝ) := by
          have : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
          linarith
        have h0 : ((k : ℝ) * (1 - (1 : ℝ))) / ((k : ℝ) - ((k : ℝ) - 1) * (1 : ℝ)) = 0 := by simp
        rw [h0, max_eq_right hpos]
      linarith
  · rintro ⟨hclosed, _, _⟩
    have h1 := (hpart1 (by omega : 2 ≤ 2) (fun _ : Fin 2 => α) (fun _ => ⟨hα0, hα1⟩)).mpr
      (fun h hu E hD => hclosed h hu E hD)
    exact congr_fun h1 0

end InfraBayesianUpdateUniqueness
