/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import InfraBayesianUpdateUniqueness.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Basic Properties, Update Closure, Domain Monotonicity, and Commutativity (Part 3)

Proves basic evaluation properties of `BasicInfra`, representation transfer lemmas for
`Represents`, and all five theorems of Part 3:
- `update_preserves_basic_infra`
- `updateWidth_inter_le_min`
- `updateWidth_compose`
- `update_commutes_rows_and_eval`
- `seqUpdate_eq_interEvents`
-/

@[expose] public section

namespace InfraBayesianUpdateUniqueness

/-! ### Basic evaluation lemmas -/

lemma univ_fin_nonempty {r : ℕ} (hr : 0 < r) : (Finset.univ : Finset (Fin r)).Nonempty :=
  Finset.univ_nonempty_iff.mpr ⟨⟨0, hr⟩⟩

lemma eval_le_row {n r : ℕ} (h : BasicInfra n r) (f : Fin n → ℝ) (idx : Fin r) :
    eval h f ≤ evalRow (h.rows idx) f :=
  Finset.inf'_le (fun j => evalRow (h.rows j) f) (Finset.mem_univ idx)

lemma le_eval {n r : ℕ} (h : BasicInfra n r) (f : Fin n → ℝ) {c : ℝ}
    (hc : ∀ idx : Fin r, c ≤ evalRow (h.rows idx) f) :
    c ≤ eval h f :=
  Finset.le_inf' (univ_fin_nonempty h.rows_pos) (fun j => evalRow (h.rows j) f)
    (fun idx _ => hc idx)

lemma exists_row_eq_eval {n r : ℕ} (h : BasicInfra n r) (f : Fin n → ℝ) :
    ∃ idx : Fin r, evalRow (h.rows idx) f = eval h f := by
  obtain ⟨idx, _, hidx⟩ := Finset.exists_mem_eq_inf' (univ_fin_nonempty h.rows_pos)
    (fun j => evalRow (h.rows j) f)
  exact ⟨idx, hidx.symm⟩

lemma eval_zero {n r : ℕ} (h : BasicInfra n r) : eval h (fun _ => 0) = 0 :=
  h.norm_zero

lemma eval_one {n r : ℕ} (h : BasicInfra n r) : eval h (fun _ => 1) = 1 :=
  h.norm_one

lemma evalRow_mono {n : ℕ} {μ : AMeasure n} (hm : ∀ i, 0 ≤ μ.m i)
    {f g : Fin n → ℝ} (hfg : ∀ i, f i ≤ g i) :
    evalRow μ f ≤ evalRow μ g := by
  unfold evalRow
  have hsum : (∑ i : Fin n, μ.m i * f i) ≤ ∑ i : Fin n, μ.m i * g i :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hfg i) (hm i)
  linarith

lemma eval_mono {n r : ℕ} (h : BasicInfra n r) {f g : Fin n → ℝ}
    (hfg : ∀ i, f i ≤ g i) :
    eval h f ≤ eval h g :=
  le_eval h g fun idx => (eval_le_row h f idx).trans (evalRow_mono (h.m_nonneg idx) hfg)

lemma eval_nonneg {n r : ℕ} (h : BasicInfra n r) {f : Fin n → ℝ}
    (hf : ∀ i, 0 ≤ f i) :
    0 ≤ eval h f := by
  rw [← eval_zero h]
  exact eval_mono h hf

lemma eval_le_one {n r : ℕ} (h : BasicInfra n r) {f : Fin n → ℝ}
    (hf : ∀ i, f i ≤ 1) :
    eval h f ≤ 1 := by
  rw [← eval_one h]
  exact eval_mono h hf

lemma eval_smul_ge {n r : ℕ} (h : BasicInfra n r) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (f : Fin n → ℝ) :
    α * eval h f ≤ eval h (fun i => α * f i) := by
  refine le_eval h _ fun idx => ?_
  have hle : eval h f ≤ evalRow (h.rows idx) f := eval_le_row h f idx
  have hrow : α * evalRow (h.rows idx) f ≤ evalRow (h.rows idx) (fun i => α * f i) := by
    unfold evalRow
    have hsum : (∑ i : Fin n, (h.rows idx).m i * (α * f i)) =
        α * ∑ i : Fin n, (h.rows idx).m i * f i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hsum, mul_add]
    nlinarith [h.b_nonneg idx]
  exact (mul_le_mul_of_nonneg_left hle hα0).trans hrow

lemma rowScale_le_upperScale {n r : ℕ} (h : BasicInfra n r) (idx : Fin r) :
    rowScale (h.rows idx) ≤ upperScale h :=
  Finset.le_sup' (fun j => rowScale (h.rows j)) (Finset.mem_univ idx)

lemma one_le_rowScale {n r : ℕ} (h : BasicInfra n r) (idx : Fin r) :
    1 ≤ rowScale (h.rows idx) := by
  have h1 : eval h (fun _ => 1) ≤ evalRow (h.rows idx) (fun _ => 1) :=
    eval_le_row h (fun _ => 1) idx
  rw [eval_one] at h1
  simpa [evalRow, rowScale] using h1

lemma one_le_upperScale {n r : ℕ} (h : BasicInfra n r) : 1 ≤ upperScale h :=
  (one_le_rowScale h ⟨0, h.rows_pos⟩).trans (rowScale_le_upperScale h ⟨0, h.rows_pos⟩)

lemma isUnitScale_iff_upperScale_le_one {n r : ℕ} (h : BasicInfra n r) :
    IsUnitScale h ↔ upperScale h ≤ 1 := by
  constructor
  · intro hu
    exact Finset.sup'_le (univ_fin_nonempty h.rows_pos) _ fun idx _ => (hu idx).le
  · intro hle idx
    exact le_antisymm ((rowScale_le_upperScale h idx).trans hle) (one_le_rowScale h idx)

lemma isCrisp_imp_isUnitScale {n r : ℕ} {h : BasicInfra n r} (hc : IsCrisp h) :
    IsUnitScale h := fun idx => by
  rcases hc idx with ⟨hb, hm⟩
  unfold rowScale
  unfold rowMass at hm
  linarith

/-! ### Gluing and update evaluation identities -/

lemma glue_glue {n : ℕ} (E₁ E₂ : Finset (Fin n)) (f g : Fin n → ℝ) :
    glue E₁ (glue E₂ f g) g = glue (E₁ ∩ E₂) f g := by
  funext i
  by_cases h1 : i ∈ E₁ <;> by_cases h2 : i ∈ E₂ <;> simp [glue, h1, h2]

lemma glue_unit {n : ℕ} (E : Finset (Fin n)) {f g : Fin n → ℝ}
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1) :
    ∀ i, 0 ≤ glue E f g i ∧ glue E f g i ≤ 1 := fun i => by
  unfold glue
  split_ifs
  · exact hf i
  · exact hg i

lemma evalRow_updateRows {n r : ℕ} (h : BasicInfra n r)
    (E : Finset (Fin n)) (g f : Fin n → ℝ) (idx : Fin r) :
    evalRow (updateRows h E g idx) f =
      (evalRow (h.rows idx) (glue E f g) - eval h (glue E (fun _ => 0) g)) /
        updateWidth h E g := by
  simp only [evalRow, updateRows, glue]
  have hsum : (∑ i : Fin n, (if i ∈ E then (h.rows idx).m i / updateWidth h E g else 0) * f i) =
      (∑ i : Fin n, if i ∈ E then (h.rows idx).m i * f i else 0) / updateWidth h E g := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  rw [hsum, ← add_div]
  congr 1
  have hsplit : (∑ i : Fin n, if i ∈ E then (h.rows idx).m i * f i else 0) +
      (∑ i : Fin n, (h.rows idx).m i * if i ∈ E then (0 : ℝ) else g i) =
      ∑ i : Fin n, (h.rows idx).m i * if i ∈ E then f i else g i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  linarith

lemma eval_update {n r : ℕ} (h : BasicInfra n r)
    (E : Finset (Fin n)) (g f : Fin n → ℝ) (hD : 0 < updateWidth h E g) :
    eval (update h E g hD) f =
      (eval h (glue E f g) - eval h (glue E (fun _ => 0) g)) / updateWidth h E g := by
  apply le_antisymm
  · obtain ⟨idx, hidx⟩ := exists_row_eq_eval h (glue E f g)
    calc eval (update h E g hD) f
        ≤ evalRow ((update h E g hD).rows idx) f := eval_le_row _ f idx
      _ = (evalRow (h.rows idx) (glue E f g) - eval h (glue E (fun _ => 0) g)) /
            updateWidth h E g := evalRow_updateRows h E g f idx
      _ = (eval h (glue E f g) - eval h (glue E (fun _ => 0) g)) / updateWidth h E g := by
            rw [hidx]
  · refine le_eval (update h E g hD) f fun idx => ?_
    change _ ≤ evalRow (updateRows h E g idx) f
    rw [evalRow_updateRows h E g f idx]
    exact div_le_div_of_nonneg_right
      (sub_le_sub_right (eval_le_row h (glue E f g) idx) _) hD.le

/-! ### Part 3 Theorems -/

/-- Part 3.1: Normalized `g`-counterfactual updating preserves nonnegativity and normalization
of `updateRows`, and implements the exact counterfactual functional formula on every gamble `f`. -/
theorem update_preserves_basic_infra {n r : ℕ} (h : BasicInfra n r)
    (E : Finset (Fin n)) (g : Fin n → ℝ)
    (hD : 0 < updateWidth h E g) :
    (∀ idx i, 0 ≤ (updateRows h E g idx).m i) ∧
    (∀ idx, 0 ≤ (updateRows h E g idx).b) ∧
    evalRows (updateRows h E g) h.rows_pos (fun _ => 0) = 0 ∧
    evalRows (updateRows h E g) h.rows_pos (fun _ => 1) = 1 ∧
    ∀ f : Fin n → ℝ,
      eval (update h E g hD) f =
        (eval h (glue E f g) - eval h (glue E (fun _ => 0) g)) / updateWidth h E g :=
  ⟨(update h E g hD).m_nonneg, (update h E g hD).b_nonneg,
   (update h E g hD).norm_zero, (update h E g hD).norm_one,
   fun f => eval_update h E g f hD⟩

lemma updateWidth_nonneg {n r : ℕ} (h : BasicInfra n r)
    (E : Finset (Fin n)) (g : Fin n → ℝ) :
    0 ≤ updateWidth h E g := by
  unfold updateWidth
  have hle : eval h (glue E (fun _ => 0) g) ≤ eval h (glue E (fun _ => 1) g) :=
    eval_mono h fun i => by
      unfold glue
      split_ifs <;> norm_num
  linarith

lemma updateWidth_mono_event {n r : ℕ} (h : BasicInfra n r)
    {E₁ E₂ : Finset (Fin n)} (hsub : E₁ ⊆ E₂)
    (g : Fin n → ℝ) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1) :
    updateWidth h E₁ g ≤ updateWidth h E₂ g := by
  unfold updateWidth
  have hlo : eval h (glue E₂ (fun _ => 0) g) ≤ eval h (glue E₁ (fun _ => 0) g) :=
    eval_mono h fun i => by
      unfold glue
      by_cases h1 : i ∈ E₁
      · simp [h1, hsub h1]
      · by_cases h2 : i ∈ E₂
        · simp [h1, h2, (hg i).1]
        · simp [h1, h2]
  have hhi : eval h (glue E₁ (fun _ => 1) g) ≤ eval h (glue E₂ (fun _ => 1) g) :=
    eval_mono h fun i => by
      unfold glue
      by_cases h1 : i ∈ E₁
      · simp [h1, hsub h1]
      · by_cases h2 : i ∈ E₂
        · simp [h1, h2, (hg i).2]
        · simp [h1, h2]
  linarith

/-- Part 3.2(a): Domain monotonicity of update width under event intersection. -/
theorem updateWidth_inter_le_min {n r : ℕ} (h : BasicInfra n r)
    (E₁ E₂ : Finset (Fin n)) (g : Fin n → ℝ) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1) :
    0 ≤ updateWidth h (E₁ ∩ E₂) g ∧
    updateWidth h (E₁ ∩ E₂) g ≤ min (updateWidth h E₁ g) (updateWidth h E₂ g) :=
  ⟨updateWidth_nonneg h (E₁ ∩ E₂) g,
   le_min (updateWidth_mono_event h Finset.inter_subset_left g hg)
     (updateWidth_mono_event h Finset.inter_subset_right g hg)⟩

/-- Part 3.2(b): Width factorization `D(h|_{E₁}^{(g)}, E₂, g) = D(h, E₁ ∩ E₂, g) / D(h, E₁, g)`. -/
theorem updateWidth_compose {n r : ℕ} (h : BasicInfra n r)
    (E₁ E₂ : Finset (Fin n)) (g : Fin n → ℝ)
    (hD₁ : 0 < updateWidth h E₁ g) :
    updateWidth (update h E₁ g hD₁) E₂ g =
      updateWidth h (E₁ ∩ E₂) g / updateWidth h E₁ g := by
  unfold updateWidth
  rw [eval_update h E₁ g _ hD₁, eval_update h E₁ g _ hD₁, glue_glue, glue_glue]
  unfold updateWidth
  ring

lemma update_rows_compose {n r : ℕ} (h : BasicInfra n r)
    (E₁ E₂ : Finset (Fin n)) (g : Fin n → ℝ)
    (hD₁ : 0 < updateWidth h E₁ g)
    (hD₁₂ : 0 < updateWidth h (E₁ ∩ E₂) g)
    (hD₂' : 0 < updateWidth (update h E₁ g hD₁) E₂ g) :
    (update (update h E₁ g hD₁) E₂ g hD₂').rows = (update h (E₁ ∩ E₂) g hD₁₂).rows := by
  funext idx
  have hcomp : updateWidth (update h E₁ g hD₁) E₂ g =
      updateWidth h (E₁ ∩ E₂) g / updateWidth h E₁ g :=
    updateWidth_compose h E₁ E₂ g hD₁
  have hD₁_ne : updateWidth h E₁ g ≠ 0 := hD₁.ne'
  have hD₁₂_ne : updateWidth h (E₁ ∩ E₂) g ≠ 0 := hD₁₂.ne'
  ext i
  · change (if i ∈ E₂ then (updateRows h E₁ g idx).m i / updateWidth (update h E₁ g hD₁) E₂ g else 0) =
      if i ∈ E₁ ∩ E₂ then (h.rows idx).m i / updateWidth h (E₁ ∩ E₂) g else 0
    rw [hcomp]
    dsimp only [updateRows]
    by_cases h1 : i ∈ E₁ <;> by_cases h2 : i ∈ E₂ <;> simp [h1, h2]
    field_simp
  · change (evalRow (updateRows h E₁ g idx) (glue E₂ (fun _ => 0) g) -
        eval (update h E₁ g hD₁) (glue E₂ (fun _ => 0) g)) /
        updateWidth (update h E₁ g hD₁) E₂ g =
      (evalRow (h.rows idx) (glue (E₁ ∩ E₂) (fun _ => 0) g) -
        eval h (glue (E₁ ∩ E₂) (fun _ => 0) g)) / updateWidth h (E₁ ∩ E₂) g
    rw [evalRow_updateRows, eval_update, glue_glue, hcomp]
    field_simp
    ring

/-- Part 3.3: Universal row-level and functional commutativity of `g`-counterfactual updating
for any unit-range continuation `g : Fin n → [0, 1]`. -/
theorem update_commutes_rows_and_eval {n r : ℕ} (h : BasicInfra n r)
    (E₁ E₂ : Finset (Fin n)) (g : Fin n → ℝ) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
    (hD₁₂ : 0 < updateWidth h (E₁ ∩ E₂) g) :
    ∃ (hD₁ : 0 < updateWidth h E₁ g) (hD₂ : 0 < updateWidth h E₂ g)
      (hD₁₂' : 0 < updateWidth (update h E₁ g hD₁) E₂ g)
      (hD₂₁' : 0 < updateWidth (update h E₂ g hD₂) E₁ g),
      (update (update h E₁ g hD₁) E₂ g hD₁₂').rows = (update h (E₁ ∩ E₂) g hD₁₂).rows ∧
      (update (update h E₂ g hD₂) E₁ g hD₂₁').rows = (update h (E₁ ∩ E₂) g hD₁₂).rows ∧
      (∀ f : Fin n → ℝ,
        eval (update (update h E₁ g hD₁) E₂ g hD₁₂') f =
          eval (update h (E₁ ∩ E₂) g hD₁₂) f) ∧
      (∀ f : Fin n → ℝ,
        eval (update (update h E₂ g hD₂) E₁ g hD₂₁') f =
          eval (update h (E₁ ∩ E₂) g hD₁₂) f) := by
  have hle := (updateWidth_inter_le_min h E₁ E₂ g hg).2
  have hD₁ : 0 < updateWidth h E₁ g := lt_of_lt_of_le hD₁₂ (le_trans hle (min_le_left _ _))
  have hD₂ : 0 < updateWidth h E₂ g := lt_of_lt_of_le hD₁₂ (le_trans hle (min_le_right _ _))
  have hD₁₂' : 0 < updateWidth (update h E₁ g hD₁) E₂ g := by
    rw [updateWidth_compose h E₁ E₂ g hD₁]
    exact div_pos hD₁₂ hD₁
  have hD₂₁_raw : 0 < updateWidth h (E₂ ∩ E₁) g := by
    rwa [Finset.inter_comm]
  have hD₂₁' : 0 < updateWidth (update h E₂ g hD₂) E₁ g := by
    rw [updateWidth_compose h E₂ E₁ g hD₂]
    exact div_pos hD₂₁_raw hD₂
  have hrows1 := update_rows_compose h E₁ E₂ g hD₁ hD₁₂ hD₁₂'
  have hrows2 : (update (update h E₂ g hD₂) E₁ g hD₂₁').rows =
      (update h (E₁ ∩ E₂) g hD₁₂).rows := by
    rw [update_rows_compose h E₂ E₁ g hD₂ hD₂₁_raw hD₂₁']
    simp only [update, updateRows, Finset.inter_comm]
  refine ⟨hD₁, hD₂, hD₁₂', hD₂₁', hrows1, hrows2, ?_, ?_⟩
  · intro f
    simp only [eval, evalRows, hrows1]
  · intro f
    simp only [eval, evalRows, hrows2]

/-! ### Sequential `t`-step update induction (`SeqUpdate` ↔ `interEvents`) -/

lemma basicInfra_ext {n r : ℕ} {h₁ h₂ : BasicInfra n r}
    (hrows : h₁.rows = h₂.rows) : h₁ = h₂ := by
  cases h₁
  cases h₂
  simp only [BasicInfra.mk.injEq]
  exact hrows

lemma glue_univ {n : ℕ} (f g : Fin n → ℝ) : glue Finset.univ f g = f := by
  funext i; simp [glue]

lemma updateWidth_univ {n r : ℕ} (h : BasicInfra n r) (g : Fin n → ℝ) :
    updateWidth h Finset.univ g = 1 := by
  unfold updateWidth
  rw [glue_univ, glue_univ, eval_one, eval_zero, sub_zero]

lemma update_univ_rows {n r : ℕ} (h : BasicInfra n r) (g : Fin n → ℝ)
    (hD : 0 < updateWidth h Finset.univ g) :
    (update h Finset.univ g hD).rows = h.rows := by
  funext idx
  have hW : updateWidth h Finset.univ g = 1 := updateWidth_univ h g
  ext i
  · change (if i ∈ (Finset.univ : Finset (Fin n)) then (h.rows idx).m i / updateWidth h Finset.univ g else 0) =
      (h.rows idx).m i
    simp [hW]
  · change (evalRow (h.rows idx) (glue Finset.univ (fun _ => 0) g) -
        eval h (glue Finset.univ (fun _ => 0) g)) / updateWidth h Finset.univ g = (h.rows idx).b
    rw [glue_univ, eval_zero, hW]
    simp [evalRow]

lemma interEvents_zero {n : ℕ} (F : Fin 0 → Finset (Fin n)) :
    interEvents F = Finset.univ := by
  ext i
  simp [interEvents]

lemma interEvents_succ {n t : ℕ} (F : Fin (t + 1) → Finset (Fin n)) :
    interEvents F = interEvents (fun s : Fin t => F s.castSucc) ∩ F (Fin.last t) := by
  ext i
  simp only [interEvents, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
  constructor
  · intro h
    exact ⟨fun s => h s.castSucc, h (Fin.last t)⟩
  · rintro ⟨hinit, hlast⟩ s
    exact Fin.lastCases hlast (fun s' => hinit s') s

lemma seqUpdate_to_interEvents {n r t : ℕ} {h h_seq : BasicInfra n r}
    {F : Fin t → Finset (Fin n)} {g : Fin n → ℝ}
    (hseq : SeqUpdate g h F h_seq) :
    ∃ hD : 0 < updateWidth h (interEvents F) g,
      h_seq = update h (interEvents F) g hD := by
  induction hseq with
  | nil h F =>
    have hD : 0 < updateWidth h (interEvents F) g := by
      rw [interEvents_zero, updateWidth_univ]; exact zero_lt_one
    refine ⟨hD, ?_⟩
    apply basicInfra_ext
    have hrows := update_univ_rows h g (by rw [updateWidth_univ]; exact zero_lt_one)
    have heq : (update h (interEvents F) g hD).rows = (update h Finset.univ g (by rw [updateWidth_univ]; exact zero_lt_one)).rows := by
      simp [update, updateRows, interEvents_zero]
    rw [heq, hrows]
  | @snoc t h h_prev F hprev hD_last ih =>
    obtain ⟨hD_init, rfl⟩ := ih
    have hcomp : updateWidth (update h (interEvents fun s => F s.castSucc) g hD_init)
        (F (Fin.last t)) g =
        updateWidth h (interEvents (fun s => F s.castSucc) ∩ F (Fin.last t)) g /
          updateWidth h (interEvents fun s => F s.castSucc) g :=
      updateWidth_compose h (interEvents fun s => F s.castSucc) (F (Fin.last t)) g hD_init
    have hD_inter : 0 < updateWidth h (interEvents (fun s => F s.castSucc) ∩ F (Fin.last t)) g := by
      rw [hcomp] at hD_last
      exact (div_pos_iff_of_pos_right hD_init).mp hD_last
    have hD_full : 0 < updateWidth h (interEvents F) g := by
      rwa [interEvents_succ]
    refine ⟨hD_full, ?_⟩
    apply basicInfra_ext
    have hrows := update_rows_compose h (interEvents fun s => F s.castSucc) (F (Fin.last t)) g
      hD_init hD_inter hD_last
    have hrew : (update h (interEvents (fun s => F s.castSucc) ∩ F (Fin.last t)) g hD_inter).rows =
        (update h (interEvents F) g hD_full).rows := by
      simp only [update, updateRows, interEvents_succ]
    exact hrows.trans hrew

lemma interEvents_to_seqUpdate {n r : ℕ} :
    ∀ {t : ℕ} (h : BasicInfra n r) (F : Fin t → Finset (Fin n)) (g : Fin n → ℝ)
      (_ : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
      (_ : 0 < updateWidth h (interEvents F) g),
      ∃ h_seq : BasicInfra n r, SeqUpdate g h F h_seq
  | 0, h, F, g, _, _ => ⟨h, SeqUpdate.nil h F⟩
  | t + 1, h, F, g, hg, hD => by
    have hD_inter : 0 < updateWidth h (interEvents (fun s : Fin t => F s.castSucc) ∩ F (Fin.last t)) g := by
      rwa [← interEvents_succ]
    have hle := (updateWidth_inter_le_min h (interEvents fun s : Fin t => F s.castSucc) (F (Fin.last t)) g hg).2
    have hD_init : 0 < updateWidth h (interEvents fun s : Fin t => F s.castSucc) g :=
      lt_of_lt_of_le hD_inter (le_trans hle (min_le_left _ _))
    obtain ⟨h_prev, hprev⟩ := interEvents_to_seqUpdate h (fun s : Fin t => F s.castSucc) g hg hD_init
    obtain ⟨hD_init', rfl⟩ := seqUpdate_to_interEvents hprev
    have hD_last : 0 < updateWidth (update h (interEvents fun s : Fin t => F s.castSucc) g hD_init') (F (Fin.last t)) g := by
      rw [updateWidth_compose h (interEvents fun s : Fin t => F s.castSucc) (F (Fin.last t)) g hD_init']
      exact div_pos hD_inter hD_init'
    exact ⟨update (update h (interEvents fun s : Fin t => F s.castSucc) g hD_init') (F (Fin.last t)) g hD_last,
      SeqUpdate.snoc F hprev hD_last⟩

/-- Part 3.4: Sequential `t`-step history equivalence (`t ≥ 0`): for any unit-range
continuation `g : Fin n → [0, 1]` and finite event history `F : Fin t → Finset (Fin n)`,
(1) every valid sequential run `SeqUpdate g h F h_seq` has positive intersection width
`0 < updateWidth h (interEvents F) g` and equals `update h (interEvents F) g hD` identically
(at both row and functional levels);
(2) conversely, whenever `0 < updateWidth h (interEvents F) g`, there exists a valid
sequential run `SeqUpdate g h F h_seq` (with positive update width at every step)
coinciding identically with `update h (interEvents F) g hD`. -/
theorem seqUpdate_eq_interEvents {n r t : ℕ} (h : BasicInfra n r)
    (F : Fin t → Finset (Fin n)) (g : Fin n → ℝ)
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1) :
    (∀ (h_seq : BasicInfra n r), SeqUpdate g h F h_seq →
      ∃ hD : 0 < updateWidth h (interEvents F) g,
        h_seq = update h (interEvents F) g hD ∧
        h_seq.rows = (update h (interEvents F) g hD).rows ∧
        ∀ f : Fin n → ℝ, eval h_seq f = eval (update h (interEvents F) g hD) f) ∧
    (∀ (hD : 0 < updateWidth h (interEvents F) g),
      ∃ h_seq : BasicInfra n r, SeqUpdate g h F h_seq ∧
        h_seq = update h (interEvents F) g hD ∧
        h_seq.rows = (update h (interEvents F) g hD).rows ∧
        ∀ f : Fin n → ℝ, eval h_seq f = eval (update h (interEvents F) g hD) f) := by
  constructor
  · intro h_seq hseq
    obtain ⟨hD, heq⟩ := seqUpdate_to_interEvents hseq
    exact ⟨hD, heq, congrArg BasicInfra.rows heq, fun f => congrArg (fun x => eval x f) heq⟩
  · intro hD
    obtain ⟨h_seq, hseq⟩ := interEvents_to_seqUpdate h F g hg hD
    obtain ⟨_, heq⟩ := seqUpdate_to_interEvents hseq
    exact ⟨h_seq, hseq, heq, congrArg BasicInfra.rows heq, fun f => congrArg (fun x => eval x f) heq⟩

/-! ### Representation transfer lemmas -/

lemma Represents.refl {n r : ℕ} (h : BasicInfra n r) : Represents h h :=
  fun _ _ => rfl

lemma Represents.symm {n r₁ r₂ : ℕ} {h₁ : BasicInfra n r₁} {h₂ : BasicInfra n r₂}
    (hrep : Represents h₁ h₂) : Represents h₂ h₁ :=
  fun f hf => (hrep f hf).symm

lemma Represents.updateWidth_eq {n r₁ r₂ : ℕ} {h₁ : BasicInfra n r₁} {h₂ : BasicInfra n r₂}
    (hrep : Represents h₁ h₂) (E : Finset (Fin n)) {g : Fin n → ℝ}
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1) :
    updateWidth h₁ E g = updateWidth h₂ E g := by
  unfold updateWidth
  rw [hrep _ (glue_unit E (fun _ => ⟨zero_le_one, le_rfl⟩) hg),
      hrep _ (glue_unit E (fun _ => ⟨le_rfl, zero_le_one⟩) hg)]

lemma Represents.eval_update_eq {n r₁ r₂ : ℕ} {h₁ : BasicInfra n r₁} {h₂ : BasicInfra n r₂}
    (hrep : Represents h₁ h₂) (E : Finset (Fin n)) {g : Fin n → ℝ}
    (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1)
    (hD₁ : 0 < updateWidth h₁ E g) (hD₂ : 0 < updateWidth h₂ E g)
    {f : Fin n → ℝ} (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    eval (update h₁ E g hD₁) f = eval (update h₂ E g hD₂) f := by
  rw [eval_update, eval_update,
      hrep _ (glue_unit E hf hg),
      hrep _ (glue_unit E (fun _ => ⟨le_rfl, zero_le_one⟩) hg),
      hrep.updateWidth_eq E hg]

lemma Represents.V_ex_eq {n r₁ r₂ k m : ℕ} {h₁ : BasicInfra n r₁} {h₂ : BasicInfra n r₂}
    (hrep : Represents h₁ h₂) (dp : DecisionProblem n k m) :
    V_ex h₁ dp = V_ex h₂ dp := by
  unfold V_ex
  refine Finset.sup'_congr _ rfl fun π _ => ?_
  exact hrep _ fun i => dp.util_bounds (π (dp.cell i)) i

lemma Represents.V_blind_eq {n r₁ r₂ k m : ℕ} {h₁ : BasicInfra n r₁} {h₂ : BasicInfra n r₂}
    (hrep : Represents h₁ h₂) (dp : DecisionProblem n k m) :
    V_blind h₁ dp = V_blind h₂ dp := by
  unfold V_blind
  refine Finset.sup'_congr _ rfl fun a _ => ?_
  exact hrep _ fun i => dp.util_bounds a i

lemma Represents.V_alpha_eq {n r₁ r₂ k m : ℕ} {h₁ : BasicInfra n r₁} {h₂ : BasicInfra n r₂}
    (hrep : Represents h₁ h₂) (dp : DecisionProblem n k m) (π : Fin k → Fin m) :
    V_alpha h₁ dp π = V_alpha h₂ dp π :=
  hrep _ fun i => dp.util_bounds (π (dp.cell i)) i

lemma Represents.isCondOpt_iff {n r₁ r₂ k m : ℕ} {h₁ : BasicInfra n r₁} {h₂ : BasicInfra n r₂}
    (hrep : Represents h₁ h₂) (dp : DecisionProblem n k m)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hD₁ : ∀ j, 0 < updateWidth h₁ (dp.event j) (fun _ => α))
    (hD₂ : ∀ j, 0 < updateWidth h₂ (dp.event j) (fun _ => α))
    (π : Fin k → Fin m) :
    IsCondOpt h₁ dp α hD₁ π ↔ IsCondOpt h₂ dp α hD₂ π := by
  have hg : ∀ _ : Fin n, 0 ≤ α ∧ α ≤ 1 := fun _ => ⟨hα0, hα1⟩
  constructor <;> intro hopt j a
  · have h1 := hopt j a
    rw [hrep.eval_update_eq (dp.event j) hg (hD₁ j) (hD₂ j) (dp.util_bounds a),
        hrep.eval_update_eq (dp.event j) hg (hD₁ j) (hD₂ j) (dp.util_bounds (π j))] at h1
    exact h1
  · have h2 := hopt j a
    rw [hrep.eval_update_eq (dp.event j) hg (hD₁ j) (hD₂ j) (dp.util_bounds a),
        hrep.eval_update_eq (dp.event j) hg (hD₁ j) (hD₂ j) (dp.util_bounds (π j))]
    exact h2

end InfraBayesianUpdateUniqueness
