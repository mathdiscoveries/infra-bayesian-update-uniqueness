/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import InfraBayesianUpdateUniqueness.Commutativity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Common Master Inequality and Exact Dynamic-Inconsistency Upper Bounds (Parts 1.1, 2, 4.2)

Proves the unified master inequality
`k * α * V_ex ≤ V_α + (k - 1) * (α * m*(Ω) + b*)`
and derives from it:
- `crisp_dynamic_inconsistency_upper` (Part 1.1)
- `unified_scaleL_upper` (Part 2)
- `alpha_zero_nonattainment` (Part 2(a))
- threshold & separation algebra for Part 2(a) and Part 2(b)
- `post_update_upper_of_conservation` (Part 4.2 upper bound from `α * m*(Ω) + b* ≤ 1`)
-/

@[expose] public section

namespace InfraBayesianUpdateUniqueness

lemma V_blind_le_V_ex {n r k m : ℕ} (h : BasicInfra n r) (dp : DecisionProblem n k m) :
    V_blind h dp ≤ V_ex h dp := by
  unfold V_blind V_ex
  refine Finset.sup'_le _ _ fun a _ => ?_
  have hpay : dp.policyPayoff (fun _ => a) = dp.util a := rfl
  rw [← hpay]
  exact Finset.le_sup' (fun π : Fin k → Fin m => eval h (dp.policyPayoff π))
    (Finset.mem_univ (fun _ => a))

lemma V_ex_nonneg {n r k m : ℕ} (h : BasicInfra n r) (dp : DecisionProblem n k m) :
    0 ≤ V_ex h dp := by
  have h0 : (0 : ℝ) ≤ eval h (dp.util ⟨0, dp.acts_pos⟩) :=
    eval_nonneg h fun i => (dp.util_bounds ⟨0, dp.acts_pos⟩ i).1
  have h1 : eval h (dp.util ⟨0, dp.acts_pos⟩) ≤ V_blind h dp := by
    unfold V_blind
    exact Finset.le_sup' (fun a : Fin m => eval h (dp.util a))
      (Finset.mem_univ ⟨0, dp.acts_pos⟩)
  exact (h0.trans h1).trans (V_blind_le_V_ex h dp)

lemma V_ex_le_one {n r k m : ℕ} (h : BasicInfra n r) (dp : DecisionProblem n k m) :
    V_ex h dp ≤ 1 := by
  unfold V_ex
  refine Finset.sup'_le _ _ fun π _ => ?_
  exact eval_le_one h fun i => (dp.util_bounds (π (dp.cell i)) i).2

lemma V_alpha_nonneg {n r k m : ℕ} (h : BasicInfra n r) (dp : DecisionProblem n k m)
    (π : Fin k → Fin m) :
    0 ≤ V_alpha h dp π :=
  eval_nonneg h fun i => (dp.util_bounds (π (dp.cell i)) i).1

lemma V_alpha_le_one {n r k m : ℕ} (h : BasicInfra n r) (dp : DecisionProblem n k m)
    (π : Fin k → Fin m) :
    V_alpha h dp π ≤ 1 :=
  eval_le_one h fun i => (dp.util_bounds (π (dp.cell i)) i).2

lemma StrictCondPref.isCondOpt {n r k m : ℕ} {h : BasicInfra n r}
    {dp : DecisionProblem n k m} {α : ℝ}
    {hD : ∀ j, 0 < updateWidth h (dp.event j) (fun _ => α)}
    {π : Fin k → Fin m} (hstrict : StrictCondPref h dp α hD π) :
    IsCondOpt h dp α hD π := fun j a => by
  by_cases ha : a = π j
  · subst ha; exact le_rfl
  · exact (hstrict j a ha).le

/-- Helper: summing `if j₀ = j then x else α` over `j : Fin k` gives `x + (k - 1) * α`. -/
lemma sum_ite_eq_add_const {k : ℕ} (hk : 1 ≤ k) (j₀ : Fin k) (x α : ℝ) :
    (∑ j : Fin k, if j₀ = j then x else α) = x + ((k : ℝ) - 1) * α := by
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin k))
    (fun j => if j₀ = j then x else α) (Finset.mem_univ j₀)
  rw [← hsplit]
  simp only [↓reduceIte]
  congr 1
  have hrest : (∑ j ∈ Finset.univ.erase j₀, if j₀ = j then x else α) =
      ∑ _j ∈ Finset.univ.erase j₀, α := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hne : j₀ ≠ j := (Finset.mem_erase.mp hj).1.symm
    simp [hne]
  rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j₀),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hk, Nat.cast_one]

/-- Common Master Inequality: for any basic infradistribution `h`, `k`-cell decision problem
`dp` (`k ≥ 1`), `α ∈ [0, 1]`, and conditionally optimal policy `π`, an attaining row `idx` for
`V_α(π)` satisfies `k * α * V_ex ≤ V_α + (k - 1) * (α * m_idx(Ω) + b_idx)`. -/
theorem master_inequality {n r k m : ℕ} (hk : 1 ≤ k)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (h : BasicInfra n r) (dp : DecisionProblem n k m)
    (hD : ∀ j, 0 < updateWidth h (dp.event j) (fun _ => α))
    (π : Fin k → Fin m) (hopt : IsCondOpt h dp α hD π) :
    ∃ idx : Fin r,
      evalRow (h.rows idx) (dp.policyPayoff π) = V_alpha h dp π ∧
      (k : ℝ) * α * V_ex h dp ≤
        V_alpha h dp π + ((k : ℝ) - 1) * (α * rowMass (h.rows idx) + (h.rows idx).b) := by
  obtain ⟨idx, hidx⟩ := exists_row_eq_eval h (dp.policyPayoff π)
  refine ⟨idx, hidx, ?_⟩
  obtain ⟨π_opt, _, hπ_opt⟩ := Finset.exists_mem_eq_sup'
    (⟨fun _ => ⟨0, dp.acts_pos⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin k → Fin m)).Nonempty)
    (fun π' : Fin k → Fin m => eval h (dp.policyPayoff π'))
  have hcell : ∀ j : Fin k,
      α * V_ex h dp ≤
        evalRow (h.rows idx) (glue (dp.event j) (dp.util (π j)) (fun _ => α)) := fun j => by
    have hpt : ∀ i : Fin n,
        α * dp.policyPayoff π_opt i ≤
          glue (dp.event j) (dp.util (π_opt j)) (fun _ => α) i := fun i => by
      unfold glue DecisionProblem.event DecisionProblem.policyPayoff
      by_cases hij : dp.cell i = j
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hij, ↓reduceIte]
        nlinarith [(dp.util_bounds (π_opt j) i).1]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hij, ↓reduceIte]
        nlinarith [(dp.util_bounds (π_opt (dp.cell i)) i).2]
    have h1 : α * V_ex h dp ≤
        eval h (glue (dp.event j) (dp.util (π_opt j)) (fun _ => α)) := by
      have hV : V_ex h dp = eval h (dp.policyPayoff π_opt) := hπ_opt
      rw [hV]
      exact (eval_smul_ge h hα0 hα1 (dp.policyPayoff π_opt)).trans (eval_mono h hpt)
    have h2 : eval h (glue (dp.event j) (dp.util (π_opt j)) (fun _ => α)) ≤
        eval h (glue (dp.event j) (dp.util (π j)) (fun _ => α)) := by
      have ho := hopt j (π_opt j)
      rw [eval_update, eval_update] at ho
      have ho' := (div_le_div_iff_of_pos_right (hD j)).mp ho
      linarith
    exact h1.trans (h2.trans (eval_le_row h _ idx))
  have hsum : (∑ _j : Fin k, α * V_ex h dp) ≤
      ∑ j : Fin k, evalRow (h.rows idx) (glue (dp.event j) (dp.util (π j)) (fun _ => α)) :=
    Finset.sum_le_sum fun j _ => hcell j
  have hlhs : (∑ _j : Fin k, α * V_ex h dp) = (k : ℝ) * α * V_ex h dp := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hrhs : (∑ j : Fin k, evalRow (h.rows idx) (glue (dp.event j) (dp.util (π j)) (fun _ => α))) =
      V_alpha h dp π + ((k : ℝ) - 1) * (α * rowMass (h.rows idx) + (h.rows idx).b) := by
    unfold evalRow glue DecisionProblem.event
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Finset.sum_comm]
    have hinner : (∑ i : Fin n, ∑ j : Fin k,
          (h.rows idx).m i * if i ∈ Finset.univ.filter (fun x => dp.cell x = j) then
            dp.util (π j) i else α) =
        (∑ i : Fin n, (h.rows idx).m i * dp.policyPayoff π i) +
          ((k : ℝ) - 1) * α * rowMass (h.rows idx) := by
      have hstep : ∀ i : Fin n,
          (∑ j : Fin k, (h.rows idx).m i *
            if i ∈ Finset.univ.filter (fun x => dp.cell x = j) then dp.util (π j) i else α) =
          (h.rows idx).m i * dp.policyPayoff π i + ((k : ℝ) - 1) * α * (h.rows idx).m i := fun i => by
        rw [← Finset.mul_sum]
        have heq : (∑ j : Fin k,
              if i ∈ Finset.univ.filter (fun x => dp.cell x = j) then dp.util (π j) i else α) =
            ∑ j : Fin k, if dp.cell i = j then dp.policyPayoff π i else α := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hij : dp.cell i = j
          · simp [hij, DecisionProblem.policyPayoff]
          · simp [hij]
        rw [heq, sum_ite_eq_add_const hk (dp.cell i) (dp.policyPayoff π i) α]
        ring
      simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
      rfl
    rw [hinner]
    have hV : V_alpha h dp π = (∑ i : Fin n, (h.rows idx).m i * dp.policyPayoff π i) +
        (h.rows idx).b := hidx.symm
    rw [hV]
    ring
  linarith

/-- Part 1.1 Upper Bound: for every `k ≥ 2`, `α ∈ [0, 1]`, crisp `h`, `k`-partition with
positive update widths, and conditionally optimal policy `π`,
`V_ex - V_α ≤ max (1 - α) (1 - 1 / k)`. -/
theorem crisp_dynamic_inconsistency_upper {n r k m : ℕ} (hk : 2 ≤ k)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (h : BasicInfra n r) (hcrisp : IsCrisp h)
    (dp : DecisionProblem n k m)
    (hD : ∀ j, 0 < updateWidth h (dp.event j) (fun _ => α))
    (π : Fin k → Fin m) (hopt : IsCondOpt h dp α hD π) :
    V_ex h dp - V_alpha h dp π ≤ max (1 - α) (1 - 1 / (k : ℝ)) := by
  have hk1 : 1 ≤ k := by omega
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  obtain ⟨idx, _, hmaster⟩ := master_inequality hk1 hα0 hα1 h dp hD π hopt
  rcases hcrisp idx with ⟨hb, hm⟩
  rw [hb, hm, mul_one, add_zero] at hmaster
  have hv1 : V_ex h dp ≤ 1 := V_ex_le_one h dp
  have hw0 : 0 ≤ V_alpha h dp π := V_alpha_nonneg h dp π
  by_cases hαk : α * (k : ℝ) ≤ 1
  · refine le_trans ?_ (le_max_left _ _)
    nlinarith
  · refine le_trans ?_ (le_max_right _ _)
    push Not at hαk
    by_cases hv : V_ex h dp ≤ 1 - 1 / (k : ℝ)
    · linarith
    · push Not at hv
      have hk_ne : (k : ℝ) ≠ 0 := hkpos.ne'
      have hcalc : (1 - α * (k : ℝ)) * (1 - 1 / (k : ℝ)) + α * ((k : ℝ) - 1) =
          1 - 1 / (k : ℝ) := by
        field_simp
        ring
      nlinarith

/-- Helper: scale-`L` upper bound directly on a representation `h` with `upperScale h ≤ L`. -/
lemma unified_scaleL_upper_self {n r k m : ℕ} (hk : 2 ≤ k)
    {α L : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hL : 1 ≤ L)
    (h : BasicInfra n r) (hscale : upperScale h ≤ L)
    (dp : DecisionProblem n k m)
    (hD : ∀ j, 0 < updateWidth h (dp.event j) (fun _ => α))
    (π : Fin k → Fin m) (hopt : IsCondOpt h dp α hD π) :
    V_ex h dp - V_alpha h dp π ≤
      min 1 (max (((k : ℝ) * (1 - α) + α * ((k : ℝ) - 1) * (L - 1)) /
          ((k : ℝ) - ((k : ℝ) - 1) * α))
        ((((k : ℝ) - 1) / (k : ℝ)) * L)) := by
  have hk1 : 1 ≤ k := by omega
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hd_pos : 0 < (k : ℝ) - ((k : ℝ) - 1) * α := by nlinarith
  have hv1 : V_ex h dp ≤ 1 := V_ex_le_one h dp
  have hw0 : 0 ≤ V_alpha h dp π := V_alpha_nonneg h dp π
  refine le_min (by linarith) ?_
  obtain ⟨idx, hidx, hmaster⟩ := master_inequality hk1 hα0 hα1 h dp hD π hopt
  have hb_le_w : (h.rows idx).b ≤ V_alpha h dp π := by
    rw [← hidx]
    unfold evalRow
    have hsum_nn : 0 ≤ ∑ i : Fin n, (h.rows idx).m i * dp.policyPayoff π i :=
      Finset.sum_nonneg fun i _ =>
        mul_nonneg (h.m_nonneg idx i) (dp.util_bounds (π (dp.cell i)) i).1
    linarith
  have hrow_L : rowMass (h.rows idx) + (h.rows idx).b ≤ L := by
    have hle := (rowScale_le_upperScale h idx).trans hscale
    simpa [rowScale, rowMass] using hle
  have hcons : α * rowMass (h.rows idx) + (h.rows idx).b ≤
      α * L + (1 - α) * V_alpha h dp π := by
    nlinarith
  have hdw : ((k : ℝ) - ((k : ℝ) - 1) * α) * V_alpha h dp π ≥
      α * ((k : ℝ) * V_ex h dp - ((k : ℝ) - 1) * L) := by
    nlinarith
  by_cases hslope : (k : ℝ) * α ≤ (k : ℝ) - ((k : ℝ) - 1) * α
  · refine le_trans ?_ (le_max_left _ _)
    rw [le_div_iff₀ hd_pos]
    nlinarith
  · refine le_trans ?_ (le_max_right _ _)
    push Not at hslope
    by_cases hv : V_ex h dp ≤ (((k : ℝ) - 1) / (k : ℝ)) * L
    · linarith
    · push Not at hv
      have hk_ne : (k : ℝ) ≠ 0 := hkpos.ne'
      have hkey : ((k : ℝ) - ((k : ℝ) - 1) * α) * (V_ex h dp - V_alpha h dp π) ≤
          ((k : ℝ) - ((k : ℝ) - 1) * α) * ((((k : ℝ) - 1) / (k : ℝ)) * L) := by
        have hstep1 : ((k : ℝ) - ((k : ℝ) - 1) * α) * (V_ex h dp - V_alpha h dp π) ≤
            ((k : ℝ) - ((k : ℝ) - 1) * α - (k : ℝ) * α) * V_ex h dp +
              ((k : ℝ) - 1) * α * L := by
          nlinarith
        have hstep2 : ((k : ℝ) - ((k : ℝ) - 1) * α - (k : ℝ) * α) * V_ex h dp +
              ((k : ℝ) - 1) * α * L ≤
            ((k : ℝ) - ((k : ℝ) - 1) * α - (k : ℝ) * α) * ((((k : ℝ) - 1) / (k : ℝ)) * L) +
              ((k : ℝ) - 1) * α * L := by
          nlinarith
        have hstep3 : ((k : ℝ) - ((k : ℝ) - 1) * α - (k : ℝ) * α) *
              ((((k : ℝ) - 1) / (k : ℝ)) * L) + ((k : ℝ) - 1) * α * L =
            ((k : ℝ) - ((k : ℝ) - 1) * α) * ((((k : ℝ) - 1) / (k : ℝ)) * L) := by
          field_simp
          ring
        linarith
      exact le_of_mul_le_mul_left hkey hd_pos

/-- Part 2 Unified Upper Bound: holds for any finite basic infradistribution `h` represented
by some `h'` with `upperScale h' ≤ L` (i.e., `L_int(h) ≤ L`). -/
theorem unified_scaleL_upper {n r r' k m : ℕ} (hk : 2 ≤ k)
    {α L : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hL : 1 ≤ L)
    (h : BasicInfra n r) (h' : BasicInfra n r')
    (hrep : Represents h' h) (hscale : upperScale h' ≤ L)
    (dp : DecisionProblem n k m)
    (hD : ∀ j, 0 < updateWidth h (dp.event j) (fun _ => α))
    (π : Fin k → Fin m) (hopt : IsCondOpt h dp α hD π) :
    V_ex h dp - V_alpha h dp π ≤
      min 1 (max (((k : ℝ) * (1 - α) + α * ((k : ℝ) - 1) * (L - 1)) /
          ((k : ℝ) - ((k : ℝ) - 1) * α))
        ((((k : ℝ) - 1) / (k : ℝ)) * L)) := by
  have hg : ∀ _ : Fin n, 0 ≤ α ∧ α ≤ 1 := fun _ => ⟨hα0, hα1⟩
  have hD' : ∀ j, 0 < updateWidth h' (dp.event j) (fun _ => α) := fun j => by
    rw [hrep.updateWidth_eq (dp.event j) hg]
    exact hD j
  have hopt' : IsCondOpt h' dp α hD' π :=
    (hrep.isCondOpt_iff dp hα0 hα1 hD' hD π).mpr hopt
  rw [← hrep.V_ex_eq dp, ← hrep.V_alpha_eq dp π]
  exact unified_scaleL_upper_self hk hα0 hα1 hL h' hscale dp hD' π hopt'

/-! ### Part 2(a) and Part 2(b) algebraic threshold & separation lemmas -/

lemma unitScale_formula_eq {k : ℕ} (hk : 2 ≤ k) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    min 1 (max (((k : ℝ) * (1 - α) + α * ((k : ℝ) - 1) * ((1 : ℝ) - 1)) /
        ((k : ℝ) - ((k : ℝ) - 1) * α))
      ((((k : ℝ) - 1) / (k : ℝ)) * 1)) =
    max (((k : ℝ) * (1 - α)) / ((k : ℝ) - ((k : ℝ) - 1) * α)) (1 - 1 / (k : ℝ)) := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_ne : (k : ℝ) ≠ 0 := by linarith
  have hd_pos : 0 < (k : ℝ) - ((k : ℝ) - 1) * α := by nlinarith
  have h1 : (((k : ℝ) * (1 - α) + α * ((k : ℝ) - 1) * ((1 : ℝ) - 1)) /
      ((k : ℝ) - ((k : ℝ) - 1) * α)) =
      ((k : ℝ) * (1 - α)) / ((k : ℝ) - ((k : ℝ) - 1) * α) := by ring
  have h2 : (((k : ℝ) - 1) / (k : ℝ)) * 1 = 1 - 1 / (k : ℝ) := by
    field_simp
  rw [h1, h2]
  apply min_eq_right
  refine max_le ?_ ?_
  · rw [div_le_iff₀ hd_pos]
    nlinarith
  · have hpos : (0 : ℝ) < 1 / (k : ℝ) := by positivity
    linarith

lemma scaleL_crossing_iff {k : ℕ} (hk : 2 ≤ k) {L α : ℝ}
    (_hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hL_lt : L < (k : ℝ) / ((k : ℝ) - 1)) :
    ((((k : ℝ) - 1) / (k : ℝ)) * L ≤
        ((k : ℝ) * (1 - α) + α * ((k : ℝ) - 1) * (L - 1)) /
          ((k : ℝ) - ((k : ℝ) - 1) * α)) ↔
      α ≤ (k : ℝ) / (2 * (k : ℝ) - 1) := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hd_pos : 0 < (k : ℝ) - ((k : ℝ) - 1) * α := by nlinarith
  have h2k_pos : 0 < 2 * (k : ℝ) - 1 := by linarith
  have hfactor : 0 < (k : ℝ) - ((k : ℝ) - 1) * L := by
    have hmul := (lt_div_iff₀ hkm1_pos).mp hL_lt
    nlinarith
  rw [le_div_iff₀ hd_pos, le_div_iff₀ h2k_pos]
  have hident : ((k : ℝ) * (1 - α) + α * ((k : ℝ) - 1) * (L - 1)) -
      (((k : ℝ) - 1) / (k : ℝ)) * L * ((k : ℝ) - ((k : ℝ) - 1) * α) =
      (((k : ℝ) - ((k : ℝ) - 1) * L) * ((k : ℝ) - α * (2 * (k : ℝ) - 1))) / (k : ℝ) := by
    field_simp
    ring
  constructor
  · intro hle
    have hdiff : 0 ≤ (((k : ℝ) - ((k : ℝ) - 1) * L) *
        ((k : ℝ) - α * (2 * (k : ℝ) - 1))) / (k : ℝ) := by
      linarith
    have hmul : 0 ≤ ((k : ℝ) - ((k : ℝ) - 1) * L) * ((k : ℝ) - α * (2 * (k : ℝ) - 1)) := by
      exact (div_nonneg_iff.mp hdiff).elim (fun h => h.1) (fun h => by linarith)
    have hnonneg : 0 ≤ (k : ℝ) - α * (2 * (k : ℝ) - 1) :=
      nonneg_of_mul_nonneg_right hmul hfactor
    linarith
  · intro hle
    have hdiff : 0 ≤ (((k : ℝ) - ((k : ℝ) - 1) * L) *
        ((k : ℝ) - α * (2 * (k : ℝ) - 1))) / (k : ℝ) := by
      apply div_nonneg
      · exact mul_nonneg hfactor.le (by linarith)
      · exact hk_pos.le
    linarith

lemma unitScale_threshold_iff {k : ℕ} (hk : 2 ≤ k) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    1 - 1 / (k : ℝ) ≤ ((k : ℝ) * (1 - α)) / ((k : ℝ) - ((k : ℝ) - 1) * α) ↔
      α ≤ (k : ℝ) / (2 * (k : ℝ) - 1) := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have h1lt : (1 : ℝ) < (k : ℝ) / ((k : ℝ) - 1) := by
    rw [lt_div_iff₀ hkm1_pos]
    linarith
  have h := scaleL_crossing_iff hk hα0 hα1 h1lt
  have hk_ne : (k : ℝ) ≠ 0 := by linarith
  have hL1 : (((k : ℝ) - 1) / (k : ℝ)) * 1 = 1 - 1 / (k : ℝ) := by field_simp
  have hnum : ((k : ℝ) * (1 - α) + α * ((k : ℝ) - 1) * ((1 : ℝ) - 1)) = (k : ℝ) * (1 - α) := by
    ring
  rwa [hL1, hnum] at h

lemma crisp_vs_unitScale_strict_sep {k : ℕ} (hk : 2 ≤ k) {α : ℝ}
    (hα_pos : 0 < α) (hα_lt : α < (k : ℝ) / (2 * (k : ℝ) - 1)) :
    max (1 - α) (1 - 1 / (k : ℝ)) <
      max (((k : ℝ) * (1 - α)) / ((k : ℝ) - ((k : ℝ) - 1) * α)) (1 - 1 / (k : ℝ)) := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) - 1 := by linarith
  have hα_lt1 : α < 1 := by
    have : (k : ℝ) / (2 * (k : ℝ) - 1) ≤ 1 := by
      rw [div_le_iff₀ h2k_pos]; linarith
    linarith
  have hd_pos : 0 < (k : ℝ) - ((k : ℝ) - 1) * α := by nlinarith
  have hlt1 : 1 - α < ((k : ℝ) * (1 - α)) / ((k : ℝ) - ((k : ℝ) - 1) * α) := by
    rw [lt_div_iff₀ hd_pos]
    have hpos : 0 < (1 - α) * ((k : ℝ) - 1) * α := by
      have h1 : 0 < 1 - α := by linarith
      have h2 : 0 < (k : ℝ) - 1 := by linarith
      positivity
    linarith
  have hlt2 : 1 - 1 / (k : ℝ) < ((k : ℝ) * (1 - α)) / ((k : ℝ) - ((k : ℝ) - 1) * α) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    have hmul : α * (2 * (k : ℝ) - 1) < (k : ℝ) := (lt_div_iff₀ h2k_pos).mp hα_lt
    rw [lt_div_iff₀ hd_pos]
    have hident : (k : ℝ) * (1 - α) - (1 - 1 / (k : ℝ)) * ((k : ℝ) - ((k : ℝ) - 1) * α) =
        ((k : ℝ) - α * (2 * (k : ℝ) - 1)) / (k : ℝ) := by
      field_simp
      ring
    have hpos : 0 < ((k : ℝ) - α * (2 * (k : ℝ) - 1)) / (k : ℝ) :=
      div_pos (by linarith) hk_pos
    linarith
  exact max_lt (hlt1.trans_le (le_max_left _ _)) (hlt2.trans_le (le_max_left _ _))

lemma kosoy_formula_eq {k : ℕ} (hk : 2 ≤ k) {L : ℝ} (_hL : 1 ≤ L) :
    min 1 (max (((k : ℝ) * (1 - (1 : ℝ)) + (1 : ℝ) * ((k : ℝ) - 1) * (L - 1)) /
        ((k : ℝ) - ((k : ℝ) - 1) * (1 : ℝ)))
      ((((k : ℝ) - 1) / (k : ℝ)) * L)) =
    min 1 ((((k : ℝ) - 1) / (k : ℝ)) * L) := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hbranch1 : (((k : ℝ) * (1 - (1 : ℝ)) + (1 : ℝ) * ((k : ℝ) - 1) * (L - 1)) /
      ((k : ℝ) - ((k : ℝ) - 1) * (1 : ℝ))) = ((k : ℝ) - 1) * (L - 1) := by
    have hden : (k : ℝ) - ((k : ℝ) - 1) * (1 : ℝ) = 1 := by ring
    rw [hden, div_one]
    ring
  rw [hbranch1]
  by_cases hLcrit : L ≤ (k : ℝ) / ((k : ℝ) - 1)
  · have hle : ((k : ℝ) - 1) * (L - 1) ≤ (((k : ℝ) - 1) / (k : ℝ)) * L := by
      have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
      have hmul := (le_div_iff₀ hkm1_pos).mp hLcrit
      have hdiff : (((k : ℝ) - 1) / (k : ℝ)) * L - ((k : ℝ) - 1) * (L - 1) =
          (((k : ℝ) - 1) * ((k : ℝ) - ((k : ℝ) - 1) * L)) / (k : ℝ) := by
        field_simp
        ring
      have hnn : 0 ≤ (((k : ℝ) - 1) * ((k : ℝ) - ((k : ℝ) - 1) * L)) / (k : ℝ) :=
        div_nonneg (mul_nonneg hkm1_pos.le (by linarith)) hk_pos.le
      linarith
    rw [max_eq_right hle]
  · push Not at hLcrit
    have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
    have hmul := (div_lt_iff₀ hkm1_pos).mp hLcrit
    have hge1 : 1 ≤ (((k : ℝ) - 1) / (k : ℝ)) * L := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hk_pos]
      linarith
    rw [min_eq_left (hge1.trans (le_max_right _ _)), min_eq_left hge1]

lemma kosoy_collapse_threshold_iff {k : ℕ} (hk : 2 ≤ k) {L : ℝ} :
    min 1 ((((k : ℝ) - 1) / (k : ℝ)) * L) = 1 ↔ (k : ℝ) / ((k : ℝ) - 1) ≤ L := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  rw [min_eq_left_iff, div_mul_eq_mul_div, le_div_iff₀ hk_pos, div_le_iff₀ hkm1_pos]
  constructor <;> intro h <;> linarith

/-- Part 2(a) `α = 0` Nonattainment: when a decision problem includes a constant-`1` act
and every cell has positive update width at `α = 0`, any conditionally optimal policy `π`
satisfies `∑_j D(h, E_j, 0) ≤ k * V_α(π)` and strictly `V_ex - V_α < 1`. -/
theorem alpha_zero_nonattainment {n r k m : ℕ} (hk : 2 ≤ k)
    (h : BasicInfra n r) (dp : DecisionProblem n k m)
    (hD : ∀ j, 0 < updateWidth h (dp.event j) (fun _ => 0))
    (a₀ : Fin m) (ha₀ : ∀ i, dp.util a₀ i = 1)
    (π : Fin k → Fin m) (hopt : IsCondOpt h dp 0 hD π) :
    (∑ j : Fin k, updateWidth h (dp.event j) (fun _ => 0)) ≤ (k : ℝ) * V_alpha h dp π ∧
    V_ex h dp - V_alpha h dp π < 1 := by
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  obtain ⟨idx, hidx⟩ := exists_row_eq_eval h (dp.policyPayoff π)
  have hcell : ∀ j : Fin k,
      updateWidth h (dp.event j) (fun _ => 0) ≤
        evalRow (h.rows idx) (glue (dp.event j) (dp.util (π j)) (fun _ => 0)) := fun j => by
    have h0 : glue (dp.event j) (fun _ => (0 : ℝ)) (fun _ => 0) = fun _ => 0 := by
      funext i; unfold glue; split_ifs <;> rfl
    have h1 : eval (update h (dp.event j) (fun _ => 0) (hD j)) (dp.util a₀) = 1 := by
      have haeq : dp.util a₀ = fun _ => 1 := funext ha₀
      rw [haeq, eval_one]
    have ho := hopt j a₀
    rw [h1, eval_update, h0, eval_zero, sub_zero, le_div_iff₀ (hD j), one_mul] at ho
    exact ho.trans (eval_le_row h _ idx)
  have hsum : (∑ j : Fin k, updateWidth h (dp.event j) (fun _ => 0)) ≤
      ∑ j : Fin k, evalRow (h.rows idx) (glue (dp.event j) (dp.util (π j)) (fun _ => 0)) :=
    Finset.sum_le_sum fun j _ => hcell j
  have hrhs : (∑ j : Fin k, evalRow (h.rows idx) (glue (dp.event j) (dp.util (π j)) (fun _ => 0))) =
      (∑ i : Fin n, (h.rows idx).m i * dp.policyPayoff π i) + (k : ℝ) * (h.rows idx).b := by
    unfold evalRow glue DecisionProblem.event
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum]
    have heq : (∑ j : Fin k,
          if i ∈ Finset.univ.filter (fun x => dp.cell x = j) then dp.util (π j) i else (0 : ℝ)) =
        dp.policyPayoff π i := by
      have hrew : (∑ j : Fin k,
            if i ∈ Finset.univ.filter (fun x => dp.cell x = j) then dp.util (π j) i else (0 : ℝ)) =
          ∑ j : Fin k, if dp.cell i = j then dp.policyPayoff π i else (0 : ℝ) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : dp.cell i = j
        · simp [hij, DecisionProblem.policyPayoff]
        · simp [hij]
      rw [hrew, sum_ite_eq_add_const hk1 (dp.cell i) (dp.policyPayoff π i) 0]
      ring
    rw [heq]
  have hsum_nn : 0 ≤ ∑ i : Fin n, (h.rows idx).m i * dp.policyPayoff π i :=
    Finset.sum_nonneg fun i _ =>
      mul_nonneg (h.m_nonneg idx i) (dp.util_bounds (π (dp.cell i)) i).1
  have hV : V_alpha h dp π = (∑ i : Fin n, (h.rows idx).m i * dp.policyPayoff π i) +
      (h.rows idx).b := hidx.symm
  have hbound : (∑ j : Fin k, updateWidth h (dp.event j) (fun _ => 0)) ≤
      (k : ℝ) * V_alpha h dp π := by
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    rw [hrhs] at hsum
    rw [hV]
    nlinarith
  have hDsum_pos : 0 < ∑ j : Fin k, updateWidth h (dp.event j) (fun _ => 0) :=
    Finset.sum_pos (fun j _ => hD j) (univ_fin_nonempty (by omega))
  have hV_pos : 0 < V_alpha h dp π := by nlinarith
  have hVex_le : V_ex h dp ≤ 1 := V_ex_le_one h dp
  exact ⟨hbound, by linarith⟩

/-- Part 4.2 Upper Bound from the conservation inequality `α * m_idx(Ω) + b_idx ≤ 1`. -/
lemma post_update_upper_of_conservation {n r k m : ℕ} (hk : 2 ≤ k)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (h : BasicInfra n r)
    (hcons : ∀ idx : Fin r, α * rowMass (h.rows idx) + (h.rows idx).b ≤ 1)
    (dp : DecisionProblem n k m)
    (hD : ∀ j, 0 < updateWidth h (dp.event j) (fun _ => α))
    (π : Fin k → Fin m) (hopt : IsCondOpt h dp α hD π) :
    V_ex h dp - V_alpha h dp π ≤ min 1 (((k : ℝ) - 1) / ((k : ℝ) * α)) := by
  have hk1 : 1 ≤ k := by omega
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkα_pos : 0 < (k : ℝ) * α := by positivity
  have hv1 : V_ex h dp ≤ 1 := V_ex_le_one h dp
  have hw0 : 0 ≤ V_alpha h dp π := V_alpha_nonneg h dp π
  refine le_min (by linarith) ?_
  obtain ⟨idx, _, hmaster⟩ := master_inequality hk1 hα0.le hα1 h dp hD π hopt
  have hrow := hcons idx
  have hbound : (k : ℝ) * α * V_ex h dp ≤ V_alpha h dp π + ((k : ℝ) - 1) := by
    nlinarith
  by_cases hv : V_ex h dp ≤ ((k : ℝ) - 1) / ((k : ℝ) * α)
  · linarith
  · push Not at hv
    have hkα_gt1 : 1 < (k : ℝ) * α := by
      by_contra hle
      push Not at hle
      have hge1 : 1 ≤ ((k : ℝ) - 1) / ((k : ℝ) * α) := by
        rw [le_div_iff₀ hkα_pos]
        linarith
      linarith
    have hcalc : (1 - (k : ℝ) * α) * (((k : ℝ) - 1) / ((k : ℝ) * α)) + ((k : ℝ) - 1) =
        ((k : ℝ) - 1) / ((k : ℝ) * α) := by
      have hne : (k : ℝ) * α ≠ 0 := hkα_pos.ne'
      field_simp
      ring
    nlinarith

end InfraBayesianUpdateUniqueness
