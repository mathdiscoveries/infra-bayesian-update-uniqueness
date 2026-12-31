/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Basic.Real.Basic

/-!
# Palomar Challenge: Exact Dynamic-Inconsistency Phase Transitions, Post-Update Collapse, and Scale-Invariance Uniqueness of the One-Padded Infra-Bayesian Update

Definitions verbatim as in `InfraBayesianUpdateUniqueness/Defs.lean`; 18 compared theorems
matched by `Solution.lean` via `comparator.json`.
-/

@[expose] public section

namespace InfraBayesianUpdateUniqueness

/-- A finite-space `a`-measure `(m, b)` on `Fin n`: a weight vector `m : Fin n → ℝ`
and an affine offset `b : ℝ`. -/
@[ext]
structure AMeasure (n : ℕ) where
  m : Fin n → ℝ
  b : ℝ

/-- Evaluation of an `a`-measure `μ = (m, b)` on a gamble `f : Fin n → ℝ`:
`⟨m, f⟩ + b = (∑ i, m i * f i) + b`. -/
def evalRow {n : ℕ} (μ : AMeasure n) (f : Fin n → ℝ) : ℝ :=
  (∑ i, μ.m i * f i) + μ.b

/-- Total measure mass `m(Ω) = ∑ i, m i` of an `a`-measure. -/
def rowMass {n : ℕ} (μ : AMeasure n) : ℝ :=
  ∑ i, μ.m i

/-- Upper scale `m(Ω) + b = (∑ i, m i) + b` of an `a`-measure. -/
def rowScale {n : ℕ} (μ : AMeasure n) : ℝ :=
  (∑ i, μ.m i) + μ.b

/-- Event mass `m(E) = ∑ i ∈ E, m i` of an `a`-measure on an event `E ⊆ Fin n`. -/
def eventMass {n : ℕ} (μ : AMeasure n) (E : Finset (Fin n)) : ℝ :=
  ∑ i ∈ E, μ.m i

/-- Minimum evaluation across a nonempty indexed family of `r` `a`-measures on `Fin n`. -/
noncomputable def evalRows {n r : ℕ} (rows : Fin r → AMeasure n) (hr : 0 < r)
    (f : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hr⟩⟩)
    (fun idx => evalRow (rows idx) f)

/-- A normalized finite basic infradistribution on `Fin n`, represented by a nonempty
indexed family of `r` nonnegative `a`-measures satisfying `h(0) = 0` and `h(1) = 1`. -/
structure BasicInfra (n r : ℕ) where
  rows : Fin r → AMeasure n
  rows_pos : 0 < r
  m_nonneg : ∀ idx i, 0 ≤ (rows idx).m i
  b_nonneg : ∀ idx, 0 ≤ (rows idx).b
  norm_zero : evalRows rows rows_pos (fun _ => 0) = 0
  norm_one : evalRows rows rows_pos (fun _ => 1) = 1

/-- Functional evaluation `h(f) = min_{idx} (⟨m_idx, f⟩ + b_idx)` of a finite basic
infradistribution `h` on a gamble `f : Fin n → ℝ`. -/
noncomputable def eval {n r : ℕ} (h : BasicInfra n r) (f : Fin n → ℝ) : ℝ :=
  evalRows h.rows h.rows_pos f

/-- Representation upper scale `L(Θ) = max_{idx} (m_idx(Ω) + b_idx)` of `h`. -/
noncomputable def upperScale {n r : ℕ} (h : BasicInfra n r) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h.rows_pos⟩⟩)
    (fun idx => rowScale (h.rows idx))

/-- Functional representation equivalence on `[0, 1]^n`: `h₁` represents the same
basic infradistribution functional on unit-range gambles as `h₂`. -/
def Represents {n r₁ r₂ : ℕ} (h₁ : BasicInfra n r₁) (h₂ : BasicInfra n r₂) : Prop :=
  ∀ f : Fin n → ℝ, (∀ i, 0 ≤ f i ∧ f i ≤ 1) → eval h₁ f = eval h₂ f

/-- A crisp infradistribution (Walley credal set): every generating `a`-measure has
zero offset `b = 0` and total probability mass `m(Ω) = 1`. -/
def IsCrisp {n r : ℕ} (h : BasicInfra n r) : Prop :=
  ∀ idx : Fin r, (h.rows idx).b = 0 ∧ rowMass (h.rows idx) = 1

/-- A unit-scale (sub-probability) basic infradistribution: every generating `a`-measure
satisfies `m(Ω) + b = 1` (allowing `b > 0`). -/
def IsUnitScale {n r : ℕ} (h : BasicInfra n r) : Prop :=
  ∀ idx : Fin r, rowScale (h.rows idx) = 1

/-- Pointwise event gluing `f · 1_E + g · 1_{Eᶜ}` on `Fin n`. -/
def glue {n : ℕ} (E : Finset (Fin n)) (f g : Fin n → ℝ) : Fin n → ℝ :=
  fun i => if i ∈ E then f i else g i

/-- Minimum row mass `min_{idx} m_idx(F)` of `F ⊆ Fin n`, the lower probability on crisp inputs. -/
noncomputable def lowerEventProb {n r : ℕ} (h : BasicInfra n r)
    (F : Finset (Fin n)) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h.rows_pos⟩⟩)
    (fun idx => eventMass (h.rows idx) F)

/-- Maximum row mass `max_{idx} m_idx(F)` of `F ⊆ Fin n`, the upper probability on crisp inputs. -/
noncomputable def upperEventProb {n r : ℕ} (h : BasicInfra n r)
    (F : Finset (Fin n)) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h.rows_pos⟩⟩)
    (fun idx => eventMass (h.rows idx) F)

/-- Intersection `⋂_{s : Fin t} F s` of a `t`-step event history on `Fin n`. -/
def interEvents {n t : ℕ} (F : Fin t → Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun i => ∀ s : Fin t, i ∈ F s)

/-- Update width (denominator) `D(h, E, g) = h(1_E + g · 1_{Eᶜ}) - h(g · 1_{Eᶜ})`. -/
noncomputable def updateWidth {n r : ℕ} (h : BasicInfra n r)
    (E : Finset (Fin n)) (g : Fin n → ℝ) : ℝ :=
  eval h (glue E (fun _ => 1) g) - eval h (glue E (fun _ => 0) g)

/-- Pushed-forward `a`-measure rows `Θ|_E^{(g)}` under `g`-counterfactual updating. -/
noncomputable def updateRows {n r : ℕ} (h : BasicInfra n r)
    (E : Finset (Fin n)) (g : Fin n → ℝ) : Fin r → AMeasure n :=
  let l := eval h (glue E (fun _ => 0) g)
  let D := updateWidth h E g
  fun idx =>
    { m := fun i => if i ∈ E then (h.rows idx).m i / D else 0
      b := (evalRow (h.rows idx) (glue E (fun _ => 0) g) - l) / D }

/-- Normalized `g`-counterfactual infra-Bayesian update `h|_E^{(g)}` whenever
`updateWidth h E g > 0`. -/
noncomputable def update {n r : ℕ} (h : BasicInfra n r)
    (E : Finset (Fin n)) (g : Fin n → ℝ) (hD : 0 < updateWidth h E g) :
    BasicInfra n r where
  rows := updateRows h E g
  rows_pos := h.rows_pos
  m_nonneg := fun idx i =>
    dite (i ∈ E)
      (fun hi => (div_nonneg (h.m_nonneg idx i) hD.le).trans_eq
        (ite_eq_left_of_eq_true _ _ (eq_true hi)).symm)
      (fun hi => le_of_eq (ite_eq_right_of_eq_false _ _ (eq_false hi)).symm)
  b_nonneg := fun idx =>
    div_nonneg
      (sub_nonneg.mpr
        (Finset.inf'_le (fun j => evalRow (h.rows j) (glue E (fun _ => 0) g))
          (Finset.mem_univ idx)))
      hD.le
  norm_zero :=
    let hne : (Finset.univ : Finset (Fin r)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, h.rows_pos⟩⟩
    let h0 : ∀ idx : Fin r,
        evalRow (updateRows h E g idx) (fun _ => 0) =
          (evalRow (h.rows idx) (glue E (fun _ => 0) g) -
            eval h (glue E (fun _ => 0) g)) / updateWidth h E g :=
      fun idx =>
        (congrArg (fun s => s + (updateRows h E g idx).b)
          ((Finset.sum_congr rfl fun _ _ => mul_zero _).trans Finset.sum_const_zero)).trans
          (zero_add _)
    le_antisymm
      (Exists.elim
        (Finset.exists_mem_eq_inf' hne
          (fun idx => evalRow (h.rows idx) (glue E (fun _ => 0) g)))
        fun idx hidx =>
          (Finset.inf'_le (fun j => evalRow (updateRows h E g j) (fun _ => 0))
            (Finset.mem_univ idx)).trans_eq
            ((h0 idx).trans
              ((congrArg (fun x => (x - eval h (glue E (fun _ => 0) g)) / updateWidth h E g)
                  hidx.2.symm).trans
                ((congrArg (· / updateWidth h E g) (sub_self _)).trans (zero_div _)))))
      (Finset.le_inf' hne _ fun idx _ =>
        (h0 idx).symm ▸
          div_nonneg
            (sub_nonneg.mpr
              (Finset.inf'_le (fun j => evalRow (h.rows j) (glue E (fun _ => 0) g))
                (Finset.mem_univ idx)))
            hD.le)
  norm_one :=
    let hne : (Finset.univ : Finset (Fin r)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, h.rows_pos⟩⟩
    let D := updateWidth h E g
    let l := eval h (glue E (fun _ => 0) g)
    let hrow : ∀ idx : Fin r,
        evalRow (updateRows h E g idx) (fun _ => 1) =
          (evalRow (h.rows idx) (glue E (fun _ => 1) g) - l) / D :=
      fun idx =>
        let hsum : (∑ i : Fin n, (updateRows h E g idx).m i * 1) =
            (∑ i : Fin n, if i ∈ E then (h.rows idx).m i else 0) / D :=
          (Finset.sum_congr rfl fun i _ =>
            (mul_one _).trans
              (dite (i ∈ E)
                (fun hi =>
                  (ite_eq_left_of_eq_true _ _ (eq_true hi)).trans
                    (congrArg (· / D) (ite_eq_left_of_eq_true _ _ (eq_true hi)).symm))
                (fun hi =>
                  (ite_eq_right_of_eq_false _ _ (eq_false hi)).trans
                    ((zero_div D).symm.trans
                      (congrArg (· / D) (ite_eq_right_of_eq_false _ _ (eq_false hi)).symm))))).trans
            (Finset.sum_div Finset.univ (fun i => if i ∈ E then (h.rows idx).m i else 0) D).symm
        let hsplit : (∑ i : Fin n, if i ∈ E then (h.rows idx).m i else 0) +
            (∑ i : Fin n, (h.rows idx).m i * glue E (fun _ => 0) g i) =
            ∑ i : Fin n, (h.rows idx).m i * glue E (fun _ => 1) g i :=
          Finset.sum_add_distrib.symm.trans
            (Finset.sum_congr rfl fun i _ =>
              dite (i ∈ E)
                (fun hi =>
                  ((congrArg₂ (· + ·) (ite_eq_left_of_eq_true _ _ (eq_true hi))
                      ((congrArg ((h.rows idx).m i * ·)
                        (ite_eq_left_of_eq_true _ _ (eq_true hi))).trans (mul_zero _))).trans
                    (add_zero _)).trans
                    ((mul_one _).symm.trans
                      (congrArg ((h.rows idx).m i * ·)
                        (ite_eq_left_of_eq_true _ _ (eq_true hi)).symm)))
                (fun hi =>
                  ((congrArg₂ (· + ·) (ite_eq_right_of_eq_false _ _ (eq_false hi))
                      (congrArg ((h.rows idx).m i * ·)
                        (ite_eq_right_of_eq_false _ _ (eq_false hi)))).trans
                    (zero_add _)).trans
                    (congrArg ((h.rows idx).m i * ·)
                      (ite_eq_right_of_eq_false _ _ (eq_false hi)).symm)))
        ((congrArg (· + (updateRows h E g idx).b) hsum).trans (add_div _ _ D).symm).trans
          (congrArg (· / D)
            ((add_sub_assoc _ _ l).symm.trans
              ((congrArg (· - l) (add_assoc _ _ (h.rows idx).b).symm).trans
                (congrArg (fun s => s + (h.rows idx).b - l) hsplit))))
    le_antisymm
      (Exists.elim
        (Finset.exists_mem_eq_inf' hne
          (fun idx => evalRow (h.rows idx) (glue E (fun _ => 1) g)))
        fun idx hidx =>
          (Finset.inf'_le (fun j => evalRow (updateRows h E g j) (fun _ => 1))
            (Finset.mem_univ idx)).trans_eq
            ((hrow idx).trans
              ((congrArg (fun x => (x - l) / D) hidx.2.symm).trans (div_self hD.ne'))))
      (Finset.le_inf' hne _ fun idx _ =>
        (hrow idx).symm ▸
          (le_div_iff₀ hD).mpr
            ((one_mul D).symm ▸
              sub_le_sub_right
                (Finset.inf'_le (fun j => evalRow (h.rows j) (glue E (fun _ => 1) g))
                  (Finset.mem_univ idx))
                l))

/-- Inductive sequential `t`-step `g`-counterfactual update relation: `SeqUpdate g h F h_out`
holds when `h_out` is obtained from `h` by applying normalized `g`-updates sequentially along
`F 0, F 1, ..., F (t - 1)`, with strictly positive update width at every step
(for `t = 0`, the empty history leaves `h` unchanged). -/
inductive SeqUpdate {n r : ℕ} (g : Fin n → ℝ) :
    ∀ {t : ℕ}, BasicInfra n r → (Fin t → Finset (Fin n)) → BasicInfra n r → Prop
  | nil (h : BasicInfra n r) (F : Fin 0 → Finset (Fin n)) :
      SeqUpdate g h F h
  | snoc {t : ℕ} {h h_prev : BasicInfra n r} (F : Fin (t + 1) → Finset (Fin n))
      (hprev : SeqUpdate g h (fun s => F s.castSucc) h_prev)
      (hD : 0 < updateWidth h_prev (F (Fin.last t)) g) :
      SeqUpdate g h F (update h_prev (F (Fin.last t)) g hD)

/-- A finite decision problem on `Fin n` with a `k`-cell signal partition
`E_j = {i | cell i = j}` and `m > 0` actions having `[0, 1]`-valued utilities. -/
structure DecisionProblem (n k m : ℕ) where
  cell : Fin n → Fin k
  acts_pos : 0 < m
  util : Fin m → Fin n → ℝ
  util_bounds : ∀ a i, 0 ≤ util a i ∧ util a i ≤ 1

/-- The `j`-th cell `E_j = {i | cell i = j}` of the signal partition. -/
def DecisionProblem.event {n k m : ℕ} (dp : DecisionProblem n k m) (j : Fin k) :
    Finset (Fin n) :=
  Finset.univ.filter (fun i => dp.cell i = j)

/-- The statewise utility vector `u(π)(i) = u(π(cell i), i)` of a policy
`π : Fin k → Fin m`. -/
def DecisionProblem.policyPayoff {n k m : ℕ} (dp : DecisionProblem n k m)
    (π : Fin k → Fin m) : Fin n → ℝ :=
  fun i => dp.util (π (dp.cell i)) i

/-- Ex-ante (updateless) optimal value `V_ex = max_{π : Fin k → Fin m} h(u(π))`. -/
noncomputable def V_ex {n r k m : ℕ} (h : BasicInfra n r)
    (dp : DecisionProblem n k m) : ℝ :=
  Finset.univ.sup'
    ⟨fun _ => ⟨0, dp.acts_pos⟩, Finset.mem_univ _⟩
    (fun π : Fin k → Fin m => eval h (dp.policyPayoff π))

/-- No-signal (blind / constant-act) optimal value `V_blind = max_{a : Fin m} h(u(a))`. -/
noncomputable def V_blind {n r k m : ℕ} (h : BasicInfra n r)
    (dp : DecisionProblem n k m) : ℝ :=
  Finset.univ.sup'
    ⟨⟨0, dp.acts_pos⟩, Finset.mem_univ _⟩
    (fun a : Fin m => eval h (dp.util a))

/-- Ex-ante value `V_α(π) = h(u(π))` achieved by a policy `π`. -/
noncomputable def V_alpha {n r k m : ℕ} (h : BasicInfra n r)
    (dp : DecisionProblem n k m) (π : Fin k → Fin m) : ℝ :=
  eval h (dp.policyPayoff π)

/-- Weak conditional optimality of policy `π` under `α`-updating in every cell `E_j`:
`π j ∈ argmax_a h|_{E_j}^{(α)}(u(a))`. -/
def IsCondOpt {n r k m : ℕ} (h : BasicInfra n r) (dp : DecisionProblem n k m)
    (α : ℝ) (hD : ∀ j, 0 < updateWidth h (dp.event j) (fun _ => α))
    (π : Fin k → Fin m) : Prop :=
  ∀ j a,
    eval (update h (dp.event j) (fun _ => α) (hD j)) (dp.util a) ≤
      eval (update h (dp.event j) (fun _ => α) (hD j)) (dp.util (π j))

/-- Strict conditional preference among listed acts for policy `π` under `α`-updating in every
cell `E_j`: `π j` is the unique strict maximizer of `a ↦ h|_{E_j}^{(α)}(u(a))` over the menu. -/
def StrictCondPref {n r k m : ℕ} (h : BasicInfra n r) (dp : DecisionProblem n k m)
    (α : ℝ) (hD : ∀ j, 0 < updateWidth h (dp.event j) (fun _ => α))
    (π : Fin k → Fin m) : Prop :=
  ∀ j a, a ≠ π j →
    eval (update h (dp.event j) (fun _ => α) (hD j)) (dp.util a) <
      eval (update h (dp.event j) (fun _ => α) (hD j)) (dp.util (π j))

/-- Event-weighted sum `∑_{i ∈ E} m i * f i` divided by the event mass `∑_{i ∈ E} m i`. This is a
Bayesian conditional expectation for probability weights with positive event mass. -/
noncomputable def condExp {n : ℕ} (μ : AMeasure n) (E : Finset (Fin n))
    (f : Fin n → ℝ) : ℝ :=
  (∑ i ∈ E, μ.m i * f i) / eventMass μ E

/-- Minimum of `condExp` over all rows. For crisp inputs with every row assigning `E` positive mass,
this is the minimum Bayesian conditional expectation over the rows, Walley's GBR. -/
noncomputable def gbrEval {n r : ℕ} (h : BasicInfra n r)
    (E : Finset (Fin n)) (f : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, h.rows_pos⟩⟩)
    (fun idx => condExp (h.rows idx) E f)

/-- Minimum of `condExp` over the rows maximizing `m(E)`. For crisp inputs with positive maximum event
mass, this is the minimum over the likelihood-maximizing rows, Gilboa-Schmeidler's MLU. -/
noncomputable def mluEval {n r : ℕ} (h : BasicInfra n r)
    (E : Finset (Fin n)) (f : Fin n → ℝ) : ℝ :=
  (Finset.univ.filter (fun idx => eventMass (h.rows idx) E = upperEventProb h E)).inf'
    ((Finset.exists_mem_eq_sup'
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, h.rows_pos⟩⟩)
      (fun idx => eventMass (h.rows idx) E)).imp
      (fun idx hidx => Finset.mem_filter.mpr ⟨Finset.mem_univ idx, hidx.2.symm⟩))
    (fun idx => condExp (h.rows idx) E f)

/-! ### Compared Theorems (18 total) -/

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
  sorry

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
  sorry

/-- Part 1.2: Existence of a finite crisp credal set, finite nonempty action menu, and
deterministic policy achieving simultaneous total collapse (`V_blind - V ≥ 1 - ε`) of BOTH
Walley's GBR and Gilboa-Schmeidler's MLU with strictly positive `p(E_j) > 0` for all priors and
cells and strict conditional preference in every cell. The compared theorem quantifies `n, r, m`
existentially; the proof construction realizes total collapse on a `4k`-state, `2`-act witness. -/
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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
        (eval h (glue E f g) - eval h (glue E (fun _ => 0) g)) / updateWidth h E g := by
  sorry

/-- Part 3.2(a): Domain monotonicity of update width under event intersection. -/
theorem updateWidth_inter_le_min {n r : ℕ} (h : BasicInfra n r)
    (E₁ E₂ : Finset (Fin n)) (g : Fin n → ℝ) (hg : ∀ i, 0 ≤ g i ∧ g i ≤ 1) :
    0 ≤ updateWidth h (E₁ ∩ E₂) g ∧
    updateWidth h (E₁ ∩ E₂) g ≤ min (updateWidth h E₁ g) (updateWidth h E₂ g) := by
  sorry

/-- Part 3.2(b): Width factorization `D(h|_{E₁}^{(g)}, E₂, g) = D(h, E₁ ∩ E₂, g) / D(h, E₁, g)`. -/
theorem updateWidth_compose {n r : ℕ} (h : BasicInfra n r)
    (E₁ E₂ : Finset (Fin n)) (g : Fin n → ℝ)
    (hD₁ : 0 < updateWidth h E₁ g) :
    updateWidth (update h E₁ g hD₁) E₂ g =
      updateWidth h (E₁ ∩ E₂) g / updateWidth h E₁ g := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

/-- Part 4.2: Exact Post-Update Conservation Law, Upper Bound, and Sharpness across arbitrary
`t ≥ 1` sequential updates (`SeqUpdate`) from a crisp credal set. The compared sharpness clause
quantifies `n, r, m` existentially; for each `ε > 0`, the proof construction provides a
`(3k + 1)`-state strict-preference witness among listed acts whose gap `V_blind - V_α` comes within `ε`
of the post-update supremum `min 1 ((k - 1) / (k * α))`. -/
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
  sorry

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
  sorry

end InfraBayesianUpdateUniqueness
