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
# Core Definitions (`InfraBayesianUpdateUniqueness.Defs`)

Finite-space `a`-measures, finite basic infradistributions, counterfactual `g`-updates
(including constant-continuation `alpha`-updates), finite decision problems with `k`-cell
signal partitions, ex-ante (`V_ex`), blind (`V_blind`), and ex-ante policy (`V_alpha`) values,
strict conditional preference, Walley's Generalized Bayes Rule (`gbrEval`), and
Gilboa-Schmeidler's Maximum Likelihood Updating (`mluEval`).

Definitions in this file match `Challenge.lean` verbatim.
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

end InfraBayesianUpdateUniqueness
