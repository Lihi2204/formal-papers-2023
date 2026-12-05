module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Yan, Moitrish Majumdar, Stefano Ruffo,
   Yuzuru Sato, Christian Beck, Rainer Klages, "Transition to anomalous dynamics in a simple
   random map", arXiv:2308.09269 (v1), https://arxiv.org/abs/2308.09269, DOI:
   https://doi.org/10.1063/5.0176310. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IntervalMap.BetaTransformation
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pelikan Random Dynamical System: Basic Definitions, Operators, and Dyadic Partition

Core definitions and elementary properties for the piecewise linear random dynamical system on
$[0, 1)$ studied in Yan et al., *Transition to anomalous dynamics in a simple random map*
(`arXiv:2308.09269v1`, Section 2 and Section 3).

## Main declarations

- `Papers.arxiv_2308_09269.expandingBranch`, `Papers.arxiv_2308_09269.contractingBranch`,
  `Papers.arxiv_2308_09269.genStep`, `Papers.arxiv_2308_09269.genOrbit`:
  the general expanding branch $T_1(x) = s_1 x \bmod 1$ (via `Dynamics.betaMap`), contracting
  branch $T_2(x) = s_2 x$, and general two-branch random steps and orbits.
- `Papers.arxiv_2308_09269.pelikanExpand`, `Papers.arxiv_2308_09269.pelikanContract`:
  the Pelikan map branches $T_1(x) = 2x \bmod 1$ and $T_2(x) = x / 2$ ($s_1 = 2 = 1 / s_2$).
- `Papers.arxiv_2308_09269.pelikanStep`, `Papers.arxiv_2308_09269.pelikanOrbit`,
  `Papers.arxiv_2308_09269.pelikanWordOrbit`, `Papers.arxiv_2308_09269.wordProb`:
  random step transitions, trajectory realizations along noise sequences, and Bernoulli($p$)
  cylinder probabilities.
- `Papers.arxiv_2308_09269.tendsto_pelikanContract_iterate`,
  `Papers.arxiv_2308_09269.measurePreserving_pelikanExpand`: deterministic contraction limit
  at $p = 0$ and Lebesgue measure preservation of the doubling map at $p = 1$.
- `Papers.arxiv_2308_09269.pelikan_commutator`: exact piecewise formula for
  $(T_2 \circ T_1 - T_1 \circ T_2)(x)$ on $[0, 1)$.
- `Papers.arxiv_2308_09269.genTransferOp`, `Papers.arxiv_2308_09269.pelikanTransferOp`,
  `Papers.arxiv_2308_09269.genExpectOp`, `Papers.arxiv_2308_09269.pelikanExpectOp`:
  Perron–Frobenius density transfer operators, branch preimage verification, observable expectation
  operators, and $k$-step finite-word expansion `iterate_pelikanExpectOp_eq_sum`.
- `Papers.arxiv_2308_09269.dyadicInterval`, `Papers.arxiv_2308_09269.dyadicMidpoint`,
  `Papers.arxiv_2308_09269.genInterval`:
  the dyadic partition $\{[2^{-(n+1)}, 2^{-n})\}_{n \in \mathbb{N}_0}$ of $(0, 1)$, its midpoints
  $3 / 2^{n+2}$, and the $s$-ary regular partition $\{[s^{-(n+1)}, s^{-n})\}_{n \in \mathbb{N}_0}$.

## Source correspondence

- `rds_arxiv.tex:290-327`: definitions of $T_1, T_2$, the
  Pelikan map ($s_1 = 2 = 1 / s_2$), and deterministic limits $p = 0, 1$.
- `rds_arxiv.tex:336-340`, `408-430`, `653-656`: dyadic partition
  $\{[2^{-(n+1)}, 2^{-n})\}_{n \in \mathbb{N}_0}$, midpoints $3 / 2^{n+2}$, and regular $s$-ary
  partition for $s_1 = s = 1 / s_2$.
- `rds_arxiv.tex:534-545`: noise sequence realizations $\Omega_n = \{\omega_i\}_{i=1}^n$ and
  trajectories $x_i(\Omega_i)$.
- `rds_arxiv.tex:841-847`: commutator $(T_2 T_1 - T_1 T_2)(x)$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_09269

open scoped BigOperators
open MeasureTheory Set

noncomputable section

/-! ### Component maps and random orbits -/

/-- The expanding branch $T_1(x) = s_1 x \bmod 1$ on $\mathbb{R}$, realized via
`Dynamics.betaMap`. -/
def expandingBranch (s₁ x : ℝ) : ℝ := Dynamics.betaMap s₁ x

lemma expandingBranch_def (s₁ : ℝ) : expandingBranch s₁ = Dynamics.betaMap s₁ := by
  unfold expandingBranch; rfl

@[simp]
lemma expandingBranch_apply (s₁ x : ℝ) : expandingBranch s₁ x = Dynamics.betaMap s₁ x := by
  unfold expandingBranch; rfl

lemma measurable_expandingBranch (s₁ : ℝ) : Measurable (expandingBranch s₁) := by
  rw [expandingBranch_def]
  exact Dynamics.measurable_betaMap s₁

/-- The contracting branch $T_2(x) = s_2 x$ on $\mathbb{R}$. -/
def contractingBranch (s₂ x : ℝ) : ℝ := s₂ * x

lemma contractingBranch_def (s₂ : ℝ) : contractingBranch s₂ = fun x ↦ s₂ * x := by
  unfold contractingBranch; rfl

@[simp]
lemma contractingBranch_apply (s₂ x : ℝ) : contractingBranch s₂ x = s₂ * x := by
  unfold contractingBranch; rfl

lemma measurable_contractingBranch (s₂ : ℝ) : Measurable (contractingBranch s₂) := by
  rw [contractingBranch_def]
  exact measurable_const.mul measurable_id

/-- General one-step random map from Eq. (2): selects `expandingBranch s₁` when
$\omega = \mathrm{true}$ and `contractingBranch s₂` when $\omega = \mathrm{false}$. -/
def genStep (s₁ s₂ : ℝ) (ω : Bool) (x : ℝ) : ℝ :=
  if ω then expandingBranch s₁ x else contractingBranch s₂ x

lemma genStep_def (s₁ s₂ : ℝ) (ω : Bool) :
    genStep s₁ s₂ ω = if ω then expandingBranch s₁ else contractingBranch s₂ := by
  unfold genStep; cases ω <;> rfl

@[simp]
lemma genStep_true (s₁ s₂ x : ℝ) : genStep s₁ s₂ true x = expandingBranch s₁ x := by
  simp [genStep]

@[simp]
lemma genStep_false (s₁ s₂ x : ℝ) : genStep s₁ s₂ false x = contractingBranch s₂ x := by
  simp [genStep]

/-- Trajectory of the general two-branch random map `genStep s₁ s₂` after $n$ steps along a binary
noise sequence $\omega : \mathbb{N} \to \mathrm{Bool}$. -/
def genOrbit (s₁ s₂ : ℝ) (ω : ℕ → Bool) : ℕ → ℝ → ℝ
  | 0, x => x
  | n + 1, x => genStep s₁ s₂ (ω n) (genOrbit s₁ s₂ ω n x)

@[simp]
lemma genOrbit_zero (s₁ s₂ : ℝ) (ω : ℕ → Bool) (x : ℝ) : genOrbit s₁ s₂ ω 0 x = x := by
  unfold genOrbit; rfl

@[simp]
lemma genOrbit_succ (s₁ s₂ : ℝ) (ω : ℕ → Bool) (n : ℕ) (x : ℝ) :
    genOrbit s₁ s₂ ω (n + 1) x = genStep s₁ s₂ (ω n) (genOrbit s₁ s₂ ω n x) := by
  cases n <;> simp [genOrbit]

/-- The expanding branch $T_1(x) = 2x \bmod 1$ of the Pelikan map ($s_1 = 2$). -/
def pelikanExpand (x : ℝ) : ℝ := expandingBranch 2 x

lemma pelikanExpand_def : pelikanExpand = expandingBranch 2 := by
  unfold pelikanExpand; rfl

lemma pelikanExpand_eq_betaMap : pelikanExpand = Dynamics.betaMap 2 := by
  unfold pelikanExpand expandingBranch; rfl

@[simp]
lemma pelikanExpand_apply (x : ℝ) : pelikanExpand x = Dynamics.betaMap 2 x := by
  unfold pelikanExpand expandingBranch; rfl

/-- The contracting branch $T_2(x) = x / 2$ of the Pelikan map ($s_2 = 1 / 2$). -/
def pelikanContract (x : ℝ) : ℝ := contractingBranch (1 / 2) x

lemma pelikanContract_def : pelikanContract = contractingBranch (1 / 2) := by
  unfold pelikanContract; rfl

@[simp]
lemma pelikanContract_apply (x : ℝ) : pelikanContract x = x / 2 := by
  unfold pelikanContract contractingBranch; ring

/-- Single random step of the Pelikan map: selects $T_1$ when $\omega = \mathrm{true}$
(probability $p$) and $T_2$ when $\omega = \mathrm{false}$ (probability $1 - p$). -/
def pelikanStep (ω : Bool) (x : ℝ) : ℝ :=
  if ω then pelikanExpand x else pelikanContract x

lemma pelikanStep_def (ω : Bool) :
    pelikanStep ω = if ω then pelikanExpand else pelikanContract := by
  unfold pelikanStep; cases ω <;> rfl

@[simp]
lemma pelikanStep_true (x : ℝ) : pelikanStep true x = pelikanExpand x := by
  simp [pelikanStep]

@[simp]
lemma pelikanStep_false (x : ℝ) : pelikanStep false x = pelikanContract x := by
  simp [pelikanStep]

/-- Trajectory $x_n(\Omega_n)$ of the Pelikan map after $n$ steps along an infinite binary noise
sequence $\omega : \mathbb{N} \to \mathrm{Bool}$. -/
def pelikanOrbit (ω : ℕ → Bool) : ℕ → ℝ → ℝ
  | 0, x => x
  | n + 1, x => pelikanStep (ω n) (pelikanOrbit ω n x)

@[simp]
lemma pelikanOrbit_zero (ω : ℕ → Bool) (x : ℝ) : pelikanOrbit ω 0 x = x := by
  unfold pelikanOrbit; rfl

@[simp]
lemma pelikanOrbit_succ (ω : ℕ → Bool) (n : ℕ) (x : ℝ) :
    pelikanOrbit ω (n + 1) x = pelikanStep (ω n) (pelikanOrbit ω n x) := by
  cases n <;> simp [pelikanOrbit]

/-- Trajectory of the Pelikan map driven by a finite noise word $w : \mathrm{Fin}\,k \to
\mathrm{Bool}$, applying $w(0), w(1), \dots, w(k - 1)$ in chronological order. -/
def pelikanWordOrbit : {k : ℕ} → (Fin k → Bool) → ℝ → ℝ
  | 0, _, x => x
  | k + 1, w, x => pelikanStep (w (Fin.last k)) (pelikanWordOrbit (Fin.init w) x)

@[simp]
lemma pelikanWordOrbit_zero (w : Fin 0 → Bool) (x : ℝ) : pelikanWordOrbit w x = x := by
  unfold pelikanWordOrbit; rfl

@[simp]
lemma pelikanWordOrbit_succ {k : ℕ} (w : Fin (k + 1) → Bool) (x : ℝ) :
    pelikanWordOrbit w x = pelikanStep (w (Fin.last k)) (pelikanWordOrbit (Fin.init w) x) := by
  cases k <;> simp [pelikanWordOrbit]

/-- Cylinder probability $\prod_{i < k} p^{\mathbf{1}_{w_i = 1}} (1 - p)^{\mathbf{1}_{w_i = 0}}$
of a finite noise word $w : \mathrm{Fin}\,k \to \mathrm{Bool}$ under Bernoulli($p$) sampling. -/
def wordProb (p : ℝ) {k : ℕ} (w : Fin k → Bool) : ℝ :=
  ∏ i : Fin k, if w i then p else 1 - p

lemma wordProb_def (p : ℝ) {k : ℕ} (w : Fin k → Bool) :
    wordProb p w = ∏ i : Fin k, if w i then p else 1 - p := by
  unfold wordProb; rfl

@[simp]
lemma wordProb_zero (p : ℝ) (w : Fin 0 → Bool) : wordProb p w = 1 := by
  simp [wordProb]

@[simp]
lemma wordProb_succ (p : ℝ) {k : ℕ} (w : Fin (k + 1) → Bool) :
    wordProb p w = wordProb p (Fin.init w) * (if w (Fin.last k) then p else 1 - p) := by
  unfold wordProb
  rw [Fin.prod_univ_castSucc]
  rfl

lemma wordProb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {k : ℕ} (w : Fin k → Bool) :
    0 ≤ wordProb p w := by
  rw [wordProb_def]
  refine Finset.prod_nonneg fun i _ ↦ ?_
  split_ifs <;> linarith

lemma sum_wordProb (p : ℝ) (k : ℕ) : ∑ w : Fin k → Bool, wordProb p w = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← (Fin.snocEquiv (fun _ : Fin (k + 1) ↦ Bool)).sum_comp]
    simp only [Fintype.sum_prod_type, wordProb_succ, Fin.snocEquiv, Equiv.coe_fn_mk,
      Fin.init_snoc, Fin.snoc_last, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    rw [← Finset.sum_add_distrib]
    simp only [← mul_add, add_sub_cancel, mul_one, ih]

/-! ### Piecewise linear evaluation and invariance on `[0, 1)` -/

lemma pelikanExpand_eq_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1 / 2) :
    pelikanExpand x = 2 * x := by
  rw [pelikanExpand_apply, Dynamics.betaMap_apply, Int.fract_eq_self]
  exact ⟨by linarith, by linarith⟩

lemma pelikanExpand_eq_two_mul_sub_one {x : ℝ} (hx0 : 1 / 2 ≤ x) (hx1 : x < 1) :
    pelikanExpand x = 2 * x - 1 := by
  have hfl : ⌊(2 : ℝ) * x⌋ = 1 := by
    rw [Int.floor_eq_iff]
    norm_num
    exact ⟨by linarith, by linarith⟩
  simp [pelikanExpand_apply, Dynamics.betaMap_apply, Int.fract, hfl]

lemma pelikanExpand_mem_Ico (x : ℝ) : pelikanExpand x ∈ Ico (0 : ℝ) 1 :=
  Dynamics.betaMap_mem_Ico 2 x

lemma pelikanContract_mem_Ico {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    pelikanContract x ∈ Ico (0 : ℝ) 1 := by
  rw [mem_Ico] at hx
  rw [pelikanContract_apply, mem_Ico]
  exact ⟨by linarith, by linarith⟩

lemma pelikanStep_mem_Ico (ω : Bool) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    pelikanStep ω x ∈ Ico (0 : ℝ) 1 := by
  cases ω
  · exact pelikanContract_mem_Ico hx
  · exact pelikanExpand_mem_Ico x

lemma pelikanOrbit_mem_Ico (ω : ℕ → Bool) (n : ℕ) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    pelikanOrbit ω n x ∈ Ico (0 : ℝ) 1 := by
  induction n with
  | zero => exact hx
  | succ n ih => exact pelikanStep_mem_Ico (ω n) ih

lemma pelikanWordOrbit_mem_Ico {k : ℕ} (w : Fin k → Bool) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    pelikanWordOrbit w x ∈ Ico (0 : ℝ) 1 := by
  induction k with
  | zero => exact hx
  | succ k ih => exact pelikanStep_mem_Ico (w (Fin.last k)) (ih (Fin.init w))

lemma pelikanContract_iterate (n : ℕ) (x : ℝ) :
    pelikanContract^[n] x = x / (2 : ℝ) ^ n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, pelikanContract_apply, ih, pow_succ']
    ring

/-- Exact commutator formula `(T₂ ∘ T₁ - T₁ ∘ T₂)(x)` on `[0, 1)`. -/
theorem pelikan_commutator {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    pelikanContract (pelikanExpand x) - pelikanExpand (pelikanContract x) =
      if x < 1 / 2 then 0 else -(1 / 2) := by
  have hhalf : pelikanExpand (pelikanContract x) = x := by
    rw [pelikanContract_apply, pelikanExpand_eq_two_mul (by linarith) (by linarith)]
    ring
  split_ifs with hlt
  · rw [pelikanExpand_eq_two_mul hx0 hlt, pelikanContract_apply, hhalf]
    ring
  · push Not at hlt
    rw [pelikanExpand_eq_two_mul_sub_one hlt hx1, pelikanContract_apply, hhalf]
    ring

lemma pelikanExpand_zero : pelikanExpand 0 = 0 := by
  rw [pelikanExpand_apply, Dynamics.betaMap_zero]

lemma pelikanContract_zero : pelikanContract 0 = 0 := by
  rw [pelikanContract_apply]
  norm_num

@[simp]
lemma pelikanStep_zero (ω : Bool) : pelikanStep ω 0 = 0 := by
  cases ω <;> simp

@[simp]
lemma pelikanOrbit_zero_init (ω : ℕ → Bool) (n : ℕ) : pelikanOrbit ω n 0 = 0 := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih]

lemma pelikanOrbit_add (ω : ℕ → Bool) (t s : ℕ) (x : ℝ) :
    pelikanOrbit ω (t + s) x = pelikanOrbit (fun i ↦ ω (i + s)) t (pelikanOrbit ω s x) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show t + 1 + s = (t + s) + 1 by omega, pelikanOrbit_succ, pelikanOrbit_succ, ih,
      add_comm t s]

/-- Compatibility between infinite-sequence trajectories `pelikanOrbit` and finite-word
trajectories `pelikanWordOrbit`. -/
theorem pelikanOrbit_eq_pelikanWordOrbit (ω : ℕ → Bool) (k : ℕ) (x : ℝ) :
    pelikanOrbit ω k x = pelikanWordOrbit (fun i : Fin k ↦ ω i) x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hinit : Fin.init (fun i : Fin (k + 1) ↦ ω i) = fun i : Fin k ↦ ω i := rfl
    rw [pelikanOrbit_succ, pelikanWordOrbit_succ, hinit, ih, Fin.val_last]

/-- Deterministic contraction limit ($p = 0$, $T = T_2$): every initial point $x \in \mathbb{R}$
converges to the stable fixed point $x = 0$ (`rds_arxiv.tex:321-323`). -/
theorem tendsto_pelikanContract_iterate (x : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ pelikanContract^[n] x) Filter.atTop (nhds 0) := by
  simp_rw [pelikanContract_iterate, div_eq_mul_inv, ← inv_pow]
  have hgeom : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using tendsto_const_nhds.mul hgeom

lemma measurable_pelikanExpand : Measurable pelikanExpand := by
  rw [pelikanExpand_def]
  exact measurable_expandingBranch 2

lemma measurable_pelikanContract : Measurable pelikanContract := by
  rw [pelikanContract_def]
  exact measurable_contractingBranch (1 / 2)

lemma genStep_two_half : genStep 2 (1 / 2) = pelikanStep := by
  ext ω x
  cases ω <;> simp [genStep, pelikanStep, pelikanExpand_def, pelikanContract_def]

lemma genOrbit_two_half (ω : ℕ → Bool) (n : ℕ) (x : ℝ) :
    genOrbit 2 (1 / 2) ω n x = pelikanOrbit ω n x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [genOrbit_succ, pelikanOrbit_succ, ih, genStep_two_half]

/-- Deterministic doubling-map limit ($p = 1$, $T = T_1$): `pelikanExpand` preserves Lebesgue
measure on $[0, 1)$ (`rds_arxiv.tex:319-320`). -/
theorem measurePreserving_pelikanExpand :
    MeasurePreserving pelikanExpand (volume.restrict (Ico (0 : ℝ) 1))
      (volume.restrict (Ico (0 : ℝ) 1)) := by
  rw [pelikanExpand_eq_betaMap, ← Dynamics.parryMeasure_natCast (m := 2) (by norm_num)]
  exact Dynamics.measurePreserving_betaMap_parryMeasure (by norm_num)

/-! ### Perron–Frobenius transfer operator and expectation evolution operator -/

/-- Branch-preimage identity for the integer-$s$ expanding branch $T_1(x) = s x \bmod 1$: for
$s \ge 1$, $0 \le k < s$, and $x \in [0, 1)$, each preimage $(x + k) / s$ maps back to $x$. -/
theorem expandingBranch_preimage_eq {s : ℕ} (hs : 1 ≤ s) (k : ℕ) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) :
    expandingBranch (s : ℝ) ((x + (k : ℝ)) / (s : ℝ)) = x := by
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [expandingBranch_apply, Dynamics.betaMap_apply, mul_div_cancel₀ _ hs0,
    show x + (k : ℝ) = x + ((k : ℤ) : ℝ) by norm_cast, Int.fract_add_intCast,
    Int.fract_eq_self.mpr ⟨hx0, hx1⟩]

/-- Every expanding preimage $(x + k) / s$ ($0 \le k < s$, $x \in [0, 1)$) lies in $[0, 1)$. -/
theorem expandingBranch_preimage_mem_Ico {s : ℕ} (hs : 1 ≤ s) {k : ℕ} (hk : k < s) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) :
    (x + (k : ℝ)) / (s : ℝ) ∈ Ico (0 : ℝ) 1 := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hk_le : (k : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast hk
  exact ⟨div_nonneg (by linarith [show (0 : ℝ) ≤ (k : ℝ) by positivity]) hs_pos.le,
    (div_lt_one hs_pos).mpr (by linarith)⟩

/-- Branch-preimage identity for the reciprocal contracting branch $T_2(x) = s^{-1} x$: for
$s \ge 1$, $T_2(s x) = x$. -/
theorem contractingBranch_preimage_eq {s : ℕ} (hs : 1 ≤ s) (x : ℝ) :
    contractingBranch (s : ℝ)⁻¹ ((s : ℝ) * x) = x := by
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [contractingBranch_apply, ← mul_assoc, inv_mul_cancel₀ hs0, one_mul]

/-- Every contracting preimage $s x$ for $x \in [0, s^{-1})$ lies in $[0, 1)$. -/
theorem contractingBranch_preimage_mem_Ico {s : ℕ} (hs : 1 ≤ s) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : x < (s : ℝ)⁻¹) : (s : ℝ) * x ∈ Ico (0 : ℝ) 1 := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  refine ⟨mul_nonneg hs_pos.le hx0, ?_⟩
  calc
    (s : ℝ) * x < (s : ℝ) * (s : ℝ)⁻¹ := mul_lt_mul_of_pos_left hx hs_pos
    _ = 1 := mul_inv_cancel₀ hs_pos.ne'

/-- Perron–Frobenius density transfer operator $P_{s, p}$ for the general symmetric-slope map
($s_1 = s = 1 / s_2$, integer $s \ge 1$) summing over the $s$ inverse branches of
`expandingBranch s` and the inverse branch of `contractingBranch s⁻¹`:
$(P_{s, p} f)(x) = \frac{p}{s}\sum_{k=0}^{s-1} f((x + k)/s) + s(1 - p)\mathbf{1}_{x < 1/s}f(s x)$.
-/
def genTransferOp (s : ℕ) (p : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (p / (s : ℝ)) * ∑ k ∈ Finset.range s, f ((x + (k : ℝ)) / (s : ℝ)) +
    if x < (s : ℝ)⁻¹ then (s : ℝ) * (1 - p) * f ((s : ℝ) * x) else 0

lemma genTransferOp_def (s : ℕ) (p : ℝ) (f : ℝ → ℝ) :
    genTransferOp s p f = fun x ↦
      (p / (s : ℝ)) * ∑ k ∈ Finset.range s, f ((x + (k : ℝ)) / (s : ℝ)) +
        if x < (s : ℝ)⁻¹ then (s : ℝ) * (1 - p) * f ((s : ℝ) * x) else 0 := by
  unfold genTransferOp; rfl

@[simp]
lemma genTransferOp_apply (s : ℕ) (p : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    genTransferOp s p f x =
      (p / (s : ℝ)) * ∑ k ∈ Finset.range s, f ((x + (k : ℝ)) / (s : ℝ)) +
        if x < (s : ℝ)⁻¹ then (s : ℝ) * (1 - p) * f ((s : ℝ) * x) else 0 := by
  unfold genTransferOp; rfl

/-- The Perron–Frobenius density transfer operator $P_p$ of the Pelikan map on $[0, 1)$,
acting on densities $f : \mathbb{R} \to \mathbb{R}$ by
$(P_p f)(x) = \frac{p}{2}(f(x/2) + f((x+1)/2)) + 2(1-p)\mathbf{1}_{x < 1/2} f(2x)$. -/
def pelikanTransferOp (p : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  genTransferOp 2 p f x

lemma pelikanTransferOp_def (p : ℝ) (f : ℝ → ℝ) :
    pelikanTransferOp p f = fun x ↦
      (p / 2) * (f (x / 2) + f ((x + 1) / 2)) +
        if x < 1 / 2 then 2 * (1 - p) * f (2 * x) else 0 := by
  ext x
  simp [pelikanTransferOp, genTransferOp_apply, Finset.sum_range_succ, one_div]

@[simp]
lemma pelikanTransferOp_apply (p : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    pelikanTransferOp p f x =
      (p / 2) * (f (x / 2) + f ((x + 1) / 2)) +
        if x < 1 / 2 then 2 * (1 - p) * f (2 * x) else 0 := by
  simp [pelikanTransferOp_def]

lemma genTransferOp_two (p : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    genTransferOp 2 p f x = pelikanTransferOp p f x := by
  unfold pelikanTransferOp; rfl

/-- General one-step noise-averaged observable evolution operator
$(U_{s_1, s_2, p} g)(x) = p\,g(T_1(x)) + (1 - p)\,g(T_2(x))$ built from `expandingBranch` and
`contractingBranch`. -/
def genExpectOp (s₁ s₂ p : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  p * g (expandingBranch s₁ x) + (1 - p) * g (contractingBranch s₂ x)

lemma genExpectOp_def (s₁ s₂ p : ℝ) (g : ℝ → ℝ) :
    genExpectOp s₁ s₂ p g = fun x ↦
      p * g (expandingBranch s₁ x) + (1 - p) * g (contractingBranch s₂ x) := by
  unfold genExpectOp; rfl

@[simp]
lemma genExpectOp_apply (s₁ s₂ p : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    genExpectOp s₁ s₂ p g x =
      p * g (expandingBranch s₁ x) + (1 - p) * g (contractingBranch s₂ x) := by
  unfold genExpectOp; rfl

/-- One-step noise-averaged observable evolution operator
$(U_p g)(x) = p\,g(T_1(x)) + (1 - p)\,g(T_2(x))$. -/
def pelikanExpectOp (p : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  genExpectOp 2 (1 / 2) p g x

lemma pelikanExpectOp_def (p : ℝ) (g : ℝ → ℝ) :
    pelikanExpectOp p g = fun x ↦ p * g (pelikanExpand x) + (1 - p) * g (pelikanContract x) := by
  ext x
  simp [pelikanExpectOp, genExpectOp_apply, pelikanExpand_def, pelikanContract_def]

@[simp]
lemma pelikanExpectOp_apply (p : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    pelikanExpectOp p g x = p * g (pelikanExpand x) + (1 - p) * g (pelikanContract x) := by
  simp [pelikanExpectOp_def]

lemma genExpectOp_two_half (p : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    genExpectOp 2 (1 / 2) p g x = pelikanExpectOp p g x := by
  unfold pelikanExpectOp; rfl

lemma pelikanExpectOp_add (p : ℝ) (g₁ g₂ : ℝ → ℝ) (x : ℝ) :
    pelikanExpectOp p (fun y ↦ g₁ y + g₂ y) x =
      pelikanExpectOp p g₁ x + pelikanExpectOp p g₂ x := by
  simp only [pelikanExpectOp_apply]
  ring

lemma pelikanExpectOp_sub (p : ℝ) (g₁ g₂ : ℝ → ℝ) (x : ℝ) :
    pelikanExpectOp p (fun y ↦ g₁ y - g₂ y) x =
      pelikanExpectOp p g₁ x - pelikanExpectOp p g₂ x := by
  simp only [pelikanExpectOp_apply]
  ring

lemma pelikanExpectOp_const_mul (p c : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    pelikanExpectOp p (fun y ↦ c * g y) x = c * pelikanExpectOp p g x := by
  simp only [pelikanExpectOp_apply]
  ring

/-- Expansion of the $k$-th iterate $(U_p^k g)(x)$ as a sum over all $2^k$ binary noise words
of length $k$. -/
theorem iterate_pelikanExpectOp_eq_sum (p : ℝ) (g : ℝ → ℝ) (k : ℕ) (x : ℝ) :
    (pelikanExpectOp p)^[k] g x =
      ∑ w : Fin k → Bool, wordProb p w * g (pelikanWordOrbit w x) := by
  induction k generalizing g with
  | zero =>
    simp [Finset.sum_const]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih (pelikanExpectOp p g),
      ← (Fin.snocEquiv (fun _ : Fin (k + 1) ↦ Bool)).sum_comp]
    simp only [Fintype.sum_prod_type, wordProb_succ, pelikanWordOrbit_succ, Fin.snocEquiv,
      Equiv.coe_fn_mk, Fin.init_snoc, Fin.snoc_last, Fintype.sum_bool, ↓reduceIte,
      Bool.false_eq_true, pelikanExpectOp_apply, pelikanStep_true, pelikanStep_false]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    ring

/-! ### Dyadic partition of `(0, 1)` and midpoints -/

/-- The $n$-th dyadic partition subinterval $I_n = [2^{-(n+1)}, 2^{-n})$ for
$n \in \mathbb{N}_0$. -/
def dyadicInterval (n : ℕ) : Set ℝ :=
  Ico ((2 : ℝ)⁻¹ ^ (n + 1)) ((2 : ℝ)⁻¹ ^ n)

lemma dyadicInterval_def (n : ℕ) :
    dyadicInterval n = Ico ((2 : ℝ)⁻¹ ^ (n + 1)) ((2 : ℝ)⁻¹ ^ n) := by
  unfold dyadicInterval; rfl

lemma mem_dyadicInterval_iff {n : ℕ} {x : ℝ} :
    x ∈ dyadicInterval n ↔ (2 : ℝ)⁻¹ ^ (n + 1) ≤ x ∧ x < (2 : ℝ)⁻¹ ^ n := by
  rw [dyadicInterval_def, mem_Ico]

/-- Midpoint $\frac{3}{2^{n+2}} = \frac{1}{2}(2^{-(n+1)} + 2^{-n})$ of the $n$-th dyadic
subinterval $I_n$. -/
def dyadicMidpoint (n : ℕ) : ℝ :=
  3 / (2 : ℝ) ^ (n + 2)

lemma dyadicMidpoint_def (n : ℕ) : dyadicMidpoint n = 3 / (2 : ℝ) ^ (n + 2) := by
  unfold dyadicMidpoint; rfl

lemma dyadicMidpoint_pos (n : ℕ) : 0 < dyadicMidpoint n := by
  rw [dyadicMidpoint_def]
  positivity

lemma dyadicMidpoint_mem (n : ℕ) : dyadicMidpoint n ∈ dyadicInterval n := by
  rw [mem_dyadicInterval_iff, dyadicMidpoint_def, inv_pow, inv_pow,
    pow_succ _ n, pow_add _ n 2]
  have hp : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  norm_num
  constructor
  · rw [le_div_iff₀ (by positivity)]
    have hmul : 1 / 2 * ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n * 4) = 2 := by
      field_simp
      norm_num
    linarith
  · rw [div_lt_iff₀ (by positivity)]
    have hmul : ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n * 4) = 4 := by
      field_simp
    linarith

lemma dyadicInterval_subset_Ioo (n : ℕ) : dyadicInterval n ⊆ Ioo (0 : ℝ) 1 := by
  intro x hx
  rw [mem_dyadicInterval_iff] at hx
  have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (n + 1) := by positivity
  have hle : (2 : ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  exact ⟨lt_of_lt_of_le hpos hx.1, lt_of_lt_of_le hx.2 hle⟩

lemma dyadicInterval_subset_Ico (n : ℕ) : dyadicInterval n ⊆ Ico (0 : ℝ) 1 :=
  (dyadicInterval_subset_Ioo n).trans Ioo_subset_Ico_self

lemma measurableSet_dyadicInterval (n : ℕ) : MeasurableSet (dyadicInterval n) := by
  rw [dyadicInterval_def]
  exact measurableSet_Ico

lemma pairwise_disjoint_dyadicInterval : Pairwise (Function.onFun Disjoint dyadicInterval) := by
  intro m n hmn
  wlog hlt : m < n with hsym
  · exact (hsym hmn.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)).symm
  rw [Function.onFun, Set.disjoint_left]
  intro x hxm hxn
  rw [mem_dyadicInterval_iff] at hxm hxn
  have hpow : (2 : ℝ)⁻¹ ^ n ≤ (2 : ℝ)⁻¹ ^ (m + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_of_lt hlt)
  linarith

lemma mem_dyadicInterval_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ∃! n : ℕ, x ∈ dyadicInterval n := by
  have hx0 : 0 < x := hx.1
  have hx1 : x < 1 := hx.2
  have hex : ∃ n : ℕ, x ∈ dyadicInterval n := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hx0 (by norm_num : (2 : ℝ)⁻¹ < 1)
    induction n with
    | zero =>
      exfalso
      simp only [pow_zero] at hn
      linarith
    | succ n ih =>
      by_cases hlt : x < (2 : ℝ)⁻¹ ^ n
      · exact ⟨n, by rw [mem_dyadicInterval_iff]; exact ⟨le_of_lt hn, hlt⟩⟩
      · push Not at hlt
        rcases eq_or_lt_of_le hlt with rfl | hgt
        · cases n with
          | zero => simp at hx1
          | succ m =>
            refine ⟨m, ?_⟩
            rw [mem_dyadicInterval_iff]
            refine ⟨le_rfl, ?_⟩
            rw [pow_succ']
            have hp : (0 : ℝ) < (2 : ℝ)⁻¹ ^ m := by positivity
            linarith
        · exact ih hgt
  obtain ⟨n, hn⟩ := hex
  refine ⟨n, hn, fun m hm ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (pairwise_disjoint_dyadicInterval hne) hm hn

lemma iUnion_dyadicInterval : (⋃ n : ℕ, dyadicInterval n) = Ioo (0 : ℝ) 1 := by
  ext x
  simp only [mem_iUnion]
  exact ⟨fun ⟨n, hn⟩ ↦ dyadicInterval_subset_Ioo n hn,
    fun hx ↦ let ⟨n, hn, _⟩ := mem_dyadicInterval_of_mem_Ioo hx; ⟨n, hn⟩⟩

lemma volume_dyadicInterval (n : ℕ) :
    volume (dyadicInterval n) = ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (n + 1)) := by
  rw [dyadicInterval_def, Real.volume_Ico]
  congr 1
  rw [pow_succ']
  ring

lemma half_mem_dyadicInterval_succ {n : ℕ} {x : ℝ} (hx : x ∈ dyadicInterval n) :
    x / 2 ∈ dyadicInterval (n + 1) := by
  rw [mem_dyadicInterval_iff] at hx ⊢
  exact ⟨by rw [pow_succ']; linarith [hx.1], by rw [pow_succ']; linarith [hx.2]⟩

lemma add_one_div_two_mem_dyadicInterval_zero {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (x + 1) / 2 ∈ dyadicInterval 0 := by
  rw [mem_dyadicInterval_iff]
  norm_num
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

lemma two_mul_mem_dyadicInterval_pred {n : ℕ} {x : ℝ} (hx : x ∈ dyadicInterval (n + 1)) :
    2 * x ∈ dyadicInterval n := by
  rw [mem_dyadicInterval_iff] at hx ⊢
  exact ⟨by rw [pow_succ'] at hx; linarith [hx.1], by rw [pow_succ' _ n] at hx; linarith [hx.2]⟩

lemma dyadicInterval_zero_iff_ge_half {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    x ∈ dyadicInterval 0 ↔ 1 / 2 ≤ x := by
  rw [mem_dyadicInterval_iff]
  norm_num
  exact fun _ ↦ hx.2

/-! ### General $s$-ary regular partition of `(0, 1)` -/

/-- The $n$-th subinterval $I_{s, n} = [s^{-(n+1)}, s^{-n})$ of the $s$-ary regular partition
of $(0, 1)$ for $s > 1$ (`rds_arxiv.tex:653-656`, `1181-1186`). -/
def genInterval (s : ℝ) (n : ℕ) : Set ℝ :=
  Ico (s⁻¹ ^ (n + 1)) (s⁻¹ ^ n)

lemma genInterval_def (s : ℝ) (n : ℕ) :
    genInterval s n = Ico (s⁻¹ ^ (n + 1)) (s⁻¹ ^ n) := by
  unfold genInterval; rfl

lemma mem_genInterval_iff {s : ℝ} {n : ℕ} {x : ℝ} :
    x ∈ genInterval s n ↔ s⁻¹ ^ (n + 1) ≤ x ∧ x < s⁻¹ ^ n := by
  rw [genInterval_def, mem_Ico]

lemma genInterval_two (n : ℕ) : genInterval 2 n = dyadicInterval n := by
  rw [genInterval_def, dyadicInterval_def]

lemma genInterval_subset_Ioo {s : ℝ} (hs : 1 < s) (n : ℕ) : genInterval s n ⊆ Ioo (0 : ℝ) 1 := by
  intro x hx
  rw [mem_genInterval_iff] at hx
  have hs0 : 0 < s := by linarith
  have hpos : 0 < s⁻¹ ^ (n + 1) := by positivity
  have hle : s⁻¹ ^ n ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hs0.le) (inv_le_one_of_one_le₀ hs.le)
  exact ⟨lt_of_lt_of_le hpos hx.1, lt_of_lt_of_le hx.2 hle⟩

lemma measurableSet_genInterval (s : ℝ) (n : ℕ) : MeasurableSet (genInterval s n) := by
  rw [genInterval_def]
  exact measurableSet_Ico

lemma pairwise_disjoint_genInterval {s : ℝ} (hs : 1 < s) :
    Pairwise (Function.onFun Disjoint (genInterval s)) := by
  intro m n hmn
  wlog hlt : m < n with hsym
  · exact (hsym hs hmn.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)).symm
  rw [Function.onFun, Set.disjoint_left]
  intro x hxm hxn
  rw [mem_genInterval_iff] at hxm hxn
  have hs0 : 0 < s := by linarith
  have hpow : s⁻¹ ^ n ≤ s⁻¹ ^ (m + 1) :=
    pow_le_pow_of_le_one (inv_nonneg.mpr hs0.le) (inv_le_one_of_one_le₀ hs.le)
      (Nat.succ_le_of_lt hlt)
  linarith

lemma mem_genInterval_of_mem_Ioo {s : ℝ} (hs : 1 < s) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ∃! n : ℕ, x ∈ genInterval s n := by
  have hx0 : 0 < x := hx.1
  have hx1 : x < 1 := hx.2
  have hs0 : 0 < s := by linarith
  have hsinv_lt : s⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs
  have hex : ∃ n : ℕ, x ∈ genInterval s n := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hx0 hsinv_lt
    induction n with
    | zero =>
      exfalso
      simp only [pow_zero] at hn
      linarith
    | succ n ih =>
      by_cases hlt : x < s⁻¹ ^ n
      · exact ⟨n, by rw [mem_genInterval_iff]; exact ⟨le_of_lt hn, hlt⟩⟩
      · push Not at hlt
        rcases eq_or_lt_of_le hlt with rfl | hgt
        · cases n with
          | zero => simp at hx1
          | succ m =>
            refine ⟨m, ?_⟩
            rw [mem_genInterval_iff]
            refine ⟨le_rfl, ?_⟩
            rw [pow_succ']
            have hp : 0 < s⁻¹ ^ m := by positivity
            nlinarith
        · exact ih hgt
  obtain ⟨n, hn⟩ := hex
  refine ⟨n, hn, fun m hm ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp (pairwise_disjoint_genInterval hs hne) hm hn

lemma iUnion_genInterval {s : ℝ} (hs : 1 < s) :
    (⋃ n : ℕ, genInterval s n) = Ioo (0 : ℝ) 1 := by
  ext x
  simp only [mem_iUnion]
  exact ⟨fun ⟨n, hn⟩ ↦ genInterval_subset_Ioo hs n hn,
    fun hx ↦ let ⟨n, hn, _⟩ := mem_genInterval_of_mem_Ioo hs hx; ⟨n, hn⟩⟩

lemma volume_genInterval {s : ℝ} (hs : 1 < s) (n : ℕ) :
    volume (genInterval s n) = ENNReal.ofReal ((s - 1) / s ^ (n + 1)) := by
  have hs0 : s ≠ 0 := by linarith
  rw [genInterval_def, Real.volume_Ico]
  congr 1
  rw [inv_pow, inv_pow, pow_succ']
  field_simp

lemma div_mem_genInterval_succ {s : ℝ} (hs : 0 < s) {n : ℕ} {x : ℝ} (hx : x ∈ genInterval s n) :
    x / s ∈ genInterval s (n + 1) := by
  rw [mem_genInterval_iff] at hx ⊢
  have h1 : s⁻¹ ^ (n + 1 + 1) ≤ x / s := by
    rw [pow_succ', div_eq_mul_inv, mul_comm x]
    exact mul_le_mul_of_nonneg_left hx.1 (by positivity)
  have h2 : x / s < s⁻¹ ^ (n + 1) := by
    rw [pow_succ', div_eq_mul_inv, mul_comm x]
    exact mul_lt_mul_of_pos_left hx.2 (by positivity)
  exact ⟨h1, h2⟩

lemma add_nat_div_mem_genInterval_zero {s : ℕ} (hs : 2 ≤ s) {k : ℕ} (hk1 : 1 ≤ k)
    (hks : k < s) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    (x + (k : ℝ)) / (s : ℝ) ∈ genInterval (s : ℝ) 0 := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hk_le : (k : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast hks
  rw [mem_genInterval_iff, pow_one, pow_zero]
  refine ⟨?_, ?_⟩
  · rw [inv_eq_one_div, div_le_div_iff_of_pos_right hs_pos]
    linarith [hx.1]
  · rw [div_lt_one hs_pos]
    linarith [hx.2]

lemma mul_mem_genInterval_pred {s : ℝ} (hs : 0 < s) {n : ℕ} {x : ℝ}
    (hx : x ∈ genInterval s (n + 1)) :
    s * x ∈ genInterval s n := by
  have hs_ne : s ≠ 0 := ne_of_gt hs
  rw [mem_genInterval_iff] at hx ⊢
  have h1 : s⁻¹ ^ (n + 1) ≤ s * x := by
    have hx1 := hx.1
    rw [pow_succ'] at hx1
    have hmul := mul_le_mul_of_nonneg_left hx1 hs.le
    rwa [← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul] at hmul
  have h2 : s * x < s⁻¹ ^ n := by
    have hx2 := hx.2
    rw [pow_succ' s⁻¹ n] at hx2
    have hmul := mul_lt_mul_of_pos_left hx2 hs
    rwa [← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul] at hmul
  exact ⟨h1, h2⟩

lemma genInterval_zero_iff {s : ℝ} {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    x ∈ genInterval s 0 ↔ s⁻¹ ≤ x := by
  rw [mem_genInterval_iff, pow_one, pow_zero]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx.2⟩⟩

end

end Papers.arxiv_2308_09269
