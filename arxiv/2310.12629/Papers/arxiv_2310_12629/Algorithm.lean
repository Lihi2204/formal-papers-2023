module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryotaro Mitsuboshi, Kohei Hatano, Eiji
   Takimoto, "Online Combinatorial Linear Optimization via a Frank-Wolfe-based Metarounding
   Algorithm", arXiv:2310.12629, https://arxiv.org/abs/2310.12629. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12629.Regularization

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact

/-!
# Algorithm 1, Lemma 1, and Repaired Convergence Bounds (`arXiv:2310.12629`)

Formalizes Algorithm 1 (`alg:metarounding-erlpboost`, `main.tex:631–696`), Lemma 1
(`lem:justification`, `main.tex:993–1069`), the sharp counterexample to Lemma 1 when
$\ell_0 \cdot x > 1$, the repaired recurrence and convergence rate
$O(M^2 D_\infty^2 \ln(n) / \epsilon^2)$ for positive $x$, and the $M \le 1$ (including
ERLPBoost $x = \mathbf{1}$) special case where the original $O(D_\infty^2 \ln(n) / \epsilon^2)$
bound holds, all strictly under standard Lean axioms.

## Main definitions

- `Alg1RunGen`: execution trace of Algorithm 1 with arbitrary initial dual vector `ell₀`.
- `Alg1Run`: execution trace of literal Algorithm 1 (`ell₀ = fun _ => 1 / n`).
- `Alg1RunGen.combSucc`, `Alg1RunGen.maxOracleDot`, `Alg1RunGen.optGapSucc`, `Alg1RunGen.optGap`:
  iterate $C^{(k)} \lambda_k$, best oracle value $\max_{j \le k} c_{j+1} \cdot \ell_j$, and
  optimality gap $\epsilon_k$ (`alg-line:epsilon`).

## Main results

- `exists_alg1RunGen`, `exists_alg1Run`: every valid positive-`x` instance admits an `Alg1Run`.
- `lemma1_justification`, `lemma1_justification_of_le_one`: Lemma 1 (`lem:justification`) whenever
  $\ell_0 \cdot x \le 1$ (in particular for all $x \in [0, 1]^n$ or $\ell_0 \in \mathcal{L}$).
- `lemma1_full_metarounding_of_all_pos`: for strictly positive $x$, the Lemma 1 inequality on
  $\mathcal{L}$ implies full $(\alpha + \epsilon)$-metarounding over all $\ell \in \mathbb{R}_+^n$
  and bounds the optimal value of Line 10 (`eq:main-primal`).
- `lemma1_counterexample_ell0`: counterexample showing literal $\ell_0 = \frac{1}{n}\mathbf{1}$
  breaks Lemma 1 when $\frac{1}{n}\sum_i x_i > 1$.
- `lemma1_counterexample_zero_coord`: counterexample showing $\forall \ell \in \mathcal{L}$ does
  not extend to $\forall \ell \in \mathbb{R}_+^n$ when some $x_i = 0$.
- `repaired_lemma2_recurrence_sharp`, `repaired_lemma2_recurrence`: true recurrence
  $\epsilon_{k+1} \le (1 - \mu_k)\epsilon_k + 2 \eta \mu_k^2 M^2 D_\infty^2$ (and sharper constant
  $\frac{1}{2}$).
- `recurrence_rate_of_step_bound`: abstract Frank-Wolfe rate $\epsilon_k \le \frac{4 A}{k + 2}$
  for $k \ge 2$ (correcting the $k = 0$ base-case issue in `main.tex:1188–1192`).
- `repaired_theorem2_convergence`, `convergence_rate_of_ge_one`: repaired
  $O(M^2 D_\infty^2 \ln(n) / \epsilon^2)$ termination bound and the $x_i \ge 1$ ($M \le 1$)
  special case recovering $O(D_\infty^2 \ln(n) / \epsilon^2)$.
-/

public section

namespace Papers.arxiv_2310_12629

open scoped Matrix

/-! ### Formal Specification of Algorithm 1 (`alg:metarounding-erlpboost`, `main.tex:631–696`) -/

/-- Execution trace of Algorithm 1 (`alg:metarounding-erlpboost`) with initial dual vector `ell₀`.
Indexing convention: `c k` is $c_{k+1} = \mathcal{B}(\ell_k)$, `lam k` is $\lambda_{k+1} \in
\mathcal{P}^{k+1}$, and `ell k` is $\ell_k$ (with `ell 0 = ell₀` and
`ell (k + 1) = argmax_{ℓ ∈ L} (ℓ · C^{(k+1)} λ_{k+1} - (1 / η) Δ(ℓ))`). -/
public structure Alg1RunGen (n : ℕ) (B : (Fin n → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) (η : ℝ) (ell₀ : Fin n → ℝ) where
  /-- Oracle outputs `c k` ($= c_{k+1}$ in Algorithm 1 Line 3). -/
  c : ℕ → (Fin n → ℝ)
  /-- Regularized primal minimizers `lam k ∈ probSimplex (Fin (k + 1))` ($= \lambda_{k+1}$,
  Algorithm 1 Line 7). -/
  lam : (k : ℕ) → Fin (k + 1) → ℝ
  /-- Dual iterates `ell k` ($= \ell_k$, Algorithm 1 Lines 1 and 8). -/
  ell : ℕ → (Fin n → ℝ)
  /-- Line 1 initialization `ell 0 = ell₀`. -/
  ell_zero : ell 0 = ell₀
  /-- Line 3 oracle call `c_{k+1} = B(ℓ_k)`. -/
  c_eq : ∀ k, c k = B (ell k)
  /-- Line 7 simplex constraint `λ_{k+1} ∈ P^{k+1}`. -/
  lam_mem : ∀ k, lam k ∈ probSimplex (Fin (k + 1))
  /-- Line 7 optimality: `λ_{k+1}` minimizes `H⋆(C^{(k+1)} λ)` over `P^{k+1}`. -/
  lam_opt : ∀ k, ∀ μ ∈ probSimplex (Fin (k + 1)),
    regFuncConj x η (weightedComb (fun j : Fin (k + 1) => c j) (lam k)) ≤
      regFuncConj x η (weightedComb (fun j : Fin (k + 1) => c j) μ)
  /-- Line 8 feasibility: `ℓ_{k+1} ∈ L`. -/
  ell_succ_mem : ∀ k, ell (k + 1) ∈ lossSet x
  /-- Line 8 optimality: `ℓ_{k+1}` maximizes `ℓ · C^{(k+1)} λ_{k+1} - (1 / η) Δ(ℓ)` over `L`. -/
  ell_succ_opt : ∀ k, ∀ ℓ' ∈ lossSet x,
    ℓ' ⬝ᵥ weightedComb (fun j : Fin (k + 1) => c j) (lam k) - (1 / η) * klReg x ℓ' ≤
      ell (k + 1) ⬝ᵥ weightedComb (fun j : Fin (k + 1) => c j) (lam k) -
        (1 / η) * klReg x (ell (k + 1))

/-- Literal Algorithm 1 (`alg:metarounding-erlpboost`, `main.tex:642`), initialized with
$\ell_0 = \frac{1}{n} \mathbf{1}$. -/
public abbrev Alg1Run (n : ℕ) (B : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) (η : ℝ) :=
  Alg1RunGen n B x η (fun _ => 1 / (n : ℝ))

/-- Convex combination $C^{(m+1)} \lambda_{m+1} = \sum_{j=0}^{m} \lambda_{m+1, j} c_{j+1}$. -/
public def Alg1RunGen.combSucc {n : ℕ} {B : (Fin n → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} {η : ℝ} {ell₀ : Fin n → ℝ}
    (run : Alg1RunGen n B x η ell₀) (m : ℕ) : Fin n → ℝ :=
  weightedComb (fun j : Fin (m + 1) => run.c j) (run.lam m)

/-- Formula for `Alg1RunGen.combSucc`. -/
public theorem Alg1RunGen.combSucc_eq {n : ℕ} {B : (Fin n → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} {η : ℝ} {ell₀ : Fin n → ℝ}
    (run : Alg1RunGen n B x η ell₀) (m : ℕ) :
    run.combSucc m = weightedComb (fun j : Fin (m + 1) => run.c j) (run.lam m) := by
  rfl

private lemma range_succ_nonempty (k : ℕ) : (Finset.range (k + 1)).Nonempty :=
  ⟨0, Finset.mem_range.mpr (Nat.succ_pos k)⟩

/-- Running maximum oracle value $\max_{0 \le j \le k} c_{j+1} \cdot \ell_j$ in Line 4
(`alg-line:epsilon`, `main.tex:656`). -/
public noncomputable def Alg1RunGen.maxOracleDot {n : ℕ} {B : (Fin n → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} {η : ℝ} {ell₀ : Fin n → ℝ}
    (run : Alg1RunGen n B x η ell₀) (k : ℕ) : ℝ :=
  (Finset.range (k + 1)).sup' (range_succ_nonempty k)
    (fun j => run.c j ⬝ᵥ run.ell j)

/-- Monotonicity of `maxOracleDot` in `k`. -/
public theorem Alg1RunGen.maxOracleDot_mono {n : ℕ} {B : (Fin n → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} {η : ℝ} {ell₀ : Fin n → ℝ}
    (run : Alg1RunGen n B x η ell₀) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    run.maxOracleDot k₁ ≤ run.maxOracleDot k₂ := by
  unfold Alg1RunGen.maxOracleDot
  rw [Finset.sup'_le_iff]
  intro j hj
  exact Finset.le_sup' (f := fun j => run.c j ⬝ᵥ run.ell j)
    (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.succ_le_succ h)))

/-- Each individual oracle dot product is bounded by `maxOracleDot`. -/
public theorem Alg1RunGen.le_maxOracleDot {n : ℕ} {B : (Fin n → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} {η : ℝ} {ell₀ : Fin n → ℝ}
    (run : Alg1RunGen n B x η ell₀) {j k : ℕ} (hjk : j ≤ k) :
    run.c j ⬝ᵥ run.ell j ≤ run.maxOracleDot k := by
  unfold Alg1RunGen.maxOracleDot
  exact Finset.le_sup' (f := fun i => run.c i ⬝ᵥ run.ell i)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hjk))

/-- Upper bound on `maxOracleDot` from a uniform upper bound on `c j ⬝ᵥ ell j`. -/
public theorem Alg1RunGen.maxOracleDot_le_iff {n : ℕ} {B : (Fin n → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} {η : ℝ} {ell₀ : Fin n → ℝ}
    (run : Alg1RunGen n B x η ell₀) {k : ℕ} {r : ℝ} :
    run.maxOracleDot k ≤ r ↔ ∀ j ≤ k, run.c j ⬝ᵥ run.ell j ≤ r := by
  unfold Alg1RunGen.maxOracleDot
  rw [Finset.sup'_le_iff]
  constructor
  · intro h j hj; exact h j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  · intro h j hj; exact h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

/-- Optimality gap $\epsilon_{m+1} := H^\star(C^{(m+1)} \lambda_{m+1}) -
\max_{0 \le j \le m+1} c_{j+1} \cdot \ell_j$ (`alg-line:epsilon`, `main.tex:653–656`). -/
public noncomputable def Alg1RunGen.optGapSucc {n : ℕ} {B : (Fin n → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} {η : ℝ} {ell₀ : Fin n → ℝ}
    (run : Alg1RunGen n B x η ell₀) (m : ℕ) : ℝ :=
  (regFuncConj x η (run.combSucc m)).toReal - run.maxOracleDot (m + 1)

/-- 1-based optimality gap $\epsilon_k$ for $k \ge 1$ (`alg-line:epsilon`), matching
`run.optGapSucc (k - 1)`. -/
public noncomputable def Alg1RunGen.optGap {n : ℕ} {B : (Fin n → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} {η : ℝ} {ell₀ : Fin n → ℝ}
    (run : Alg1RunGen n B x η ell₀) (k : ℕ) (_hk : 1 ≤ k) : ℝ :=
  run.optGapSucc (k - 1)

/-- Formula relating `optGap (m + 1)` and `optGapSucc m`. -/
@[simp]
public theorem Alg1RunGen.optGap_succ {n : ℕ} {B : (Fin n → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} {η : ℝ} {ell₀ : Fin n → ℝ}
    (run : Alg1RunGen n B x η ell₀) (m : ℕ) :
    run.optGap (m + 1) (Nat.succ_pos m) = run.optGapSucc m := by
  rfl

/-- Explicit formula for `optGapSucc`. -/
public theorem Alg1RunGen.optGapSucc_eq {n : ℕ} {B : (Fin n → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} {η : ℝ} {ell₀ : Fin n → ℝ}
    (run : Alg1RunGen n B x η ell₀) (m : ℕ) :
    run.optGapSucc m = (regFuncConj x η (run.combSucc m)).toReal - run.maxOracleDot (m + 1) := by
  rfl

/-- Nonnegativity of all dual iterates `ell k` when `ell₀` is nonnegative. -/
public theorem Alg1RunGen.ell_nonneg {n : ℕ} {B : (Fin n → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} {η : ℝ} {ell₀ : Fin n → ℝ}
    (run : Alg1RunGen n B x η ell₀) (hℓ₀ : ∀ i, 0 ≤ ell₀ i) (k : ℕ) (i : Fin n) :
    0 ≤ run.ell k i := by
  cases k with
  | zero => rw [run.ell_zero]; exact hℓ₀ i
  | succ m => exact ((run.ell_succ_mem m).1 i).1

/-- For positive `x` and `η > 0`, `run.ell (m + 1)` equals the unique closed-form maximizer
`dualMaximizer x η (run.combSucc m)`. -/
public theorem Alg1RunGen.ell_succ_eq_dualMaximizer {n : ℕ} (hn : 0 < n)
    {B : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    {η : ℝ} (hη : 0 < η) {ell₀ : Fin n → ℝ}
    (run : Alg1RunGen n B x η ell₀) (m : ℕ) :
    run.ell (m + 1) = dualMaximizer x η (run.combSucc m) :=
  dualMaximizer_unique hn hx hη (run.combSucc m) (run.ell_succ_mem m) (run.ell_succ_opt m)

/-! ### Existence of Algorithm 1 Executions (Non-Vacuity of `Alg1RunGen`) -/

/-- Every finite family of vectors `v : Fin (k + 1) → (Fin n → ℝ)` admits a simplex minimizer
of `regFuncConj x η (weightedComb v ·)` when `0 < n`, `∀ i, 0 < x i`, `0 < η`. -/
private lemma exists_simplex_minimizer {n k : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) {η : ℝ} (hη : 0 < η) (v : Fin (k + 1) → (Fin n → ℝ)) :
    ∃ lam ∈ probSimplex (Fin (k + 1)),
      ∀ μ ∈ probSimplex (Fin (k + 1)),
        regFuncConj x η (weightedComb v lam) ≤ regFuncConj x η (weightedComb v μ) := by
  have hcont_comb : Continuous (fun μ : Fin (k + 1) → ℝ => weightedComb v μ) := by
    rw [continuous_pi_iff]
    intro i
    simp only [weightedComb_apply]
    fun_prop
  have hcont :
      Continuous (fun μ : Fin (k + 1) → ℝ => (regFuncConj x η (weightedComb v μ)).toReal) :=
    (regFuncConj_continuous hn hx hη).comp hcont_comb
  obtain ⟨lam, hlam_mem, hlam_min⟩ :=
    (isCompact_probSimplex (Fin (k + 1))).exists_isMinOn
      (probSimplex_nonempty (Fin (k + 1))) hcont.continuousOn
  refine ⟨lam, hlam_mem, fun μ hμ => ?_⟩
  rw [regFuncConj_eq_logSumExp hn hx hη, regFuncConj_eq_logSumExp hn hx hη]
  have hle : (regFuncConj x η (weightedComb v lam)).toReal ≤
      (regFuncConj x η (weightedComb v μ)).toReal := hlam_min hμ
  rw [regFuncConj_toReal_eq_logSumExp hn hx hη, regFuncConj_toReal_eq_logSumExp hn hx hη] at hle
  exact_mod_cast hle

/-- Existence of an execution trace of Algorithm 1 (`Alg1RunGen`) for every positive `x`,
`η > 0`, `n > 0`, arbitrary oracle `B`, and initial vector `ell₀`. -/
public theorem exists_alg1RunGen {n : ℕ} (hn : 0 < n) (B : (Fin n → ℝ) → (Fin n → ℝ))
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {η : ℝ} (hη : 0 < η) (ell₀ : Fin n → ℝ) :
    Nonempty (Alg1RunGen n B x η ell₀) := by
  classical
  let chooseLam : ∀ (k : ℕ) (v : Fin (k + 1) → (Fin n → ℝ)),
      { lam : Fin (k + 1) → ℝ //
        lam ∈ probSimplex (Fin (k + 1)) ∧
        ∀ μ ∈ probSimplex (Fin (k + 1)),
          regFuncConj x η (weightedComb v lam) ≤ regFuncConj x η (weightedComb v μ) } :=
    fun _ v =>
      let h := exists_simplex_minimizer hn hx hη v
      ⟨h.choose, h.choose_spec⟩
  -- Define `build k : Fin (k + 1) → (Fin n → ℝ)` recursively by `Nat.rec`.
  let build : (k : ℕ) → (Fin (k + 1) → (Fin n → ℝ)) :=
    Nat.rec (fun _ => ell₀) fun m prev =>
      let cvec : Fin (m + 1) → (Fin n → ℝ) := fun j => B (prev j)
      let lam := (chooseLam m cvec).1
      let ellNext := dualMaximizer x η (weightedComb cvec lam)
      Fin.snoc (α := fun _ => Fin n → ℝ) prev ellNext
  have hbuild_cast : ∀ (m : ℕ) (j : Fin (m + 1)),
      build (m + 1) j.castSucc = build m j := fun m j =>
    Fin.snoc_castSucc (α := fun _ => Fin n → ℝ)
      (dualMaximizer x η
        (weightedComb (fun i => B (build m i)) (chooseLam m (fun i => B (build m i))).1))
      (build m) j
  have hbuild_agree : ∀ {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (j : Fin (m₁ + 1)),
      build m₂ ⟨j.1, lt_of_lt_of_le j.2 (Nat.succ_le_succ h)⟩ = build m₁ j := by
    intro m₁ m₂ h
    induction h with
    | refl => intro j; rfl
    | @step m hm ih =>
      intro j
      have hcast : (⟨j.1, lt_of_lt_of_le j.2 (Nat.succ_le_succ (Nat.le_succ_of_le hm))⟩ :
          Fin (m + 2)) =
          (⟨j.1, lt_of_lt_of_le j.2 (Nat.succ_le_succ hm)⟩ : Fin (m + 1)).castSucc :=
        rfl
      rw [hcast, hbuild_cast, ih]
  let ell : ℕ → (Fin n → ℝ) := fun k => build k (Fin.last k)
  have hell_eq : ∀ (m : ℕ) (j : Fin (m + 1)), build m j = ell j.1 := by
    intro m j
    have hle : j.1 ≤ m := Nat.lt_succ_iff.mp j.2
    simpa [ell] using hbuild_agree hle (Fin.last j.1)
  let c : ℕ → (Fin n → ℝ) := fun k => B (ell k)
  let lam : (k : ℕ) → Fin (k + 1) → ℝ := fun k => (chooseLam k (fun j : Fin (k + 1) => c j.1)).1
  have hell_succ : ∀ k : ℕ, ell (k + 1) =
      dualMaximizer x η (weightedComb (fun j : Fin (k + 1) => c j.1) (lam k)) := by
    intro k
    have hcvec : (fun j : Fin (k + 1) => B (build k j)) = (fun j : Fin (k + 1) => c j.1) := by
      ext j i; simp [c, hell_eq k j]
    have hsnoc : ell (k + 1) =
        dualMaximizer x η
          (weightedComb (fun j : Fin (k + 1) => B (build k j))
            (chooseLam k (fun j : Fin (k + 1) => B (build k j))).1) :=
      Fin.snoc_last (α := fun _ => Fin n → ℝ)
        (dualMaximizer x η
          (weightedComb (fun j : Fin (k + 1) => B (build k j))
            (chooseLam k (fun j : Fin (k + 1) => B (build k j))).1))
        (build k)
    rw [hsnoc, hcvec]
  refine ⟨{
    c := c
    lam := lam
    ell := ell
    ell_zero := rfl
    c_eq := fun _ => rfl
    lam_mem := fun k => (chooseLam k (fun j : Fin (k + 1) => c j.1)).2.1
    lam_opt := fun k => (chooseLam k (fun j : Fin (k + 1) => c j.1)).2.2
    ell_succ_mem := fun k => by
      rw [hell_succ k]
      exact dualMaximizer_mem_lossSet hn hx η _
    ell_succ_opt := fun k ℓ' hℓ' => by
      rw [hell_succ k]
      exact dualMaximizer_isMaxOn hn hx hη _ hℓ'
  }⟩

/-- Existence of an execution trace of literal Algorithm 1 (`Alg1Run`). -/
public theorem exists_alg1Run {n : ℕ} (hn : 0 < n) (B : (Fin n → ℝ) → (Fin n → ℝ))
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {η : ℝ} (hη : 0 < η) :
    Nonempty (Alg1Run n B x η) :=
  exists_alg1RunGen hn B hx hη (fun _ => 1 / (n : ℝ))

/-! ### Lemma 1 (`lem:justification`, `main.tex:993–1069`) -/

/-- Auxiliary finiteness lemma: whenever `0 < n`, `∀ i, 0 ≤ x i`, `(lossSet x).Nonempty`, and
`0 < η`, `regFuncConj x η θ` is finite (`≠ ⊤` and `≠ ⊥`). -/
public theorem regFuncConj_ne_top_and_ne_bot {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hL : (lossSet x).Nonempty) {η : ℝ} (hη : 0 < η) (θ : Fin n → ℝ) :
    regFuncConj x η θ ≠ ⊤ ∧ regFuncConj x η θ ≠ ⊥ := by
  obtain ⟨ℓ₀, hℓ₀⟩ := hL
  have hnb : regFuncConj x η θ ≠ ⊥ := by
    apply TauCeti.fenchelConjugate_ne_bot (dotProductBilin (Fin n))
    rw [regFunc_of_mem hℓ₀]
    exact EReal.coe_ne_top _
  have hnt : regFuncConj x η θ ≠ ⊤ := by
    have hle : regFuncConj x η θ ≤ ((n * dualBoundM x * ‖θ‖ : ℝ) : EReal) := by
      apply TauCeti.fenchelConjugate_le
      intro ℓ
      by_cases hℓ : ℓ ∈ lossSet x
      · rw [dotProductBilin_apply, regFunc_of_mem hℓ]
        have hkl : 0 ≤ (1 / η) * klReg x ℓ :=
          mul_nonneg (le_of_lt (div_pos one_pos hη)) (klReg_nonneg hn hx hℓ)
        have hdot : ℓ ⬝ᵥ θ ≤ n * dualBoundM x * ‖θ‖ := by
          calc
            ℓ ⬝ᵥ θ ≤ l1Norm ℓ * lInfNorm θ := dotProduct_le_l1Norm_mul_lInfNorm ℓ θ
            _ ≤ (n * dualBoundM x) * ‖θ‖ := by
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg θ)
              rw [l1Norm_eq_sum]
              calc
                ∑ i : Fin n, |ℓ i| ≤ ∑ _i : Fin n, dualBoundM x :=
                  Finset.sum_le_sum fun i _ => by
                    rw [abs_of_nonneg (hℓ.1 i).1]; exact (hℓ.1 i).2
                _ = n * dualBoundM x := by simp
        exact_mod_cast (show ℓ ⬝ᵥ θ - (1 / η) * klReg x ℓ ≤ n * dualBoundM x * ‖θ‖ by linarith)
      · rw [regFunc_of_notMem hℓ]; simp
    exact ne_of_lt (lt_of_le_of_lt hle (EReal.coe_lt_top _))
  exact ⟨hnt, hnb⟩

/-- Lemma 1 (`lem:justification`, `main.tex:993–1069`): whenever `ℓ₀ ≥ 0`, `ℓ₀ · x ≤ 1`,
`η ≥ 2 ln(n) / ε`, and `optGapSucc m ≤ ε / 2`, the iterate $C^{(m+1)} \lambda_{m+1}$ satisfies
`combSucc m ⬝ᵥ ℓ ≤ (α + ε) * (x ⬝ᵥ ℓ)` for all `ℓ ∈ lossSet x`. -/
public theorem lemma1_justification {n : ℕ} (hn : 0 < n) {C : Finset (Fin n → ℝ)}
    {relaxC : Set (Fin n → ℝ)} {α : ℝ} {B : (Fin n → ℝ) → (Fin n → ℝ)}
    {x ell₀ : Fin n → ℝ} {ε η : ℝ}
    (hB : IsRelaxApproxAlg (C : Set (Fin n → ℝ)) relaxC α B)
    (hx_rel : x ∈ relaxC) (hx_nn : ∀ i, 0 ≤ x i) (hα : 0 ≤ α)
    (hε : 0 < ε) (hη_pos : 0 < η) (hη : 2 * Real.log n / ε ≤ η)
    (hℓ₀_nn : ∀ i, 0 ≤ ell₀ i) (hℓ₀_dot : ell₀ ⬝ᵥ x ≤ 1)
    (run : Alg1RunGen n B x η ell₀) (m : ℕ) (hgap : run.optGapSucc m ≤ ε / 2) :
    ∀ ℓ ∈ lossSet x, run.combSucc m ⬝ᵥ ℓ ≤ (α + ε) * (x ⬝ᵥ ℓ) := by
  intro ℓ hℓ
  have hfin := regFuncConj_ne_top_and_ne_bot hn hx_nn ⟨ℓ, hℓ⟩ hη_pos (run.combSucc m)
  -- Step 1: Lower bound `H⋆(C^{(m+1)} λ_{m+1}) ≥ ℓ · C^{(m+1)} λ_{m+1} - ε / 2`.
  have hsub : ((ℓ ⬝ᵥ run.combSucc m : ℝ) : EReal) - (((1 / η) * klReg x ℓ : ℝ) : EReal) ≤
      regFuncConj x η (run.combSucc m) := by
    have h := TauCeti.sub_le_fenchelConjugate (dotProductBilin (Fin n)) (regFunc x η) ℓ
      (run.combSucc m)
    rw [dotProductBilin_apply, regFunc_of_mem hℓ] at h
    exact h
  rw [← EReal.coe_toReal hfin.1 hfin.2] at hsub
  have hH_ge : ℓ ⬝ᵥ run.combSucc m - (1 / η) * klReg x ℓ ≤
      (regFuncConj x η (run.combSucc m)).toReal := by exact_mod_cast hsub
  have hkl_le : (1 / η) * klReg x ℓ ≤ ε / 2 := by
    have h1 : (1 / η) * klReg x ℓ ≤ (1 / η) * Real.log n :=
      mul_le_mul_of_nonneg_left (klReg_le_log hn hx_nn hℓ) (le_of_lt (div_pos one_pos hη_pos))
    have h2 : (1 / η) * Real.log n ≤ ε / 2 := by
      have hmul : 2 * Real.log n ≤ η * ε := (div_le_iff₀ hε).1 hη
      have hη0 : η ≠ 0 := ne_of_gt hη_pos
      have h3 : Real.log n / η ≤ ε / 2 := (div_le_iff₀ hη_pos).2 (by linarith)
      simpa [one_div, div_eq_inv_mul] using h3
    linarith
  -- Step 2: Upper bound `maxOracleDot (m + 1) ≤ α`.
  have hmax_le : run.maxOracleDot (m + 1) ≤ α := by
    rw [Alg1RunGen.maxOracleDot_le_iff]
    intro j _
    rw [run.c_eq j]
    have hdot_le : B (run.ell j) ⬝ᵥ run.ell j ≤ α * (x ⬝ᵥ run.ell j) :=
      hB.dotProduct_le (run.ell_nonneg hℓ₀_nn j) hx_rel
    have hx_dot : x ⬝ᵥ run.ell j ≤ 1 := by
      cases j with
      | zero => rw [run.ell_zero, dotProduct_comm]; exact hℓ₀_dot
      | succ r => rw [dotProduct_comm, (run.ell_succ_mem r).2]
    have hαx : α * (x ⬝ᵥ run.ell j) ≤ α * 1 := mul_le_mul_of_nonneg_left hx_dot hα
    linarith
  -- Step 3: Combine with `optGapSucc m ≤ ε / 2` and `x · ℓ = 1`.
  rw [Alg1RunGen.optGapSucc_eq] at hgap
  have hxℓ : x ⬝ᵥ ℓ = 1 := by rw [dotProduct_comm, hℓ.2]
  rw [dotProduct_comm (run.combSucc m) ℓ, hxℓ, mul_one]
  linarith

/-- Specialization of Lemma 1 (`lem:justification`) to literal Algorithm 1 (`ell₀ = (1/n) 1`)
whenever `∀ i, x i ≤ 1` (in particular for all `x ∈ [0, 1]^n`, matching set cover and binary
combinatorial relaxations). -/
public theorem lemma1_justification_of_le_one {n : ℕ} (hn : 0 < n) {C : Finset (Fin n → ℝ)}
    {relaxC : Set (Fin n → ℝ)} {α : ℝ} {B : (Fin n → ℝ) → (Fin n → ℝ)}
    {x : Fin n → ℝ} {ε η : ℝ}
    (hB : IsRelaxApproxAlg (C : Set (Fin n → ℝ)) relaxC α B)
    (hx_rel : x ∈ relaxC) (hx_nn : ∀ i, 0 ≤ x i) (hx_le : ∀ i, x i ≤ 1)
    (hα : 0 ≤ α) (hε : 0 < ε) (hη_pos : 0 < η) (hη : 2 * Real.log n / ε ≤ η)
    (run : Alg1Run n B x η) (m : ℕ) (hgap : run.optGapSucc m ≤ ε / 2) :
    ∀ ℓ ∈ lossSet x, run.combSucc m ⬝ᵥ ℓ ≤ (α + ε) * (x ⬝ᵥ ℓ) := by
  have hℓ₀_nn : ∀ i : Fin n, 0 ≤ (1 : ℝ) / (n : ℝ) := fun _ => by positivity
  have hℓ₀_dot : (fun _ : Fin n => (1 : ℝ) / (n : ℝ)) ⬝ᵥ x ≤ 1 := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    calc
      (fun _ : Fin n => (1 : ℝ) / (n : ℝ)) ⬝ᵥ x = ∑ i : Fin n, (1 / (n : ℝ)) * x i := rfl
      _ ≤ ∑ _i : Fin n, (1 / (n : ℝ)) * 1 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx_le i) (by positivity)
      _ = (n : ℝ) * (1 / (n : ℝ)) := by simp
      _ = 1 := by field_simp [ne_of_gt hn_pos]
  exact lemma1_justification hn hB hx_rel hx_nn hα hε hη_pos hη hℓ₀_nn hℓ₀_dot run m hgap

/-- When all entries of `x` are strictly positive, the Lemma 1 bound on `lossSet x` extends to
all nonnegative loss vectors `ℓ ∈ ℝ₊^n` and produces a genuine `(α + ε)`-metarounding distribution
over `C` (and hence certifies Line 10 of Algorithm 1). -/
public theorem lemma1_full_metarounding_of_all_pos {n : ℕ} {C : Finset (Fin n → ℝ)}
    {relaxC : Set (Fin n → ℝ)} {α : ℝ} {B : (Fin n → ℝ) → (Fin n → ℝ)}
    {x ell₀ : Fin n → ℝ} {ε η : ℝ}
    (hB : IsRelaxApproxAlg (C : Set (Fin n → ℝ)) relaxC α B)
    (hx_pos : ∀ i, 0 < x i) (hℓ₀_nn : ∀ i, 0 ≤ ell₀ i)
    (run : Alg1RunGen n B x η ell₀) (m : ℕ)
    (hL_bound : ∀ ℓ ∈ lossSet x, run.combSucc m ⬝ᵥ ℓ ≤ (α + ε) * (x ⬝ᵥ ℓ)) :
    (∀ ℓ : Fin n → ℝ, (∀ i, 0 ≤ ℓ i) → run.combSucc m ⬝ᵥ ℓ ≤ (α + ε) * (x ⬝ᵥ ℓ)) ∧
    ∃ lamC : C → ℝ, IsAlphaMetaroundingDist C (α + ε) x lamC ∧
      expectedComb C lamC = run.combSucc m := by
  classical
  have hcoord : ∀ i : Fin n, run.combSucc m i ≤ (α + ε) * x i := by
    intro i
    let e_i : Fin n → ℝ := Pi.single i (1 / x i)
    have he_mem : e_i ∈ lossSet x := by
      refine ⟨fun j => ?_, ?_⟩
      · by_cases hji : j = i
        · subst hji
          simp only [e_i, Pi.single_eq_same]
          exact ⟨div_nonneg zero_le_one (le_of_lt (hx_pos j)),
            one_div_le_dualBoundM (ne_of_gt (hx_pos j))⟩
        · simp only [e_i, Pi.single_eq_of_ne hji]
          exact ⟨le_rfl, dualBoundM_nonneg fun k => le_of_lt (hx_pos k)⟩
      · simp only [dotProduct, e_i, Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        exact div_mul_cancel₀ 1 (ne_of_gt (hx_pos i))
    have hb := hL_bound e_i he_mem
    have hlhs : run.combSucc m ⬝ᵥ e_i = run.combSucc m i / x i := by
      simp only [dotProduct, e_i, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      ring
    have hrhs : x ⬝ᵥ e_i = 1 := by rw [dotProduct_comm, he_mem.2]
    rw [hlhs, hrhs, mul_one] at hb
    exact (div_le_iff₀ (hx_pos i)).1 hb
  have hall : ∀ ℓ : Fin n → ℝ, (∀ i, 0 ≤ ℓ i) → run.combSucc m ⬝ᵥ ℓ ≤ (α + ε) * (x ⬝ᵥ ℓ) := by
    intro ℓ hℓ
    calc
      run.combSucc m ⬝ᵥ ℓ = ∑ i : Fin n, run.combSucc m i * ℓ i := rfl
      _ ≤ ∑ i : Fin n, ((α + ε) * x i) * ℓ i :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hcoord i) (hℓ i)
      _ = (α + ε) * (x ⬝ᵥ ℓ) := by
        simp only [dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
  -- Aggregate `run.lam m : Fin (m + 1) → ℝ` into a distribution `lamC : C → ℝ`.
  have hc_mem : ∀ j : Fin (m + 1), run.c j.1 ∈ C := fun j => by
    rw [run.c_eq j.1]
    exact hB.mem_comb (run.ell_nonneg hℓ₀_nn j.1)
  let lamC : C → ℝ := fun c =>
    ∑ j : Fin (m + 1), if run.c j.1 = c.1 then run.lam m j else 0
  have hlamC_mem : lamC ∈ probSimplex C := by
    refine ⟨fun c => Finset.sum_nonneg fun j _ => by
        split_ifs
        · exact (run.lam_mem m).1 j
        · exact le_rfl, ?_⟩
    simp only [lamC]
    rw [Finset.sum_comm]
    have hinner : ∀ j : Fin (m + 1),
        (∑ c : C, if run.c j.1 = c.1 then run.lam m j else 0) = run.lam m j := by
      intro j
      rw [Finset.sum_eq_single ⟨run.c j.1, hc_mem j⟩]
      · simp
      · intro c _ hne
        have hne' : run.c j.1 ≠ c.1 := fun h => hne (Subtype.ext h.symm)
        simp [hne']
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hinner]
    exact (run.lam_mem m).2
  have hexp_eq : expectedComb C lamC = run.combSucc m := by
    ext i
    simp only [expectedComb_apply, Alg1RunGen.combSucc_eq, weightedComb_apply, lamC, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single ⟨run.c j.1, hc_mem j⟩]
    · simp
    · intro c _ hne
      have hne' : run.c j.1 ≠ c.1 := fun h => hne (Subtype.ext h.symm)
      simp [hne']
    · intro h; exact (h (Finset.mem_univ _)).elim
  refine ⟨hall, lamC, isAlphaMetaroundingDist_iff_coord.mpr ⟨hlamC_mem, fun i => ?_⟩, hexp_eq⟩
  rw [hexp_eq]
  exact hcoord i

/-- Counterexample showing literal Algorithm 1's initialization $\ell_0 = \frac{1}{n}\mathbf{1}$
(`main.tex:642`) violates Lemma 1 (`lem:justification`) when $\frac{1}{n}\sum_i x_i > 1$:
for $n = 2$, $\mathcal{C} = \{(20, 0), (0, 20)\}$, $x = (10, 10) \in \mathrm{conv}(\mathcal{C})$,
$\alpha = 1$, $\epsilon = 1/2$, $\eta = 2 \ln 2 / \epsilon = 4 \ln 2$, we have
$\epsilon_1 < 0 \le \epsilon / 2$ yet $C^{(1)} \lambda_1 \cdot (1/10, 0) = 2 > 3/2 =
(\alpha + \epsilon)(x \cdot (1/10, 0))$. -/
public theorem lemma1_counterexample_ell0 :
    let c₁ : Fin 2 → ℝ := ![20, 0]
    let c₂ : Fin 2 → ℝ := ![0, 20]
    let C : Finset (Fin 2 → ℝ) := {c₁, c₂}
    let relaxC : Set (Fin 2 → ℝ) := convexHull ℝ (C : Set (Fin 2 → ℝ))
    let B : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun ℓ => if ℓ 0 ≤ ℓ 1 then c₁ else c₂
    let x : Fin 2 → ℝ := ![10, 10]
    let ε : ℝ := 1 / 2
    let η : ℝ := 2 * Real.log 2 / ε
    IsRelaxApproxAlg (C : Set (Fin 2 → ℝ)) relaxC 1 B ∧
    x ∈ relaxC ∧
    ∃ run : Alg1Run 2 B x η,
      run.optGapSucc 0 ≤ ε / 2 ∧
      ∃ ℓ ∈ lossSet x, ¬(run.combSucc 0 ⬝ᵥ ℓ ≤ (1 + ε) * (x ⬝ᵥ ℓ)) := by
  classical
  dsimp only
  set c₁ : Fin 2 → ℝ := ![20, 0]
  set c₂ : Fin 2 → ℝ := ![0, 20]
  set C : Finset (Fin 2 → ℝ) := {c₁, c₂}
  set relaxC : Set (Fin 2 → ℝ) := convexHull ℝ (C : Set (Fin 2 → ℝ))
  set B : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun ℓ => if ℓ 0 ≤ ℓ 1 then c₁ else c₂
  set x : Fin 2 → ℝ := ![10, 10]
  set ε : ℝ := 1 / 2
  set η : ℝ := 2 * Real.log 2 / ε
  have hη_pos : 0 < η := div_pos (mul_pos two_pos (Real.log_pos one_lt_two)) (by norm_num [ε])
  have hx_pos : ∀ i : Fin 2, 0 < x i := fun i => by fin_cases i <;> norm_num [x]
  have hB : IsRelaxApproxAlg (C : Set (Fin 2 → ℝ)) relaxC 1 B := by
    refine ⟨convex_convexHull ℝ _, subset_convexHull ℝ _, fun ℓ _ => ?_⟩
    have hmem : B ℓ ∈ (C : Set (Fin 2 → ℝ)) := by
      dsimp [B]; split_ifs <;> simp [C]
    refine ⟨hmem, fun p hp => ?_⟩
    rw [one_mul]
    have hsub : (C : Set (Fin 2 → ℝ)) ⊆ {q : Fin 2 → ℝ | B ℓ ⬝ᵥ ℓ ≤ q ⬝ᵥ ℓ} := by
      intro q hq
      simp only [Finset.mem_coe, C, Finset.mem_insert, Finset.mem_singleton] at hq
      dsimp [B]
      split_ifs with h01
      · rcases hq with rfl | rfl
        · exact le_rfl
        · simp [dotProduct, Fin.sum_univ_two, c₁, c₂]; linarith
      · rcases hq with rfl | rfl
        · simp [dotProduct, Fin.sum_univ_two, c₁, c₂]; linarith
        · exact le_rfl
    have hconv : Convex ℝ {q : Fin 2 → ℝ | B ℓ ⬝ᵥ ℓ ≤ q ⬝ᵥ ℓ} := by
      intro q₁ hq₁ q₂ hq₂ a b ha hb hab
      change B ℓ ⬝ᵥ ℓ ≤ (a • q₁ + b • q₂) ⬝ᵥ ℓ
      rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      have h1 : a * (B ℓ ⬝ᵥ ℓ) ≤ a * (q₁ ⬝ᵥ ℓ) := mul_le_mul_of_nonneg_left hq₁ ha
      have h2 : b * (B ℓ ⬝ᵥ ℓ) ≤ b * (q₂ ⬝ᵥ ℓ) := mul_le_mul_of_nonneg_left hq₂ hb
      have hsum : a * (B ℓ ⬝ᵥ ℓ) + b * (B ℓ ⬝ᵥ ℓ) = B ℓ ⬝ᵥ ℓ := by
        rw [← add_mul, hab, one_mul]
      linarith
    exact convexHull_min hsub hconv hp
  have hx_rel : x ∈ relaxC := by
    have hcomb : x = (1 / 2 : ℝ) • c₁ + (1 / 2 : ℝ) • c₂ := by
      ext i; fin_cases i <;> norm_num [x, c₁, c₂]
    rw [hcomb]
    exact (convex_convexHull ℝ _)
      (subset_convexHull ℝ _ (by simp [C])) (subset_convexHull ℝ _ (by simp [C]))
      (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨run⟩ := exists_alg1Run (by norm_num) B hx_pos hη_pos
  refine ⟨hB, hx_rel, run, ?_, ?_⟩
  · have hc0 : run.c 0 = c₁ := by
      rw [run.c_eq 0, run.ell_zero]
      simp [B]
    have hcomb0 : run.combSucc 0 = c₁ := by
      ext i
      rw [Alg1RunGen.combSucc_eq, weightedComb_apply, Fin.sum_univ_one]
      have hlam0 : run.lam 0 0 = 1 := by
        have := (run.lam_mem 0).2
        simpa [Fin.sum_univ_one] using this
      rw [hlam0, one_mul, Fin.val_zero, hc0]
    have hH0_lt : (regFuncConj x η (run.combSucc 0)).toReal ≤ 2 := by
      rw [hcomb0, regFuncConj_toReal_eq_logSumExp (by norm_num) hx_pos hη_pos c₁,
        logSumExpWeighted_eq]
      have harg : (∑ i : Fin 2, Real.exp (η * (c₁ i / x i))) / (2 : ℝ) ≤ Real.exp (2 * η) := by
        simp only [Fin.sum_univ_two, c₁, x, Matrix.cons_val_zero, Matrix.cons_val_one,
          zero_div, mul_zero, Real.exp_zero]
        have h20 : (20 : ℝ) / 10 = 2 := by norm_num
        rw [h20, mul_comm η 2]
        have hge : (1 : ℝ) ≤ Real.exp (2 * η) := Real.one_le_exp (by positivity)
        linarith
      have hlog := Real.log_le_log (by positivity) harg
      rw [Real.log_exp] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt (div_pos one_pos hη_pos))
      have hη0 : η ≠ 0 := ne_of_gt hη_pos
      have hsimp : (1 / η) * (2 * η) = 2 := by field_simp [hη0]
      linarith
    have hmax_ge : (10 : ℝ) ≤ run.maxOracleDot 1 := by
      have h0 := run.le_maxOracleDot (j := 0) (k := 1) (by omega)
      have hdot0 : run.c 0 ⬝ᵥ run.ell 0 = 10 := by
        rw [hc0, run.ell_zero]
        norm_num [dotProduct, Fin.sum_univ_two, c₁]
      linarith
    rw [Alg1RunGen.optGapSucc_eq]
    norm_num [ε]
    linarith
  · let ℓ : Fin 2 → ℝ := ![1 / 10, 0]
    have hM : dualBoundM x = 1 / 10 := by
      apply le_antisymm
      · refine dualBoundM_le_of_forall (by norm_num) fun i _ => ?_
        fin_cases i <;> norm_num [x]
      · simpa [x] using one_div_le_dualBoundM (x := x) (i := 0) (by norm_num [x])
    have hℓ_mem : ℓ ∈ lossSet x := by
      refine ⟨fun i => ?_, ?_⟩
      · fin_cases i <;> norm_num [ℓ, hM]
      · norm_num [dotProduct, Fin.sum_univ_two, ℓ, x]
    have hc0 : run.c 0 = c₁ := by rw [run.c_eq 0, run.ell_zero]; simp [B]
    have hcomb0 : run.combSucc 0 = c₁ := by
      ext i
      rw [Alg1RunGen.combSucc_eq, weightedComb_apply, Fin.sum_univ_one]
      have hlam0 : run.lam 0 0 = 1 := by
        have := (run.lam_mem 0).2
        simpa [Fin.sum_univ_one] using this
      rw [hlam0, one_mul, Fin.val_zero, hc0]
    refine ⟨ℓ, hℓ_mem, ?_⟩
    rw [hcomb0]
    norm_num [dotProduct, Fin.sum_univ_two, c₁, ℓ, x, ε]

/-- Counterexample showing that when some coordinate `x i = 0`, satisfying
`v ⬝ᵥ ℓ ≤ (α + ε) * (x ⬝ᵥ ℓ)` for all `ℓ ∈ lossSet x` does NOT imply the metarounding bound
for all `ℓ ∈ ℝ₊^n`: for `x = (0, 1)`, `v = (1/2, 1)`, `α = 1`, `ε = 1/2`, the bound holds on
`lossSet x = [0, 1] × {1}` yet fails at `ℓ = (1, 0) ∈ ℝ₊^2`. -/
public theorem lemma1_counterexample_zero_coord :
    let x : Fin 2 → ℝ := ![0, 1]
    let v : Fin 2 → ℝ := ![1 / 2, 1]
    (∀ ℓ ∈ lossSet x, v ⬝ᵥ ℓ ≤ (1 + (1 / 2 : ℝ)) * (x ⬝ᵥ ℓ)) ∧
    ∃ ℓ : Fin 2 → ℝ, (∀ i, 0 ≤ ℓ i) ∧ ¬(v ⬝ᵥ ℓ ≤ (1 + (1 / 2 : ℝ)) * (x ⬝ᵥ ℓ)) := by
  dsimp only
  set x : Fin 2 → ℝ := ![0, 1]
  set v : Fin 2 → ℝ := ![1 / 2, 1]
  have hM : dualBoundM x = 1 := by
    apply le_antisymm
    · refine dualBoundM_le_of_forall zero_le_one fun i hi => ?_
      fin_cases i
      · exact (hi (by simp [x])).elim
      · norm_num [x]
    · simpa [x] using one_div_le_dualBoundM (x := x) (i := 1) (by norm_num [x])
  constructor
  · intro ℓ hℓ
    have h1 : ℓ 1 = 1 := by simpa [dotProduct, Fin.sum_univ_two, x] using hℓ.2
    have h0 : ℓ 0 ≤ 1 := hM ▸ (hℓ.1 0).2
    have hv : v ⬝ᵥ ℓ = (1 / 2) * ℓ 0 + 1 := by
      simp [dotProduct, Fin.sum_univ_two, v, h1]
    have hx : x ⬝ᵥ ℓ = 1 := by rw [dotProduct_comm, hℓ.2]
    linarith
  · refine ⟨![1, 0], fun i => by fin_cases i <;> norm_num, ?_⟩
    norm_num [dotProduct, Fin.sum_univ_two, v, x]

/-! ### Repaired Lemma 2, Abstract Recurrence Rate, and Repaired Theorem 2 -/

/-- Sharp repaired version of Lemma 2 (`lem:recurrence`, `main.tex:1076–1088`) for strictly
positive `x`: with the true smoothness constant $\eta M^2$, the optimality gap satisfies
$\epsilon_{m+2} \le (1 - \mu) \epsilon_{m+1} + \frac{1}{2} \eta \mu^2 M^2 D_\infty^2$
for all `m : ℕ` and `μ ∈ [0, 1]`. -/
public theorem repaired_lemma2_recurrence_sharp {n : ℕ} (hn : 0 < n) {C : Finset (Fin n → ℝ)}
    {relaxC : Set (Fin n → ℝ)} {α : ℝ} {B : (Fin n → ℝ) → (Fin n → ℝ)}
    {x ell₀ : Fin n → ℝ} {η : ℝ}
    (hB : IsRelaxApproxAlg (C : Set (Fin n → ℝ)) relaxC α B)
    (hC_nn : ∀ c ∈ C, ∀ i, 0 ≤ c i)
    (hx_pos : ∀ i, 0 < x i) (hη : 0 < η) (hℓ₀_nn : ∀ i, 0 ≤ ell₀ i)
    (run : Alg1RunGen n B x η ell₀) (m : ℕ) {μ : ℝ} (hμ : μ ∈ Set.Icc (0 : ℝ) 1) :
    run.optGapSucc (m + 1) ≤
      (1 - μ) * run.optGapSucc m +
        (1 / 2) * η * μ ^ 2 * (dualBoundM x) ^ 2 * (combDiam C) ^ 2 := by
  -- Step 1: Build convex-combination test vector `μBar = (1 - μ) λ_{m+1} + μ e_{m+2} ∈ P^{m+2}`.
  let μBar : Fin (m + 2) → ℝ := Fin.snoc (fun j : Fin (m + 1) => (1 - μ) * run.lam m j) μ
  have hμBar_mem : μBar ∈ probSimplex (Fin (m + 2)) := by
    refine ⟨fun j => ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) j
      · simp [μBar, hμ.1]
      · simp only [μBar, Fin.snoc_castSucc]
        exact mul_nonneg (sub_nonneg.mpr hμ.2) ((run.lam_mem m).1 i)
    · rw [Fin.sum_univ_castSucc]
      simp only [μBar, Fin.snoc_castSucc, Fin.snoc_last, ← Finset.mul_sum, (run.lam_mem m).2]
      ring
  have hcomb_bar :
      weightedComb (fun j : Fin (m + 2) => run.c j) μBar =
        run.combSucc m + μ • (run.c (m + 1) - run.combSucc m) := by
    ext i
    rw [weightedComb_apply, Fin.sum_univ_castSucc]
    simp only [μBar, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last,
      Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Alg1RunGen.combSucc_eq,
      weightedComb_apply]
    have hsum :
        ∑ j : Fin (m + 1), (1 - μ) * run.lam m j * run.c j.1 i =
          (1 - μ) * ∑ j : Fin (m + 1), run.lam m j * run.c j.1 i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum]
    ring
  -- Step 2: Apply optimality of `run.lam (m + 1)` and `η M^2`-smoothness of `H⋆`.
  have hopt_le : (regFuncConj x η (run.combSucc (m + 1))).toReal ≤
      (regFuncConj x η (run.combSucc m + μ • (run.c (m + 1) - run.combSucc m))).toReal := by
    have hE := run.lam_opt (m + 1) μBar hμBar_mem
    rw [← Alg1RunGen.combSucc_eq, hcomb_bar,
      regFuncConj_eq_logSumExp hn hx_pos hη, regFuncConj_eq_logSumExp hn hx_pos hη] at hE
    rw [regFuncConj_toReal_eq_logSumExp hn hx_pos hη,
      regFuncConj_toReal_eq_logSumExp hn hx_pos hη]
    exact_mod_cast hE
  have hsmooth := regFuncConj_isSmoothWrt_lInf_Msq hn hx_pos hη
    (run.combSucc m) (Set.mem_univ _)
    (run.combSucc m + μ • (run.c (m + 1) - run.combSucc m)) (Set.mem_univ _)
  have hsub_eq : (run.combSucc m + μ • (run.c (m + 1) - run.combSucc m)) - run.combSucc m =
      μ • (run.c (m + 1) - run.combSucc m) := add_sub_cancel_left _ _
  rw [hsub_eq] at hsmooth
  -- Step 3: Bound `‖c_{m+2} - C^{(m+1)} λ_{m+1}‖_∞ ≤ D_∞` (both vectors lie in `[0, D_∞]^n`).
  have hc_mem : ∀ k : ℕ, run.c k ∈ C := fun k => by
    rw [run.c_eq k]; exact hB.mem_comb (run.ell_nonneg hℓ₀_nn k)
  have hdiff_norm : lInfNorm (run.c (m + 1) - run.combSucc m) ≤ combDiam C := by
    rw [lInfNorm_eq_norm, pi_norm_le_iff_of_nonneg (combDiam_nonneg C)]
    intro i
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    have hc_nn : 0 ≤ run.c (m + 1) i := hC_nn _ (hc_mem (m + 1)) i
    have hc_le : run.c (m + 1) i ≤ combDiam C := apply_le_combDiam (hc_mem (m + 1)) i
    have hcomb_nn : 0 ≤ run.combSucc m i :=
      weightedComb_nonneg (run.lam_mem m) (fun j r => hC_nn _ (hc_mem j.1) r) i
    have hcomb_le : run.combSucc m i ≤ combDiam C :=
      weightedComb_le_combDiam (run.lam_mem m) (fun j => hc_mem j.1) i
    constructor <;> linarith
  have hscaled_norm_sq :
      lInfNorm (μ • (run.c (m + 1) - run.combSucc m)) ^ 2 ≤ μ ^ 2 * (combDiam C) ^ 2 := by
    rw [lInfNorm_eq_norm, norm_smul, Real.norm_of_nonneg hμ.1, mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hdiff_norm 2) (sq_nonneg μ)
  -- Step 4: Connect gradient `dualMaximizer x η (combSucc m) = run.ell (m + 1)` to `optGapSucc m`.
  have hgrad : dualMaximizer x η (run.combSucc m) = run.ell (m + 1) :=
    (run.ell_succ_eq_dualMaximizer hn hx_pos hη m).symm
  rw [hgrad] at hsmooth
  have hH_le_dot : (regFuncConj x η (run.combSucc m)).toReal ≤
      run.combSucc m ⬝ᵥ run.ell (m + 1) := by
    rw [regFuncConj_toReal_eq_logSumExp hn hx_pos hη, ← dualMaximizer_obj_eq hn hx_pos hη, hgrad]
    have hkl : 0 ≤ (1 / η) * klReg x (run.ell (m + 1)) :=
      mul_nonneg (le_of_lt (div_pos one_pos hη))
        (klReg_nonneg hn (fun i => le_of_lt (hx_pos i)) (run.ell_succ_mem m))
    rw [dotProduct_comm]
    linarith
  have hlin_bound :
      (μ • (run.c (m + 1) - run.combSucc m)) ⬝ᵥ run.ell (m + 1) ≤
        -μ * run.optGapSucc m := by
    rw [smul_dotProduct, sub_dotProduct, smul_eq_mul, Alg1RunGen.optGapSucc_eq]
    have hdot_le : run.c (m + 1) ⬝ᵥ run.ell (m + 1) ≤ run.maxOracleDot (m + 1) :=
      run.le_maxOracleDot le_rfl
    nlinarith [hμ.1]
  have hmono : run.maxOracleDot (m + 1) ≤ run.maxOracleDot (m + 2) :=
    run.maxOracleDot_mono (Nat.le_succ (m + 1))
  have hquad_le :
      η * (dualBoundM x) ^ 2 / 2 * lInfNorm (μ • (run.c (m + 1) - run.combSucc m)) ^ 2 ≤
        (1 / 2) * η * μ ^ 2 * (dualBoundM x) ^ 2 * (combDiam C) ^ 2 := by
    have hcoeff : 0 ≤ η * (dualBoundM x) ^ 2 / 2 := by positivity
    have h1 := mul_le_mul_of_nonneg_left hscaled_norm_sq hcoeff
    have heq : η * (dualBoundM x) ^ 2 / 2 * (μ ^ 2 * (combDiam C) ^ 2) =
        (1 / 2) * η * μ ^ 2 * (dualBoundM x) ^ 2 * (combDiam C) ^ 2 := by ring
    linarith
  dsimp only at hsmooth
  rw [Alg1RunGen.optGapSucc_eq] at hlin_bound
  rw [Alg1RunGen.optGapSucc_eq, Alg1RunGen.optGapSucc_eq]
  have h1m : (1 - μ) * ((regFuncConj x η (run.combSucc m)).toReal - run.maxOracleDot (m + 1)) =
      (regFuncConj x η (run.combSucc m)).toReal - run.maxOracleDot (m + 1) +
        -μ * ((regFuncConj x η (run.combSucc m)).toReal - run.maxOracleDot (m + 1)) := by ring
  have hmono' : run.maxOracleDot (m + 1) ≤ run.maxOracleDot (m + 1 + 1) := hmono
  linarith

/-- Repaired version of Lemma 2 (`lem:recurrence`, `main.tex:1076–1088`) with the paper's
constant `2` and the missing `M ^ 2` factor restored:
$\epsilon_{m+2} \le (1 - \mu) \epsilon_{m+1} + 2 \eta \mu^2 M^2 D_\infty^2$. -/
public theorem repaired_lemma2_recurrence {n : ℕ} (hn : 0 < n) {C : Finset (Fin n → ℝ)}
    {relaxC : Set (Fin n → ℝ)} {α : ℝ} {B : (Fin n → ℝ) → (Fin n → ℝ)}
    {x ell₀ : Fin n → ℝ} {η : ℝ}
    (hB : IsRelaxApproxAlg (C : Set (Fin n → ℝ)) relaxC α B)
    (hC_nn : ∀ c ∈ C, ∀ i, 0 ≤ c i)
    (hx_pos : ∀ i, 0 < x i) (hη : 0 < η) (hℓ₀_nn : ∀ i, 0 ≤ ell₀ i)
    (run : Alg1RunGen n B x η ell₀) (m : ℕ) {μ : ℝ} (hμ : μ ∈ Set.Icc (0 : ℝ) 1) :
    run.optGapSucc (m + 1) ≤
      (1 - μ) * run.optGapSucc m +
        2 * η * μ ^ 2 * (dualBoundM x) ^ 2 * (combDiam C) ^ 2 := by
  have h := repaired_lemma2_recurrence_sharp hn hB hC_nn hx_pos hη hℓ₀_nn run m hμ
  have hnn : 0 ≤ η * μ ^ 2 * (dualBoundM x) ^ 2 * (combDiam C) ^ 2 := by positivity
  linarith

/-- Abstract Frank-Wolfe convergence rate from a quadratic step recurrence (valid core of
Theorem 2's proof, `main.tex:1175–1209`, correcting the invalid $k = 0$ base case by starting
induction at $k = 2$, i.e. $m = 1$): if `e (m + 1) ≤ (1 - μ) * e m + A * μ ^ 2` for all `m : ℕ`
and `μ ∈ [0, 1]` with `0 ≤ A`, then `e m ≤ 4 * A / (m + 3)` for all `m ≥ 1`. -/
public theorem recurrence_rate_of_step_bound {e : ℕ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (hrec : ∀ m : ℕ, ∀ μ ∈ Set.Icc (0 : ℝ) 1, e (m + 1) ≤ (1 - μ) * e m + A * μ ^ 2) :
    ∀ m : ℕ, 1 ≤ m → e m ≤ 4 * A / ((m : ℝ) + 3) := by
  intro m hm
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  induction r with
  | zero =>
    have h1 := hrec 0 1 ⟨zero_le_one, le_rfl⟩
    have h4 : 4 * A / ((0 + 1 : ℕ) + 3 : ℝ) = A := by norm_num
    rw [h4]
    linarith
  | succ r ih =>
    set k : ℕ := r + 1
    have hk_pos : (0 : ℝ) < (k : ℝ) + 3 := by positivity
    let μ : ℝ := 2 / ((k : ℝ) + 3)
    have hμ0 : 0 ≤ μ := by positivity
    have hμ1 : μ ≤ 1 := by
      dsimp [μ]
      rw [div_le_one hk_pos]
      have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have hstep := hrec k μ ⟨hμ0, hμ1⟩
    have h1m : 0 ≤ 1 - μ := sub_nonneg.mpr hμ1
    have hmul := mul_le_mul_of_nonneg_left ih h1m
    have hbound : (1 - μ) * (4 * A / ((k : ℝ) + 3)) + A * μ ^ 2 ≤
        4 * A / (((r + 1 + 1 : ℕ) : ℝ) + 3) := by
      have hk3 : ((k : ℝ) + 3) ≠ 0 := ne_of_gt hk_pos
      have hk4 : (0 : ℝ) < (k : ℝ) + 4 := by positivity
      have hcast : (((r + 1 + 1 : ℕ) : ℝ) + 3) = (k : ℝ) + 4 := by
        simp only [k]; push_cast; ring
      rw [hcast]
      have hsimp : (1 - μ) * (4 * A / ((k : ℝ) + 3)) + A * μ ^ 2 =
          4 * A * ((k : ℝ) + 2) / ((k : ℝ) + 3) ^ 2 := by
        dsimp [μ]
        field_simp [hk3]
        ring
      rw [hsimp, div_le_div_iff₀ (sq_pos_of_pos hk_pos) hk4]
      nlinarith
    have hsucc : r + 1 + 1 = k + 1 := rfl
    rw [hsucc]
    linarith

/-- Repaired convergence theorem for Algorithm 1 (positive `x`): for `2 ≤ n`, `∀ i, 0 < x i`,
`0 < ε`, and `η = 2 * Real.log n / ε`, Algorithm 1 achieves `optGapSucc m ≤ ε / 2` (and hence,
when `ell₀ ⬝ᵥ x ≤ 1`, an `(α + ε)`-metarounding distribution via Lemma 1) within
$K = O(M^2 D_\infty^2 \ln(n) / \epsilon^2)$ iterations — specifically for every `m ≥ 1` with
`32 * (dualBoundM x) ^ 2 * (combDiam C) ^ 2 * Real.log n / ε ^ 2 ≤ m + 1`. -/
public theorem repaired_theorem2_convergence {n : ℕ} (hn : 2 ≤ n) {C : Finset (Fin n → ℝ)}
    {relaxC : Set (Fin n → ℝ)} {α : ℝ} {B : (Fin n → ℝ) → (Fin n → ℝ)}
    {x ell₀ : Fin n → ℝ} {ε : ℝ}
    (hB : IsRelaxApproxAlg (C : Set (Fin n → ℝ)) relaxC α B)
    (hC_nn : ∀ c ∈ C, ∀ i, 0 ≤ c i)
    (hx_pos : ∀ i, 0 < x i) (hε : 0 < ε) (hℓ₀_nn : ∀ i, 0 ≤ ell₀ i)
    (run : Alg1RunGen n B x (2 * Real.log n / ε) ell₀)
    {m : ℕ} (hm : 1 ≤ m)
    (hK : 32 * (dualBoundM x) ^ 2 * (combDiam C) ^ 2 * Real.log n / ε ^ 2 ≤ (m : ℝ) + 1) :
    run.optGapSucc m ≤ ε / 2 := by
  have hn0 : 0 < n := by omega
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  let η : ℝ := 2 * Real.log n / ε
  have hη : 0 < η := div_pos (mul_pos two_pos hlog_pos) hε
  let A : ℝ := 2 * η * (dualBoundM x) ^ 2 * (combDiam C) ^ 2
  have hA : 0 ≤ A := by positivity
  have hrec : ∀ k : ℕ, ∀ μ ∈ Set.Icc (0 : ℝ) 1,
      run.optGapSucc (k + 1) ≤ (1 - μ) * run.optGapSucc k + A * μ ^ 2 := by
    intro k μ hμ
    have h := repaired_lemma2_recurrence hn0 hB hC_nn hx_pos hη hℓ₀_nn run k hμ
    have heq : 2 * η * μ ^ 2 * (dualBoundM x) ^ 2 * (combDiam C) ^ 2 = A * μ ^ 2 := by
      dsimp [A]; ring
    linarith
  have hrate := recurrence_rate_of_step_bound hA hrec m hm
  have hm3 : (0 : ℝ) < (m : ℝ) + 3 := by positivity
  have h4A : 4 * A = 16 * (dualBoundM x) ^ 2 * (combDiam C) ^ 2 * Real.log n / ε := by
    dsimp [A, η]; ring
  have hle : 4 * A / ((m : ℝ) + 3) ≤ ε / 2 := by
    rw [div_le_iff₀ hm3, h4A]
    have hε0 : ε ≠ 0 := ne_of_gt hε
    have hmul := mul_le_mul_of_nonneg_right hK (le_of_lt (div_pos (sq_pos_of_pos hε) two_pos))
    have hlhs : 32 * (dualBoundM x) ^ 2 * (combDiam C) ^ 2 * Real.log n / ε ^ 2 * (ε ^ 2 / 2) =
        16 * (dualBoundM x) ^ 2 * (combDiam C) ^ 2 * Real.log n := by
      field_simp [hε0]
      ring
    have hdiv : 16 * (dualBoundM x) ^ 2 * (combDiam C) ^ 2 * Real.log n / ε ≤
        (ε / 2) * ((m : ℝ) + 1) := by
      rw [div_le_iff₀ hε]
      have : (ε / 2) * ((m : ℝ) + 1) * ε = ((m : ℝ) + 1) * (ε ^ 2 / 2) := by ring
      linarith
    have hstep : (ε / 2) * ((m : ℝ) + 1) ≤ (ε / 2) * ((m : ℝ) + 3) := by nlinarith
    linarith
  exact le_trans hrate hle

/-- Special case $x_i \ge 1$ for all $i \in [n]$ (so $M = \mathrm{dualBoundM}\, x \le 1$,
including the ERLPBoost case $x = \mathbf{1}$ noted at `main.tex:755`): both the paper's original
unweighted recurrence (Lemma 2) and its $O(D_\infty^2 \ln(n) / \epsilon^2)$ iteration bound
(Theorem 2) hold unconditionally. -/
public theorem convergence_rate_of_ge_one {n : ℕ} (hn : 2 ≤ n) {C : Finset (Fin n → ℝ)}
    {relaxC : Set (Fin n → ℝ)} {α : ℝ} {B : (Fin n → ℝ) → (Fin n → ℝ)}
    {x ell₀ : Fin n → ℝ} {ε : ℝ}
    (hB : IsRelaxApproxAlg (C : Set (Fin n → ℝ)) relaxC α B)
    (hC_nn : ∀ c ∈ C, ∀ i, 0 ≤ c i)
    (hx_ge : ∀ i, 1 ≤ x i) (hε : 0 < ε) (hℓ₀_nn : ∀ i, 0 ≤ ell₀ i)
    (run : Alg1RunGen n B x (2 * Real.log n / ε) ell₀) :
    (∀ m : ℕ, ∀ μ ∈ Set.Icc (0 : ℝ) 1,
      run.optGapSucc (m + 1) ≤
        (1 - μ) * run.optGapSucc m +
          2 * (2 * Real.log n / ε) * μ ^ 2 * (combDiam C) ^ 2) ∧
    (∀ m : ℕ, 1 ≤ m →
      32 * (combDiam C) ^ 2 * Real.log n / ε ^ 2 ≤ (m : ℝ) + 1 →
      run.optGapSucc m ≤ ε / 2) := by
  have hn0 : 0 < n := by omega
  have hx_pos : ∀ i, 0 < x i := fun i => lt_of_lt_of_le zero_lt_one (hx_ge i)
  have hlog_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hη : 0 < 2 * Real.log n / ε := div_pos (mul_pos two_pos hlog_pos) hε
  have hM_le : dualBoundM x ≤ 1 := by
    refine dualBoundM_le_of_forall zero_le_one fun i _ => ?_
    exact (div_le_one (hx_pos i)).mpr (hx_ge i)
  have hM_sq : (dualBoundM x) ^ 2 ≤ 1 := by
    have hM_nn := dualBoundM_nonneg fun i => le_of_lt (hx_pos i)
    nlinarith
  constructor
  · intro m μ hμ
    have h := repaired_lemma2_recurrence hn0 hB hC_nn hx_pos hη hℓ₀_nn run m hμ
    have hnn : 0 ≤ 2 * (2 * Real.log n / ε) * μ ^ 2 * (combDiam C) ^ 2 := by positivity
    have hle : 2 * (2 * Real.log n / ε) * μ ^ 2 * (dualBoundM x) ^ 2 * (combDiam C) ^ 2 ≤
        2 * (2 * Real.log n / ε) * μ ^ 2 * (combDiam C) ^ 2 := by
      have : 2 * (2 * Real.log n / ε) * μ ^ 2 * (dualBoundM x) ^ 2 * (combDiam C) ^ 2 =
          (2 * (2 * Real.log n / ε) * μ ^ 2 * (combDiam C) ^ 2) * (dualBoundM x) ^ 2 := by ring
      rw [this]
      nlinarith
    linarith
  · intro m hm hK
    have hK' : 32 * (dualBoundM x) ^ 2 * (combDiam C) ^ 2 * Real.log n / ε ^ 2 ≤ (m : ℝ) + 1 := by
      have hnn : 0 ≤ 32 * (combDiam C) ^ 2 * Real.log n / ε ^ 2 := by positivity
      have heq : 32 * (dualBoundM x) ^ 2 * (combDiam C) ^ 2 * Real.log n / ε ^ 2 =
          (dualBoundM x) ^ 2 * (32 * (combDiam C) ^ 2 * Real.log n / ε ^ 2) := by ring
      rw [heq]
      nlinarith
    exact repaired_theorem2_convergence hn hB hC_nn hx_pos hε hℓ₀_nn run hm hK'

end Papers.arxiv_2310_12629
