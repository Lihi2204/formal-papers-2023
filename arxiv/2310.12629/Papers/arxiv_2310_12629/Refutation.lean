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

public import Papers.arxiv_2310_12629.Algorithm
public import Papers.arxiv_2310_12629.DualBound

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Refutations of Lemma 2 and Theorem 2, and Non-Vacuity Witnesses (`arXiv:2310.12629`)

Formalizes unconditional `0-sorry` disproofs (under standard Lean axioms) of Lemma 2
(`lem:recurrence`, `main.tex:1076–1088`) and Theorem 2 (`thm:convergence-rate`,
`main.tex:1167–1173`) of Mitsuboshi, Hatano, and Takimoto (`arXiv:2310.12629`), together with
standing-hypothesis non-vacuity witnesses.

## Main constructions

- `ceBasis`, `ceTail`, `ceCombSet`, `ceRelaxSet`, `ceX`, `ceOracle`, `ceNormalizedInit`:
  for each $r \ge 2$ and $n = 2r + 1$, a binary combinatorial class
  $\mathcal{C}_r = \{e_1, \dots, e_r, \sum_{i=r+1}^{2r+1} e_i\} \subseteq \{0, 1\}^n$ with
  $D_\infty = 1$, exact relaxation $\mathrm{relax}(\mathcal{C}_r) = \mathrm{conv}(\mathcal{C}_r)$,
  exact $\alpha = 1$ oracle $\mathcal{B}_r$, and strictly positive interior point
  $x_r = (\frac{1}{2r}, \dots, \frac{1}{2r}, \frac{1}{2}, \dots, \frac{1}{2}) \in
  \mathrm{conv}(\mathcal{C}_r) \cap (0, 1)^n$.

## Main results

- `ce_trajectory_invariant`, `ce_optGapSucc_gt`: for every relax-based $1$-approximation oracle
  on $(\mathcal{C}_r, \mathrm{conv}(\mathcal{C}_r))$ and both the literal initialization
  $\ell_0 = \frac{1}{n}\mathbf{1}$ and normalized initialization $\ell_{0,i} = \frac{1}{n x_i}
  \in \mathcal{L}$, Algorithm 1 visits distinct basis vectors $e_{j_1}, \dots, e_{j_r}$ on its
  first $r$ steps and satisfies $\epsilon_k > \frac{2r}{k} - \frac{\epsilon}{2} - 1 >
  \frac{\epsilon}{2}$ for all $1 \le k \le r - 1$ whenever $0 < \epsilon \le 1$.
- `refute_lemma2_recurrence`, `refute_lemma2_recurrence_fw_step`,
  `refute_lemma2_recurrence_normalized_init`: public disproofs of Lemma 2 (`lem:recurrence`,
  `main.tex:1076–1088`) at $k = 1$ (for $\mu_1 = 1$, for the Frank-Wolfe step $\mu_1 = 2/3$, and
  for normalized initialization $\ell_0 \in \mathcal{L}$).
- `refute_theorem2_convergence_rate`, `refute_theorem2_convergence_rate_normalized_init`:
  public disproofs of Theorem 2 (`thm:convergence-rate`, `main.tex:1167–1173`), showing that for
  every constant $C \in \mathbb{R}$, Algorithm 1 fails to terminate within
  $C \cdot \frac{D_\infty^2}{\epsilon^2} \ln n$ iterations.
- `nonvacuity_metarounding_instance`, `nonvacuity_ge_one_instance`: concrete non-degenerate
  intended-domain joint-hypothesis witnesses.
-/

public section

namespace Papers.arxiv_2310_12629

open scoped Matrix

/-! ### Parametric Counterexample Family (`n = 2r + 1`, `C ⊂ {0, 1}^n`, `D_∞ = 1`, `α = 1`) -/

/-- Basis vector $e_j \in \{0, 1\}^{2r+1}$ for $j < r$. -/
public def ceBasis (r : ℕ) (j : Fin r) : Fin (2 * r + 1) → ℝ :=
  fun i => if i.1 = j.1 then 1 else 0

/-- Tail vector $(0, \dots, 0, 1, \dots, 1) \in \{0, 1\}^{2r+1}$ supported on coordinates
$r, r + 1, \dots, 2r$ (of cardinality $r + 1$). -/
public def ceTail (r : ℕ) : Fin (2 * r + 1) → ℝ :=
  fun i => if r ≤ i.1 then 1 else 0

/-- Binary combinatorial class $\mathcal{C}_r = \{e_0, \dots, e_{r-1}, c_{\text{tail}}\}
\subseteq \{0, 1\}^{2r+1}$. -/
public noncomputable def ceCombSet (r : ℕ) : Finset (Fin (2 * r + 1) → ℝ) := by
  classical exact insert (ceTail r) (Finset.univ.image (ceBasis r))

/-- Exact convex-hull relaxation $\mathrm{relax}(\mathcal{C}_r) = \mathrm{conv}(\mathcal{C}_r)$. -/
@[expose]
public noncomputable def ceRelaxSet (r : ℕ) : Set (Fin (2 * r + 1) → ℝ) :=
  convexHull ℝ (ceCombSet r : Set (Fin (2 * r + 1) → ℝ))

/-- Input vector $x_r = \frac{1}{2r} \sum_{j=0}^{r-1} e_j + \frac{1}{2} c_{\text{tail}}
\in \mathrm{conv}(\mathcal{C}_r) \cap (0, 1)^{2r+1}$. -/
public noncomputable def ceX (r : ℕ) : Fin (2 * r + 1) → ℝ :=
  fun i => if i.1 < r then 1 / (2 * (r : ℝ)) else 1 / 2

/-- Normalized initial dual vector $\ell_{0,i} = \frac{1}{(2r+1) x_{r,i}} \in \mathcal{L}$. -/
public noncomputable def ceNormalizedInit (r : ℕ) : Fin (2 * r + 1) → ℝ :=
  fun i => 1 / (((2 * r + 1 : ℕ) : ℝ) * ceX r i)

/-- Exact linear minimization oracle $\mathcal{B}_r(\ell) \in \arg\min_{c \in \mathcal{C}_r}
c \cdot \ell$. -/
public noncomputable def ceOracle (r : ℕ) (ℓ : Fin (2 * r + 1) → ℝ) : Fin (2 * r + 1) → ℝ := by
  classical
  have hne : (ceCombSet r).Nonempty := Finset.insert_nonempty _ _
  exact (Finset.exists_min_image (ceCombSet r) (fun c => c ⬝ᵥ ℓ) hne).choose

/-- `ceCombSet r` is nonempty. -/
public theorem ceCombSet_nonempty (r : ℕ) : (ceCombSet r).Nonempty := by
  classical
  exact Finset.insert_nonempty _ _

/-- `ceTail r` belongs to `ceCombSet r`. -/
public theorem ceTail_mem_ceCombSet (r : ℕ) : ceTail r ∈ ceCombSet r := by
  classical
  exact Finset.mem_insert_self _ _

/-- Every `ceBasis r j` belongs to `ceCombSet r`. -/
public theorem ceBasis_mem_ceCombSet (r : ℕ) (j : Fin r) : ceBasis r j ∈ ceCombSet r := by
  classical
  exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))

/-- Every vector in `ceCombSet r` is binary (`{0, 1}`-valued). -/
public theorem ceCombSet_subset_zero_one (r : ℕ) :
    ∀ c ∈ ceCombSet r, ∀ i, c i = 0 ∨ c i = 1 := by
  classical
  intro c hc i
  rw [ceCombSet, Finset.mem_insert, Finset.mem_image] at hc
  rcases hc with rfl | ⟨j, _, rfl⟩
  · dsimp [ceTail]; split_ifs <;> simp
  · dsimp [ceBasis]; split_ifs <;> simp

/-- `ceBasis r` is injective. -/
public theorem ceBasis_injective (r : ℕ) : Function.Injective (ceBasis r) := by
  intro j₁ j₂ h
  have hval := congr_fun h ⟨j₁.1, by omega⟩
  simp only [ceBasis, ↓reduceIte] at hval
  by_contra hne
  have hne' : j₁.1 ≠ j₂.1 := fun heq => hne (Fin.ext heq)
  simp [hne'] at hval

/-- `ceTail r` is distinct from every `ceBasis r j`. -/
public theorem ceTail_ne_ceBasis (r : ℕ) (j : Fin r) : ceTail r ≠ ceBasis r j := by
  intro h
  have hval := congr_fun h ⟨r, by omega⟩
  have hne : r ≠ j.1 := ne_of_gt j.2
  simp [ceTail, ceBasis, hne] at hval

/-- The $\ell_\infty$-diameter of `ceCombSet r` is `1`. -/
public theorem ceCombSet_combDiam (r : ℕ) : combDiam (ceCombSet r) = 1 := by
  apply le_antisymm
  · rw [combDiam_le_iff (ceCombSet_nonempty r)]
    intro c hc
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rcases ceCombSet_subset_zero_one r c hc i with h0 | h1
    · simp [h0]
    · simp [h1]
  · have hmem := ceTail_mem_ceCombSet r
    have hnorm : (1 : ℝ) ≤ ‖ceTail r‖ := by
      have h := norm_le_pi_norm (ceTail r) ⟨r, by omega⟩
      simpa [ceTail] using h
    exact le_trans hnorm (norm_le_combDiam hmem)

/-- `ceX r` has all entries strictly in `(0, 1)` when `1 ≤ r`. -/
public theorem ceX_pos_and_lt_one {r : ℕ} (hr : 1 ≤ r) (i : Fin (2 * r + 1)) :
    0 < ceX r i ∧ ceX r i < 1 := by
  dsimp [ceX]
  split_ifs
  · have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
    have hr_ge : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one (by positivity)]
    linarith
  · norm_num

/-- `ceX r` belongs to `ceRelaxSet r = convexHull ℝ (ceCombSet r)` when `1 ≤ r`. -/
public theorem ceX_mem_ceRelaxSet {r : ℕ} (hr : 1 ≤ r) : ceX r ∈ ceRelaxSet r := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  let wt : Option (Fin r) → ℝ := fun o => Option.elim o (1 / 2) (fun _ => 1 / (2 * (r : ℝ)))
  let pt : Option (Fin r) → (Fin (2 * r + 1) → ℝ) := fun o => Option.elim o (ceTail r) (ceBasis r)
  have hwt_nn : ∀ o ∈ (Finset.univ : Finset (Option (Fin r))), 0 ≤ wt o := by
    rintro (_ | j) _
    · dsimp [wt]; norm_num
    · dsimp [wt]; positivity
  have hwt_sum : ∑ o : Option (Fin r), wt o = 1 := by
    rw [Fintype.sum_option]
    simp only [wt, Option.elim_none, Option.elim_some, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hr0 : (r : ℝ) ≠ 0 := ne_of_gt hr_pos
    field_simp [hr0]
    ring
  have hpt_mem : ∀ o ∈ (Finset.univ : Finset (Option (Fin r))),
      pt o ∈ (ceCombSet r : Set (Fin (2 * r + 1) → ℝ)) := by
    rintro (_ | j) _
    · exact ceTail_mem_ceCombSet r
    · exact ceBasis_mem_ceCombSet r j
  have hcomb : ceX r = ∑ o : Option (Fin r), wt o • pt o := by
    ext i
    rw [Fintype.sum_option, Pi.add_apply, Finset.sum_apply]
    simp only [wt, pt, Option.elim_none, Option.elim_some, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i.1 < r
    · have htail : ceTail r i = 0 := by
        simp only [ceTail, not_le.mpr hi, ↓reduceIte]
      have hbasis : (∑ j : Fin r, 1 / (2 * (r : ℝ)) * ceBasis r j i) = 1 / (2 * (r : ℝ)) := by
        rw [Finset.sum_eq_single ⟨i.1, hi⟩]
        · simp [ceBasis]
        · intro j _ hne
          have hne' : i.1 ≠ j.1 := fun h => hne (Fin.ext h.symm)
          simp [ceBasis, hne']
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [htail, hbasis]
      simp [ceX, hi]
    · have hge : r ≤ i.1 := not_lt.mp hi
      have htail : ceTail r i = 1 := by simp only [ceTail, hge, ↓reduceIte]
      have hbasis : (∑ j : Fin r, 1 / (2 * (r : ℝ)) * ceBasis r j i) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne : i.1 ≠ j.1 := ne_of_gt (lt_of_lt_of_le j.2 hge)
        simp [ceBasis, hne]
      rw [htail, hbasis]
      simp [ceX, hi]
  rw [hcomb]
  exact (convex_convexHull ℝ _).sum_mem hwt_nn hwt_sum
    (fun o ho => subset_convexHull ℝ _ (hpt_mem o ho))

/-- `ceOracle r` is a relax-based `1`-approximation algorithm for `(ceCombSet r, ceRelaxSet r)`. -/
public theorem ceOracle_isRelaxApprox (r : ℕ) :
    IsRelaxApproxAlg (ceCombSet r : Set (Fin (2 * r + 1) → ℝ)) (ceRelaxSet r) 1 (ceOracle r) := by
  classical
  refine ⟨convex_convexHull ℝ _, subset_convexHull ℝ _, fun ℓ _ => ?_⟩
  have hne : (ceCombSet r).Nonempty := ceCombSet_nonempty r
  have hspec := (Finset.exists_min_image (ceCombSet r) (fun c => c ⬝ᵥ ℓ) hne).choose_spec
  refine ⟨hspec.1, fun p hp => ?_⟩
  rw [one_mul]
  have hsub : (ceCombSet r : Set (Fin (2 * r + 1) → ℝ)) ⊆
      {q : Fin (2 * r + 1) → ℝ | ceOracle r ℓ ⬝ᵥ ℓ ≤ q ⬝ᵥ ℓ} :=
    fun q hq => hspec.2 q hq
  have hconv : Convex ℝ {q : Fin (2 * r + 1) → ℝ | ceOracle r ℓ ⬝ᵥ ℓ ≤ q ⬝ᵥ ℓ} := by
    intro q₁ hq₁ q₂ hq₂ a b ha hb hab
    change ceOracle r ℓ ⬝ᵥ ℓ ≤ (a • q₁ + b • q₂) ⬝ᵥ ℓ
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left hq₁ ha
    have h2 := mul_le_mul_of_nonneg_left hq₂ hb
    have hsum : a * (ceOracle r ℓ ⬝ᵥ ℓ) + b * (ceOracle r ℓ ⬝ᵥ ℓ) = ceOracle r ℓ ⬝ᵥ ℓ := by
      rw [← add_mul, hab, one_mul]
    linarith
  exact convexHull_min hsub hconv hp

/-- `ceNormalizedInit r` belongs to `lossSet (ceX r)` when `1 ≤ r`. -/
public theorem ceNormalizedInit_mem_lossSet {r : ℕ} (hr : 1 ≤ r) :
    ceNormalizedInit r ∈ lossSet (ceX r) := by
  have hx_pos : ∀ i, 0 < ceX r i := fun i => (ceX_pos_and_lt_one hr i).1
  have hp : (fun _ : Fin (2 * r + 1) => (1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ)) ∈
      probSimplex (Fin (2 * r + 1)) := by
    refine ⟨fun _ => by positivity, ?_⟩
    have hn0 : ((2 * r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn0]
  have hmem := div_mem_lossSet_of_mem_probSimplex hx_pos hp
  have heq : ceNormalizedInit r =
      fun i => ((1 : ℝ) / ((2 * r + 1 : ℕ) : ℝ)) / ceX r i := by
    ext i
    simp only [ceNormalizedInit]
    ring
  rw [heq]
  exact hmem

/-! ### Exact Dot-Product Evaluations and Trajectory Invariant -/

private lemma ceBasis_dotProduct {r : ℕ} (j : Fin r) (ℓ : Fin (2 * r + 1) → ℝ) :
    ceBasis r j ⬝ᵥ ℓ = ℓ ⟨j.1, by omega⟩ := by
  simp only [dotProduct, ceBasis, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single ⟨j.1, by omega⟩]
  · simp
  · intro i _ hne
    have hne' : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
    simp [hne']
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma ceTail_dotProduct {r : ℕ} (ℓ : Fin (2 * r + 1) → ℝ) :
    ceTail r ⬝ᵥ ℓ = ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 1) => r ≤ i.1), ℓ i := by
  simp only [dotProduct, ceTail, ite_mul, one_mul, zero_mul, Finset.sum_filter]

/-- Strict Jensen inequality for `Real.exp` on `probSimplex (Fin (m + 1))`:
`∑ j, exp (a * μ j) ≥ (m + 1) * exp (a / (m + 1))`, with equality iff `μ` is uniform. -/
private lemma sum_exp_mul_ge_uniform {m : ℕ} {a : ℝ} (ha : 0 < a) {μ : Fin (m + 1) → ℝ}
    (hμ : μ ∈ probSimplex (Fin (m + 1))) :
    ((m + 1 : ℕ) : ℝ) * Real.exp (a / ((m + 1 : ℕ) : ℝ)) ≤
      ∑ j : Fin (m + 1), Real.exp (a * μ j) ∧
    (∑ j : Fin (m + 1), Real.exp (a * μ j) =
        ((m + 1 : ℕ) : ℝ) * Real.exp (a / ((m + 1 : ℕ) : ℝ)) →
      ∀ j : Fin (m + 1), μ j = 1 / ((m + 1 : ℕ) : ℝ)) := by
  set c : ℝ := 1 / ((m + 1 : ℕ) : ℝ)
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hterm : ∀ j : Fin (m + 1),
      Real.exp (a * c) * (1 + a * (μ j - c)) ≤ Real.exp (a * μ j) := fun j => by
    have h1 := Real.add_one_le_exp (a * (μ j - c))
    have hmul := mul_le_mul_of_nonneg_left h1 (le_of_lt (Real.exp_pos (a * c)))
    rw [← Real.exp_add] at hmul
    have harg : a * c + a * (μ j - c) = a * μ j := by ring
    rw [harg] at hmul
    linarith
  have hsum_t : ∑ j : Fin (m + 1), (1 + a * (μ j - c)) = ((m + 1 : ℕ) : ℝ) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_sub_distrib, hμ.2, c]
    have hm0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hm_pos
    field_simp [hm0]
    ring
  have hge : ((m + 1 : ℕ) : ℝ) * Real.exp (a / ((m + 1 : ℕ) : ℝ)) ≤
      ∑ j : Fin (m + 1), Real.exp (a * μ j) := by
    have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hterm j
    rw [← Finset.mul_sum, hsum_t, mul_comm] at h1
    have hac : a * c = a / ((m + 1 : ℕ) : ℝ) := by simp [c]; ring
    rwa [hac] at h1
  refine ⟨hge, fun heq j => ?_⟩
  by_contra hne
  have hdiff_ne : a * (μ j - c) ≠ 0 := mul_ne_zero (ne_of_gt ha) (sub_ne_zero.mpr hne)
  have hstrict : Real.exp (a * c) * (1 + a * (μ j - c)) < Real.exp (a * μ j) := by
    have h1 := Real.add_one_lt_exp hdiff_ne
    have hmul := mul_lt_mul_of_pos_left h1 (Real.exp_pos (a * c))
    rw [← Real.exp_add] at hmul
    have harg : a * c + a * (μ j - c) = a * μ j := by ring
    rw [harg] at hmul
    linarith
  have hsum_lt :
      ∑ k : Fin (m + 1), Real.exp (a * c) * (1 + a * (μ k - c)) <
        ∑ k : Fin (m + 1), Real.exp (a * μ k) :=
    Finset.sum_lt_sum (fun k _ => hterm k) ⟨j, Finset.mem_univ j, hstrict⟩
  rw [← Finset.mul_sum, hsum_t, mul_comm] at hsum_lt
  have hac : a * c = a / ((m + 1 : ℕ) : ℝ) := by simp [c]; ring
  rw [hac] at hsum_lt
  linarith

/-- Core trajectory invariant for the counterexample family: for EVERY `r ≥ 2`, EVERY relax-based
`1`-approximation oracle `B` on `(ceCombSet r, ceRelaxSet r)`, EVERY `η > 0`, EVERY nonnegative
initial dual vector `ell₀` with `∀ j, ceBasis r j ⬝ᵥ ell₀ < ceTail r ⬝ᵥ ell₀`, and EVERY
execution `run : Alg1RunGen (2 * r + 1) B (ceX r) η ell₀`, for every `m < r`:
1. `run.c 0, ..., run.c m` are `m + 1` distinct basis vectors `ceBasis r (idx j)`;
2. `run.lam m` is the uniform distribution `fun _ => 1 / (m + 1)`;
3. `H⋆(run.combSucc m)` equals the closed-form value
   `(1 / η) * Real.log (((m + 1) * Real.exp (2 * r * η / (m + 1)) + (2 * r - m)) / (2 * r + 1))`. -/
public theorem ce_trajectory_invariant {r : ℕ} (hr : 2 ≤ r)
    {B : (Fin (2 * r + 1) → ℝ) → (Fin (2 * r + 1) → ℝ)}
    (hB : IsRelaxApproxAlg (ceCombSet r : Set (Fin (2 * r + 1) → ℝ)) (ceRelaxSet r) 1 B)
    {η : ℝ} (hη : 0 < η) {ell₀ : Fin (2 * r + 1) → ℝ}
    (hℓ₀_nn : ∀ i, 0 ≤ ell₀ i)
    (hℓ₀_strict : ∀ j : Fin r, ceBasis r j ⬝ᵥ ell₀ < ceTail r ⬝ᵥ ell₀)
    (run : Alg1RunGen (2 * r + 1) B (ceX r) η ell₀) :
    ∀ m : ℕ, m < r →
      ∃ idx : Fin (m + 1) → Fin r,
        Function.Injective idx ∧
        (∀ j : Fin (m + 1), run.c j.1 = ceBasis r (idx j)) ∧
        (∀ j : Fin (m + 1), run.lam m j = 1 / ((m + 1 : ℕ) : ℝ)) ∧
        (regFuncConj (ceX r) η (run.combSucc m)).toReal =
          (1 / η) * Real.log
            ((((m + 1 : ℕ) : ℝ) * Real.exp (2 * (r : ℝ) * η / ((m + 1 : ℕ) : ℝ)) +
              ((2 * r - m : ℕ) : ℝ)) / ((2 * r + 1 : ℕ) : ℝ)) := by
  classical
  have hn0 : 0 < 2 * r + 1 := by omega
  have hr1 : 1 ≤ r := by omega
  have hx_pos : ∀ i, 0 < ceX r i := fun i => (ceX_pos_and_lt_one hr1 i).1
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Helper: given an injective `idx : Fin (m + 1) → Fin r` describing `run.c 0..m`, deduce that
  -- `run.lam m` is uniform and compute `regFuncConj` explicitly.
  have hstep_lam : ∀ (m : ℕ) (_hm : m < r) (idx : Fin (m + 1) → Fin r),
      Function.Injective idx →
      (∀ j : Fin (m + 1), run.c j.1 = ceBasis r (idx j)) →
      (∀ j : Fin (m + 1), run.lam m j = 1 / ((m + 1 : ℕ) : ℝ)) ∧
      (regFuncConj (ceX r) η (run.combSucc m)).toReal =
        (1 / η) * Real.log
          ((((m + 1 : ℕ) : ℝ) * Real.exp (2 * (r : ℝ) * η / ((m + 1 : ℕ) : ℝ)) +
            ((2 * r - m : ℕ) : ℝ)) / ((2 * r + 1 : ℕ) : ℝ)) := by
    intro m hm idx hinj hc_idx
    -- For ANY `μ : Fin (m + 1) → ℝ`, compute `∑ i, exp (η * (weightedComb c μ i / ceX r i))`.
    let S : Finset (Fin (2 * r + 1)) :=
      Finset.univ.image (fun j : Fin (m + 1) => (⟨(idx j).1, by omega⟩ : Fin (2 * r + 1)))
    have hmap_inj : Function.Injective
        (fun j : Fin (m + 1) => (⟨(idx j).1, by omega⟩ : Fin (2 * r + 1))) := by
      intro j₁ j₂ heq
      apply hinj
      exact Fin.ext (by simpa using congr_arg Fin.val heq)
    have hS_card : S.card = m + 1 := by
      rw [Finset.card_image_of_injective _ hmap_inj, Finset.card_univ, Fintype.card_fin]
    have hcompl_card : Sᶜ.card = 2 * r - m := by
      have htot := Finset.card_add_card_compl S
      rw [Fintype.card_fin, hS_card] at htot
      omega
    have hcomb_eval : ∀ (μ : Fin (m + 1) → ℝ) (i : Fin (2 * r + 1)),
        weightedComb (fun j : Fin (m + 1) => run.c j.1) μ i =
          ∑ j : Fin (m + 1), if i.1 = (idx j).1 then μ j else 0 := by
      intro μ i
      rw [weightedComb_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hc_idx j]
      simp [ceBasis]
    have hsum_exp_eq : ∀ μ : Fin (m + 1) → ℝ,
        ∑ i : Fin (2 * r + 1),
            Real.exp (η * (weightedComb (fun j : Fin (m + 1) => run.c j.1) μ i / ceX r i)) =
          (∑ j : Fin (m + 1), Real.exp (2 * (r : ℝ) * η * μ j)) + ((2 * r - m : ℕ) : ℝ) := by
      intro μ
      rw [← Finset.sum_add_sum_compl S]
      congr 1
      · rw [Finset.sum_image (fun a _ b _ h => hmap_inj h)]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hval : weightedComb (fun k : Fin (m + 1) => run.c k.1) μ ⟨(idx j).1, by omega⟩ =
            μ j := by
          rw [hcomb_eval]
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hne
            have hne' : (idx j).1 ≠ (idx k).1 := fun h => hne (hinj (Fin.ext h)).symm
            simp [hne']
          · intro h; exact (h (Finset.mem_univ j)).elim
        have hx_val : ceX r ⟨(idx j).1, by omega⟩ = 1 / (2 * (r : ℝ)) := by
          simp [ceX, (idx j).2]
        rw [hval, hx_val]
        congr 1
        have hr0 : (r : ℝ) ≠ 0 := ne_of_gt hr_pos
        field_simp [hr0]
      · have hzero : ∀ i ∈ Sᶜ,
            Real.exp (η * (weightedComb (fun j : Fin (m + 1) => run.c j.1) μ i / ceX r i)) =
              1 := by
          intro i hi
          rw [Finset.mem_compl] at hi
          have h0 : weightedComb (fun j : Fin (m + 1) => run.c j.1) μ i = 0 := by
            rw [hcomb_eval]
            refine Finset.sum_eq_zero fun j _ => ?_
            have hne : i.1 ≠ (idx j).1 := by
              intro heq
              apply hi
              refine Finset.mem_image.mpr ⟨j, Finset.mem_univ j, Fin.ext heq.symm⟩
            simp [hne]
          rw [h0, zero_div, mul_zero, Real.exp_zero]
        rw [Finset.sum_congr rfl hzero, Finset.sum_const, hcompl_card, nsmul_eq_mul, mul_one]
    -- Compare `run.lam m` with the uniform distribution `u`.
    let u : Fin (m + 1) → ℝ := fun _ => 1 / ((m + 1 : ℕ) : ℝ)
    have hu_mem : u ∈ probSimplex (Fin (m + 1)) := by
      refine ⟨fun _ => by positivity, ?_⟩
      have hm0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      simp only [u, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hm0]
    have hopt := run.lam_opt m u hu_mem
    rw [regFuncConj_eq_logSumExp hn0 hx_pos hη, regFuncConj_eq_logSumExp hn0 hx_pos hη,
      logSumExpWeighted_eq, logSumExpWeighted_eq] at hopt
    have hopt_r :
        (1 / η) * Real.log
            ((∑ i : Fin (2 * r + 1),
                Real.exp (η * (weightedComb (fun j : Fin (m + 1) => run.c j.1) (run.lam m) i /
                  ceX r i))) / ((2 * r + 1 : ℕ) : ℝ)) ≤
          (1 / η) * Real.log
            ((∑ i : Fin (2 * r + 1),
                Real.exp (η * (weightedComb (fun j : Fin (m + 1) => run.c j.1) u i /
                  ceX r i))) / ((2 * r + 1 : ℕ) : ℝ)) := by exact_mod_cast hopt
    have hlog_le :
        Real.log ((∑ i : Fin (2 * r + 1),
            Real.exp (η * (weightedComb (fun j : Fin (m + 1) => run.c j.1) (run.lam m) i /
              ceX r i))) / ((2 * r + 1 : ℕ) : ℝ)) ≤
          Real.log ((∑ i : Fin (2 * r + 1),
            Real.exp (η * (weightedComb (fun j : Fin (m + 1) => run.c j.1) u i /
              ceX r i))) / ((2 * r + 1 : ℕ) : ℝ)) :=
      le_of_mul_le_mul_left hopt_r (div_pos one_pos hη)
    have hpos_lam : 0 < (∑ i : Fin (2 * r + 1),
        Real.exp (η * (weightedComb (fun j : Fin (m + 1) => run.c j.1) (run.lam m) i /
          ceX r i))) / ((2 * r + 1 : ℕ) : ℝ) :=
      div_pos (Finset.sum_pos (fun _ _ => Real.exp_pos _)
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn0))) (by positivity)
    have hpos_u : 0 < (∑ i : Fin (2 * r + 1),
        Real.exp (η * (weightedComb (fun j : Fin (m + 1) => run.c j.1) u i /
          ceX r i))) / ((2 * r + 1 : ℕ) : ℝ) :=
      div_pos (Finset.sum_pos (fun _ _ => Real.exp_pos _)
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn0))) (by positivity)
    have hdiv_le := (Real.log_le_log_iff hpos_lam hpos_u).mp hlog_le
    have hsum_le :
        ∑ i : Fin (2 * r + 1),
            Real.exp (η * (weightedComb (fun j : Fin (m + 1) => run.c j.1) (run.lam m) i /
              ceX r i)) ≤
          ∑ i : Fin (2 * r + 1),
            Real.exp (η * (weightedComb (fun j : Fin (m + 1) => run.c j.1) u i / ceX r i)) :=
      (div_le_div_iff_of_pos_right (by positivity)).mp hdiv_le
    rw [hsum_exp_eq (run.lam m), hsum_exp_eq u] at hsum_le
    have hu_sum :
        ∑ j : Fin (m + 1), Real.exp (2 * (r : ℝ) * η * u j) =
          ((m + 1 : ℕ) : ℝ) * Real.exp (2 * (r : ℝ) * η / ((m + 1 : ℕ) : ℝ)) := by
      simp only [u, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      congr 2; ring
    rw [hu_sum] at hsum_le
    have hjensen := sum_exp_mul_ge_uniform (m := m) (a := 2 * (r : ℝ) * η) (by positivity)
      (run.lam_mem m)
    have hsum_eq :
        ∑ j : Fin (m + 1), Real.exp (2 * (r : ℝ) * η * run.lam m j) =
          ((m + 1 : ℕ) : ℝ) * Real.exp (2 * (r : ℝ) * η / ((m + 1 : ℕ) : ℝ)) :=
      le_antisymm (by linarith) hjensen.1
    have hlam_eq : ∀ j : Fin (m + 1), run.lam m j = 1 / ((m + 1 : ℕ) : ℝ) := hjensen.2 hsum_eq
    refine ⟨hlam_eq, ?_⟩
    rw [regFuncConj_toReal_eq_logSumExp hn0 hx_pos hη, logSumExpWeighted_eq, Alg1RunGen.combSucc_eq,
      hsum_exp_eq (run.lam m), hsum_eq]
  -- Induction on `m < r`.
  intro m
  induction m with
  | zero =>
    intro _
    have hc0_mem : run.c 0 ∈ ceCombSet r := by
      rw [run.c_eq 0]; exact hB.mem_comb (run.ell_nonneg hℓ₀_nn 0)
    have hc0_ne_tail : run.c 0 ≠ ceTail r := by
      intro heq
      have h0 : Fin r := ⟨0, by omega⟩
      have hle : run.c 0 ⬝ᵥ run.ell 0 ≤ 1 * (ceBasis r h0 ⬝ᵥ run.ell 0) := by
        rw [run.c_eq 0]
        exact hB.dotProduct_le (run.ell_nonneg hℓ₀_nn 0)
          (subset_convexHull ℝ _ (ceBasis_mem_ceCombSet r h0))
      rw [heq, run.ell_zero, one_mul] at hle
      linarith [hℓ₀_strict h0]
    rw [ceCombSet, Finset.mem_insert, Finset.mem_image] at hc0_mem
    obtain ⟨j₀, _, hj₀_eq⟩ := hc0_mem.resolve_left hc0_ne_tail
    let idx : Fin 1 → Fin r := fun _ => j₀
    have hinj : Function.Injective idx := fun a b _ => Subsingleton.elim a b
    have hc_idx : ∀ j : Fin 1, run.c j.1 = ceBasis r (idx j) := fun j => by
      fin_cases j; exact hj₀_eq.symm
    obtain ⟨hlam, hH⟩ := hstep_lam 0 (by omega) idx hinj hc_idx
    exact ⟨idx, hinj, hc_idx, hlam, hH⟩
  | succ m ih =>
    intro hmr
    obtain ⟨idx, hinj, hc_idx, hlam, _⟩ := ih (by omega)
    -- Compute `run.ell (m + 1) = dualMaximizer (ceX r) η (run.combSucc m)` and show every
    -- relax-based 1-approx oracle must pick an unvisited basis vector `ceBasis r u`.
    have hell_eq : run.ell (m + 1) = dualMaximizer (ceX r) η (run.combSucc m) :=
      run.ell_succ_eq_dualMaximizer hn0 hx_pos hη m
    let Z : ℝ := ∑ i : Fin (2 * r + 1), Real.exp (η * (run.combSucc m i / ceX r i))
    have hZ_pos : 0 < Z := Finset.sum_pos (fun _ _ => Real.exp_pos _)
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn0))
    have hcomb_eval : ∀ i : Fin (2 * r + 1),
        run.combSucc m i =
          if ∃ j : Fin (m + 1), (idx j).1 = i.1 then 1 / ((m + 1 : ℕ) : ℝ) else 0 := by
      intro i
      rw [Alg1RunGen.combSucc_eq, weightedComb_apply]
      by_cases hex : ∃ j : Fin (m + 1), (idx j).1 = i.1
      · simp only [hex, ↓reduceIte]
        obtain ⟨j₀, hj₀⟩ := hex
        rw [Finset.sum_eq_single j₀]
        · rw [hlam j₀, hc_idx j₀]; simp [ceBasis, hj₀]
        · intro j _ hne
          have hne' : i.1 ≠ (idx j).1 := fun h => hne (hinj (Fin.ext (by omega)))
          rw [hc_idx j]; simp [ceBasis, hne']
        · intro h; exact (h (Finset.mem_univ j₀)).elim
      · simp only [hex, ↓reduceIte]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne : i.1 ≠ (idx j).1 := fun h => hex ⟨j, h.symm⟩
        rw [hc_idx j]; simp [ceBasis, hne]
    -- There exists an unvisited index `u₀ : Fin r` since `m + 1 < r`.
    have hex_unvisited : ∃ u₀ : Fin r, ∀ j : Fin (m + 1), idx j ≠ u₀ := by
      by_contra hall
      push Not at hall
      have hsurj : Function.Surjective idx := fun u => hall u
      have hcard := Fintype.card_le_of_surjective idx hsurj
      simp only [Fintype.card_fin] at hcard
      omega
    obtain ⟨u₀, hu₀⟩ := hex_unvisited
    have hdot_unvisited : ∀ u : Fin r, (∀ j : Fin (m + 1), idx j ≠ u) →
        ceBasis r u ⬝ᵥ run.ell (m + 1) = (2 * (r : ℝ)) / Z := by
      intro u hu
      rw [ceBasis_dotProduct, hell_eq, dualMaximizer_apply, softmaxWeight_apply]
      have hnot : ¬∃ j : Fin (m + 1), (idx j).1 = u.1 := by
        rintro ⟨j, hj⟩; exact hu j (Fin.ext hj)
      have hcomb0 : run.combSucc m ⟨u.1, by omega⟩ = 0 := by
        rw [hcomb_eval]; simp only [hnot, ↓reduceIte]
      have hx_val : ceX r ⟨u.1, by omega⟩ = 1 / (2 * (r : ℝ)) := by simp [ceX, u.2]
      rw [hcomb0, hx_val]
      simp only [zero_div, mul_zero, Real.exp_zero]
      change (1 / Z) / (1 / (2 * (r : ℝ))) = (2 * (r : ℝ)) / Z
      have hr0 : (r : ℝ) ≠ 0 := ne_of_gt hr_pos
      have hZ0 : Z ≠ 0 := ne_of_gt hZ_pos
      field_simp [hr0, hZ0]
    have hdot_visited : ∀ j : Fin (m + 1),
        (2 * (r : ℝ)) / Z < ceBasis r (idx j) ⬝ᵥ run.ell (m + 1) := by
      intro j
      rw [ceBasis_dotProduct, hell_eq, dualMaximizer_apply, softmaxWeight_apply]
      have hcomb_val : run.combSucc m ⟨(idx j).1, by omega⟩ = 1 / ((m + 1 : ℕ) : ℝ) := by
        rw [hcomb_eval]
        have hex : ∃ k : Fin (m + 1), (idx k).1 = (idx j).1 := ⟨j, rfl⟩
        simp only [hex, ↓reduceIte]
      have hx_val : ceX r ⟨(idx j).1, by omega⟩ = 1 / (2 * (r : ℝ)) := by simp [ceX, (idx j).2]
      rw [hcomb_val, hx_val]
      have harg_pos : 0 < η * ((1 / ((m + 1 : ℕ) : ℝ)) / (1 / (2 * (r : ℝ)))) := by positivity
      have hexp_gt : 1 < Real.exp (η * ((1 / ((m + 1 : ℕ) : ℝ)) / (1 / (2 * (r : ℝ))))) :=
        Real.one_lt_exp_iff.mpr harg_pos
      change (2 * (r : ℝ)) / Z <
        (Real.exp (η * ((1 / ((m + 1 : ℕ) : ℝ)) / (1 / (2 * (r : ℝ))))) / Z) /
          (1 / (2 * (r : ℝ)))
      have hrewrite :
          (Real.exp (η * ((1 / ((m + 1 : ℕ) : ℝ)) / (1 / (2 * (r : ℝ))))) / Z) /
              (1 / (2 * (r : ℝ))) =
            Real.exp (η * ((1 / ((m + 1 : ℕ) : ℝ)) / (1 / (2 * (r : ℝ))))) *
              ((2 * (r : ℝ)) / Z) := by
        have hr0 : (r : ℝ) ≠ 0 := ne_of_gt hr_pos
        have hZ0 : Z ≠ 0 := ne_of_gt hZ_pos
        field_simp [hr0, hZ0]
      rw [hrewrite]
      have hpos_q : 0 < (2 * (r : ℝ)) / Z := by positivity
      nlinarith
    have hdot_tail : (2 * (r : ℝ)) / Z < ceTail r ⬝ᵥ run.ell (m + 1) := by
      rw [ceTail_dotProduct]
      have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 1) => r ≤ i.1),
          run.ell (m + 1) i = 2 / Z := by
        intro i hi
        have hge : r ≤ i.1 := (Finset.mem_filter.mp hi).2
        rw [hell_eq, dualMaximizer_apply, softmaxWeight_apply]
        have hnot : ¬∃ j : Fin (m + 1), (idx j).1 = i.1 := by
          rintro ⟨j, hj⟩; exact absurd (hj ▸ (idx j).2) (not_lt.mpr hge)
        have hcomb0 : run.combSucc m i = 0 := by rw [hcomb_eval]; simp only [hnot, ↓reduceIte]
        have hx_val : ceX r i = 1 / 2 := by simp [ceX, not_lt.mpr hge]
        rw [hcomb0, hx_val]
        simp only [zero_div, mul_zero, Real.exp_zero]
        change (1 / Z) / (1 / 2) = 2 / Z
        ring
      have hcard_tail : (Finset.univ.filter (fun i : Fin (2 * r + 1) => r ≤ i.1)).card = r + 1 := by
        have hbij :
            (Finset.univ.filter (fun i : Fin (2 * r + 1) => r ≤ i.1)) =
              Finset.univ.image
                (fun t : Fin (r + 1) => (⟨r + t.1, by omega⟩ : Fin (2 * r + 1))) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hge
            exact ⟨⟨i.1 - r, by omega⟩, Fin.ext (by dsimp; omega)⟩
          · rintro ⟨t, rfl⟩; dsimp; omega
        rw [hbij, Finset.card_image_of_injective]
        · simp
        · intro a b h
          exact Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard_tail, nsmul_eq_mul]
      have heq : ((r + 1 : ℕ) : ℝ) * (2 / Z) = (2 * (r : ℝ) + 2) / Z := by push_cast; ring
      rw [heq]
      exact div_lt_div_of_pos_right (by linarith) hZ_pos
    -- Use `hB` on `run.ell (m + 1)` to prove `run.c (m + 1) = ceBasis r u` for an unvisited `u`.
    have hc_next_mem : run.c (m + 1) ∈ ceCombSet r := by
      rw [run.c_eq (m + 1)]; exact hB.mem_comb (run.ell_nonneg hℓ₀_nn (m + 1))
    have hc_next_le : run.c (m + 1) ⬝ᵥ run.ell (m + 1) ≤ (2 * (r : ℝ)) / Z := by
      rw [run.c_eq (m + 1)]
      have hle := hB.dotProduct_le (run.ell_nonneg hℓ₀_nn (m + 1))
        (subset_convexHull ℝ _ (ceBasis_mem_ceCombSet r u₀))
      rw [one_mul, hdot_unvisited u₀ hu₀] at hle
      exact hle
    have hc_next_ne_tail : run.c (m + 1) ≠ ceTail r := by
      intro heq; rw [heq] at hc_next_le; linarith [hdot_tail]
    rw [ceCombSet, Finset.mem_insert, Finset.mem_image] at hc_next_mem
    obtain ⟨u, _, hu_eq⟩ := hc_next_mem.resolve_left hc_next_ne_tail
    have hu_fresh : ∀ j : Fin (m + 1), idx j ≠ u := by
      intro j heq
      rw [← hu_eq, ← heq] at hc_next_le
      linarith [hdot_visited j]
    let idx' : Fin (m + 2) → Fin r := Fin.snoc idx u
    have hinj' : Function.Injective idx' := by
      intro a b
      refine Fin.lastCases ?_ (fun a' => ?_) a
      · refine Fin.lastCases (fun _ => rfl) (fun b' hab => ?_) b
        simp only [idx', Fin.snoc_last, Fin.snoc_castSucc] at hab
        exact (hu_fresh b' hab.symm).elim
      · refine Fin.lastCases (fun hab => ?_) (fun b' hab => ?_) b
        · simp only [idx', Fin.snoc_last, Fin.snoc_castSucc] at hab
          exact (hu_fresh a' hab).elim
        · simp only [idx', Fin.snoc_castSucc] at hab
          exact congr_arg Fin.castSucc (hinj hab)
    have hc_idx' : ∀ j : Fin (m + 2), run.c j.1 = ceBasis r (idx' j) := by
      intro j
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · simpa [idx'] using hu_eq.symm
      · simpa [idx'] using hc_idx j'
    obtain ⟨hlam', hH'⟩ := hstep_lam (m + 1) hmr idx' hinj' hc_idx'
    exact ⟨idx', hinj', hc_idx', hlam', hH'⟩

/-- Quantitative optimality-gap lower bound on the counterexample family: for every `r ≥ 2`,
`0 < ε`, `η = 2 * Real.log (2 * r + 1) / ε`, valid `1`-approx oracle `B`, and valid `ell₀`
with `ell₀ ⬝ᵥ ceX r ≤ 1`, for every `m < r`:
`2 * r / (m + 1) - ε / 2 - 1 < run.optGapSucc m` (and `run.optGapSucc m ≤ 2 * r / (m + 1)`). -/
public theorem ce_optGapSucc_bounds {r : ℕ} (hr : 2 ≤ r)
    {B : (Fin (2 * r + 1) → ℝ) → (Fin (2 * r + 1) → ℝ)}
    (hB : IsRelaxApproxAlg (ceCombSet r : Set (Fin (2 * r + 1) → ℝ)) (ceRelaxSet r) 1 B)
    {ε : ℝ} (hε : 0 < ε) {ell₀ : Fin (2 * r + 1) → ℝ}
    (hℓ₀_nn : ∀ i, 0 ≤ ell₀ i) (hℓ₀_dot : ell₀ ⬝ᵥ ceX r ≤ 1)
    (hℓ₀_strict : ∀ j : Fin r, ceBasis r j ⬝ᵥ ell₀ < ceTail r ⬝ᵥ ell₀)
    (run : Alg1RunGen (2 * r + 1) B (ceX r) (2 * Real.log (2 * r + 1 : ℕ) / ε) ell₀)
    {m : ℕ} (hm : m < r) :
    2 * (r : ℝ) / ((m + 1 : ℕ) : ℝ) - ε / 2 - 1 < run.optGapSucc m ∧
      run.optGapSucc m ≤ 2 * (r : ℝ) / ((m + 1 : ℕ) : ℝ) := by
  have hn_ge2 : 2 ≤ 2 * r + 1 := by omega
  have hr1 : 1 ≤ r := by omega
  have hlog_pos : 0 < Real.log ((2 * r + 1 : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < 2 * r + 1 by omega))
  let η : ℝ := 2 * Real.log ((2 * r + 1 : ℕ) : ℝ) / ε
  have hη : 0 < η := div_pos (mul_pos two_pos hlog_pos) hε
  obtain ⟨_, _, _, _, hH⟩ := ce_trajectory_invariant hr hB hη hℓ₀_nn hℓ₀_strict run m hm
  have hmax_le : run.maxOracleDot (m + 1) ≤ 1 := by
    rw [Alg1RunGen.maxOracleDot_le_iff]
    intro j _
    rw [run.c_eq j]
    have h1 := hB.dotProduct_le (run.ell_nonneg hℓ₀_nn j) (ceX_mem_ceRelaxSet hr1)
    rw [one_mul, dotProduct_comm (ceX r)] at h1
    cases j with
    | zero => rw [run.ell_zero] at h1 ⊢; linarith
    | succ k => rw [(run.ell_succ_mem k).2] at h1; exact h1
  have hmax_nn : 0 ≤ run.maxOracleDot (m + 1) := by
    have h0 := run.le_maxOracleDot (j := 0) (k := m + 1) (Nat.zero_le _)
    have hc_mem : run.c 0 ∈ ceCombSet r := by
      rw [run.c_eq 0]; exact hB.mem_comb (run.ell_nonneg hℓ₀_nn 0)
    have hdot_nn : 0 ≤ run.c 0 ⬝ᵥ run.ell 0 :=
      Finset.sum_nonneg fun i _ =>
        mul_nonneg (by rcases ceCombSet_subset_zero_one r _ hc_mem i with h | h <;> simp [h])
          (run.ell_nonneg hℓ₀_nn 0 i)
    linarith
  -- Lower bound on `H⋆(combSucc m)`.
  have hH_gt : 2 * (r : ℝ) / ((m + 1 : ℕ) : ℝ) - ε / 2 <
      (regFuncConj (ceX r) η (run.combSucc m)).toReal := by
    rw [hH]
    set E : ℝ := Real.exp (2 * (r : ℝ) * η / ((m + 1 : ℕ) : ℝ))
    have hE_pos : 0 < E := Real.exp_pos _
    have hm1_ge : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    have hrem_pos : (0 : ℝ) < ((2 * r - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hnum_gt : E < ((m + 1 : ℕ) : ℝ) * E + ((2 * r - m : ℕ) : ℝ) := by nlinarith
    have hlog_gt : Real.log (E / ((2 * r + 1 : ℕ) : ℝ)) <
        Real.log ((((m + 1 : ℕ) : ℝ) * E + ((2 * r - m : ℕ) : ℝ)) / ((2 * r + 1 : ℕ) : ℝ)) :=
      Real.log_lt_log (by positivity) (div_lt_div_of_pos_right hnum_gt (by positivity))
    have hlog_E : Real.log (E / ((2 * r + 1 : ℕ) : ℝ)) =
        2 * (r : ℝ) * η / ((m + 1 : ℕ) : ℝ) - Real.log ((2 * r + 1 : ℕ) : ℝ) := by
      rw [Real.log_div (ne_of_gt hE_pos) (by positivity), Real.log_exp]
    rw [hlog_E] at hlog_gt
    have hmul := mul_lt_mul_of_pos_left hlog_gt (div_pos one_pos hη)
    have hη0 : η ≠ 0 := ne_of_gt hη
    have hlog0 : Real.log ((2 * r + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hlog_pos
    have hsimp : (1 / η) * (2 * (r : ℝ) * η / ((m + 1 : ℕ) : ℝ) -
        Real.log ((2 * r + 1 : ℕ) : ℝ)) =
        2 * (r : ℝ) / ((m + 1 : ℕ) : ℝ) - ε / 2 := by
      have h1 : (1 / η) * (2 * (r : ℝ) * η / ((m + 1 : ℕ) : ℝ)) =
          2 * (r : ℝ) / ((m + 1 : ℕ) : ℝ) := by field_simp [hη0]
      have h2 : (1 / η) * Real.log ((2 * r + 1 : ℕ) : ℝ) = ε / 2 := by
        simp only [η]; field_simp [hlog0]
      linarith
    linarith
  -- Upper bound on `H⋆(combSucc m)`.
  have hH_le : (regFuncConj (ceX r) η (run.combSucc m)).toReal ≤
      2 * (r : ℝ) / ((m + 1 : ℕ) : ℝ) := by
    rw [hH]
    set E : ℝ := Real.exp (2 * (r : ℝ) * η / ((m + 1 : ℕ) : ℝ))
    have hE_ge1 : (1 : ℝ) ≤ E := Real.one_le_exp (by positivity)
    have hcard_eq : ((m + 1 : ℕ) : ℝ) + ((2 * r - m : ℕ) : ℝ) = ((2 * r + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show (m + 1) + (2 * r - m) = 2 * r + 1 by omega)
    have hnum_le : ((m + 1 : ℕ) : ℝ) * E + ((2 * r - m : ℕ) : ℝ) ≤ ((2 * r + 1 : ℕ) : ℝ) * E := by
      nlinarith
    have hdiv_le : (((m + 1 : ℕ) : ℝ) * E + ((2 * r - m : ℕ) : ℝ)) / ((2 * r + 1 : ℕ) : ℝ) ≤ E :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hlog_le :
        Real.log ((((m + 1 : ℕ) : ℝ) * E + ((2 * r - m : ℕ) : ℝ)) / ((2 * r + 1 : ℕ) : ℝ)) ≤
          2 * (r : ℝ) * η / ((m + 1 : ℕ) : ℝ) := by
      have h := Real.log_le_log (by positivity) hdiv_le
      rwa [Real.log_exp] at h
    have hmul := mul_le_mul_of_nonneg_left hlog_le (le_of_lt (div_pos one_pos hη))
    have hη0 : η ≠ 0 := ne_of_gt hη
    have hsimp : (1 / η) * (2 * (r : ℝ) * η / ((m + 1 : ℕ) : ℝ)) =
        2 * (r : ℝ) / ((m + 1 : ℕ) : ℝ) := by field_simp [hη0]
    linarith
  rw [Alg1RunGen.optGapSucc_eq]
  exact ⟨by linarith, by linarith⟩

/-- Helper: literal initialization `ell₀ = fun _ => 1 / (2 * r + 1)` satisfies the trajectory
preconditions for all `2 ≤ r`. -/
private lemma ce_literal_init_ok {r : ℕ} (hr : 2 ≤ r) :
    let ell₀ : Fin (2 * r + 1) → ℝ := fun _ => 1 / ((2 * r + 1 : ℕ) : ℝ)
    (∀ i, 0 ≤ ell₀ i) ∧ ell₀ ⬝ᵥ ceX r ≤ 1 ∧
      ∀ j : Fin r, ceBasis r j ⬝ᵥ ell₀ < ceTail r ⬝ᵥ ell₀ := by
  dsimp only
  have hn_pos : (0 : ℝ) < ((2 * r + 1 : ℕ) : ℝ) := by positivity
  refine ⟨fun _ => by positivity, ?_, fun j => ?_⟩
  · calc
      (fun _ : Fin (2 * r + 1) => 1 / ((2 * r + 1 : ℕ) : ℝ)) ⬝ᵥ ceX r
        ≤ ∑ _i : Fin (2 * r + 1), 1 / ((2 * r + 1 : ℕ) : ℝ) * 1 :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (le_of_lt (ceX_pos_and_lt_one (by omega) i).2) (by positivity)
      _ = 1 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        field_simp [ne_of_gt hn_pos]
  · rw [ceBasis_dotProduct, ceTail_dotProduct]
    have hcard : (Finset.univ.filter (fun i : Fin (2 * r + 1) => r ≤ i.1)).card = r + 1 := by
      have hbij :
          (Finset.univ.filter (fun i : Fin (2 * r + 1) => r ≤ i.1)) =
            Finset.univ.image (fun t : Fin (r + 1) => (⟨r + t.1, by omega⟩ : Fin (2 * r + 1))) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hge; exact ⟨⟨i.1 - r, by omega⟩, Fin.ext (by dsimp; omega)⟩
        · rintro ⟨t, rfl⟩; dsimp; omega
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro a b h; exact Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega)
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
    have hlt : (1 : ℝ) < ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 < r + 1 by omega)
    nlinarith [div_pos one_pos hn_pos]

/-- Helper: normalized initialization `ceNormalizedInit r ∈ lossSet (ceX r)` satisfies the
trajectory preconditions for all `2 ≤ r`. -/
private lemma ce_normalized_init_ok {r : ℕ} (hr : 2 ≤ r) :
    (∀ i, 0 ≤ ceNormalizedInit r i) ∧ ceNormalizedInit r ⬝ᵥ ceX r ≤ 1 ∧
      ∀ j : Fin r, ceBasis r j ⬝ᵥ ceNormalizedInit r < ceTail r ⬝ᵥ ceNormalizedInit r := by
  have hmem := ceNormalizedInit_mem_lossSet (by omega : 1 ≤ r)
  have hn_pos : (0 : ℝ) < ((2 * r + 1 : ℕ) : ℝ) := by positivity
  refine ⟨fun i => (hmem.1 i).1, le_of_eq hmem.2, fun j => ?_⟩
  rw [ceBasis_dotProduct, ceTail_dotProduct]
  have hbasis_val : ceNormalizedInit r ⟨j.1, by omega⟩ =
      2 * (r : ℝ) / ((2 * r + 1 : ℕ) : ℝ) := by
    simp only [ceNormalizedInit, ceX, j.2, ↓reduceIte]
    have hr0 : (r : ℝ) ≠ 0 := by positivity
    field_simp [hr0, ne_of_gt hn_pos]
  have hterm : ∀ i ∈ Finset.univ.filter (fun i : Fin (2 * r + 1) => r ≤ i.1),
      ceNormalizedInit r i = 2 / ((2 * r + 1 : ℕ) : ℝ) := by
    intro i hi
    have hge : r ≤ i.1 := (Finset.mem_filter.mp hi).2
    simp only [ceNormalizedInit, ceX, not_lt.mpr hge, ↓reduceIte]
    ring
  have hcard : (Finset.univ.filter (fun i : Fin (2 * r + 1) => r ≤ i.1)).card = r + 1 := by
    have hbij :
        (Finset.univ.filter (fun i : Fin (2 * r + 1) => r ≤ i.1)) =
          Finset.univ.image (fun t : Fin (r + 1) => (⟨r + t.1, by omega⟩ : Fin (2 * r + 1))) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hge; exact ⟨⟨i.1 - r, by omega⟩, Fin.ext (by dsimp; omega)⟩
      · rintro ⟨t, rfl⟩; dsimp; omega
    rw [hbij, Finset.card_image_of_injective]
    · simp
    · intro a b h; exact Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega)
  rw [hbasis_val, Finset.sum_congr rfl hterm, Finset.sum_const, hcard, nsmul_eq_mul]
  have heq : ((r + 1 : ℕ) : ℝ) * (2 / ((2 * r + 1 : ℕ) : ℝ)) =
      (2 * (r : ℝ) + 2) / ((2 * r + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [heq]
  exact div_lt_div_of_pos_right (by linarith) hn_pos

/-! ### Public Disproofs of Lemma 2 (`lem:recurrence`, `main.tex:1076–1088`) -/

/-- Helper bound `Real.log (2 ^ k) < k` for `1 ≤ k`, from `2 < Real.exp 1`. -/
private lemma log_lt_of_lt_two_pow {x : ℝ} (hx : 0 < x) {k : ℕ} (hk : x < (2 : ℝ) ^ k) :
    Real.log x < (k : ℝ) := by
  have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have hpow : (2 : ℝ) ^ k ≤ (Real.exp 1) ^ k := pow_le_pow_left₀ (by norm_num) (le_of_lt he) k
  rw [← Real.exp_nat_mul, mul_one] at hpow
  rw [Real.log_lt_iff_lt_exp hx]
  exact lt_of_lt_of_le hk hpow

/-- Public disproof of Lemma 2 (`lem:recurrence`, `main.tex:1076–1088`) under all standing and
local hypotheses: for $n = 129$ ($r = 64$), $\mathcal{C} \subseteq \{0, 1\}^{129}$ with
$D_\infty = 1$, exact $\alpha = 1$ oracle, $x \in \mathrm{conv}(\mathcal{C}) \cap (0, 1)^{129}$,
$\epsilon = 1$, and $\eta = 2 \ln 129$, the recurrence
$\epsilon_2 \le (1 - \mu_1) \epsilon_1 + 2 \eta \mu_1^2 D_\infty^2$ fails at $\mu_1 = 1$. -/
public theorem refute_lemma2_recurrence :
    let n : ℕ := 2 * 64 + 1
    let C := ceCombSet 64
    let relaxC := ceRelaxSet 64
    let B := ceOracle 64
    let x := ceX 64
    let ε : ℝ := 1
    let η : ℝ := 2 * Real.log (n : ℝ) / ε
    C.Nonempty ∧
    (∀ c ∈ C, ∀ i, c i = 0 ∨ c i = 1) ∧
    combDiam C = 1 ∧
    IsRelaxApproxAlg (C : Set (Fin n → ℝ)) relaxC 1 B ∧
    x ∈ relaxC ∧ (∀ i, 0 < x i ∧ x i < 1) ∧
    ∃ run : Alg1Run n B x η,
      ∃ μ ∈ Set.Icc (0 : ℝ) 1,
        ¬(run.optGap 2 (by omega) ≤
          (1 - μ) * run.optGap 1 (by omega) + 2 * η * μ ^ 2 * (combDiam C) ^ 2) := by
  dsimp only
  have hlog_pos : 0 < Real.log ((2 * 64 + 1 : ℕ) : ℝ) := Real.log_pos (by norm_num)
  have hη : 0 < 2 * Real.log ((2 * 64 + 1 : ℕ) : ℝ) / 1 := by positivity
  have hx_pos : ∀ i, 0 < ceX 64 i := fun i => (ceX_pos_and_lt_one (by omega) i).1
  obtain ⟨run⟩ := exists_alg1Run (by omega) (ceOracle 64) hx_pos hη
  refine ⟨ceCombSet_nonempty 64, ceCombSet_subset_zero_one 64, ceCombSet_combDiam 64,
    ceOracle_isRelaxApprox 64, ceX_mem_ceRelaxSet (by omega),
    fun i => ceX_pos_and_lt_one (by omega) i, run, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
  have hinit := ce_literal_init_ok (r := 64) (by omega)
  have hgap2 := (ce_optGapSucc_bounds (r := 64) (by omega) (ceOracle_isRelaxApprox 64)
    (ε := 1) one_pos hinit.1 hinit.2.1 hinit.2.2 run (m := 1) (by omega)).1
  have hlog_lt : Real.log ((2 * 64 + 1 : ℕ) : ℝ) < 8 :=
    log_lt_of_lt_two_pow (by norm_num) (by norm_num : ((2 * 64 + 1 : ℕ) : ℝ) < (2 : ℝ) ^ 8)
  simp only [Alg1RunGen.optGap_succ, ceCombSet_combDiam]
  norm_num at hlog_lt hgap2 ⊢
  linarith

/-- Public disproof of Lemma 2 (`lem:recurrence`, `main.tex:1076–1088`) specifically at the
Frank-Wolfe step size $\mu_1 = \frac{2}{1 + 2} = \frac{2}{3}$ used in Theorem 2's proof
(`main.tex:1182`), using $n = 257$ ($r = 128$), $\epsilon = 1$, $D_\infty = 1$, $\alpha = 1$. -/
public theorem refute_lemma2_recurrence_fw_step :
    (ceCombSet 128).Nonempty ∧
    (∀ c ∈ ceCombSet 128, ∀ i, c i = 0 ∨ c i = 1) ∧
    combDiam (ceCombSet 128) = 1 ∧
    IsRelaxApproxAlg (ceCombSet 128 : Set (Fin (2 * 128 + 1) → ℝ))
      (ceRelaxSet 128) 1 (ceOracle 128) ∧
    ceX 128 ∈ ceRelaxSet 128 ∧ (∀ i, 0 < ceX 128 i ∧ ceX 128 i < 1) ∧
    ∃ run : Alg1Run (2 * 128 + 1) (ceOracle 128) (ceX 128)
      (2 * Real.log ((2 * 128 + 1 : ℕ) : ℝ) / 1),
      ¬(run.optGap 2 (by omega) ≤
        (1 - (2 / 3 : ℝ)) * run.optGap 1 (by omega) +
          2 * (2 * Real.log ((2 * 128 + 1 : ℕ) : ℝ) / 1) *
            (2 / 3 : ℝ) ^ 2 * (combDiam (ceCombSet 128)) ^ 2) := by
  have hlog_pos : 0 < Real.log ((2 * 128 + 1 : ℕ) : ℝ) := Real.log_pos (by norm_num)
  have hη : 0 < 2 * Real.log ((2 * 128 + 1 : ℕ) : ℝ) / 1 := by positivity
  have hx_pos : ∀ i, 0 < ceX 128 i := fun i => (ceX_pos_and_lt_one (by omega) i).1
  obtain ⟨run⟩ := exists_alg1Run (by omega) (ceOracle 128) hx_pos hη
  refine ⟨ceCombSet_nonempty 128, ceCombSet_subset_zero_one 128, ceCombSet_combDiam 128,
    ceOracle_isRelaxApprox 128, ceX_mem_ceRelaxSet (by omega),
    fun i => ceX_pos_and_lt_one (by omega) i, run, ?_⟩
  have hinit := ce_literal_init_ok (r := 128) (by omega)
  have hgap1_le := (ce_optGapSucc_bounds (r := 128) (by omega) (ceOracle_isRelaxApprox 128)
    (ε := 1) one_pos hinit.1 hinit.2.1 hinit.2.2 run (m := 0) (by omega)).2
  have hgap2_gt := (ce_optGapSucc_bounds (r := 128) (by omega) (ceOracle_isRelaxApprox 128)
    (ε := 1) one_pos hinit.1 hinit.2.1 hinit.2.2 run (m := 1) (by omega)).1
  have hlog_lt : Real.log ((2 * 128 + 1 : ℕ) : ℝ) < 9 :=
    log_lt_of_lt_two_pow (by norm_num) (by norm_num : ((2 * 128 + 1 : ℕ) : ℝ) < (2 : ℝ) ^ 9)
  simp only [Alg1RunGen.optGap_succ, ceCombSet_combDiam]
  norm_num at hlog_lt hgap1_le hgap2_gt ⊢
  linarith

/-- Public disproof of Lemma 2 (`lem:recurrence`, `main.tex:1076–1088`) even when Algorithm 1 is
initialized with the normalized dual vector $\ell_{0,i} = \frac{1}{n x_i} \in \mathcal{L}$. -/
public theorem refute_lemma2_recurrence_normalized_init :
    let n : ℕ := 2 * 64 + 1
    let C := ceCombSet 64
    let B := ceOracle 64
    let x := ceX 64
    let η : ℝ := 2 * Real.log (n : ℝ) / 1
    ceNormalizedInit 64 ∈ lossSet x ∧
    ∃ run : Alg1RunGen n B x η (ceNormalizedInit 64),
      ¬(run.optGap 2 (by omega) ≤
        (1 - (1 : ℝ)) * run.optGap 1 (by omega) + 2 * η * (1 : ℝ) ^ 2 * (combDiam C) ^ 2) := by
  dsimp only
  have hlog_pos : 0 < Real.log ((2 * 64 + 1 : ℕ) : ℝ) := Real.log_pos (by norm_num)
  have hη : 0 < 2 * Real.log ((2 * 64 + 1 : ℕ) : ℝ) / 1 := by positivity
  have hx_pos : ∀ i, 0 < ceX 64 i := fun i => (ceX_pos_and_lt_one (by omega) i).1
  obtain ⟨run⟩ := exists_alg1RunGen (by omega) (ceOracle 64) hx_pos hη (ceNormalizedInit 64)
  refine ⟨ceNormalizedInit_mem_lossSet (by omega), run, ?_⟩
  have hinit := ce_normalized_init_ok (r := 64) (by omega)
  have hgap2 := (ce_optGapSucc_bounds (r := 64) (by omega) (ceOracle_isRelaxApprox 64)
    (ε := 1) one_pos hinit.1 hinit.2.1 hinit.2.2 run (m := 1) (by omega)).1
  have hlog_lt : Real.log ((2 * 64 + 1 : ℕ) : ℝ) < 8 :=
    log_lt_of_lt_two_pow (by norm_num) (by norm_num : ((2 * 64 + 1 : ℕ) : ℝ) < (2 : ℝ) ^ 8)
  simp only [Alg1RunGen.optGap_succ, ceCombSet_combDiam]
  norm_num at hlog_lt hgap2 ⊢
  linarith

/-! ### Public Disproofs of Theorem 2 (`thm:convergence-rate`, `main.tex:1167–1173`) -/

/-- Elementary growth lemma: for every constant `C_const : ℝ`, there exists `r ≥ 2` such that
`C_const * (4 * Real.log (2 * r + 1)) < r - 1`. -/
private lemma exists_counterexample_size (C_const : ℝ) :
    ∃ r : ℕ, 2 ≤ r ∧ C_const * (4 * Real.log ((2 * r + 1 : ℕ) : ℝ)) < ((r - 1 : ℕ) : ℝ) := by
  let M : ℕ := max 3 (Nat.ceil (16 * |C_const| + 4))
  let r : ℕ := M ^ 2
  have hM3 : 3 ≤ M := le_max_left _ _
  have hr2 : 2 ≤ r := by dsimp [r]; nlinarith
  have hM_ge : 16 * |C_const| + 4 ≤ (M : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 3 _)
  have hlog_sqrt : Real.log ((2 * r + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt ((2 * r + 1 : ℕ) : ℝ) := by
    have hpos : (0 : ℝ) < ((2 * r + 1 : ℕ) : ℝ) := by positivity
    have hs : 0 < Real.sqrt ((2 * r + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hpos
    have hsq : Real.log ((2 * r + 1 : ℕ) : ℝ) = 2 * Real.log (Real.sqrt ((2 * r + 1 : ℕ) : ℝ)) := by
      rw [Real.log_sqrt (le_of_lt hpos)]
      ring
    have hle := Real.log_le_sub_one_of_pos hs
    linarith
  have hsqrt_le : Real.sqrt ((2 * r + 1 : ℕ) : ℝ) ≤ 2 * (M : ℝ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hcast : ((2 * r + 1 : ℕ) : ℝ) = 2 * (M : ℝ) ^ 2 + 1 := by
      simp only [r]; push_cast; ring
    rw [hcast]
    have hM_real : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM3
    nlinarith
  have hlog_le : Real.log ((2 * r + 1 : ℕ) : ℝ) ≤ 4 * (M : ℝ) := by linarith
  have hlog_nn : 0 ≤ Real.log ((2 * r + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * r + 1 by omega))
  have hprod : C_const * (4 * Real.log ((2 * r + 1 : ℕ) : ℝ)) ≤ 16 * |C_const| * (M : ℝ) := by
    calc
      C_const * (4 * Real.log ((2 * r + 1 : ℕ) : ℝ))
        ≤ |C_const| * (4 * Real.log ((2 * r + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_abs_self C_const) (by positivity)
      _ ≤ |C_const| * (4 * (4 * (M : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C_const)
      _ = 16 * |C_const| * (M : ℝ) := by ring
  have hr_cast : ((r - 1 : ℕ) : ℝ) = (M : ℝ) ^ 2 - 1 := by
    have hr1 : 1 ≤ r := by omega
    rw [Nat.cast_sub hr1]
    simp only [r]; push_cast; ring
  refine ⟨r, hr2, ?_⟩
  rw [hr_cast]
  have hM_real : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM3
  nlinarith

/-- Public disproof of Theorem 2 (`thm:convergence-rate`, `main.tex:1167–1173`) under all standing
and local hypotheses: for EVERY asymptotic constant `C_const : ℝ`, there exists a valid binary
combinatorial instance (`C ⊂ {0, 1}^n`, `D_∞ = 1`, exact `α = 1` oracle `B`,
`x ∈ conv(C) ∩ (0, 1)^n`, `ε = 1 / 2`, `η = 2 ln(n) / ε`) and an iteration count
`K_min > C_const * (D_∞^2 / ε^2 * ln n)` such that Algorithm 1 fails to reach `ε_k ≤ ε / 2` for
every `1 ≤ k ≤ K_min` (so Algorithm 1 requires `Ω(n)` iterations, refuting
`O(D_∞^2 ln(n) / ε^2)`). -/
public theorem refute_theorem2_convergence_rate (C_const : ℝ) :
    ∃ (n : ℕ) (_hn : 2 ≤ n) (C : Finset (Fin n → ℝ)) (relaxC : Set (Fin n → ℝ))
      (B : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) (ε : ℝ)
      (run : Alg1Run n B x (2 * Real.log (n : ℝ) / ε)),
      C.Nonempty ∧
      (∀ c ∈ C, ∀ i, c i = 0 ∨ c i = 1) ∧
      combDiam C = 1 ∧
      IsRelaxApproxAlg (C : Set (Fin n → ℝ)) relaxC 1 B ∧
      x ∈ relaxC ∧ (∀ i, 0 < x i ∧ x i < 1) ∧
      0 < ε ∧ ε ≤ 1 ∧
      ∃ K_min : ℕ,
        C_const * ((combDiam C) ^ 2 / ε ^ 2 * Real.log (n : ℝ)) < (K_min : ℝ) ∧
        ∀ k : ℕ, (hk : 1 ≤ k) → k ≤ K_min → ε / 2 < run.optGap k hk := by
  obtain ⟨r, hr2, hbound⟩ := exists_counterexample_size C_const
  set n : ℕ := 2 * r + 1
  set ε : ℝ := 1 / 2
  have hlog_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hη : 0 < 2 * Real.log (n : ℝ) / ε := div_pos (mul_pos two_pos hlog_pos) (by norm_num [ε])
  have hx_pos : ∀ i, 0 < ceX r i := fun i => (ceX_pos_and_lt_one (by omega) i).1
  obtain ⟨run⟩ := exists_alg1Run (by omega) (ceOracle r) hx_pos hη
  refine ⟨n, by omega, ceCombSet r, ceRelaxSet r, ceOracle r, ceX r, ε, run,
    ceCombSet_nonempty r, ceCombSet_subset_zero_one r, ceCombSet_combDiam r,
    ceOracle_isRelaxApprox r, ceX_mem_ceRelaxSet (by omega),
    fun i => ceX_pos_and_lt_one (by omega) i, by norm_num [ε], by norm_num [ε], r - 1, ?_, ?_⟩
  · rw [ceCombSet_combDiam r]
    have h1 : C_const * (1 ^ 2 / ε ^ 2 * Real.log (n : ℝ)) =
        C_const * (4 * Real.log ((2 * r + 1 : ℕ) : ℝ)) := by simp only [ε, n]; ring
    linarith
  · intro k hk hk_le
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hm : m < r := by omega
    have hinit := ce_literal_init_ok hr2
    have hgap := (ce_optGapSucc_bounds hr2 (ceOracle_isRelaxApprox r)
      (ε := ε) (by norm_num [ε]) hinit.1 hinit.2.1 hinit.2.2 run hm).1
    have hdiv_gt : (2 : ℝ) < 2 * (r : ℝ) / ((m + 1 : ℕ) : ℝ) := by
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      rw [lt_div_iff₀ hm_pos]
      have hmr : ((m + 1 : ℕ) : ℝ) < (r : ℝ) := by exact_mod_cast (show m + 1 < r by omega)
      linarith
    rw [Alg1RunGen.optGap_succ]
    norm_num [ε] at hgap hdiv_gt ⊢
    linarith

/-- Public disproof of Theorem 2 (`thm:convergence-rate`, `main.tex:1167–1173`) also when
Algorithm 1 is initialized with the normalized dual vector $\ell_{0,i} = \frac{1}{n x_i}
\in \mathcal{L}$. -/
public theorem refute_theorem2_convergence_rate_normalized_init (C_const : ℝ) :
    ∃ (r : ℕ) (_hr : 2 ≤ r)
      (run : Alg1RunGen (2 * r + 1) (ceOracle r) (ceX r)
        (2 * Real.log ((2 * r + 1 : ℕ) : ℝ) / (1 / 2)) (ceNormalizedInit r)),
      ceNormalizedInit r ∈ lossSet (ceX r) ∧
      ∃ K_min : ℕ,
        C_const * ((combDiam (ceCombSet r)) ^ 2 / (1 / 2 : ℝ) ^ 2 *
          Real.log ((2 * r + 1 : ℕ) : ℝ)) < (K_min : ℝ) ∧
        ∀ k : ℕ, (hk : 1 ≤ k) → k ≤ K_min → (1 / 2 : ℝ) / 2 < run.optGap k hk := by
  obtain ⟨r, hr2, hbound⟩ := exists_counterexample_size C_const
  set n : ℕ := 2 * r + 1
  have hlog_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hη : 0 < 2 * Real.log (n : ℝ) / (1 / 2 : ℝ) := by positivity
  have hx_pos : ∀ i, 0 < ceX r i := fun i => (ceX_pos_and_lt_one (by omega) i).1
  obtain ⟨run⟩ := exists_alg1RunGen (by omega) (ceOracle r) hx_pos hη (ceNormalizedInit r)
  refine ⟨r, hr2, run, ceNormalizedInit_mem_lossSet (by omega), r - 1, ?_, ?_⟩
  · rw [ceCombSet_combDiam r]
    have h1 : C_const * (1 ^ 2 / (1 / 2 : ℝ) ^ 2 * Real.log ((2 * r + 1 : ℕ) : ℝ)) =
        C_const * (4 * Real.log ((2 * r + 1 : ℕ) : ℝ)) := by ring
    linarith
  · intro k hk hk_le
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hm : m < r := by omega
    have hinit := ce_normalized_init_ok hr2
    have hgap := (ce_optGapSucc_bounds hr2 (ceOracle_isRelaxApprox r)
      (ε := 1 / 2) (by norm_num) hinit.1 hinit.2.1 hinit.2.2 run hm).1
    have hdiv_gt : (2 : ℝ) < 2 * (r : ℝ) / ((m + 1 : ℕ) : ℝ) := by
      have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      rw [lt_div_iff₀ hm_pos]
      have hmr : ((m + 1 : ℕ) : ℝ) < (r : ℝ) := by exact_mod_cast (show m + 1 < r by omega)
      linarith
    rw [Alg1RunGen.optGap_succ]
    linarith

/-! ### Standing-Hypothesis Non-Vacuity Witnesses -/

/-- Non-degenerate intended-domain joint-hypothesis witness: for $n = 5$ ($r = 2$),
`ceCombSet 2 ⊂ {0, 1}^5` ($|\mathcal{C}| = 3$, $D_\infty = 1$), `x = ceX 2 ∈ conv(C) ∩ (0, 1)^5`,
`α = 1`, `ε = 1 / 2`, all standing hypotheses of Proposition 1, Lemma 1, and repaired Theorem 2
are jointly inhabited and produce a genuine `(1 + 1 / 2)`-metarounding distribution. -/
public theorem nonvacuity_metarounding_instance :
    (ceCombSet 2).Nonempty ∧
    (∀ c ∈ ceCombSet 2, ∀ i, c i = 0 ∨ c i = 1) ∧
    combDiam (ceCombSet 2) = 1 ∧
    IsRelaxApproxAlg (ceCombSet 2 : Set (Fin 5 → ℝ)) (ceRelaxSet 2) 1 (ceOracle 2) ∧
    ceX 2 ∈ ceRelaxSet 2 ∧ (∀ i, 0 < ceX 2 i ∧ ceX 2 i < 1) ∧
    (∃ γStar ℓStar, IsDualOptimal (ceCombSet 2) (ceX 2) γStar ℓStar ∧
      ∀ i, ℓStar i ≤ dualBoundM (ceX 2)) ∧
    ∃ (run : Alg1Run 5 (ceOracle 2) (ceX 2) (2 * Real.log (5 : ℝ) / (1 / 2 : ℝ)))
      (m : ℕ) (lamC : ceCombSet 2 → ℝ),
      run.optGapSucc m ≤ (1 / 2 : ℝ) / 2 ∧
      IsAlphaMetaroundingDist (ceCombSet 2) (1 + 1 / 2) (ceX 2) lamC := by
  have hB := ceOracle_isRelaxApprox 2
  have hx_rel := ceX_mem_ceRelaxSet (r := 2) (by omega)
  have hx_bnd : ∀ i, 0 < ceX 2 i ∧ ceX 2 i < 1 := fun i => ceX_pos_and_lt_one (by omega) i
  have hx_pos : ∀ i, 0 < ceX 2 i := fun i => (hx_bnd i).1
  have hC_bin := ceCombSet_subset_zero_one 2
  have hC_nn : ∀ c ∈ ceCombSet 2, ∀ i, 0 ≤ c i := fun c hc i => by
    rcases hC_bin c hc i with h | h <;> simp [h]
  obtain ⟨lam0, hlam0⟩ := exists_alphaMetarounding_of_relaxApprox hB hx_rel
  have hfeas : ∃ β₀ lam₀, IsPrimalFeasible (ceCombSet 2) (ceX 2) β₀ lam₀ :=
    ⟨1, lam0, isAlphaMetaroundingDist_iff_coord.mp hlam0⟩
  have hprop1 := proposition1_of_zero_one hC_bin (fun i => le_of_lt (hx_pos i))
    ⟨0, hx_pos 0⟩ hfeas
  have hlog_pos : 0 < Real.log (5 : ℝ) := Real.log_pos (by norm_num)
  have hη_pos : 0 < 2 * Real.log (5 : ℝ) / (1 / 2 : ℝ) := by positivity
  obtain ⟨run⟩ := exists_alg1Run (by omega) (ceOracle 2) hx_pos hη_pos
  let m : ℕ := max 1 (Nat.ceil
    (32 * (dualBoundM (ceX 2)) ^ 2 * (combDiam (ceCombSet 2)) ^ 2 *
      Real.log (5 : ℝ) / (1 / 2 : ℝ) ^ 2))
  have hm1 : 1 ≤ m := le_max_left _ _
  have hmK : 32 * (dualBoundM (ceX 2)) ^ 2 * (combDiam (ceCombSet 2)) ^ 2 *
      Real.log (5 : ℝ) / (1 / 2 : ℝ) ^ 2 ≤ (m : ℝ) + 1 := by
    have h1 : _ ≤ (m : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 _)
    linarith
  have hgap : run.optGapSucc m ≤ (1 / 2 : ℝ) / 2 :=
    repaired_theorem2_convergence (by omega) hB hC_nn hx_pos (by norm_num)
      (fun _ => by positivity) run hm1 hmK
  have hlem1 := lemma1_justification_of_le_one (by omega) hB hx_rel
    (fun i => le_of_lt (hx_pos i)) (fun i => le_of_lt (hx_bnd i).2)
    zero_le_one (by norm_num) hη_pos le_rfl run m hgap
  obtain ⟨_, lamC, hmeta, _⟩ :=
    lemma1_full_metarounding_of_all_pos hB hx_pos (fun _ => by positivity) run m hlem1
  exact ⟨ceCombSet_nonempty 2, hC_bin, ceCombSet_combDiam 2, hB, hx_rel, hx_bnd, hprop1,
    run, m, lamC, hgap, hmeta⟩

/-- Non-degenerate joint-hypothesis witness for the $x_i \ge 1$ ($M \le 1$, ERLPBoost-type)
special case `convergence_rate_of_ge_one`: $n = 3$, $\mathcal{C} = \{(2, 1, 0), (0, 1, 2)\} \subset
\mathbb{N}^3$, $x = (1, 1, 1) \in \mathrm{conv}(\mathcal{C})$, $\alpha = 1$, $\epsilon = 1 / 2$. -/
public theorem nonvacuity_ge_one_instance :
    let c₁ : Fin 3 → ℝ := ![2, 1, 0]
    let c₂ : Fin 3 → ℝ := ![0, 1, 2]
    let C : Finset (Fin 3 → ℝ) := {c₁, c₂}
    let relaxC : Set (Fin 3 → ℝ) := convexHull ℝ (C : Set (Fin 3 → ℝ))
    let B : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun ℓ => if c₁ ⬝ᵥ ℓ ≤ c₂ ⬝ᵥ ℓ then c₁ else c₂
    let x : Fin 3 → ℝ := ![1, 1, 1]
    IsRelaxApproxAlg (C : Set (Fin 3 → ℝ)) relaxC 1 B ∧
    x ∈ relaxC ∧ (∀ i, 1 ≤ x i) ∧
    ∃ run : Alg1Run 3 B x (2 * Real.log (3 : ℝ) / (1 / 2)),
      ∀ m : ℕ, 1 ≤ m →
        32 * (combDiam C) ^ 2 * Real.log (3 : ℝ) / (1 / 2 : ℝ) ^ 2 ≤ (m : ℝ) + 1 →
        run.optGapSucc m ≤ (1 / 2 : ℝ) / 2 := by
  classical
  dsimp only
  set c₁ : Fin 3 → ℝ := ![2, 1, 0]
  set c₂ : Fin 3 → ℝ := ![0, 1, 2]
  set C : Finset (Fin 3 → ℝ) := {c₁, c₂}
  set relaxC : Set (Fin 3 → ℝ) := convexHull ℝ (C : Set (Fin 3 → ℝ))
  set B : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun ℓ => if c₁ ⬝ᵥ ℓ ≤ c₂ ⬝ᵥ ℓ then c₁ else c₂
  set x : Fin 3 → ℝ := ![1, 1, 1]
  have hB : IsRelaxApproxAlg (C : Set (Fin 3 → ℝ)) relaxC 1 B := by
    refine ⟨convex_convexHull ℝ _, subset_convexHull ℝ _, fun ℓ _ => ?_⟩
    have hmem : B ℓ ∈ (C : Set (Fin 3 → ℝ)) := by dsimp [B]; split_ifs <;> simp [C]
    refine ⟨hmem, fun p hp => ?_⟩
    rw [one_mul]
    have hsub : (C : Set (Fin 3 → ℝ)) ⊆ {q : Fin 3 → ℝ | B ℓ ⬝ᵥ ℓ ≤ q ⬝ᵥ ℓ} := by
      intro q hq
      simp only [Finset.mem_coe, C, Finset.mem_insert, Finset.mem_singleton] at hq
      dsimp [B]
      split_ifs with h12
      · rcases hq with rfl | rfl
        · exact le_rfl
        · exact h12
      · rcases hq with rfl | rfl
        · exact le_of_not_ge h12
        · exact le_rfl
    have hconv : Convex ℝ {q : Fin 3 → ℝ | B ℓ ⬝ᵥ ℓ ≤ q ⬝ᵥ ℓ} := by
      intro q₁ hq₁ q₂ hq₂ a b ha hb hab
      change B ℓ ⬝ᵥ ℓ ≤ (a • q₁ + b • q₂) ⬝ᵥ ℓ
      rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      have h1 := mul_le_mul_of_nonneg_left hq₁ ha
      have h2 := mul_le_mul_of_nonneg_left hq₂ hb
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
  have hx_ge : ∀ i : Fin 3, 1 ≤ x i := fun i => by fin_cases i <;> norm_num [x]
  have hx_pos : ∀ i : Fin 3, 0 < x i := fun i => lt_of_lt_of_le zero_lt_one (hx_ge i)
  have hC_nn : ∀ c ∈ C, ∀ i : Fin 3, 0 ≤ c i := by
    intro c hc i
    simp only [C, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl <;> fin_cases i <;> norm_num [c₁, c₂]
  have hlog_pos : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  have hη_pos : 0 < 2 * Real.log (3 : ℝ) / (1 / 2 : ℝ) := by positivity
  obtain ⟨run⟩ := exists_alg1Run (by omega) B hx_pos hη_pos
  exact ⟨hB, hx_rel, hx_ge, run,
    (convergence_rate_of_ge_one (by omega) hB hC_nn hx_ge (by norm_num)
      (fun _ => by positivity) run).2⟩

end Papers.arxiv_2310_12629
