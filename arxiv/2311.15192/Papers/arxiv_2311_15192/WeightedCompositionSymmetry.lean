module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Taimur Rahman, "Complex
   symmetric weighted composition operators on the space $\mathcal{H}^2_2(\mathbb{D})$",
   arXiv:2311.15192, https://arxiv.org/abs/2311.15192. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.WeightedHardy.Operators
public import Papers.arxiv_2311_15192.CompositionOperators

/-!
# Complex Symmetric Weighted Composition Operators on $\mathcal{H}^2_2(\mathbb{D})$

Formalizes Theorem 3.4 (`\label{thm-3.4}`, Section 4, lines 328–421) of Molla Basir Ahamed and
Taimur Rahman, *Complex symmetric weighted composition operators on the space
$\mathcal{H}^2_2(\mathbb{D})$* (`arXiv:2311.15192`, `main.tex`):

1. **Symbol functions $p_{a_0}(z)$ and $q_{a_0}(z)$**:
   `h22SymbolP a₀ z = (2 / 243) * h22KernelSeries (a₀ * z)` and
   `h22SymbolQ a₀ z = (1 / 32) * z * deriv h22KernelSeries (a₀ * z)`, their power series
   representations, analyticity on `Metric.ball (0 : ℂ) 1`, and non-vanishing of `h22SymbolP a₀`
   on `Metric.ball (0 : ℂ) 1` when `a₀ ∈ Metric.ball (0 : ℂ) 1`.
2. **Necessity (`thm_3_4_necessity`)**: if $W_{\Psi, \phi}$ is bounded on
   $\mathcal{H}^2_2(\mathbb{D})$ and complex symmetric with conjugation $\mathcal{J}$
   (`h22SchwarzConj`), then $\Psi(z) = (3888 \Psi(0))\, p_{\phi(0)}(z)$ on $\mathbb{D}$, and for
   nonzero $\Psi$, $\phi(z) = \phi(0) + \phi'(0) \frac{q_{\phi(0)}(z)}{p_{\phi(0)}(z)}$.
3. **Converse rigidity and sufficiency (`thm_3_4_converse_only_if`, `thm_3_4_converse_if`)**: for
   $a_0, a_1 \in \mathbb{D}$ and $a_2 \in \mathbb{C} \setminus \{0\}$, the weighted composition
   operator with $\phi(z) = a_0 + a_1 \frac{q_{a_0}(z)}{p_{a_0}(z)}$ and $\Psi(z) = a_2 p_{a_0}(z)$
   is complex symmetric with conjugation $\mathcal{J}$ if and only if $a_0 = 0$ or $a_1 = 0$.
4. **Proof note (`erratum_thm_3_4_z3w_identity`)**: verifies that the $[z^3 w^1]$ Taylor
   coefficients on both sides of the kernel equation are identically equal for all $a_0, a_1$, so
   the rigidity conclusion $a_0 = 0 \lor a_1 = 0$ comes from higher mixed coefficients ($z^3 w^2$
   and $z^4 w^2$).

## Main declarations

* `Papers.arxiv_2311_15192.h22SymbolP`, `Papers.arxiv_2311_15192.h22SymbolQ`,
  `Papers.arxiv_2311_15192.h22SymbolP_eq_tsum`,
  `Papers.arxiv_2311_15192.h22SymbolQ_eq_tsum`,
  `Papers.arxiv_2311_15192.h22SymbolP_ne_zero`.
* `Papers.arxiv_2311_15192.thm_3_4_necessity`,
  `Papers.arxiv_2311_15192.thm_3_4_converse_only_if`,
  `Papers.arxiv_2311_15192.thm_3_4_converse_if`,
  `Papers.arxiv_2311_15192.erratum_thm_3_4_z3w_identity`.

## Source correspondence

* `main.tex` (Section 4, lines 328–421):
  - Theorem `\label{thm-3.4}` Part 1 (lines 330–338, 349–394): `h22SymbolP`, `h22SymbolQ`,
    `thm_3_4_necessity`.
  - Theorem `\label{thm-3.4}` Part 2 (lines 339–348, 396–421): `thm_3_4_converse_only_if`,
    `thm_3_4_converse_if`.

## Formalization Notes

* Proof of Theorem `\label{thm-3.4}` (`lines 412–419` of `arXiv:2311.15192`): comparing the
  coefficients of $z^3 w$ in Eq. `\eqref{Eq-3.10}` yields identical expressions on both sides
  (`erratum_thm_3_4_z3w_identity`, because the RHS expression in Eq. `\eqref{Eq-3.12}` omits the
  $n = 0, m = 3$ contribution). The theorem statement $a_0 = 0$ or $a_1 = 0$ remains valid and is
  proved in `thm_3_4_converse_only_if` from the $[z^3 w^2]$ and $[z^4 w^2]$ coefficients.
-/

@[expose] public section

noncomputable section

open Complex Filter Metric PaperLib Set Topology
open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2311_15192

/-! ### 1. Symbol Functions $p_{a_0}(z)$ and $q_{a_0}(z)$ -/

section SymbolFunctions

/-- Symbol function $p_{a_0}(z) = \frac{2}{243} \sum_{n=0}^\infty \frac{n+1}{(n+2)^5} a_0^n z^n$.
-/
def h22SymbolP (a₀ z : ℂ) : ℂ :=
  ((2 : ℂ) / 243) * h22KernelSeries (a₀ * z)

/-- Symbol function $q_{a_0}(z) = \frac{1}{32} \sum_{m=1}^\infty \frac{m(m+1)}{(m+2)^5}
a_0^{m-1} z^m$, expressed via `deriv h22KernelSeries`. -/
def h22SymbolQ (a₀ z : ℂ) : ℂ :=
  ((1 : ℂ) / 32) * (z * deriv h22KernelSeries (a₀ * z))

/-- Definitional expansion of `h22SymbolP`. -/
theorem h22SymbolP_def (a₀ z : ℂ) :
    h22SymbolP a₀ z = ((2 : ℂ) / 243) * h22KernelSeries (a₀ * z) := rfl

/-- Definitional expansion of `h22SymbolQ`. -/
theorem h22SymbolQ_def (a₀ z : ℂ) :
    h22SymbolQ a₀ z = ((1 : ℂ) / 32) * (z * deriv h22KernelSeries (a₀ * z)) := rfl

/-- Power series expansion of `h22SymbolP`. -/
theorem h22SymbolP_eq_tsum (a₀ z : ℂ) :
    h22SymbolP a₀ z =
      ((2 : ℂ) / 243) * ∑' n : ℕ, (((n : ℂ) + 1) / ((n : ℂ) + 2) ^ 5) * a₀ ^ n * z ^ n := by
  rw [h22SymbolP_def, h22KernelSeries_eq_tsum]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [mul_pow, mul_assoc]

/-- Power series expansion of `h22SymbolQ` for `a₀, z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem h22SymbolQ_eq_tsum {a₀ z : ℂ} (ha₀ : a₀ ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    h22SymbolQ a₀ z =
      ((1 : ℂ) / 32) *
        ∑' n : ℕ, ((((n : ℂ) + 1) * ((n : ℂ) + 2)) / ((n : ℂ) + 3) ^ 5) * a₀ ^ n * z ^ (n + 1) := by
  have ha₀z : a₀ * z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul]
    calc
      ‖a₀‖ * ‖z‖ ≤ 1 * ‖z‖ :=
        mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp ha₀).le (norm_nonneg _)
      _ = ‖z‖ := one_mul _
      _ < 1 := mem_ball_zero_iff.mp hz
  have hd := (isDiscWeight_h22Weight.hasDerivAt_weightedKernelSeries ha₀z).deriv
  rw [h22SymbolQ_def,
    show deriv h22KernelSeries = deriv (weightedKernelSeries h22Weight) from
      congrArg deriv (funext h22KernelSeries_def),
    hd, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun n ↦ ?_
  rw [h22Weight_def]
  push_cast
  rw [show (n : ℂ) + 1 + 1 = (n : ℂ) + 2 by ring,
    show (n : ℂ) + 1 + 2 = (n : ℂ) + 3 by ring, inv_div, mul_pow, pow_succ]
  ring

private lemma mul_mem_ball_of_mem_ball {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) : a * z ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul]
  calc
    ‖a‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right (mem_ball_zero_iff.mp ha).le (norm_nonneg _)
    _ = ‖z‖ := one_mul _
    _ < 1 := mem_ball_zero_iff.mp hz

private lemma differentiableOn_h22SymbolP {a₀ : ℂ} (ha₀ : a₀ ∈ ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (h22SymbolP a₀) (ball (0 : ℂ) 1) := by
  intro z hz
  have hd : DifferentiableAt ℂ h22KernelSeries (a₀ * z) :=
    isDiscWeight_h22Weight.differentiableOn_weightedKernelSeries.differentiableAt
      (isOpen_ball.mem_nhds (mul_mem_ball_of_mem_ball ha₀ hz))
  exact ((hd.comp z ((differentiableAt_const a₀).mul differentiableAt_id)).const_mul
    ((2 : ℂ) / 243)).differentiableWithinAt

private lemma differentiableOn_h22SymbolQ {a₀ : ℂ} (ha₀ : a₀ ∈ ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (h22SymbolQ a₀) (ball (0 : ℂ) 1) := by
  intro z hz
  have hd : DifferentiableAt ℂ (deriv h22KernelSeries) (a₀ * z) :=
    (isDiscWeight_h22Weight.differentiableOn_weightedKernelSeries.deriv
      isOpen_ball).differentiableAt
      (isOpen_ball.mem_nhds (mul_mem_ball_of_mem_ball ha₀ hz))
  have hcomp : DifferentiableAt ℂ (fun w : ℂ ↦ deriv h22KernelSeries (a₀ * w)) z :=
    hd.comp z ((differentiableAt_const a₀).mul differentiableAt_id)
  exact ((differentiableAt_id.mul hcomp).const_mul ((1 : ℂ) / 32)).differentiableWithinAt

/-- Non-vanishing of `h22SymbolP a₀ z` on `Metric.ball (0 : ℂ) 1` when `a₀ ∈ Metric.ball (0 : ℂ) 1`.
-/
theorem h22SymbolP_ne_zero {a₀ z : ℂ} (ha₀ : a₀ ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    h22SymbolP a₀ z ≠ 0 := by
  have hζ := mul_mem_ball_of_mem_ball ha₀ hz
  have hζ_le : ‖a₀ * z‖ ≤ 1 := (mem_ball_zero_iff.mp hζ).le
  have hsum := isDiscWeight_h22Weight.summable_weightedKernelSeries hζ
  have hsum_norm := isDiscWeight_h22Weight.summable_norm_weightedKernelSeries hζ
  have htail_norm :
      ‖∑' m : ℕ, ((h22Weight (m + 1) : ℂ)⁻¹) * (a₀ * z) ^ (m + 1)‖ ≤ (5 : ℝ) / 243 := by
    calc
      ‖∑' m : ℕ, ((h22Weight (m + 1) : ℂ)⁻¹) * (a₀ * z) ^ (m + 1)‖
          ≤ ∑' m : ℕ, ‖((h22Weight (m + 1) : ℂ)⁻¹) * (a₀ * z) ^ (m + 1)‖ :=
            norm_tsum_le_tsum_norm ((summable_nat_add_iff 1).mpr hsum_norm)
      _ ≤ ∑' m : ℕ, (h22Weight (m + 1))⁻¹ := by
            refine ((summable_nat_add_iff 1).mpr hsum_norm).tsum_le_tsum (fun m ↦ ?_)
              ((summable_nat_add_iff 1).mpr summable_inv_h22Weight)
            rw [norm_mul, norm_inv, Complex.norm_of_nonneg (h22Weight_nonneg _), norm_pow]
            exact mul_le_of_le_one_right (inv_nonneg.mpr (h22Weight_nonneg _))
              (pow_le_one₀ (norm_nonneg _) hζ_le)
      _ ≤ (5 : ℝ) / 243 := tsum_tail_inv_h22Weight_le
  have hker_ne : h22KernelSeries (a₀ * z) ≠ 0 := by
    intro h0
    rw [h22KernelSeries_def, Complex.weightedKernelSeries_def, hsum.tsum_eq_zero_add] at h0
    simp only [pow_zero, mul_one, h22Weight_zero] at h0
    have heq : (∑' m : ℕ, ((h22Weight (m + 1) : ℂ)⁻¹) * (a₀ * z) ^ (m + 1)) = -((32 : ℂ)⁻¹) :=
      eq_neg_of_add_eq_zero_right h0
    have hnorm_eq :
        ‖∑' m : ℕ, ((h22Weight (m + 1) : ℂ)⁻¹) * (a₀ * z) ^ (m + 1)‖ = (1 : ℝ) / 32 := by
      rw [heq, norm_neg, norm_inv, Complex.norm_ofNat]; norm_num
    linarith
  rw [h22SymbolP_def]
  exact mul_ne_zero (by norm_num) hker_ne

private lemma h22SymbolP_zero (a₀ : ℂ) : h22SymbolP a₀ 0 = (1 : ℂ) / 3888 := by
  rw [h22SymbolP_def, mul_zero, h22KernelSeries_def, Complex.weightedKernelSeries_zero,
    h22Weight_zero]
  norm_num

private lemma h22SymbolQ_zero (a₀ : ℂ) : h22SymbolQ a₀ 0 = 0 := by
  rw [h22SymbolQ_def, zero_mul, mul_zero]

private lemma iteratedDeriv_h22KernelSeries_zero (n : ℕ) :
    iteratedDeriv n h22KernelSeries 0 = (n.factorial : ℂ) * ((h22Weight n : ℂ)⁻¹) := by
  have hps := isDiscWeight_h22Weight.hasFPowerSeriesOnBall_weightedKernelSeries
  have hfac := hps.factorial_smul (1 : ℂ) n
  rw [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
    ← iteratedDeriv_eq_iteratedFDeriv] at hfac
  rw [show h22KernelSeries = weightedKernelSeries h22Weight from funext h22KernelSeries_def,
    ← hfac, nsmul_eq_mul]

private lemma iteratedDeriv_comp_const_mul {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    ∀ (k : ℕ) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      iteratedDeriv k (fun w : ℂ ↦ f (a * w)) z = a ^ k * iteratedDeriv k f (a * z)
  | 0, _, _ => by simp
  | k + 1, z, hz => by
    have haz : a * z ∈ ball (0 : ℂ) 1 := mul_mem_ball_of_mem_ball ha hz
    have hev : iteratedDeriv k (fun w : ℂ ↦ f (a * w)) =ᶠ[𝓝 z]
        fun w ↦ a ^ k * iteratedDeriv k f (a * w) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦
        iteratedDeriv_comp_const_mul hf ha k hw
    have hdk_on : ∀ m : ℕ, DifferentiableOn ℂ (iteratedDeriv m f) (ball (0 : ℂ) 1) := by
      intro m
      induction m with
      | zero => simpa using hf
      | succ m ihm => simpa [iteratedDeriv_succ] using ihm.deriv isOpen_ball
    have hdk : DifferentiableAt ℂ (iteratedDeriv k f) (a * z) :=
      (hdk_on k).differentiableAt (isOpen_ball.mem_nhds haz)
    have hmuld : DifferentiableAt ℂ (fun w : ℂ ↦ a * w) z :=
      (differentiableAt_const a).mul differentiableAt_id
    have hcomp_d : DifferentiableAt ℂ (fun w : ℂ ↦ iteratedDeriv k f (a * w)) z :=
      hdk.comp z hmuld
    rw [iteratedDeriv_succ, hev.deriv_eq, deriv_const_mul _ hcomp_d,
      show (fun w : ℂ ↦ iteratedDeriv k f (a * w)) =
        iteratedDeriv k f ∘ fun w : ℂ ↦ a * w from rfl,
      deriv_comp z hdk hmuld, deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one,
      ← iteratedDeriv_succ, pow_succ]
    ring

private lemma iteratedDeriv_h22SymbolP_zero {a₀ : ℂ} (ha₀ : a₀ ∈ ball (0 : ℂ) 1) (k : ℕ) :
    iteratedDeriv k (h22SymbolP a₀) 0 =
      ((2 : ℂ) / 243) * (k.factorial : ℂ) * ((h22Weight k : ℂ)⁻¹) * a₀ ^ k := by
  have heq : h22SymbolP a₀ = fun w : ℂ ↦ ((2 : ℂ) / 243) * h22KernelSeries (a₀ * w) := rfl
  rw [heq, iteratedDeriv_const_mul_field,
    show h22KernelSeries = weightedKernelSeries h22Weight from funext h22KernelSeries_def,
    iteratedDeriv_comp_const_mul isDiscWeight_h22Weight.differentiableOn_weightedKernelSeries
      ha₀ k (mem_ball_self zero_lt_one),
    mul_zero,
    ← show h22KernelSeries = weightedKernelSeries h22Weight from funext h22KernelSeries_def,
    iteratedDeriv_h22KernelSeries_zero]
  ring

private lemma iteratedDeriv_id_mul {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) :
    ∀ (k : ℕ) {z : ℂ}, z ∈ ball (0 : ℂ) 1 →
      iteratedDeriv (k + 1) (fun w : ℂ ↦ w * g w) z =
        z * iteratedDeriv (k + 1) g z + ((k : ℂ) + 1) * iteratedDeriv k g z
  | 0, z, hz => by
    have hgd : DifferentiableAt ℂ g z := hg.differentiableAt (isOpen_ball.mem_nhds hz)
    rw [iteratedDeriv_one, iteratedDeriv_one, iteratedDeriv_zero,
      show (fun w : ℂ ↦ w * g w) = id * g from rfl,
      deriv_mul differentiableAt_id hgd, deriv_id, id_eq, one_mul]
    push_cast; ring
  | k + 1, z, hz => by
    have hev : iteratedDeriv (k + 1) (fun w : ℂ ↦ w * g w) =ᶠ[𝓝 z]
        fun w ↦ w * iteratedDeriv (k + 1) g w + ((k : ℂ) + 1) * iteratedDeriv k g w :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦
        iteratedDeriv_id_mul hg k hw
    have hdk_on : ∀ m : ℕ, DifferentiableOn ℂ (iteratedDeriv m g) (ball (0 : ℂ) 1) := by
      intro m
      induction m with
      | zero => simpa using hg
      | succ m ihm => simpa [iteratedDeriv_succ] using ihm.deriv isOpen_ball
    have hd1 : DifferentiableAt ℂ (iteratedDeriv (k + 1) g) z :=
      (hdk_on (k + 1)).differentiableAt (isOpen_ball.mem_nhds hz)
    have hd0 : DifferentiableAt ℂ (iteratedDeriv k g) z :=
      (hdk_on k).differentiableAt (isOpen_ball.mem_nhds hz)
    rw [iteratedDeriv_succ, hev.deriv_eq,
      show (fun w : ℂ ↦ w * iteratedDeriv (k + 1) g w + ((k : ℂ) + 1) * iteratedDeriv k g w) =
        (id * iteratedDeriv (k + 1) g) +
        (fun w : ℂ ↦ ((k : ℂ) + 1) * iteratedDeriv k g w) from rfl,
      deriv_add (differentiableAt_id.mul hd1) (hd0.const_mul _),
      deriv_mul differentiableAt_id hd1, deriv_id, id_eq, one_mul,
      deriv_const_mul _ hd0, ← iteratedDeriv_succ, ← iteratedDeriv_succ]
    push_cast; ring

private lemma iteratedDeriv_h22SymbolQ_succ_zero {a₀ : ℂ} (ha₀ : a₀ ∈ ball (0 : ℂ) 1) (k : ℕ) :
    iteratedDeriv (k + 1) (h22SymbolQ a₀) 0 =
      ((1 : ℂ) / 32) * ((k + 1).factorial : ℂ) * ((k : ℂ) + 1) *
        ((h22Weight (k + 1) : ℂ)⁻¹) * a₀ ^ k := by
  have heq : h22SymbolQ a₀ =
      fun w : ℂ ↦ ((1 : ℂ) / 32) * (w * deriv h22KernelSeries (a₀ * w)) := rfl
  have hd_diff : DifferentiableOn ℂ (fun w : ℂ ↦ deriv h22KernelSeries (a₀ * w))
      (ball (0 : ℂ) 1) := by
    intro w hw
    have hd :=
      (isDiscWeight_h22Weight.differentiableOn_weightedKernelSeries.deriv
        isOpen_ball).differentiableAt
        (isOpen_ball.mem_nhds (mul_mem_ball_of_mem_ball ha₀ hw))
    exact (hd.comp w ((differentiableAt_const a₀).mul differentiableAt_id)).differentiableWithinAt
  rw [heq, iteratedDeriv_const_mul_field,
    iteratedDeriv_id_mul hd_diff k (mem_ball_self zero_lt_one), zero_mul, zero_add,
    show deriv h22KernelSeries = deriv (weightedKernelSeries h22Weight) from
      congrArg deriv (funext h22KernelSeries_def),
    iteratedDeriv_comp_const_mul
      (isDiscWeight_h22Weight.differentiableOn_weightedKernelSeries.deriv isOpen_ball)
      ha₀ k (mem_ball_self zero_lt_one),
    mul_zero]
  have hid : iteratedDeriv k (deriv (weightedKernelSeries h22Weight)) 0 =
      iteratedDeriv (k + 1) h22KernelSeries 0 := by
    rw [← iteratedDeriv_succ',
      show h22KernelSeries = weightedKernelSeries h22Weight from funext h22KernelSeries_def]
  rw [hid, iteratedDeriv_h22KernelSeries_zero]
  ring

end SymbolFunctions

/-! ### 2. Necessity for Complex Symmetric Weighted Composition Operators (Theorem 3.4, Part 1) -/

section WeightedCompositionNecessity

/-- Necessity in Theorem 3.4: if $\Psi : \mathbb{D} \to \mathbb{C}$ and
$\phi : \mathbb{D} \to \mathbb{D}$ are holomorphic and induce a bounded weighted composition
operator $W_{\Psi, \phi}$ on $\mathcal{H}^2_2(\mathbb{D})$ that is complex symmetric with
conjugation `h22SchwarzConj` ($\mathcal{J}$), then:
1. $\Psi(z) = (3888 \Psi(0))\,p_{\phi(0)}(z)$ for all $z \in \mathbb{D}$;
2. Whenever $\Psi$ is not identically zero on $\mathbb{D}$,
   $\phi(z) = \phi(0) + \phi'(0) \frac{q_{\phi(0)}(z)}{p_{\phi(0)}(z)}$ for all $z \in \mathbb{D}$.
-/
theorem thm_3_4_necessity {Ψ φ : ℂ → ℂ}
    (hφDiff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hmaps : ∀ f : H22Space, ∃ g : H22Space, ∀ z ∈ ball (0 : ℂ) 1, g z = Ψ z * f (φ z))
    (hsym : (WeightedHardySpace.weightedCompOp Ψ φ hφ hmaps).IsCSymmetric h22SchwarzConj) :
    (∀ z ∈ ball (0 : ℂ) 1, Ψ z = (3888 * Ψ 0) * h22SymbolP (φ 0) z) ∧
      ((∃ z ∈ ball (0 : ℂ) 1, Ψ z ≠ 0) →
        ∀ z ∈ ball (0 : ℂ) 1,
          φ z = φ 0 + deriv φ 0 * (h22SymbolQ (φ 0) z / h22SymbolP (φ 0) z)) := by
  rw [h22SchwarzConj_def] at hsym
  have hker :=
    (WeightedHardySpace.isCSymmetric_schwarzConj_weightedCompOp_iff Ψ φ hφ hmaps).mp hsym
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have ha₀_mem : φ 0 ∈ ball (0 : ℂ) 1 := hφ h0_mem
  have hΨ_eq : ∀ z ∈ ball (0 : ℂ) 1, Ψ z = (3888 * Ψ 0) * h22SymbolP (φ 0) z := by
    intro z hz
    have h0 := hker 0 h0_mem z hz
    rw [zero_mul, Complex.weightedKernelSeries_zero, h22Weight_zero] at h0
    rw [h22SymbolP_def]
    have hmul32 : Ψ z = 32 * Ψ 0 * h22KernelSeries (φ 0 * z) := by
      have h' : Ψ z * ((32 : ℂ)⁻¹) = Ψ 0 * h22KernelSeries (φ 0 * z) := h0
      calc
        Ψ z = (Ψ z * ((32 : ℂ)⁻¹)) * 32 := by ring
        _ = (Ψ 0 * h22KernelSeries (φ 0 * z)) * 32 := by rw [h']
        _ = 32 * Ψ 0 * h22KernelSeries (φ 0 * z) := by ring
    rw [hmul32]; ring
  refine ⟨hΨ_eq, ?_⟩
  rintro ⟨z₀, hz₀, hΨz₀⟩
  have hΨ0_ne : Ψ 0 ≠ 0 := by
    intro h0
    have hz₀_eq := hΨ_eq z₀ hz₀
    rw [h0, mul_zero, zero_mul] at hz₀_eq
    exact hΨz₀ hz₀_eq
  have hker_red : ∀ u ∈ ball (0 : ℂ) 1, ∀ z ∈ ball (0 : ℂ) 1,
      h22KernelSeries (φ 0 * z) * h22KernelSeries (u * φ z) =
        h22KernelSeries (φ 0 * u) * h22KernelSeries (φ u * z) := by
    intro u hu z hz
    have h1 := hker u hu z hz
    rw [hΨ_eq z hz, hΨ_eq u hu, h22SymbolP_def, h22SymbolP_def] at h1
    have hc_ne : (3888 * Ψ 0) * ((2 : ℂ) / 243) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hΨ0_ne) (by norm_num)
    have h1' : ((3888 * Ψ 0) * ((2 : ℂ) / 243)) *
        (h22KernelSeries (φ 0 * z) * h22KernelSeries (u * φ z)) =
        ((3888 * Ψ 0) * ((2 : ℂ) / 243)) *
        (h22KernelSeries (φ 0 * u) * h22KernelSeries (φ u * z)) := by
      calc
        ((3888 * Ψ 0) * ((2 : ℂ) / 243)) *
            (h22KernelSeries (φ 0 * z) * h22KernelSeries (u * φ z))
            = (3888 * Ψ 0 * (((2 : ℂ) / 243) * h22KernelSeries (φ 0 * z))) *
                h22KernelSeries (u * φ z) := by ring
        _ = (3888 * Ψ 0 * (((2 : ℂ) / 243) * h22KernelSeries (φ 0 * u))) *
                h22KernelSeries (φ u * z) := h1
        _ = ((3888 * Ψ 0) * ((2 : ℂ) / 243)) *
              (h22KernelSeries (φ 0 * u) * h22KernelSeries (φ u * z)) := by ring
    exact mul_left_cancel₀ hc_ne h1'
  intro z hz
  have hS_diff := isDiscWeight_h22Weight.differentiableOn_weightedKernelSeries
  have hφ0_diff : DifferentiableAt ℂ φ 0 := hφDiff.differentiableAt (isOpen_ball.mem_nhds h0_mem)
  have hS0_deriv : HasDerivAt h22KernelSeries ((2 : ℂ) / 243) 0 := by
    have hd := isDiscWeight_h22Weight.deriv_weightedKernelSeries_zero
    rw [h22Weight_def] at hd; norm_num at hd
    rw [show h22KernelSeries = weightedKernelSeries h22Weight from funext h22KernelSeries_def, ← hd]
    exact (hS_diff.differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasDerivAt
  have hS0_val : h22KernelSeries 0 = (1 : ℂ) / 32 := by
    rw [h22KernelSeries_def, Complex.weightedKernelSeries_zero, h22Weight_zero]; norm_num
  have hlhs : HasDerivAt (fun u : ℂ ↦ h22KernelSeries (φ 0 * z) * h22KernelSeries (u * φ z))
      (h22KernelSeries (φ 0 * z) * (((2 : ℂ) / 243) * φ z)) 0 := by
    have hmul : HasDerivAt (fun u : ℂ ↦ u * φ z) (φ z) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).mul_const (φ z)
    have hS0' : HasDerivAt h22KernelSeries ((2 : ℂ) / 243) (0 * φ z) := by
      rw [zero_mul]; exact hS0_deriv
    have hcomp : HasDerivAt (fun u : ℂ ↦ h22KernelSeries (u * φ z))
        (((2 : ℂ) / 243) * φ z) 0 :=
      hS0'.comp (0 : ℂ) hmul
    exact hcomp.const_mul _
  have hrhs : HasDerivAt (fun u : ℂ ↦ h22KernelSeries (φ 0 * u) * h22KernelSeries (φ u * z))
      ((((2 : ℂ) / 243) * φ 0) * h22KernelSeries (φ 0 * z) +
        ((1 : ℂ) / 32) * (deriv h22KernelSeries (φ 0 * z) * (deriv φ 0 * z))) 0 := by
    have h1 : HasDerivAt (fun u : ℂ ↦ h22KernelSeries (φ 0 * u)) (((2 : ℂ) / 243) * φ 0) 0 := by
      have hm : HasDerivAt (fun u : ℂ ↦ φ 0 * u) (φ 0) 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_mul (φ 0)
      have hS0' : HasDerivAt h22KernelSeries ((2 : ℂ) / 243) (φ 0 * 0) := by
        rw [mul_zero]; exact hS0_deriv
      exact hS0'.comp (0 : ℂ) hm
    have hS_a0z : DifferentiableAt ℂ h22KernelSeries (φ 0 * z) :=
      hS_diff.differentiableAt (isOpen_ball.mem_nhds (mul_mem_ball_of_mem_ball ha₀_mem hz))
    have h2 : HasDerivAt (fun u : ℂ ↦ h22KernelSeries (φ u * z))
        (deriv h22KernelSeries (φ 0 * z) * (deriv φ 0 * z)) 0 := by
      have hm : HasDerivAt (fun u : ℂ ↦ φ u * z) (deriv φ 0 * z) 0 :=
        hφ0_diff.hasDerivAt.mul_const z
      exact hS_a0z.hasDerivAt.comp (0 : ℂ) hm
    have hprod : HasDerivAt (fun u : ℂ ↦ h22KernelSeries (φ 0 * u) * h22KernelSeries (φ u * z))
        ((((2 : ℂ) / 243) * φ 0) * h22KernelSeries (φ 0 * z) +
          h22KernelSeries (φ 0 * 0) * (deriv h22KernelSeries (φ 0 * z) * (deriv φ 0 * z))) 0 :=
      h1.mul h2
    rw [mul_zero, hS0_val] at hprod
    exact hprod
  have hev : (fun u : ℂ ↦ h22KernelSeries (φ 0 * z) * h22KernelSeries (u * φ z)) =ᶠ[𝓝 (0 : ℂ)]
      fun u : ℂ ↦ h22KernelSeries (φ 0 * u) * h22KernelSeries (φ u * z) := by
    filter_upwards [isOpen_ball.mem_nhds h0_mem] with u hu
    exact hker_red u hu z hz
  have hderiv_eq := (hrhs.congr_of_eventuallyEq hev).unique hlhs
  have hp_ne : h22SymbolP (φ 0) z ≠ 0 := h22SymbolP_ne_zero ha₀_mem hz
  have hrel : h22SymbolP (φ 0) z * φ z =
      h22SymbolP (φ 0) z * φ 0 + deriv φ 0 * h22SymbolQ (φ 0) z := by
    rw [h22SymbolP_def, h22SymbolQ_def]
    calc
      (((2 : ℂ) / 243) * h22KernelSeries (φ 0 * z)) * φ z
          = h22KernelSeries (φ 0 * z) * (((2 : ℂ) / 243) * φ z) := by ring
      _ = (((2 : ℂ) / 243) * φ 0) * h22KernelSeries (φ 0 * z) +
            ((1 : ℂ) / 32) * (deriv h22KernelSeries (φ 0 * z) * (deriv φ 0 * z)) := hderiv_eq.symm
      _ = (((2 : ℂ) / 243) * h22KernelSeries (φ 0 * z)) * φ 0 +
            deriv φ 0 * (((1 : ℂ) / 32) * (z * deriv h22KernelSeries (φ 0 * z))) := by ring
  have hrel' : h22SymbolP (φ 0) z * (φ z - φ 0) = deriv φ 0 * h22SymbolQ (φ 0) z := by
    linear_combination hrel
  have hdiv : φ z - φ 0 = deriv φ 0 * (h22SymbolQ (φ 0) z / h22SymbolP (φ 0) z) := by
    rw [← mul_div_assoc]
    exact eq_div_of_mul_eq hp_ne (by rw [mul_comm]; exact hrel')
  exact sub_eq_iff_eq_add'.mp hdiv

end WeightedCompositionNecessity

/-! ### 3. Converse Rigidity and Sufficiency (Theorem 3.4, Part 2) -/

section WeightedCompositionConverse

private lemma h22SymbolP_eq_const_of_a0_zero (z : ℂ) :
    h22SymbolP 0 z = (1 : ℂ) / 3888 := by
  rw [h22SymbolP_def, zero_mul, h22KernelSeries_def, Complex.weightedKernelSeries_zero,
    h22Weight_zero]
  norm_num

private lemma h22SymbolQ_eq_linear_of_a0_zero (z : ℂ) :
    h22SymbolQ 0 z = ((1 : ℂ) / 3888) * z := by
  have hd := isDiscWeight_h22Weight.deriv_weightedKernelSeries_zero
  rw [h22Weight_def] at hd; norm_num at hd
  rw [h22SymbolQ_def, zero_mul,
    show deriv h22KernelSeries 0 = deriv (weightedKernelSeries h22Weight) 0 from
      congrArg (fun f ↦ deriv f 0) (funext h22KernelSeries_def),
    hd]
  ring

private lemma kernelElem_conj_mem_h22 {a₀ : ℂ} (ha₀ : a₀ ∈ ball (0 : ℂ) 1) :
    ∃ K : H22Space, ∀ z ∈ ball (0 : ℂ) 1, K z = h22KernelSeries (a₀ * z) := by
  have hsa₀ : star a₀ ∈ ball (0 : ℂ) 1 := by simpa using ha₀
  refine ⟨h22Kernel (star a₀) hsa₀, fun z hz ↦ ?_⟩
  rw [h22Kernel_apply_of_mem hsa₀ hz, star_star]

/-- Sufficiency in Theorem 3.4: for $a_0, a_1 \in \mathbb{D}$ and
$a_2 \in \mathbb{C}$, if $a_0 = 0$ or $a_1 = 0$, then the symbols
$\phi(z) = a_0 + a_1 \frac{q_{a_0}(z)}{p_{a_0}(z)}$ and $\Psi(z) = a_2 p_{a_0}(z)$ satisfy
$\phi(\mathbb{D}) \subseteq \mathbb{D}$, induce a bounded weighted composition operator
$W_{\Psi, \phi}$ on $\mathcal{H}^2_2(\mathbb{D})$, and $W_{\Psi, \phi}$ is complex symmetric
with conjugation `h22SchwarzConj` ($\mathcal{J}$). -/
theorem thm_3_4_converse_if {a₀ a₁ : ℂ} (ha₀ : a₀ ∈ ball (0 : ℂ) 1) (ha₁ : a₁ ∈ ball (0 : ℂ) 1)
    (a₂ : ℂ) (hzero : a₀ = 0 ∨ a₁ = 0) :
    let φ : ℂ → ℂ := fun z ↦ a₀ + a₁ * (h22SymbolQ a₀ z / h22SymbolP a₀ z)
    let Ψ : ℂ → ℂ := fun z ↦ a₂ * h22SymbolP a₀ z
    ∃ (hφ : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
      (hmaps : ∀ f : H22Space, ∃ g : H22Space, ∀ z ∈ ball (0 : ℂ) 1, g z = Ψ z * f (φ z)),
      (WeightedHardySpace.weightedCompOp Ψ φ hφ hmaps).IsCSymmetric h22SchwarzConj := by
  intro φ Ψ
  rcases hzero with rfl | rfl
  · have hφ_eq : ∀ z : ℂ, φ z = a₁ * z := fun z ↦ by
      dsimp only [φ]
      rw [h22SymbolP_eq_const_of_a0_zero, h22SymbolQ_eq_linear_of_a0_zero]
      field_simp
      ring
    have hΨ_eq : ∀ z : ℂ, Ψ z = a₂ / 3888 := fun z ↦ by
      dsimp only [Ψ]
      rw [h22SymbolP_eq_const_of_a0_zero]
      ring
    have hφ : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun z hz ↦ by
      rw [hφ_eq z]
      exact mul_mem_ball_of_mem_ball ha₁ hz
    have hmaps : ∀ f : H22Space, ∃ g : H22Space, ∀ z ∈ ball (0 : ℂ) 1, g z = Ψ z * f (φ z) :=
      fun f ↦ ⟨(a₂ / 3888) • h22DilationCompOp a₁ ha₁ f, fun z hz ↦ by
        rw [WeightedHardySpace.smul_apply (a₂ / 3888) _ z,
          h22DilationCompOp_apply_of_mem a₁ ha₁ f hz, hΨ_eq z, hφ_eq z]⟩
    refine ⟨hφ, hmaps, ?_⟩
    rw [h22SchwarzConj_def, WeightedHardySpace.isCSymmetric_schwarzConj_weightedCompOp_iff]
    intro u hu z hz
    rw [hΨ_eq z, hΨ_eq u, hφ_eq z, hφ_eq u,
      show u * (a₁ * z) = a₁ * u * z by ring]
  · have hφ_eq : ∀ z : ℂ, φ z = a₀ := fun z ↦ by dsimp only [φ]; ring
    have hφ : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun z _ ↦ by
      rw [hφ_eq z]; exact ha₀
    obtain ⟨K, hK⟩ := kernelElem_conj_mem_h22 ha₀
    have hmaps : ∀ f : H22Space, ∃ g : H22Space, ∀ z ∈ ball (0 : ℂ) 1, g z = Ψ z * f (φ z) :=
      fun f ↦ ⟨(a₂ * ((2 : ℂ) / 243) * f a₀) • K, fun z hz ↦ by
        dsimp only [Ψ]
        rw [WeightedHardySpace.smul_apply _ K z, hK z hz,
          h22SymbolP_def, hφ_eq z]
        ring⟩
    refine ⟨hφ, hmaps, ?_⟩
    rw [h22SchwarzConj_def, WeightedHardySpace.isCSymmetric_schwarzConj_weightedCompOp_iff]
    intro u hu z hz
    dsimp only [Ψ]
    rw [h22SymbolP_def, h22SymbolP_def, hφ_eq z, hφ_eq u,
      show u * a₀ = a₀ * u by ring,
      show h22KernelSeries (a₀ * z) = weightedKernelSeries h22Weight (a₀ * z) from
        h22KernelSeries_def _,
      show h22KernelSeries (a₀ * u) = weightedKernelSeries h22Weight (a₀ * u) from
        h22KernelSeries_def _]
    ring

private lemma iteratedDeriv_comp_self_zero {g f : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    (hf0 : f 0 = 0) :
    iteratedDeriv 0 (fun z ↦ g (f z)) 0 = g 0 ∧
    iteratedDeriv 1 (fun z ↦ g (f z)) 0 = deriv g 0 * deriv f 0 ∧
    iteratedDeriv 2 (fun z ↦ g (f z)) 0 =
      iteratedDeriv 2 g 0 * (deriv f 0) ^ 2 + deriv g 0 * iteratedDeriv 2 f 0 ∧
    iteratedDeriv 3 (fun z ↦ g (f z)) 0 =
      iteratedDeriv 3 g 0 * (deriv f 0) ^ 3 +
        3 * iteratedDeriv 2 g 0 * deriv f 0 * iteratedDeriv 2 f 0 +
        deriv g 0 * iteratedDeriv 3 f 0 := by
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hf_cont : ContinuousAt f 0 :=
    (hf.differentiableAt (isOpen_ball.mem_nhds h0_mem)).continuousAt
  have hU : ∀ᶠ z in 𝓝 (0 : ℂ), f z ∈ ball (0 : ℂ) 1 :=
    hf_cont.eventually (by rw [hf0]; exact isOpen_ball.mem_nhds h0_mem)
  have hdg_on : ∀ m : ℕ, DifferentiableOn ℂ (iteratedDeriv m g) (ball (0 : ℂ) 1) := by
    intro m; induction m with
    | zero => simpa using hg
    | succ m ihm => simpa [iteratedDeriv_succ] using ihm.deriv isOpen_ball
  have hdf_on : ∀ m : ℕ, DifferentiableOn ℂ (iteratedDeriv m f) (ball (0 : ℂ) 1) := by
    intro m; induction m with
    | zero => simpa using hf
    | succ m ihm => simpa [iteratedDeriv_succ] using ihm.deriv isOpen_ball
  have hd1_ev : deriv (fun z ↦ g (f z)) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ deriv g (f z) * deriv f z := by
    filter_upwards [hU, isOpen_ball.mem_nhds h0_mem] with z hfz hz
    have hgz := (hdg_on 0).differentiableAt (isOpen_ball.mem_nhds hfz)
    have hfz_d := (hdf_on 0).differentiableAt (isOpen_ball.mem_nhds hz)
    simpa [Function.comp_def] using (hgz.hasDerivAt.comp z hfz_d.hasDerivAt).deriv
  have hd2_ev : iteratedDeriv 2 (fun z ↦ g (f z)) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ iteratedDeriv 2 g (f z) * (deriv f z) ^ 2 +
        deriv g (f z) * iteratedDeriv 2 f z := by
    filter_upwards [hU, isOpen_ball.mem_nhds h0_mem] with z hfz hz
    have hdg1 := (hdg_on 1).differentiableAt (isOpen_ball.mem_nhds hfz)
    have hdg0 := (hdg_on 0).differentiableAt (isOpen_ball.mem_nhds hfz)
    have hdf1 := (hdf_on 1).differentiableAt (isOpen_ball.mem_nhds hz)
    have hdf0 := (hdf_on 0).differentiableAt (isOpen_ball.mem_nhds hz)
    have hev_z : deriv (fun w ↦ g (f w)) =ᶠ[𝓝 z] fun w ↦ deriv g (f w) * deriv f w := by
      filter_upwards [(hf.differentiableAt (isOpen_ball.mem_nhds hz)).continuousAt.eventually
          (isOpen_ball.mem_nhds hfz),
        isOpen_ball.mem_nhds hz] with w hfw hw
      have hgw := (hdg_on 0).differentiableAt (isOpen_ball.mem_nhds hfw)
      have hfw_d := (hdf_on 0).differentiableAt (isOpen_ball.mem_nhds hw)
      simpa [Function.comp_def] using (hgw.hasDerivAt.comp w hfw_d.hasDerivAt).deriv
    have hcomp_d : DifferentiableAt ℂ (fun w ↦ deriv g (f w)) z := by
      simpa [Function.comp_def, iteratedDeriv_one] using
        (hdg1.hasDerivAt.comp z hdf0.hasDerivAt).differentiableAt
    have hd_f_d : DifferentiableAt ℂ (deriv f) z := by
      simpa [iteratedDeriv_one] using hdf1
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero, hev_z.deriv_eq,
      deriv_fun_mul hcomp_d hd_f_d]
    have hc1 : deriv (fun w ↦ deriv g (f w)) z = iteratedDeriv 2 g (f z) * deriv f z := by
      have h := (hdg1.hasDerivAt.comp z hdf0.hasDerivAt).deriv
      simpa [Function.comp_def, iteratedDeriv_succ, iteratedDeriv_one] using h
    have hc2 : deriv (fun w ↦ deriv f w) z = iteratedDeriv 2 f z := by
      simp [iteratedDeriv_succ]
    rw [hc1, hc2]; ring
  refine ⟨by simp [iteratedDeriv_zero, hf0], ?_, ?_, ?_⟩
  · rw [iteratedDeriv_one, hd1_ev.eq_of_nhds, hf0]
  · rw [hd2_ev.eq_of_nhds, hf0]
  · have hdg2 := (hdg_on 2).differentiableAt (isOpen_ball.mem_nhds h0_mem)
    have hdg1 := (hdg_on 1).differentiableAt (isOpen_ball.mem_nhds h0_mem)
    have hdf2 := (hdf_on 2).differentiableAt (isOpen_ball.mem_nhds h0_mem)
    have hdf1 := (hdf_on 1).differentiableAt (isOpen_ball.mem_nhds h0_mem)
    have hdf0 := (hdf_on 0).differentiableAt (isOpen_ball.mem_nhds h0_mem)
    have hf0_d : DifferentiableAt ℂ f 0 := by
      rwa [iteratedDeriv_zero] at hdf0
    have hdg2_at : DifferentiableAt ℂ (iteratedDeriv 2 g) (f 0) := by rwa [hf0]
    have hdg1_at : DifferentiableAt ℂ (deriv g) (f 0) := by
      rw [hf0]; rwa [iteratedDeriv_one] at hdg1
    have hcomp2 : DifferentiableAt ℂ (fun w ↦ iteratedDeriv 2 g (f w)) 0 :=
      (hdg2_at.hasDerivAt.comp (0 : ℂ) hf0_d.hasDerivAt).differentiableAt
    have hcomp1 : DifferentiableAt ℂ (fun w ↦ deriv g (f w)) 0 :=
      (hdg1_at.hasDerivAt.comp (0 : ℂ) hf0_d.hasDerivAt).differentiableAt
    have hdf1' : DifferentiableAt ℂ (deriv f) 0 := by
      rwa [iteratedDeriv_one] at hdf1
    have hdf2' : DifferentiableAt ℂ (iteratedDeriv 2 f) 0 := hdf2
    rw [iteratedDeriv_succ, hd2_ev.deriv_eq,
      show (fun z ↦ iteratedDeriv 2 g (f z) * deriv f z ^ 2 + deriv g (f z) * iteratedDeriv 2 f z) =
        ((fun w ↦ iteratedDeriv 2 g (f w)) * deriv f ^ 2) +
        ((fun w ↦ deriv g (f w)) * iteratedDeriv 2 f) from rfl,
      deriv_add (hcomp2.mul (hdf1'.pow 2)) (hcomp1.mul hdf2'),
      deriv_mul hcomp2 (hdf1'.pow 2),
      deriv_mul hcomp1 hdf2']
    have hc1 : deriv (fun w ↦ iteratedDeriv 2 g (f w)) 0 =
        iteratedDeriv 3 g 0 * deriv f 0 := by
      have h := (hdg2_at.hasDerivAt.comp (0 : ℂ) hf0_d.hasDerivAt).deriv
      simpa [Function.comp_def, hf0, iteratedDeriv_succ] using h
    have hc2 : deriv (deriv f ^ 2) 0 = 2 * deriv f 0 * iteratedDeriv 2 f 0 := by
      have h := (hdf1'.hasDerivAt.pow 2).deriv
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using h
    have hc3 : deriv (fun w ↦ deriv g (f w)) 0 = iteratedDeriv 2 g 0 * deriv f 0 := by
      have h := (hdg1_at.hasDerivAt.comp (0 : ℂ) hf0_d.hasDerivAt).deriv
      simpa [Function.comp_def, hf0, iteratedDeriv_succ, iteratedDeriv_one] using h
    have hc4 : deriv (fun w ↦ iteratedDeriv 2 f w) 0 = iteratedDeriv 3 f 0 := by
      simp [iteratedDeriv_succ]
    rw [hc1, hc2, hc3, hc4, Pi.pow_apply, hf0]; ring

private lemma phi_derivs_at_zero {a₀ a₁ : ℂ} (ha₀ : a₀ ∈ ball (0 : ℂ) 1)
    {φ : ℂ → ℂ} (hφDiff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hφ_def : ∀ z ∈ ball (0 : ℂ) 1,
      φ z = a₀ + a₁ * (h22SymbolQ a₀ z / h22SymbolP a₀ z)) :
    φ 0 = a₀ ∧
    deriv φ 0 = a₁ ∧
    iteratedDeriv 2 φ 0 = ((111611 : ℂ) / 124416) * a₀ * a₁ ∧
    iteratedDeriv 3 φ 0 = ((1503837019 : ℂ) / 984150000) * a₀ ^ 2 * a₁ := by
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hp_diff := differentiableOn_h22SymbolP ha₀
  have hq_diff := differentiableOn_h22SymbolQ ha₀
  have hrel_ev : (fun z : ℂ ↦ h22SymbolP a₀ z * φ z) =ᶠ[𝓝 (0 : ℂ)]
      fun z : ℂ ↦ a₀ * h22SymbolP a₀ z + a₁ * h22SymbolQ a₀ z := by
    filter_upwards [isOpen_ball.mem_nhds h0_mem] with z hz
    rw [hφ_def z hz, mul_add, mul_comm (h22SymbolP a₀ z) a₀, ← mul_assoc,
      mul_comm (h22SymbolP a₀ z) a₁, mul_assoc,
      mul_div_cancel₀ _ (h22SymbolP_ne_zero ha₀ hz)]
  have hp0 : h22SymbolP a₀ 0 = (1 : ℂ) / 3888 := h22SymbolP_zero a₀
  have hq0 : h22SymbolQ a₀ 0 = 0 := h22SymbolQ_zero a₀
  have hp1 : iteratedDeriv 1 (h22SymbolP a₀) 0 = ((4 : ℂ) / 59049) * a₀ := by
    rw [iteratedDeriv_h22SymbolP_zero ha₀ 1, h22Weight_def]; norm_num
  have hq1 : iteratedDeriv 1 (h22SymbolQ a₀) 0 = (1 : ℂ) / 3888 := by
    have h := iteratedDeriv_h22SymbolQ_succ_zero ha₀ 0
    rw [h22Weight_def] at h; norm_num at h; rwa [iteratedDeriv_one]
  have hp2 : iteratedDeriv 2 (h22SymbolP a₀) 0 = ((1 : ℂ) / 20736) * a₀ ^ 2 := by
    rw [iteratedDeriv_h22SymbolP_zero ha₀ 2, h22Weight_def]; norm_num
  have hq2 : iteratedDeriv 2 (h22SymbolQ a₀) 0 = ((3 : ℂ) / 8192) * a₀ := by
    have h := iteratedDeriv_h22SymbolQ_succ_zero ha₀ 1
    rw [h22Weight_def] at h; norm_num at h; simpa using h
  have hp3 : iteratedDeriv 3 (h22SymbolP a₀) 0 = ((16 : ℂ) / 253125) * a₀ ^ 3 := by
    rw [iteratedDeriv_h22SymbolP_zero ha₀ 3, h22Weight_def]; norm_num
  have hq3 : iteratedDeriv 3 (h22SymbolQ a₀) 0 = ((9 : ℂ) / 12500) * a₀ ^ 2 := by
    have h := iteratedDeriv_h22SymbolQ_succ_zero ha₀ 2
    rw [h22Weight_def] at h; norm_num at h; exact h
  have hφ0 : φ 0 = a₀ := by
    have h0 := hrel_ev.eq_of_nhds
    rw [hp0, hq0] at h0
    linear_combination 3888 * h0
  have hp_c : ∀ m : ℕ, ContDiffAt ℂ m (h22SymbolP a₀) 0 := fun m ↦
    (hp_diff.analyticOnNhd isOpen_ball 0 h0_mem).contDiffAt.of_le le_top
  have hq_c : ∀ m : ℕ, ContDiffAt ℂ m (h22SymbolQ a₀) 0 := fun m ↦
    (hq_diff.analyticOnNhd isOpen_ball 0 h0_mem).contDiffAt.of_le le_top
  have hφ_c : ∀ m : ℕ, ContDiffAt ℂ m φ 0 := fun m ↦
    (hφDiff.analyticOnNhd isOpen_ball 0 h0_mem).contDiffAt.of_le le_top
  have hd1 := hrel_ev.iteratedDeriv_eq 1
  rw [show (fun z : ℂ ↦ h22SymbolP a₀ z * φ z) = h22SymbolP a₀ * φ from rfl,
    iteratedDeriv_mul (hp_c 1) (hφ_c 1),
    show (fun z : ℂ ↦ a₀ * h22SymbolP a₀ z + a₁ * h22SymbolQ a₀ z) =
      (fun z ↦ a₀ * h22SymbolP a₀ z) + (fun z ↦ a₁ * h22SymbolQ a₀ z) from rfl,
    iteratedDeriv_add (contDiffAt_const.mul (hp_c 1)) (contDiffAt_const.mul (hq_c 1)),
    Finset.sum_range_succ, Finset.sum_range_one,
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_zero, iteratedDeriv_zero, hp0, hp1, hq1, hφ0] at hd1
  simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, tsub_zero] at hd1
  have hφ1 : iteratedDeriv 1 φ 0 = a₁ := by linear_combination 3888 * hd1
  have hd2 := hrel_ev.iteratedDeriv_eq 2
  rw [show (fun z : ℂ ↦ h22SymbolP a₀ z * φ z) = h22SymbolP a₀ * φ from rfl,
    iteratedDeriv_mul (hp_c 2) (hφ_c 2),
    show (fun z : ℂ ↦ a₀ * h22SymbolP a₀ z + a₁ * h22SymbolQ a₀ z) =
      (fun z ↦ a₀ * h22SymbolP a₀ z) + (fun z ↦ a₁ * h22SymbolQ a₀ z) from rfl,
    iteratedDeriv_add (contDiffAt_const.mul (hp_c 2)) (contDiffAt_const.mul (hq_c 2)),
    Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_zero, iteratedDeriv_zero, hp0, hp1, hp2, hq2, hφ0, hφ1] at hd2
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one,
    Nat.cast_ofNat, one_mul, tsub_zero] at hd2
  have hφ2 : iteratedDeriv 2 φ 0 = ((111611 : ℂ) / 124416) * a₀ * a₁ := by
    linear_combination 3888 * hd2
  have hd3 := hrel_ev.iteratedDeriv_eq 3
  rw [show (fun z : ℂ ↦ h22SymbolP a₀ z * φ z) = h22SymbolP a₀ * φ from rfl,
    iteratedDeriv_mul (hp_c 3) (hφ_c 3),
    show (fun z : ℂ ↦ a₀ * h22SymbolP a₀ z + a₁ * h22SymbolQ a₀ z) =
      (fun z ↦ a₀ * h22SymbolP a₀ z) + (fun z ↦ a₁ * h22SymbolQ a₀ z) from rfl,
    iteratedDeriv_add (contDiffAt_const.mul (hp_c 3)) (contDiffAt_const.mul (hq_c 3)),
    Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field, iteratedDeriv_zero, iteratedDeriv_zero,
    hp0, hp1, hp2, hp3, hq3, hφ0, hφ1, hφ2] at hd3
  have h32 : Nat.choose 3 2 = 3 := by decide
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self,
    h32, Nat.cast_one, Nat.cast_ofNat, one_mul, tsub_zero] at hd3
  have hφ3 : iteratedDeriv 3 φ 0 = ((1503837019 : ℂ) / 984150000) * a₀ ^ 2 * a₁ := by
    linear_combination 3888 * hd3
  rw [iteratedDeriv_one] at hφ1
  exact ⟨hφ0, hφ1, hφ2, hφ3⟩

/-- Verification of the proof note on Theorem 3.4: for
$\phi(z) = a_0 + a_1 \frac{q_{a_0}(z)}{p_{a_0}(z)}$ and $\Psi(z) = a_2 p_{a_0}(z)$, the
$[z^3 w^1]$ mixed derivatives at $(0, 0)$ of both sides of the kernel equation
$\Psi(z) S(w \phi(z)) = \Psi(w) S(\phi(w) z)$ are identically equal for all
$a_0, a_1 \in \mathbb{D}$. -/
theorem erratum_thm_3_4_z3w_identity {a₀ a₁ : ℂ} (ha₀ : a₀ ∈ ball (0 : ℂ) 1) (a₂ : ℂ) :
    let φ : ℂ → ℂ := fun z ↦ a₀ + a₁ * (h22SymbolQ a₀ z / h22SymbolP a₀ z)
    let Ψ : ℂ → ℂ := fun z ↦ a₂ * h22SymbolP a₀ z
    iteratedDeriv 3 (fun z ↦ deriv (fun w ↦ Ψ z * h22KernelSeries (w * φ z)) 0) 0 =
      iteratedDeriv 3 (fun z ↦ deriv (fun w ↦ Ψ w * h22KernelSeries (φ w * z)) 0) 0 := by
  intro φ Ψ
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hS_diff := isDiscWeight_h22Weight.differentiableOn_weightedKernelSeries
  have hp_diff := differentiableOn_h22SymbolP ha₀
  have hq_diff := differentiableOn_h22SymbolQ ha₀
  have hφDiff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1) := by
    intro z hz
    exact ((differentiableAt_const a₀).add ((differentiableAt_const a₁).mul
      ((hq_diff.differentiableAt (isOpen_ball.mem_nhds hz)).div
        (hp_diff.differentiableAt (isOpen_ball.mem_nhds hz))
        (h22SymbolP_ne_zero ha₀ hz)))).differentiableWithinAt
  obtain ⟨hφ0, hφ1, _, _⟩ := phi_derivs_at_zero ha₀ hφDiff fun _ _ ↦ rfl
  have hS0_deriv : HasDerivAt h22KernelSeries ((2 : ℂ) / 243) 0 := by
    have hd := isDiscWeight_h22Weight.deriv_weightedKernelSeries_zero
    rw [h22Weight_def] at hd; norm_num at hd
    rw [show h22KernelSeries = weightedKernelSeries h22Weight from funext h22KernelSeries_def, ← hd]
    exact (hS_diff.differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasDerivAt
  have hlhs_fn : (fun z : ℂ ↦ deriv (fun w ↦ Ψ z * h22KernelSeries (w * φ z)) 0) =
      fun z ↦ a₂ * ((2 : ℂ) / 243) * (h22SymbolP a₀ z * φ z) := by
    funext z
    have hmul : HasDerivAt (fun w : ℂ ↦ w * φ z) (φ z) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).mul_const (φ z)
    have hS0' : HasDerivAt h22KernelSeries ((2 : ℂ) / 243) (0 * φ z) := by
      simpa using hS0_deriv
    have hcomp : HasDerivAt (fun w ↦ Ψ z * h22KernelSeries (w * φ z))
        (Ψ z * (((2 : ℂ) / 243) * φ z)) 0 :=
      (hS0'.comp (0 : ℂ) hmul).const_mul (Ψ z)
    rw [hcomp.deriv]; dsimp only [Ψ]; ring
  have hrhs_fn : ∀ z ∈ ball (0 : ℂ) 1,
      deriv (fun w ↦ Ψ w * h22KernelSeries (φ w * z)) 0 =
        a₂ * ((2 : ℂ) / 243) * (a₀ * h22SymbolP a₀ z + a₁ * h22SymbolQ a₀ z) := by
    intro z hz
    have hΨ0_d : HasDerivAt Ψ (a₂ * deriv (h22SymbolP a₀) 0) 0 :=
      ((hp_diff.differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasDerivAt).const_mul a₂
    have hS_a0z : DifferentiableAt ℂ h22KernelSeries (a₀ * z) :=
      hS_diff.differentiableAt (isOpen_ball.mem_nhds (mul_mem_ball_of_mem_ball ha₀ hz))
    have hφ0_d : HasDerivAt φ a₁ 0 := by
      simpa [hφ1] using (hφDiff.differentiableAt (isOpen_ball.mem_nhds h0_mem)).hasDerivAt
    have hS_a0z' : HasDerivAt h22KernelSeries (deriv h22KernelSeries (a₀ * z)) (φ 0 * z) := by
      simpa [hφ0] using hS_a0z.hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ ↦ h22KernelSeries (φ w * z))
        (deriv h22KernelSeries (a₀ * z) * (a₁ * z)) 0 :=
      hS_a0z'.comp (0 : ℂ) (hφ0_d.mul_const z)
    have hprod := hΨ0_d.mul h2
    rw [show (fun w : ℂ ↦ Ψ w * h22KernelSeries (φ w * z)) =
      Ψ * fun w : ℂ ↦ h22KernelSeries (φ w * z) from rfl, hprod.deriv]
    have hp1_val : deriv (h22SymbolP a₀) 0 = ((4 : ℂ) / 59049) * a₀ := by
      have h := iteratedDeriv_h22SymbolP_zero ha₀ 1
      rw [iteratedDeriv_one, h22Weight_def] at h; norm_num at h; exact h
    dsimp only [Ψ]
    rw [hφ0, h22SymbolP_zero a₀, hp1_val, h22SymbolP_def, h22SymbolQ_def]
    ring
  have hrhs_ev : (fun z : ℂ ↦ deriv (fun w ↦ Ψ w * h22KernelSeries (φ w * z)) 0) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ a₂ * ((2 : ℂ) / 243) * (a₀ * h22SymbolP a₀ z + a₁ * h22SymbolQ a₀ z) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds h0_mem) hrhs_fn
  have hprod_ev : (fun z : ℂ ↦ h22SymbolP a₀ z * φ z) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ a₀ * h22SymbolP a₀ z + a₁ * h22SymbolQ a₀ z := by
    filter_upwards [isOpen_ball.mem_nhds h0_mem] with z hz
    dsimp only [φ]
    rw [mul_add, mul_comm (h22SymbolP a₀ z) a₀, ← mul_assoc,
      mul_comm (h22SymbolP a₀ z) a₁, mul_assoc,
      mul_div_cancel₀ _ (h22SymbolP_ne_zero ha₀ hz)]
  rw [hlhs_fn, hrhs_ev.iteratedDeriv_eq 3]
  have hprod_mul_ev : (fun z : ℂ ↦ a₂ * ((2 : ℂ) / 243) * (h22SymbolP a₀ z * φ z)) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ a₂ * ((2 : ℂ) / 243) * (a₀ * h22SymbolP a₀ z + a₁ * h22SymbolQ a₀ z) :=
    hprod_ev.mono fun z hz ↦ by dsimp only at hz ⊢; rw [hz]
  exact hprod_mul_ev.iteratedDeriv_eq 3

/-- Converse rigidity in Theorem 3.4: for $a_0, a_1 \in \mathbb{D}$ and
$a_2 \in \mathbb{C} \setminus \{0\}$, if $\phi(z) = a_0 + a_1 \frac{q_{a_0}(z)}{p_{a_0}(z)}$ maps
$\mathbb{D}$ into $\mathbb{D}$ and $\Psi(z) = a_2 p_{a_0}(z)$ induces a bounded weighted
composition operator $W_{\Psi, \phi}$ on $\mathcal{H}^2_2(\mathbb{D})$ that is complex symmetric
with conjugation `h22SchwarzConj` ($\mathcal{J}$), then $a_0 = 0$ or $a_1 = 0$. -/
theorem thm_3_4_converse_only_if {a₀ a₁ : ℂ} (ha₀ : a₀ ∈ ball (0 : ℂ) 1)
    {a₂ : ℂ} (ha₂ : a₂ ≠ 0) :
    let φ : ℂ → ℂ := fun z ↦ a₀ + a₁ * (h22SymbolQ a₀ z / h22SymbolP a₀ z)
    let Ψ : ℂ → ℂ := fun z ↦ a₂ * h22SymbolP a₀ z
    ∀ (hφ : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
      (hmaps : ∀ f : H22Space, ∃ g : H22Space, ∀ z ∈ ball (0 : ℂ) 1, g z = Ψ z * f (φ z)),
      (WeightedHardySpace.weightedCompOp Ψ φ hφ hmaps).IsCSymmetric h22SchwarzConj →
        a₀ = 0 ∨ a₁ = 0 := by
  intro φ Ψ hφ hmaps hsym
  by_contra hne
  rw [not_or] at hne
  obtain ⟨ha₀_ne, ha₁_ne⟩ := hne
  rw [h22SchwarzConj_def] at hsym
  have hker :=
    (WeightedHardySpace.isCSymmetric_schwarzConj_weightedCompOp_iff Ψ φ hφ hmaps).mp hsym
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hS_diff : DifferentiableOn ℂ h22KernelSeries (ball (0 : ℂ) 1) := by
    rw [show h22KernelSeries = weightedKernelSeries h22Weight from funext h22KernelSeries_def]
    exact isDiscWeight_h22Weight.differentiableOn_weightedKernelSeries
  have hp_diff := differentiableOn_h22SymbolP ha₀
  have hq_diff := differentiableOn_h22SymbolQ ha₀
  have hφDiff : DifferentiableOn ℂ φ (ball (0 : ℂ) 1) := by
    intro z hz
    exact ((differentiableAt_const a₀).add ((differentiableAt_const a₁).mul
      ((hq_diff.differentiableAt (isOpen_ball.mem_nhds hz)).div
        (hp_diff.differentiableAt (isOpen_ball.mem_nhds hz))
        (h22SymbolP_ne_zero ha₀ hz)))).differentiableWithinAt
  obtain ⟨hφ0, hφ1, hφ2, hφ3⟩ := phi_derivs_at_zero ha₀ hφDiff fun _ _ ↦ rfl
  have hker_red : ∀ u ∈ ball (0 : ℂ) 1, ∀ z ∈ ball (0 : ℂ) 1,
      h22KernelSeries (a₀ * z) * h22KernelSeries (u * φ z) =
        h22KernelSeries (a₀ * u) * h22KernelSeries (φ u * z) := by
    intro u hu z hz
    have h1 := hker u hu z hz
    dsimp only [Ψ] at h1
    rw [h22SymbolP_def, h22SymbolP_def] at h1
    have hc_ne : a₂ * ((2 : ℂ) / 243) ≠ 0 := mul_ne_zero ha₂ (by norm_num)
    have h1' : (a₂ * ((2 : ℂ) / 243)) *
        (h22KernelSeries (a₀ * z) * h22KernelSeries (u * φ z)) =
        (a₂ * ((2 : ℂ) / 243)) *
        (h22KernelSeries (a₀ * u) * h22KernelSeries (φ u * z)) := by
      calc
        (a₂ * ((2 : ℂ) / 243)) *
            (h22KernelSeries (a₀ * z) * h22KernelSeries (u * φ z))
            = (a₂ * (((2 : ℂ) / 243) * h22KernelSeries (a₀ * z))) *
                h22KernelSeries (u * φ z) := by ring
        _ = (a₂ * (((2 : ℂ) / 243) * h22KernelSeries (a₀ * u))) *
                h22KernelSeries (φ u * z) := h1
        _ = (a₂ * ((2 : ℂ) / 243)) *
              (h22KernelSeries (a₀ * u) * h22KernelSeries (φ u * z)) := by ring
    exact mul_left_cancel₀ hc_ne h1'
  have hS_d1 : iteratedDeriv 1 h22KernelSeries 0 = (2 : ℂ) / 243 := by
    rw [iteratedDeriv_h22KernelSeries_zero, h22Weight_def]; norm_num
  have hS_d2 : iteratedDeriv 2 h22KernelSeries 0 = (3 : ℂ) / 512 := by
    rw [iteratedDeriv_h22KernelSeries_zero, h22Weight_def]; norm_num
  have hS_d3 : iteratedDeriv 3 h22KernelSeries 0 = (24 : ℂ) / 3125 := by
    rw [iteratedDeriv_h22KernelSeries_zero, h22Weight_def]; norm_num
  have hS_d4 : iteratedDeriv 4 h22KernelSeries 0 = (5 : ℂ) / 324 := by
    rw [iteratedDeriv_h22KernelSeries_zero, h22Weight_def]; norm_num
  -- Equate second u-derivatives at u = 0 for all z ∈ ball 0 1
  have hu2_eq : ∀ z ∈ ball (0 : ℂ) 1,
      ((3 : ℂ) / 512) * h22KernelSeries (a₀ * z) * (φ z) ^ 2 =
        ((3 : ℂ) / 512) * a₀ ^ 2 * h22KernelSeries (a₀ * z) +
          ((4 : ℂ) / 243) * a₀ * a₁ * (z * deriv h22KernelSeries (a₀ * z)) +
          ((1 : ℂ) / 32) * (a₁ ^ 2 * (z ^ 2 * iteratedDeriv 2 h22KernelSeries (a₀ * z)) +
            ((111611 : ℂ) / 124416) * a₀ * a₁ * (z * deriv h22KernelSeries (a₀ * z))) := by
    intro z hz
    have hφz_mem : φ z ∈ ball (0 : ℂ) 1 := hφ hz
    have hL_d2 : iteratedDeriv 2
        (fun u : ℂ ↦ h22KernelSeries (a₀ * z) * h22KernelSeries (u * φ z)) 0 =
        ((3 : ℂ) / 512) * h22KernelSeries (a₀ * z) * (φ z) ^ 2 := by
      rw [iteratedDeriv_const_mul_field]
      have hcomm : (fun u : ℂ ↦ h22KernelSeries (u * φ z)) =
          fun u : ℂ ↦ h22KernelSeries (φ z * u) := funext fun u ↦ by rw [mul_comm]
      rw [hcomm, iteratedDeriv_comp_const_mul hS_diff hφz_mem 2 h0_mem, mul_zero, hS_d2]
      ring
    have hSa_c : ContDiffAt ℂ 2 (fun u : ℂ ↦ h22KernelSeries (a₀ * u)) 0 := by
      have hd : DifferentiableOn ℂ (fun u : ℂ ↦ h22KernelSeries (a₀ * u)) (ball (0 : ℂ) 1) :=
        fun u hu ↦ ((hS_diff.differentiableAt
          (isOpen_ball.mem_nhds (mul_mem_ball_of_mem_ball ha₀ hu))).comp u
          ((differentiableAt_const a₀).mul differentiableAt_id)).differentiableWithinAt
      exact (hd.analyticOnNhd isOpen_ball 0 h0_mem).contDiffAt.of_le le_top
    have hSφ_c : ContDiffAt ℂ 2 (fun u : ℂ ↦ h22KernelSeries (φ u * z)) 0 := by
      have hd : DifferentiableOn ℂ (fun u : ℂ ↦ h22KernelSeries (φ u * z)) (ball (0 : ℂ) 1) :=
        fun u hu ↦ ((hS_diff.differentiableAt
          (isOpen_ball.mem_nhds (mul_mem_ball_of_mem_ball (hφ hu) hz))).comp u
          ((hφDiff.differentiableAt (isOpen_ball.mem_nhds hu)).mul_const z)).differentiableWithinAt
      exact (hd.analyticOnNhd isOpen_ball 0 h0_mem).contDiffAt.of_le le_top
    have hR_d2 : iteratedDeriv 2
        (fun u : ℂ ↦ h22KernelSeries (a₀ * u) * h22KernelSeries (φ u * z)) 0 =
        ((3 : ℂ) / 512) * a₀ ^ 2 * h22KernelSeries (a₀ * z) +
          ((4 : ℂ) / 243) * a₀ * a₁ * (z * deriv h22KernelSeries (a₀ * z)) +
          ((1 : ℂ) / 32) * (a₁ ^ 2 * (z ^ 2 * iteratedDeriv 2 h22KernelSeries (a₀ * z)) +
            ((111611 : ℂ) / 124416) * a₀ * a₁ * (z * deriv h22KernelSeries (a₀ * z))) := by
      rw [show (fun u : ℂ ↦ h22KernelSeries (a₀ * u) * h22KernelSeries (φ u * z)) =
          (fun u : ℂ ↦ h22KernelSeries (a₀ * u)) * fun u : ℂ ↦ h22KernelSeries (φ u * z) from rfl,
        iteratedDeriv_mul hSa_c hSφ_c, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one]
      simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one,
        Nat.cast_ofNat, one_mul, tsub_zero, tsub_self, show 2 - 1 = 1 by omega,
        iteratedDeriv_zero]
      have hA0 : h22KernelSeries (a₀ * 0) = (1 : ℂ) / 32 := by
        rw [mul_zero, h22KernelSeries_def, Complex.weightedKernelSeries_zero, h22Weight_zero]
        norm_num
      have hA1 : iteratedDeriv 1 (fun u : ℂ ↦ h22KernelSeries (a₀ * u)) 0 =
          ((2 : ℂ) / 243) * a₀ := by
        rw [iteratedDeriv_comp_const_mul hS_diff ha₀ 1 h0_mem, mul_zero, hS_d1]; ring
      have hA2 : iteratedDeriv 2 (fun u : ℂ ↦ h22KernelSeries (a₀ * u)) 0 =
          ((3 : ℂ) / 512) * a₀ ^ 2 := by
        rw [iteratedDeriv_comp_const_mul hS_diff ha₀ 2 h0_mem, mul_zero, hS_d2]; ring
      have hS_a0z_d1 : DifferentiableAt ℂ (deriv h22KernelSeries) (a₀ * z) :=
        (hS_diff.deriv isOpen_ball).differentiableAt
          (isOpen_ball.mem_nhds (mul_mem_ball_of_mem_ball ha₀ hz))
      have hφ0_d0 : DifferentiableAt ℂ φ 0 := hφDiff.differentiableAt (isOpen_ball.mem_nhds h0_mem)
      have hφ0_d1 : DifferentiableAt ℂ (deriv φ) 0 :=
        (hφDiff.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds h0_mem)
      have hB1_ev : deriv (fun u : ℂ ↦ h22KernelSeries (φ u * z)) =ᶠ[𝓝 (0 : ℂ)]
          fun u : ℂ ↦ deriv h22KernelSeries (φ u * z) * (deriv φ u * z) := by
        have hcont : ContinuousAt φ 0 := hφ0_d0.continuousAt
        filter_upwards [hcont.eventually (isOpen_ball.mem_nhds (by rw [hφ0]; exact ha₀)),
          isOpen_ball.mem_nhds h0_mem] with u hφu hu
        have hSu := hS_diff.differentiableAt
          (isOpen_ball.mem_nhds (mul_mem_ball_of_mem_ball hφu hz))
        have hφu_d := hφDiff.differentiableAt (isOpen_ball.mem_nhds hu)
        simpa [Function.comp_def] using (hSu.hasDerivAt.comp u (hφu_d.mul_const z).hasDerivAt).deriv
      have hB1 : iteratedDeriv 1 (fun u : ℂ ↦ h22KernelSeries (φ u * z)) 0 =
          a₁ * (z * deriv h22KernelSeries (a₀ * z)) := by
        rw [iteratedDeriv_one, hB1_ev.eq_of_nhds, hφ0, hφ1]; ring
      have hB2 : iteratedDeriv 2 (fun u : ℂ ↦ h22KernelSeries (φ u * z)) 0 =
          a₁ ^ 2 * (z ^ 2 * iteratedDeriv 2 h22KernelSeries (a₀ * z)) +
            ((111611 : ℂ) / 124416) * a₀ * a₁ * (z * deriv h22KernelSeries (a₀ * z)) := by
        have hcomp_d : DifferentiableAt ℂ (fun u : ℂ ↦ deriv h22KernelSeries (φ u * z)) 0 := by
          have hS' : HasDerivAt (deriv h22KernelSeries)
              (deriv (deriv h22KernelSeries) (a₀ * z)) (φ 0 * z) := by
            simpa [hφ0] using hS_a0z_d1.hasDerivAt
          exact (hS'.comp (0 : ℂ) (hφ0_d0.hasDerivAt.mul_const z)).differentiableAt
        rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero, hB1_ev.deriv_eq,
          deriv_fun_mul hcomp_d (hφ0_d1.mul_const z)]
        have hc1 : deriv (fun u : ℂ ↦ deriv h22KernelSeries (φ u * z)) 0 =
            iteratedDeriv 2 h22KernelSeries (a₀ * z) * (a₁ * z) := by
          have hS' : HasDerivAt (deriv h22KernelSeries)
              (deriv (deriv h22KernelSeries) (a₀ * z)) (φ 0 * z) := by
            simpa [hφ0] using hS_a0z_d1.hasDerivAt
          have h := (hS'.comp (0 : ℂ) (hφ0_d0.hasDerivAt.mul_const z)).deriv
          simpa [Function.comp_def, hφ1, iteratedDeriv_succ, iteratedDeriv_one] using h
        have hc2 : deriv (fun u : ℂ ↦ deriv φ u * z) 0 =
            (((111611 : ℂ) / 124416) * a₀ * a₁) * z := by
          have h := (hφ0_d1.hasDerivAt.mul_const z).deriv
          have h2 : deriv (deriv φ) 0 = ((111611 : ℂ) / 124416) * a₀ * a₁ := by
            simpa [iteratedDeriv_succ, iteratedDeriv_one] using hφ2
          rw [h, h2]
        rw [hc1, hc2, hφ0, hφ1]; ring
      rw [hA0, hA1, hA2, hB1, hB2, hφ0]; ring
    have hev_u : (fun u : ℂ ↦ h22KernelSeries (a₀ * z) * h22KernelSeries (u * φ z)) =ᶠ[𝓝 (0 : ℂ)]
        fun u : ℂ ↦ h22KernelSeries (a₀ * u) * h22KernelSeries (φ u * z) := by
      filter_upwards [isOpen_ball.mem_nhds h0_mem] with u hu
      exact hker_red u hu z hz
    rw [← hL_d2, ← hR_d2]
    exact hev_u.iteratedDeriv_eq 2
  -- Extract z^3 and z^4 coefficients of hu2_eq at z = 0
  have hu2_ev :
      (fun z : ℂ ↦ ((3 : ℂ) / 512) * h22KernelSeries (a₀ * z) * (φ z) ^ 2) =ᶠ[𝓝 (0 : ℂ)]
      fun z : ℂ ↦
        ((3 : ℂ) / 512) * a₀ ^ 2 * h22KernelSeries (a₀ * z) +
          (((4 : ℂ) / 243) + ((1 : ℂ) / 32) * ((111611 : ℂ) / 124416)) * a₀ * a₁ *
            (z * deriv h22KernelSeries (a₀ * z)) +
          ((1 : ℂ) / 32) * a₁ ^ 2 * (z ^ 2 * iteratedDeriv 2 h22KernelSeries (a₀ * z)) := by
    filter_upwards [isOpen_ball.mem_nhds h0_mem] with z hz
    rw [hu2_eq z hz]; ring
  let S0 : ℂ → ℂ := fun z ↦ h22KernelSeries (a₀ * z)
  let S1 : ℂ → ℂ := fun z ↦ deriv h22KernelSeries (a₀ * z)
  let S2 : ℂ → ℂ := fun z ↦ iteratedDeriv 2 h22KernelSeries (a₀ * z)
  have hS0_diff : DifferentiableOn ℂ S0 (ball (0 : ℂ) 1) := fun z hz ↦
    ((hS_diff.differentiableAt
      (isOpen_ball.mem_nhds (mul_mem_ball_of_mem_ball ha₀ hz))).comp z
      ((differentiableAt_const a₀).mul differentiableAt_id)).differentiableWithinAt
  have hS1_diff : DifferentiableOn ℂ S1 (ball (0 : ℂ) 1) := fun z hz ↦
    (((hS_diff.deriv isOpen_ball).differentiableAt
      (isOpen_ball.mem_nhds (mul_mem_ball_of_mem_ball ha₀ hz))).comp z
      ((differentiableAt_const a₀).mul differentiableAt_id)).differentiableWithinAt
  have hS2_on : DifferentiableOn ℂ (iteratedDeriv 2 h22KernelSeries) (ball (0 : ℂ) 1) := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
    exact (hS_diff.deriv isOpen_ball).deriv isOpen_ball
  have hS2_diff : DifferentiableOn ℂ S2 (ball (0 : ℂ) 1) := fun z hz ↦
    ((hS2_on.differentiableAt
      (isOpen_ball.mem_nhds (mul_mem_ball_of_mem_ball ha₀ hz))).comp z
      ((differentiableAt_const a₀).mul differentiableAt_id)).differentiableWithinAt
  have hS0_d : ∀ k : ℕ, iteratedDeriv k S0 0 =
      (k.factorial : ℂ) * ((h22Weight k : ℂ)⁻¹) * a₀ ^ k := fun k ↦ by
    dsimp only [S0]
    rw [iteratedDeriv_comp_const_mul hS_diff ha₀ k h0_mem, mul_zero,
      iteratedDeriv_h22KernelSeries_zero]
    ring
  have hS1_d : ∀ k : ℕ, iteratedDeriv k S1 0 =
      ((k + 1).factorial : ℂ) * ((h22Weight (k + 1) : ℂ)⁻¹) * a₀ ^ k := fun k ↦ by
    dsimp only [S1]
    rw [iteratedDeriv_comp_const_mul (hS_diff.deriv isOpen_ball) ha₀ k h0_mem, mul_zero,
      ← iteratedDeriv_succ', iteratedDeriv_h22KernelSeries_zero]
    ring
  have hS2_d : ∀ k : ℕ, iteratedDeriv k S2 0 =
      ((k + 2).factorial : ℂ) * ((h22Weight (k + 2) : ℂ)⁻¹) * a₀ ^ k := fun k ↦ by
    dsimp only [S2]
    rw [iteratedDeriv_comp_const_mul hS2_on ha₀ k h0_mem, mul_zero]
    have hid : iteratedDeriv k (iteratedDeriv 2 h22KernelSeries) 0 =
        iteratedDeriv (k + 2) h22KernelSeries 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero,
        ← iteratedDeriv_succ', ← iteratedDeriv_succ']
    rw [hid, iteratedDeriv_h22KernelSeries_zero]; ring
  have hφ_c : ∀ m : ℕ, ContDiffAt ℂ m φ 0 := fun m ↦
    (hφDiff.analyticOnNhd isOpen_ball 0 h0_mem).contDiffAt.of_le le_top
  have hφsq_diff : DifferentiableOn ℂ (fun z : ℂ ↦ (φ z) ^ 2) (ball (0 : ℂ) 1) :=
    fun z hz ↦ ((hφDiff.differentiableAt (isOpen_ball.mem_nhds hz)).pow 2).differentiableWithinAt
  have hφsq_c : ∀ m : ℕ, ContDiffAt ℂ m (fun z : ℂ ↦ (φ z) ^ 2) 0 := fun m ↦
    (hφsq_diff.analyticOnNhd isOpen_ball 0 h0_mem).contDiffAt.of_le le_top
  have hS0_c : ∀ m : ℕ, ContDiffAt ℂ m S0 0 := fun m ↦
    (hS0_diff.analyticOnNhd isOpen_ball 0 h0_mem).contDiffAt.of_le le_top
  have hφsq_d :
      (fun z : ℂ ↦ (φ z) ^ 2) 0 = a₀ ^ 2 ∧
      iteratedDeriv 1 (fun z : ℂ ↦ (φ z) ^ 2) 0 = 2 * a₀ * a₁ ∧
      iteratedDeriv 2 (fun z : ℂ ↦ (φ z) ^ 2) 0 =
        2 * a₁ ^ 2 + ((111611 : ℂ) / 62208) * a₀ ^ 2 * a₁ ∧
      iteratedDeriv 3 (fun z : ℂ ↦ (φ z) ^ 2) 0 =
        ((111611 : ℂ) / 20736) * a₀ * a₁ ^ 2 +
          ((1503837019 : ℂ) / 492075000) * a₀ ^ 3 * a₁ := by
    refine ⟨by simp [hφ0], ?_, ?_, ?_⟩
    · rw [show (fun z : ℂ ↦ (φ z) ^ 2) = φ * φ from funext fun _ ↦ sq _,
        iteratedDeriv_mul (hφ_c 1) (hφ_c 1), Finset.sum_range_succ, Finset.sum_range_one]
      simp [iteratedDeriv_one, hφ0, hφ1]; ring
    · rw [show (fun z : ℂ ↦ (φ z) ^ 2) = φ * φ from funext fun _ ↦ sq _,
        iteratedDeriv_mul (hφ_c 2) (hφ_c 2), Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one]
      simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one,
        Nat.cast_ofNat, one_mul, tsub_zero, tsub_self, show 2 - 1 = 1 by omega,
        iteratedDeriv_zero, iteratedDeriv_one, hφ0, hφ1, hφ2]
      ring
    · rw [show (fun z : ℂ ↦ (φ z) ^ 2) = φ * φ from funext fun _ ↦ sq _,
        iteratedDeriv_mul (hφ_c 3) (hφ_c 3), Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self,
        show Nat.choose 3 2 = 3 by norm_num, Nat.cast_one, Nat.cast_ofNat, one_mul,
        tsub_zero, tsub_self, show 3 - 1 = 2 by omega, show 3 - 2 = 1 by omega,
        iteratedDeriv_zero, iteratedDeriv_one, hφ0, hφ1, hφ2, hφ3]
      ring
  have hS0_0 : S0 0 = (1 : ℂ) / 32 := by
    have h := hS0_d 0; rw [iteratedDeriv_zero, h22Weight_zero] at h; norm_num at h; exact h
  have hS0_1 : iteratedDeriv 1 S0 0 = ((2 : ℂ) / 243) * a₀ := by
    have h := hS0_d 1; rw [h22Weight_def] at h; norm_num at h; rwa [iteratedDeriv_one]
  have hS0_2 : iteratedDeriv 2 S0 0 = ((3 : ℂ) / 512) * a₀ ^ 2 := by
    have h := hS0_d 2; rw [h22Weight_def] at h; norm_num at h; exact h
  have hS0_3 : iteratedDeriv 3 S0 0 = ((24 : ℂ) / 3125) * a₀ ^ 3 := by
    have h := hS0_d 3; rw [h22Weight_def] at h; norm_num at h; exact h
  have hS1_2 : iteratedDeriv 2 S1 0 = ((24 : ℂ) / 3125) * a₀ ^ 2 := by
    have h := hS1_d 2; rw [h22Weight_def] at h; norm_num at h; exact h
  have hS2_1 : iteratedDeriv 1 S2 0 = ((24 : ℂ) / 3125) * a₀ := by
    have h := hS2_d 1; rw [h22Weight_def] at h; norm_num at h; rwa [iteratedDeriv_one]
  have hzS1_3 : iteratedDeriv 3 (fun z : ℂ ↦ z * S1 z) 0 = ((72 : ℂ) / 3125) * a₀ ^ 2 := by
    rw [iteratedDeriv_id_mul hS1_diff 2 h0_mem, zero_mul, zero_add, hS1_2]; ring
  have hz2S2_diff : DifferentiableOn ℂ (fun z : ℂ ↦ z * S2 z) (ball (0 : ℂ) 1) := fun z hz ↦
    (differentiableAt_id.mul
      (hS2_diff.differentiableAt (isOpen_ball.mem_nhds hz))).differentiableWithinAt
  have hz2S2_3 : iteratedDeriv 3 (fun z : ℂ ↦ z ^ 2 * S2 z) 0 = ((144 : ℂ) / 3125) * a₀ := by
    have heq : (fun z : ℂ ↦ z ^ 2 * S2 z) = fun z ↦ z * (z * S2 z) := funext fun z ↦ by ring
    rw [heq, iteratedDeriv_id_mul hz2S2_diff 2 h0_mem, zero_mul, zero_add,
      iteratedDeriv_id_mul hS2_diff 1 h0_mem, zero_mul, zero_add, hS2_1]
    ring
  -- Evaluate iteratedDeriv 3 of hu2_ev at 0 (the [z^3 w^2] coefficient)
  have h32 : Nat.choose 3 2 = 3 := by decide
  have heq3 := hu2_ev.iteratedDeriv_eq 3
  rw [show (fun z : ℂ ↦ ((3 : ℂ) / 512) * h22KernelSeries (a₀ * z) * (φ z) ^ 2) =
      fun z : ℂ ↦ ((3 : ℂ) / 512) * (S0 z * (φ z) ^ 2) from funext fun _ ↦ mul_assoc _ _ _,
    iteratedDeriv_const_mul_field,
    show (fun z : ℂ ↦ S0 z * (φ z) ^ 2) = S0 * fun z : ℂ ↦ (φ z) ^ 2 from rfl,
    iteratedDeriv_mul (hS0_c 3) (hφsq_c 3),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    at heq3
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self,
    h32, Nat.cast_one, Nat.cast_ofNat, one_mul,
    tsub_zero, tsub_self, show 3 - 1 = 2 by omega, show 3 - 2 = 1 by omega,
    iteratedDeriv_zero, hS0_0, hS0_1, hS0_2, hS0_3,
    hφsq_d.1, hφsq_d.2.1, hφsq_d.2.2.1, hφsq_d.2.2.2] at heq3
  have hrhs3 : iteratedDeriv 3
      (fun z : ℂ ↦
        ((3 : ℂ) / 512) * a₀ ^ 2 * S0 z +
          (((4 : ℂ) / 243) + ((1 : ℂ) / 32) * ((111611 : ℂ) / 124416)) * a₀ * a₁ * (z * S1 z) +
          ((1 : ℂ) / 32) * a₁ ^ 2 * (z ^ 2 * S2 z)) 0 =
      ((3 : ℂ) / 512) * a₀ ^ 2 * (((24 : ℂ) / 3125) * a₀ ^ 3) +
        (((4 : ℂ) / 243) + ((1 : ℂ) / 32) * ((111611 : ℂ) / 124416)) * a₀ * a₁ *
          (((72 : ℂ) / 3125) * a₀ ^ 2) +
        ((1 : ℂ) / 32) * a₁ ^ 2 * (((144 : ℂ) / 3125) * a₀) := by
    have hc1 : ContDiffAt ℂ 3 (fun z : ℂ ↦ ((3 : ℂ) / 512) * a₀ ^ 2 * S0 z) 0 :=
      contDiffAt_const.mul (hS0_c 3)
    have hc2 : ContDiffAt ℂ 3
        (fun z : ℂ ↦ (((4 : ℂ) / 243) + ((1 : ℂ) / 32) * ((111611 : ℂ) / 124416)) * a₀ * a₁ *
          (z * S1 z)) 0 := by
      have hd : DifferentiableOn ℂ (fun z : ℂ ↦ z * S1 z) (ball (0 : ℂ) 1) := fun z hz ↦
        (differentiableAt_id.mul
          (hS1_diff.differentiableAt (isOpen_ball.mem_nhds hz))).differentiableWithinAt
      exact contDiffAt_const.mul ((hd.analyticOnNhd isOpen_ball 0 h0_mem).contDiffAt.of_le le_top)
    have hc3 : ContDiffAt ℂ 3
        (fun z : ℂ ↦ ((1 : ℂ) / 32) * a₁ ^ 2 * (z ^ 2 * S2 z)) 0 := by
      have hd : DifferentiableOn ℂ (fun z : ℂ ↦ z ^ 2 * S2 z) (ball (0 : ℂ) 1) := fun z hz ↦
        ((differentiableAt_id.pow 2).mul
          (hS2_diff.differentiableAt (isOpen_ball.mem_nhds hz))).differentiableWithinAt
      exact contDiffAt_const.mul ((hd.analyticOnNhd isOpen_ball 0 h0_mem).contDiffAt.of_le le_top)
    rw [show (fun z : ℂ ↦
        ((3 : ℂ) / 512) * a₀ ^ 2 * S0 z +
          (((4 : ℂ) / 243) + ((1 : ℂ) / 32) * ((111611 : ℂ) / 124416)) * a₀ * a₁ * (z * S1 z) +
          ((1 : ℂ) / 32) * a₁ ^ 2 * (z ^ 2 * S2 z)) =
        (fun z : ℂ ↦ ((3 : ℂ) / 512) * a₀ ^ 2 * S0 z +
          (((4 : ℂ) / 243) + ((1 : ℂ) / 32) * ((111611 : ℂ) / 124416)) * a₀ * a₁ *
            (z * S1 z)) +
        (fun z : ℂ ↦ ((1 : ℂ) / 32) * a₁ ^ 2 * (z ^ 2 * S2 z)) from rfl,
      iteratedDeriv_add (hc1.add hc2) hc3,
      show (fun x : ℂ ↦ ((3 : ℂ) / 512) * a₀ ^ 2 * S0 x +
        (((4 : ℂ) / 243) + ((1 : ℂ) / 32) * ((111611 : ℂ) / 124416)) * a₀ * a₁ * (x * S1 x)) =
        (fun z : ℂ ↦ ((3 : ℂ) / 512) * a₀ ^ 2 * S0 z) +
        (fun z : ℂ ↦ (((4 : ℂ) / 243) + ((1 : ℂ) / 32) * ((111611 : ℂ) / 124416)) * a₀ * a₁ *
          (z * S1 z)) from rfl,
      iteratedDeriv_add hc1 hc2,
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
      iteratedDeriv_const_mul_field, hS0_3, hzS1_3, hz2S2_3]
  change _ = iteratedDeriv 3
      (fun z : ℂ ↦
        ((3 : ℂ) / 512) * a₀ ^ 2 * S0 z +
          (((4 : ℂ) / 243) + ((1 : ℂ) / 32) * ((111611 : ℂ) / 124416)) * a₀ * a₁ * (z * S1 z) +
          ((1 : ℂ) / 32) * a₁ ^ 2 * (z ^ 2 * S2 z)) 0 at heq3
  rw [hrhs3] at heq3
  -- At [z^3 w^2], the a₀^3 a₁ terms cancel identically, leaving (a₀ * a₁^2) * α₁ = 0 with α₁ ≠ 0
  set α₁ : ℂ := ((3 : ℂ) / 512) *
      (((1 : ℂ) / 32) * ((111611 : ℂ) / 20736) + 3 * ((2 : ℂ) / 243) * 2) -
    ((1 : ℂ) / 32) * ((144 : ℂ) / 3125)
  have hα₁ : α₁ ≠ 0 := by dsimp only [α₁]; norm_num
  have hrel3 : (a₀ * a₁ ^ 2) * α₁ = 0 := by
    dsimp only [α₁]
    linear_combination heq3
  exact mul_ne_zero ha₀_ne (pow_ne_zero 2 ha₁_ne) ((mul_eq_zero.mp hrel3).resolve_right hα₁)

end WeightedCompositionConverse

end Papers.arxiv_2311_15192
