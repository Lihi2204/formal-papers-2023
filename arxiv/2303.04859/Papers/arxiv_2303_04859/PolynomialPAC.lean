module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Heidari, Wojciech Szpankowski,
   "Agnostic PAC Learning of k-juntas Using L2-Polynomial Regression", arXiv:2303.04859 (v1),
   https://arxiv.org/abs/2303.04859v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04859.PolynomialClasses

import PaperLib.Probability.EmpiricalProcess.Symmetrization
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Instances.Matrix
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# General Concept Classes via L2-Polynomial Regression (`thm:L2 polynomials`)

Formalizes Theorem 4 (`thm:L2 polynomials`) of `arXiv:2303.04859v1` (`generalhypothesis.tex:32-38`
and `Proofs/proof_thm_L2_polynomials.tex`):

1. **Measurable Algorithm 3 selector** (`exists_measurable_algL2PolyOutput`): constructs a jointly
   Borel-measurable sample-to-predictor map satisfying `IsAlgL2PolyOutput k S (gSel S)` everywhere,
   via the ridge-regularized least-squares limit `(Aᵀ A + (m + 1)⁻¹ I)⁻¹ Aᵀ y` and finite
   candidate threshold minimization over `{1} ∪ {clip(p̂(xᵢ))}`.
2. **Expected-risk envelope and rate bounds** (`thm_l2_polynomials_envelope`,
   `thm_l2_polynomials_expected`): proves the valid expected generalization risk bound
   $\mathbb{E}[\mathcal{L}_D(\hat{g})] \le 2 P_{\mathrm{opt}} + \frac{5}{2}\varepsilon +
   C \sqrt{\frac{2 d^{k+1}}{n}\log\frac{e n}{d^{k+1}}}$ established by the compiled appendix
   argument (`Proofs/proof_thm_L2_polynomials.tex:1-45`), together with explicit
   standing-hypothesis non-vacuity (`thm_l2_polynomials_standing_nonempty`).
3. **Formal refutation of high-probability Theorem 4** (`PolynomialRefutation.lean`): proves in
   `thm_l2_polynomials_refuted` under standard Lean axioms that the published `(1 - δ)`
   high-probability claim in `generalhypothesis.tex:32-38` is false on compactly supported
   realizable instances.

## Main declarations

- `Papers.arxiv_2303_04859.polyApproxOpt`,
  `Papers.arxiv_2303_04859.sqLoss_approx_poly_le`: optimal class 0-1 error and $L^2$-envelope.
- `Papers.arxiv_2303_04859.exists_measurable_algL2PolyOutput`: Borel-measurable Algorithm 3
  selector.
- `Papers.arxiv_2303_04859.thm_l2_polynomials_envelope`,
  `Papers.arxiv_2303_04859.thm_l2_polynomials_expected`,
  `Papers.arxiv_2303_04859.thm_l2_polynomials_standing_nonempty`: valid expected-risk theorems
  and non-vacuity witness.

## Source correspondence

- `generalhypothesis.tex:20-38`, `Proofs/proof_thm_L2_polynomials.tex:1-45`.
- See `PolynomialRefutation.lean` for `thm_l2_polynomials_refuted`.

## Formalization notes

See `Papers/arxiv_2303_04859/README.md` (`## Formalization Notes` and `## Refuted Key Results`)
for the formal refutation of `thm:L2 polynomials` (`generalhypothesis.tex:32-38`).
-/

public section
noncomputable section

namespace Papers.arxiv_2303_04859

open MeasureTheory Set Filter ProbabilityTheory Matrix
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

/-! ### 1. Optimal Concept-Class Error and L2 Envelope -/

section Envelope

/-- Optimal 0-1 generalization loss $P_{\mathrm{opt}} := \inf_{c \in \mathcal{C}} \mathcal{L}_D(c)$
over a concept class `𝒞` of functions `(Fin d → ℝ) → ℝ`. -/
def polyApproxOpt {d : ℕ} (D : Measure ((Fin d → ℝ) × ℝ)) (𝒞 : Set ((Fin d → ℝ) → ℝ)) : ℝ :=
  sInf (zeroOneLoss D '' 𝒞)

/-- Definitional expansion of `polyApproxOpt`. -/
lemma polyApproxOpt_def {d : ℕ} (D : Measure ((Fin d → ℝ) × ℝ)) (𝒞 : Set ((Fin d → ℝ) → ℝ)) :
    polyApproxOpt D 𝒞 = sInf (zeroOneLoss D '' 𝒞) := by rfl

/-- `polyApproxOpt D 𝒞` is non-negative. -/
lemma polyApproxOpt_nonneg {d : ℕ} (D : Measure ((Fin d → ℝ) × ℝ))
    (𝒞 : Set ((Fin d → ℝ) → ℝ)) : 0 ≤ polyApproxOpt D 𝒞 := by
  rw [polyApproxOpt_def]
  exact Real.sInf_nonneg fun _ ⟨_, _, heq⟩ ↦ heq ▸ zeroOneLoss_nonneg D _

/-- `polyApproxOpt D 𝒞 ≤ zeroOneLoss D c` for any `c ∈ 𝒞`. -/
lemma polyApproxOpt_le {d : ℕ} (D : Measure ((Fin d → ℝ) × ℝ)) {𝒞 : Set ((Fin d → ℝ) → ℝ)}
    {c : (Fin d → ℝ) → ℝ} (hc : c ∈ 𝒞) : polyApproxOpt D 𝒞 ≤ zeroOneLoss D c := by
  rw [polyApproxOpt_def]
  exact csInf_le ⟨0, fun _ ⟨_, _, heq⟩ ↦ heq ▸ zeroOneLoss_nonneg D _⟩ ⟨c, hc, rfl⟩

/-- Envelope inequality (`Proofs/proof_thm_L2_polynomials.tex:29-33`): for any measurable
binary concept `c` approximated in $L^2(D_X)$ within `ε ≥ 0` by a polynomial `p`,
$\frac{1}{2} \mathbb{E}_D[(Y - p(X))^2] \le 2 \mathcal{L}_D(c) +$
$2\sqrt{\mathcal{L}_D(c)}\,\varepsilon + \frac{1}{2}\varepsilon^2$. -/
theorem sqLoss_approx_poly_le {d : ℕ} (D : Measure ((Fin d → ℝ) × ℝ)) [IsProbabilityMeasure D]
    (hD : IsBoolLabel D) {c : (Fin d → ℝ) → ℝ} (hc_bool : IsBoolFunc c) (hc_meas : Measurable c)
    {p : MvPolynomial (Fin d) ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hInt : Integrable (fun x : Fin d → ℝ ↦ (c x - MvPolynomial.eval x p) ^ 2)
      (D.map Prod.fst))
    (hL2 : ∫ x : Fin d → ℝ, (c x - MvPolynomial.eval x p) ^ 2 ∂(D.map Prod.fst) ≤ ε ^ 2) :
    (1 / 2 : ℝ) * sqLoss D (fun x ↦ MvPolynomial.eval x p) ≤
      2 * zeroOneLoss D c + 2 * √(zeroOneLoss D c) * ε + ε ^ 2 / 2 := by
  let f : (Fin d → ℝ) × ℝ → ℝ := fun q ↦ q.2 - c q.1
  let g : (Fin d → ℝ) × ℝ → ℝ := fun q ↦ c q.1 - MvPolynomial.eval q.1 p
  have hp_meas : Measurable (fun x : Fin d → ℝ ↦ MvPolynomial.eval x p) :=
    measurable_mvPolynomial_eval p
  have hf_meas : Measurable f := measurable_snd.sub (hc_meas.comp measurable_fst)
  have hg_meas : Measurable g := (hc_meas.comp measurable_fst).sub (hp_meas.comp measurable_fst)
  have hf2_int : Integrable (fun q ↦ f q ^ 2) D := by
    refine (integrable_const (4 : ℝ)).mono' (hf_meas.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hD.abs_ae_eq_one] with q hq
    rw [Real.norm_eq_abs, abs_sq]
    have htri : |f q| ≤ 2 := by
      dsimp [f]
      calc |q.2 - c q.1| ≤ |q.2| + |c q.1| := abs_sub _ _
        _ = 1 + 1 := by rw [hq, hc_bool.abs_eq_one q.1]
        _ = 2 := by norm_num
    rw [← sq_abs]
    nlinarith [abs_nonneg (f q)]
  have hg2_int : Integrable (fun q ↦ g q ^ 2) D := by
    have hg0 : (fun q : (Fin d → ℝ) × ℝ ↦ g q ^ 2) =
        (fun x : Fin d → ℝ ↦ (c x - MvPolynomial.eval x p) ^ 2) ∘ Prod.fst := rfl
    rw [hg0]
    exact hInt.comp_measurable measurable_fst
  have hfg_int : Integrable (fun q ↦ f q * g q) D := by
    refine ((hf2_int.add hg2_int).div_const 2).mono'
      (hf_meas.mul hg_meas).aestronglyMeasurable ?_
    refine ae_of_all D fun q ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    change |f q| * |g q| ≤ (f q ^ 2 + g q ^ 2) / 2
    nlinarith [sq_nonneg (|f q| - |g q|), sq_abs (f q), sq_abs (g q)]
  have hA_eq : ∫ q, f q ^ 2 ∂D = 4 * zeroOneLoss D c := by
    have hloss := (eq_error_and_inner_prod D hD hc_meas hc_bool).2
    rw [l2Norm_sq] at hloss
    linarith
  have hB_eq : ∫ q, g q ^ 2 ∂D =
      ∫ x : Fin d → ℝ, (c x - MvPolynomial.eval x p) ^ 2 ∂(D.map Prod.fst) :=
    (integral_map measurable_fst.aemeasurable
      ((hc_meas.sub hp_meas).pow_const 2).aestronglyMeasurable).symm
  let A : ℝ := ∫ q, f q ^ 2 ∂D
  let B : ℝ := ∫ q, g q ^ 2 ∂D
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB_nn : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  have hB_le : B ≤ ε ^ 2 := hB_eq.trans_le hL2
  have hsq_exp : (fun q ↦ (q.2 - MvPolynomial.eval q.1 p) ^ 2) =
      fun q ↦ f q ^ 2 + 2 * (f q * g q) + g q ^ 2 := by
    ext q; dsimp [f, g]; ring
  have hsq_eq : sqLoss D (fun x ↦ MvPolynomial.eval x p) = A + 2 * ∫ q, f q * g q ∂D + B := by
    rw [sqLoss_def, hsq_exp]
    have hadd1 := integral_add (hf2_int.add (hfg_int.const_mul 2)) hg2_int
    have hadd2 := integral_add hf2_int (hfg_int.const_mul 2)
    rw [integral_const_mul] at hadd2
    exact hadd1.trans (congrArg (· + B) hadd2)
  have hcs : ∫ q, f q * g q ∂D ≤ √(A * B) := by
    rcases eq_or_lt_of_le hA_nn with hA0 | hApos
    · have hae : (fun q ↦ f q ^ 2) =ᵐ[D] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hf2_int).mp hA0.symm
      have hae_fg : (fun q ↦ f q * g q) =ᵐ[D] 0 := by
        filter_upwards [hae] with q hq
        have hfq : f q = 0 := sq_eq_zero_iff.mp hq
        simp [hfq]
      rw [integral_congr_ae hae_fg, show (0 : (Fin d → ℝ) × ℝ → ℝ) = fun _ ↦ (0 : ℝ) from rfl,
        integral_zero]
      exact Real.sqrt_nonneg _
    · rcases eq_or_lt_of_le hB_nn with hB0 | hBpos
      · have hae : (fun q ↦ g q ^ 2) =ᵐ[D] 0 :=
          (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hg2_int).mp hB0.symm
        have hae_fg : (fun q ↦ f q * g q) =ᵐ[D] 0 := by
          filter_upwards [hae] with q hq
          have hgq : g q = 0 := sq_eq_zero_iff.mp hq
          simp [hgq]
        rw [integral_congr_ae hae_fg, show (0 : (Fin d → ℝ) × ℝ → ℝ) = fun _ ↦ (0 : ℝ) from rfl,
          integral_zero]
        exact Real.sqrt_nonneg _
      · let t : ℝ := √(B / A)
        have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hBpos hApos)
        have hpt : ∀ q, 2 * (f q * g q) ≤ t * f q ^ 2 + t⁻¹ * g q ^ 2 := fun q ↦ by
          have hsq : 0 ≤ (√t * |f q| - |g q| / √t) ^ 2 := sq_nonneg _
          have hrt : √t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
          have ht2 : √t ^ 2 = t := Real.sq_sqrt ht_pos.le
          have hexp : (√t * |f q| - |g q| / √t) ^ 2 =
              t * f q ^ 2 - 2 * |f q * g q| + t⁻¹ * g q ^ 2 := by
            calc (√t * |f q| - |g q| / √t) ^ 2
                = √t ^ 2 * |f q| ^ 2 - 2 * (|f q| * |g q|) + |g q| ^ 2 * (√t ^ 2)⁻¹ := by
                    field_simp [hrt]; ring
              _ = t * f q ^ 2 - 2 * |f q * g q| + t⁻¹ * g q ^ 2 := by
                    rw [ht2, sq_abs, sq_abs, abs_mul]; ring
          have hle : 2 * (f q * g q) ≤ 2 * |f q * g q| := by linarith [le_abs_self (f q * g q)]
          linarith
        have hint_rhs := (hf2_int.const_mul t).add (hg2_int.const_mul t⁻¹)
        have hmono := integral_mono (hfg_int.const_mul 2) hint_rhs hpt
        have hadd_rhs := integral_add (hf2_int.const_mul t) (hg2_int.const_mul t⁻¹)
        rw [integral_const_mul, integral_const_mul] at hadd_rhs
        rw [integral_const_mul] at hmono
        have hcomb : 2 * ∫ q, f q * g q ∂D ≤ t * A + t⁻¹ * B :=
          hmono.trans_eq hadd_rhs
        have ht_eq : t * A + t⁻¹ * B = 2 * √(A * B) := by
          have hsqrt_id : √(B / A) * A = √(A * B) := by
            calc √(B / A) * A = (√B / √A) * (√A * √A) := by
                  rw [Real.sqrt_div hB_nn, Real.mul_self_sqrt hA_nn]
              _ = √A * √B := by field_simp [(Real.sqrt_pos.mpr hApos).ne']
              _ = √(A * B) := (Real.sqrt_mul hA_nn B).symm
          have hinv_id : (√(B / A))⁻¹ * B = √(A * B) := by
            calc (√(B / A))⁻¹ * B = (√A / √B) * (√B * √B) := by
                  rw [Real.sqrt_div hB_nn, inv_div, Real.mul_self_sqrt hB_nn]
              _ = √A * √B := by field_simp [(Real.sqrt_pos.mpr hBpos).ne']
              _ = √(A * B) := (Real.sqrt_mul hA_nn B).symm
          dsimp [t]
          linarith
        linarith
  have hsqrt_A : √A = 2 * √(zeroOneLoss D c) := by
    dsimp [A]
    rw [hA_eq, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq zero_le_two]
  have hsqrt_B : √B ≤ ε := (Real.sqrt_le_sqrt hB_le).trans_eq (Real.sqrt_sq hε)
  have hsqrt_AB : √(A * B) = √A * √B := Real.sqrt_mul hA_nn B
  have hprod : √A * √B ≤ √A * ε := mul_le_mul_of_nonneg_left hsqrt_B (Real.sqrt_nonneg _)
  have hbound_AB : 2 * ∫ q, f q * g q ∂D ≤ 4 * √(zeroOneLoss D c) * ε := by
    calc 2 * ∫ q, f q * g q ∂D ≤ 2 * √(A * B) := by linarith
      _ = 2 * (√A * √B) := by rw [hsqrt_AB]
      _ ≤ 2 * (√A * ε) := by linarith [hprod]
      _ = 4 * √(zeroOneLoss D c) * ε := by rw [hsqrt_A]; ring
  change sqLoss D (fun x ↦ MvPolynomial.eval x p) = A + 2 * ∫ q, f q * g q ∂D + B at hsq_eq
  change A = 4 * zeroOneLoss D c at hA_eq
  change B ≤ ε ^ 2 at hB_le
  linarith

end Envelope

/-! ### 2. Measurable Algorithm 3 Selector -/

section MeasurableSelector

private lemma mulVec_eq_zero_of_gram_add_diag {N n m : ℕ} (A : Matrix (Fin n) (Fin N) ℝ)
    {v : Fin N → ℝ}
    (hv : (Aᵀ * A + ((1 : ℝ) / ((m : ℝ) + 1)) • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ v = 0) :
    v = 0 := by
  have hdot : v ⬝ᵥ ((Aᵀ * A + ((1 : ℝ) / ((m : ℝ) + 1)) • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ v) =
      0 := by rw [hv, dotProduct_zero]
  rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
    ← Matrix.mulVec_mulVec, smul_eq_mul] at hdot
  have hgram : 0 ≤ v ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ v)) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _
  have hlam : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  have hvv0 : v ⬝ᵥ v = 0 := by nlinarith
  ext j
  have hterm : v j * v j = 0 := by
    have hnonneg : ∀ k ∈ (Finset.univ : Finset (Fin N)), 0 ≤ v k * v k :=
      fun k _ ↦ mul_self_nonneg (v k)
    exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hvv0 j (Finset.mem_univ j)
  exact mul_self_eq_zero.mp hterm

private lemma ridge_matrix_det_ne_zero {N n m : ℕ} (A : Matrix (Fin n) (Fin N) ℝ) :
    (Aᵀ * A + ((1 : ℝ) / ((m : ℝ) + 1)) • (1 : Matrix (Fin N) (Fin N) ℝ)).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv_ne, hv0⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hdet
  exact hv_ne (mulVec_eq_zero_of_gram_add_diag A hv0)

private lemma ridge_minimizes {N n : ℕ} (A : Matrix (Fin n) (Fin N) ℝ) (y : Fin n → ℝ)
    {lam : ℝ} (hlam : 0 < lam) {c : Fin N → ℝ}
    (hc : (Aᵀ * A + lam • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ c = Aᵀ *ᵥ y) (w : Fin N → ℝ) :
    ∑ i : Fin n, (y i - (A *ᵥ c) i) ^ 2 + lam * ∑ j : Fin N, c j ^ 2 ≤
      ∑ i : Fin n, (y i - (A *ᵥ w) i) ^ 2 + lam * ∑ j : Fin N, w j ^ 2 := by
  let d : Fin N → ℝ := w - c
  have hw_eq : w = c + d := by simp [d]
  have hAw : A *ᵥ w = A *ᵥ c + A *ᵥ d := by rw [hw_eq, mulVec_add]
  have hcross1 : ∑ i : Fin n, (y i - (A *ᵥ c) i) * (A *ᵥ d) i = d ⬝ᵥ (Aᵀ *ᵥ (y - A *ᵥ c)) := by
    let r : Fin n → ℝ := y - A *ᵥ c
    change ∑ i : Fin n, r i * (A *ᵥ d) i = d ⬝ᵥ (Aᵀ *ᵥ r)
    simp only [mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comm (r i), mul_comm (A i j) (d j), mul_assoc]
  have hgrad : d ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ c) + lam • c - Aᵀ *ᵥ y) = 0 := by
    have hzero : Aᵀ *ᵥ (A *ᵥ c) + lam • c - Aᵀ *ᵥ y = 0 := by
      have hlhs : Aᵀ *ᵥ (A *ᵥ c) + lam • c =
          (Aᵀ * A + lam • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ c := by
        rw [add_mulVec, smul_mulVec, one_mulVec, Matrix.mulVec_mulVec]
      rw [hlhs, hc, sub_self]
    rw [hzero, dotProduct_zero]
  have hcross : - 2 * ∑ i : Fin n, (y i - (A *ᵥ c) i) * (A *ᵥ d) i +
      2 * lam * ∑ j : Fin N, c j * d j = 0 := by
    rw [hcross1]
    have h1 : d ⬝ᵥ (Aᵀ *ᵥ (y - A *ᵥ c)) = d ⬝ᵥ (Aᵀ *ᵥ y - Aᵀ *ᵥ (A *ᵥ c)) := by
      rw [mulVec_sub]
    have h2 : ∑ j : Fin N, c j * d j = d ⬝ᵥ c := by
      rw [dotProduct]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [h1, h2]
    have hdot_sub : d ⬝ᵥ (Aᵀ *ᵥ y - Aᵀ *ᵥ (A *ᵥ c)) = d ⬝ᵥ (Aᵀ *ᵥ y) - d ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ c)) :=
      dotProduct_sub _ _ _
    have hdot_grad : d ⬝ᵥ (Aᵀ *ᵥ (A *ᵥ c)) + lam * (d ⬝ᵥ c) - d ⬝ᵥ (Aᵀ *ᵥ y) = 0 := by
      simpa [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul] using hgrad
    linarith
  have hsum1 : ∑ i : Fin n, (y i - (A *ᵥ w) i) ^ 2 =
      ∑ i : Fin n, (y i - (A *ᵥ c) i) ^ 2 -
        2 * ∑ i : Fin n, (y i - (A *ᵥ c) i) * (A *ᵥ d) i + ∑ i : Fin n, (A *ᵥ d) i ^ 2 := by
    have hpt : ∀ i : Fin n, (y i - (A *ᵥ w) i) ^ 2 =
        (y i - (A *ᵥ c) i) ^ 2 - 2 * ((y i - (A *ᵥ c) i) * (A *ᵥ d) i) + (A *ᵥ d) i ^ 2 :=
      fun i ↦ by rw [hAw, Pi.add_apply]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsum2 : ∑ j : Fin N, w j ^ 2 =
      ∑ j : Fin N, c j ^ 2 + 2 * ∑ j : Fin N, c j * d j + ∑ j : Fin N, d j ^ 2 := by
    have hpt : ∀ j : Fin N, w j ^ 2 = c j ^ 2 + 2 * (c j * d j) + d j ^ 2 := fun j ↦ by
      rw [hw_eq, Pi.add_apply]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hlam_sum2 : lam * ∑ j : Fin N, w j ^ 2 =
      lam * ∑ j : Fin N, c j ^ 2 + 2 * lam * ∑ j : Fin N, c j * d j +
        lam * ∑ j : Fin N, d j ^ 2 := by
    rw [hsum2]; ring
  have hnn1 : 0 ≤ ∑ i : Fin n, (A *ᵥ d) i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnn2 : 0 ≤ lam * ∑ j : Fin N, d j ^ 2 :=
    mul_nonneg hlam.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

private lemma leastSquares_optimal_eq {N n : ℕ} (A : Matrix (Fin n) (Fin N) ℝ) (y : Fin n → ℝ)
    {c₀ c : Fin N → ℝ}
    (hc₀ : ∀ w : Fin N → ℝ, ∑ i : Fin n, (y i - (A *ᵥ c₀) i) ^ 2 ≤
      ∑ i : Fin n, (y i - (A *ᵥ w) i) ^ 2)
    (hc : ∑ i : Fin n, (y i - (A *ᵥ c) i) ^ 2 ≤ ∑ i : Fin n, (y i - (A *ᵥ c₀) i) ^ 2) :
    A *ᵥ c = A *ᵥ c₀ := by
  let d : Fin N → ℝ := c - c₀
  have hc_eq : c = c₀ + d := by simp [d]
  have hgrad : ∑ i : Fin n, (y i - (A *ᵥ c₀) i) * (A *ᵥ d) i = 0 := by
    let a : ℝ := ∑ i : Fin n, (A *ᵥ d) i ^ 2
    let b : ℝ := -2 * ∑ i : Fin n, (y i - (A *ᵥ c₀) i) * (A *ᵥ d) i
    have hquad : ∀ t : ℝ, 0 ≤ a * t ^ 2 + b * t := fun t ↦ by
      have hmin := hc₀ (c₀ + t • d)
      have hpt : ∀ i : Fin n, (y i - (A *ᵥ (c₀ + t • d)) i) ^ 2 =
          (y i - (A *ᵥ c₀) i) ^ 2 - 2 * t * ((y i - (A *ᵥ c₀) i) * (A *ᵥ d) i) +
            t ^ 2 * (A *ᵥ d) i ^ 2 := fun i ↦ by
        rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hmin
      dsimp [a, b]; linarith
    have ha_nn : 0 ≤ a := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hb0 : b = 0 := by
      by_contra hne
      have hbad := hquad (-b / (2 * (a + 1)))
      have hlt : a * (-b / (2 * (a + 1))) ^ 2 + b * (-b / (2 * (a + 1))) =
          -b ^ 2 * (a + 2) / (4 * (a + 1) ^ 2) := by field_simp; ring
      have hneg : -b ^ 2 * (a + 2) / (4 * (a + 1) ^ 2) < 0 := by
        have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hne
        exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)
      linarith
    dsimp [b] at hb0
    linarith
  have hexp : ∑ i : Fin n, (y i - (A *ᵥ c) i) ^ 2 =
      ∑ i : Fin n, (y i - (A *ᵥ c₀) i) ^ 2 + ∑ i : Fin n, (A *ᵥ d) i ^ 2 := by
    have hpt : ∀ i : Fin n, (y i - (A *ᵥ c) i) ^ 2 =
        (y i - (A *ᵥ c₀) i) ^ 2 - 2 * ((y i - (A *ᵥ c₀) i) * (A *ᵥ d) i) + (A *ᵥ d) i ^ 2 :=
      fun i ↦ by rw [hc_eq, mulVec_add, Pi.add_apply]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hgrad]
    ring
  have hAd0 : ∑ i : Fin n, (A *ᵥ d) i ^ 2 = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hAd_eq : A *ᵥ d = 0 := by
    ext i
    have hnonneg : ∀ k ∈ (Finset.univ : Finset (Fin n)), 0 ≤ (A *ᵥ d) k ^ 2 :=
      fun k _ ↦ sq_nonneg _
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hAd0 i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi0
  calc A *ᵥ c = A *ᵥ (c₀ + d) := by rw [hc_eq]
    _ = A *ᵥ c₀ + A *ᵥ d := mulVec_add _ _ _
    _ = A *ᵥ c₀ := by rw [hAd_eq, add_zero]

private lemma continuous_sum_univ {α ι R : Type*} [Fintype ι] [TopologicalSpace α]
    [AddCommMonoid R] [TopologicalSpace R] [ContinuousAdd R]
    {f : ι → α → R} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i : ι, f i a) := by
  classical
  have hgen : ∀ s : Finset ι, Continuous (fun a ↦ ∑ i ∈ s, f i a) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert x s hx ih =>
      have heq : (fun a ↦ ∑ i ∈ insert x s, f i a) = fun a ↦ f x a + ∑ i ∈ s, f i a := by
        ext a; exact Finset.sum_insert hx
      rw [heq]
      exact (hf x).add ih
  exact hgen Finset.univ

private lemma ridge_tendsto_minNorm {N n : ℕ} (A : Matrix (Fin n) (Fin N) ℝ) (y : Fin n → ℝ)
    (c₀ : Fin N → ℝ)
    (hc₀ : ∀ w : Fin N → ℝ, ∑ i : Fin n, (y i - (A *ᵥ c₀) i) ^ 2 ≤
      ∑ i : Fin n, (y i - (A *ᵥ w) i) ^ 2) :
    ∃ cStar : Fin N → ℝ, A *ᵥ cStar = A *ᵥ c₀ ∧
      Tendsto (fun m : ℕ ↦
        (Aᵀ * A + ((1 : ℝ) / ((m : ℝ) + 1)) • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *ᵥ
          (Aᵀ *ᵥ y))
        atTop (𝓝 cStar) := by
  let R₀ : ℝ := √(∑ j : Fin N, c₀ j ^ 2)
  have hR₀_sq : R₀ ^ 2 = ∑ j : Fin N, c₀ j ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  let K : Set (Fin N → ℝ) := {c | A *ᵥ c = A *ᵥ c₀ ∧ ∑ j : Fin N, c j ^ 2 ≤ ∑ j : Fin N, c₀ j ^ 2}
  have hc_cont_mulVec : Continuous (fun c : Fin N → ℝ ↦ A *ᵥ c) :=
    continuous_pi fun i ↦ continuous_sum_univ fun j ↦
      continuous_const.mul (continuous_apply j)
  have hc_cont_norm2 : Continuous (fun c : Fin N → ℝ ↦ ∑ j : Fin N, c j ^ 2) :=
    continuous_sum_univ fun j ↦ (continuous_apply j).pow 2
  have hK_closed : IsClosed K :=
    (isClosed_eq hc_cont_mulVec continuous_const).inter
      (isClosed_le hc_cont_norm2 continuous_const)
  have hK_sub : K ⊆ Metric.closedBall (0 : Fin N → ℝ) R₀ := fun c hc ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro j
    have hj : c j ^ 2 ≤ ∑ k : Fin N, c k ^ 2 :=
      Finset.single_le_sum (fun k _ ↦ sq_nonneg (c k)) (Finset.mem_univ j)
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (hj.trans hc.2)
  have hK_compact : IsCompact K := (isCompact_closedBall (0 : Fin N → ℝ) R₀).of_isClosed_subset
    hK_closed hK_sub
  have hK_ne : K.Nonempty := ⟨c₀, rfl, le_rfl⟩
  obtain ⟨cStar, hcStar_mem, hcStar_min⟩ :=
    hK_compact.exists_isMinOn hK_ne hc_cont_norm2.continuousOn
  have hcStar_opt : ∀ c : Fin N → ℝ, A *ᵥ c = A *ᵥ c₀ →
      ∑ j : Fin N, cStar j ^ 2 ≤ ∑ j : Fin N, c j ^ 2 := fun c hc ↦ by
    by_cases hle : ∑ j : Fin N, c j ^ 2 ≤ ∑ j : Fin N, c₀ j ^ 2
    · exact hcStar_min ⟨hc, hle⟩
    · exact hcStar_mem.2.trans (not_le.mp hle).le
  have hcStar_uniq : ∀ c : Fin N → ℝ, A *ᵥ c = A *ᵥ c₀ →
      ∑ j : Fin N, c j ^ 2 ≤ ∑ j : Fin N, cStar j ^ 2 → c = cStar := fun c hc hle ↦ by
    let mid : Fin N → ℝ := fun j ↦ (c j + cStar j) / 2
    have hmid_mul : A *ᵥ mid = A *ᵥ c₀ := by
      have hmid_eq : mid = (1 / 2 : ℝ) • (c + cStar) := by
        ext j; simp [mid, div_eq_inv_mul]
      rw [hmid_eq, mulVec_smul, mulVec_add, hc, hcStar_mem.1, ← two_smul ℝ (A *ᵥ c₀), smul_smul]
      norm_num
    have hmid_norm := hcStar_opt mid hmid_mul
    have hdiff0 : ∑ j : Fin N, (c j - cStar j) ^ 2 ≤ 0 := by
      have hid : ∀ j : Fin N, (c j - cStar j) ^ 2 =
          2 * c j ^ 2 + 2 * cStar j ^ 2 - 4 * mid j ^ 2 := fun j ↦ by dsimp [mid]; ring
      simp_rw [hid, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      linarith
    ext j
    have hnonneg : ∀ k ∈ (Finset.univ : Finset (Fin N)), 0 ≤ (c k - cStar k) ^ 2 :=
      fun k _ ↦ sq_nonneg _
    have h0 : ∑ k : Fin N, (c k - cStar k) ^ 2 = 0 :=
      le_antisymm hdiff0 (Finset.sum_nonneg hnonneg)
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h0 j (Finset.mem_univ j)
    linarith [sq_eq_zero_iff.mp hj0]
  let seq : ℕ → Fin N → ℝ := fun m ↦
    (Aᵀ * A + ((1 : ℝ) / ((m : ℝ) + 1)) • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ *ᵥ (Aᵀ *ᵥ y)
  have hseq_eq : ∀ m : ℕ,
      (Aᵀ * A + ((1 : ℝ) / ((m : ℝ) + 1)) • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ seq m =
        Aᵀ *ᵥ y := fun m ↦ by
    dsimp [seq]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (ridge_matrix_det_ne_zero A (m := m)).isUnit,
      one_mulVec]
  have hseq_min : ∀ m : ℕ,
      ∑ i : Fin n, (y i - (A *ᵥ seq m) i) ^ 2 +
          (1 / ((m : ℝ) + 1)) * ∑ j : Fin N, seq m j ^ 2 ≤
        ∑ i : Fin n, (y i - (A *ᵥ cStar) i) ^ 2 +
          (1 / ((m : ℝ) + 1)) * ∑ j : Fin N, cStar j ^ 2 := fun m ↦
    ridge_minimizes A y (by positivity) (hseq_eq m) cStar
  have hseq_ball : ∀ m : ℕ, ∑ j : Fin N, seq m j ^ 2 ≤ ∑ j : Fin N, cStar j ^ 2 := fun m ↦ by
    have hopt : ∑ i : Fin n, (y i - (A *ᵥ cStar) i) ^ 2 ≤
        ∑ i : Fin n, (y i - (A *ᵥ seq m) i) ^ 2 := by
      rw [hcStar_mem.1]; exact hc₀ (seq m)
    have hlam : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have hmul : (1 / ((m : ℝ) + 1)) * ∑ j : Fin N, seq m j ^ 2 ≤
        (1 / ((m : ℝ) + 1)) * ∑ j : Fin N, cStar j ^ 2 := by linarith [hseq_min m]
    exact le_of_mul_le_mul_left hmul hlam
  let R : ℝ := √(∑ j : Fin N, cStar j ^ 2)
  have hseq_mem_ball : ∀ m : ℕ, seq m ∈ Metric.closedBall (0 : Fin N → ℝ) R := fun m ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro j
    have hj : seq m j ^ 2 ≤ ∑ k : Fin N, seq m k ^ 2 :=
      Finset.single_le_sum (fun k _ ↦ sq_nonneg (seq m k)) (Finset.mem_univ j)
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (hj.trans (hseq_ball m))
  refine ⟨cStar, hcStar_mem.1, ?_⟩
  by_contra hnot
  obtain ⟨U, hU_nhds, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.mp hnot
  have hstep : ∀ k : ℕ, ∃ n : ℕ, k ≤ n ∧ seq n ∉ U := fun k ↦
    (Filter.frequently_atTop.mp hfreq) k
  let φ : ℕ → ℕ := Nat.rec (hstep 0).choose fun _ prev ↦ (hstep (prev + 1)).choose
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ by
    have h := (hstep (φ k + 1)).choose_spec.1
    change φ k < (hstep (φ k + 1)).choose
    omega
  have hφ_out : ∀ k : ℕ, seq (φ k) ∉ U := fun k ↦ by
    cases k with
    | zero => exact (hstep 0).choose_spec.2
    | succ k => exact (hstep (φ k + 1)).choose_spec.2
  have hcomp : IsCompact (Metric.closedBall (0 : Fin N → ℝ) R) := isCompact_closedBall _ _
  obtain ⟨cLim, _, ψ, hψ_mono, hψ_lim⟩ :=
    hcomp.tendsto_subseq (fun m ↦ hseq_mem_ball (φ m))
  have hnorm_lim : ∑ j : Fin N, cLim j ^ 2 ≤ ∑ j : Fin N, cStar j ^ 2 := by
    have ht : Tendsto (fun m : ℕ ↦ ∑ j : Fin N, seq (φ (ψ m)) j ^ 2) atTop
        (𝓝 (∑ j : Fin N, cLim j ^ 2)) := hc_cont_norm2.continuousAt.tendsto.comp hψ_lim
    exact le_of_tendsto ht (Eventually.of_forall fun m ↦ hseq_ball (φ (ψ m)))
  have hrss_le : ∀ m : ℕ,
      ∑ i : Fin n, (y i - (A *ᵥ seq m) i) ^ 2 ≤
        ∑ i : Fin n, (y i - (A *ᵥ c₀) i) ^ 2 +
          (1 / ((m : ℝ) + 1)) * ∑ j : Fin N, cStar j ^ 2 := fun m ↦ by
    have hnn : 0 ≤ (1 / ((m : ℝ) + 1)) * ∑ j : Fin N, seq m j ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hmin_m := hseq_min m
    rw [hcStar_mem.1] at hmin_m
    linarith
  have hrss_lim : ∑ i : Fin n, (y i - (A *ᵥ cLim) i) ^ 2 ≤
      ∑ i : Fin n, (y i - (A *ᵥ c₀) i) ^ 2 := by
    have hc1 : Continuous (fun c : Fin N → ℝ ↦ ∑ i : Fin n, (y i - (A *ᵥ c) i) ^ 2) :=
      continuous_sum_univ fun i ↦
        (continuous_const.sub ((continuous_apply i).comp hc_cont_mulVec)).pow 2
    have hL : Tendsto (fun m : ℕ ↦ ∑ i : Fin n, (y i - (A *ᵥ seq (φ (ψ m))) i) ^ 2) atTop
        (𝓝 (∑ i : Fin n, (y i - (A *ᵥ cLim) i) ^ 2)) :=
      hc1.continuousAt.tendsto.comp hψ_lim
    let gTail : ℕ → ℝ := fun k ↦
      ∑ i : Fin n, (y i - (A *ᵥ c₀) i) ^ 2 + (1 / ((k : ℝ) + 1)) * ∑ j : Fin N, cStar j ^ 2
    have hgTail0 : Tendsto gTail atTop
        (𝓝 (∑ i : Fin n, (y i - (A *ᵥ c₀) i) ^ 2 + 0 * ∑ j : Fin N, cStar j ^ 2)) :=
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.mul tendsto_const_nhds)
    have hR : Tendsto (fun m : ℕ ↦ gTail (φ (ψ m))) atTop
        (𝓝 (∑ i : Fin n, (y i - (A *ᵥ c₀) i) ^ 2)) :=
      (by simpa only [zero_mul, add_zero] using hgTail0 :
        Tendsto gTail atTop (𝓝 (∑ i : Fin n, (y i - (A *ᵥ c₀) i) ^ 2))).comp
          (hφ_mono.comp hψ_mono).tendsto_atTop
    exact le_of_tendsto_of_tendsto' hL hR fun m ↦ hrss_le (φ (ψ m))
  have hcLim_eq : cLim = cStar :=
    hcStar_uniq cLim (leastSquares_optimal_eq A y hc₀ hrss_lim) hnorm_lim
  rw [hcLim_eq] at hψ_lim
  obtain ⟨m, hm⟩ := eventually_atTop.mp (hψ_lim hU_nhds)
  exact hφ_out (ψ m) (hm m le_rfl)

private lemma exists_best_threshold_fin {n : ℕ} (u : Fin n → ℝ)
    (φ : ℝ) (hφ : φ ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ m : Fin (n + 1),
      Fin.cases (1 : ℝ) (fun i : Fin n ↦ max (-1 : ℝ) (min 1 (u i))) m ∈ Set.Icc (-1 : ℝ) 1 ∧
      ∀ i : Fin n,
        signPred (u i - Fin.cases (1 : ℝ) (fun j : Fin n ↦ max (-1 : ℝ) (min 1 (u j))) m) =
        signPred (u i - φ) := by
  let A : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ φ ≤ u i
  by_cases hAne : A.Nonempty
  · obtain ⟨i₀, hi₀_mem, hi₀_min⟩ := Finset.exists_min_image A u hAne
    have hi₀_ge : φ ≤ u i₀ := (Finset.mem_filter.mp hi₀_mem).2
    by_cases hi₀_le1 : u i₀ ≤ 1
    · refine ⟨i₀.succ, ?_, ?_⟩
      · simp only [Fin.cases_succ, Set.mem_Icc]
        exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
      · intro i
        have hcand : Fin.cases (1 : ℝ) (fun j : Fin n ↦ max (-1 : ℝ) (min 1 (u j))) i₀.succ =
            u i₀ := by
          simp only [Fin.cases_succ, min_eq_right hi₀_le1, max_eq_right (hφ.1.trans hi₀_ge)]
        rw [hcand]
        by_cases hi : φ ≤ u i
        · have hiA : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
          rw [signPred_of_nonneg (sub_nonneg.mpr (hi₀_min i hiA)),
            signPred_of_nonneg (sub_nonneg.mpr hi)]
        · have hlt : u i < u i₀ := lt_of_lt_of_le (not_le.mp hi) hi₀_ge
          rw [signPred_of_neg (sub_neg.mpr hlt), signPred_of_neg (sub_neg.mpr (not_le.mp hi))]
    · refine ⟨0, ⟨by norm_num, by norm_num⟩, fun i ↦ ?_⟩
      simp only [Fin.cases_zero]
      by_cases hi : φ ≤ u i
      · have hiA : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        have h1 : 1 ≤ u i := (not_le.mp hi₀_le1).le.trans (hi₀_min i hiA)
        rw [signPred_of_nonneg (sub_nonneg.mpr h1), signPred_of_nonneg (sub_nonneg.mpr hi)]
      · have hlt : u i < 1 := (not_le.mp hi).trans_le hφ.2
        rw [signPred_of_neg (sub_neg.mpr hlt), signPred_of_neg (sub_neg.mpr (not_le.mp hi))]
  · refine ⟨0, ⟨by norm_num, by norm_num⟩, fun i ↦ ?_⟩
    simp only [Fin.cases_zero]
    have hi : ¬ φ ≤ u i := fun hle ↦ hAne ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle⟩⟩
    have hlt : u i < 1 := (not_le.mp hi).trans_le hφ.2
    rw [signPred_of_neg (sub_neg.mpr hlt), signPred_of_neg (sub_neg.mpr (not_le.mp hi))]

private lemma measurable_finCases_cand {d n : ℕ}
    (u : (Fin n → (Fin d → ℝ) × ℝ) → Fin n → ℝ)
    (hu : ∀ i : Fin n, Measurable (fun S ↦ u S i)) :
    ∀ m : Fin (n + 1),
      Measurable (fun S ↦
        (Fin.cases (1 : ℝ) (fun i ↦ max (-1 : ℝ) (min 1 (u S i))) m : ℝ)) := by
  intro m
  refine Fin.cases (motive := fun k ↦
    Measurable fun S ↦
      (Fin.cases (1 : ℝ) (fun i ↦ max (-1 : ℝ) (min 1 (u S i))) k : ℝ)) ?_ ?_ m
  · simp
  · intro i; simpa using measurable_const.max (measurable_const.min (hu i))

private lemma measurable_eval_sample {d n : ℕ}
    (evalP : (Fin n → (Fin d → ℝ) × ℝ) → (Fin d → ℝ) → ℝ)
    (heval : Measurable (Function.uncurry evalP)) (i : Fin n) :
    Measurable (fun S : Fin n → (Fin d → ℝ) × ℝ ↦ evalP S (S i).1) :=
  heval.comp (measurable_id.prodMk (measurable_fst.comp (measurable_pi_apply i)))

private lemma measurable_best_threshold {d n : ℕ}
    (evalP : (Fin n → (Fin d → ℝ) × ℝ) → (Fin d → ℝ) → ℝ)
    (heval : Measurable (Function.uncurry evalP))
    (cand : (Fin n → (Fin d → ℝ) × ℝ) → Fin (n + 1) → ℝ)
    (hcand : ∀ m : Fin (n + 1), Measurable (fun S ↦ cand S m)) :
    Measurable (fun S : Fin n → (Fin d → ℝ) × ℝ ↦
      let lossCand : Fin (n + 1) → ℝ := fun m ↦
        empiricalZeroOneLoss S (fun x ↦ signPred (evalP S x - cand S m))
      let isBest : Fin (n + 1) → Prop := fun m ↦
        (∀ m' : Fin (n + 1), lossCand m ≤ lossCand m') ∧
        ∀ m' : Fin (n + 1), m' < m → ¬ ∀ m'' : Fin (n + 1), lossCand m' ≤ lossCand m''
      ∑ m : Fin (n + 1), if isBest m then cand S m else 0) := by
  classical
  let lossCand : (Fin n → (Fin d → ℝ) × ℝ) → Fin (n + 1) → ℝ := fun S m ↦
    empiricalZeroOneLoss S (fun x ↦ signPred (evalP S x - cand S m))
  have hlossCand_meas : ∀ m : Fin (n + 1), Measurable (fun S ↦ lossCand S m) := fun m ↦ by
    dsimp [lossCand]
    simp_rw [empiricalZeroOneLoss_def]
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
    have hm1 : Measurable (fun S : Fin n → (Fin d → ℝ) × ℝ ↦ (S i).2) :=
      measurable_snd.comp (measurable_pi_apply i)
    have hm2 : Measurable (fun S : Fin n → (Fin d → ℝ) × ℝ ↦
        signPred (evalP S (S i).1 - cand S m)) :=
      measurable_signPred.comp ((heval.comp
        (measurable_id.prodMk (measurable_fst.comp (measurable_pi_apply i)))).sub
          (hcand m))
    exact Measurable.ite (measurableSet_eq_fun hm1 hm2).compl measurable_const measurable_const
  let isBest : (Fin n → (Fin d → ℝ) × ℝ) → Fin (n + 1) → Prop :=
    fun S m ↦ (∀ m' : Fin (n + 1), lossCand S m ≤ lossCand S m') ∧
      ∀ m' : Fin (n + 1), m' < m → ¬ ∀ m'' : Fin (n + 1), lossCand S m' ≤ lossCand S m''
  have hisBest_meas : ∀ m : Fin (n + 1), MeasurableSet {S | isBest S m} := fun m ↦ by
    have heq : {S | isBest S m} =
        (⋂ m' : Fin (n + 1), {S | lossCand S m ≤ lossCand S m'}) ∩
        (⋂ m' : Fin (n + 1), ⋂ _ : m' < m,
          (⋂ m'' : Fin (n + 1), {S | lossCand S m' ≤ lossCand S m''})ᶜ) := by
      ext S; simp [isBest]
    rw [heq]
    refine (MeasurableSet.iInter fun m' ↦
      measurableSet_le (hlossCand_meas m) (hlossCand_meas m')).inter ?_
    refine MeasurableSet.iInter fun m' ↦ MeasurableSet.iInter fun _ ↦ ?_
    exact (MeasurableSet.iInter fun m'' ↦
      measurableSet_le (hlossCand_meas m') (hlossCand_meas m'')).compl
  refine Finset.measurable_sum Finset.univ fun m _ ↦ ?_
  exact Measurable.ite (hisBest_meas m) (hcand m) measurable_const

/-- Existence of a jointly Borel-measurable Algorithm 3 selector `gSel` outputting a valid
`IsAlgL2PolyOutput k S (gSel S)` for every sample `S : Fin n → (Fin d → ℝ) × ℝ`. -/
theorem exists_measurable_algL2PolyOutput (d k n : ℕ) :
    ∃ gSel : (Fin n → (Fin d → ℝ) × ℝ) → (Fin d → ℝ) → ℝ,
      Measurable (Function.uncurry gSel) ∧ ∀ S, IsAlgL2PolyOutput k S (gSel S) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun _ _ ↦ 1, measurable_const, fun S ↦ ?_⟩
    refine isAlgL2PolyOutput_iff.mpr ⟨0, 0, ⟨by norm_num, by norm_num⟩, ?_, fun φ _ ↦ ?_, ?_⟩
    · refine isEmpSqMinimizerDeg_iff.mpr ⟨zero_mem _, fun q _ ↦ ?_⟩
      simp [empiricalSqLoss_def]
    · simp [empiricalZeroOneLoss_def]
    · ext x; simp
  · let N : ℕ := Module.finrank ℝ (polyDegLE d k)
    have hN_eq : N = (k + d).choose d := by
      dsimp [N]; rw [polyDegLE_def, TauCeti.finrank_restrictTotalDegree, Fintype.card_fin]
    have hN_pos : 0 < N := hN_eq ▸ Nat.choose_pos (Nat.le_add_left d k)
    have : FiniteDimensional ℝ (polyDegLE d k) := Module.finite_of_finrank_pos hN_pos
    let B : Module.Basis (Fin N) ℝ (polyDegLE d k) := Module.finBasis ℝ (polyDegLE d k)
    let b : Fin N → MvPolynomial (Fin d) ℝ := fun j ↦ (B j).1
    let A : (Fin n → (Fin d → ℝ) × ℝ) → Matrix (Fin n) (Fin N) ℝ :=
      fun S i j ↦ MvPolynomial.eval (S i).1 (b j)
    let y : (Fin n → (Fin d → ℝ) × ℝ) → Fin n → ℝ := fun S i ↦ (S i).2
    let cSeq : ℕ → (Fin n → (Fin d → ℝ) × ℝ) → Fin N → ℝ := fun m S ↦
      ( (A S)ᵀ * A S + ((1 : ℝ) / ((m : ℝ) + 1)) • (1 : Matrix (Fin N) (Fin N) ℝ) )⁻¹ *ᵥ
        ((A S)ᵀ *ᵥ y S)
    have hA_cont : Continuous A := by
      refine continuous_matrix fun i j ↦ ?_
      have heval : Continuous (fun x : Fin d → ℝ ↦ MvPolynomial.eval x (b j)) := by
        induction b j using MvPolynomial.induction_on with
        | C a => simpa only [MvPolynomial.eval_C] using (continuous_const : Continuous fun _ ↦ a)
        | add p q hp hq => simp only [map_add]; exact hp.add hq
        | mul_X p r hp =>
          simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (continuous_apply r)
      exact heval.comp (continuous_fst.comp (continuous_apply i))
    have hy_cont : Continuous y :=
      continuous_pi fun i ↦ continuous_snd.comp (continuous_apply i)
    have h_mulVec_cont : ∀ {k₁ k₂ : ℕ}
        {F : (Fin n → (Fin d → ℝ) × ℝ) → Matrix (Fin k₁) (Fin k₂) ℝ}
        {v : (Fin n → (Fin d → ℝ) × ℝ) → Fin k₂ → ℝ},
        Continuous F → Continuous v → Continuous (fun S ↦ F S *ᵥ v S) := by
      intro k₁ k₂ F v hF hv; refine continuous_pi fun i ↦ ?_
      simp only [mulVec, dotProduct]; refine continuous_sum_univ fun j ↦ ?_
      exact ((continuous_apply j).comp ((continuous_apply i).comp hF)).mul
        ((continuous_apply j).comp hv)
    have hcSeq_cont : ∀ m : ℕ, Continuous (cSeq m) := fun m ↦ by
      let M : (Fin n → (Fin d → ℝ) × ℝ) → Matrix (Fin N) (Fin N) ℝ := fun S ↦
        (A S)ᵀ * A S + ((1 : ℝ) / ((m : ℝ) + 1)) • (1 : Matrix (Fin N) (Fin N) ℝ)
      have hM_cont : Continuous M :=
        ((hA_cont.matrix_transpose.matrix_mul hA_cont).add continuous_const)
      have hdet_cont : Continuous (fun S ↦ (M S).det) := hM_cont.matrix_det
      have hadj_cont : Continuous (fun S ↦ (M S).adjugate) := hM_cont.matrix_adjugate
      have hrhs_cont : Continuous (fun S ↦ (A S)ᵀ *ᵥ y S) :=
        h_mulVec_cont hA_cont.matrix_transpose hy_cont
      have heq_c : cSeq m = fun S ↦
          ((M S).det)⁻¹ • ((M S).adjugate *ᵥ ((A S)ᵀ *ᵥ y S)) := by
        ext S j
        dsimp [cSeq]
        rw [Matrix.inv_def, smul_mulVec, Ring.inverse_eq_inv]
        rfl
      rw [heq_c]
      exact (hdet_cont.inv₀ fun S ↦ ridge_matrix_det_ne_zero (A S)).smul
        (h_mulVec_cont hadj_cont hrhs_cont)
    have hc_opt_exists : ∀ S : Fin n → (Fin d → ℝ) × ℝ,
        ∃ c₀ : Fin N → ℝ, ∀ w : Fin N → ℝ,
          ∑ i : Fin n, (y S i - (A S *ᵥ c₀) i) ^ 2 ≤
            ∑ i : Fin n, (y S i - (A S *ᵥ w) i) ^ 2 := fun S ↦ by
      obtain ⟨p₀, hp₀⟩ := exists_empSqMinimizerDeg d k n S
      let c₀ : Fin N → ℝ := fun j ↦ B.repr ⟨p₀, (isEmpSqMinimizerDeg_iff.mp hp₀).1⟩ j
      refine ⟨c₀, fun w ↦ ?_⟩
      let q : MvPolynomial (Fin d) ℝ := ∑ j : Fin N, w j • b j
      have hq_mem : q ∈ polyDegLE d k :=
        Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (B j).2
      have hp₀_eq : p₀ = ∑ j : Fin N, c₀ j • b j := by
        have hsum := congrArg Subtype.val (B.sum_repr ⟨p₀, (isEmpSqMinimizerDeg_iff.mp hp₀).1⟩).symm
        simpa only [Submodule.coe_sum, SetLike.val_smul] using hsum
      have heval_eq : ∀ (r : Fin N → ℝ) (i : Fin n),
          MvPolynomial.eval (S i).1 (∑ j : Fin N, r j • b j) = (A S *ᵥ r) i := fun r i ↦ by
        simp only [map_sum, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, mulVec,
          dotProduct, A]
        exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      have hmin := (isEmpSqMinimizerDeg_iff.mp hp₀).2 q hq_mem
      rw [empiricalSqLoss_def, empiricalSqLoss_def] at hmin
      have hmin_sum : ∑ i : Fin n, ((S i).2 - MvPolynomial.eval (S i).1 p₀) ^ 2 ≤
          ∑ i : Fin n, ((S i).2 - MvPolynomial.eval (S i).1 q) ^ 2 :=
        le_of_mul_le_mul_left hmin (inv_pos.mpr (Nat.cast_pos.mpr hn))
      simpa only [y, hp₀_eq, q, heval_eq] using hmin_sum
    have hlim : ∀ S : Fin n → (Fin d → ℝ) × ℝ,
        ∃ cStar : Fin N → ℝ, A S *ᵥ cStar = A S *ᵥ (hc_opt_exists S).choose ∧
          Tendsto (fun m ↦ cSeq m S) atTop (𝓝 cStar) := fun S ↦
      ridge_tendsto_minNorm (A S) (y S) (hc_opt_exists S).choose (hc_opt_exists S).choose_spec
    let cLim : (Fin n → (Fin d → ℝ) × ℝ) → Fin N → ℝ := fun S ↦ (hlim S).choose
    have hcLim_meas : Measurable cLim :=
      (stronglyMeasurable_of_tendsto atTop (fun m ↦ (hcSeq_cont m).measurable.stronglyMeasurable)
        (tendsto_pi_nhds.mpr fun S ↦ (hlim S).choose_spec.2)).measurable
    let pMeas : (Fin n → (Fin d → ℝ) × ℝ) → MvPolynomial (Fin d) ℝ :=
      fun S ↦ ∑ j : Fin N, cLim S j • b j
    have hpMeas_min : ∀ S, IsEmpSqMinimizerDeg k S (pMeas S) := fun S ↦ by
      refine isEmpSqMinimizerDeg_iff.mpr ⟨
        Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (B j).2, fun q hq ↦ ?_⟩
      let w : Fin N → ℝ := fun j ↦ B.repr ⟨q, hq⟩ j
      have hq_eq : q = ∑ j : Fin N, w j • b j := by
        have hsum := congrArg Subtype.val (B.sum_repr ⟨q, hq⟩).symm
        simpa only [Submodule.coe_sum, SetLike.val_smul] using hsum
      have heval_eq : ∀ (r : Fin N → ℝ) (i : Fin n),
          MvPolynomial.eval (S i).1 (∑ j : Fin N, r j • b j) = (A S *ᵥ r) i := fun r i ↦ by
        simp only [map_sum, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, mulVec,
          dotProduct, A]
        exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [empiricalSqLoss_def, empiricalSqLoss_def]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
      calc ∑ i : Fin n, ((S i).2 - MvPolynomial.eval (S i).1 (pMeas S)) ^ 2
          = ∑ i : Fin n, (y S i - (A S *ᵥ cLim S) i) ^ 2 :=
              Finset.sum_congr rfl fun i _ ↦ by rw [heval_eq]
        _ = ∑ i : Fin n, (y S i - (A S *ᵥ (hc_opt_exists S).choose) i) ^ 2 := by
              rw [(hlim S).choose_spec.1]
        _ ≤ ∑ i : Fin n, (y S i - (A S *ᵥ w) i) ^ 2 := (hc_opt_exists S).choose_spec w
        _ = ∑ i : Fin n, ((S i).2 - MvPolynomial.eval (S i).1 q) ^ 2 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              conv_rhs => rw [hq_eq, heval_eq]
    have hpMeas_eval_meas :
        Measurable (fun q : (Fin n → (Fin d → ℝ) × ℝ) × (Fin d → ℝ) ↦
          MvPolynomial.eval q.2 (pMeas q.1)) := by
      have heq : (fun q : (Fin n → (Fin d → ℝ) × ℝ) × (Fin d → ℝ) ↦
            MvPolynomial.eval q.2 (pMeas q.1)) =
          fun q ↦ ∑ j : Fin N, cLim q.1 j * MvPolynomial.eval q.2 (b j) := by
        ext q
        simp only [pMeas, map_sum, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
      rw [heq]
      refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
      exact ((measurable_pi_apply j).comp (hcLim_meas.comp measurable_fst)).mul
        ((measurable_mvPolynomial_eval (b j)).comp measurable_snd)
    let evalP : (Fin n → (Fin d → ℝ) × ℝ) → (Fin d → ℝ) → ℝ :=
      fun S x ↦ MvPolynomial.eval x (pMeas S)
    let cand : (Fin n → (Fin d → ℝ) × ℝ) → Fin (n + 1) → ℝ := fun S m ↦
      Fin.cases (1 : ℝ) (fun i : Fin n ↦ max (-1 : ℝ) (min 1 (evalP S (S i).1))) m
    have hcand_mem : ∀ S m, cand S m ∈ Set.Icc (-1 : ℝ) 1 := fun S m ↦ by
      dsimp [cand]
      refine Fin.cases ⟨by norm_num, by norm_num⟩ (fun i ↦ ?_) m
      exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have hcand_meas : ∀ m : Fin (n + 1), Measurable (fun S ↦ cand S m) :=
      measurable_finCases_cand (fun S i ↦ evalP S (S i).1)
        (measurable_eval_sample evalP hpMeas_eval_meas)
    let lossCand : (Fin n → (Fin d → ℝ) × ℝ) → Fin (n + 1) → ℝ := fun S m ↦
      empiricalZeroOneLoss S (fun x ↦ signPred (evalP S x - cand S m))
    let isBest : (Fin n → (Fin d → ℝ) × ℝ) → Fin (n + 1) → Prop :=
      fun S m ↦ (∀ m' : Fin (n + 1), lossCand S m ≤ lossCand S m') ∧
        ∀ m' : Fin (n + 1), m' < m → ¬ ∀ m'' : Fin (n + 1), lossCand S m' ≤ lossCand S m''
    let θMeas : (Fin n → (Fin d → ℝ) × ℝ) → ℝ := fun S ↦
      ∑ m : Fin (n + 1), if isBest S m then cand S m else 0
    have hθMeas_meas : Measurable θMeas :=
      measurable_best_threshold evalP hpMeas_eval_meas cand hcand_meas
    have hθ_uniq : ∀ S, ∃! m : Fin (n + 1), isBest S m := fun S ↦ by
      obtain ⟨m₀, _, hm₀_min⟩ := Finset.exists_min_image _ (lossCand S) Finset.univ_nonempty
      let minSet : Finset (Fin (n + 1)) := Finset.univ.filter fun m ↦
        ∀ m' : Fin (n + 1), lossCand S m ≤ lossCand S m'
      have hne : minSet.Nonempty :=
        ⟨m₀, Finset.mem_filter.mpr ⟨Finset.mem_univ m₀, fun m' ↦ hm₀_min m' (Finset.mem_univ m')⟩⟩
      let mStar : Fin (n + 1) := minSet.min' hne
      refine ⟨mStar, ⟨(Finset.mem_filter.mp (minSet.min'_mem hne)).2, fun m' hm' hall ↦
        not_lt_of_ge (minSet.min'_le m'
          (Finset.mem_filter.mpr ⟨Finset.mem_univ m', hall⟩)) hm'⟩, fun m ⟨hm1, hm2⟩ ↦ ?_⟩
      by_contra hne_m
      rcases lt_or_gt_of_ne hne_m with hlt | hgt
      · exact not_lt_of_ge (minSet.min'_le m
          (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm1⟩)) hlt
      · exact hm2 mStar hgt (Finset.mem_filter.mp (minSet.min'_mem hne)).2
    have hθ_spec : ∀ S, θMeas S ∈ Set.Icc (-1 : ℝ) 1 ∧
        ∀ φ ∈ Set.Icc (-1 : ℝ) 1,
          empiricalZeroOneLoss S (fun x ↦ signPred (MvPolynomial.eval x (pMeas S) - θMeas S)) ≤
            empiricalZeroOneLoss S (fun x ↦ signPred (MvPolynomial.eval x (pMeas S) - φ)) := by
      intro S
      obtain ⟨mStar, hmStar, hmStar_uniq⟩ := hθ_uniq S
      have hθ_eq : θMeas S = cand S mStar := by
        dsimp [θMeas]
        rw [Finset.sum_eq_single mStar
          (fun m _ hne ↦ ite_eq_right_iff.mpr fun hm ↦ absurd (hmStar_uniq m hm) hne)
          (fun h ↦ absurd (Finset.mem_univ mStar) h)]
        exact ite_eq_left_iff.mpr fun h ↦ absurd hmStar h
      rw [hθ_eq]
      refine ⟨hcand_mem S mStar, fun φ hφ ↦ ?_⟩
      obtain ⟨mφ, _, hmφ_eq⟩ := exists_best_threshold_fin
        (fun i ↦ MvPolynomial.eval (S i).1 (pMeas S)) φ hφ
      have hloss_eq : empiricalZeroOneLoss S
            (fun x ↦ signPred (MvPolynomial.eval x (pMeas S) - φ)) = lossCand S mφ := by
        dsimp [lossCand, cand, evalP]
        rw [empiricalZeroOneLoss_def, empiricalZeroOneLoss_def]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hmφ_eq i]
      rw [hloss_eq]
      exact hmStar.1 mφ
    refine ⟨fun S x ↦ signPred (MvPolynomial.eval x (pMeas S) - θMeas S), ?_, fun S ↦ ?_⟩
    · exact measurable_signPred.comp (hpMeas_eval_meas.sub (hθMeas_meas.comp measurable_fst))
    · exact isAlgL2PolyOutput_iff.mpr
        ⟨pMeas S, θMeas S, (hθ_spec S).1, hpMeas_min S, (hθ_spec S).2, rfl⟩

end MeasurableSelector

/-! ### 3. Expected-Risk Theorems (`thm:L2 polynomials`, `Proofs/proof_thm_L2_polynomials.tex`) -/

section ExpectedRisk

private lemma algL2Poly_error_mem_polyErrorSets {d k n : ℕ} {S : Fin n → (Fin d → ℝ) × ℝ}
    {g : (Fin d → ℝ) → ℝ} (hg : IsAlgL2PolyOutput k S g) :
    {q : (Fin d → ℝ) × ℝ | q.2 ≠ g q.1} ∈ polyErrorSets d k := by
  obtain ⟨p, θ, _, hp_min, _, rfl⟩ := isAlgL2PolyOutput_iff.mp hg
  have hp_mem : p ∈ polyDegLE d k := (isEmpSqMinimizerDeg_iff.mp hp_min).1
  refine mem_polyErrorSets_iff.mpr ⟨p - MvPolynomial.C θ, Submodule.sub_mem _ hp_mem ?_, ?_⟩
  · exact mem_polyDegLE_iff.mpr (by rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le k)
  · ext q; simp

private lemma zeroOneLoss_sub_empirical_le_polyErrorSets {d k n : ℕ} (hn : 0 < n)
    (D : Measure ((Fin d → ℝ) × ℝ)) [IsProbabilityMeasure D] {S : Fin n → (Fin d → ℝ) × ℝ}
    {g : (Fin d → ℝ) → ℝ} (hg : IsAlgL2PolyOutput k S g) :
    zeroOneLoss D g - empiricalZeroOneLoss S g ≤
      empiricalSupDiscrepancy D (indicatorClass (polyErrorSets d k)) S := by
  let E : Set ((Fin d → ℝ) × ℝ) := {q | q.2 ≠ g q.1}
  have hE_mem : E ∈ polyErrorSets d k := algL2Poly_error_mem_polyErrorSets hg
  have hE_meas : MeasurableSet E := measurableSet_of_mem_polyErrorSets hE_mem
  have hE_ind : E.indicator (1 : ((Fin d → ℝ) × ℝ) → ℝ) ∈ indicatorClass (polyErrorSets d k) :=
    indicator_mem_indicatorClass hE_mem
  have hint_eq : ∫ q, E.indicator (1 : ((Fin d → ℝ) × ℝ) → ℝ) q ∂D = zeroOneLoss D g := by
    rw [zeroOneLoss_def, integral_indicator hE_meas]
    simp only [Pi.one_apply, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
    rfl
  have hemp_eq : empiricalExpectation S (E.indicator (1 : ((Fin d → ℝ) × ℝ) → ℝ)) =
      empiricalZeroOneLoss S g := by
    rw [empiricalExpectation_def, empiricalZeroOneLoss_def, Fintype.card_fin]
    exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by rw [Set.indicator_apply]; simp [E])
  have hbdd : BddAbove ((fun f ↦ |empiricalExpectation S f - ∫ q, f q ∂D|) ''
      indicatorClass (polyErrorSets d k)) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    have hf_le : ∀ q, |f q| ≤ 1 := abs_le_one_of_mem_indicatorClass hf
    have hemp_le : |empiricalExpectation S f| ≤ 1 := by
      rw [empiricalExpectation_def, Fintype.card_fin, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
      calc (n : ℝ)⁻¹ * |∑ i : Fin n, f (S i)|
          ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |f (S i)| := mul_le_mul_of_nonneg_left
              (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr (Nat.cast_nonneg n))
        _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (1 : ℝ) := mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i _ ↦ hf_le (S i)) (inv_nonneg.mpr (Nat.cast_nonneg n))
        _ = 1 := by simp [(Nat.cast_ne_zero.mpr hn.ne')]
    have hint_le : |∫ q, f q ∂D| ≤ 1 := by
      by_cases hi : Integrable f D
      · calc |∫ q, f q ∂D| ≤ ∫ q, |f q| ∂D := by
              simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm f
          _ ≤ ∫ _ : (Fin d → ℝ) × ℝ, (1 : ℝ) ∂D :=
              integral_mono hi.abs (integrable_const (1 : ℝ)) hf_le
          _ = 1 := by simp
      · rw [integral_undef hi, abs_zero]; exact zero_le_one
    exact (abs_sub _ _).trans (by linarith)
  have hdiff : |empiricalExpectation S (E.indicator 1) -
      ∫ q, E.indicator (1 : ((Fin d → ℝ) × ℝ) → ℝ) q ∂D| ≤
      empiricalSupDiscrepancy D (indicatorClass (polyErrorSets d k)) S :=
    abs_sub_le_empiricalSupDiscrepancy hbdd hE_ind
  rw [hemp_eq, hint_eq, abs_sub_comm] at hdiff
  exact (le_abs_self _).trans hdiff

private lemma integrable_empiricalSupDiscrepancy_polyErrorSets {d k n : ℕ} (hn : 0 < n)
    (D : Measure ((Fin d → ℝ) × ℝ)) [IsProbabilityMeasure D] :
    Integrable (empiricalSupDiscrepancy D (indicatorClass (polyErrorSets d k)))
      (Measure.pi fun _ : Fin n ↦ D) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨ℱ₀, hsub, hcount, happrox⟩ :=
    hasCountablePointwiseDense_indicatorClass_polyErrorSets d k
  have heq : empiricalSupDiscrepancy (κ := Fin n) D (indicatorClass (polyErrorSets d k)) =
      empiricalSupDiscrepancy (κ := Fin n) D ℱ₀ := funext fun S ↦
    empiricalSupDiscrepancy_eq_of_pointwiseDense (κ := Fin n) D hsub
      (fun _ hf ↦ measurable_of_mem_indicatorClass
        (fun _ h ↦ measurableSet_of_mem_polyErrorSets h) hf)
      (fun _ hf z ↦ abs_le_one_of_mem_indicatorClass hf z) happrox S
  rw [heq]
  exact integrable_empiricalSupDiscrepancy_of_bdd (P := D) (κ := Fin n) hcount
    (fun _ hf ↦ measurable_of_mem_indicatorClass
      (fun _ h ↦ measurableSet_of_mem_polyErrorSets h) (hsub hf))
    zero_le_one (fun _ hf a ↦ abs_le_one_of_mem_indicatorClass (hsub hf) a)

private lemma measurable_zeroOneLoss_comp {d n : ℕ} (D : Measure ((Fin d → ℝ) × ℝ))
    [IsProbabilityMeasure D] {gSel : (Fin n → (Fin d → ℝ) × ℝ) → (Fin d → ℝ) → ℝ}
    (hgMeas : Measurable (Function.uncurry gSel)) :
    Measurable (fun S : Fin n → (Fin d → ℝ) × ℝ ↦ zeroOneLoss D (gSel S)) := by
  let E : Set (((Fin d → ℝ) × ℝ) × (Fin n → (Fin d → ℝ) × ℝ)) :=
    {q | q.1.2 ≠ gSel q.2 q.1.1}
  have hE_meas : MeasurableSet E := by
    have hm1 : Measurable (fun q : ((Fin d → ℝ) × ℝ) × (Fin n → (Fin d → ℝ) × ℝ) ↦ q.1.2) :=
      measurable_snd.comp measurable_fst
    have hm2 : Measurable (fun q : ((Fin d → ℝ) × ℝ) × (Fin n → (Fin d → ℝ) × ℝ) ↦
        gSel q.2 q.1.1) :=
      hgMeas.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
    exact (measurableSet_eq_fun hm1 hm2).compl
  let f : ((Fin d → ℝ) × ℝ) × (Fin n → (Fin d → ℝ) × ℝ) → ℝ≥0∞ := E.indicator (fun _ ↦ 1)
  have hf_meas : Measurable f := measurable_const.indicator hE_meas
  have hlint_meas : Measurable (fun S : Fin n → (Fin d → ℝ) × ℝ ↦ ∫⁻ q, f (q, S) ∂D) :=
    hf_meas.lintegral_prod_left'
  have heq : (fun S : Fin n → (Fin d → ℝ) × ℝ ↦ zeroOneLoss D (gSel S)) =
      fun S ↦ (∫⁻ q, f (q, S) ∂D).toReal := by
    ext S
    rw [zeroOneLoss_def, Measure.real_def]
    congr 1
    have hm2 : Measurable (gSel S) := hgMeas.comp (measurable_const.prodMk measurable_id)
    rw [← lintegral_indicator_one (measurableSet_ne_pred hm2)]
    refine lintegral_congr fun q ↦ ?_
    simp only [f, E, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  rw [heq]
  exact ENNReal.measurable_toReal.comp hlint_meas

private lemma measurable_empiricalZeroOneLoss_comp {d n : ℕ}
    {gSel : (Fin n → (Fin d → ℝ) × ℝ) → (Fin d → ℝ) → ℝ}
    (hgMeas : Measurable (Function.uncurry gSel)) :
    Measurable (fun S : Fin n → (Fin d → ℝ) × ℝ ↦ empiricalZeroOneLoss S (gSel S)) := by
  simp_rw [empiricalZeroOneLoss_def]
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
  have hm1 : Measurable (fun S : Fin n → (Fin d → ℝ) × ℝ ↦ (S i).2) :=
    measurable_snd.comp (measurable_pi_apply i)
  have hm2 : Measurable (fun S : Fin n → (Fin d → ℝ) × ℝ ↦ gSel S (S i).1) :=
    hgMeas.comp (measurable_id.prodMk (measurable_fst.comp (measurable_pi_apply i)))
  exact Measurable.ite (measurableSet_eq_fun hm1 hm2).compl measurable_const measurable_const

private lemma ae_bool_sample_poly {d : ℕ} (D : Measure ((Fin d → ℝ) × ℝ)) [IsProbabilityMeasure D]
    (hD : IsBoolLabel D) (n : ℕ) :
    ∀ᵐ S ∂(Measure.pi fun _ : Fin n ↦ D), ∀ i : Fin n, (S i).2 = 1 ∨ (S i).2 = -1 := by
  refine ae_all_iff.mpr fun i ↦ ?_
  have hmap : (Measure.pi fun _ : Fin n ↦ D).map (fun S : Fin n → (Fin d → ℝ) × ℝ ↦ S i) = D :=
    (measurePreserving_eval (fun _ : Fin n ↦ D) i).map_eq
  exact ae_of_ae_map (measurable_pi_apply i).aemeasurable (hmap.symm ▸ isBoolLabel_iff.mp hD)

private lemma integrable_empiricalSqLoss {d n : ℕ} (D : Measure ((Fin d → ℝ) × ℝ))
    [IsProbabilityMeasure D] {h : (Fin d → ℝ) → ℝ}
    (hInt : Integrable (fun p : (Fin d → ℝ) × ℝ ↦ (p.2 - h p.1) ^ 2) D) :
    Integrable (fun S : Fin n → (Fin d → ℝ) × ℝ ↦ empiricalSqLoss S h)
      (Measure.pi fun _ : Fin n ↦ D) := by
  have heq : (fun S : Fin n → (Fin d → ℝ) × ℝ ↦ empiricalSqLoss S h) =
      fun S ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ((S i).2 - h (S i).1) ^ 2 := by
    ext S; rw [empiricalSqLoss_def]
  rw [heq]
  refine (integrable_finsetSum Finset.univ fun i _ ↦ ?_).const_mul _
  exact (measurePreserving_eval (fun _ : Fin n ↦ D) i).integrable_comp_of_integrable hInt

private lemma integral_empiricalSqLoss_eq_sqLoss {d n : ℕ} (hn : 0 < n)
    (D : Measure ((Fin d → ℝ) × ℝ)) [IsProbabilityMeasure D] {h : (Fin d → ℝ) → ℝ}
    (hh_meas : Measurable h) (hInt : Integrable (fun p : (Fin d → ℝ) × ℝ ↦ (p.2 - h p.1) ^ 2) D) :
    ∫ S : Fin n → (Fin d → ℝ) × ℝ, empiricalSqLoss S h ∂(Measure.pi fun _ : Fin n ↦ D) =
      sqLoss D h := by
  let Pn : Measure (Fin n → (Fin d → ℝ) × ℝ) := Measure.pi fun _ : Fin n ↦ D
  have hi_int : ∀ i : Fin n,
      Integrable (fun S : Fin n → (Fin d → ℝ) × ℝ ↦ ((S i).2 - h (S i).1) ^ 2) Pn := fun i ↦
    (measurePreserving_eval (fun _ : Fin n ↦ D) i).integrable_comp_of_integrable hInt
  have hi_eq : ∀ i : Fin n,
      ∫ S : Fin n → (Fin d → ℝ) × ℝ, ((S i).2 - h (S i).1) ^ 2 ∂Pn = sqLoss D h := fun i ↦ by
    have hmap : Pn.map (fun S : Fin n → (Fin d → ℝ) × ℝ ↦ S i) = D :=
      (measurePreserving_eval (fun _ : Fin n ↦ D) i).map_eq
    have hsm : AEStronglyMeasurable (fun p : (Fin d → ℝ) × ℝ ↦ (p.2 - h p.1) ^ 2)
        (Pn.map (fun S : Fin n → (Fin d → ℝ) × ℝ ↦ S i)) := by
      rw [hmap]
      exact ((measurable_snd.sub (hh_meas.comp measurable_fst)).pow_const 2).aestronglyMeasurable
    have hint_map := integral_map (μ := Pn) (measurable_pi_apply i).aemeasurable hsm
    rw [hmap] at hint_map
    exact hint_map.symm.trans (sqLoss_def D h).symm
  have heq : (fun S : Fin n → (Fin d → ℝ) × ℝ ↦ empiricalSqLoss S h) =
      fun S ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ((S i).2 - h (S i).1) ^ 2 := by
    ext S; rw [empiricalSqLoss_def]
  rw [heq, integral_const_mul, MeasureTheory.integral_finsetSum Finset.univ (fun i _ ↦ hi_int i)]
  simp_rw [hi_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hn0]

private lemma integrable_zeroOneLoss_comp {d n : ℕ} (D : Measure ((Fin d → ℝ) × ℝ))
    [IsProbabilityMeasure D] {gSel : (Fin n → (Fin d → ℝ) × ℝ) → (Fin d → ℝ) → ℝ}
    (hgMeas : Measurable (Function.uncurry gSel)) :
    Integrable (fun S : Fin n → (Fin d → ℝ) × ℝ ↦ zeroOneLoss D (gSel S))
      (Measure.pi fun _ : Fin n ↦ D) := by
  refine (integrable_const (1 : ℝ)).mono'
    (measurable_zeroOneLoss_comp D hgMeas).aestronglyMeasurable ?_
  refine ae_of_all _ fun S ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (zeroOneLoss_nonneg D _)]
  exact zeroOneLoss_le_one D _

private lemma integrable_empiricalZeroOneLoss_comp {d n : ℕ} (hn : 0 < n)
    (D : Measure ((Fin d → ℝ) × ℝ)) [IsProbabilityMeasure D]
    {gSel : (Fin n → (Fin d → ℝ) × ℝ) → (Fin d → ℝ) → ℝ}
    (hgMeas : Measurable (Function.uncurry gSel)) :
    Integrable (fun S ↦ empiricalZeroOneLoss S (gSel S)) (Measure.pi fun _ : Fin n ↦ D) := by
  refine (integrable_const (1 : ℝ)).mono'
    (measurable_empiricalZeroOneLoss_comp hgMeas).aestronglyMeasurable ?_
  refine ae_of_all _ fun S ↦ ?_
  have hnn : 0 ≤ empiricalZeroOneLoss S (gSel S) := by
    rw [empiricalZeroOneLoss_def]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
      (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
  have hle : empiricalZeroOneLoss S (gSel S) ≤ 1 := by
    rw [empiricalZeroOneLoss_def]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsum : ∑ i : Fin n, (if (S i).2 ≠ gSel S (S i).1 then (1 : ℝ) else 0) ≤ n := by
      calc _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
        _ = n := by simp
    calc (n : ℝ)⁻¹ * _ ≤ (n : ℝ)⁻¹ * n := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 1 := inv_mul_cancel₀ hn_pos.ne'
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact hle

private lemma expected_empiricalZeroOneLoss_algL2Poly_le {d k n : ℕ} (hn : 0 < n)
    (D : Measure ((Fin d → ℝ) × ℝ)) [IsProbabilityMeasure D] (hD : IsBoolLabel D)
    {𝒞 : Set ((Fin d → ℝ) → ℝ)} (h𝒞_ne : 𝒞.Nonempty) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (h𝒞_bool : ∀ c ∈ 𝒞, IsBoolFunc c ∧ Measurable c)
    (hL2 : ∀ c ∈ 𝒞, ∃ p ∈ polyDegLE d k,
      Integrable (fun x : Fin d → ℝ ↦ (c x - MvPolynomial.eval x p) ^ 2) (D.map Prod.fst) ∧
      ∫ x : Fin d → ℝ, (c x - MvPolynomial.eval x p) ^ 2 ∂(D.map Prod.fst) ≤ ε ^ 2)
    {gSel : (Fin n → (Fin d → ℝ) × ℝ) → (Fin d → ℝ) → ℝ}
    (hgMeas : Measurable (Function.uncurry gSel))
    (hgAlg : ∀ S, (∀ i, (S i).2 = 1 ∨ (S i).2 = -1) → IsAlgL2PolyOutput k S (gSel S)) :
    ∫ S : Fin n → (Fin d → ℝ) × ℝ, empiricalZeroOneLoss S (gSel S)
        ∂(Measure.pi fun _ : Fin n ↦ D) ≤
      2 * polyApproxOpt D 𝒞 + (5 / 2 : ℝ) * ε := by
  let Pn : Measure (Fin n → (Fin d → ℝ) × ℝ) := Measure.pi fun _ : Fin n ↦ D
  have hemp_int : Integrable (fun S ↦ empiricalZeroOneLoss S (gSel S)) Pn :=
    integrable_empiricalZeroOneLoss_comp hn D hgMeas
  suffices hforall : ∀ c ∈ 𝒞,
      ∫ S : Fin n → (Fin d → ℝ) × ℝ, empiricalZeroOneLoss S (gSel S) ∂Pn ≤
        2 * zeroOneLoss D c + (5 / 2 : ℝ) * ε by
    have hle_inf : ∫ S, empiricalZeroOneLoss S (gSel S) ∂Pn - (5 / 2 : ℝ) * ε ≤
        2 * polyApproxOpt D 𝒞 := by
      rw [polyApproxOpt_def]
      have hle_2 : ∀ r ∈ zeroOneLoss D '' 𝒞,
          ∫ S, empiricalZeroOneLoss S (gSel S) ∂Pn - (5 / 2 : ℝ) * ε ≤ 2 * r := by
        rintro _ ⟨c, hc, rfl⟩
        linarith [hforall c hc]
      have himg_ne : (zeroOneLoss D '' 𝒞).Nonempty := ⟨_, _, h𝒞_ne.some_mem, rfl⟩
      have hbdd : BddBelow (zeroOneLoss D '' 𝒞) :=
        ⟨0, fun _ ⟨_, _, heq⟩ ↦ heq ▸ zeroOneLoss_nonneg D _⟩
      have hdiv : (∫ S, empiricalZeroOneLoss S (gSel S) ∂Pn - (5 / 2 : ℝ) * ε) / 2 ≤
          sInf (zeroOneLoss D '' 𝒞) :=
        le_csInf himg_ne fun r hr ↦ by linarith [hle_2 r hr]
      linarith
    linarith
  intro c hc
  obtain ⟨p, hp_deg, hp_int, hp_L2⟩ := hL2 c hc
  have hp_meas : Measurable (fun x : Fin d → ℝ ↦ MvPolynomial.eval x p) :=
    measurable_mvPolynomial_eval p
  have hsq_int : Integrable (fun q : (Fin d → ℝ) × ℝ ↦ (q.2 - MvPolynomial.eval q.1 p) ^ 2) D := by
    let f : (Fin d → ℝ) × ℝ → ℝ := fun q ↦ q.2 - c q.1
    let g : (Fin d → ℝ) × ℝ → ℝ := fun q ↦ c q.1 - MvPolynomial.eval q.1 p
    have hg_int : Integrable (fun q : (Fin d → ℝ) × ℝ ↦ g q ^ 2) D :=
      hp_int.comp_measurable measurable_fst
    have hbound : Integrable (fun q : (Fin d → ℝ) × ℝ ↦ 8 + 2 * g q ^ 2) D :=
      (integrable_const (8 : ℝ)).add (hg_int.const_mul 2)
    refine hbound.mono'
      ((measurable_snd.sub (hp_meas.comp measurable_fst)).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hD.abs_ae_eq_one] with q hq
    have htri : |f q| ≤ 2 := by
      dsimp [f]
      calc |q.2 - c q.1| ≤ |q.2| + |c q.1| := abs_sub _ _
        _ = 1 + 1 := by rw [hq, (h𝒞_bool c hc).1.abs_eq_one q.1]
        _ = 2 := by norm_num
    have hf2 : f q ^ 2 ≤ 4 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (f q)]
    have hfg : (q.2 - MvPolynomial.eval q.1 p) ^ 2 = (f q + g q) ^ 2 := by
      dsimp [f, g]; ring
    rw [Real.norm_eq_abs, abs_sq, hfg]
    nlinarith [sq_nonneg (f q - g q)]
  have hae : (fun S : Fin n → (Fin d → ℝ) × ℝ ↦ empiricalZeroOneLoss S (gSel S)) ≤ᵐ[Pn]
      fun S ↦ (1 / 2 : ℝ) * empiricalSqLoss S (fun x ↦ MvPolynomial.eval x p) := by
    filter_upwards [ae_bool_sample_poly D hD n] with S hS
    exact empiricalZeroOneLoss_algL2Poly_le hn hS (hgAlg S hS) hp_deg
  have hrhs_int : Integrable
      (fun S : Fin n → (Fin d → ℝ) × ℝ ↦
        (1 / 2 : ℝ) * empiricalSqLoss S (fun x ↦ MvPolynomial.eval x p)) Pn :=
    (integrable_empiricalSqLoss D hsq_int).const_mul (1 / 2 : ℝ)
  have h1 := integral_mono_ae hemp_int hrhs_int hae
  rw [integral_const_mul, integral_empiricalSqLoss_eq_sqLoss hn D hp_meas hsq_int] at h1
  have h2 := sqLoss_approx_poly_le D hD (h𝒞_bool c hc).1 (h𝒞_bool c hc).2 hε0 hp_int hp_L2
  have hsqrt_le : √(zeroOneLoss D c) ≤ 1 := Real.sqrt_le_one.mpr (zeroOneLoss_le_one D c)
  have hε_sq : ε ^ 2 ≤ ε := by nlinarith
  have hprod_le : 2 * √(zeroOneLoss D c) * ε ≤ 2 * ε := by nlinarith
  linarith

/-- Valid expected-risk envelope (`Proofs/proof_thm_L2_polynomials.tex:1-45`, with exact binomial
VC dimension `(k + d).choose d`):
$\mathbb{E}[\mathcal{L}_D(\hat{g})] \le 2 P_{\mathrm{opt}} + \frac{5}{2}\varepsilon +
2\sqrt{\frac{2(\binom{k+d}{d}\log(n+1) + \log 2)}{n}}$. -/
theorem thm_l2_polynomials_envelope {d k n : ℕ} (hn : 0 < n)
    (D : Measure ((Fin d → ℝ) × ℝ)) [IsProbabilityMeasure D] (hD : IsBoolLabel D)
    {𝒞 : Set ((Fin d → ℝ) → ℝ)} (h𝒞_ne : 𝒞.Nonempty) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (h𝒞 : IsPolyApproxClass (D.map Prod.fst) ε k 𝒞)
    {gSel : (Fin n → (Fin d → ℝ) × ℝ) → (Fin d → ℝ) → ℝ}
    (hgMeas : Measurable (Function.uncurry gSel))
    (hgAlg : ∀ S, (∀ i, (S i).2 = 1 ∨ (S i).2 = -1) → IsAlgL2PolyOutput k S (gSel S)) :
    ∫ S : Fin n → (Fin d → ℝ) × ℝ, zeroOneLoss D (gSel S)
        ∂(Measure.pi fun _ : Fin n ↦ D) ≤
      2 * polyApproxOpt D 𝒞 + (5 / 2 : ℝ) * ε +
        2 * √(2 * (((k + d).choose d : ℝ) * Real.log ((n : ℝ) + 1) + Real.log 2) / n) := by
  rw [isPolyApproxClass_def] at h𝒞
  obtain ⟨h𝒞_bool, hL2⟩ := h𝒞
  let Pn : Measure (Fin n → (Fin d → ℝ) × ℝ) := Measure.pi fun _ : Fin n ↦ D
  have hloss_int : Integrable (fun S : Fin n → (Fin d → ℝ) × ℝ ↦ zeroOneLoss D (gSel S)) Pn :=
    integrable_zeroOneLoss_comp D hgMeas
  have hemp_int : Integrable (fun S ↦ empiricalZeroOneLoss S (gSel S)) Pn :=
    integrable_empiricalZeroOneLoss_comp hn D hgMeas
  have hdisc_int : Integrable (empiricalSupDiscrepancy D (indicatorClass (polyErrorSets d k))) Pn :=
    integrable_empiricalSupDiscrepancy_polyErrorSets hn D
  have hae : (fun S : Fin n → (Fin d → ℝ) × ℝ ↦ zeroOneLoss D (gSel S)) ≤ᵐ[Pn]
      fun S ↦ empiricalZeroOneLoss S (gSel S) +
        empiricalSupDiscrepancy D (indicatorClass (polyErrorSets d k)) S := by
    filter_upwards [ae_bool_sample_poly D hD n] with S hS
    have h1 := zeroOneLoss_sub_empirical_le_polyErrorSets hn D (hgAlg S hS)
    linarith
  have hmono := (integral_mono_ae hloss_int (hemp_int.add hdisc_int) hae).trans_eq
    (integral_add hemp_int hdisc_int)
  have h1 := expected_empiricalZeroOneLoss_algL2Poly_le hn D hD h𝒞_ne hε0 hε1 h𝒞_bool hL2
    hgMeas hgAlg
  have h2 := integral_empiricalSupDiscrepancy_polyErrorSets_le (d := d) (k := k) hn D
  linarith

private lemma mul_log_exp_div_mono {a b n : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbn : b ≤ n) :
    a * Real.log (Real.exp 1 * n / a) ≤ b * Real.log (Real.exp 1 * n / b) := by
  have hb_pos : 0 < b := lt_of_lt_of_le ha hab
  have hn_pos : 0 < n := lt_of_lt_of_le hb_pos hbn
  have h_e : Real.exp 1 ≤ Real.exp 1 * n / b := by
    rw [le_div_iff₀ hb_pos]
    nlinarith [Real.exp_pos 1]
  have hlog_ge : 1 ≤ Real.log (Real.exp 1 * n / b) :=
    (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos 1) h_e)
  have hsplit : Real.log (Real.exp 1 * n / a) =
      Real.log (Real.exp 1 * n / b) + Real.log (b / a) := by
    have heq : Real.exp 1 * n / a = (Real.exp 1 * n / b) * (b / a) := by
      field_simp [ha.ne', hb_pos.ne']
    rw [heq, Real.log_mul (by positivity) (by positivity)]
  have hlog_ba : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb_pos ha)
  have ha_mul : a * Real.log (b / a) ≤ b - a := by
    calc a * Real.log (b / a) ≤ a * (b / a - 1) := mul_le_mul_of_nonneg_left hlog_ba ha.le
      _ = b - a := by field_simp [ha.ne']
  have hba_mul : b - a ≤ (b - a) * Real.log (Real.exp 1 * n / b) :=
    le_mul_of_one_le_right (sub_nonneg.mpr hab) hlog_ge
  rw [hsplit]
  nlinarith

private lemma integral_empiricalSupDiscrepancy_polyErrorSets_exp_le {d k n : ℕ} (hd : 2 ≤ d)
    (hn : d ^ (k + 1) ≤ n) (D : Measure ((Fin d → ℝ) × ℝ)) [IsProbabilityMeasure D] :
    ∫ S : Fin n → (Fin d → ℝ) × ℝ,
        empiricalSupDiscrepancy D (indicatorClass (polyErrorSets d k)) S
          ∂(Measure.pi fun _ : Fin n ↦ D) ≤
      3 * √((2 * (d : ℝ) ^ (k + 1) / n) *
        Real.log (Real.exp 1 * n / (d : ℝ) ^ (k + 1))) := by
  let vc : ℕ := (k + d).choose d
  have hvc_pos : 1 ≤ vc := Nat.choose_pos (Nat.le_add_left d k)
  have hvc_le_pow : vc ≤ d ^ (k + 1) := choose_add_le_pow_succ hd
  have hvc_le_n : vc ≤ n := hvc_le_pow.trans hn
  have hpow_ge : 2 ≤ d ^ (k + 1) := by
    calc 2 ≤ d := hd
      _ = d ^ 1 := (pow_one d).symm
      _ ≤ d ^ (k + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_add_left 1 k)
  have hn_pos : 0 < n := (hvc_pos.trans hvc_le_n)
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  obtain ⟨ℱ₀, hsub, hcount, happrox⟩ :=
    hasCountablePointwiseDense_indicatorClass_polyErrorSets d k
  have heq : (fun S : Fin n → (Fin d → ℝ) × ℝ ↦
        empiricalSupDiscrepancy D (indicatorClass (polyErrorSets d k)) S) =
      fun S : Fin n → (Fin d → ℝ) × ℝ ↦ empiricalSupDiscrepancy D ℱ₀ S := funext fun S ↦
    empiricalSupDiscrepancy_eq_of_pointwiseDense (κ := Fin n) D hsub
      (fun _ hf ↦ measurable_of_mem_indicatorClass
        (fun _ h ↦ measurableSet_of_mem_polyErrorSets h) hf)
      (fun _ hf z ↦ abs_le_one_of_mem_indicatorClass hf z) happrox S
  rw [heq]
  have hsym := integral_empiricalSupDiscrepancy_le_two_mul_of_bdd (κ := Fin n) D hcount
    (fun _ hf ↦ measurable_of_mem_indicatorClass
      (fun _ h ↦ measurableSet_of_mem_polyErrorSets h) (hsub hf))
    zero_le_one (fun _ hf a ↦ abs_le_one_of_mem_indicatorClass (hsub hf) a)
  have hrad_pt : ∀ S : Fin n → (Fin d → ℝ) × ℝ,
      absEmpiricalRademacherComplexity ℱ₀ S ≤
        √(2 * ((vc : ℝ) * Real.log (Real.exp 1 * n / vc) + Real.log 2) / n) := fun S ↦ by
    let 𝒞₀ : Set (Set ((Fin d → ℝ) × ℝ)) :=
      {E ∈ polyErrorSets d k | E.indicator (1 : ((Fin d → ℝ) × ℝ) → ℝ) ∈ ℱ₀}
    have hsubC : 𝒞₀ ⊆ polyErrorSets d k := fun _ h ↦ h.1
    have hℱ₀_eq : ℱ₀ = indicatorClass 𝒞₀ := by
      ext f
      constructor
      · intro hf
        obtain ⟨E, hE, rfl⟩ := hsub hf
        exact indicator_mem_indicatorClass ⟨hE, hf⟩
      · rintro ⟨E, hE, rfl⟩
        exact hE.2
    have h𝒞₀_ne : 𝒞₀.Nonempty := by
      have hne_err : (polyErrorSets d k).Nonempty :=
        ⟨_, mem_polyErrorSets_iff.mpr ⟨0, zero_mem _, rfl⟩⟩
      obtain ⟨E, hE⟩ := hne_err
      obtain ⟨u, hu, _⟩ := happrox (E.indicator 1) (indicator_mem_indicatorClass hE)
      obtain ⟨E₀, hE₀_mem, _⟩ := hℱ₀_eq ▸ hu 0
      exact ⟨E₀, hE₀_mem⟩
    have hvc₀ : HasVCDimLe 𝒞₀ vc := (hasVCDimLe_polyErrorSets d k).mono_left hsubC
    have htrace : ((tupleTrace 𝒞₀ S).card : ℝ) ≤ (Real.exp 1 * n / vc) ^ vc :=
      (by exact_mod_cast hvc₀.card_tupleTrace_fin_le_sum_choose n S :
        ((tupleTrace 𝒞₀ S).card : ℝ) ≤ ∑ j ∈ Finset.range (vc + 1), (n.choose j : ℝ)).trans
        (sum_choose_le_exp_mul_div_pow hvc_pos hvc_le_n)
    have hbase_pos : 0 < Real.exp 1 * n / vc := by positivity
    have hlog : Real.log (2 * (tupleTrace 𝒞₀ S).card) ≤
        (vc : ℝ) * Real.log (Real.exp 1 * n / vc) + Real.log 2 := by
      have hcard_pos := card_tupleTrace_pos h𝒞₀_ne S
      refine (Real.log_le_log (mul_pos zero_lt_two (Nat.cast_pos.mpr hcard_pos))
        (mul_le_mul_of_nonneg_left htrace zero_le_two)).trans_eq ?_
      rw [Real.log_mul two_ne_zero (pow_ne_zero vc hbase_pos.ne'), Real.log_pow, add_comm]
    rw [hℱ₀_eq]
    exact (absEmpiricalRademacherComplexity_indicatorClass_fin_le_of_trace hn_pos h𝒞₀_ne S).trans
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hlog zero_le_two) (Nat.cast_nonneg n)))
  have hrad_pop : absPopulationRademacherComplexity (Fin n) D ℱ₀ ≤
      √(2 * ((vc : ℝ) * Real.log (Real.exp 1 * n / vc) + Real.log 2) / n) := by
    rw [absPopulationRademacherComplexity_def]
    refine (integral_mono (integrable_absEmpiricalRademacherComplexity_of_bdd D hcount
      (fun _ hf ↦ measurable_of_mem_indicatorClass
        (fun _ h ↦ measurableSet_of_mem_polyErrorSets h) (hsub hf))
      zero_le_one (fun _ hf a ↦ abs_le_one_of_mem_indicatorClass (hsub hf) a))
      (integrable_const _) hrad_pt).trans_eq (by rw [integral_const, probReal_univ, one_smul])
  have hcomb : 2 * absPopulationRademacherComplexity (Fin n) D ℱ₀ ≤
      3 * √((2 * (d : ℝ) ^ (k + 1) / n) *
        Real.log (Real.exp 1 * n / (d : ℝ) ^ (k + 1))) := by
    let M : ℝ := (d : ℝ) ^ (k + 1)
    have hM_ge2 : (2 : ℝ) ≤ M := by dsimp [M]; exact_mod_cast hpow_ge
    have hM_le_n : M ≤ n := by dsimp [M]; exact_mod_cast hn
    have hvc_r_pos : (0 : ℝ) < vc := by exact_mod_cast hvc_pos
    have hvc_le_M : (vc : ℝ) ≤ M := by dsimp [M]; exact_mod_cast hvc_le_pow
    have hmono := mul_log_exp_div_mono hvc_r_pos hvc_le_M hM_le_n
    have hlog2 : Real.log 2 ≤ M * Real.log (Real.exp 1 * n / M) := by
      have he : Real.exp 1 ≤ Real.exp 1 * n / M := by
        rw [le_div_iff₀ (by positivity : 0 < M)]
        nlinarith [Real.exp_pos 1]
      have hlog_ge : 1 ≤ Real.log (Real.exp 1 * n / M) :=
        (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos 1) he)
      have hlog2_le : Real.log 2 ≤ 1 := by
        have h2e : (2 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) Real.exp_one_gt_d9.le
        exact (Real.log_le_log zero_lt_two h2e).trans_eq (Real.log_exp 1)
      nlinarith
    have hinside : 2 * ((vc : ℝ) * Real.log (Real.exp 1 * n / vc) + Real.log 2) / n ≤
        2 * ((2 * M / n) * Real.log (Real.exp 1 * n / M)) := by
      have hnum : (vc : ℝ) * Real.log (Real.exp 1 * n / vc) + Real.log 2 ≤
          2 * (M * Real.log (Real.exp 1 * n / M)) := by linarith
      calc 2 * ((vc : ℝ) * Real.log (Real.exp 1 * n / vc) + Real.log 2) / n
          ≤ 2 * (2 * (M * Real.log (Real.exp 1 * n / M))) / n :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum zero_le_two)
                (Nat.cast_nonneg n)
        _ = 2 * ((2 * M / n) * Real.log (Real.exp 1 * n / M)) := by ring
    have hsq := Real.sqrt_le_sqrt hinside
    have harg_nn : 0 ≤ (2 * M / n) * Real.log (Real.exp 1 * n / M) := by
      have he : Real.exp 1 ≤ Real.exp 1 * n / M := by
        rw [le_div_iff₀ (by positivity : 0 < M)]; nlinarith [Real.exp_pos 1]
      have hlog_nn : 0 ≤ Real.log (Real.exp 1 * n / M) :=
        zero_le_one.trans ((Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos 1) he))
      positivity
    rw [Real.sqrt_mul zero_le_two] at hsq
    have h2_sqrt2 : (2 : ℝ) * √2 ≤ 3 := by
      have : √2 ≤ 3 / 2 := by
        rw [Real.sqrt_le_iff]; constructor <;> norm_num
      linarith
    calc 2 * absPopulationRademacherComplexity (Fin n) D ℱ₀
        ≤ 2 * √(2 * ((vc : ℝ) * Real.log (Real.exp 1 * n / vc) + Real.log 2) / n) :=
            mul_le_mul_of_nonneg_left hrad_pop zero_le_two
      _ ≤ 2 * (√2 * √((2 * M / n) * Real.log (Real.exp 1 * n / M))) :=
            mul_le_mul_of_nonneg_left hsq zero_le_two
      _ = (2 * √2) * √((2 * M / n) * Real.log (Real.exp 1 * n / M)) := by ring
      _ ≤ 3 * √((2 * M / n) * Real.log (Real.exp 1 * n / M)) :=
            mul_le_mul_of_nonneg_right h2_sqrt2 (Real.sqrt_nonneg _)
  exact hsym.trans hcomb

/-- Valid expected-risk form of Theorem 4 (`thm:L2 polynomials`, matching
`Proofs/proof_thm_L2_polynomials.tex:1-45` when `2 ≤ d` and `d ^ (k + 1) ≤ n`):
$\mathbb{E}[\mathcal{L}_D(\hat{g})] \le 2 P_{\mathrm{opt}} + \frac{5}{2}\varepsilon +
3\sqrt{\frac{2 d^{k+1}}{n}\log\frac{e n}{d^{k+1}}}$. -/
theorem thm_l2_polynomials_expected {d k n : ℕ} (hd : 2 ≤ d) (hn : d ^ (k + 1) ≤ n)
    (D : Measure ((Fin d → ℝ) × ℝ)) [IsProbabilityMeasure D] (hD : IsBoolLabel D)
    {𝒞 : Set ((Fin d → ℝ) → ℝ)} (h𝒞_ne : 𝒞.Nonempty) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (h𝒞 : IsPolyApproxClass (D.map Prod.fst) ε k 𝒞)
    {gSel : (Fin n → (Fin d → ℝ) × ℝ) → (Fin d → ℝ) → ℝ}
    (hgMeas : Measurable (Function.uncurry gSel))
    (hgAlg : ∀ S, (∀ i, (S i).2 = 1 ∨ (S i).2 = -1) → IsAlgL2PolyOutput k S (gSel S)) :
    ∫ S : Fin n → (Fin d → ℝ) × ℝ, zeroOneLoss D (gSel S)
        ∂(Measure.pi fun _ : Fin n ↦ D) ≤
      2 * polyApproxOpt D 𝒞 + (5 / 2 : ℝ) * ε +
        3 * √((2 * (d : ℝ) ^ (k + 1) / n) *
          Real.log (Real.exp 1 * n / (d : ℝ) ^ (k + 1))) := by
  rw [isPolyApproxClass_def] at h𝒞
  obtain ⟨h𝒞_bool, hL2⟩ := h𝒞
  have hpow_pos : 0 < d ^ (k + 1) := Nat.pow_pos (by omega)
  have hn_pos : 0 < n := hpow_pos.trans_le hn
  let Pn : Measure (Fin n → (Fin d → ℝ) × ℝ) := Measure.pi fun _ : Fin n ↦ D
  have hloss_int : Integrable (fun S : Fin n → (Fin d → ℝ) × ℝ ↦ zeroOneLoss D (gSel S)) Pn :=
    integrable_zeroOneLoss_comp D hgMeas
  have hemp_int : Integrable (fun S ↦ empiricalZeroOneLoss S (gSel S)) Pn :=
    integrable_empiricalZeroOneLoss_comp hn_pos D hgMeas
  have hdisc_int : Integrable (empiricalSupDiscrepancy D (indicatorClass (polyErrorSets d k))) Pn :=
    integrable_empiricalSupDiscrepancy_polyErrorSets hn_pos D
  have hae : (fun S : Fin n → (Fin d → ℝ) × ℝ ↦ zeroOneLoss D (gSel S)) ≤ᵐ[Pn]
      fun S ↦ empiricalZeroOneLoss S (gSel S) +
        empiricalSupDiscrepancy D (indicatorClass (polyErrorSets d k)) S := by
    filter_upwards [ae_bool_sample_poly D hD n] with S hS
    have h1 := zeroOneLoss_sub_empirical_le_polyErrorSets hn_pos D (hgAlg S hS)
    linarith
  have hmono := (integral_mono_ae hloss_int (hemp_int.add hdisc_int) hae).trans_eq
    (integral_add hemp_int hdisc_int)
  have h1 := expected_empiricalZeroOneLoss_algL2Poly_le hn_pos D hD h𝒞_ne hε0 hε1 h𝒞_bool hL2
    hgMeas hgAlg
  have h2 := integral_empiricalSupDiscrepancy_polyErrorSets_exp_le hd hn D
  linarith

/-- Standing-hypothesis non-vacuity witness for `thm_l2_polynomials_envelope` and
`thm_l2_polynomials_expected` on a balanced two-point distribution in `ℝ²` (`d = 2, k = 1, n = 4`).
-/
theorem thm_l2_polynomials_standing_nonempty :
    ∃ (d k n : ℕ) (_ : 2 ≤ d) (_ : d ^ (k + 1) ≤ n)
      (D : Measure ((Fin d → ℝ) × ℝ)) (_ : IsProbabilityMeasure D) (_ : IsBoolLabel D)
      (𝒞 : Set ((Fin d → ℝ) → ℝ)) (_ : 𝒞.Nonempty) (ε : ℝ) (_ : 0 ≤ ε) (_ : ε ≤ 1),
      IsPolyApproxClass (D.map Prod.fst) ε k 𝒞 ∧
      ∃ gSel : (Fin n → (Fin d → ℝ) × ℝ) → (Fin d → ℝ) → ℝ,
        Measurable (Function.uncurry gSel) ∧
        ∀ S, IsAlgL2PolyOutput k S (gSel S) := by
  let q₀ : (Fin 2 → ℝ) × ℝ := (![0, 0], -1)
  let q₁ : (Fin 2 → ℝ) × ℝ := (![1, 0], 1)
  let D : Measure ((Fin 2 → ℝ) × ℝ) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac q₀ + (1 / 2 : ℝ≥0∞) • Measure.dirac q₁
  have hD_prob : IsProbabilityMeasure D := by
    refine ⟨?_⟩
    simp only [D, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.add_halves 1
  have hD_bool : IsBoolLabel D := by
    rw [isBoolLabel_iff, ae_iff]
    have hs : MeasurableSet {p : (Fin 2 → ℝ) × ℝ | ¬ (p.2 = 1 ∨ p.2 = -1)} :=
      ((measurableSet_eq_fun measurable_snd measurable_const).union
        (measurableSet_eq_fun measurable_snd measurable_const)).compl
    have hq₀ : q₀ ∉ {p : (Fin 2 → ℝ) × ℝ | ¬ (p.2 = 1 ∨ p.2 = -1)} := by
      simp [q₀]
    have hq₁ : q₁ ∉ {p : (Fin 2 → ℝ) × ℝ | ¬ (p.2 = 1 ∨ p.2 = -1)} := by
      simp [q₁]
    dsimp [D]
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs,
      Set.indicator_of_notMem hq₀, Set.indicator_of_notMem hq₁, mul_zero, add_zero]
  let c : (Fin 2 → ℝ) → ℝ := fun x ↦ if (1 / 2 : ℝ) ≤ x 0 then 1 else -1
  have hc_bool : IsBoolFunc c := isBoolFunc_iff.mpr fun x ↦ by dsimp [c]; split_ifs <;> simp
  have hc_meas : Measurable c :=
    Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply 0))
      measurable_const measurable_const
  let p : MvPolynomial (Fin 2) ℝ :=
    (-1 : ℝ) • (1 : MvPolynomial (Fin 2) ℝ) + (2 : ℝ) • MvPolynomial.X 0
  have hp_deg : p ∈ polyDegLE 2 1 := by
    refine Submodule.add_mem _ (Submodule.smul_mem _ (-1) (mem_polyDegLE_iff.mpr ?_))
      (Submodule.smul_mem _ 2 (mem_polyDegLE_iff.mpr ?_))
    · rw [MvPolynomial.totalDegree_one]; exact Nat.zero_le 1
    · exact (MvPolynomial.totalDegree_X (R := ℝ) (0 : Fin 2)).trans_le (by omega)
  have hc_q0 : c q₀.1 = MvPolynomial.eval q₀.1 p := by
    simp [c, p, q₀, MvPolynomial.smul_eq_C_mul]
  have hc_q1 : c q₁.1 = MvPolynomial.eval q₁.1 p := by
    dsimp [c, p, q₁]
    simp [MvPolynomial.smul_eq_C_mul]
    norm_num
  let f : (Fin 2 → ℝ) → ℝ := fun x ↦ (c x - MvPolynomial.eval x p) ^ 2
  have hf_meas : Measurable f := ((hc_meas.sub (measurable_mvPolynomial_eval p)).pow_const 2)
  have hf_map : D.map Prod.fst =
      (1 / 2 : ℝ≥0∞) • Measure.dirac q₀.1 + (1 / 2 : ℝ≥0∞) • Measure.dirac q₁.1 := by
    ext s hs
    rw [Measure.map_apply measurable_fst hs]
    dsimp [D]
    rw [add_apply, smul_apply, smul_apply,
      add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ (measurable_fst hs), Measure.dirac_apply' _ (measurable_fst hs),
      Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs]
    rfl
  have hf_int : Integrable f (D.map Prod.fst) := by
    rw [hf_map]
    exact ((integrable_dirac (by simp)).smul_measure (by simp)).add_measure
      ((integrable_dirac (by simp)).smul_measure (by simp))
  have hf_L2 : ∫ x : Fin 2 → ℝ, f x ∂(D.map Prod.fst) ≤ (0 : ℝ) ^ 2 := by
    have hae : f =ᵐ[D.map Prod.fst] 0 := by
      rw [Filter.EventuallyEq, ae_iff, hf_map]
      have h0 : f q₀.1 = 0 := by dsimp [f]; rw [hc_q0, sub_self, sq, mul_zero]
      have h1 : f q₁.1 = 0 := by dsimp [f]; rw [hc_q1, sub_self, sq, mul_zero]
      have hm : MeasurableSet {a : Fin 2 → ℝ | f a ≠ (0 : ℝ)} :=
        (measurableSet_eq_fun hf_meas measurable_const).compl
      have hnq0 : q₀.1 ∉ {a : Fin 2 → ℝ | f a ≠ (0 : ℝ)} := fun h ↦ h h0
      have hnq1 : q₁.1 ∉ {a : Fin 2 → ℝ | f a ≠ (0 : ℝ)} := fun h ↦ h h1
      change ((1 / 2 : ℝ≥0∞) • Measure.dirac q₀.1 + (1 / 2 : ℝ≥0∞) • Measure.dirac q₁.1)
        {a : Fin 2 → ℝ | f a ≠ (0 : ℝ)} = 0
      rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.dirac_apply' _ hm, Measure.dirac_apply' _ hm,
        Set.indicator_of_notMem hnq0, Set.indicator_of_notMem hnq1, mul_zero, add_zero]
    rw [integral_congr_ae hae]
    simp
  have h𝒞 : IsPolyApproxClass (D.map Prod.fst) 0 1 {c} := by
    rw [isPolyApproxClass_def]
    exact ⟨fun _ hc ↦ hc ▸ ⟨hc_bool, hc_meas⟩, fun _ hc ↦ hc ▸ ⟨p, hp_deg, hf_int, hf_L2⟩⟩
  obtain ⟨gSel, hgMeas, hgAlg⟩ := exists_measurable_algL2PolyOutput 2 1 4
  exact ⟨2, 1, 4, le_rfl, by norm_num, D, hD_prob, hD_bool, {c}, Set.singleton_nonempty c, 0,
    le_rfl, zero_le_one, h𝒞, gSel, hgMeas, hgAlg⟩

end ExpectedRisk

end Papers.arxiv_2303_04859
