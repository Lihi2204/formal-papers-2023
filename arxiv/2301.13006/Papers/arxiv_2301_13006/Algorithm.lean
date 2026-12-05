module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gen Li, Yanxi Chen, Yu Huang, Yuejie Chi,
   H. Vincent Poor, Yuxin Chen, "Fast Computation of Optimal Transport via Entropy-Regularized
   Extragradient Methods", arXiv:2301.13006, https://arxiv.org/abs/2301.13006v2, DOI:
   https://doi.org/10.1137/23m1581443. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Papers.arxiv_2301_13006.Formulation

/-!
# Entropy-Regularized Extragradient Algorithm for Optimal Transport

Formalization under standard Lean axioms of the entropy-regularized extragradient algorithm,
normalization and truncation primitives, parameter schedules, variational mirror-descent analysis,
and iterate invariants of Li, Chen, Huang, Chi, Poor, and Chen, *Fast Computation of Optimal
Transport via Entropy-Regularized Extragradient Methods* (`arXiv:2301.13006`,
`arXiv:2301.13006`):

1. **Simplex normalization and truncation**: `normalizeProb`, `adjustVec`, positivity and
   `ProbabilityTheory.IsProbDist` preservation, uniform bound `div_adjustVec_le`, and exact 2D
   `Bool` ratio formulas (with `0 < q false` guarding the exact `min`/`max` ratio identities at the
   simplex boundary and `∃ b, 0 < q b` for the uniform `[e^{-B}, e^B]` bounds).
2. **Parameter schedules**: `otParamB`, `otParamEta`, `otParamEtaMu`, `otParamEtaPR`,
   `otParamInvEtaP`, `otParamTauMu`, and `otParamTauP` (using `otParamEtaPR` and `otParamInvEtaP`
   directly so `r i = 0` never divides by zero), positivity/nonnegativity, exact coupling
   identities, and `sum_otParamTau_eq` / `sum_otParamTau_le`.
3. **Extragradient updates, variational mirror descent, and trajectory**: `otMuUpdateStep` and
   `otPUpdateStep`, variational mirror-descent objectives `otMuMirrorObj` and `otPMirrorObj`,
   exact variational equivalence when `grad = current` plus sharp general repaired
   characterizations (`isMaxOn_otMuMirrorObj_repaired`, `isMinOn_otPMirrorObj_repaired`),
   normalizer-canceling log identities (`log_otMuUpdateStep_sub`, `sum_mul_log_otMuUpdateStep`,
   `log_otPUpdateStep_sub`, `sum_mul_log_otPUpdateStep`), initializers `otPInit` and `otMuInit`,
   trajectory `otState`, accessors `otP`, `otMu`, `otMuAdj`, `otPMid`, `otMuMid`, `otPHat`, and
   all-step positivity, simplex, and ratio bounds.
4. **Nontrivial `Fin 2` and `Bool` witnesses**: active step-1 witness with `r_i = 0`, boundary
   truncation witness, mirror-descent discrepancy witness for `grad ≠ current`
   (`exists_otMirror_ne_otUpdateStep_of_grad_ne`), and sharpness witnesses for `0 ≤ B` and
   `ProbabilityTheory.IsProbDist`.

## Main declarations

* `Papers.arxiv_2301_13006.normalizeProb`, `normalizeProb_pos`, `normalizeProb_nonneg`,
  `isProbDist_normalizeProb`, `log_normalizeProb`
* `Papers.arxiv_2301_13006.adjustVec`, `adjustVec_pos`, `isProbDist_adjustVec`,
  `div_adjustVec_le`, `adjustVec_bool_div_eq_min`, `adjustVec_bool_div_eq_max`,
  `exp_neg_le_adjustVec_bool_div`, `adjustVec_bool_div_le_exp`
* `Papers.arxiv_2301_13006.otParamB`, `otParamEta`, `otParamEtaMu`, `otParamEtaPR`,
  `otParamInvEtaP`, `otParamTauMu`, `otParamTauP`, `otParamTauMu_mul_otParamEtaMu`,
  `otParamEta_mul_otParamInvEtaP`, `otParamInvEtaP_mul_otParamEtaPR`, `sum_otParamTau_le`
* `Papers.arxiv_2301_13006.otMuUpdateStep`, `otMuMirrorObj`,
  `isMaxOn_otMuMirrorObj_repaired`, `isMaxOn_otMuMirrorObj_iff_of_eq`,
  `log_otMuUpdateStep_sub`, `sum_mul_log_otMuUpdateStep`
* `Papers.arxiv_2301_13006.otPUpdateStep`, `otPMirrorObj`,
  `isMinOn_otPMirrorObj_repaired`, `isMinOn_otPMirrorObj_iff_of_eq`,
  `log_otPUpdateStep_sub`, `sum_mul_log_otPUpdateStep`
* `Papers.arxiv_2301_13006.otPInit`, `otMuInit`, `otState`, `otP`, `otMu`, `otMuAdj`,
  `otPMid`, `otMuMid`, `otPHat`

## Source correspondence

Anchored to `arXiv:2301.13006`:
* `algorithm.tex` (, lines 506–518): `normalizeProb` and API.
* `algorithm.tex` (, lines 386–405) and `analysis.tex`
  (, , lines 13–68):
  `adjustVec`, `div_adjustVec_le`, and 2D `Bool` ratio lemmas.
* `algorithm.tex` (, ,
  , , lines 550–598): `otParam*` definitions,
  coupling identities, `sum_otParamTau_eq`, `sum_otParamTau_le`.
* `algorithm.tex` (, ,
  , , ,
  , lines 269–503): `otMuMirrorObj`, `otPMirrorObj`, `otMuUpdateStep`,
  `otPUpdateStep`, `otPInit`, `otMuInit`, `otState`, `otP`, `otMu`, `otMuAdj`, `otPMid`, `otMuMid`,
  `otPHat`, and iterate invariants.

## Formalization Notes

* `algorithm.tex`, lines 269–302: states equivalence between the variational KL mirror-descent
  problem using `∇F(p^{grad}, μ^{grad})` and the closed-form multiplicative updates
  `otMuUpdateStep` / `otPUpdateStep` containing `(μ_{j,s}^{current})^{1-η}` and
  `(p_{i,l}^{current})^{1-η}` even when `(p^{grad}, μ^{grad}) ≠ (p^{current}, μ^{current})`.
  Because `∇F` includes the entropy gradient `-τ(log grad + 1)` rather than `-τ(log current + 1)`,
  the equivalence holds when the entropy term is evaluated at `current` (as in
  `isMaxOn_otMuMirrorObj_repaired` / `isMinOn_otPMirrorObj_repaired`, or `grad = current`), and
  differs when `grad ≠ current` (`exists_otMirror_ne_otUpdateStep_of_grad_ne`).
-/

@[expose] public section

open scoped BigOperators Matrix.Norms.Elementwise
open InformationTheory

namespace Papers.arxiv_2301_13006

/-! ### 1. Normalization and truncation adjustment operators -/

section NormalizeAndAdjust

variable {α : Type*} [Fintype α]

/-- Coordinatewise normalization `v a / ∑ b, v b`. -/
noncomputable def normalizeProb (v : α → ℝ) (a : α) : ℝ := v a / ∑ b, v b
theorem normalizeProb_def (v : α → ℝ) : normalizeProb v = fun a ↦ v a / ∑ b, v b := rfl
@[simp, grind =] theorem normalizeProb_apply (v : α → ℝ) (a : α) :
    normalizeProb v a = v a / ∑ b, v b := rfl

/-- Nonnegativity of `normalizeProb v a` whenever `v` is pointwise nonnegative. -/
theorem normalizeProb_nonneg {v : α → ℝ} (hv : ∀ b, 0 ≤ v b) (a : α) : 0 ≤ normalizeProb v a :=
  div_nonneg (hv a) (Finset.sum_nonneg fun b _ ↦ hv b)

/-- Strict positivity of `normalizeProb v a` when `v` is pointwise nonnegative and `0 < v a`. -/
theorem normalizeProb_pos {v : α → ℝ} (hv : ∀ b, 0 ≤ v b) {a : α} (hva : 0 < v a) :
    0 < normalizeProb v a :=
  div_pos hva (hva.trans_le (Finset.single_le_sum (fun b _ ↦ hv b) (Finset.mem_univ a)))

/-- Normalization weights sum to `1` whenever `∑ b, v b ≠ 0`. -/
theorem sum_normalizeProb {v : α → ℝ} (hsum : ∑ b, v b ≠ 0) : ∑ a, normalizeProb v a = 1 := by
  simp only [normalizeProb_apply, ← Finset.sum_div, div_self hsum]

/-- `normalizeProb v` is a probability distribution when `∀ a, 0 ≤ v a` and `0 < ∑ b, v b`. -/
theorem isProbDist_normalizeProb {v : α → ℝ} (hv : ∀ a, 0 ≤ v a) (hsum : 0 < ∑ b, v b) :
    ProbabilityTheory.IsProbDist (normalizeProb v) :=
  ProbabilityTheory.isProbDist_iff.mpr ⟨normalizeProb_nonneg hv, sum_normalizeProb hsum.ne'⟩

/-- Logarithmic evaluation `Real.log (normalizeProb v a) = Real.log (v a) - Real.log (∑ b, v b)`
for strictly positive `v`. -/
theorem log_normalizeProb {v : α → ℝ} (hv : ∀ b, 0 < v b) (a : α) :
    Real.log (normalizeProb v a) = Real.log (v a) - Real.log (∑ b, v b) := by
  have hsum : 0 < ∑ b, v b := Finset.sum_pos (fun b _ ↦ hv b) ⟨a, Finset.mem_univ a⟩
  rw [normalizeProb_apply, Real.log_div (hv a).ne' hsum.ne']

variable [Nonempty α]

/-- Lower-floor truncation adjustment:
`adjustVec B q a = normalizeProb (fun b ↦ max (q b) (Real.exp (-B) * max_c q c)) a`. -/
noncomputable def adjustVec (B : ℝ) (q : α → ℝ) (a : α) : ℝ :=
  normalizeProb
    (fun b ↦ max (q b) (Real.exp (-B) * Finset.univ.sup' Finset.univ_nonempty q)) a
theorem adjustVec_def (B : ℝ) (q : α → ℝ) : adjustVec B q = normalizeProb
    (fun b ↦ max (q b) (Real.exp (-B) * Finset.univ.sup' Finset.univ_nonempty q)) := rfl
@[simp, grind =] theorem adjustVec_apply (B : ℝ) (q : α → ℝ) (a : α) : adjustVec B q a =
    normalizeProb
      (fun b ↦ max (q b) (Real.exp (-B) * Finset.univ.sup' Finset.univ_nonempty q)) a := rfl

private lemma sup'_pos_of_exists_pos {q : α → ℝ} (hq : ∃ b, 0 < q b) :
    0 < Finset.univ.sup' Finset.univ_nonempty q := by
  obtain ⟨b, hb⟩ := hq; exact hb.trans_le (Finset.le_sup' q (Finset.mem_univ b))

/-- Strict positivity of `adjustVec B q a` whenever `q` has a strictly positive coordinate. -/
theorem adjustVec_pos (B : ℝ) {q : α → ℝ} (hq : ∃ b, 0 < q b) (a : α) :
    0 < adjustVec B q a := by
  have hfloor : 0 < Real.exp (-B) * Finset.univ.sup' Finset.univ_nonempty q :=
    mul_pos (Real.exp_pos _) (sup'_pos_of_exists_pos hq)
  exact normalizeProb_pos (fun b ↦ (hfloor.trans_le (le_max_right _ _)).le)
    (hfloor.trans_le (le_max_right _ _))

/-- `adjustVec B q` is a probability distribution whenever `q` has a strictly positive entry. -/
theorem isProbDist_adjustVec (B : ℝ) {q : α → ℝ} (hq : ∃ b, 0 < q b) :
    ProbabilityTheory.IsProbDist (adjustVec B q) := by
  have hfloor : 0 < Real.exp (-B) * Finset.univ.sup' Finset.univ_nonempty q :=
    mul_pos (Real.exp_pos _) (sup'_pos_of_exists_pos hq)
  exact isProbDist_normalizeProb (fun b ↦ (hfloor.trans_le (le_max_right _ _)).le)
    (Finset.sum_pos (fun b _ ↦ hfloor.trans_le (le_max_right _ _)) Finset.univ_nonempty)

/-- Uniform coordinate ratio bound for `adjustVec`: for any probability
distribution `q`, `q a / adjustVec B q a ≤ 1 + (Fintype.card α : ℝ) * Real.exp (-B)`. -/
theorem div_adjustVec_le (B : ℝ) {q : α → ℝ} (hq : ProbabilityTheory.IsProbDist q) (a : α) :
    q a / adjustVec B q a ≤ 1 + (Fintype.card α : ℝ) * Real.exp (-B) := by
  let m : ℝ := Finset.univ.sup' Finset.univ_nonempty q
  let w : α → ℝ := fun b ↦ max (q b) (Real.exp (-B) * m)
  have hm_pos : 0 < m := sup'_pos_of_exists_pos hq.exists_pos
  have hm_le : m ≤ 1 := Finset.sup'_le Finset.univ_nonempty q fun b _ ↦ hq.le_one b
  have hw_pos : ∀ b, 0 < w b :=
    fun b ↦ (mul_pos (Real.exp_pos (-B)) hm_pos).trans_le (le_max_right _ _)
  have hsum_pos : 0 < ∑ b, w b := Finset.sum_pos (fun b _ ↦ hw_pos b) Finset.univ_nonempty
  have hratio_le : q a / w a ≤ 1 := div_le_one_of_le₀ (le_max_left _ _) (hw_pos a).le
  have hsum_le : ∑ b, w b ≤ 1 + (Fintype.card α : ℝ) * Real.exp (-B) := by
    calc ∑ b, w b
        ≤ ∑ b, (q b + Real.exp (-B) * m) := Finset.sum_le_sum fun b _ ↦
          max_le (le_add_of_nonneg_right (mul_nonneg (Real.exp_nonneg _) hm_pos.le))
            (le_add_of_nonneg_left (hq.nonneg b))
      _ = (∑ b, q b) + (Fintype.card α : ℝ) * (Real.exp (-B) * m) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ 1 + (Fintype.card α : ℝ) * Real.exp (-B) := by
          rw [hq.sum_eq_one]
          linarith [mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_right (Real.exp_nonneg (-B)) hm_le)
            (Nat.cast_nonneg (Fintype.card α))]
  calc q a / adjustVec B q a
      = (q a / w a) * ∑ b, w b := by
        simp only [adjustVec_apply, normalizeProb_apply, w, m]
        rw [div_div_eq_mul_div, div_mul_eq_mul_div]
    _ ≤ 1 * ∑ b, w b := mul_le_mul_of_nonneg_right hratio_le hsum_pos.le
    _ ≤ 1 + (Fintype.card α : ℝ) * Real.exp (-B) := by linarith

end NormalizeAndAdjust

section AdjustBoolRatio

private lemma sup'_bool (q : Bool → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty q = max (q true) (q false) :=
  le_antisymm (Finset.sup'_le _ _ fun b _ ↦ by cases b <;> simp)
    (max_le (Finset.le_sup' q (Finset.mem_univ true)) (Finset.le_sup' q (Finset.mem_univ false)))

private lemma adjustVec_bool_div_eq {B : ℝ} {q : Bool → ℝ} (hq : ∃ b, 0 < q b) :
    adjustVec B q true / adjustVec B q false =
      max (q true) (Real.exp (-B) * Finset.univ.sup' Finset.univ_nonempty q) /
        max (q false) (Real.exp (-B) * Finset.univ.sup' Finset.univ_nonempty q) := by
  have hm : 0 < Finset.univ.sup' Finset.univ_nonempty q := sup'_pos_of_exists_pos hq
  have hsum : 0 < ∑ b : Bool,
      max (q b) (Real.exp (-B) * Finset.univ.sup' Finset.univ_nonempty q) :=
    Finset.sum_pos (fun b _ ↦ (mul_pos (Real.exp_pos (-B)) hm).trans_le (le_max_right _ _))
      Finset.univ_nonempty
  simp only [adjustVec_apply, normalizeProb_apply]
  exact div_div_div_cancel_right₀ hsum.ne' _ _

/-- Exact 2D `Bool` truncation ratio when `q false ≤ q true`, `0 < q false`, and `0 ≤ B`. -/
theorem adjustVec_bool_div_eq_min {B : ℝ} {q : Bool → ℝ}
    (hB : 0 ≤ B) (hqf : 0 < q false) (hle : q false ≤ q true) :
    adjustVec B q true / adjustVec B q false = min (q true / q false) (Real.exp B) := by
  have hqt : 0 < q true := hqf.trans_le hle
  have hsup : Finset.univ.sup' Finset.univ_nonempty q = q true :=
    (sup'_bool q).trans (max_eq_left hle)
  have hexp_le : Real.exp (-B) * q true ≤ q true :=
    mul_le_of_le_one_left hqt.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hB))
  have hinv : Real.exp B * (Real.exp (-B) * q true) = q true := by
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rw [adjustVec_bool_div_eq ⟨false, hqf⟩, hsup, max_eq_left hexp_le]
  rcases le_total (q false) (Real.exp (-B) * q true) with h | h
  · rw [max_eq_right h, Real.exp_neg]
    have hle_exp : Real.exp B ≤ q true / q false := (le_div_iff₀ hqf).mpr
      ((mul_le_mul_of_nonneg_left h (Real.exp_pos B).le).trans_eq hinv)
    rw [min_eq_right hle_exp]; field_simp [hqt.ne', (Real.exp_pos B).ne']
  · rw [max_eq_left h]
    have hle_exp : q true / q false ≤ Real.exp B := (div_le_iff₀ hqf).mpr
      (hinv.symm.trans_le (mul_le_mul_of_nonneg_left h (Real.exp_pos B).le))
    rw [min_eq_left hle_exp]

/-- Exact 2D `Bool` truncation ratio when `q true < q false`, `0 < q false`, and `0 ≤ B`. -/
theorem adjustVec_bool_div_eq_max {B : ℝ} {q : Bool → ℝ}
    (hB : 0 ≤ B) (hqf : 0 < q false) (hlt : q true < q false) :
    adjustVec B q true / adjustVec B q false = max (q true / q false) (Real.exp (-B)) := by
  have hsup : Finset.univ.sup' Finset.univ_nonempty q = q false :=
    (sup'_bool q).trans (max_eq_right hlt.le)
  have hexp_le : Real.exp (-B) * q false ≤ q false :=
    mul_le_of_le_one_left hqf.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hB))
  rw [adjustVec_bool_div_eq ⟨false, hqf⟩, hsup, max_eq_left hexp_le]
  rcases le_total (q true) (Real.exp (-B) * q false) with h | h
  · rw [max_eq_right h, mul_div_cancel_right₀ _ hqf.ne']
    exact (max_eq_right ((div_le_iff₀ hqf).mpr h)).symm
  · rw [max_eq_left h]; exact (max_eq_left ((le_div_iff₀ hqf).mpr h)).symm

private lemma adjustVec_bool_div_mem_Icc {B : ℝ} {q : Bool → ℝ} (hB : 0 ≤ B) (hq : ∃ b, 0 < q b) :
    Real.exp (-B) ≤ adjustVec B q true / adjustVec B q false ∧
      adjustVec B q true / adjustVec B q false ≤ Real.exp B := by
  let m : ℝ := Finset.univ.sup' Finset.univ_nonempty q
  have hm : 0 < m := sup'_pos_of_exists_pos hq
  have hexp_le : Real.exp (-B) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hB)
  have hw_pos : ∀ b, 0 < max (q b) (Real.exp (-B) * m) := fun b ↦
    (mul_pos (Real.exp_pos (-B)) hm).trans_le (le_max_right _ _)
  have hw_le_m : ∀ b, max (q b) (Real.exp (-B) * m) ≤ m := fun b ↦
    max_le (Finset.le_sup' q (Finset.mem_univ b)) (mul_le_of_le_one_left hm.le hexp_le)
  rw [adjustVec_bool_div_eq hq]
  constructor
  · calc Real.exp (-B) = (Real.exp (-B) * m) / m := (mul_div_cancel_right₀ _ hm.ne').symm
      _ ≤ max (q true) (Real.exp (-B) * m) / max (q false) (Real.exp (-B) * m) :=
          div_le_div₀ (hw_pos true).le (le_max_right _ _) (hw_pos false) (hw_le_m false)
  · calc max (q true) (Real.exp (-B) * m) / max (q false) (Real.exp (-B) * m)
        ≤ m / (Real.exp (-B) * m) :=
          div_le_div₀ hm.le (hw_le_m true) (mul_pos (Real.exp_pos (-B)) hm) (le_max_right _ _)
      _ = Real.exp B := by rw [Real.exp_neg]; field_simp [hm.ne', (Real.exp_pos B).ne']

/-- Lower ratio bound `Real.exp (-B) ≤ adjustVec B q true / adjustVec B q false` for `0 ≤ B` and
`∃ b, 0 < q b`. -/
theorem exp_neg_le_adjustVec_bool_div {B : ℝ} {q : Bool → ℝ} (hB : 0 ≤ B) (hq : ∃ b, 0 < q b) :
    Real.exp (-B) ≤ adjustVec B q true / adjustVec B q false :=
  (adjustVec_bool_div_mem_Icc hB hq).1

/-- Upper ratio bound `adjustVec B q true / adjustVec B q false ≤ Real.exp B` for `0 ≤ B` and
`∃ b, 0 < q b`. -/
theorem adjustVec_bool_div_le_exp {B : ℝ} {q : Bool → ℝ} (hB : 0 ≤ B) (hq : ∃ b, 0 < q b) :
    adjustVec B q true / adjustVec B q false ≤ Real.exp B :=
  (adjustVec_bool_div_mem_Icc hB hq).2

end AdjustBoolRatio

/-! ### 2. Algorithmic learning-rate and regularization parameters -/

section Parameters

variable {ι κ : Type*}

/-- Truncation threshold parameter $B = C_1 \log(n / \varepsilon)$. -/
noncomputable def otParamB (C₁ : ℝ) (n : ℕ) (ε : ℝ) : ℝ := C₁ * Real.log ((n : ℝ) / ε)
theorem otParamB_def (C₁ : ℝ) (n : ℕ) (ε : ℝ) :
    otParamB C₁ n ε = C₁ * Real.log ((n : ℝ) / ε) := rfl
/-- Strict positivity of `otParamB C₁ n ε` when `0 < C₁`, `0 < ε`, and `ε < n`. -/
theorem otParamB_pos {C₁ : ℝ} {n : ℕ} {ε : ℝ} (hC₁ : 0 < C₁) (hε : 0 < ε) (hnε : ε < n) :
    0 < otParamB C₁ n ε := mul_pos hC₁ (Real.log_pos ((one_lt_div hε).mpr hnε))

/-- Coupled contraction rate $\eta = C_2^2 \varepsilon / (\sqrt{B} \log n)$. -/
noncomputable def otParamEta (C₁ C₂ : ℝ) (n : ℕ) (ε : ℝ) : ℝ :=
  C₂ ^ 2 * ε / (Real.sqrt (otParamB C₁ n ε) * Real.log n)
theorem otParamEta_def (C₁ C₂ : ℝ) (n : ℕ) (ε : ℝ) :
    otParamEta C₁ C₂ n ε = C₂ ^ 2 * ε / (Real.sqrt (otParamB C₁ n ε) * Real.log n) := rfl
/-- Strict positivity of `otParamEta C₁ C₂ n ε` for `0 < C₁`, `0 < C₂`, `2 ≤ n`, and `0 < ε < n`.
-/
theorem otParamEta_pos {C₁ C₂ : ℝ} {n : ℕ} {ε : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hn : 2 ≤ n) (hε : 0 < ε) (hnε : ε < n) :
    0 < otParamEta C₁ C₂ n ε :=
  div_pos (mul_pos (sq_pos_of_pos hC₂) hε)
    (mul_pos (Real.sqrt_pos.mpr (otParamB_pos hC₁ hε hnε)) (Real.log_pos (by exact_mod_cast hn)))

/-- Adaptive dual learning rate $\eta_{\mu, j} = 15 C_2 \sqrt{B} / (c_j + C_3 / n)$. -/
noncomputable def otParamEtaMu (C₁ C₂ C₃ : ℝ) (n : ℕ) (ε : ℝ) (c : κ → ℝ) (j : κ) : ℝ :=
  15 * C₂ * Real.sqrt (otParamB C₁ n ε) / (c j + C₃ / n)
theorem otParamEtaMu_def (C₁ C₂ C₃ : ℝ) (n : ℕ) (ε : ℝ) (c : κ → ℝ) : otParamEtaMu C₁ C₂ C₃ n ε c =
    fun j ↦ 15 * C₂ * Real.sqrt (otParamB C₁ n ε) / (c j + C₃ / n) := rfl
@[grind =] theorem otParamEtaMu_apply (C₁ C₂ C₃ : ℝ) (n : ℕ) (ε : ℝ) (c : κ → ℝ) (j : κ) :
    otParamEtaMu C₁ C₂ C₃ n ε c j = 15 * C₂ * Real.sqrt (otParamB C₁ n ε) / (c j + C₃ / n) := rfl
/-- Strict positivity of `otParamEtaMu C₁ C₂ C₃ n ε c j` when `0 < C₁, C₂, C₃`, `0 < ε < n`, and
`0 ≤ c j`. -/
theorem otParamEtaMu_pos {C₁ C₂ C₃ : ℝ} {n : ℕ} {ε : ℝ} {c : κ → ℝ} {j : κ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) (hε : 0 < ε) (hnε : ε < n) (hc : 0 ≤ c j) :
    0 < otParamEtaMu C₁ C₂ C₃ n ε c j :=
  div_pos (mul_pos (mul_pos (by norm_num) hC₂) (Real.sqrt_pos.mpr (otParamB_pos hC₁ hε hnε)))
    (add_pos_of_nonneg_of_pos hc (div_pos hC₃ (hε.trans hnε)))

/-- Effective primal step product $\eta_{p, i} r_i = C_2 / \sqrt{B}$,
well-defined even when $r_i = 0$. -/
noncomputable def otParamEtaPR (C₁ C₂ : ℝ) (n : ℕ) (ε : ℝ) : ℝ :=
  C₂ / Real.sqrt (otParamB C₁ n ε)
theorem otParamEtaPR_def (C₁ C₂ : ℝ) (n : ℕ) (ε : ℝ) :
    otParamEtaPR C₁ C₂ n ε = C₂ / Real.sqrt (otParamB C₁ n ε) := rfl
/-- Strict positivity of `otParamEtaPR C₁ C₂ n ε` for `0 < C₁`, `0 < C₂`, and `0 < ε < n`. -/
theorem otParamEtaPR_pos {C₁ C₂ : ℝ} {n : ℕ} {ε : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hε : 0 < ε) (hnε : ε < n) : 0 < otParamEtaPR C₁ C₂ n ε :=
  div_pos hC₂ (Real.sqrt_pos.mpr (otParamB_pos hC₁ hε hnε))

/-- Inverse primal learning-rate weight $\eta_{p, i}^{-1} = \sqrt{B} r_i / C_2$, well-defined even
when $r_i = 0$. -/
noncomputable def otParamInvEtaP (C₁ C₂ : ℝ) (n : ℕ) (ε : ℝ) (r : ι → ℝ) (i : ι) : ℝ :=
  Real.sqrt (otParamB C₁ n ε) * r i / C₂
theorem otParamInvEtaP_def (C₁ C₂ : ℝ) (n : ℕ) (ε : ℝ) (r : ι → ℝ) :
    otParamInvEtaP C₁ C₂ n ε r = fun i ↦ Real.sqrt (otParamB C₁ n ε) * r i / C₂ := rfl
@[grind =] theorem otParamInvEtaP_apply (C₁ C₂ : ℝ) (n : ℕ) (ε : ℝ) (r : ι → ℝ) (i : ι) :
    otParamInvEtaP C₁ C₂ n ε r i = Real.sqrt (otParamB C₁ n ε) * r i / C₂ := rfl
/-- Nonnegativity of `otParamInvEtaP C₁ C₂ n ε r i` when `0 ≤ C₂` and `0 ≤ r i`. -/
theorem otParamInvEtaP_nonneg {C₁ C₂ : ℝ} {n : ℕ} {ε : ℝ} {r : ι → ℝ} {i : ι}
    (hC₂ : 0 ≤ C₂) (hr : 0 ≤ r i) : 0 ≤ otParamInvEtaP C₁ C₂ n ε r i :=
  div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hr) hC₂

/-- Dual regularization weight
$\tau_{\mu, j} = C_2 (c_j + C_3 / n) \varepsilon / (15 C_1 \log n \log(n / \varepsilon))$. -/
noncomputable def otParamTauMu (C₁ C₂ C₃ : ℝ) (n : ℕ) (ε : ℝ) (c : κ → ℝ) (j : κ) : ℝ :=
  C₂ * (c j + C₃ / n) * ε / (15 * C₁ * Real.log n * Real.log ((n : ℝ) / ε))
theorem otParamTauMu_def (C₁ C₂ C₃ : ℝ) (n : ℕ) (ε : ℝ) (c : κ → ℝ) : otParamTauMu C₁ C₂ C₃ n ε c =
    fun j ↦ C₂ * (c j + C₃ / n) * ε / (15 * C₁ * Real.log n * Real.log ((n : ℝ) / ε)) := rfl
@[grind =] theorem otParamTauMu_apply (C₁ C₂ C₃ : ℝ) (n : ℕ) (ε : ℝ) (c : κ → ℝ) (j : κ) :
    otParamTauMu C₁ C₂ C₃ n ε c j =
      C₂ * (c j + C₃ / n) * ε / (15 * C₁ * Real.log n * Real.log ((n : ℝ) / ε)) := rfl
/-- Strict positivity of `otParamTauMu C₁ C₂ C₃ n ε c j` when `0 < C₁, C₂, C₃`, `2 ≤ n`,
`0 < ε < n`, and `0 ≤ c j`. -/
theorem otParamTauMu_pos {C₁ C₂ C₃ : ℝ} {n : ℕ} {ε : ℝ} {c : κ → ℝ} {j : κ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) (hn : 2 ≤ n) (hε : 0 < ε) (hnε : ε < n)
    (hc : 0 ≤ c j) : 0 < otParamTauMu C₁ C₂ C₃ n ε c j :=
  div_pos (mul_pos (mul_pos hC₂ (add_pos_of_nonneg_of_pos hc (div_pos hC₃ (hε.trans hnε)))) hε)
    (mul_pos (mul_pos (mul_pos (by norm_num) hC₁) (Real.log_pos (by exact_mod_cast hn)))
      (Real.log_pos ((one_lt_div hε).mpr hnε)))

/-- Primal regularization weight $\tau_{p, i} = C_2 r_i \varepsilon / \log n$. -/
noncomputable def otParamTauP (C₂ : ℝ) (n : ℕ) (ε : ℝ) (r : ι → ℝ) (i : ι) : ℝ :=
  C₂ * r i * ε / Real.log n
theorem otParamTauP_def (C₂ : ℝ) (n : ℕ) (ε : ℝ) (r : ι → ℝ) :
    otParamTauP C₂ n ε r = fun i ↦ C₂ * r i * ε / Real.log n := rfl
@[grind =] theorem otParamTauP_apply (C₂ : ℝ) (n : ℕ) (ε : ℝ) (r : ι → ℝ) (i : ι) :
    otParamTauP C₂ n ε r i = C₂ * r i * ε / Real.log n := rfl
/-- Nonnegativity of `otParamTauP C₂ n ε r i` when `0 ≤ C₂`, `0 ≤ ε`, and `0 ≤ r i`. -/
theorem otParamTauP_nonneg {C₂ : ℝ} (n : ℕ) {ε : ℝ} {r : ι → ℝ} {i : ι}
    (hC₂ : 0 ≤ C₂) (hε : 0 ≤ ε) (hr : 0 ≤ r i) : 0 ≤ otParamTauP C₂ n ε r i :=
  div_nonneg (mul_nonneg (mul_nonneg hC₂ hr) hε) (Real.log_natCast_nonneg n)
/-- Vanishing of `otParamTauP C₂ n ε r i` implies `r i = 0` when `C₂ ≠ 0`, `2 ≤ n`, and `ε ≠ 0`. -/
theorem otParamTauP_eq_zero_imp {C₂ : ℝ} {n : ℕ} {ε : ℝ} {r : ι → ℝ} {i : ι}
    (hC₂ : C₂ ≠ 0) (hn : 2 ≤ n) (hε : ε ≠ 0) (h : otParamTauP C₂ n ε r i = 0) : r i = 0 := by
  have hlogn : Real.log n ≠ 0 := (Real.log_pos (by exact_mod_cast hn)).ne'
  rw [otParamTauP_apply, div_eq_zero_iff, mul_eq_zero, mul_eq_zero] at h
  rcases h with ((h1 | h2) | h3) | h4
  · exact absurd h1 hC₂
  · exact h2
  · exact absurd h3 hε
  · exact absurd h4 hlogn

/-- Exact dual parameter coupling $\tau_{\mu, j} \eta_{\mu, j} = \eta$. -/
theorem otParamTauMu_mul_otParamEtaMu {C₁ : ℝ} (C₂ : ℝ) {C₃ : ℝ} {n : ℕ} {ε : ℝ}
    {c : κ → ℝ} {j : κ} (hC₁ : 0 < C₁) (hC₃ : 0 < C₃) (hn : 2 ≤ n) (hε : 0 < ε) (hnε : ε < n)
    (hc : 0 ≤ c j) :
    otParamTauMu C₁ C₂ C₃ n ε c j * otParamEtaMu C₁ C₂ C₃ n ε c j = otParamEta C₁ C₂ n ε := by
  have hB : 0 < otParamB C₁ n ε := otParamB_pos hC₁ hε hnε
  have hsq : Real.sqrt (otParamB C₁ n ε) * Real.sqrt (otParamB C₁ n ε) =
      C₁ * Real.log ((n : ℝ) / ε) := Real.mul_self_sqrt hB.le
  have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have hden : 0 < c j + C₃ / n := add_pos_of_nonneg_of_pos hc (div_pos hC₃ (hε.trans hnε))
  rw [otParamTauMu_apply, otParamEtaMu_apply, otParamEta_def]
  have hprod : 15 * C₁ * Real.log n * Real.log ((n : ℝ) / ε) =
      15 * Real.log n * (Real.sqrt (otParamB C₁ n ε) * Real.sqrt (otParamB C₁ n ε)) := by
    rw [hsq]; ring
  rw [hprod]; field_simp [hden.ne', hlogn.ne', (Real.sqrt_pos.mpr hB).ne']

/-- Exact primal parameter coupling $\eta \cdot \eta_{p, i}^{-1} = \tau_{p, i}$, valid without
assuming $r_i \neq 0$. -/
theorem otParamEta_mul_otParamInvEtaP {C₁ C₂ : ℝ} {n : ℕ} {ε : ℝ} (r : ι → ℝ) (i : ι)
    (hC₁ : 0 < C₁) (hC₂ : C₂ ≠ 0) (hn : 2 ≤ n) (hε : 0 < ε) (hnε : ε < n) :
    otParamEta C₁ C₂ n ε * otParamInvEtaP C₁ C₂ n ε r i = otParamTauP C₂ n ε r i := by
  have hsqrt : Real.sqrt (otParamB C₁ n ε) ≠ 0 := (Real.sqrt_pos.mpr (otParamB_pos hC₁ hε hnε)).ne'
  have hlogn : Real.log n ≠ 0 := (Real.log_pos (by exact_mod_cast hn)).ne'
  rw [otParamEta_def, otParamInvEtaP_apply, otParamTauP_apply]; field_simp [hsqrt, hC₂, hlogn]

/-- Exact primal cancellation identity $\eta_{p, i}^{-1} \cdot (\eta_{p, i} r_i) = r_i$, valid
without assuming $r_i \neq 0$. -/
theorem otParamInvEtaP_mul_otParamEtaPR {C₁ C₂ : ℝ} {n : ℕ} {ε : ℝ} (r : ι → ℝ) (i : ι)
    (hC₁ : 0 < C₁) (hC₂ : C₂ ≠ 0) (hε : 0 < ε) (hnε : ε < n) :
    otParamInvEtaP C₁ C₂ n ε r i * otParamEtaPR C₁ C₂ n ε = r i := by
  have hsqrt : Real.sqrt (otParamB C₁ n ε) ≠ 0 := (Real.sqrt_pos.mpr (otParamB_pos hC₁ hε hnε)).ne'
  rw [otParamInvEtaP_apply, otParamEtaPR_def]; field_simp [hsqrt, hC₂]

/-- Exact total regularization sum identity. -/
theorem sum_otParamTau_eq [Fintype ι] [Fintype κ] {C₁ : ℝ} (C₂ C₃ : ℝ) {n : ℕ} {ε : ℝ}
    {c : κ → ℝ} {r : ι → ℝ} (hκ : Fintype.card κ = n) (hn : 2 ≤ n)
    (hc : ∑ j, c j = 1) (hr : ∑ i, r i = 1) :
    ∑ j, otParamTauMu C₁ C₂ C₃ n ε c j * Real.log 2 +
        ∑ i, otParamTauP C₂ n ε r i * Real.log (Fintype.card κ) =
      C₂ * (1 + C₃) * ε * Real.log 2 / (15 * C₁ * Real.log n * Real.log ((n : ℝ) / ε)) +
        C₂ * ε := by
  have hn_pos : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlogn : Real.log n ≠ 0 := (Real.log_pos (by exact_mod_cast hn)).ne'
  have hμ_sum : ∑ j : κ, otParamTauMu C₁ C₂ C₃ n ε c j * Real.log 2 =
      C₂ * (1 + C₃) * ε * Real.log 2 / (15 * C₁ * Real.log n * Real.log ((n : ℝ) / ε)) := by
    simp only [otParamTauMu_apply, ← Finset.sum_mul, ← Finset.sum_div]
    have hnum : ∑ j : κ, C₂ * (c j + C₃ / n) = C₂ * (1 + C₃) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, hc, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, hκ, mul_div_cancel₀ _ hn_pos]
    rw [hnum]; ring
  have hp_sum : ∑ i : ι, otParamTauP C₂ n ε r i * Real.log (Fintype.card κ) = C₂ * ε := by
    simp only [otParamTauP_apply, hκ, ← Finset.sum_mul, ← Finset.sum_div]
    have hnum : ∑ i : ι, C₂ * r i = C₂ := by rw [← Finset.mul_sum, hr, mul_one]
    rw [hnum, div_mul_cancel₀ _ hlogn]
  rw [hμ_sum, hp_sum]

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hlt := Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)
  rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
    show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.exp_neg] at hlt
  have hexp : Real.exp (1 / 2) < 2 := by
    rw [lt_inv_comm₀ (by norm_num) (Real.exp_pos (1 / 2 : ℝ))] at hlt; linarith
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp

/-- Total regularization sum bound `∑ j, τμ j * log 2 + ∑ i, τp i * log |κ| ≤ ε / 4`. -/
theorem sum_otParamTau_le [Fintype ι] [Fintype κ] {C₁ C₂ C₃ : ℝ} {n : ℕ} {ε : ℝ}
    {c : κ → ℝ} {r : ι → ℝ} (hκ : Fintype.card κ = n) (hn : 2 ≤ n) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂) (hC₃ : C₃ ≤ 1) (hc : ∑ j, c j = 1) (hr : ∑ i, r i = 1)
    (hC : 4 * C₂ / (15 * C₁) + C₂ ≤ 1 / 4) :
    ∑ j, otParamTauMu C₁ C₂ C₃ n ε c j * Real.log 2 +
        ∑ i, otParamTauP C₂ n ε r i * Real.log (Fintype.card κ) ≤ ε / 4 := by
  rw [sum_otParamTau_eq C₂ C₃ hκ hn hc hr]
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn2
  have hlog_div : Real.log 2 ≤ Real.log ((n : ℝ) / ε) :=
    Real.log_le_log (by norm_num) ((le_div_iff₀ hε0).mpr (by nlinarith))
  have hden1 : 15 * C₁ * Real.log 2 * Real.log 2 ≤
      15 * C₁ * Real.log n * Real.log ((n : ℝ) / ε) := by
    have h1 : 0 < 15 * C₁ := by positivity
    have h2 : Real.log 2 * Real.log 2 ≤ Real.log n * Real.log ((n : ℝ) / ε) :=
      mul_le_mul hlogn hlog_div hlog2_pos.le (hlog2_pos.trans_le hlogn).le
    nlinarith
  have hnum_le : C₂ * (1 + C₃) * ε * Real.log 2 ≤ C₂ * 2 * ε * Real.log 2 := by
    have hnonneg : 0 ≤ C₂ * ε * Real.log 2 := by positivity
    nlinarith
  have hstep : C₂ * (1 + C₃) * ε * Real.log 2 / (15 * C₁ * Real.log n * Real.log ((n : ℝ) / ε)) ≤
      C₂ * 2 * ε * Real.log 2 / (15 * C₁ * Real.log 2 * Real.log 2) :=
    div_le_div₀ (by positivity) hnum_le (by positivity) hden1
  have hsimp : C₂ * 2 * ε * Real.log 2 / (15 * C₁ * Real.log 2 * Real.log 2) =
      (2 * C₂ / (15 * C₁ * Real.log 2)) * ε := by field_simp [hC₁.ne', hlog2_pos.ne']
  have hlog2_half : 2 * C₂ / (15 * C₁ * Real.log 2) ≤ 4 * C₂ / (15 * C₁) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : (1 / 2 : ℝ) * (4 * C₂ * (15 * C₁)) ≤ Real.log 2 * (4 * C₂ * (15 * C₁)) :=
      mul_le_mul_of_nonneg_right half_lt_log_two.le (by positivity)
    linarith
  have hterm1 : C₂ * (1 + C₃) * ε * Real.log 2 / (15 * C₁ * Real.log n * Real.log ((n : ℝ) / ε)) ≤
      (4 * C₂ / (15 * C₁)) * ε :=
    hstep.trans (hsimp.le.trans (mul_le_mul_of_nonneg_right hlog2_half hε0.le))
  nlinarith

end Parameters

/-! ### 3. Extragradient updates, recursive trajectory, and invariants -/

section ExtragradientUpdates

variable {ι κ : Type*}

/-- Single mirror-descent update step for dual variables `μ`. -/
noncomputable def otMuUpdateStep [Fintype ι] (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (ημ : κ → ℝ)
    (μBase : κ → Bool → ℝ) (pGrad : ι → κ → ℝ) (j : κ) (s : Bool) : ℝ :=
  normalizeProb (fun b : Bool ↦ μBase j b ^ (1 - η) *
    Real.exp (ημ j * (if b then (1 : ℝ) else -1) * ((∑ i, r i * pGrad i j) - c j))) s

theorem otMuUpdateStep_def [Fintype ι] (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (ημ : κ → ℝ)
    (μBase : κ → Bool → ℝ) (pGrad : ι → κ → ℝ) (j : κ) :
    otMuUpdateStep r c η ημ μBase pGrad j = normalizeProb (fun b : Bool ↦ μBase j b ^ (1 - η) *
      Real.exp (ημ j * (if b then (1 : ℝ) else -1) * ((∑ i, r i * pGrad i j) - c j))) := rfl

@[simp, grind =] theorem otMuUpdateStep_apply [Fintype ι] (r : ι → ℝ) (c : κ → ℝ) (η : ℝ)
    (ημ : κ → ℝ) (μBase : κ → Bool → ℝ) (pGrad : ι → κ → ℝ) (j : κ) (s : Bool) :
    otMuUpdateStep r c η ημ μBase pGrad j s = normalizeProb (fun b : Bool ↦ μBase j b ^ (1 - η) *
      Real.exp (ημ j * (if b then (1 : ℝ) else -1) * ((∑ i, r i * pGrad i j) - c j))) s := rfl

private lemma otMuStepWeight_pos [Fintype ι] (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (ημ : κ → ℝ)
    {μBase : κ → Bool → ℝ} (pGrad : ι → κ → ℝ) {j : κ} (hμ : ∀ b, 0 < μBase j b) (b : Bool) :
    0 < μBase j b ^ (1 - η) *
      Real.exp (ημ j * (if b then (1 : ℝ) else -1) * ((∑ i, r i * pGrad i j) - c j)) :=
  mul_pos (Real.rpow_pos_of_pos (hμ b) _) (Real.exp_pos _)

/-- Strict positivity of `otMuUpdateStep` whenever `∀ b, 0 < μBase j b`. -/
theorem otMuUpdateStep_pos [Fintype ι] (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (ημ : κ → ℝ)
    {μBase : κ → Bool → ℝ} (pGrad : ι → κ → ℝ) {j : κ} (hμ : ∀ b, 0 < μBase j b) (s : Bool) :
    0 < otMuUpdateStep r c η ημ μBase pGrad j s :=
  normalizeProb_pos (fun b ↦ (otMuStepWeight_pos r c η ημ pGrad hμ b).le)
    (otMuStepWeight_pos r c η ημ pGrad hμ s)

/-- `otMuUpdateStep ... j` is a probability distribution on `Bool` when `∀ b, 0 < μBase j b`. -/
theorem isProbDist_otMuUpdateStep [Fintype ι] (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (ημ : κ → ℝ)
    {μBase : κ → Bool → ℝ} (pGrad : ι → κ → ℝ) {j : κ} (hμ : ∀ b, 0 < μBase j b) :
    ProbabilityTheory.IsProbDist (otMuUpdateStep r c η ημ μBase pGrad j) :=
  isProbDist_normalizeProb (fun b ↦ (otMuStepWeight_pos r c η ημ pGrad hμ b).le)
    (Finset.sum_pos (fun b _ ↦ otMuStepWeight_pos r c η ημ pGrad hμ b) Finset.univ_nonempty)

/-- Log-coordinate expansion for `otMuUpdateStep`. -/
theorem log_otMuUpdateStep [Fintype ι] (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (ημ : κ → ℝ)
    {μBase : κ → Bool → ℝ} (pGrad : ι → κ → ℝ) {j : κ} (hμ : ∀ b, 0 < μBase j b) (s : Bool) :
    Real.log (otMuUpdateStep r c η ημ μBase pGrad j s) =
      (1 - η) * Real.log (μBase j s) +
        ημ j * (if s then (1 : ℝ) else -1) * ((∑ i, r i * pGrad i j) - c j) -
        Real.log (∑ b : Bool, μBase j b ^ (1 - η) *
          Real.exp (ημ j * (if b then (1 : ℝ) else -1) * ((∑ i, r i * pGrad i j) - c j))) := by
  rw [otMuUpdateStep_apply, log_normalizeProb (otMuStepWeight_pos r c η ημ pGrad hμ) s,
    Real.log_mul (Real.rpow_pos_of_pos (hμ s) _).ne' (Real.exp_ne_zero _),
    Real.log_rpow (hμ s), Real.log_exp]

/-- Normalizer-free log-ratio identity for `otMuUpdateStep`. -/
theorem log_otMuUpdateStep_sub [Fintype ι] (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (ημ : κ → ℝ)
    {μBase : κ → Bool → ℝ} (pGrad : ι → κ → ℝ) {j : κ} (hμ : ∀ b, 0 < μBase j b) (s₁ s₂ : Bool) :
    Real.log (otMuUpdateStep r c η ημ μBase pGrad j s₁) -
        Real.log (otMuUpdateStep r c η ημ μBase pGrad j s₂) =
      (1 - η) * (Real.log (μBase j s₁) - Real.log (μBase j s₂)) +
        ημ j * ((if s₁ then (1 : ℝ) else -1) - (if s₂ then (1 : ℝ) else -1)) *
          ((∑ i, r i * pGrad i j) - c j) := by
  rw [log_otMuUpdateStep r c η ημ pGrad hμ s₁, log_otMuUpdateStep r c η ημ pGrad hμ s₂]; ring

/-- Normalizer-canceling inner-product identity for `otMuUpdateStep` against any zero-sum vector
`v : Bool → ℝ`. -/
theorem sum_mul_log_otMuUpdateStep [Fintype ι] (r : ι → ℝ) (c : κ → ℝ) (η : ℝ) (ημ : κ → ℝ)
    {μBase : κ → Bool → ℝ} (pGrad : ι → κ → ℝ) {j : κ} (hμ : ∀ b, 0 < μBase j b)
    {v : Bool → ℝ} (hv : ∑ s : Bool, v s = 0) :
    ∑ s : Bool, v s * Real.log (otMuUpdateStep r c η ημ μBase pGrad j s) =
      (1 - η) * ∑ s : Bool, v s * Real.log (μBase j s) +
        ημ j * (v true - v false) * ((∑ i, r i * pGrad i j) - c j) := by
  have hlog : ∀ s, v s * Real.log (otMuUpdateStep r c η ημ μBase pGrad j s) =
      (1 - η) * (v s * Real.log (μBase j s)) +
        v s * (ημ j * (if s then (1 : ℝ) else -1) * ((∑ i, r i * pGrad i j) - c j)) -
        v s * Real.log (∑ b : Bool, μBase j b ^ (1 - η) *
          Real.exp (ημ j * (if b then (1 : ℝ) else -1) * ((∑ i, r i * pGrad i j) - c j))) :=
    fun s ↦ by rw [log_otMuUpdateStep r c η ημ pGrad hμ s]; ring
  simp_rw [hlog, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hv, zero_mul,
    sub_zero, ← Finset.mul_sum]
  congr 1; simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]; ring

/-- Single mirror-descent update step for primal variables `p`. -/
noncomputable def otPUpdateStep [Fintype κ] (W : Matrix ι κ ℝ) (η ηPR : ℝ)
    (pBase : ι → κ → ℝ) (μGrad : κ → Bool → ℝ) (i : ι) (j : κ) : ℝ :=
  normalizeProb (fun k : κ ↦ pBase i k ^ (1 - η) *
    Real.exp (-(ηPR * ((1 / 2 : ℝ) * W i k + (μGrad k true - μGrad k false))))) j

theorem otPUpdateStep_def [Fintype κ] (W : Matrix ι κ ℝ) (η ηPR : ℝ)
    (pBase : ι → κ → ℝ) (μGrad : κ → Bool → ℝ) (i : ι) :
    otPUpdateStep W η ηPR pBase μGrad i = normalizeProb (fun k : κ ↦ pBase i k ^ (1 - η) *
      Real.exp (-(ηPR * ((1 / 2 : ℝ) * W i k + (μGrad k true - μGrad k false))))) := rfl

@[simp, grind =] theorem otPUpdateStep_apply [Fintype κ] (W : Matrix ι κ ℝ) (η ηPR : ℝ)
    (pBase : ι → κ → ℝ) (μGrad : κ → Bool → ℝ) (i : ι) (j : κ) :
    otPUpdateStep W η ηPR pBase μGrad i j = normalizeProb (fun k : κ ↦ pBase i k ^ (1 - η) *
      Real.exp (-(ηPR * ((1 / 2 : ℝ) * W i k + (μGrad k true - μGrad k false))))) j := rfl

private lemma otPStepWeight_pos (W : Matrix ι κ ℝ) (η ηPR : ℝ)
    {pBase : ι → κ → ℝ} (μGrad : κ → Bool → ℝ) {i : ι} (hp : ∀ k, 0 < pBase i k) (k : κ) :
    0 < pBase i k ^ (1 - η) *
      Real.exp (-(ηPR * ((1 / 2 : ℝ) * W i k + (μGrad k true - μGrad k false)))) :=
  mul_pos (Real.rpow_pos_of_pos (hp k) _) (Real.exp_pos _)

/-- Strict positivity of `otPUpdateStep` whenever `∀ k, 0 < pBase i k`. -/
theorem otPUpdateStep_pos [Fintype κ] (W : Matrix ι κ ℝ) (η ηPR : ℝ)
    {pBase : ι → κ → ℝ} (μGrad : κ → Bool → ℝ) {i : ι} (hp : ∀ k, 0 < pBase i k) (j : κ) :
    0 < otPUpdateStep W η ηPR pBase μGrad i j :=
  normalizeProb_pos (fun k ↦ (otPStepWeight_pos W η ηPR μGrad hp k).le)
    (otPStepWeight_pos W η ηPR μGrad hp j)

/-- `otPUpdateStep ... i` is a probability distribution on `κ` when `[Nonempty κ]` and
`∀ k, 0 < pBase i k`. -/
theorem isProbDist_otPUpdateStep [Fintype κ] [Nonempty κ] (W : Matrix ι κ ℝ) (η ηPR : ℝ)
    {pBase : ι → κ → ℝ} (μGrad : κ → Bool → ℝ) {i : ι} (hp : ∀ k, 0 < pBase i k) :
    ProbabilityTheory.IsProbDist (otPUpdateStep W η ηPR pBase μGrad i) :=
  isProbDist_normalizeProb (fun k ↦ (otPStepWeight_pos W η ηPR μGrad hp k).le)
    (Finset.sum_pos (fun k _ ↦ otPStepWeight_pos W η ηPR μGrad hp k) Finset.univ_nonempty)

/-- Log-coordinate expansion for `otPUpdateStep`. -/
theorem log_otPUpdateStep [Fintype κ] (W : Matrix ι κ ℝ) (η ηPR : ℝ)
    {pBase : ι → κ → ℝ} (μGrad : κ → Bool → ℝ) {i : ι} (hp : ∀ k, 0 < pBase i k) (j : κ) :
    Real.log (otPUpdateStep W η ηPR pBase μGrad i j) =
      (1 - η) * Real.log (pBase i j) -
        ηPR * ((1 / 2 : ℝ) * W i j + (μGrad j true - μGrad j false)) -
        Real.log (∑ k : κ, pBase i k ^ (1 - η) *
          Real.exp (-(ηPR * ((1 / 2 : ℝ) * W i k + (μGrad k true - μGrad k false))))) := by
  rw [otPUpdateStep_apply, log_normalizeProb (otPStepWeight_pos W η ηPR μGrad hp) j,
    Real.log_mul (Real.rpow_pos_of_pos (hp j) _).ne' (Real.exp_ne_zero _),
    Real.log_rpow (hp j), Real.log_exp]; ring

/-- Normalizer-free log-ratio identity for `otPUpdateStep`. -/
theorem log_otPUpdateStep_sub [Fintype κ] (W : Matrix ι κ ℝ) (η ηPR : ℝ)
    {pBase : ι → κ → ℝ} (μGrad : κ → Bool → ℝ) {i : ι} (hp : ∀ k, 0 < pBase i k) (j₁ j₂ : κ) :
    Real.log (otPUpdateStep W η ηPR pBase μGrad i j₁) -
        Real.log (otPUpdateStep W η ηPR pBase μGrad i j₂) =
      (1 - η) * (Real.log (pBase i j₁) - Real.log (pBase i j₂)) -
        ηPR * ((1 / 2 : ℝ) * (W i j₁ - W i j₂) +
          ((μGrad j₁ true - μGrad j₁ false) - (μGrad j₂ true - μGrad j₂ false))) := by
  rw [log_otPUpdateStep W η ηPR μGrad hp j₁, log_otPUpdateStep W η ηPR μGrad hp j₂]; ring

/-- Normalizer-canceling inner-product identity for `otPUpdateStep` against any zero-sum vector
`v : κ → ℝ`. -/
theorem sum_mul_log_otPUpdateStep [Fintype κ] (W : Matrix ι κ ℝ) (η ηPR : ℝ)
    {pBase : ι → κ → ℝ} (μGrad : κ → Bool → ℝ) {i : ι} (hp : ∀ k, 0 < pBase i k)
    {v : κ → ℝ} (hv : ∑ j : κ, v j = 0) :
    ∑ j : κ, v j * Real.log (otPUpdateStep W η ηPR pBase μGrad i j) =
      (1 - η) * ∑ j : κ, v j * Real.log (pBase i j) -
        ηPR * ∑ j : κ, v j * ((1 / 2 : ℝ) * W i j + (μGrad j true - μGrad j false)) := by
  have hlog : ∀ j, v j * Real.log (otPUpdateStep W η ηPR pBase μGrad i j) =
      (1 - η) * (v j * Real.log (pBase i j)) -
        ηPR * (v j * ((1 / 2 : ℝ) * W i j + (μGrad j true - μGrad j false))) -
        v j * Real.log (∑ k : κ, pBase i k ^ (1 - η) *
          Real.exp (-(ηPR * ((1 / 2 : ℝ) * W i k + (μGrad k true - μGrad k false))))) :=
    fun j ↦ by rw [log_otPUpdateStep W η ηPR μGrad hp j]; ring
  simp_rw [hlog, Finset.sum_sub_distrib, ← Finset.sum_mul, hv, zero_mul, sub_zero, ← Finset.mul_sum]

section VariationalMirrorDescent

private lemma isSimplexWeightOn_univ_iff_isProbDist_alg {α : Type*} [Fintype α] {q : α → ℝ} :
    (Finset.univ : Finset α).IsSimplexWeightOn q ↔ ProbabilityTheory.IsProbDist q := by
  simp only [Finset.isSimplexWeightOn_iff, Finset.mem_univ, forall_true_left,
    ProbabilityTheory.isProbDist_iff]

private lemma isMaxOn_gibbs_iff_eq_softmax {α : Type*} [Fintype α] [Nonempty α]
    {x f : α → ℝ} (hx : ProbabilityTheory.IsProbDist x) :
    (∀ q : α → ℝ, ProbabilityTheory.IsProbDist q →
      ∑ a, q a * f a - ∑ a, q a * Real.log (q a) ≤
        ∑ a, x a * f a - ∑ a, x a * Real.log (x a)) ↔
      x = Finset.univ.softmax f := by
  have hs : (Finset.univ : Finset α).Nonempty := Finset.univ_nonempty
  have hxs : (Finset.univ : Finset α).IsSimplexWeightOn x :=
    isSimplexWeightOn_univ_iff_isProbDist_alg.mpr hx
  have hsoft_dist : ProbabilityTheory.IsProbDist (Finset.univ.softmax f) :=
    isSimplexWeightOn_univ_iff_isProbDist_alg.mp (Finset.isSimplexWeightOn_softmax hs f)
  have hlse : (Finset.univ : Finset α).logSumExp f =
      ∑ a, Finset.univ.softmax f a * f a -
        ∑ a, Finset.univ.softmax f a * Real.log (Finset.univ.softmax f a) :=
    ((Finset.sum_mul_sub_sum_mul_log_eq_logSumExp_iff
      (Finset.isSimplexWeightOn_softmax hs f) f).mpr fun _ _ ↦ rfl).symm
  constructor
  · intro hmax
    have hge : (Finset.univ : Finset α).logSumExp f ≤
        ∑ a, x a * f a - ∑ a, x a * Real.log (x a) := hlse.symm ▸ hmax _ hsoft_dist
    have heq : ∑ a, x a * f a - ∑ a, x a * Real.log (x a) =
        (Finset.univ : Finset α).logSumExp f :=
      le_antisymm (Finset.sum_mul_sub_sum_mul_log_le_logSumExp hxs f) hge
    exact funext fun a ↦ (Finset.sum_mul_sub_sum_mul_log_eq_logSumExp_iff hxs f).mp
      heq a (Finset.mem_univ a)
  · rintro rfl q hq
    rw [← hlse]
    exact Finset.sum_mul_sub_sum_mul_log_le_logSumExp
      (isSimplexWeightOn_univ_iff_isProbDist_alg.mpr hq) f

private lemma normalizeProb_exp_eq_softmax {α : Type*} [Fintype α] (g : α → ℝ) :
    normalizeProb (fun a ↦ Real.exp (g a)) = Finset.univ.softmax g := by
  ext a
  simp only [normalizeProb_apply, Finset.softmax_apply, div_eq_mul_inv]

/-- Literal dual variational mirror-descent objective at column `j`:
`⟨∇_{μ_j} F(pGrad, μGrad), μ⟩ - (ημ j)⁻¹ * discreteKLDiv μ (μBase j)`.
For `μGrad ≠ μBase`, evaluating `-τμ j * (log (μGrad j s) + 1)` at `μGrad` rather than `μBase`
yields `(μBase j s) * (μGrad j s)^{-η}` rather than `(μBase j s)^{1-η}`. -/
noncomputable def otMuMirrorObj [Fintype ι] (r : ι → ℝ) (c : κ → ℝ) (ημ τμ : κ → ℝ)
    (μBase μGrad : κ → Bool → ℝ) (pGrad : ι → κ → ℝ) (j : κ) (μ : Bool → ℝ) : ℝ :=
  (μ true - μ false) * ((∑ i, r i * pGrad i j) - c j) -
      τμ j * ∑ s : Bool, μ s * (Real.log (μGrad j s) + 1) -
    (ημ j)⁻¹ * discreteKLDiv μ (μBase j)

theorem otMuMirrorObj_def [Fintype ι] (r : ι → ℝ) (c : κ → ℝ) (ημ τμ : κ → ℝ)
    (μBase μGrad : κ → Bool → ℝ) (pGrad : ι → κ → ℝ) (j : κ) (μ : Bool → ℝ) :
    otMuMirrorObj r c ημ τμ μBase μGrad pGrad j μ =
      (μ true - μ false) * ((∑ i, r i * pGrad i j) - c j) -
        τμ j * ∑ s : Bool, μ s * (Real.log (μGrad j s) + 1) -
      (ημ j)⁻¹ * discreteKLDiv μ (μBase j) := rfl

private lemma otMuMirrorObj_eq_gibbs {r : ι → ℝ} {c : κ → ℝ} [Fintype ι]
    {ημ τμ : κ → ℝ} (ηVal : ℝ) {μBase μGrad : κ → Bool → ℝ} {pGrad : ι → κ → ℝ} {j : κ}
    (hημ : 0 < ημ j) (hτμ : τμ j * ημ j = ηVal) (hμB : ∀ s, 0 < μBase j s)
    {μ : Bool → ℝ} (hμ : ProbabilityTheory.IsProbDist μ) :
    otMuMirrorObj r c ημ τμ μBase μGrad pGrad j μ =
      (ημ j)⁻¹ * (∑ s : Bool, μ s *
        (Real.log (μBase j s) - ηVal * Real.log (μGrad j s) +
          ημ j * (if s then (1 : ℝ) else -1) * ((∑ i, r i * pGrad i j) - c j)) -
        ∑ s : Bool, μ s * Real.log (μ s)) - τμ j := by
  have hsum_one : ∑ s : Bool, μ s = 1 := hμ.sum_eq_one
  have hbool : (μ true - μ false) * ((∑ i, r i * pGrad i j) - c j) =
      (ημ j)⁻¹ * ∑ s : Bool, μ s *
        (ημ j * (if s then (1 : ℝ) else -1) * ((∑ i, r i * pGrad i j) - c j)) := by
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
    field_simp [hημ.ne']; ring
  have hkl : (ημ j)⁻¹ * discreteKLDiv μ (μBase j) =
      (ημ j)⁻¹ * (∑ s : Bool, μ s * Real.log (μ s) -
        ∑ s : Bool, μ s * Real.log (μBase j s)) := by
    rw [discreteKLDiv_eq_sum, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hs0 : μ s = 0
    · simp [hs0]
    · rw [Real.log_div hs0 (hμB s).ne']; ring
  have hent : τμ j * ∑ s : Bool, μ s * (Real.log (μGrad j s) + 1) =
      (ημ j)⁻¹ * (ηVal * ∑ s : Bool, μ s * Real.log (μGrad j s)) + τμ j := by
    have hsplit : ∑ s : Bool, μ s * (Real.log (μGrad j s) + 1) =
        (∑ s, μ s * Real.log (μGrad j s)) + 1 := by
      simp_rw [mul_add, mul_one, Finset.sum_add_distrib, hsum_one]
    rw [hsplit, mul_add, mul_one, ← hτμ]
    field_simp [hημ.ne']
  rw [otMuMirrorObj_def, hbool, hkl, hent]
  have hrhs : (ημ j)⁻¹ * (∑ s : Bool, μ s *
        (Real.log (μBase j s) - ηVal * Real.log (μGrad j s) +
          ημ j * (if s then (1 : ℝ) else -1) * ((∑ i, r i * pGrad i j) - c j)) -
        ∑ s : Bool, μ s * Real.log (μ s)) - τμ j =
      ((ημ j)⁻¹ * ∑ s : Bool, μ s *
          (ημ j * (if s then (1 : ℝ) else -1) * ((∑ i, r i * pGrad i j) - c j))) -
        ((ημ j)⁻¹ * (ηVal * ∑ s : Bool, μ s * Real.log (μGrad j s)) + τμ j) -
        ((ημ j)⁻¹ * (∑ s : Bool, μ s * Real.log (μ s) -
          ∑ s : Bool, μ s * Real.log (μBase j s))) := by
    have hsep : ∑ s : Bool, μ s *
        (Real.log (μBase j s) - ηVal * Real.log (μGrad j s) +
          ημ j * (if s then (1 : ℝ) else -1) * ((∑ i, r i * pGrad i j) - c j)) =
        (∑ s : Bool, μ s * Real.log (μBase j s)) -
          ηVal * (∑ s : Bool, μ s * Real.log (μGrad j s)) +
          ∑ s : Bool, μ s *
            (ημ j * (if s then (1 : ℝ) else -1) * ((∑ i, r i * pGrad i j) - c j)) := by
      have hterm : ∀ s : Bool, μ s * (Real.log (μBase j s) - ηVal * Real.log (μGrad j s) +
            ημ j * (if s then (1 : ℝ) else -1) * ((∑ i, r i * pGrad i j) - c j)) =
          μ s * Real.log (μBase j s) - ηVal * (μ s * Real.log (μGrad j s)) +
            μ s * (ημ j * (if s then (1 : ℝ) else -1) * ((∑ i, r i * pGrad i j) - c j)) :=
        fun s ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsep]; ring
  exact hrhs.symm

private lemma otMuUpdateStep_eq_softmax_of_pos [Fintype ι] (r : ι → ℝ) (c : κ → ℝ) (η : ℝ)
    (ημ : κ → ℝ) {μBase : κ → Bool → ℝ} (pGrad : ι → κ → ℝ) {j : κ}
    (hμB : ∀ s, 0 < μBase j s) :
    otMuUpdateStep r c η ημ μBase pGrad j = Finset.univ.softmax (fun s : Bool ↦
      (1 - η) * Real.log (μBase j s) +
        ημ j * (if s then (1 : ℝ) else -1) * ((∑ i, r i * pGrad i j) - c j)) := by
  rw [otMuUpdateStep_def, ← normalizeProb_exp_eq_softmax]
  congr 1; ext s
  rw [Real.exp_add, Real.rpow_def_of_pos (hμB s), mul_comm (Real.log _)]

/-- **Repaired variational characterization of `otMuUpdateStep` for arbitrary `pGrad`**: evaluating
the entropy gradient at `μBase` (i.e. `otMuMirrorObj r c ημ τμ μBase μBase pGrad j`), `μ'`
maximizes the mirror-descent objective on `Δ₂` iff `μ' = otMuUpdateStep r c η ημ μBase pGrad j`. -/
theorem isMaxOn_otMuMirrorObj_repaired [Fintype ι] {r : ι → ℝ} {c : κ → ℝ} {η : ℝ}
    {ημ τμ : κ → ℝ} {μBase : κ → Bool → ℝ} {pGrad : ι → κ → ℝ} {j : κ}
    (hημ : 0 < ημ j) (hτμ : τμ j * ημ j = η) (hμB : ∀ s, 0 < μBase j s)
    {μ' : Bool → ℝ} (hμ' : ProbabilityTheory.IsProbDist μ') :
    IsMaxOn (otMuMirrorObj r c ημ τμ μBase μBase pGrad j)
        {μ : Bool → ℝ | ProbabilityTheory.IsProbDist μ} μ' ↔
      μ' = otMuUpdateStep r c η ημ μBase pGrad j := by
  let f : Bool → ℝ := fun s ↦ (1 - η) * Real.log (μBase j s) +
    ημ j * (if s then (1 : ℝ) else -1) * ((∑ i, r i * pGrad i j) - c j)
  have hf : ∀ s, Real.log (μBase j s) - η * Real.log (μBase j s) +
      ημ j * (if s then (1 : ℝ) else -1) * ((∑ i, r i * pGrad i j) - c j) = f s := fun s ↦ by
    dsimp only [f]; ring
  rw [otMuUpdateStep_eq_softmax_of_pos r c η ημ pGrad hμB, ← isMaxOn_gibbs_iff_eq_softmax hμ']
  constructor
  · intro h q hq
    have hle : otMuMirrorObj r c ημ τμ μBase μBase pGrad j q ≤
        otMuMirrorObj r c ημ τμ μBase μBase pGrad j μ' := h hq
    rw [otMuMirrorObj_eq_gibbs η hημ hτμ hμB hq, otMuMirrorObj_eq_gibbs η hημ hτμ hμB hμ'] at hle
    have hinv_le : (ημ j)⁻¹ * ((∑ s, q s *
          (Real.log (μBase j s) - η * Real.log (μBase j s) +
            ημ j * (if s then (1 : ℝ) else -1) * ((∑ i, r i * pGrad i j) - c j)) -
          ∑ s, q s * Real.log (q s)) -
        (∑ s, μ' s *
          (Real.log (μBase j s) - η * Real.log (μBase j s) +
            ημ j * (if s then (1 : ℝ) else -1) * ((∑ i, r i * pGrad i j) - c j)) -
          ∑ s, μ' s * Real.log (μ' s))) ≤ 0 := by linarith
    have hnonpos := nonpos_of_mul_nonpos_right hinv_le (inv_pos.mpr hημ)
    have hle' : ∑ a, q a * (Real.log (μBase j a) - η * Real.log (μBase j a) +
          ημ j * (if a then (1 : ℝ) else -1) * ((∑ i, r i * pGrad i j) - c j)) -
        ∑ a, q a * Real.log (q a) ≤
        ∑ a, μ' a * (Real.log (μBase j a) - η * Real.log (μBase j a) +
          ημ j * (if a then (1 : ℝ) else -1) * ((∑ i, r i * pGrad i j) - c j)) -
        ∑ a, μ' a * Real.log (μ' a) := by linarith
    simpa only [f, hf] using hle'
  · intro h q hq
    change otMuMirrorObj r c ημ τμ μBase μBase pGrad j q ≤
      otMuMirrorObj r c ημ τμ μBase μBase pGrad j μ'
    rw [otMuMirrorObj_eq_gibbs η hημ hτμ hμB hq, otMuMirrorObj_eq_gibbs η hημ hτμ hμB hμ']
    have hgibbs := h q hq
    have hgibbs' : ∑ a, q a * (Real.log (μBase j a) - η * Real.log (μBase j a) +
          ημ j * (if a then (1 : ℝ) else -1) * ((∑ i, r i * pGrad i j) - c j)) -
        ∑ a, q a * Real.log (q a) ≤
        ∑ a, μ' a * (Real.log (μBase j a) - η * Real.log (μBase j a) +
          ημ j * (if a then (1 : ℝ) else -1) * ((∑ i, r i * pGrad i j) - c j)) -
        ∑ a, μ' a * Real.log (μ' a) := by
      simpa only [f, hf] using hgibbs
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left hgibbs' (inv_nonneg.mpr hημ.le)) (τμ j)

/-- **Exact `μGrad = μBase` variational equivalence**: when `μGrad = μBase`, `otMuUpdateStep` is
the unique maximizer of `otMuMirrorObj` on `Δ₂`. -/
theorem isMaxOn_otMuMirrorObj_iff_of_eq [Fintype ι] {r : ι → ℝ} {c : κ → ℝ} {η : ℝ}
    {ημ τμ : κ → ℝ} {μBase μGrad : κ → Bool → ℝ} {pGrad : ι → κ → ℝ} {j : κ}
    (hGrad : μGrad = μBase) (hημ : 0 < ημ j) (hτμ : τμ j * ημ j = η)
    (hμB : ∀ s, 0 < μBase j s) {μ' : Bool → ℝ} (hμ' : ProbabilityTheory.IsProbDist μ') :
    IsMaxOn (otMuMirrorObj r c ημ τμ μBase μGrad pGrad j)
        {μ : Bool → ℝ | ProbabilityTheory.IsProbDist μ} μ' ↔
      μ' = otMuUpdateStep r c η ημ μBase pGrad j := by
  subst hGrad; exact isMaxOn_otMuMirrorObj_repaired hημ hτμ hμB hμ'

/-- Literal primal variational mirror-descent objective at row `i`:
`⟨∇_{p_i} F(pGrad, μGrad), p⟩ + (η_{p, i})⁻¹ * discreteKLDiv p (pBase i)`.
Parameterized directly via `ηPR = η_{p, i} r_i` and `invEtaP = η_{p, i}⁻¹` so `r_i = 0` is
well-defined. -/
noncomputable def otPMirrorObj [Fintype κ] (W : Matrix ι κ ℝ) (r : ι → ℝ) (τp invEtaP : ι → ℝ)
    (pBase pGrad : ι → κ → ℝ) (μGrad : κ → Bool → ℝ) (i : ι) (p : κ → ℝ) : ℝ :=
  r i * ∑ j, p j * ((1 / 2 : ℝ) * W i j + (μGrad j true - μGrad j false)) +
    τp i * ∑ j, p j * (Real.log (pGrad i j) + 1) +
    invEtaP i * discreteKLDiv p (pBase i)

theorem otPMirrorObj_def [Fintype κ] (W : Matrix ι κ ℝ) (r : ι → ℝ) (τp invEtaP : ι → ℝ)
    (pBase pGrad : ι → κ → ℝ) (μGrad : κ → Bool → ℝ) (i : ι) (p : κ → ℝ) :
    otPMirrorObj W r τp invEtaP pBase pGrad μGrad i p =
      r i * ∑ j, p j * ((1 / 2 : ℝ) * W i j + (μGrad j true - μGrad j false)) +
        τp i * ∑ j, p j * (Real.log (pGrad i j) + 1) +
        invEtaP i * discreteKLDiv p (pBase i) := rfl

private lemma otPMirrorObj_eq_neg_gibbs [Fintype κ] {W : Matrix ι κ ℝ} {r : ι → ℝ}
    {τp invEtaP : ι → ℝ} {η ηPR : ℝ} {pBase pGrad : ι → κ → ℝ} {μGrad : κ → Bool → ℝ} {i : ι}
    (hcoupl_p : η * invEtaP i = τp i) (hcoupl_PR : invEtaP i * ηPR = r i)
    (hpB : ∀ j, 0 < pBase i j) {p : κ → ℝ} (hp : ProbabilityTheory.IsProbDist p) :
    otPMirrorObj W r τp invEtaP pBase pGrad μGrad i p =
      invEtaP i * (∑ j, p j * Real.log (p j) - ∑ j, p j *
        (Real.log (pBase i j) - η * Real.log (pGrad i j) -
          ηPR * ((1 / 2 : ℝ) * W i j + (μGrad j true - μGrad j false)))) + τp i := by
  have hsum_one : ∑ j, p j = 1 := hp.sum_eq_one
  have hlin : r i * ∑ j, p j * ((1 / 2 : ℝ) * W i j + (μGrad j true - μGrad j false)) =
      invEtaP i * ∑ j, p j * (ηPR * ((1 / 2 : ℝ) * W i j + (μGrad j true - μGrad j false))) := by
    rw [← hcoupl_PR, mul_assoc, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hkl : invEtaP i * discreteKLDiv p (pBase i) =
      invEtaP i * (∑ j, p j * Real.log (p j) - ∑ j, p j * Real.log (pBase i j)) := by
    rw [discreteKLDiv_eq_sum, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj0 : p j = 0
    · simp [hj0]
    · rw [Real.log_div hj0 (hpB j).ne']; ring
  have hent : τp i * ∑ j, p j * (Real.log (pGrad i j) + 1) =
      invEtaP i * (η * ∑ j, p j * Real.log (pGrad i j)) + τp i := by
    have hsplit : ∑ j, p j * (Real.log (pGrad i j) + 1) =
        (∑ j, p j * Real.log (pGrad i j)) + 1 := by
      simp_rw [mul_add, mul_one, Finset.sum_add_distrib, hsum_one]
    rw [hsplit, mul_add, mul_one, ← hcoupl_p]; ring
  rw [otPMirrorObj_def, hlin, hkl, hent]
  have hrhs : invEtaP i * (∑ j, p j * Real.log (p j) - ∑ j, p j *
        (Real.log (pBase i j) - η * Real.log (pGrad i j) -
          ηPR * ((1 / 2 : ℝ) * W i j + (μGrad j true - μGrad j false)))) + τp i =
      (invEtaP i * ∑ j, p j * (ηPR * ((1 / 2 : ℝ) * W i j + (μGrad j true - μGrad j false)))) +
        (invEtaP i * (η * ∑ j, p j * Real.log (pGrad i j)) + τp i) +
        (invEtaP i * (∑ j, p j * Real.log (p j) - ∑ j, p j * Real.log (pBase i j))) := by
    have hsep : ∑ j, p j * (Real.log (pBase i j) - η * Real.log (pGrad i j) -
          ηPR * ((1 / 2 : ℝ) * W i j + (μGrad j true - μGrad j false))) =
        (∑ j, p j * Real.log (pBase i j)) - η * (∑ j, p j * Real.log (pGrad i j)) -
          ∑ j, p j * (ηPR * ((1 / 2 : ℝ) * W i j + (μGrad j true - μGrad j false))) := by
      have hterm : ∀ j, p j * (Real.log (pBase i j) - η * Real.log (pGrad i j) -
            ηPR * ((1 / 2 : ℝ) * W i j + (μGrad j true - μGrad j false))) =
          p j * Real.log (pBase i j) - η * (p j * Real.log (pGrad i j)) -
            p j * (ηPR * ((1 / 2 : ℝ) * W i j + (μGrad j true - μGrad j false))) := fun j ↦ by ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsep]; ring
  exact hrhs.symm

private lemma otPUpdateStep_eq_softmax_of_pos [Fintype κ] (W : Matrix ι κ ℝ)
    (η ηPR : ℝ) {pBase : ι → κ → ℝ} (μGrad : κ → Bool → ℝ) {i : ι} (hpB : ∀ j, 0 < pBase i j) :
    otPUpdateStep W η ηPR pBase μGrad i = Finset.univ.softmax (fun j : κ ↦
      (1 - η) * Real.log (pBase i j) -
        ηPR * ((1 / 2 : ℝ) * W i j + (μGrad j true - μGrad j false))) := by
  rw [otPUpdateStep_def, ← normalizeProb_exp_eq_softmax]
  congr 1; ext j
  rw [Real.rpow_def_of_pos (hpB j), ← Real.exp_add]
  congr 1; ring

/-- **Repaired variational characterization of `otPUpdateStep` for arbitrary `pGrad`**: evaluating
the entropy gradient at `pBase` (i.e. `otPMirrorObj W r τp invEtaP pBase pBase μGrad i`), `p'`
minimizes the mirror-descent objective on `Δ_κ` iff `p' = otPUpdateStep W η ηPR pBase μGrad i`. -/
theorem isMinOn_otPMirrorObj_repaired [Fintype κ] {W : Matrix ι κ ℝ} {r τp invEtaP : ι → ℝ}
    {η ηPR : ℝ} {pBase : ι → κ → ℝ} {μGrad : κ → Bool → ℝ} {i : ι}
    (hinv_pos : 0 < invEtaP i) (hcoupl_p : η * invEtaP i = τp i)
    (hcoupl_PR : invEtaP i * ηPR = r i) (hpB : ∀ j, 0 < pBase i j)
    {p' : κ → ℝ} (hp' : ProbabilityTheory.IsProbDist p') :
    IsMinOn (otPMirrorObj W r τp invEtaP pBase pBase μGrad i)
        {p : κ → ℝ | ProbabilityTheory.IsProbDist p} p' ↔
      p' = otPUpdateStep W η ηPR pBase μGrad i := by
  have _ : Nonempty κ := hp'.nonempty
  let f : κ → ℝ := fun j ↦ (1 - η) * Real.log (pBase i j) -
    ηPR * ((1 / 2 : ℝ) * W i j + (μGrad j true - μGrad j false))
  have hf : ∀ j, Real.log (pBase i j) - η * Real.log (pBase i j) -
      ηPR * ((1 / 2 : ℝ) * W i j + (μGrad j true - μGrad j false)) = f j := fun j ↦ by
    dsimp only [f]; ring
  rw [otPUpdateStep_eq_softmax_of_pos W η ηPR μGrad hpB, ← isMaxOn_gibbs_iff_eq_softmax hp']
  constructor
  · intro h q hq
    have hle : otPMirrorObj W r τp invEtaP pBase pBase μGrad i p' ≤
        otPMirrorObj W r τp invEtaP pBase pBase μGrad i q := h hq
    rw [otPMirrorObj_eq_neg_gibbs hcoupl_p hcoupl_PR hpB hp',
      otPMirrorObj_eq_neg_gibbs hcoupl_p hcoupl_PR hpB hq] at hle
    have hsub : invEtaP i * ((∑ j, q j * f j - ∑ j, q j * Real.log (q j)) -
        (∑ j, p' j * f j - ∑ j, p' j * Real.log (p' j))) ≤ 0 := by
      simp only [f, hf] at hle ⊢; linarith
    have hnonpos := nonpos_of_mul_nonpos_right hsub hinv_pos
    linarith
  · intro h q hq
    change otPMirrorObj W r τp invEtaP pBase pBase μGrad i p' ≤
      otPMirrorObj W r τp invEtaP pBase pBase μGrad i q
    rw [otPMirrorObj_eq_neg_gibbs hcoupl_p hcoupl_PR hpB hp',
      otPMirrorObj_eq_neg_gibbs hcoupl_p hcoupl_PR hpB hq]
    have hgibbs := h q hq
    have hneg : ∑ j, p' j * Real.log (p' j) - ∑ j, p' j *
          (Real.log (pBase i j) - η * Real.log (pBase i j) -
            ηPR * ((1 / 2 : ℝ) * W i j + (μGrad j true - μGrad j false))) ≤
        ∑ j, q j * Real.log (q j) - ∑ j, q j *
          (Real.log (pBase i j) - η * Real.log (pBase i j) -
            ηPR * ((1 / 2 : ℝ) * W i j + (μGrad j true - μGrad j false))) := by
      simp only [f, hf] at hgibbs ⊢; linarith
    exact add_le_add (mul_le_mul_of_nonneg_left hneg hinv_pos.le) le_rfl

/-- **Exact `pGrad = pBase` variational equivalence**: when `pGrad = pBase`, `otPUpdateStep` is
the unique minimizer of `otPMirrorObj` on `Δ_κ`. -/
theorem isMinOn_otPMirrorObj_iff_of_eq [Fintype κ] {W : Matrix ι κ ℝ} {r τp invEtaP : ι → ℝ}
    {η ηPR : ℝ} {pBase pGrad : ι → κ → ℝ} {μGrad : κ → Bool → ℝ} {i : ι}
    (hGrad : pGrad = pBase) (hinv_pos : 0 < invEtaP i) (hcoupl_p : η * invEtaP i = τp i)
    (hcoupl_PR : invEtaP i * ηPR = r i) (hpB : ∀ j, 0 < pBase i j)
    {p' : κ → ℝ} (hp' : ProbabilityTheory.IsProbDist p') :
    IsMinOn (otPMirrorObj W r τp invEtaP pBase pGrad μGrad i)
        {p : κ → ℝ | ProbabilityTheory.IsProbDist p} p' ↔
      p' = otPUpdateStep W η ηPR pBase μGrad i := by
  subst hGrad; exact isMinOn_otPMirrorObj_repaired hinv_pos hcoupl_p hcoupl_PR hpB hp'

end VariationalMirrorDescent

/-- Uniform initial primal distribution `otPInit i j = (Fintype.card κ : ℝ)⁻¹`. -/
noncomputable def otPInit [Fintype κ] : ι → κ → ℝ := fun _ _ ↦ (Fintype.card κ : ℝ)⁻¹
theorem otPInit_def [Fintype κ] :
    (otPInit : ι → κ → ℝ) = fun _ _ ↦ (Fintype.card κ : ℝ)⁻¹ := rfl
@[simp, grind =] theorem otPInit_apply [Fintype κ] (i : ι) (j : κ) :
    otPInit i j = (Fintype.card κ : ℝ)⁻¹ := rfl
/-- Strict positivity of `otPInit i j`. -/
theorem otPInit_pos [Fintype κ] (i : ι) (j : κ) : 0 < otPInit i j :=
  inv_pos.mpr (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨j⟩))
/-- Each row `otPInit i` lies in the probability simplex when `[Nonempty κ]`. -/
theorem isProbDist_otPInit [Fintype κ] [Nonempty κ] (i : ι) :
    ProbabilityTheory.IsProbDist (otPInit i : κ → ℝ) := GameTheory.isProbDist_uniform

/-- Uniform initial dual distribution `otMuInit j s = (2 : ℝ)⁻¹`. -/
noncomputable def otMuInit : κ → Bool → ℝ := fun _ _ ↦ (2 : ℝ)⁻¹
theorem otMuInit_def : (otMuInit : κ → Bool → ℝ) = fun _ _ ↦ (2 : ℝ)⁻¹ := rfl
@[simp, grind =] theorem otMuInit_apply (j : κ) (s : Bool) : otMuInit j s = (2 : ℝ)⁻¹ := rfl
/-- Strict positivity of `otMuInit j s`. -/
theorem otMuInit_pos (j : κ) (s : Bool) : 0 < otMuInit j s := by norm_num
/-- Each `otMuInit j` lies in the 2-simplex on `Bool`. -/
theorem isProbDist_otMuInit (j : κ) : ProbabilityTheory.IsProbDist (otMuInit j) :=
  GameTheory.isProbDist_uniform (A := Bool)

section Trajectory

variable [Fintype ι] [Fintype κ] (W : Matrix ι κ ℝ) (r : ι → ℝ) (c : κ → ℝ)
  (B η : ℝ) (ημ : κ → ℝ) (ηPR : ℝ)

/-- Recursive extragradient state trajectory
`otState W r c B η ημ ηPR t = (p^t, μ^t, μ^{t, adjust})`. -/
noncomputable def otState : ℕ → (ι → κ → ℝ) × (κ → Bool → ℝ) × (κ → Bool → ℝ)
  | 0 => (otPInit, otMuInit, otMuInit)
  | t + 1 =>
    let p := (otState t).1
    let μAdj := (otState t).2.2
    let μMid := otMuUpdateStep r c η ημ μAdj p
    let pMid := otPUpdateStep W η ηPR p μAdj
    let μNext := otMuUpdateStep r c η ημ μAdj pMid
    let pNext := otPUpdateStep W η ηPR p μMid
    (pNext, μNext, fun j ↦ adjustVec B (μNext j))

/-- Main primal iterate $p^t$. -/
noncomputable def otP (t : ℕ) : ι → κ → ℝ := (otState W r c B η ημ ηPR t).1

/-- Main dual iterate $\mu^t$. -/
noncomputable def otMu (t : ℕ) : κ → Bool → ℝ := (otState W r c B η ημ ηPR t).2.1

/-- Adjusted dual iterate $\mu^{t, \mathrm{adjust}}$. -/
noncomputable def otMuAdj (t : ℕ) : κ → Bool → ℝ := (otState W r c B η ημ ηPR t).2.2

/-- Primal midpoint iterate $\overline{p}^t$, equal to `otPInit` at `0`. -/
noncomputable def otPMid : ℕ → ι → κ → ℝ
  | 0 => otPInit
  | t + 1 => otPUpdateStep W η ηPR (otP W r c B η ημ ηPR t) (otMuAdj W r c B η ημ ηPR t)

/-- Dual midpoint iterate $\overline{\mu}^t$, equal to `otMuInit` at `0`. -/
noncomputable def otMuMid : ℕ → κ → Bool → ℝ
  | 0 => otMuInit
  | t + 1 => otMuUpdateStep r c η ημ (otMuAdj W r c B η ημ ηPR t) (otP W r c B η ημ ηPR t)

/-- Row-scaled approximate plan $\widehat{P}^t = \mathrm{rowScaledMatrix}\, r\, p^t$. -/
noncomputable def otPHat (t : ℕ) : Matrix ι κ ℝ := rowScaledMatrix r (otP W r c B η ημ ηPR t)

theorem otState_def (t : ℕ) : otState W r c B η ημ ηPR t = match t with
    | 0 => (otPInit, otMuInit, otMuInit)
    | s + 1 =>
      let p := (otState W r c B η ημ ηPR s).1
      let μAdj := (otState W r c B η ημ ηPR s).2.2
      (otPUpdateStep W η ηPR p (otMuUpdateStep r c η ημ μAdj p),
        otMuUpdateStep r c η ημ μAdj (otPUpdateStep W η ηPR p μAdj),
        fun j ↦ adjustVec B (otMuUpdateStep r c η ημ μAdj (otPUpdateStep W η ηPR p μAdj) j)) := by
  cases t <;> rfl

/-- Initial state evaluation `otState ... 0 = (otPInit, otMuInit, otMuInit)`. -/
theorem otState_zero : otState W r c B η ημ ηPR 0 = (otPInit, otMuInit, otMuInit) := rfl
/-- Successor expansion of `otState` in terms of `otP`, `otMu`, and `otMuAdj`. -/
theorem otState_succ (t : ℕ) : otState W r c B η ημ ηPR (t + 1) =
    (otP W r c B η ημ ηPR (t + 1), otMu W r c B η ημ ηPR (t + 1),
      otMuAdj W r c B η ημ ηPR (t + 1)) := rfl

theorem otP_def (t : ℕ) : otP W r c B η ημ ηPR t = (otState W r c B η ημ ηPR t).1 := rfl
theorem otMu_def (t : ℕ) : otMu W r c B η ημ ηPR t = (otState W r c B η ημ ηPR t).2.1 := rfl
theorem otMuAdj_def (t : ℕ) : otMuAdj W r c B η ημ ηPR t = (otState W r c B η ημ ηPR t).2.2 := rfl
theorem otPMid_def (t : ℕ) : otPMid W r c B η ημ ηPR t = match t with
    | 0 => otPInit
    | s + 1 => otPUpdateStep W η ηPR (otP W r c B η ημ ηPR s) (otMuAdj W r c B η ημ ηPR s) := by
  cases t <;> rfl
theorem otMuMid_def (t : ℕ) : otMuMid W r c B η ημ ηPR t = match t with
    | 0 => otMuInit
    | s + 1 => otMuUpdateStep r c η ημ (otMuAdj W r c B η ημ ηPR s) (otP W r c B η ημ ηPR s) := by
  cases t <;> rfl
theorem otPHat_def (t : ℕ) :
    otPHat W r c B η ημ ηPR t = rowScaledMatrix r (otP W r c B η ημ ηPR t) := rfl
@[simp, grind =] theorem otPHat_apply (t : ℕ) (i : ι) (j : κ) :
    otPHat W r c B η ημ ηPR t i j = r i * otP W r c B η ημ ηPR t i j := rfl
/-- Initial scaled plan `otPHat ... 0 = rowScaledMatrix r otPInit`. -/
theorem otPHat_zero : otPHat W r c B η ημ ηPR 0 = rowScaledMatrix r otPInit := rfl
/-- Successor expansion `otPHat ... (t + 1) = rowScaledMatrix r (otP ... (t + 1))`. -/
theorem otPHat_succ (t : ℕ) :
    otPHat W r c B η ημ ηPR (t + 1) = rowScaledMatrix r (otP W r c B η ημ ηPR (t + 1)) := rfl

@[simp, grind =] theorem otP_zero : otP W r c B η ημ ηPR 0 = otPInit := rfl
@[simp, grind =] theorem otP_succ (t : ℕ) : otP W r c B η ημ ηPR (t + 1) =
    otPUpdateStep W η ηPR (otP W r c B η ημ ηPR t) (otMuMid W r c B η ημ ηPR (t + 1)) := rfl
@[simp, grind =] theorem otMu_zero : otMu W r c B η ημ ηPR 0 = otMuInit := rfl
@[simp, grind =] theorem otMu_succ (t : ℕ) : otMu W r c B η ημ ηPR (t + 1) =
    otMuUpdateStep r c η ημ (otMuAdj W r c B η ημ ηPR t) (otPMid W r c B η ημ ηPR (t + 1)) := rfl
@[simp, grind =] theorem otMuAdj_zero : otMuAdj W r c B η ημ ηPR 0 = otMuInit := rfl
@[simp, grind =] theorem otMuAdj_succ (t : ℕ) : otMuAdj W r c B η ημ ηPR (t + 1) =
    fun j ↦ adjustVec B (otMu W r c B η ημ ηPR (t + 1) j) := rfl
@[simp, grind =] theorem otPMid_zero : otPMid W r c B η ημ ηPR 0 = otPInit := rfl
@[simp, grind =] theorem otPMid_succ (t : ℕ) : otPMid W r c B η ημ ηPR (t + 1) =
    otPUpdateStep W η ηPR (otP W r c B η ημ ηPR t) (otMuAdj W r c B η ημ ηPR t) := rfl
@[simp, grind =] theorem otMuMid_zero : otMuMid W r c B η ημ ηPR 0 = otMuInit := rfl
@[simp, grind =] theorem otMuMid_succ (t : ℕ) : otMuMid W r c B η ημ ηPR (t + 1) =
    otMuUpdateStep r c η ημ (otMuAdj W r c B η ημ ηPR t) (otP W r c B η ημ ηPR t) := rfl

/-- Strict positivity of `otP ... t i j` for all `t : ℕ`. -/
theorem otP_pos : ∀ (t : ℕ) (i : ι) (j : κ), 0 < otP W r c B η ημ ηPR t i j
  | 0, i, j => otPInit_pos i j
  | t + 1, i, j => otPUpdateStep_pos W η ηPR _ (otP_pos t i) j
/-- Each row `otP ... t i` lies in the probability simplex for all `t : ℕ` under `[Nonempty κ]`. -/
theorem isProbDist_otP [Nonempty κ] :
    ∀ (t : ℕ) (i : ι), ProbabilityTheory.IsProbDist (otP W r c B η ημ ηPR t i)
  | 0, i => isProbDist_otPInit i
  | t + 1, i => isProbDist_otPUpdateStep W η ηPR _ (otP_pos W r c B η ημ ηPR t i)
/-- Strict positivity of `otMuAdj ... t j s` for all `t : ℕ`. -/
theorem otMuAdj_pos : ∀ (t : ℕ) (j : κ) (s : Bool), 0 < otMuAdj W r c B η ημ ηPR t j s
  | 0, j, s => otMuInit_pos j s
  | t + 1, j, s =>
    adjustVec_pos B ⟨true, otMuUpdateStep_pos r c η ημ _ (otMuAdj_pos t j) true⟩ s
/-- Strict positivity of `otMu ... t j s` for all `t : ℕ`. -/
theorem otMu_pos : ∀ (t : ℕ) (j : κ) (s : Bool), 0 < otMu W r c B η ημ ηPR t j s
  | 0, j, s => otMuInit_pos j s
  | t + 1, j, s => otMuUpdateStep_pos r c η ημ _ (otMuAdj_pos W r c B η ημ ηPR t j) s
/-- Each `otMu ... t j` lies in the 2-simplex for all `t : ℕ`. -/
theorem isProbDist_otMu :
    ∀ (t : ℕ) (j : κ), ProbabilityTheory.IsProbDist (otMu W r c B η ημ ηPR t j)
  | 0, j => isProbDist_otMuInit j
  | t + 1, j => isProbDist_otMuUpdateStep r c η ημ _ (otMuAdj_pos W r c B η ημ ηPR t j)
/-- Each `otMuAdj ... t j` lies in the 2-simplex for all `t : ℕ`. -/
theorem isProbDist_otMuAdj :
    ∀ (t : ℕ) (j : κ), ProbabilityTheory.IsProbDist (otMuAdj W r c B η ημ ηPR t j)
  | 0, j => isProbDist_otMuInit j
  | t + 1, j => isProbDist_adjustVec B ⟨true, otMu_pos W r c B η ημ ηPR (t + 1) j true⟩
/-- Strict positivity of `otPMid ... t i j` for all `t : ℕ`. -/
theorem otPMid_pos : ∀ (t : ℕ) (i : ι) (j : κ), 0 < otPMid W r c B η ημ ηPR t i j
  | 0, i, j => otPInit_pos i j
  | t + 1, i, j => otPUpdateStep_pos W η ηPR _ (otP_pos W r c B η ημ ηPR t i) j
/-- Each row `otPMid ... t i` lies in the simplex for all `t : ℕ` under `[Nonempty κ]`. -/
theorem isProbDist_otPMid [Nonempty κ] :
    ∀ (t : ℕ) (i : ι), ProbabilityTheory.IsProbDist (otPMid W r c B η ημ ηPR t i)
  | 0, i => isProbDist_otPInit i
  | t + 1, i => isProbDist_otPUpdateStep W η ηPR _ (otP_pos W r c B η ημ ηPR t i)
/-- Strict positivity of `otMuMid ... t j s` for all `t : ℕ`. -/
theorem otMuMid_pos : ∀ (t : ℕ) (j : κ) (s : Bool), 0 < otMuMid W r c B η ημ ηPR t j s
  | 0, j, s => otMuInit_pos j s
  | t + 1, j, s => otMuUpdateStep_pos r c η ημ _ (otMuAdj_pos W r c B η ημ ηPR t j) s
/-- Each `otMuMid ... t j` lies in the 2-simplex for all `t : ℕ`. -/
theorem isProbDist_otMuMid :
    ∀ (t : ℕ) (j : κ), ProbabilityTheory.IsProbDist (otMuMid W r c B η ημ ηPR t j)
  | 0, j => isProbDist_otMuInit j
  | t + 1, j => isProbDist_otMuUpdateStep r c η ημ _ (otMuAdj_pos W r c B η ημ ηPR t j)
/-- Entrywise nonnegativity of `otPHat ... t` for nonnegative row marginals `r`. -/
theorem otPHat_nonneg (hr : ∀ i, 0 ≤ r i) (t : ℕ) (i : ι) (j : κ) :
    0 ≤ otPHat W r c B η ημ ηPR t i j :=
  rowScaledMatrix_nonneg hr (fun i' j' ↦ (otP_pos W r c B η ημ ηPR t i' j').le) i j
/-- Row sum invariant `∑ j, otPHat ... t i j = r i` for all `t : ℕ` under `[Nonempty κ]`. -/
theorem sum_otPHat_row [Nonempty κ] (t : ℕ) (i : ι) :
    ∑ j, otPHat W r c B η ημ ηPR t i j = r i :=
  sum_rowScaledMatrix_row (fun i' ↦ (isProbDist_otP W r c B η ημ ηPR t i').sum_eq_one) i
/-- All-step coordinate ratio bounds for adjusted dual iterates
(`Real.exp (-B) ≤ otMuAdj ... true / otMuAdj ... false ≤ Real.exp B`) when `0 ≤ B`. -/
theorem otMuAdj_bool_div_bounds (hB : 0 ≤ B) : ∀ (t : ℕ) (j : κ),
    Real.exp (-B) ≤ otMuAdj W r c B η ημ ηPR t j true / otMuAdj W r c B η ημ ηPR t j false ∧
      otMuAdj W r c B η ημ ηPR t j true / otMuAdj W r c B η ημ ηPR t j false ≤ Real.exp B
  | 0, j => by
    have hdiv : otMuAdj W r c B η ημ ηPR 0 j true / otMuAdj W r c B η ημ ηPR 0 j false = 1 := by
      simp
    rw [hdiv]; exact ⟨Real.exp_le_one_iff.mpr (neg_nonpos.mpr hB), Real.one_le_exp hB⟩
  | t + 1, j => by
    rw [otMuAdj_succ]
    have hq : ∃ b, 0 < otMu W r c B η ημ ηPR (t + 1) j b :=
      ⟨true, otMu_pos W r c B η ημ ηPR (t + 1) j true⟩
    exact ⟨exp_neg_le_adjustVec_bool_div hB hq, adjustVec_bool_div_le_exp hB hq⟩

end Trajectory

end ExtragradientUpdates

/-! ### 4. Nontrivial `Fin 2` and `Bool` witnesses -/

section Witnesses

/-- Active nontrivial one-step `otState` witness on `Fin 2` with constants
`C₁ = 124, C₂ = 0.024, C₃ = 1` and boundary marginal `r 1 = 0`. -/
theorem exists_nontrivial_otState_step_fin_two :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nontrivial ι)
      (W : Matrix ι ι ℝ) (r c : ι → ℝ) (C₁ C₂ C₃ ε : ℝ),
      let B := otParamB C₁ (Fintype.card ι) ε
      let η := otParamEta C₁ C₂ (Fintype.card ι) ε
      let ημ := otParamEtaMu C₁ C₂ C₃ (Fintype.card ι) ε c
      let ηPR := otParamEtaPR C₁ C₂ (Fintype.card ι) ε
      ProbabilityTheory.IsProbDist r ∧ ProbabilityTheory.IsProbDist c ∧ (∃ i, r i = 0) ∧
      0 < B ∧ 0 < η ∧ η ≤ 1 ∧
      (∑ j, otParamTauMu C₁ C₂ C₃ (Fintype.card ι) ε c j * Real.log 2 +
        ∑ i, otParamTauP C₂ (Fintype.card ι) ε r i * Real.log (Fintype.card ι) ≤ ε / 4) ∧
      (∀ i j, 0 < otP W r c B η ημ ηPR 1 i j) ∧
      (∀ i, ProbabilityTheory.IsProbDist (otP W r c B η ημ ηPR 1 i)) ∧
      (∀ i, ∑ j, otPHat W r c B η ημ ηPR 1 i j = r i) ∧
      (∀ j, Real.exp (-B) ≤ otMuAdj W r c B η ημ ηPR 1 j true / otMuAdj W r c B η ημ ηPR 1 j false ∧
        otMuAdj W r c B η ημ ηPR 1 j true / otMuAdj W r c B η ημ ηPR 1 j false ≤ Real.exp B) := by
  let W : Matrix (Fin 2) (Fin 2) ℝ := 1; let r : Fin 2 → ℝ := Pi.single 0 1
  let c : Fin 2 → ℝ := fun _ ↦ (2 : ℝ)⁻¹
  let C₁ : ℝ := 124; let C₂ : ℝ := 3 / 125; let C₃ : ℝ := 1; let ε : ℝ := 1 / 2
  have hr : ProbabilityTheory.IsProbDist r := ProbabilityTheory.isProbDist_pi_single 0
  have hc : ProbabilityTheory.IsProbDist c := GameTheory.isProbDist_uniform (A := Fin 2)
  have hB : 0 < otParamB C₁ 2 ε :=
    otParamB_pos (by norm_num [C₁]) (by norm_num [ε]) (by norm_num [ε])
  have hη_pos : 0 < otParamEta C₁ C₂ 2 ε :=
    otParamEta_pos (by norm_num [C₁]) (by norm_num [C₂]) le_rfl (by norm_num [ε]) (by norm_num [ε])
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := half_lt_log_two
  have hlog4 : (1 : ℝ) < Real.log ((2 : ℝ) / ε) := by
    rw [show (2 : ℝ) / ε = 2 * 2 by norm_num [ε], Real.log_mul (by norm_num) (by norm_num)]
    linarith
  have hsqrtB : (1 : ℝ) < Real.sqrt (otParamB C₁ 2 ε) := by
    rw [← Real.sqrt_one]; refine Real.sqrt_lt_sqrt (by norm_num) ?_
    rw [otParamB_def]; norm_num [C₁]; linarith
  have hη_le : otParamEta C₁ C₂ 2 ε ≤ 1 := by
    rw [otParamEta_def]; norm_num
    rw [div_le_one (mul_pos ((by norm_num : (0 : ℝ) < 1).trans hsqrtB)
      ((by norm_num : (0 : ℝ) < 1 / 2).trans hlog2))]
    nlinarith [show C₂ ^ 2 * ε ≤ 1 / 2 by norm_num [C₂, ε]]
  have hsum_le : ∑ j, otParamTauMu C₁ C₂ C₃ 2 ε c j * Real.log 2 +
      ∑ i, otParamTauP C₂ 2 ε r i * Real.log 2 ≤ ε / 4 :=
    sum_otParamTau_le (by simp) le_rfl (by norm_num [ε]) (by norm_num [ε]) (by norm_num [C₁])
      (by norm_num [C₂]) le_rfl hc.sum_eq_one hr.sum_eq_one (by norm_num [C₁, C₂])
  refine ⟨Fin 2, inferInstance, inferInstance, W, r, c, C₁, C₂, C₃, ε, hr, hc,
    ⟨1, by simp [r]⟩, by simpa using hB, by simpa using hη_pos, by simpa using hη_le,
    by simpa using hsum_le, fun i j ↦ otP_pos W r c _ _ _ _ 1 i j,
    fun i ↦ isProbDist_otP W r c _ _ _ _ 1 i, fun i ↦ sum_otPHat_row W r c _ _ _ _ 1 i,
    fun j ↦ otMuAdj_bool_div_bounds W r c _ _ _ _ hB.le 1 j⟩

/-- Non-vacuity and erratum-boundary witness on `Bool`: for `q = fun b ↦ if b then 1 else 0`
(`q false = 0`), `adjustVec 1 q` is strictly positive, satisfies `div_adjustVec_le`, and has ratio
`Real.exp 1` (whereas unguarded `min (q true / q false) (Real.exp 1) = 0 ≠ Real.exp 1`). -/
theorem exists_adjustVec_pos_and_div_le_boundary_bool :
    ∃ q : Bool → ℝ, ProbabilityTheory.IsProbDist q ∧ q false = 0 ∧
      (∀ b, 0 < adjustVec 1 q b) ∧ ProbabilityTheory.IsProbDist (adjustVec 1 q) ∧
      (∀ b, q b / adjustVec 1 q b ≤ 1 + 2 * Real.exp (-1)) ∧
      adjustVec 1 q true / adjustVec 1 q false = Real.exp 1 ∧
      min (q true / q false) (Real.exp 1) ≠ adjustVec 1 q true / adjustVec 1 q false := by
  let q : Bool → ℝ := fun b ↦ if b then 1 else 0
  have hq : ProbabilityTheory.IsProbDist q :=
    ProbabilityTheory.isProbDist_iff.mpr ⟨fun b ↦ by cases b <;> norm_num [q], by simp [q]⟩
  have hratio : adjustVec 1 q true / adjustVec 1 q false = Real.exp 1 := by
    have hsup : Finset.univ.sup' Finset.univ_nonempty q = 1 := (sup'_bool q).trans (by simp [q])
    rw [adjustVec_bool_div_eq ⟨true, by simp [q]⟩, hsup, mul_one]
    have hexp_le : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    simp only [q, ↓reduceIte, Bool.false_eq_true]
    rw [max_eq_left hexp_le, max_eq_right (Real.exp_pos (-1)).le, Real.exp_neg, div_inv_eq_mul,
      one_mul]
  refine ⟨q, hq, by simp [q], adjustVec_pos 1 hq.exists_pos, isProbDist_adjustVec 1 hq.exists_pos,
    fun b ↦ by simpa [Fintype.card_bool] using div_adjustVec_le 1 hq b, hratio, ?_⟩
  rw [hratio]; have h0 : q true / q false = 0 := by simp [q]
  rw [h0, min_eq_left (Real.exp_pos 1).le]; exact (Real.exp_pos 1).ne

/-- Sharpness of `0 ≤ B` in `exp_neg_le_adjustVec_bool_div` and `adjustVec_bool_div_le_exp`: at
`B = -1 < 0` on the uniform distribution on `Bool`, both inequalities fail. -/
theorem exists_adjustVec_bool_div_not_bounds_of_neg_B :
    ∃ (B : ℝ) (q : Bool → ℝ), B < 0 ∧ ProbabilityTheory.IsProbDist q ∧
      ¬ (Real.exp (-B) ≤ adjustVec B q true / adjustVec B q false) ∧
      ¬ (adjustVec B q true / adjustVec B q false ≤ Real.exp B) := by
  let q : Bool → ℝ := fun _ ↦ (2 : ℝ)⁻¹
  have hq : ProbabilityTheory.IsProbDist q := GameTheory.isProbDist_uniform (A := Bool)
  have hratio : adjustVec (-1) q true / adjustVec (-1) q false = 1 := by
    have hsum : 0 < ∑ b : Bool,
        max (q b) (Real.exp (-(-1)) * Finset.univ.sup' Finset.univ_nonempty q) :=
      Finset.sum_pos (fun b _ ↦ lt_of_lt_of_le (by norm_num [q]) (le_max_left _ _))
        Finset.univ_nonempty
    simp only [adjustVec_apply, normalizeProb_apply]
    rw [div_div_div_cancel_right₀ hsum.ne', div_self]
    exact ne_of_gt (lt_of_lt_of_le (by norm_num [q]) (le_max_left _ _))
  refine ⟨-1, q, by norm_num, hq, ?_, ?_⟩
  · rw [hratio]; norm_num
  · rw [hratio]; exact not_le_of_gt (Real.exp_lt_one_iff.mpr (by norm_num))

/-- Sharpness of `ProbabilityTheory.IsProbDist q` in `div_adjustVec_le`: for `q = fun _ : Fin 2 ↦ 2`
(`∑ i, q i = 4 ≠ 1`) at `B = 2`, `q 0 / adjustVec 2 q 0 = 4 > 1 + 2 * Real.exp (-2)`. -/
theorem exists_div_adjustVec_gt_of_not_isProbDist :
    ∃ q : Fin 2 → ℝ, (∀ i, 0 < q i) ∧ ¬ ProbabilityTheory.IsProbDist q ∧
      1 + (Fintype.card (Fin 2) : ℝ) * Real.exp (-2) < q 0 / adjustVec 2 q 0 := by
  let q : Fin 2 → ℝ := fun _ ↦ 2
  have hnot : ¬ ProbabilityTheory.IsProbDist q := by
    intro hq; have hsum := hq.sum_eq_one; norm_num [q, Fin.sum_univ_two] at hsum
  have hadj : adjustVec 2 q 0 = (2 : ℝ)⁻¹ := by
    have hsup : Finset.univ.sup' Finset.univ_nonempty q = 2 :=
      le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl) (Finset.le_sup' q (Finset.mem_univ 0))
    have hexp : Real.exp (-2) * 2 ≤ 2 :=
      mul_le_of_le_one_left (by norm_num) (Real.exp_le_one_iff.mpr (by norm_num))
    simp only [adjustVec_apply, normalizeProb_apply, hsup, q, max_eq_left hexp, Fin.sum_univ_two]
    norm_num
  refine ⟨q, fun _ ↦ by norm_num [q], hnot, ?_⟩
  rw [hadj]; have hexp : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  norm_num [q]; linarith

/-- **Counterexample for variational mirror descent when `grad ≠ current`**: on `Fin 2 × Fin 2`
with nonnegative all-ones cost `W` (`‖W‖ = 1`), uniform probability marginals `r, c`, uniform
`μBase` and `pBase`, `η = 1/2`, `τ = 1/2`, `ημ = 1`, `ηPR = 1/2`, `invEtaP = 1`, and non-uniform
`μGrad`, `pGrad` `(1/4, 3/4)`, the unique maximizer `μLit` of `otMuMirrorObj` and unique minimizer
`pLit` of `otPMirrorObj` satisfy `μLit ≠ otMuUpdateStep` and `pLit ≠ otPUpdateStep`. -/
theorem exists_otMirror_ne_otUpdateStep_of_grad_ne :
    ∃ (W : Matrix (Fin 2) (Fin 2) ℝ) (r c : Fin 2 → ℝ)
      (η ηPR : ℝ) (ημ τμ : Fin 2 → ℝ) (τp invEtaP : Fin 2 → ℝ)
      (μBase μGrad : Fin 2 → Bool → ℝ) (pBase pGrad : Fin 2 → Fin 2 → ℝ)
      (μLit : Bool → ℝ) (pLit : Fin 2 → ℝ),
      (∀ i j, 0 ≤ W i j) ∧ ‖W‖ = 1 ∧
      ProbabilityTheory.IsProbDist r ∧ ProbabilityTheory.IsProbDist c ∧
      0 < η ∧ η ≤ 1 ∧ (∀ j, 0 < ημ j ∧ τμ j * ημ j = η) ∧
      (0 < invEtaP 0 ∧ η * invEtaP 0 = τp 0 ∧ invEtaP 0 * ηPR = r 0) ∧
      (∀ s, 0 < μBase 0 s) ∧ (∀ s, 0 < μGrad 0 s) ∧
      (∀ k, 0 < pBase 0 k) ∧ (∀ k, 0 < pGrad 0 k) ∧
      ProbabilityTheory.IsProbDist μLit ∧ ProbabilityTheory.IsProbDist pLit ∧
      IsMaxOn (otMuMirrorObj r c ημ τμ μBase μGrad pGrad 0)
        {μ : Bool → ℝ | ProbabilityTheory.IsProbDist μ} μLit ∧
      IsMinOn (otPMirrorObj W r τp invEtaP pBase pGrad μGrad 0)
        {p : Fin 2 → ℝ | ProbabilityTheory.IsProbDist p} pLit ∧
      μLit ≠ otMuUpdateStep r c η ημ μBase pGrad 0 ∧
      pLit ≠ otPUpdateStep W η ηPR pBase μGrad 0 := by
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let r : Fin 2 → ℝ := fun _ ↦ (2 : ℝ)⁻¹
  let c : Fin 2 → ℝ := fun _ ↦ (2 : ℝ)⁻¹
  let η : ℝ := 1 / 2
  let ηPR : ℝ := 1 / 2
  let ημ : Fin 2 → ℝ := fun _ ↦ 1
  let τμ : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let τp : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let invEtaP : Fin 2 → ℝ := fun _ ↦ 1
  let μBase : Fin 2 → Bool → ℝ := fun _ _ ↦ (2 : ℝ)⁻¹
  let μGrad : Fin 2 → Bool → ℝ := fun _ b ↦ if b then 1 / 4 else 3 / 4
  let pBase : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ (2 : ℝ)⁻¹
  let pGrad : Fin 2 → Fin 2 → ℝ := fun _ k ↦ if k = 0 then 1 / 4 else 3 / 4
  let μLit : Bool → ℝ := Finset.univ.softmax (fun s : Bool ↦
    Real.log (μBase 0 s) - η * Real.log (μGrad 0 s) +
      ημ 0 * (if s then (1 : ℝ) else -1) * ((∑ i, r i * pGrad i 0) - c 0))
  let pLit : Fin 2 → ℝ := Finset.univ.softmax (fun j : Fin 2 ↦
    Real.log (pBase 0 j) - η * Real.log (pGrad 0 j) -
      ηPR * ((1 / 2 : ℝ) * W 0 j + (μGrad j true - μGrad j false)))
  have hW_norm : ‖W‖ = 1 := le_antisymm
    ((Matrix.norm_le_iff zero_le_one).mpr fun _ _ ↦ by simp [W])
    (by simpa [W] using Matrix.norm_apply_le_norm W (i := 0) (j := 0))
  have hμB_pos : ∀ s, 0 < μBase 0 s := fun _ ↦ by norm_num [μBase]
  have hμG_pos : ∀ s, 0 < μGrad 0 s := fun s ↦ by cases s <;> norm_num [μGrad]
  have hpB_pos : ∀ k, 0 < pBase 0 k := fun _ ↦ by norm_num [pBase]
  have hpG_pos : ∀ k, 0 < pGrad 0 k := fun k ↦ by fin_cases k <;> norm_num [pGrad]
  have hμLit_dist : ProbabilityTheory.IsProbDist μLit :=
    isSimplexWeightOn_univ_iff_isProbDist_alg.mp
      (Finset.isSimplexWeightOn_softmax Finset.univ_nonempty _)
  have hpLit_dist : ProbabilityTheory.IsProbDist pLit :=
    isSimplexWeightOn_univ_iff_isProbDist_alg.mp
      (Finset.isSimplexWeightOn_softmax Finset.univ_nonempty _)
  have hμ_max : IsMaxOn (otMuMirrorObj r c ημ τμ μBase μGrad pGrad 0)
      {μ : Bool → ℝ | ProbabilityTheory.IsProbDist μ} μLit := by
    intro q hq
    change otMuMirrorObj r c ημ τμ μBase μGrad pGrad 0 q ≤
      otMuMirrorObj r c ημ τμ μBase μGrad pGrad 0 μLit
    rw [otMuMirrorObj_eq_gibbs η (by norm_num [ημ]) (by norm_num [τμ, ημ, η]) hμB_pos hq,
      otMuMirrorObj_eq_gibbs η (by norm_num [ημ]) (by norm_num [τμ, ημ, η]) hμB_pos hμLit_dist]
    have hgibbs := (isMaxOn_gibbs_iff_eq_softmax hμLit_dist (f := fun s : Bool ↦
      Real.log (μBase 0 s) - η * Real.log (μGrad 0 s) +
        ημ 0 * (if s then (1 : ℝ) else -1) * ((∑ i, r i * pGrad i 0) - c 0))).mpr rfl q hq
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left hgibbs (by norm_num [ημ])) _
  have hp_min : IsMinOn (otPMirrorObj W r τp invEtaP pBase pGrad μGrad 0)
      {p : Fin 2 → ℝ | ProbabilityTheory.IsProbDist p} pLit := by
    intro q hq
    change otPMirrorObj W r τp invEtaP pBase pGrad μGrad 0 pLit ≤
      otPMirrorObj W r τp invEtaP pBase pGrad μGrad 0 q
    rw [otPMirrorObj_eq_neg_gibbs (i := 0) (W := W) (r := r) (τp := τp) (invEtaP := invEtaP)
        (η := η) (ηPR := ηPR) (μGrad := μGrad) (by norm_num [η, invEtaP, τp])
        (by norm_num [invEtaP, ηPR, r]) hpB_pos hpLit_dist,
      otPMirrorObj_eq_neg_gibbs (i := 0) (W := W) (r := r) (τp := τp) (invEtaP := invEtaP)
        (η := η) (ηPR := ηPR) (μGrad := μGrad) (by norm_num [η, invEtaP, τp])
        (by norm_num [invEtaP, ηPR, r]) hpB_pos hq]
    have hgibbs := (isMaxOn_gibbs_iff_eq_softmax hpLit_dist (f := fun j : Fin 2 ↦
      Real.log (pBase 0 j) - η * Real.log (pGrad 0 j) -
        ηPR * ((1 / 2 : ℝ) * W 0 j + (μGrad j true - μGrad j false)))).mpr rfl q hq
    have hsub : (∑ j : Fin 2, pLit j * Real.log (pLit j) - ∑ j : Fin 2, pLit j *
          (Real.log (pBase 0 j) - η * Real.log (pGrad 0 j) -
            ηPR * ((1 / 2 : ℝ) * W 0 j + (μGrad j true - μGrad j false)))) ≤
        (∑ j : Fin 2, q j * Real.log (q j) - ∑ j : Fin 2, q j *
          (Real.log (pBase 0 j) - η * Real.log (pGrad 0 j) -
            ηPR * ((1 / 2 : ℝ) * W 0 j + (μGrad j true - μGrad j false)))) := by linarith
    have hmul : invEtaP 0 * (∑ j, pLit j * Real.log (pLit j) - ∑ j, pLit j *
          (Real.log (pBase 0 j) - η * Real.log (pGrad 0 j) -
            ηPR * ((1 / 2 : ℝ) * W 0 j + (μGrad j true - μGrad j false)))) ≤
        invEtaP 0 * (∑ j, q j * Real.log (q j) - ∑ j, q j *
          (Real.log (pBase 0 j) - η * Real.log (pGrad 0 j) -
            ηPR * ((1 / 2 : ℝ) * W 0 j + (μGrad j true - μGrad j false)))) :=
      mul_le_mul_of_nonneg_left hsub (by norm_num [invEtaP])
    exact add_le_add hmul le_rfl
  have hμ_ne : μLit ≠ otMuUpdateStep r c η ημ μBase pGrad 0 := by
    intro heq
    have hq_eq : μLit true / μLit false =
        otMuUpdateStep r c η ημ μBase pGrad 0 true /
          otMuUpdateStep r c η ημ μBase pGrad 0 false := by rw [heq]
    have hlhs : μLit true / μLit false =
        Real.exp ((Real.log (μBase 0 true) - η * Real.log (μGrad 0 true) +
            ημ 0 * 1 * ((∑ i, r i * pGrad i 0) - c 0)) -
          (Real.log (μBase 0 false) - η * Real.log (μGrad 0 false) +
            ημ 0 * (-1) * ((∑ i, r i * pGrad i 0) - c 0))) := by
      simp only [μLit, Finset.softmax_apply, div_div_div_cancel_right₀
        (Finset.sum_pos (fun b _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne',
        ← Real.exp_sub, ite_true, ite_false, Bool.false_eq_true]
    have hrhs : otMuUpdateStep r c η ημ μBase pGrad 0 true /
          otMuUpdateStep r c η ημ μBase pGrad 0 false =
        Real.exp (((1 - η) * Real.log (μBase 0 true) +
            ημ 0 * 1 * ((∑ i, r i * pGrad i 0) - c 0)) -
          ((1 - η) * Real.log (μBase 0 false) +
            ημ 0 * (-1) * ((∑ i, r i * pGrad i 0) - c 0))) := by
      rw [otMuUpdateStep_eq_softmax_of_pos r c η ημ pGrad hμB_pos]
      simp only [Finset.softmax_apply, div_div_div_cancel_right₀
        (Finset.sum_pos (fun b _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne',
        ← Real.exp_sub, ite_true, ite_false, Bool.false_eq_true]
    rw [hlhs, hrhs, Real.exp_eq_exp] at hq_eq
    have hdiff : Real.log (μGrad 0 true) - Real.log (μGrad 0 false) = 0 := by
      simp only [μBase, η] at hq_eq; linarith
    have hlt : Real.log (μGrad 0 true) < Real.log (μGrad 0 false) :=
      Real.log_lt_log (by norm_num [μGrad]) (by norm_num [μGrad])
    linarith
  have hp_ne : pLit ≠ otPUpdateStep W η ηPR pBase μGrad 0 := by
    intro heq
    have hq_eq : pLit 0 / pLit 1 =
        otPUpdateStep W η ηPR pBase μGrad 0 0 / otPUpdateStep W η ηPR pBase μGrad 0 1 := by rw [heq]
    have hlhs : pLit 0 / pLit 1 =
        Real.exp ((Real.log (pBase 0 0) - η * Real.log (pGrad 0 0) -
            ηPR * ((1 / 2 : ℝ) * W 0 0 + (μGrad 0 true - μGrad 0 false))) -
          (Real.log (pBase 0 1) - η * Real.log (pGrad 0 1) -
            ηPR * ((1 / 2 : ℝ) * W 0 1 + (μGrad 1 true - μGrad 1 false)))) := by
      simp only [pLit, Finset.softmax_apply, div_div_div_cancel_right₀
        (Finset.sum_pos (fun k _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne',
        ← Real.exp_sub]
    have hrhs : otPUpdateStep W η ηPR pBase μGrad 0 0 /
          otPUpdateStep W η ηPR pBase μGrad 0 1 =
        Real.exp (((1 - η) * Real.log (pBase 0 0) -
            ηPR * ((1 / 2 : ℝ) * W 0 0 + (μGrad 0 true - μGrad 0 false))) -
          ((1 - η) * Real.log (pBase 0 1) -
            ηPR * ((1 / 2 : ℝ) * W 0 1 + (μGrad 1 true - μGrad 1 false)))) := by
      rw [otPUpdateStep_eq_softmax_of_pos W η ηPR μGrad hpB_pos]
      simp only [Finset.softmax_apply, div_div_div_cancel_right₀
        (Finset.sum_pos (fun k _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne',
        ← Real.exp_sub]
    rw [hlhs, hrhs, Real.exp_eq_exp] at hq_eq
    have hdiff : Real.log (pGrad 0 0) - Real.log (pGrad 0 1) = 0 := by
      simp only [pBase, η, W, Matrix.of_apply] at hq_eq; linarith
    have hlt : Real.log (pGrad 0 0) < Real.log (pGrad 0 1) :=
      Real.log_lt_log (by norm_num [pGrad]) (by norm_num [pGrad])
    linarith
  refine ⟨W, r, c, η, ηPR, ημ, τμ, τp, invEtaP, μBase, μGrad, pBase, pGrad, μLit, pLit,
    fun _ _ ↦ zero_le_one, hW_norm, GameTheory.isProbDist_uniform, GameTheory.isProbDist_uniform,
    by norm_num [η], by norm_num [η], fun _ ↦ ⟨by norm_num [ημ], by norm_num [τμ, ημ, η]⟩,
    ⟨by norm_num [invEtaP], by norm_num [η, invEtaP, τp], by norm_num [invEtaP, ηPR, r]⟩,
    hμB_pos, hμG_pos, hpB_pos, hpG_pos, hμLit_dist, hpLit_dist, hμ_max, hp_min, hμ_ne, hp_ne⟩

end Witnesses

end Papers.arxiv_2301_13006
end
