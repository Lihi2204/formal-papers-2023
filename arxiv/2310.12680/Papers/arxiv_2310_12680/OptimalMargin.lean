module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Puneesh Deora, Rouzbeh Ghaderi, Hossein
   Taheri, Christos Thrampoulidis, "On the Optimization and Generalization of Multi-head
   Attention", arXiv:2310.12680 (v1), https://arxiv.org/abs/2310.12680v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12680.TokenMixtureDefs
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Optimal Single-Head Attention Margin, Scaling Impossibility, and Linear Baseline

Token-norm boundedness under the tokenized-mixture model, relevance-score formulas and noise
bounds for $\mathbf{W}_\star$, repaired softmax saturation and counterexamples, single-head
attention expressivity and margin $\gamma_{\mathrm{attn}}(\varepsilon)$ with a counterexample at
$\Gamma_\varepsilon < 0$, multi-head target scaling impossibility, and the oracle linear baseline
margin $\gamma_{\mathrm{lin}}$ for `arXiv:2310.12680v1`.

## Main declarations

* `tokenRow_norm_le_of_tokenMixture`, `isBoundedTokenPair_of_tokenMixture`,
  `isBoundedTokenPair_sqrt_of_tokenMixture`: Token-norm bound and `IsBoundedTokenPair` deduction.
* `relevanceScore_eq_inner`, `relevanceScore_rel_rel`, `relevanceScore_rel_irrel`,
  `abs_relevanceScore_rel_irrel_le`, `relevanceScore_irrel_rel`, `relevanceScore_irrel_rel_bounds`,
  `relevanceScore_irrel_irrel`, `abs_relevanceScore_irrel_irrel_le`: Relevance-score API.
* `softmax_saturation`, `softmax_saturation_prefix`, `softmax_saturation_false_neg_gamma`,
  `softmax_saturation_false_neg_A`: Repaired softmax saturation and counterexamples.
* `singleHead_optimal_margin`, `singleHead_optimal_margin_of_eps_le`,
  `singleHead_optimal_margin_false_neg_gamma`: Single-head margin and counterexample.
* `norm_sq_concatHeads_optUW`, `scaling_log_le_one_of_general_c`, `scaling_impossibility_general_c`,
  `scaling_impossibility_half`, `scaling_impossibility_multiHead`, `scaling_exponent_impossibility`.
* `linearAttnModel_optU_margin`, `linearAttnModel_optU_margin_noiseless`: Linear baseline margin.

## Source correspondence & errata

* `specific_results.tex` (`L30–62`, `L277–352`), `optimal_model.tex` (`L28–190`), `margin.tex`
  (`L3–22`). Lemma `lem:softmax saturation` omits $A > 0$ and $\Gamma \ge 0$, and Proposition
  `propo:single head good theta` omits $\Gamma_\varepsilon \ge 0$ when $\varepsilon > \zeta^{-1}-1$;
  see `README.md#formalization-notes`.
-/

public section
namespace Papers.arxiv_2310_12680
open scoped BigOperators InnerProductSpace Matrix NNReal

private lemma sum_ofLp_mul_eq_inner {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, u.ofLp i * v.ofLp i = ⟪u, v⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

private lemma inv_mul_sqrt_two_mul_nat {T : ℕ} (hT : 0 < T) (S : ℝ) :
    (S * Real.sqrt (2 * (T : ℝ)))⁻¹ * (T : ℝ) = Real.sqrt T / (Real.sqrt 2 * S) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  calc (S * (Real.sqrt 2 * Real.sqrt T))⁻¹ * (T : ℝ)
      = (S * (Real.sqrt 2 * Real.sqrt T))⁻¹ * (Real.sqrt T * Real.sqrt T) := by
          rw [Real.mul_self_sqrt hT_pos.le]
    _ = (Real.sqrt T / (Real.sqrt 2 * S)) * (Real.sqrt T / Real.sqrt T) := by ring
    _ = _ := by rw [div_self (Real.sqrt_pos.mpr hT_pos).ne', mul_one]

section TokenMixtureBounds
variable {T d M : ℕ} {dict : TokenMixtureDictionary d M} {S : ℝ}
  {relSet : Finset (Fin T)} {ζ Zmu Znu Z : ℝ} {X : Matrix (Fin T) (Fin d) ℝ} {y : ℝ}

/-! ### 1. Structural Properties of `IsTokenMixtureExample` and Bounded-Data Implication -/

/-- Relevant token count is positive whenever $T > 0$. -/
lemma isTokenMixtureExample_card_pos (hT : 0 < T)
    (hex : IsTokenMixtureExample dict relSet ζ Zmu Znu Z X y) : 0 < relSet.card := by
  rcases isTokenMixtureExample_iff.mp hex with ⟨_, hζ0, _, hcard, _⟩
  exact Nat.cast_pos.mp (by rw [hcard]; exact mul_pos hζ0 (Nat.cast_pos.mpr hT))

/-- Relevant token count is strictly less than $T$ whenever $T > 0$. -/
lemma isTokenMixtureExample_card_lt (hT : 0 < T)
    (hex : IsTokenMixtureExample dict relSet ζ Zmu Znu Z X y) : relSet.card < T := by
  rcases isTokenMixtureExample_iff.mp hex with ⟨_, _, hζ1, hcard, _⟩
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  exact Nat.cast_lt.mp (by rw [hcard]; nlinarith)

/-- Irrelevant token count equals $(1 - \zeta) T$. -/
lemma isTokenMixtureExample_card_compl (hT : 0 < T)
    (hex : IsTokenMixtureExample dict relSet ζ Zmu Znu Z X y) :
    ((relSetᶜ).card : ℝ) = (1 - ζ) * (T : ℝ) := by
  rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub (isTokenMixtureExample_card_lt hT hex).le,
    (isTokenMixtureExample_iff.mp hex).2.2.2.1]; ring

/-- Nonempty tokenized-mixture examples entail $M > 0$ and $Z_\mu, Z_\nu, Z \ge 0$. -/
lemma isTokenMixtureExample_nonneg_bounds (hT : 0 < T)
    (hex : IsTokenMixtureExample dict relSet ζ Zmu Znu Z X y) :
    0 < M ∧ 0 ≤ Zmu ∧ 0 ≤ Znu ∧ 0 ≤ Z := by
  have hlt := isTokenMixtureExample_card_lt hT hex
  obtain ⟨t₀, ht₀⟩ : (relSetᶜ).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.compl_eq_empty_iff]
    intro h; rw [h, Finset.card_univ, Fintype.card_fin] at hlt; exact lt_irrefl _ hlt
  obtain ⟨ℓ₀, _, hz₀, _⟩ := ((isTokenMixtureExample_iff.mp hex).2.2.2.2 t₀).2
    (Finset.mem_compl.mp ht₀)
  rcases isBoundedMixtureNoise_iff.mp hz₀ with ⟨hZmu, hZnu, hZ, _⟩
  exact ⟨Fin.pos ℓ₀, hZmu, hZnu, hZ⟩

/-- Every token row satisfies $\|\mathbf{x}_t\|_2 \le \sqrt{S^2 + Z^2 + 2 Z_\nu / M}$. -/
theorem tokenRow_norm_le_of_tokenMixture (hdict : dict.IsOrthogonalEqualEnergy S)
    (hex : IsTokenMixtureExample dict relSet ζ Zmu Znu Z X y) (t : Fin T) :
    ‖tokenRow X t‖ ≤ Real.sqrt (S ^ 2 + Z ^ 2 + 2 * Znu / (M : ℝ)) := by
  obtain ⟨_, _, hZnu, _⟩ := isTokenMixtureExample_nonneg_bounds (Fin.pos t) hex
  rcases TokenMixtureDictionary.isOrthogonalEqualEnergy_iff.mp hdict with ⟨hS, hpos, hneg, hnu, _⟩
  have htok := (isTokenMixtureExample_iff.mp hex).2.2.2.2
  by_cases ht : t ∈ relSet
  · have hnorm : ‖tokenRow X t‖ = S := by rw [(htok t).1 ht]; split_ifs <;> assumption
    have hdiv : 0 ≤ 2 * Znu / (M : ℝ) := div_nonneg (by linarith) (Nat.cast_nonneg M)
    rw [hnorm]
    exact (Real.sqrt_sq hS.le).symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg Z]))
  · obtain ⟨ℓ, z, hz, hxt⟩ := (htok t).2 ht
    rcases isBoundedMixtureNoise_iff.mp hz with ⟨_, _, _, _, _, hznu, hznorm⟩
    have hinner : 2 * ⟪dict.nu ℓ, z⟫_ℝ ≤ 2 * Znu / (M : ℝ) := by
      rw [show 2 * Znu / (M : ℝ) = 2 * (Znu / (M : ℝ)) by ring, real_inner_comm]
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hznu ℓ)) (by norm_num)
    have hznorm2 : ‖z‖ ^ 2 ≤ Z ^ 2 := sq_le_sq' (by linarith [norm_nonneg z]) hznorm
    rw [hxt, ← Real.sqrt_sq (norm_nonneg _)]
    apply Real.sqrt_le_sqrt; rw [norm_add_sq_real, hnu ℓ]; linarith

/-- Tokenized-mixture examples satisfy `IsBoundedTokenPair R X y` for suitable $R \ge 1$. -/
theorem isBoundedTokenPair_of_tokenMixture (hdict : dict.IsOrthogonalEqualEnergy S) {R : ℝ}
    (hex : IsTokenMixtureExample dict relSet ζ Zmu Znu Z X y)
    (hR1 : 1 ≤ R) (hRS : Real.sqrt (S ^ 2 + Z ^ 2 + 2 * Znu / (M : ℝ)) ≤ R) :
    IsBoundedTokenPair R X y := by
  rw [isBoundedTokenPair_iff]
  exact ⟨(isTokenMixtureExample_iff.mp hex).1, hR1,
    fun t ↦ (tokenRow_norm_le_of_tokenMixture hdict hex t).trans hRS⟩

/-- Specialization of `isBoundedTokenPair_of_tokenMixture` to $\sqrt{S^2 + Z^2 + 2 Z_\nu / M}$. -/
theorem isBoundedTokenPair_sqrt_of_tokenMixture (hdict : dict.IsOrthogonalEqualEnergy S)
    (hex : IsTokenMixtureExample dict relSet ζ Zmu Znu Z X y)
    (hR1 : 1 ≤ Real.sqrt (S ^ 2 + Z ^ 2 + 2 * Znu / (M : ℝ))) :
    IsBoundedTokenPair (Real.sqrt (S ^ 2 + Z ^ 2 + 2 * Znu / (M : ℝ))) X y := by
  exact isBoundedTokenPair_of_tokenMixture hdict hex hR1 le_rfl

/-! ### 2. Classification Logits and Relevance-Score Formulas & Bounds for $\mathbf{W}_\star$ -/

private lemma inner_rel_dict (hdict : dict.IsOrthogonalEqualEnergy S)
    (hex : IsTokenMixtureExample dict relSet ζ Zmu Znu Z X y) {t : Fin T} (ht : t ∈ relSet) :
    ⟪tokenRow X t, dict.muPos⟫_ℝ = (if y = 1 then S ^ 2 else 0) ∧
      ⟪tokenRow X t, dict.muNeg⟫_ℝ = (if y = 1 then 0 else S ^ 2) ∧
      (∀ ℓ : Fin M, ⟪tokenRow X t, dict.nu ℓ⟫_ℝ = 0) ∧
      ⟪tokenRow X t, dict.muPos + dict.muNeg⟫_ℝ = S ^ 2 := by
  rcases TokenMixtureDictionary.isOrthogonalEqualEnergy_iff.mp hdict with
    ⟨_, hpos, hneg, _, hpm, hpnu, hnnu, _⟩
  rcases isTokenMixtureExample_iff.mp hex with ⟨hy, _, _, _, htok⟩
  have hmp : ⟪dict.muNeg, dict.muPos⟫_ℝ = 0 := by rw [real_inner_comm]; exact hpm
  rw [(htok t).1 ht]; rcases hy with rfl | rfl
  · simp [hpos, hpm, hpnu, inner_add_right]
  · simp [show (-1 : ℝ) ≠ 1 by norm_num, hneg, hmp, hnnu, inner_add_right]

private lemma inner_irrel_dict (hdict : dict.IsOrthogonalEqualEnergy S) (ℓ : Fin M)
    (z : EuclideanSpace ℝ (Fin d)) :
    ⟪dict.nu ℓ + z, dict.muPos⟫_ℝ = ⟪dict.muPos, z⟫_ℝ ∧
      ⟪dict.nu ℓ + z, dict.muNeg⟫_ℝ = ⟪dict.muNeg, z⟫_ℝ ∧
      (∑ m : Fin M, ⟪dict.nu ℓ + z, dict.nu m⟫_ℝ = S ^ 2 + ∑ m : Fin M, ⟪dict.nu m, z⟫_ℝ) ∧
      ⟪dict.nu ℓ + z, dict.muPos + dict.muNeg⟫_ℝ = ⟪dict.muPos + dict.muNeg, z⟫_ℝ := by
  rcases TokenMixtureDictionary.isOrthogonalEqualEnergy_iff.mp hdict with
    ⟨_, _, _, hnu, _, hpnu, hnnu, hpair⟩
  have hp : ⟪dict.nu ℓ, dict.muPos⟫_ℝ = 0 := by rw [real_inner_comm]; exact hpnu ℓ
  have hn : ⟪dict.nu ℓ, dict.muNeg⟫_ℝ = 0 := by rw [real_inner_comm]; exact hnnu ℓ
  have hsum : ∑ m : Fin M, ⟪dict.nu ℓ, dict.nu m⟫_ℝ = S ^ 2 := by
    rw [Finset.sum_eq_single ℓ (fun _ _ hne ↦ hpair hne.symm)
      (fun hmem ↦ absurd (Finset.mem_univ ℓ) hmem), real_inner_self_eq_norm_sq, hnu ℓ]
  refine ⟨by rw [inner_add_left, hp, zero_add, real_inner_comm],
    by rw [inner_add_left, hn, zero_add, real_inner_comm],
    by simp_rw [inner_add_left, Finset.sum_add_distrib, hsum, real_inner_comm],
    by rw [inner_add_left, inner_add_right, hp, hn, add_zero, zero_add, real_inner_comm]⟩

/-- Oracle classifier inner product on $t \in \mathcal{R}$ equals $y S^2$. -/
lemma inner_oracleClassifier_rel (hdict : dict.IsOrthogonalEqualEnergy S)
    (hex : IsTokenMixtureExample dict relSet ζ Zmu Znu Z X y) {t : Fin T} (ht : t ∈ relSet) :
    ⟪oracleClassifier dict, tokenRow X t⟫_ℝ = y * S ^ 2 := by
  obtain ⟨h1, h2, _⟩ := inner_rel_dict hdict hex ht
  rw [real_inner_comm, oracleClassifier_def, inner_sub_right, h1, h2]
  rcases (isTokenMixtureExample_iff.mp hex).1 with rfl | rfl <;>
    simp [show (-1 : ℝ) ≠ 1 by norm_num]

/-- Signed classification logit $y \langle \mathbf{u}_\star, \mathbf{x}_t \rangle = S^2$ on
$\mathcal{R}$. -/
lemma mul_inner_oracleClassifier_rel (hdict : dict.IsOrthogonalEqualEnergy S)
    (hex : IsTokenMixtureExample dict relSet ζ Zmu Znu Z X y) {t : Fin T} (ht : t ∈ relSet) :
    y * ⟪oracleClassifier dict, tokenRow X t⟫_ℝ = S ^ 2 := by
  rw [inner_oracleClassifier_rel hdict hex ht]
  rcases (isTokenMixtureExample_iff.mp hex).1 with rfl | rfl <;> ring

/-- Contextual token cancellation $\langle \mathbf{u}_\star, \boldsymbol{\nu}_\ell + \mathbf{z}
\rangle = \langle \mathbf{u}_\star, \mathbf{z} \rangle$. -/
lemma inner_oracleClassifier_irrel (hdict : dict.IsOrthogonalEqualEnergy S)
    {t : Fin T} {ℓ : Fin M} {z : EuclideanSpace ℝ (Fin d)} (hxt : tokenRow X t = dict.nu ℓ + z) :
    ⟪oracleClassifier dict, tokenRow X t⟫_ℝ = ⟪oracleClassifier dict, z⟫_ℝ := by
  obtain ⟨h1, h2, _⟩ := inner_irrel_dict hdict ℓ z
  rw [hxt, real_inner_comm, oracleClassifier_def, inner_sub_right, h1, h2, ← inner_sub_left]

/-- Irrelevant-token classification logit bound $|\langle \mathbf{u}_\star, \mathbf{x}_t \rangle|
\le 2 Z_\mu$. -/
lemma abs_inner_oracleClassifier_irrel_le (hdict : dict.IsOrthogonalEqualEnergy S)
    (hex : IsTokenMixtureExample dict relSet ζ Zmu Znu Z X y) {t : Fin T} (ht : t ∉ relSet) :
    |⟪oracleClassifier dict, tokenRow X t⟫_ℝ| ≤ 2 * Zmu := by
  obtain ⟨ℓ, z, hz, hxt⟩ := ((isTokenMixtureExample_iff.mp hex).2.2.2.2 t).2 ht
  rcases isBoundedMixtureNoise_iff.mp hz with ⟨_, _, _, hzpos, hzneg, _⟩
  rw [inner_oracleClassifier_irrel hdict hxt, oracleClassifier_def, inner_sub_left,
    real_inner_comm z dict.muPos, real_inner_comm z dict.muNeg]
  linarith [abs_sub ⟪z, dict.muPos⟫_ℝ ⟪z, dict.muNeg⟫_ℝ]

private lemma bilinear_outer (X : Matrix (Fin T) (Fin d) ℝ) (t t' : Fin T)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ∑ j : Fin d, (∑ i : Fin d, X t i * (u.ofLp i * v.ofLp j)) * X t' j =
      ⟪tokenRow X t, u⟫_ℝ * ⟪tokenRow X t', v⟫_ℝ := by
  simp_rw [← sum_ofLp_mul_eq_inner, tokenRow_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Bilinear inner-product identity for $(\mathbf{X} \mathbf{W}_\star \mathbf{X}^\top)_{t, t'}$. -/
lemma relevanceScore_eq_inner (dict : TokenMixtureDictionary d M)
    (X : Matrix (Fin T) (Fin d) ℝ) (t t' : Fin T) :
    (X * targetWStar dict * Xᵀ) t t' =
      ⟪tokenRow X t, dict.muPos⟫_ℝ * ⟪tokenRow X t', dict.muPos⟫_ℝ +
        ⟪tokenRow X t, dict.muNeg⟫_ℝ * ⟪tokenRow X t', dict.muNeg⟫_ℝ +
        (∑ ℓ : Fin M, ⟪tokenRow X t, dict.nu ℓ⟫_ℝ) *
          ⟪tokenRow X t', dict.muPos + dict.muNeg⟫_ℝ := by
  let s : EuclideanSpace ℝ (Fin d) := dict.muPos + dict.muNeg
  have hs : ∀ j : Fin d, dict.muPos.ofLp j + dict.muNeg.ofLp j = s.ofLp j := fun _ ↦ rfl
  simp only [Matrix.mul_apply, Matrix.transpose_apply, targetWStar_apply, hs]
  simp_rw [mul_add, Finset.sum_add_distrib, add_mul, Finset.sum_add_distrib, bilinear_outer]
  congr 1; rw [Finset.sum_mul]; symm
  calc ∑ ℓ : Fin M, ⟪tokenRow X t, dict.nu ℓ⟫_ℝ * ⟪tokenRow X t', s⟫_ℝ
      = ∑ ℓ : Fin M, ∑ j : Fin d, (∑ i : Fin d, X t i * ((dict.nu ℓ).ofLp i * s.ofLp j)) *
          X t' j := Finset.sum_congr rfl fun ℓ _ ↦ (bilinear_outer X t t' (dict.nu ℓ) s).symm
    _ = _ := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_mul]; congr 1; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]

/-- Relevance score $(\mathbf{X} \mathbf{W}_\star \mathbf{X}^\top)_{t, t'} = S^4$ for
$t, t' \in \mathcal{R}$. -/
theorem relevanceScore_rel_rel (hdict : dict.IsOrthogonalEqualEnergy S)
    (hex : IsTokenMixtureExample dict relSet ζ Zmu Znu Z X y)
    {t t' : Fin T} (ht : t ∈ relSet) (ht' : t' ∈ relSet) :
    (X * targetWStar dict * Xᵀ) t t' = S ^ 4 := by
  obtain ⟨hp, hn, hnu, _⟩ := inner_rel_dict hdict hex ht
  obtain ⟨hp', hn', _⟩ := inner_rel_dict hdict hex ht'
  rw [relevanceScore_eq_inner, hp, hn, hp', hn']; simp only [hnu, Finset.sum_const_zero]
  rcases (isTokenMixtureExample_iff.mp hex).1 with rfl | rfl <;>
    simp [show (-1 : ℝ) ≠ 1 by norm_num] <;> ring

/-- Relevance score $(\mathbf{X} \mathbf{W}_\star \mathbf{X}^\top)_{t, t'} =
S^2 \langle \boldsymbol{\mu}_y, \mathbf{z}' \rangle$ for $t \in \mathcal{R}$ and irrelevant $t'$. -/
theorem relevanceScore_rel_irrel (hdict : dict.IsOrthogonalEqualEnergy S)
    (hex : IsTokenMixtureExample dict relSet ζ Zmu Znu Z X y)
    {t t' : Fin T} (ht : t ∈ relSet) {ℓ' : Fin M} {z' : EuclideanSpace ℝ (Fin d)}
    (hxt' : tokenRow X t' = dict.nu ℓ' + z') :
    (X * targetWStar dict * Xᵀ) t t' =
      S ^ 2 * ⟪if y = 1 then dict.muPos else dict.muNeg, z'⟫_ℝ := by
  obtain ⟨hp, hn, hnu, _⟩ := inner_rel_dict hdict hex ht
  obtain ⟨hp', hn', _⟩ := inner_irrel_dict hdict ℓ' z'
  rw [relevanceScore_eq_inner, hxt', hp, hn, hp', hn']; simp only [hnu, Finset.sum_const_zero]
  rcases (isTokenMixtureExample_iff.mp hex).1 with rfl | rfl <;>
    simp [show (-1 : ℝ) ≠ 1 by norm_num]

/-- Magnitude bound $|(\mathbf{X} \mathbf{W}_\star \mathbf{X}^\top)_{t, t'}| \le S^2 Z_\mu$
for $t \in \mathcal{R}$ and $t' \notin \mathcal{R}$. -/
theorem abs_relevanceScore_rel_irrel_le (hdict : dict.IsOrthogonalEqualEnergy S)
    (hex : IsTokenMixtureExample dict relSet ζ Zmu Znu Z X y)
    {t t' : Fin T} (ht : t ∈ relSet) (ht' : t' ∉ relSet) :
    |(X * targetWStar dict * Xᵀ) t t'| ≤ S ^ 2 * Zmu := by
  obtain ⟨ℓ', z', hz', hxt'⟩ := ((isTokenMixtureExample_iff.mp hex).2.2.2.2 t').2 ht'
  rcases isBoundedMixtureNoise_iff.mp hz' with ⟨_, _, _, hzpos, hzneg, _⟩
  rw [relevanceScore_rel_irrel hdict hex ht hxt', abs_mul, abs_of_nonneg (sq_nonneg S)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg S); rw [real_inner_comm]; split_ifs <;> assumption

/-- Relevance score between $\mathbf{x}_t = \boldsymbol{\nu}_\ell + \mathbf{z}$ and
$t' \in \mathcal{R}$. -/
theorem relevanceScore_irrel_rel (hdict : dict.IsOrthogonalEqualEnergy S)
    (hex : IsTokenMixtureExample dict relSet ζ Zmu Znu Z X y)
    {t t' : Fin T} {ℓ : Fin M} {z : EuclideanSpace ℝ (Fin d)}
    (hxt : tokenRow X t = dict.nu ℓ + z) (ht' : t' ∈ relSet) :
    (X * targetWStar dict * Xᵀ) t t' =
      S ^ 4 + S ^ 2 * ⟪if y = 1 then dict.muPos else dict.muNeg, z⟫_ℝ +
        S ^ 2 * ∑ ℓ' : Fin M, ⟪dict.nu ℓ', z⟫_ℝ := by
  obtain ⟨hp, hn, hnu, _⟩ := inner_irrel_dict hdict ℓ z
  obtain ⟨hp', hn', _, hsum'⟩ := inner_rel_dict hdict hex ht'
  rw [relevanceScore_eq_inner, hxt, hp, hn, hnu, hp', hn', hsum']
  rcases (isTokenMixtureExample_iff.mp hex).1 with rfl | rfl <;>
    simp [show (-1 : ℝ) ≠ 1 by norm_num] <;> ring

private lemma abs_sum_inner_nu_le {z : EuclideanSpace ℝ (Fin d)} (hM : 0 < M)
    (hz : IsBoundedMixtureNoise dict Zmu Znu Z z) :
    |∑ m : Fin M, ⟪dict.nu m, z⟫_ℝ| ≤ Znu := by
  rcases isBoundedMixtureNoise_iff.mp hz with ⟨_, _, _, _, _, hznu, _⟩
  calc |∑ m : Fin M, ⟪dict.nu m, z⟫_ℝ| ≤ ∑ m : Fin M, |⟪dict.nu m, z⟫_ℝ| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m : Fin M, (Znu / (M : ℝ)) :=
        Finset.sum_le_sum fun m _ ↦ by rw [real_inner_comm]; exact hznu m
    _ = Znu := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ Znu (Nat.cast_ne_zero.mpr hM.ne')]

/-- Two-sided bound on $(\mathbf{X} \mathbf{W}_\star \mathbf{X}^\top)_{t, t'}$ for
$t \notin \mathcal{R}$ and $t' \in \mathcal{R}$. -/
theorem relevanceScore_irrel_rel_bounds (hdict : dict.IsOrthogonalEqualEnergy S)
    (hex : IsTokenMixtureExample dict relSet ζ Zmu Znu Z X y)
    {t t' : Fin T} (ht : t ∉ relSet) (ht' : t' ∈ relSet) :
    S ^ 4 - S ^ 2 * (Zmu + Znu) ≤ (X * targetWStar dict * Xᵀ) t t' ∧
      (X * targetWStar dict * Xᵀ) t t' ≤ S ^ 4 + S ^ 2 * (Zmu + Znu) := by
  obtain ⟨ℓ, z, hz, hxt⟩ := ((isTokenMixtureExample_iff.mp hex).2.2.2.2 t).2 ht
  rcases isBoundedMixtureNoise_iff.mp hz with ⟨_, _, _, hzpos, hzneg, _⟩
  rw [relevanceScore_irrel_rel hdict hex hxt ht']
  have hmu : |⟪if y = 1 then dict.muPos else dict.muNeg, z⟫_ℝ| ≤ Zmu := by
    rw [real_inner_comm]; split_ifs <;> assumption
  rcases abs_le.mp hmu with ⟨_, _⟩
  rcases abs_le.mp (abs_sum_inner_nu_le (Fin.pos ℓ) hz) with ⟨_, _⟩
  have hS2 : 0 ≤ S ^ 2 := sq_nonneg S; constructor <;> nlinarith

/-- Exact relevance score between $\mathbf{x}_t = \boldsymbol{\nu}_\ell + \mathbf{z}$ and
$\mathbf{x}_{t'} = \boldsymbol{\nu}_{\ell'} + \mathbf{z}'$. -/
theorem relevanceScore_irrel_irrel (hdict : dict.IsOrthogonalEqualEnergy S)
    {t t' : Fin T} {ℓ ℓ' : Fin M} {z z' : EuclideanSpace ℝ (Fin d)}
    (hxt : tokenRow X t = dict.nu ℓ + z) (hxt' : tokenRow X t' = dict.nu ℓ' + z') :
    (X * targetWStar dict * Xᵀ) t t' =
      ⟪dict.muPos, z⟫_ℝ * ⟪dict.muPos, z'⟫_ℝ + ⟪dict.muNeg, z⟫_ℝ * ⟪dict.muNeg, z'⟫_ℝ +
        (S ^ 2 + ∑ m : Fin M, ⟪dict.nu m, z⟫_ℝ) * ⟪dict.muPos + dict.muNeg, z'⟫_ℝ := by
  obtain ⟨hp, hn, hnu, _⟩ := inner_irrel_dict hdict ℓ z
  obtain ⟨hp', hn', _, hsum'⟩ := inner_irrel_dict hdict ℓ' z'
  rw [relevanceScore_eq_inner, hxt, hxt', hp, hn, hnu, hp', hn', hsum']

/-- Magnitude bound $|(\mathbf{X} \mathbf{W}_\star \mathbf{X}^\top)_{t, t'}| \le
2 (Z_\mu^2 + Z_\mu Z_\nu + S^2 Z_\mu)$ for $t, t' \notin \mathcal{R}$. -/
theorem abs_relevanceScore_irrel_irrel_le (hdict : dict.IsOrthogonalEqualEnergy S)
    (hex : IsTokenMixtureExample dict relSet ζ Zmu Znu Z X y)
    {t t' : Fin T} (ht : t ∉ relSet) (ht' : t' ∉ relSet) :
    |(X * targetWStar dict * Xᵀ) t t'| ≤ 2 * (Zmu ^ 2 + Zmu * Znu + S ^ 2 * Zmu) := by
  obtain ⟨ℓ, z, hz, hxt⟩ := ((isTokenMixtureExample_iff.mp hex).2.2.2.2 t).2 ht
  obtain ⟨ℓ', z', hz', hxt'⟩ := ((isTokenMixtureExample_iff.mp hex).2.2.2.2 t').2 ht'
  have hnu_sum := abs_sum_inner_nu_le (Fin.pos ℓ) hz
  rcases isBoundedMixtureNoise_iff.mp hz with ⟨hZmu, hZnu, _, hzpos, hzneg, _⟩
  rcases isBoundedMixtureNoise_iff.mp hz' with ⟨_, _, _, hz'pos, hz'neg, _⟩
  rw [relevanceScore_irrel_irrel hdict hxt hxt']
  have hpm : |⟪dict.muPos, z⟫_ℝ * ⟪dict.muPos, z'⟫_ℝ| ≤ Zmu ^ 2 ∧
      |⟪dict.muNeg, z⟫_ℝ * ⟪dict.muNeg, z'⟫_ℝ| ≤ Zmu ^ 2 := by
    simp_rw [abs_mul, real_inner_comm z, real_inner_comm z', sq]
    exact ⟨mul_le_mul hzpos hz'pos (abs_nonneg _) hZmu, mul_le_mul hzneg hz'neg (abs_nonneg _) hZmu⟩
  have hnu : |S ^ 2 + ∑ m : Fin M, ⟪dict.nu m, z⟫_ℝ| ≤ S ^ 2 + Znu := by
    linarith [abs_add_le (S ^ 2) (∑ m : Fin M, ⟪dict.nu m, z⟫_ℝ), abs_of_nonneg (sq_nonneg S)]
  have hsum_mu : |⟪dict.muPos + dict.muNeg, z'⟫_ℝ| ≤ 2 * Zmu := by
    rw [inner_add_left, real_inner_comm z', real_inner_comm z']
    linarith [abs_add_le ⟪z', dict.muPos⟫_ℝ ⟪z', dict.muNeg⟫_ℝ]
  have hprod := (abs_mul _ _).trans_le (mul_le_mul hnu hsum_mu (abs_nonneg _) (by positivity))
  linarith [hpm.1, hpm.2, abs_add_le
      (⟪dict.muPos, z⟫_ℝ * ⟪dict.muPos, z'⟫_ℝ + ⟪dict.muNeg, z⟫_ℝ * ⟪dict.muNeg, z'⟫_ℝ)
      ((S ^ 2 + ∑ m : Fin M, ⟪dict.nu m, z⟫_ℝ) * ⟪dict.muPos + dict.muNeg, z'⟫_ℝ),
    abs_add_le (⟪dict.muPos, z⟫_ℝ * ⟪dict.muPos, z'⟫_ℝ) (⟪dict.muNeg, z⟫_ℝ * ⟪dict.muNeg, z'⟫_ℝ)]

/-- Uniform lower bound $S^4 - S^2(Z_\mu + Z_\nu)$ on relevance scores for $t' \in \mathcal{R}$. -/
lemma relevanceScore_rel_lower (hdict : dict.IsOrthogonalEqualEnergy S)
    (hex : IsTokenMixtureExample dict relSet ζ Zmu Znu Z X y)
    (t : Fin T) {t' : Fin T} (ht' : t' ∈ relSet) :
    S ^ 4 - S ^ 2 * (Zmu + Znu) ≤ (X * targetWStar dict * Xᵀ) t t' := by
  by_cases ht : t ∈ relSet
  · rw [relevanceScore_rel_rel hdict hex ht ht']
    obtain ⟨_, hZmu, hZnu, _⟩ := isTokenMixtureExample_nonneg_bounds (Fin.pos t) hex
    nlinarith [sq_nonneg S]
  · exact (relevanceScore_irrel_rel_bounds hdict hex ht ht').1

/-- Uniform upper bound $2(Z_\mu^2 + Z_\mu Z_\nu + S^2 Z_\mu)$ on scores for
$t' \notin \mathcal{R}$. -/
lemma relevanceScore_irrel_upper (hdict : dict.IsOrthogonalEqualEnergy S)
    (hex : IsTokenMixtureExample dict relSet ζ Zmu Znu Z X y)
    (t : Fin T) {t' : Fin T} (ht' : t' ∉ relSet) :
    (X * targetWStar dict * Xᵀ) t t' ≤ 2 * (Zmu ^ 2 + Zmu * Znu + S ^ 2 * Zmu) := by
  by_cases ht : t ∈ relSet
  · have hle := (le_abs_self _).trans (abs_relevanceScore_rel_irrel_le hdict hex ht ht')
    obtain ⟨_, hZmu, hZnu, _⟩ := isTokenMixtureExample_nonneg_bounds (Fin.pos t) hex
    nlinarith [sq_nonneg S, sq_nonneg Zmu]
  · exact (le_abs_self _).trans (abs_relevanceScore_irrel_irrel_le hdict hex ht ht')

end TokenMixtureBounds

/-! ### 3. Softmax Saturation Lemma and Domain Counterexamples -/

/-- Repaired softmax saturation bound on any nonempty relevant subset `Rset : Finset (Fin T)`. -/
theorem softmax_saturation {T : ℕ} (Rset : Finset (Fin T)) (hR_pos : 0 < Rset.card)
    (r : Fin T → ℝ) {A B ε Γ : ℝ} (hA_low : ∀ i ∈ Rset, A ≤ r i) (hB_high : ∀ i ∉ Rset, r i ≤ B)
    (hA_pos : 0 < A) (hAB : 2 * B < A) (hε : 0 < ε) (hΓ0 : 0 ≤ Γ)
    (hΓ : (2 / A) * Real.log (((T : ℝ) / (Rset.card : ℝ) - 1) / ε) ≤ Γ) :
    0 ≤ 1 - ∑ i ∈ Rset, softmaxVec (Γ • r) i ∧
      1 - ∑ i ∈ Rset, softmaxVec (Γ • r) i = ∑ i ∈ Rsetᶜ, softmaxVec (Γ • r) i ∧
      ∑ i ∈ Rsetᶜ, softmaxVec (Γ • r) i ≤ ε := by
  obtain ⟨i₀, _⟩ := Finset.card_pos.mp hR_pos
  have hsum_one : ∑ i : Fin T, softmaxVec (Γ • r) i = 1 := by
    rw [softmaxVec_def]; exact Finset.sum_softmax ⟨i₀, Finset.mem_univ i₀⟩ (Γ • r)
  have heq : 1 - ∑ i ∈ Rset, softmaxVec (Γ • r) i = ∑ i ∈ Rsetᶜ, softmaxVec (Γ • r) i := by
    linarith [Finset.sum_add_sum_compl Rset (softmaxVec (Γ • r))]
  refine ⟨by rw [heq, softmaxVec_def]
             exact Finset.sum_nonneg fun i _ ↦ Finset.softmax_nonneg Finset.univ (Γ • r) i, heq, ?_⟩
  have hle_T : Rset.card ≤ T := by simpa [Fintype.card_fin] using Rset.card_le_univ
  rcases eq_or_lt_of_le hle_T with hcard_eq | hcard_lt
  · rw [show Rsetᶜ = ∅ from Finset.card_eq_zero.mp (by
      rw [Finset.card_compl, Fintype.card_fin, hcard_eq, tsub_self]), Finset.sum_empty]; exact hε.le
  · set L : ℝ := (Rset.card : ℝ)
    have hL_pos : 0 < L := Nat.cast_pos.mpr hR_pos
    have hTL_pos : 0 < (T : ℝ) - L := sub_pos.mpr (Nat.cast_lt.mpr hcard_lt)
    have hD_low : L * Real.exp (Γ * A) ≤ ∑ j : Fin T, Real.exp ((Γ • r) j) :=
      calc L * Real.exp (Γ * A) = ∑ _j ∈ Rset, Real.exp (Γ * A) := by
              simp [L, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Rset, Real.exp ((Γ • r) j) := Finset.sum_le_sum fun j hj ↦
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hA_low j hj) hΓ0)
        _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ (Real.exp_pos _).le
    have hratio_pos : 0 < (((T : ℝ) / L - 1) / ε) := by
      rw [show (T : ℝ) / L - 1 = ((T : ℝ) - L) / L by field_simp [hL_pos.ne']]; positivity
    have hlog_le : Real.log (((T : ℝ) / L - 1) / ε) ≤ Γ * (A - B) := by
      have h1 := mul_le_mul_of_nonneg_right hΓ (show (0 : ℝ) ≤ A / 2 by positivity)
      rw [show (2 / A) * Real.log (((T : ℝ) / L - 1) / ε) * (A / 2) =
          Real.log (((T : ℝ) / L - 1) / ε) by field_simp [hA_pos.ne']] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hΓ0)
    have hexp_ge : ((T : ℝ) - L) / ε ≤ L * Real.exp (Γ * (A - B)) := by
      have hexp := Real.exp_le_exp.mpr hlog_le; rw [Real.exp_log hratio_pos] at hexp
      have hmul := mul_le_mul_of_nonneg_left hexp hL_pos.le
      rwa [show L * (((T : ℝ) / L - 1) / ε) = ((T : ℝ) - L) / ε by
        field_simp [hL_pos.ne', hε.ne']] at hmul
    have hpt : ∀ i ∈ Rsetᶜ, softmaxVec (Γ • r) i ≤ ε / ((T : ℝ) - L) := fun i hi ↦ by
      rw [softmaxVec_apply]
      have hnum_le := Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (hB_high i (Finset.mem_compl.mp hi)) hΓ0)
      calc Real.exp ((Γ • r) i) / ∑ τ : Fin T, Real.exp ((Γ • r) τ)
          ≤ Real.exp (Γ * B) / (L * Real.exp (Γ * A)) :=
              div_le_div₀ (Real.exp_pos _).le hnum_le (by positivity) hD_low
        _ = (L * Real.exp (Γ * (A - B)))⁻¹ := by
              rw [show Γ * (A - B) = Γ * A - Γ * B by ring, Real.exp_sub]
              field_simp [(Real.exp_pos (Γ * A)).ne', (Real.exp_pos (Γ * B)).ne', hL_pos.ne']
        _ ≤ ε / ((T : ℝ) - L) := by
              rw [← inv_div (((T : ℝ) - L)) ε]; exact inv_anti₀ (by positivity) hexp_ge
    calc ∑ i ∈ Rsetᶜ, softmaxVec (Γ • r) i
        ≤ ∑ _i ∈ Rsetᶜ, (ε / ((T : ℝ) - L)) := Finset.sum_le_sum hpt
      _ = ε := by
            rw [Finset.sum_const, Finset.card_compl, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_sub hle_T]
            exact mul_div_cancel₀ ε hTL_pos.ne'

/-- Prefix-index formulation of `softmax_saturation` on `{i : Fin T | i.1 < L}` (`1 ≤ L ≤ T`). -/
theorem softmax_saturation_prefix {T L : ℕ} (hL1 : 1 ≤ L) (hLT : L ≤ T) (r : Fin T → ℝ)
    {A B ε Γ : ℝ} (hA_low : ∀ i : Fin T, i.1 < L → A ≤ r i)
    (hB_high : ∀ i : Fin T, L ≤ i.1 → r i ≤ B) (hA_pos : 0 < A) (hAB : 2 * B < A) (hε : 0 < ε)
    (hΓ0 : 0 ≤ Γ) (hΓ : (2 / A) * Real.log (((T : ℝ) / (L : ℝ) - 1) / ε) ≤ Γ) :
    let Rset := Finset.univ.filter fun i : Fin T ↦ i.1 < L
    0 ≤ 1 - ∑ i ∈ Rset, softmaxVec (Γ • r) i ∧
      1 - ∑ i ∈ Rset, softmaxVec (Γ • r) i = ∑ i ∈ Rsetᶜ, softmaxVec (Γ • r) i ∧
      ∑ i ∈ Rsetᶜ, softmaxVec (Γ • r) i ≤ ε := by
  intro Rset
  have hcard : Rset.card = L := by
    have hbij : Rset = Finset.univ.map ⟨fun j : Fin L ↦ ⟨j.1, j.2.trans_le hLT⟩,
        fun j₁ j₂ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩ := by
      ext ⟨k, hk⟩; simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hkL ↦ ⟨⟨k, hkL⟩, rfl⟩, fun ⟨⟨j, hj⟩, hjk⟩ ↦ by cases hjk; exact hj⟩
    rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  exact softmax_saturation Rset (by omega) r (fun i hi ↦ hA_low i (Finset.mem_filter.mp hi).2)
    (fun i hi ↦ hB_high i (by simpa [Rset] using hi)) hA_pos hAB hε hΓ0 (by simpa [hcard] using hΓ)

/-- Counterexample showing `softmax_saturation_prefix` fails without $\Gamma \ge 0$. -/
theorem softmax_saturation_false_neg_gamma :
    ∃ (r : Fin 8 → ℝ) (A B ε Γ : ℝ),
      Antitone r ∧ (∀ i : Fin 8, i.1 < 7 → A ≤ r i) ∧ (∀ i : Fin 8, 7 ≤ i.1 → r i ≤ B) ∧
      0 < A ∧ 2 * B < A ∧ 0 < ε ∧ (2 / A) * Real.log (((8 : ℝ) / (7 : ℝ) - 1) / ε) ≤ Γ ∧
      ¬ (∑ i ∈ (Finset.univ.filter fun i : Fin 8 ↦ i.1 < 7)ᶜ, softmaxVec (Γ • r) i ≤ ε) := by
  refine ⟨fun i ↦ if i.1 < 7 then 1 else 0, 1, 0, 1 / 2, -2, fun i j hij ↦ ?_,
    fun i hi ↦ by simp [hi], fun i hi ↦ by simp [not_lt.mpr hi],
    by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · have : i.1 ≤ j.1 := hij; dsimp only; split_ifs <;> [exact le_rfl; omega; norm_num; exact le_rfl]
  · have h27 : (2 / 7 : ℝ) ≤ Real.exp (-1) := by
      rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos 1)]; linarith [Real.exp_one_lt_d9]
    have hlog := Real.log_le_log (by norm_num) h27; rw [Real.log_exp] at hlog
    rw [show (((8 : ℝ) / (7 : ℝ) - 1) / (1 / 2 : ℝ)) = 2 / 7 by norm_num]; linarith
  · rw [not_le]
    have hcompl : (Finset.univ.filter fun i : Fin 8 ↦ i.1 < 7)ᶜ = {(7 : Fin 8)} := by
      ext i; fin_cases i <;> decide
    have huniv_sum : ∑ τ : Fin 8, Real.exp (((-2 : ℝ) •
        (fun j : Fin 8 ↦ if j.1 < 7 then (1 : ℝ) else 0)) τ) = 7 * Real.exp (-2) + 1 := by
      rw [Fin.sum_univ_eight]; simp only [Pi.smul_apply, smul_eq_mul]; norm_num; ring
    rw [hcompl, Finset.sum_singleton, softmaxVec_apply, huniv_sum]
    simp only [Pi.smul_apply, smul_eq_mul, show ¬ (7 : Fin 8).1 < 7 by decide, ↓reduceIte,
      mul_zero, Real.exp_zero]
    have hexp2 : 7 < Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_one_gt_d9]
    have hexp_neg2 := mul_lt_mul_of_pos_right hexp2 (Real.exp_pos (-2))
    rw [← Real.exp_add, show (2 : ℝ) + -2 = 0 by norm_num, Real.exp_zero] at hexp_neg2
    rw [lt_div_iff₀ (by positivity)]; linarith

/-- Counterexample showing `softmax_saturation_prefix` fails without $A > 0$ even at
$\Gamma > 0$. -/
theorem softmax_saturation_false_neg_A :
    ∃ (r : Fin 2 → ℝ) (A B ε Γ : ℝ),
      Antitone r ∧ (∀ i : Fin 2, i.1 < 1 → A ≤ r i) ∧ (∀ i : Fin 2, 1 ≤ i.1 → r i ≤ B) ∧
      2 * B < A ∧ 0 < ε ∧ 0 < Γ ∧ (2 / A) * Real.log (((2 : ℝ) / (1 : ℝ) - 1) / ε) ≤ Γ ∧
      ¬ (∑ i ∈ (Finset.univ.filter fun i : Fin 2 ↦ i.1 < 1)ᶜ, softmaxVec (Γ • r) i ≤ ε) := by
  refine ⟨fun i ↦ if i.1 < 1 then -1 else -2, -1, -2, 1 / 4, 1 / 2,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
    fun i hi ↦ by simp [hi], fun i hi ↦ by simp [not_lt.mpr hi],
    by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · have hlog_pos : 0 < Real.log (((2 : ℝ) / (1 : ℝ) - 1) / (1 / 4 : ℝ)) := by
      rw [show (((2 : ℝ) / (1 : ℝ) - 1) / (1 / 4 : ℝ)) = 4 by norm_num]
      exact Real.log_pos (by norm_num)
    nlinarith
  · rw [not_le]
    have hcompl : (Finset.univ.filter fun i : Fin 2 ↦ i.1 < 1)ᶜ = {(1 : Fin 2)} := by
      ext i; fin_cases i <;> decide
    rw [hcompl, Finset.sum_singleton, softmaxVec_apply, Fin.sum_univ_two]
    simp only [Pi.smul_apply, smul_eq_mul]; norm_num
    have hsq : Real.exp (1 / 2) ^ 2 < 3 ^ 2 := by
      rw [sq, ← Real.exp_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
      linarith [Real.exp_one_lt_d9]
    have hmul := mul_lt_mul_of_pos_right (by nlinarith [Real.exp_pos (1 / 2)] :
      Real.exp (1 / 2) < 3) (Real.exp_pos (-1))
    rw [← Real.exp_add, show (1 / 2 : ℝ) + -1 = -(1 / 2) by norm_num] at hmul
    rw [lt_div_iff₀ (by positivity)]; linarith [Real.exp_pos (-1)]

/-! ### 4. Single-Head Expressivity, Saturated Margin, and Linear Baseline -/

private lemma singleHeadAttn_optU_eq_sum {T d M : ℕ} (dict : TokenMixtureDictionary d M) (S : ℝ)
    (X : Matrix (Fin T) (Fin d) ℝ) (W : Matrix (Fin d) (Fin d) ℝ) :
    singleHeadAttn X (mkHeadParam (optU T S dict) W) =
      (S * Real.sqrt (2 * (T : ℝ)))⁻¹ * ∑ t : Fin T, ∑ t' : Fin T,
        rowSoftmax (X * W * Xᵀ) t t' * ⟪oracleClassifier dict, tokenRow X t'⟫_ℝ := by
  rw [singleHeadAttn_def, projU_mkHeadParam, projW_mkHeadParam, matFrobInner_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [optU_apply, targetUStar_apply, Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t' _ ↦ ?_
  rw [← sum_ofLp_mul_eq_inner, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [tokenRow_apply]; ring

section MarginAndLinear
variable {T d M : ℕ} {dict : TokenMixtureDictionary d M} {S : ℝ}
  {relSet : Finset (Fin T)} {ζ Zmu Znu Z : ℝ} {X : Matrix (Fin T) (Fin d) ℝ} {y : ℝ}

/-- Repaired single-head attention expressivity and saturated margin
$\gamma_{\mathrm{attn}}(\varepsilon)$. -/
theorem singleHead_optimal_margin (hT : 0 < T) (hdict : dict.IsOrthogonalEqualEnergy S)
    (hex : IsTokenMixtureExample dict relSet ζ Zmu Znu Z X y)
    (hZeq : Zmu = Znu) (hZle : Zmu ≤ S ^ 2 / 8) {ε Γ : ℝ} (hε : 0 < ε) (hΓ0 : 0 ≤ Γ)
    (hΓ : (8 * Real.sqrt (2 * ((M : ℝ) + 1)) / (3 * S ^ 2)) * Real.log ((ζ⁻¹ - 1) / ε) ≤ Γ) :
    (∀ t : Fin T,
      let wt := rowSoftmax (X * (Γ • optW S dict) * Xᵀ) t
      0 ≤ 1 - ∑ t' ∈ relSet, wt t' ∧ 1 - ∑ t' ∈ relSet, wt t' = ∑ t' ∈ relSetᶜ, wt t' ∧
        ∑ t' ∈ relSetᶜ, wt t' ≤ ε) ∧
      attnMarginGamma T S Zmu ε ≤
        y * singleHeadAttn X (mkHeadParam (optU T S dict) (Γ • optW S dict)) := by
  have hS : 0 < S := (TokenMixtureDictionary.isOrthogonalEqualEnergy_iff.mp hdict).1
  rcases isTokenMixtureExample_iff.mp hex with ⟨hy, hζ0, _, hcard, _⟩
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hR_pos : 0 < relSet.card := isTokenMixtureExample_card_pos hT hex
  obtain ⟨_, hZmu, _, _⟩ := isTokenMixtureExample_nonneg_bounds hT hex
  set c : ℝ := (S ^ 2 * Real.sqrt (2 * ((M : ℝ) + 1)))⁻¹
  have hc_pos : 0 < c := by positivity
  set Γstar : ℝ := Γ * c
  have hΓstar0 : 0 ≤ Γstar := mul_nonneg hΓ0 hc_pos.le
  set A : ℝ := S ^ 4 - S ^ 2 * (Zmu + Znu)
  set B : ℝ := 2 * (Zmu ^ 2 + Zmu * Znu + S ^ 2 * Zmu)
  have hA_ge : (3 / 4) * S ^ 4 ≤ A := by simp only [A, ← hZeq]; nlinarith [sq_pos_of_pos hS]
  have hA_pos : 0 < A := by linarith [show 0 < S ^ 4 by positivity]
  have hAB : 2 * B < A := by simp only [A, B, ← hZeq]; nlinarith [sq_pos_of_pos hS, sq_nonneg Zmu]
  have hΓstar_bound : (2 / A) * Real.log (((T : ℝ) / (relSet.card : ℝ) - 1) / ε) ≤ Γstar := by
    rw [show (T : ℝ) / (relSet.card : ℝ) = ζ⁻¹ by rw [hcard]; field_simp [hζ0.ne', hT_pos.ne']]
    rcases le_or_gt 0 (Real.log ((ζ⁻¹ - 1) / ε)) with hlog_nn | hlog_neg
    · have h2A_le : 2 / A ≤ 8 / (3 * S ^ 4) := by
        rw [div_le_div_iff₀ hA_pos (by positivity)]; linarith
      calc (2 / A) * Real.log ((ζ⁻¹ - 1) / ε)
          ≤ (8 / (3 * S ^ 4)) * Real.log ((ζ⁻¹ - 1) / ε) :=
              mul_le_mul_of_nonneg_right h2A_le hlog_nn
        _ = ((8 * Real.sqrt (2 * ((M : ℝ) + 1)) / (3 * S ^ 2)) * Real.log ((ζ⁻¹ - 1) / ε)) * c := by
              have hsqrt_ne : Real.sqrt (2 * ((M : ℝ) + 1)) ≠ 0 := by positivity
              simp only [c]; field_simp [hS.ne', hsqrt_ne]
        _ ≤ Γ * c := mul_le_mul_of_nonneg_right hΓ hc_pos.le
    · exact (mul_neg_of_pos_of_neg (by positivity) hlog_neg).le.trans hΓstar0
  set Wmat := rowSoftmax (X * (Γ • optW S dict) * Xᵀ)
  have hrow_eq (t : Fin T) : Wmat t = softmaxVec (Γstar • (X * targetWStar dict * Xᵀ) t) := by
    ext t'; simp only [Wmat, rowSoftmax_apply]; congr 1; ext τ
    simp [optW_def, Γstar, c, Matrix.mul_smul, Matrix.smul_mul, mul_assoc]
  have hpart1 (t : Fin T) : 0 ≤ 1 - ∑ t' ∈ relSet, Wmat t t' ∧
      1 - ∑ t' ∈ relSet, Wmat t t' = ∑ t' ∈ relSetᶜ, Wmat t t' ∧
      ∑ t' ∈ relSetᶜ, Wmat t t' ≤ ε := by
    simp_rw [hrow_eq t]
    exact softmax_saturation relSet hR_pos ((X * targetWStar dict * Xᵀ) t)
      (fun t' ht' ↦ relevanceScore_rel_lower hdict hex t ht')
      (fun t' ht' ↦ relevanceScore_irrel_upper hdict hex t ht')
      hA_pos hAB hε hΓstar0 hΓstar_bound
  refine ⟨hpart1, ?_⟩
  rw [singleHeadAttn_optU_eq_sum]
  change attnMarginGamma T S Zmu ε ≤ y * ((S * Real.sqrt (2 * (T : ℝ)))⁻¹ *
    ∑ t : Fin T, ∑ t' : Fin T, Wmat t t' * ⟪oracleClassifier dict, tokenRow X t'⟫_ℝ)
  have hy_abs : |y| = 1 := by rcases hy with rfl | rfl <;> norm_num
  have hrow_psi (t : Fin T) : S ^ 2 * (1 - ε) - 2 * ε * Zmu ≤
      ∑ t' : Fin T, Wmat t t' * (y * ⟪oracleClassifier dict, tokenRow X t'⟫_ℝ) := by
    obtain ⟨_, hrel_eq, hcompl_le⟩ := hpart1 t
    rw [← Finset.sum_add_sum_compl relSet]
    have hrel_sum : ∑ t' ∈ relSet, Wmat t t' * (y * ⟪oracleClassifier dict, tokenRow X t'⟫_ℝ) =
        (∑ t' ∈ relSet, Wmat t t') * S ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun t' ht' ↦ by rw [mul_inner_oracleClassifier_rel hdict hex ht']
    have hirrel_sum : -(2 * Zmu * ∑ t' ∈ relSetᶜ, Wmat t t') ≤
        ∑ t' ∈ relSetᶜ, Wmat t t' * (y * ⟪oracleClassifier dict, tokenRow X t'⟫_ℝ) := by
      rw [show -(2 * Zmu * ∑ t' ∈ relSetᶜ, Wmat t t') =
          ∑ t' ∈ relSetᶜ, Wmat t t' * (-2 * Zmu) by rw [← Finset.sum_mul]; ring]
      refine Finset.sum_le_sum fun t' ht' ↦ mul_le_mul_of_nonneg_left ?_ ?_
      · have habs : |y * ⟪oracleClassifier dict, tokenRow X t'⟫_ℝ| ≤ 2 * Zmu := by
          rw [abs_mul, hy_abs, one_mul]
          exact abs_inner_oracleClassifier_irrel_le hdict hex (Finset.mem_compl.mp ht')
        linarith [neg_le_of_abs_le habs]
      · simp only [Wmat, rowSoftmax_apply, softmaxVec_def]; exact Finset.softmax_nonneg _ _ _
    nlinarith [sq_nonneg S]
  have hpush : y * ((S * Real.sqrt (2 * (T : ℝ)))⁻¹ *
      ∑ t : Fin T, ∑ t' : Fin T, Wmat t t' * ⟪oracleClassifier dict, tokenRow X t'⟫_ℝ) =
      (S * Real.sqrt (2 * (T : ℝ)))⁻¹ *
        ∑ t : Fin T, ∑ t' : Fin T, Wmat t t' * (y * ⟪oracleClassifier dict, tokenRow X t'⟫_ℝ) := by
    rw [← mul_assoc, mul_comm y, mul_assoc, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun t _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsum_T : (T : ℝ) * (S ^ 2 * (1 - ε) - 2 * ε * Zmu) ≤
      ∑ t : Fin T, ∑ t' : Fin T, Wmat t t' * (y * ⟪oracleClassifier dict, tokenRow X t'⟫_ℝ) := by
    have h := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦ hrow_psi t
    rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [hpush]
  calc attnMarginGamma T S Zmu ε
      = (S * Real.sqrt (2 * (T : ℝ)))⁻¹ * ((T : ℝ) * (S ^ 2 * (1 - ε) - 2 * ε * Zmu)) := by
          rw [attnMarginGamma_def, ← mul_assoc, inv_mul_sqrt_two_mul_nat hT S]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum_T (by positivity)

/-- Small-$\varepsilon$ saturation corollary ($\varepsilon \le \zeta^{-1} - 1$), where
$\Gamma \ge 0$ is automatic from the lower bound on $\Gamma$. -/
theorem singleHead_optimal_margin_of_eps_le (hT : 0 < T) (hdict : dict.IsOrthogonalEqualEnergy S)
    (hex : IsTokenMixtureExample dict relSet ζ Zmu Znu Z X y)
    (hZeq : Zmu = Znu) (hZle : Zmu ≤ S ^ 2 / 8) {ε Γ : ℝ} (hε : 0 < ε) (hε_le : ε ≤ ζ⁻¹ - 1)
    (hΓ : (8 * Real.sqrt (2 * ((M : ℝ) + 1)) / (3 * S ^ 2)) * Real.log ((ζ⁻¹ - 1) / ε) ≤ Γ) :
    (∀ t : Fin T,
      let wt := rowSoftmax (X * (Γ • optW S dict) * Xᵀ) t
      0 ≤ 1 - ∑ t' ∈ relSet, wt t' ∧ 1 - ∑ t' ∈ relSet, wt t' = ∑ t' ∈ relSetᶜ, wt t' ∧
        ∑ t' ∈ relSetᶜ, wt t' ≤ ε) ∧
      attnMarginGamma T S Zmu ε ≤
        y * singleHeadAttn X (mkHeadParam (optU T S dict) (Γ • optW S dict)) := by
  have hS : 0 < S := (TokenMixtureDictionary.isOrthogonalEqualEnergy_iff.mp hdict).1
  have hlog : 0 ≤ Real.log ((ζ⁻¹ - 1) / ε) := Real.log_nonneg ((one_le_div hε).mpr hε_le)
  exact singleHead_optimal_margin hT hdict hex hZeq hZle hε
    ((mul_nonneg (by positivity) hlog).trans hΓ) hΓ

private lemma mul_linearAttnModel_optU_eq (hdict : dict.IsOrthogonalEqualEnergy S)
    (hex : IsTokenMixtureExample dict relSet ζ Zmu Znu Z X y) :
    y * linearAttnModel X (optU T S dict) = (S * Real.sqrt (2 * (T : ℝ)))⁻¹ *
        (ζ * (T : ℝ) * S ^ 2 + ∑ t ∈ relSetᶜ, y * ⟪oracleClassifier dict, tokenRow X t⟫_ℝ) := by
  have hexpand : linearAttnModel X (optU T S dict) =
      (S * Real.sqrt (2 * (T : ℝ)))⁻¹ * ∑ t : Fin T, ⟪oracleClassifier dict, tokenRow X t⟫_ℝ := by
    rw [linearAttnModel_def, matFrobInner_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← sum_ofLp_mul_eq_inner, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [optU_apply, targetUStar_apply, tokenRow_apply]; ring
  rw [hexpand, ← mul_assoc, mul_comm y, mul_assoc, Finset.mul_sum,
    ← Finset.sum_add_sum_compl relSet]
  congr 1; congr 1
  calc ∑ t ∈ relSet, y * ⟪oracleClassifier dict, tokenRow X t⟫_ℝ
      = ∑ _t ∈ relSet, S ^ 2 :=
          Finset.sum_congr rfl fun t ht ↦ mul_inner_oracleClassifier_rel hdict hex ht
    _ = ζ * (T : ℝ) * S ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul, (isTokenMixtureExample_iff.mp hex).2.2.2.1]

/-- Oracle linear classifier margin
$y \Phi_{\mathrm{lin}}(\mathbf{X}; \mathbf{U}_{\mathrm{opt}}) \ge \gamma_{\mathrm{lin}}$. -/
theorem linearAttnModel_optU_margin (hT : 0 < T) (hdict : dict.IsOrthogonalEqualEnergy S)
    (hex : IsTokenMixtureExample dict relSet ζ Zmu Znu Z X y) :
    linearMarginGamma T ζ S Zmu ≤ y * linearAttnModel X (optU T S dict) := by
  have hS : 0 < S := (TokenMixtureDictionary.isOrthogonalEqualEnergy_iff.mp hdict).1
  have hy_abs : |y| = 1 := by
    rcases (isTokenMixtureExample_iff.mp hex).1 with rfl | rfl <;> norm_num
  rw [mul_linearAttnModel_optU_eq hdict hex]
  have hirrel : -(2 * (1 - ζ) * (T : ℝ) * Zmu) ≤
      ∑ t ∈ relSetᶜ, y * ⟪oracleClassifier dict, tokenRow X t⟫_ℝ := by
    have hpt : ∀ t ∈ relSetᶜ, -(2 * Zmu) ≤ y * ⟪oracleClassifier dict, tokenRow X t⟫_ℝ := by
      intro t ht; refine neg_le_of_abs_le ?_; rw [abs_mul, hy_abs, one_mul]
      exact abs_inner_oracleClassifier_irrel_le hdict hex (Finset.mem_compl.mp ht)
    calc -(2 * (1 - ζ) * (T : ℝ) * Zmu)
        = ∑ _t ∈ relSetᶜ, (-(2 * Zmu)) := by
            simp [Finset.sum_const, nsmul_eq_mul, isTokenMixtureExample_card_compl hT hex]; ring
      _ ≤ _ := Finset.sum_le_sum hpt
  calc linearMarginGamma T ζ S Zmu
      = ((S * Real.sqrt (2 * (T : ℝ)))⁻¹ * (T : ℝ)) * (S ^ 2 * ζ - 2 * (1 - ζ) * Zmu) := by
          rw [linearMarginGamma_def, inv_mul_sqrt_two_mul_nat hT S]; field_simp [hS.ne']
    _ = (S * Real.sqrt (2 * (T : ℝ)))⁻¹ *
          (ζ * (T : ℝ) * S ^ 2 - 2 * (1 - ζ) * (T : ℝ) * Zmu) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Exact noiseless ($Z_\mu = 0$) margin identity for the oracle linear classifier. -/
theorem linearAttnModel_optU_margin_noiseless (hT : 0 < T) (hdict : dict.IsOrthogonalEqualEnergy S)
    (hex : IsTokenMixtureExample dict relSet ζ 0 Znu Z X y) :
    y * linearAttnModel X (optU T S dict) = S * Real.sqrt T * ζ / Real.sqrt 2 := by
  have hS : 0 < S := (TokenMixtureDictionary.isOrthogonalEqualEnergy_iff.mp hdict).1
  have hy_abs : |y| = 1 := by
    rcases (isTokenMixtureExample_iff.mp hex).1 with rfl | rfl <;> norm_num
  rw [mul_linearAttnModel_optU_eq hdict hex]
  have hirrel_zero : ∑ t ∈ relSetᶜ, y * ⟪oracleClassifier dict, tokenRow X t⟫_ℝ = 0 := by
    refine Finset.sum_eq_zero fun t ht ↦ abs_nonpos_iff.mp ?_
    rw [abs_mul, hy_abs, one_mul]
    simpa using abs_inner_oracleClassifier_irrel_le hdict hex (Finset.mem_compl.mp ht)
  rw [hirrel_zero, add_zero]
  calc (S * Real.sqrt (2 * (T : ℝ)))⁻¹ * (ζ * (T : ℝ) * S ^ 2)
      = ((S * Real.sqrt (2 * (T : ℝ)))⁻¹ * (T : ℝ)) * (ζ * S ^ 2) := by ring
    _ = S * Real.sqrt T * ζ / Real.sqrt 2 := by
          rw [inv_mul_sqrt_two_mul_nat hT S]; field_simp [hS.ne']

end MarginAndLinear

/-- Genuine tokenized-mixture counterexample to single-head saturation and margin when
$\Gamma \ge 0$ is omitted ($d = 3$, $M = 1$, $T = 8$, $\zeta = 7 / 8$, $S = 1$,
$Z_\mu = Z_\nu = Z = 0$, $\varepsilon = 1 / 2$, $\Gamma = -6$). -/
theorem singleHead_optimal_margin_false_neg_gamma :
    ∃ (dict : TokenMixtureDictionary 3 1) (relSet : Finset (Fin 8))
      (X : Matrix (Fin 8) (Fin 3) ℝ) (S ζ Zmu Znu Z y ε Γ : ℝ),
      dict.IsOrthogonalEqualEnergy S ∧ IsTokenMixtureExample dict relSet ζ Zmu Znu Z X y ∧
      Zmu = Znu ∧ Zmu ≤ S ^ 2 / 8 ∧ 0 < ε ∧
      (8 * Real.sqrt (2 * ((1 : ℝ) + 1)) / (3 * S ^ 2)) * Real.log ((ζ⁻¹ - 1) / ε) ≤ Γ ∧
      (∃ t : Fin 8, ε < ∑ t' ∈ relSetᶜ, rowSoftmax (X * (Γ • optW S dict) * Xᵀ) t t') ∧
      y * singleHeadAttn X (mkHeadParam (optU 8 S dict) (Γ • optW S dict)) <
        attnMarginGamma 8 S Zmu ε := by
  let dict : TokenMixtureDictionary 3 1 :=
    ⟨EuclideanSpace.single 0 1, EuclideanSpace.single 1 1, fun _ ↦ EuclideanSpace.single 2 1⟩
  let relSet : Finset (Fin 8) := Finset.univ.erase 7
  let X : Matrix (Fin 8) (Fin 3) ℝ :=
    Matrix.of fun t j ↦ if t ∈ relSet then dict.muPos.ofLp j else (dict.nu 0).ofLp j
  have ho := EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)
  have hdict : dict.IsOrthogonalEqualEnergy 1 := by
    rw [TokenMixtureDictionary.isOrthogonalEqualEnergy_iff]
    refine ⟨by norm_num, ho.1 0, ho.1 1, fun _ ↦ ho.1 2, ho.2 (by decide),
      fun _ ↦ ho.2 (by decide), fun _ ↦ ho.2 (by decide),
      fun ℓ ℓ' hne ↦ absurd (Subsingleton.elim ℓ ℓ') hne⟩
  have hrow_rel : ∀ t : Fin 8, t ∈ relSet → tokenRow X t = dict.muPos := fun t ht ↦ by
    ext j; simp [X, ht]
  have hrow_irrel : tokenRow X 7 = dict.nu 0 + 0 := by
    ext j; simp [X, (show (7 : Fin 8) ∉ relSet by decide)]
  have ht7 : ∀ {t : Fin 8}, t ∉ relSet → t = 7 := fun ht ↦ by
    by_contra hne; exact ht (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
  have hex : IsTokenMixtureExample dict relSet (7 / 8) 0 0 0 X 1 := by
    rw [isTokenMixtureExample_iff]
    refine ⟨Or.inl rfl, by norm_num, by norm_num, by rw [show relSet.card = 7 by decide]; norm_num,
      fun t ↦ ⟨fun ht ↦ by simp [hrow_rel t ht], fun ht ↦ ?_⟩⟩
    cases ht7 ht; refine ⟨0, 0, ?_, hrow_irrel⟩; rw [isBoundedMixtureNoise_iff]; simp
  have hcompl : relSetᶜ = {(7 : Fin 8)} := by ext i; fin_cases i <;> decide
  have hsqrt4 : Real.sqrt (2 * ((1 : ℝ) + 1)) = 2 := by
    rw [show (2 : ℝ) * (1 + 1) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hscore_row (t t' : Fin 8) :
      (X * ((-6 : ℝ) • optW 1 dict) * Xᵀ) t t' = if t' ∈ relSet then -3 else 0 := by
    have hscale : (X * ((-6 : ℝ) • optW 1 dict) * Xᵀ) t t' =
        (-3 : ℝ) * (X * targetWStar dict * Xᵀ) t t' := by
      simp [optW_def, hsqrt4, Matrix.mul_smul, Matrix.smul_mul]; ring
    rw [hscale]
    by_cases ht : t ∈ relSet <;> by_cases ht' : t' ∈ relSet
    · simp only [ht', ↓reduceIte, relevanceScore_rel_rel hdict hex ht ht']; norm_num
    · cases ht7 ht'; simp [ht', relevanceScore_rel_irrel hdict hex ht hrow_irrel]
    · cases ht7 ht; simp [ht', relevanceScore_irrel_rel hdict hex hrow_irrel ht']
    · cases ht7 ht; cases ht7 ht'
      simp [ht', relevanceScore_irrel_irrel hdict hrow_irrel hrow_irrel]
  have hexp_sum (t : Fin 8) :
      ∑ τ : Fin 8, Real.exp ((X * ((-6 : ℝ) • optW 1 dict) * Xᵀ) t τ) = 7 * Real.exp (-3) + 1 := by
    simp_rw [hscore_row t]; rw [Fin.sum_univ_eight]
    simp only [relSet, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]; norm_num; ring
  have hexp_neg3 : 7 * Real.exp (-3) < 1 := by
    have hgt : 2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hexp3 : 7 < Real.exp 3 := calc (7 : ℝ) < 2 ^ 3 := by norm_num
      _ < Real.exp 1 ^ 3 := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
      _ = Real.exp 3 := by simp [← Real.exp_nat_mul]
    have hmul := mul_lt_mul_of_pos_right hexp3 (Real.exp_pos (-3))
    rwa [← Real.exp_add, show (3 : ℝ) + -3 = 0 by norm_num, Real.exp_zero] at hmul
  refine ⟨dict, relSet, X, 1, 7 / 8, 0, 0, 0, 1, 1 / 2, -6,
    hdict, hex, rfl, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [hsqrt4, show (((7 / 8 : ℝ)⁻¹ - 1) / (1 / 2 : ℝ)) = 2 / 7 by norm_num]
    have h1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have hpow : Real.exp (9 / 8) ^ 8 < (7 / 2 : ℝ) ^ 8 :=
      calc Real.exp (9 / 8) ^ 8 = Real.exp 1 ^ 9 := by
              rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
        _ < (2.72 : ℝ) ^ 9 := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
        _ < (7 / 2 : ℝ) ^ 8 := by norm_num
    have hexp9 : Real.exp (9 / 8) < 7 / 2 := by
      by_contra! hge; linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7 / 2) hge 8]
    have h27 : (2 / 7 : ℝ) ≤ Real.exp (-9 / 8) := by
      rw [show (-9 / 8 : ℝ) = -(9 / 8) by norm_num, Real.exp_neg,
        le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
      simpa using hexp9.le
    have hlog := Real.log_le_log (by norm_num) h27; rw [Real.log_exp] at hlog; linarith
  · refine ⟨0, ?_⟩
    rw [hcompl, Finset.sum_singleton, rowSoftmax_apply, softmaxVec_apply, hexp_sum 0,
      hscore_row 0 7]
    simp only [show (7 : Fin 8) ∉ relSet by decide, ↓reduceIte, Real.exp_zero]
    rw [lt_div_iff₀ (by positivity)]; linarith
  · rw [one_mul, singleHeadAttn_optU_eq_sum]
    have hsqrt16 : (1 * Real.sqrt (2 * ((8 : ℕ) : ℝ)))⁻¹ = (1 / 4 : ℝ) := by
      push_cast; rw [one_mul, show (2 : ℝ) * 8 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      norm_num
    have hmargin_val : attnMarginGamma 8 1 0 (1 / 2) = 1 := by
      rw [attnMarginGamma_def]; push_cast
      rw [show Real.sqrt (8 : ℝ) = 2 * Real.sqrt 2 by
        rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (by norm_num)]]
      have hrt2 : Real.sqrt (2 : ℝ) ≠ 0 := by positivity
      field_simp [hrt2]; ring
    rw [hsqrt16, hmargin_val]
    set Wmat := rowSoftmax (X * ((-6 : ℝ) • optW 1 dict) * Xᵀ)
    have hrow_inner (t : Fin 8) :
        ∑ t' : Fin 8, Wmat t t' * ⟪oracleClassifier dict, tokenRow X t'⟫_ℝ < 1 / 2 := by
      rw [← Finset.sum_add_sum_compl relSet, hcompl, Finset.sum_singleton,
        inner_oracleClassifier_irrel hdict hrow_irrel, inner_zero_right, mul_zero, add_zero]
      have hrel_eval : ∑ t' ∈ relSet, Wmat t t' * ⟪oracleClassifier dict, tokenRow X t'⟫_ℝ =
          7 * Real.exp (-3) / (7 * Real.exp (-3) + 1) := by
        trans ∑ _t' ∈ relSet, (Real.exp (-3) / (7 * Real.exp (-3) + 1))
        · refine Finset.sum_congr rfl fun t' ht' ↦ ?_
          simp only [Wmat, inner_oracleClassifier_rel hdict hex ht', rowSoftmax_apply,
            softmaxVec_apply, hexp_sum t, hscore_row t t', ht', ↓reduceIte]; ring
        · rw [Finset.sum_const, show relSet.card = 7 by decide, nsmul_eq_mul]; ring
      rw [hrel_eval, div_lt_iff₀ (by positivity)]; linarith
    have hsum8 := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun t _ ↦ hrow_inner t
    rw [show ∑ _t : Fin 8, (1 / 2 : ℝ) = 4 by norm_num] at hsum8; linarith

/-! ### 5. Multi-Head Target Scaling Impossibility -/

/-- Squared Euclidean norm of homogeneous $H$-head parameters built from `(optU, optW)`. -/
lemma norm_sq_concatHeads_optUW {H T d M : ℕ} (hT : 0 < T)
    {dict : TokenMixtureDictionary d M} {S : ℝ} (hdict : dict.IsOrthogonalEqualEnergy S)
    (uScale wScale : ℝ) :
    ‖concatHeads (fun _ : Fin H ↦
      mkHeadParam (uScale • optU T S dict) (wScale • optW S dict))‖ ^ 2 =
      (H : ℝ) * (uScale ^ 2 + wScale ^ 2) := by
  have hsmul_frob : ∀ {m n : ℕ} (a : ℝ) (A : Matrix (Fin m) (Fin n) ℝ),
      matFrobNorm (a • A) ^ 2 = a ^ 2 * matFrobNorm A ^ 2 := fun a A ↦ by
    rw [matFrobNorm_sq, matFrobNorm_sq, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by simp [mul_pow]
  rw [norm_sq_multiHead_eq_sum]
  simp only [headSlice_concatHeads, norm_sq_mkHeadParam, hsmul_frob, matFrobNorm_optU hT hdict,
    matFrobNorm_optW hdict, one_pow, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- General $1 / H^c$ scaling bound: softmax saturation $C^{-1} H^p \le S^2$ and
overparameterization $S^5 (\max(\frac{\log n}{S} H^{c - 1/2}, C H^{1/2 - p}))^3 \le H^c$ force
$\log n \le 1$. -/
theorem scaling_log_le_one_of_general_c {n : ℕ} {c p C H S : ℝ}
    (hC : 0 < C) (hH : 1 ≤ H) (hS : 0 < S) (hsat : C⁻¹ * H ^ p ≤ S ^ 2)
    (hover : S ^ 5 *
      (max (Real.log n / S * H ^ (c - 1 / 2)) (C * H ^ (1 / 2 - p))) ^ 3 ≤ H ^ c) :
    Real.log n ≤ 1 := by
  by_contra! hlog_gt
  have hlog_pos : 0 < Real.log n := zero_lt_one.trans hlog_gt
  have hL : 0 < Real.log (Real.log n) := Real.log_pos hlog_gt
  have hH_pos : 0 < H := zero_lt_one.trans_le hH
  have hh : 0 ≤ Real.log H := Real.log_nonneg hH
  have hsat_log : -Real.log C + p * Real.log H ≤ 2 * Real.log S := by
    have := Real.log_le_log (by positivity) hsat
    rwa [Real.log_mul (inv_ne_zero hC.ne') (Real.rpow_pos_of_pos hH_pos p).ne',
      Real.log_inv, Real.log_rpow hH_pos, Real.log_pow, Nat.cast_ofNat] at this
  set Unorm := Real.log n / S * H ^ (c - 1 / 2)
  set Wnorm := C * H ^ (1 / 2 - p)
  have hU_log : Real.log Unorm =
      Real.log (Real.log n) - Real.log S + (c - 1 / 2) * Real.log H := by
    rw [Real.log_mul (div_pos hlog_pos hS).ne' (Real.rpow_pos_of_pos hH_pos _).ne',
      Real.log_div hlog_pos.ne' hS.ne', Real.log_rpow hH_pos]
  have hW_log : Real.log Wnorm = Real.log C + (1 / 2 - p) * Real.log H := by
    rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hH_pos _).ne', Real.log_rpow hH_pos]
  rcases le_total Unorm Wnorm with hUW | hWU
  · have hcmp := Real.log_le_log (by positivity) hUW; rw [max_eq_right hUW] at hover
    have hov := Real.log_le_log (by positivity) hover
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_rpow hH_pos, Nat.cast_ofNat, Nat.cast_ofNat] at hov; linarith
  · have hcmp := Real.log_le_log (by positivity) hWU; rw [max_eq_left hWU] at hover
    have hov := Real.log_le_log (by positivity) hover
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_rpow hH_pos, Nat.cast_ofNat, Nat.cast_ofNat] at hov; linarith

/-- General $1 / H^c$ scaling impossibility when $e < n$ ($\log n > 1$). -/
theorem scaling_impossibility_general_c {n H : ℕ} (c p : ℝ) {C S : ℝ}
    (hn : Real.exp 1 < (n : ℝ)) (hH : 1 ≤ H) (hC : 0 < C) (hS : 0 < S)
    (hsat : C⁻¹ * (H : ℝ) ^ p ≤ S ^ 2) :
    ¬ (S ^ 5 * (max (Real.log n / S * (H : ℝ) ^ (c - 1 / 2))
        (C * (H : ℝ) ^ (1 / 2 - p))) ^ 3 ≤ (H : ℝ) ^ c) := by
  intro hover
  have hle1 := scaling_log_le_one_of_general_c hC (Nat.one_le_cast.mpr hH) hS hsat hover
  have hgt1 : 1 < Real.log n := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hn
  linarith

/-- Concrete $c = 1 / 2$ scaling impossibility when $e < n$. -/
theorem scaling_impossibility_half {n H : ℕ} (p : ℝ) {C S : ℝ}
    (hn : Real.exp 1 < (n : ℝ)) (hH : 1 ≤ H) (hC : 0 < C) (hS : 0 < S)
    (hsat : C⁻¹ * (H : ℝ) ^ p ≤ S ^ 2) :
    ¬ (S ^ 5 * (max (Real.log n / S) (C * (H : ℝ) ^ (1 / 2 - p))) ^ 3 ≤
        (H : ℝ) ^ (1 / 2 : ℝ)) := by
  intro hover
  exact scaling_impossibility_general_c (1 / 2) p hn hH hC hS hsat (by simpa using hover)

/-- Scaling impossibility directly on `MultiHeadSpace` target parameters
$\widetilde{\boldsymbol{\theta}}$. -/
theorem scaling_impossibility_multiHead {n H T d M : ℕ}
    (hn : Real.exp 1 < (n : ℝ)) (hH : 1 ≤ H) (hT : 0 < T)
    {dict : TokenMixtureDictionary d M} {S C : ℝ}
    (hdict : dict.IsOrthogonalEqualEnergy S) (c p : ℝ) (hC : 0 < C)
    (hsat : C⁻¹ * (H : ℝ) ^ p ≤ S ^ 2) :
    let θ : MultiHeadSpace H T d := concatHeads (fun _ : Fin H ↦
      mkHeadParam (((Real.log n / S) * (H : ℝ) ^ (c - 1)) • optU T S dict)
        ((C / (H : ℝ) ^ p) • optW S dict))
    ¬ (S ^ 5 * ‖θ‖ ^ 3 ≤ (H : ℝ) ^ c) := by
  intro θ hover
  have hS : 0 < S := (TokenMixtureDictionary.isOrthogonalEqualEnergy_iff.mp hdict).1
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hH)
  have hrpow_sq (a : ℝ) : (H : ℝ) * ((H : ℝ) ^ a) ^ 2 = ((H : ℝ) ^ (a + 1 / 2)) ^ 2 := by
    rw [sq ((H : ℝ) ^ a), ← Real.rpow_add hH_pos, ← two_mul, sq ((H : ℝ) ^ (a + 1 / 2)),
      ← Real.rpow_add hH_pos, show a + 1 / 2 + (a + 1 / 2) = 1 + 2 * a by ring,
      Real.rpow_add hH_pos, Real.rpow_one]
  have hnorm_sq : ‖θ‖ ^ 2 =
      (Real.log n / S * (H : ℝ) ^ (c - 1 / 2)) ^ 2 + (C * (H : ℝ) ^ (1 / 2 - p)) ^ 2 := by
    rw [norm_sq_concatHeads_optUW hT hdict, mul_add]; congr 1
    · rw [mul_pow, ← mul_assoc, mul_comm (H : ℝ), mul_assoc, hrpow_sq (c - 1),
        show c - 1 + 1 / 2 = c - 1 / 2 by ring, mul_pow]
    · rw [div_eq_mul_inv, ← Real.rpow_neg hH_pos.le, mul_pow, ← mul_assoc, mul_comm (H : ℝ),
        mul_assoc, hrpow_sq (-p), show -p + 1 / 2 = 1 / 2 - p by ring, mul_pow]
  have hmax_le : max (Real.log n / S * (H : ℝ) ^ (c - 1 / 2))
      (C * (H : ℝ) ^ (1 / 2 - p)) ≤ ‖θ‖ := by
    apply max_le
    · by_cases hnn : 0 ≤ Real.log n / S * (H : ℝ) ^ (c - 1 / 2)
      · nlinarith [norm_nonneg θ, sq_nonneg (C * (H : ℝ) ^ (1 / 2 - p))]
      · exact (le_of_lt (not_le.mp hnn)).trans (norm_nonneg θ)
    · have hnn : 0 ≤ C * (H : ℝ) ^ (1 / 2 - p) := by positivity
      nlinarith [norm_nonneg θ, sq_nonneg (Real.log n / S * (H : ℝ) ^ (c - 1 / 2))]
  have hmax_nn : 0 ≤ max (Real.log n / S * (H : ℝ) ^ (c - 1 / 2))
      (C * (H : ℝ) ^ (1 / 2 - p)) := le_max_of_le_right (by positivity)
  exact scaling_impossibility_general_c c p hn hH hC hS hsat
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hmax_nn hmax_le 3) (by positivity)).trans hover)

/-- Asymptotic $H \to \infty$ exponent contradiction for multi-head target scaling. -/
theorem scaling_exponent_impossibility (c p : ℝ) :
    ¬ ((3 - 2 * c ≤ p ∧ p ≤ 7 / 4 - 2 * c) ∨ (2 - 2 * c ≤ p ∧ p ≤ 3 / 2 - 2 * c)) := by
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> linarith

end Papers.arxiv_2310_12680
