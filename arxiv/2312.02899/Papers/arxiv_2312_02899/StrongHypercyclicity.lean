module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Liu, David Walmsley, James Xue,
   "Ultra hypercyclicity and its connections to mixing properties", arXiv:2312.02899,
   https://arxiv.org/abs/2312.02899. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02899.Definitions
public import Papers.arxiv_2312_02899.WeightConstructions
public import PaperLib.Analysis.SequenceSpace.UnilateralShift.StrongHypercyclicity

/-!
# Strong Hypercyclicity of Weighted Backward Shifts

Formalization of the strong hypercyclicity results of Section 2 (together with the Section 1
separation between strong hypercyclicity and ultra hypercyclicity) from Martin Liu, David
Walmsley, and James Xue, *Ultra hypercyclicity and its connections to mixing properties*
(`arXiv:2312.02899`, 2025-11-19):

1. Ansari's characterization of strongly hypercyclic surjective weighted backward shifts `B_w` on
   `C₀(ℕ, 𝕜)` and `ℓ^p(ℕ, 𝕜)` (`1 ≤ p < ∞`) in terms of convergence `S_w^{n_k} x → 0` along
   point-dependent strictly increasing sequences `(n_k)`.
2. Ansari's sequencewise necessary weight conditions along positive integer sequences `(i_n)` and
   their strengthening via uniform block-product infima `⨅ i, blockProd w (i + 1) (n + 1)`.
3. A sufficient weight condition guaranteeing strong hypercyclicity on `C₀(ℕ, 𝕜)` and `ℓ^p(ℕ, 𝕜)`.
4. Formal disproof of the contradictory literal wording of the strong-not-ultra example theorem,
   complete dynamical analysis of `dyadicWeight` across `C₀(ℕ, 𝕜)` and `ℓ^p(ℕ, 𝕜)` (`1 ≤ p < ∞`),
   repaired existential theorem over `ℂ`, Section 1 separation on a nontrivial separable complex
   Fréchet space, and the dyadic square-root choice erratum witness.

## Main declarations

* `Papers.arxiv_2312_02899.stronglyHypercyclic_iff_of_surj_c0`,
  `Papers.arxiv_2312_02899.stronglyHypercyclic_iff_of_surj_lp`,
  `Papers.arxiv_2312_02899.stronglyHypercyclic_iff_c0`,
  `Papers.arxiv_2312_02899.stronglyHypercyclic_iff_lp`: characterizations of strong
  hypercyclicity on `C₀(ℕ, 𝕜)` and `ℓ^p(ℕ, 𝕜)` (`1 ≤ p < ∞`).
* `Papers.arxiv_2312_02899.ansari_necessary_lp_of_one_le`,
  `Papers.arxiv_2312_02899.ansari_necessary_lp`,
  `Papers.arxiv_2312_02899.ansari_necessary_c0_of_one_le`,
  `Papers.arxiv_2312_02899.ansari_necessary_c0`: Ansari's necessary weight conditions.
* `Papers.arxiv_2312_02899.stronglyHypercyclic_iInf_not_summable_lp`,
  `Papers.arxiv_2312_02899.stronglyHypercyclic_pos_limsup_iInf_c0`,
  `Papers.arxiv_2312_02899.exists_pos_freq_le_iInf`: infimum-based necessary weight
  conditions and the guarded `EReal` limit superior equivalence.
* `Papers.arxiv_2312_02899.stronglyHypercyclic_sufficient_c0`,
  `Papers.arxiv_2312_02899.stronglyHypercyclic_sufficient_lp`: sufficient weight conditions
  for strong hypercyclicity on `C₀(ℕ, 𝕜)` and `ℓ^p(ℕ, 𝕜)`.
* `Papers.arxiv_2312_02899.not_exists_literal_diamond_example`,
  `Papers.arxiv_2312_02899.dyadicWeight_stronglyHypercyclic_not_ultraHypercyclic_not_mixing`,
  `Papers.arxiv_2312_02899.stronglyHypercyclic_not_ultraHypercyclic_not_mixing_example`,
  `Papers.arxiv_2312_02899.exists_stronglyHypercyclic_not_ultraHypercyclic_complex`,
  `Papers.arxiv_2312_02899.dyadic_sqrt_choice_erratum`: literal disproof, `dyadicWeight`
  realization, repaired existential example, Section 1 separation, and erratum witness.

## Source correspondence

* `main.tex` (`arXiv:2312.02899`, 2025-11-19):
  - Section 1 item (ix) (`main.tex:163`):
    `exists_stronglyHypercyclic_not_ultraHypercyclic_complex`.
  - Theorem 2.8 (`\label{strong hyp thm}`, `main.tex:341-344`):
    `stronglyHypercyclic_iff_of_surj_c0`, `stronglyHypercyclic_iff_of_surj_lp`,
    `stronglyHypercyclic_iff_c0`, `stronglyHypercyclic_iff_lp`.
  - Proposition 2.9 (`\label{Ansari necessary thm}`, `main.tex:348-350`, and `main.tex:385`):
    `ansari_necessary_lp_of_one_le`, `ansari_necessary_lp`,
    `ansari_necessary_c0_of_one_le`, `ansari_necessary_c0`.
  - Proposition 2.10 (`\label{c0 necessary theorem}`, `main.tex:354-356`):
    `stronglyHypercyclic_iInf_not_summable_lp`, `stronglyHypercyclic_pos_limsup_iInf_c0`,
    `exists_pos_freq_le_iInf`.
  - Proposition 2.11 (`\label{sufficent for SH}`, `main.tex:422-429`):
    `stronglyHypercyclic_sufficient_c0`, `stronglyHypercyclic_sufficient_lp`.
  - Theorem 2.12 (`\label{diamond example}`, `main.tex:461-463`, proof `main.tex:465-525`):
    `not_exists_literal_diamond_example`,
    `dyadicWeight_stronglyHypercyclic_not_ultraHypercyclic_not_mixing`,
    `stronglyHypercyclic_not_ultraHypercyclic_not_mixing_example`,
    `dyadic_sqrt_choice_erratum`.
-/

@[expose] public section

open Filter Topology
open scoped ENNReal ZeroAtInfty

namespace Papers.arxiv_2312_02899

open SequenceSpace

/-! ### Strong Hypercyclicity Characterization -/

section StrongHypercyclicityCharacterization

/-- On `C₀(ℕ, 𝕜)`, a surjective weighted backward shift `B_w` (given `0 < ⨅ m, w (m + 1)`) is
strongly hypercyclic iff every nonzero `x : C₀(ℕ, 𝕜)` admits a strictly increasing sequence
`(n k)` of positive integers with `(S_w ^ n k) x → 0`. -/
theorem stronglyHypercyclic_iff_of_surj_c0 {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → ℝ)
    (hw_pos : ∀ m : ℕ, 0 < w (m + 1)) (hw_bdd : BddAbove (Set.range fun m : ℕ ↦ w (m + 1)))
    (hw_lb : 0 < ⨅ m : ℕ, w (m + 1)) :
    Dynamics.IsStronglyHypercyclic (c0UniBackwardShiftCLM (𝕜 := 𝕜) w hw_pos hw_bdd) ↔
      ∀ x : C₀(ℕ, 𝕜), x ≠ 0 → ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k : ℕ, 0 < n k) ∧
        Tendsto (fun k : ℕ ↦ (c0UniForwardShiftCLM w hw_lb ^ n k) x) atTop (𝓝 0) :=
  isStronglyHypercyclic_c0UniBackwardShiftCLM_iff_of_surj w hw_pos hw_bdd hw_lb

/-- On `ℓ^p(ℕ, 𝕜)` (`1 ≤ p < ∞`), a surjective weighted backward shift `B_w` (given
`0 < ⨅ m, w (m + 1)`) is strongly hypercyclic iff every nonzero `x` admits a strictly increasing
sequence `(n k)` of positive integers with `(S_w ^ n k) x → 0`. -/
theorem stronglyHypercyclic_iff_of_surj_lp {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (w : ℕ → ℝ) (hw_pos : ∀ m : ℕ, 0 < w (m + 1))
    (hw_bdd : BddAbove (Set.range fun m : ℕ ↦ w (m + 1))) (hw_lb : 0 < ⨅ m : ℕ, w (m + 1)) :
    Dynamics.IsStronglyHypercyclic (lpUniBackwardShiftCLM (𝕜 := 𝕜) p w hw_pos hw_bdd) ↔
      ∀ x : lp (fun _ : ℕ ↦ 𝕜) p, x ≠ 0 → ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k : ℕ, 0 < n k) ∧
        Tendsto (fun k : ℕ ↦ (lpUniForwardShiftCLM p w hw_lb ^ n k) x) atTop (𝓝 0) :=
  isStronglyHypercyclic_lpUniBackwardShiftCLM_iff_of_surj p hp w hw_pos hw_bdd hw_lb

/-- Unconditional strong hypercyclicity characterization on `C₀(ℕ, 𝕜)`: `B_w` is strongly
hypercyclic iff `0 < ⨅ m, w (m + 1)` and every nonzero `x` satisfies `(S_w ^ n k) x → 0` for
some strictly increasing positive integer sequence `(n k)`. -/
theorem stronglyHypercyclic_iff_c0 {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → ℝ)
    (hw_pos : ∀ m : ℕ, 0 < w (m + 1)) (hw_bdd : BddAbove (Set.range fun m : ℕ ↦ w (m + 1))) :
    Dynamics.IsStronglyHypercyclic (c0UniBackwardShiftCLM (𝕜 := 𝕜) w hw_pos hw_bdd) ↔
      ∃ hw_lb : 0 < ⨅ m : ℕ, w (m + 1), ∀ x : C₀(ℕ, 𝕜), x ≠ 0 →
        ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k : ℕ, 0 < n k) ∧
          Tendsto (fun k : ℕ ↦ (c0UniForwardShiftCLM w hw_lb ^ n k) x) atTop (𝓝 0) :=
  isStronglyHypercyclic_c0UniBackwardShiftCLM_iff w hw_pos hw_bdd

/-- Unconditional strong hypercyclicity characterization on `ℓ^p(ℕ, 𝕜)` (`1 ≤ p < ∞`): `B_w` is
strongly hypercyclic iff `0 < ⨅ m, w (m + 1)` and every nonzero `x` satisfies `(S_w ^ n k) x → 0`
for some strictly increasing positive integer sequence `(n k)`. -/
theorem stronglyHypercyclic_iff_lp {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (w : ℕ → ℝ) (hw_pos : ∀ m : ℕ, 0 < w (m + 1))
    (hw_bdd : BddAbove (Set.range fun m : ℕ ↦ w (m + 1))) :
    Dynamics.IsStronglyHypercyclic (lpUniBackwardShiftCLM (𝕜 := 𝕜) p w hw_pos hw_bdd) ↔
      ∃ hw_lb : 0 < ⨅ m : ℕ, w (m + 1), ∀ x : lp (fun _ : ℕ ↦ 𝕜) p, x ≠ 0 →
        ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ k : ℕ, 0 < n k) ∧
          Tendsto (fun k : ℕ ↦ (lpUniForwardShiftCLM p w hw_lb ^ n k) x) atTop (𝓝 0) :=
  isStronglyHypercyclic_lpUniBackwardShiftCLM_iff p hp w hw_pos hw_bdd

end StrongHypercyclicityCharacterization

/-! ### Necessary and Sufficient Weight Conditions -/

section NecessaryAndSufficientConditions

/-- General positive-index form of Ansari's necessary condition on `ℓ^p(ℕ, 𝕜)` (`1 ≤ p < ∞`): if
`B_w` is strongly hypercyclic, then for every sequence `(i n)` with `∀ n, 1 ≤ i n`, the series
`∑ n, blockProd w (i n) (n + 1) ^ p.toReal` diverges. -/
theorem ansari_necessary_lp_of_one_le {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (w : ℕ → ℝ) (hw_pos : ∀ m : ℕ, 0 < w (m + 1))
    (hw_bdd : BddAbove (Set.range fun m : ℕ ↦ w (m + 1)))
    (hSH : Dynamics.IsStronglyHypercyclic (lpUniBackwardShiftCLM (𝕜 := 𝕜) p w hw_pos hw_bdd))
    (i : ℕ → ℕ) (hi_pos : ∀ n : ℕ, 1 ≤ i n) :
    ¬ Summable (fun n : ℕ ↦ blockProd w (i n) (n + 1) ^ p.toReal) :=
  not_summable_blockProd_seq_of_isStronglyHypercyclic_lp p hp w hw_pos hw_bdd hSH i hi_pos

/-- Ansari's necessary condition on `ℓ^p(ℕ, 𝕜)` (`1 ≤ p < ∞`): if `B_w` is strongly hypercyclic,
then for every strictly increasing sequence `(i n)` of positive integers,
`∑ n, blockProd w (i n) (n + 1) ^ p.toReal` diverges. -/
theorem ansari_necessary_lp {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (w : ℕ → ℝ) (hw_pos : ∀ m : ℕ, 0 < w (m + 1))
    (hw_bdd : BddAbove (Set.range fun m : ℕ ↦ w (m + 1)))
    (hSH : Dynamics.IsStronglyHypercyclic (lpUniBackwardShiftCLM (𝕜 := 𝕜) p w hw_pos hw_bdd))
    (i : ℕ → ℕ) (hi_mono : StrictMono i) (hi_pos : ∀ n : ℕ, 1 ≤ i n) :
    ¬ Summable (fun n : ℕ ↦ blockProd w (i n) (n + 1) ^ p.toReal) :=
  ansari_necessary_lp_of_one_le p hp w hw_pos hw_bdd hSH i
    fun n ↦ (hi_pos 0).trans (hi_mono.monotone (Nat.zero_le n))

/-- General positive-index form of Ansari's necessary condition on `C₀(ℕ, 𝕜)`: if `B_w` is
strongly hypercyclic, then for every sequence `(i n)` with `∀ n, 1 ≤ i n`,
`blockProd w (i n) (n + 1)` does not converge to `0`. -/
theorem ansari_necessary_c0_of_one_le {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → ℝ)
    (hw_pos : ∀ m : ℕ, 0 < w (m + 1)) (hw_bdd : BddAbove (Set.range fun m : ℕ ↦ w (m + 1)))
    (hSH : Dynamics.IsStronglyHypercyclic (c0UniBackwardShiftCLM (𝕜 := 𝕜) w hw_pos hw_bdd))
    (i : ℕ → ℕ) (hi_pos : ∀ n : ℕ, 1 ≤ i n) :
    ¬ Tendsto (fun n : ℕ ↦ blockProd w (i n) (n + 1)) atTop (𝓝 0) :=
  not_tendsto_zero_blockProd_seq_of_isStronglyHypercyclic_c0 w hw_pos hw_bdd hSH i hi_pos

/-- Ansari's necessary condition on `C₀(ℕ, 𝕜)`: if `B_w` is strongly hypercyclic, then for every
strictly increasing sequence `(i n)` of positive integers, `blockProd w (i n) (n + 1)` does not
converge to `0`. -/
theorem ansari_necessary_c0 {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → ℝ)
    (hw_pos : ∀ m : ℕ, 0 < w (m + 1)) (hw_bdd : BddAbove (Set.range fun m : ℕ ↦ w (m + 1)))
    (hSH : Dynamics.IsStronglyHypercyclic (c0UniBackwardShiftCLM (𝕜 := 𝕜) w hw_pos hw_bdd))
    (i : ℕ → ℕ) (hi_mono : StrictMono i) (hi_pos : ∀ n : ℕ, 1 ≤ i n) :
    ¬ Tendsto (fun n : ℕ ↦ blockProd w (i n) (n + 1)) atTop (𝓝 0) :=
  ansari_necessary_c0_of_one_le w hw_pos hw_bdd hSH i
    fun n ↦ (hi_pos 0).trans (hi_mono.monotone (Nat.zero_le n))

/-- Necessary infimum-series condition for strong hypercyclicity on `ℓ^p(ℕ, 𝕜)` (`1 ≤ p < ∞`):
if `B_w` is strongly hypercyclic, then `∑ n, (⨅ i, blockProd w (i + 1) (n + 1)) ^ p.toReal`
diverges. -/
theorem stronglyHypercyclic_iInf_not_summable_lp {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) (w : ℕ → ℝ) (hw_pos : ∀ m : ℕ, 0 < w (m + 1))
    (hw_bdd : BddAbove (Set.range fun m : ℕ ↦ w (m + 1)))
    (hSH : Dynamics.IsStronglyHypercyclic (lpUniBackwardShiftCLM (𝕜 := 𝕜) p w hw_pos hw_bdd)) :
    ¬ Summable (fun n : ℕ ↦ (⨅ i : ℕ, blockProd w (i + 1) (n + 1)) ^ p.toReal) :=
  not_summable_iInf_blockProd_of_isStronglyHypercyclic_lp p hp w hw_pos hw_bdd hSH

/-- Necessary infimum-`limsup` condition for strong hypercyclicity on `C₀(ℕ, 𝕜)`: if `B_w` is
strongly hypercyclic, then `0 < Filter.limsup (fun n ↦ (⨅ i, blockProd w (i + 1) (n + 1) : EReal))
Filter.atTop`. -/
theorem stronglyHypercyclic_pos_limsup_iInf_c0 {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → ℝ)
    (hw_pos : ∀ m : ℕ, 0 < w (m + 1)) (hw_bdd : BddAbove (Set.range fun m : ℕ ↦ w (m + 1)))
    (hSH : Dynamics.IsStronglyHypercyclic (c0UniBackwardShiftCLM (𝕜 := 𝕜) w hw_pos hw_bdd)) :
    0 < Filter.limsup (fun n : ℕ ↦ ((⨅ i : ℕ, blockProd w (i + 1) (n + 1) : ℝ) : EReal))
      Filter.atTop :=
  pos_limsup_iInf_blockProd_of_isStronglyHypercyclic_c0 w hw_pos hw_bdd hSH

/-- Guarded `EReal` limit-superior characterization:
`0 < Filter.limsup (fun n ↦ (⨅ i, blockProd w (i + 1) (n + 1) : EReal)) Filter.atTop` holds iff
there exists `c > 0` such that `c ≤ ⨅ i, blockProd w (i + 1) (n + 1)` frequently as `n → ∞`. -/
theorem exists_pos_freq_le_iInf (w : ℕ → ℝ) :
    0 < Filter.limsup (fun n : ℕ ↦ ((⨅ i : ℕ, blockProd w (i + 1) (n + 1) : ℝ) : EReal))
        Filter.atTop ↔
      ∃ c : ℝ, 0 < c ∧ ∃ᶠ n : ℕ in Filter.atTop, c ≤ ⨅ i : ℕ, blockProd w (i + 1) (n + 1) :=
  pos_limsup_ereal_ofReal_iff (fun n : ℕ ↦ ⨅ i : ℕ, blockProd w (i + 1) (n + 1))

/-- Sufficient condition for strong hypercyclicity on `C₀(ℕ, 𝕜)`: if `f : (0, a) → (0, ∞)`
satisfies `f ε → ∞` as `ε → 0⁺` and every `ε ∈ (0, a)` and `N` admit `n > 0` with
`f ε < blockProd w i n` for `1 ≤ i ≤ N` and `ε < blockProd w i n` for all `i ≥ 1`, then `B_w` is
strongly hypercyclic. -/
theorem stronglyHypercyclic_sufficient_c0 {𝕜 : Type*} [RCLike 𝕜] (w : ℕ → ℝ)
    (hw_pos : ∀ m : ℕ, 0 < w (m + 1)) (hw_bdd : BddAbove (Set.range fun m : ℕ ↦ w (m + 1)))
    {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} (hf_pos : ∀ ε ∈ Set.Ioo 0 a, 0 < f ε)
    (hf_tendsto : Tendsto f (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop)
    (hcond : ∀ ε ∈ Set.Ioo 0 a, ∀ N : ℕ, ∃ n : ℕ, 0 < n ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ N → f ε < blockProd w i n) ∧
      (∀ i : ℕ, 1 ≤ i → ε < blockProd w i n)) :
    Dynamics.IsStronglyHypercyclic (c0UniBackwardShiftCLM (𝕜 := 𝕜) w hw_pos hw_bdd) :=
  isStronglyHypercyclic_c0UniBackwardShiftCLM_of_forall_lt w hw_pos hw_bdd ha hf_pos hf_tendsto
    hcond

/-- Sufficient condition for strong hypercyclicity on `ℓ^p(ℕ, 𝕜)` (`1 ≤ p < ∞`): if
`f : (0, a) → (0, ∞)` satisfies `f ε → ∞` as `ε → 0⁺` and every `ε ∈ (0, a)` and `N` admit
`n > 0` with `f ε < blockProd w i n` for `1 ≤ i ≤ N` and `ε < blockProd w i n` for all `i ≥ 1`,
then `B_w` is strongly hypercyclic. -/
theorem stronglyHypercyclic_sufficient_lp {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) (w : ℕ → ℝ) (hw_pos : ∀ m : ℕ, 0 < w (m + 1))
    (hw_bdd : BddAbove (Set.range fun m : ℕ ↦ w (m + 1))) {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf_pos : ∀ ε ∈ Set.Ioo 0 a, 0 < f ε)
    (hf_tendsto : Tendsto f (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop)
    (hcond : ∀ ε ∈ Set.Ioo 0 a, ∀ N : ℕ, ∃ n : ℕ, 0 < n ∧
      (∀ i : ℕ, 1 ≤ i → i ≤ N → f ε < blockProd w i n) ∧
      (∀ i : ℕ, 1 ≤ i → ε < blockProd w i n)) :
    Dynamics.IsStronglyHypercyclic (lpUniBackwardShiftCLM (𝕜 := 𝕜) p w hw_pos hw_bdd) :=
  isStronglyHypercyclic_lpUniBackwardShiftCLM_of_forall_lt p hp w hw_pos hw_bdd ha hf_pos hf_tendsto
    hcond

end NecessaryAndSufficientConditions

/-! ### Separating Example, Literal Disproof, and Errata Witnesses -/

section SeparatingExample

private theorem four_inv_le_iInf_blockProd_dyadicWeight_four_pow (m : ℕ) :
    (4⁻¹ : ℝ) ≤ ⨅ i : ℕ, blockProd dyadicWeight (i + 1) (4 ^ m) := by
  refine le_ciInf fun i ↦ ?_
  have h4pos : 0 < 4 ^ m := pow_pos (by norm_num) m
  let q : ℕ := i / 4 ^ m
  have hdiv_mod : 4 ^ m * q + i % 4 ^ m = i := Nat.div_add_mod i (4 ^ m)
  have hmod_lt : i % 4 ^ m < 4 ^ m := Nat.mod_lt i h4pos
  have hj1 : 4 ^ m * (q + 1 - 1) + 1 ≤ i + 1 := by
    rw [Nat.add_sub_cancel]
    omega
  have hj2 : i + 1 ≤ 4 ^ m * (q + 1) := by
    rw [mul_add, mul_one]
    omega
  have hprod := blockProd_dyadicWeight_four_pow (m := m) (i := q + 1) (k := 1) (j := i + 1)
    (Nat.succ_pos q) le_rfl hj1 hj2
  rw [mul_one] at hprod
  rw [hprod, blockProd_one]
  exact four_inv_le_dyadicWeight q

private theorem lt_four_pow (m : ℕ) : m < 4 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hpos : 1 ≤ 4 ^ m := Nat.one_le_pow m 4 (by norm_num)
    rw [pow_succ']
    omega

/-- Formal disproof of the contradictory literal text stating that there exists an ultra
hypercyclic weighted backward shift on `C₀(ℕ, ℂ)` and `ℓ^p(ℕ, ℂ)` (`1 ≤ p < ∞`) which is strongly
hypercyclic but neither ultra hypercyclic nor topologically mixing. -/
theorem not_exists_literal_diamond_example :
    ¬ ∃ (w : ℕ → ℝ) (hw_pos : ∀ n : ℕ, 0 < w (n + 1))
        (hw_bdd : BddAbove (Set.range fun n : ℕ ↦ w (n + 1))),
      let B₀ := c0UniBackwardShiftCLM (𝕜 := ℂ) w hw_pos hw_bdd
      (Dynamics.IsUltraHypercyclic B₀ ∧ Dynamics.IsStronglyHypercyclic B₀ ∧
        ¬ Dynamics.IsUltraHypercyclic B₀ ∧ ¬ Dynamics.IsTopologicallyMixing ⇑B₀) ∧
      (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ⊤ →
        let Bp := lpUniBackwardShiftCLM (𝕜 := ℂ) p w hw_pos hw_bdd
        Dynamics.IsUltraHypercyclic Bp ∧ Dynamics.IsStronglyHypercyclic Bp ∧
          ¬ Dynamics.IsUltraHypercyclic Bp ∧ ¬ Dynamics.IsTopologicallyMixing ⇑Bp) := by
  rintro ⟨w, hw_pos, hw_bdd, h0, hlp⟩
  exact h0.2.2.1 h0.1

/-- Complete dynamical realization of `dyadicWeight` on `C₀(ℕ, 𝕜)` and `ℓ^p(ℕ, 𝕜)` (`1 ≤ p < ∞`)
for every `[RCLike 𝕜]`: both shifts are surjective, strongly hypercyclic, hypercyclic, and
topologically transitive, yet neither ultra hypercyclic, hypermixing, topologically mixing, nor
supermixing; furthermore `dyadicWeight` directly satisfies the necessary infimum divergence and
limit-superior positivity conclusions. -/
theorem dyadicWeight_stronglyHypercyclic_not_ultraHypercyclic_not_mixing (𝕜 : Type*) [RCLike 𝕜]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    let B₀ := c0UniBackwardShiftCLM (𝕜 := 𝕜) dyadicWeight dyadicWeight_pos bddAbove_dyadicWeight
    let Bp := lpUniBackwardShiftCLM (𝕜 := 𝕜) p dyadicWeight dyadicWeight_pos bddAbove_dyadicWeight
    Nontrivial C₀(ℕ, 𝕜) ∧ Nontrivial (lp (fun _ : ℕ ↦ 𝕜) p) ∧
      Function.Surjective B₀ ∧
      Dynamics.IsStronglyHypercyclic B₀ ∧
      Dynamics.IsHypercyclic B₀ ∧
      Dynamics.IsTopologicallyTransitive ⇑B₀ ∧
      ¬ Dynamics.IsUltraHypercyclic B₀ ∧
      ¬ Dynamics.IsHypermixing B₀ ∧
      ¬ Dynamics.IsTopologicallyMixing ⇑B₀ ∧
      ¬ Dynamics.IsSupermixing B₀ ∧
      Function.Surjective Bp ∧
      Dynamics.IsStronglyHypercyclic Bp ∧
      Dynamics.IsHypercyclic Bp ∧
      Dynamics.IsTopologicallyTransitive ⇑Bp ∧
      ¬ Dynamics.IsUltraHypercyclic Bp ∧
      ¬ Dynamics.IsHypermixing Bp ∧
      ¬ Dynamics.IsTopologicallyMixing ⇑Bp ∧
      ¬ Dynamics.IsSupermixing Bp ∧
      ¬ Summable (fun n : ℕ ↦ (⨅ i : ℕ, blockProd dyadicWeight (i + 1) (n + 1)) ^ p.toReal) ∧
      0 < Filter.limsup
        (fun n : ℕ ↦ ((⨅ i : ℕ, blockProd dyadicWeight (i + 1) (n + 1) : ℝ) : EReal))
        Filter.atTop := by
  dsimp only
  let B₀ := c0UniBackwardShiftCLM (𝕜 := 𝕜) dyadicWeight dyadicWeight_pos bddAbove_dyadicWeight
  let Bp := lpUniBackwardShiftCLM (𝕜 := 𝕜) p dyadicWeight dyadicWeight_pos bddAbove_dyadicWeight
  obtain ⟨hf_tendsto, hf_pos, hcond⟩ := dyadicWeight_sufficient_SH
  have hSH₀ : Dynamics.IsStronglyHypercyclic B₀ :=
    stronglyHypercyclic_sufficient_c0 dyadicWeight dyadicWeight_pos bddAbove_dyadicWeight
      (by norm_num : (0 : ℝ) < 1 / 4) hf_pos hf_tendsto hcond
  have hSHp : Dynamics.IsStronglyHypercyclic Bp :=
    stronglyHypercyclic_sufficient_lp p hp dyadicWeight dyadicWeight_pos bddAbove_dyadicWeight
      (by norm_num : (0 : ℝ) < 1 / 4) hf_pos hf_tendsto hcond
  have hHC₀ : Dynamics.IsHypercyclic B₀ :=
    isStronglyHypercyclic_implies_hypercyclic_frechet hSH₀
  have hTT₀ : Dynamics.IsTopologicallyTransitive ⇑B₀ :=
    (birkhoff_transitivity_frechet B₀).mp hHC₀
  have hHCp : Dynamics.IsHypercyclic Bp := by
    have := separableSpace_lp_nat 𝕜 p hp
    exact isStronglyHypercyclic_implies_hypercyclic_frechet hSHp
  have hTTp : Dynamics.IsTopologicallyTransitive ⇑Bp := by
    have := separableSpace_lp_nat 𝕜 p hp
    exact (birkhoff_transitivity_frechet Bp).mp hHCp
  have hnUH₀ : ¬ Dynamics.IsUltraHypercyclic B₀ := by
    intro hUH
    obtain ⟨_, n, _, _, hlim, hinf⟩ :=
      (isUltraHypercyclic_c0UniBackwardShiftCLM_iff dyadicWeight dyadicWeight_pos
        bddAbove_dyadicWeight).mp hUH
    exact not_pos_iInf_blockProd_dyadicWeight n hlim hinf
  have hnUHp : ¬ Dynamics.IsUltraHypercyclic Bp := by
    intro hUH
    obtain ⟨_, n, _, _, hlim, hinf⟩ :=
      (isUltraHypercyclic_lpUniBackwardShiftCLM_iff p hp dyadicWeight dyadicWeight_pos
        bddAbove_dyadicWeight).mp hUH
    exact not_pos_iInf_blockProd_dyadicWeight n hlim hinf
  have hnMix₀ : ¬ Dynamics.IsTopologicallyMixing ⇑B₀ := fun hMix ↦
    not_tendsto_blockProd_dyadicWeight
      (tendsto_blockProd_of_isTopologicallyMixing_c0 dyadicWeight dyadicWeight_pos
        bddAbove_dyadicWeight hMix)
  have hnMixp : ¬ Dynamics.IsTopologicallyMixing ⇑Bp := fun hMix ↦
    not_tendsto_blockProd_dyadicWeight
      (tendsto_blockProd_of_isTopologicallyMixing_lp p dyadicWeight dyadicWeight_pos
        bddAbove_dyadicWeight hMix)
  have hfreq :
      Filter.Frequently
        (fun n : ℕ ↦ (4⁻¹ : ℝ) ≤ ⨅ i : ℕ, blockProd dyadicWeight (i + 1) (n + 1))
        Filter.atTop := by
    refine Filter.frequently_atTop.mpr fun N ↦ ?_
    have hN_lt : N < 4 ^ N := lt_four_pow N
    have h4_pos : 1 ≤ 4 ^ N := Nat.one_le_pow N 4 (by norm_num)
    refine ⟨4 ^ N - 1, by omega, ?_⟩
    rw [Nat.sub_add_cancel h4_pos]
    exact four_inv_le_iInf_blockProd_dyadicWeight_four_pow N
  have hlimsup :
      0 < Filter.limsup
        (fun n : ℕ ↦ ((⨅ i : ℕ, blockProd dyadicWeight (i + 1) (n + 1) : ℝ) : EReal))
        Filter.atTop :=
    (exists_pos_freq_le_iInf dyadicWeight).mpr ⟨4⁻¹, by norm_num, hfreq⟩
  have hnotSum :
      ¬ Summable (fun n : ℕ ↦ (⨅ i : ℕ, blockProd dyadicWeight (i + 1) (n + 1)) ^ p.toReal) := by
    intro hsum
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
    have hc_pos : (0 : ℝ) < (4⁻¹ : ℝ) ^ p.toReal := Real.rpow_pos_of_pos (by norm_num) _
    have hlim0 := hsum.tendsto_atTop_zero
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hlim0.eventually (gt_mem_nhds hc_pos))
    obtain ⟨n, hnM, hn_ge⟩ := Filter.frequently_atTop.mp hfreq M
    have hpow_le :
        (4⁻¹ : ℝ) ^ p.toReal ≤ (⨅ i : ℕ, blockProd dyadicWeight (i + 1) (n + 1)) ^ p.toReal :=
      Real.rpow_le_rpow (by norm_num) hn_ge hp_pos.le
    exact hpow_le.not_gt (hM n hnM)
  exact ⟨c0_nat_nontrivial 𝕜, lp_nat_nontrivial 𝕜 p,
    hSH₀.surjective, hSH₀, hHC₀, hTT₀, hnUH₀,
    fun hHM ↦ hnUH₀ hHM.isUltraHypercyclic, hnMix₀,
    fun hSM ↦ hnMix₀ hSM.isTopologicallyMixing,
    hSHp.surjective, hSHp, hHCp, hTTp, hnUHp,
    fun hHM ↦ hnUHp hHM.isUltraHypercyclic, hnMixp,
    fun hSM ↦ hnMixp hSM.isTopologicallyMixing,
    hnotSum, hlimsup⟩

/-- Repaired existential separation theorem over `ℂ`: there exists a single positive bounded
weight sequence `w` whose unilateral weighted backward shift is surjective and strongly
hypercyclic, yet neither ultra hypercyclic nor topologically mixing, simultaneously on `C₀(ℕ, ℂ)`
and on `ℓ^p(ℕ, ℂ)` for all `1 ≤ p < ∞`. -/
theorem stronglyHypercyclic_not_ultraHypercyclic_not_mixing_example :
    ∃ (w : ℕ → ℝ) (hw_pos : ∀ n : ℕ, 0 < w (n + 1))
        (hw_bdd : BddAbove (Set.range fun n : ℕ ↦ w (n + 1))),
      let B₀ := c0UniBackwardShiftCLM (𝕜 := ℂ) w hw_pos hw_bdd
      (Function.Surjective B₀ ∧ Dynamics.IsStronglyHypercyclic B₀ ∧
        ¬ Dynamics.IsUltraHypercyclic B₀ ∧ ¬ Dynamics.IsTopologicallyMixing ⇑B₀) ∧
      (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ⊤ →
        let Bp := lpUniBackwardShiftCLM (𝕜 := ℂ) p w hw_pos hw_bdd
        Function.Surjective Bp ∧ Dynamics.IsStronglyHypercyclic Bp ∧
          ¬ Dynamics.IsUltraHypercyclic Bp ∧ ¬ Dynamics.IsTopologicallyMixing ⇑Bp) := by
  refine ⟨dyadicWeight, dyadicWeight_pos, bddAbove_dyadicWeight, ?_, ?_⟩
  · have h1 := dyadicWeight_stronglyHypercyclic_not_ultraHypercyclic_not_mixing ℂ 1 (by simp)
    exact ⟨h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.1⟩
  · intro p _ hp
    have hp_res := dyadicWeight_stronglyHypercyclic_not_ultraHypercyclic_not_mixing ℂ p hp
    exact ⟨hp_res.2.2.2.2.2.2.2.2.2.2.1,
      hp_res.2.2.2.2.2.2.2.2.2.2.2.1,
      hp_res.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hp_res.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩

/-- Separation on a nontrivial separable complex Fréchet space: there exists a continuous linear
operator on a nontrivial separable Fréchet space over `ℂ` that is strongly hypercyclic but not
ultra hypercyclic. -/
theorem exists_stronglyHypercyclic_not_ultraHypercyclic_complex :
    ∃ (X : Type) (_ : Nontrivial X) (_ : AddCommGroup X) (_ : Module ℂ X)
      (_ : UniformSpace X) (_ : IsFrechetSpace ℂ X)
      (_ : TopologicalSpace.SeparableSpace X) (T : X →L[ℂ] X),
      Dynamics.IsStronglyHypercyclic T ∧ ¬ Dynamics.IsUltraHypercyclic T := by
  have h1 := dyadicWeight_stronglyHypercyclic_not_ultraHypercyclic_not_mixing ℂ 1 (by simp)
  exact ⟨C₀(ℕ, ℂ), h1.1, inferInstance, inferInstance, inferInstance,
    inferInstance, instSeparableSpaceC0Nat ℂ,
    c0UniBackwardShiftCLM (𝕜 := ℂ) dyadicWeight dyadicWeight_pos bddAbove_dyadicWeight,
    h1.2.2.2.1, h1.2.2.2.2.2.2.1⟩

/-- Erratum witness for the dyadic index choice in the strong hypercyclicity verification for
`dyadicWeight`: `8⁻¹ ∈ (0, 1/4)`, yet there exists no positive integer `k ≥ 1` with
`2^(k - 1) ≤ (4 * √(8⁻¹))⁻¹ < 2^k`. -/
theorem dyadic_sqrt_choice_erratum :
    (8⁻¹ : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 4) ∧
      ¬ ∃ k : ℕ, 1 ≤ k ∧ (2 : ℝ) ^ (k - 1) ≤ (4 * Real.sqrt (8⁻¹ : ℝ))⁻¹ ∧
        (4 * Real.sqrt (8⁻¹ : ℝ))⁻¹ < (2 : ℝ) ^ k :=
  not_exists_pos_nat_dyadic_pow_between_sqrt

end SeparatingExample

end Papers.arxiv_2312_02899
