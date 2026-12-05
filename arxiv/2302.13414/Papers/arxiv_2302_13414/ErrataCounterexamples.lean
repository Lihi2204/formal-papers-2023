module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kristóf Bérczi, Lydia Mirabel Mendoza-Cadena, and Kitti Varga, "Newton-type algorithms for
inverse optimization II: weighted span objective", arXiv:2302.13414 (2023-02-26),
https://arxiv.org/abs/2302.13414. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2302_13414.AlgorithmClaims
public import Papers.arxiv_2302_13414.Infeasibility

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Counterexamples to Compiled-Source Discrepancies (`README.md#formalization-notes`)

Machine-checked counterexamples on genuine carriers satisfying all standing paper assumptions
(`F*` and `S \ F*` nonempty, `w > 0`, integer reciprocal weights `1 / w(s) ∈ ℕ+`, `F* ∈ ℱ`, and
`ℓ ≤ u`) witnessing the nine compiled-source mathematical discrepancies in Kristóf Bérczi, Lydia
Mirabel Mendoza-Cadena, and Kitti Varga, *Newton-type algorithms for inverse optimization II:
weighted span objective* (`arXiv:2302.13414`, 2023-02-26).

## Main declarations

- `Papers.arxiv_2302_13414.erratum_ns_cond_d_counterexample`: counterexample to the literal
  unrepaired formula `canonDev ... (m4' - m3') m3'` in Section 3.3, part (d).
- `Papers.arxiv_2302_13414.erratum_paper_specLU_counterexample`: counterexample showing that the
  literal weight-scaled `(SPEC-LU)` inequalities (`IsPaperSpecLU`, Section 3.2) neither imply
  `uout ≤ uin`/`lout ≤ lin` nor guarantee nonemptiness of `[lin, uin]`/`[lout, uout]` or
  interval invariance at initialization.
- `Papers.arxiv_2302_13414.erratum_sec31_guess_counterexample`: counterexample showing that the
  Section 3.1 coordinate bound overwriting violates `ℓ ≤ u` and that the printed interval sets
  `I_Δ` and `I_{δ+Δ}` miss the unique optimal `(Δ, δ + Δ)` by omitting outer half-lines.
- `Papers.arxiv_2302_13414.erratum_case1_eq_infeasible_counterexample`: counterexample showing
  that Case 1 of Algorithm 1 requires checking `F_i \ S₀ ≠ F* \ S₀` (returning `Infeasible` when
  equal).
- `Papers.arxiv_2302_13414.erratum_claim18_equality_counterexample`: counterexample to the
  printed equality `c(F_{i₁}) = c(F_{i₂})` in Claim 18 (`claim:inv_min_cost_span_notsamesize`,
  Appendix A.2).
- `Papers.arxiv_2302_13414.erratum_claim19_clamping_counterexample`: counterexample showing that
  Claim 19 (`claim:inv_min_cost_span_pairs_corrected_once`, Appendix A.2) requires the
  parameter-interval hypotheses `lin ≤ δ + Δ ≤ uin` and `lout ≤ Δ ≤ uout`.
- `Papers.arxiv_2302_13414.erratum_lemma7_tiebreak_counterexample`: counterexample showing that
  Lemma 7 (`lemma:step3`, Section 3.4 and Appendix A.5) requires `c_{i+1}(F_{i+1}) < c_{i+1}(F*)`.
- `Papers.arxiv_2302_13414.erratum_lemma8_proof_counterexample`: counterexample showing that
  Corollary 2 can yield `Δ' > uout` when `(S \ F*) \ S₀ = ∅`, invalidating the direct premise in
  the Appendix A.6 proof of Lemma 8.
- `Papers.arxiv_2302_13414.erratum_thm10_S0_nonempty_counterexample`: counterexamples showing
  that when `S₀ ≠ ∅`, `algoTrace` minimizes the shift `d` rather than `weightedSpan` and that
  `weightedSpan w (canonDev ... d D)` need not equal `d` even when `d = 0`.

## Source correspondence

- `main_part_2.tex`: Section 3.1 (, lines
  335–364), Section 3.2 (lines 396–398), Section 3.3
  ((d), lines 448–458), Section 3.4 (Case 1
  lines 612–625; , lines 824–830;
  , lines 846–848, 1046), Appendix A.2 (Claim 18
  , lines 1848–1857; Claim 19
  , lines 1930–1941), Appendix A.5 (lines
  2029–2046), and Appendix A.6 (, lines
  2052–2056).

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2302_13414

private lemma scaleBot_one (l : WithBot ℝ) : scaleBot 1 l = l := by
  induction l with
  | bot => rfl
  | coe a => simp

private lemma scaleTop_one (u : WithTop ℝ) : scaleTop 1 u = u := by
  induction u with
  | top => rfl
  | coe b => simp

private lemma isPaperSpecLU_of_unit {S : Type*} [Fintype S] [DecidableEq S]
    {b : SpecLUBounds S} {FStar : Finset S} (h : IsSpecLU b FStar) :
    IsPaperSpecLU b FStar (fun _ ↦ 1) := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun _ _ ↦ ?_⟩
  simp only [Finset.sup'_const, Finset.inf'_const, scaleBot_one, scaleTop_one]
  exact h.2.2.2.2

/-! ### Sections 3.1–3.3: Bound Reduction, `(SPEC-LU)`, and Feasibility Counterexamples

Source correspondence (`main_part_2.tex`):
- `erratum_ns_cond_d_counterexample`: Section 3.3,
  (d), lines 448–458.
- `erratum_paper_specLU_counterexample`: Section 3.2, `(SPEC-LU)` lines 396–398.
- `erratum_sec31_guess_counterexample`: Section 3.1, , lines 335–364. -/

section CoreErrata

/-- On `Bool` with `F* = {true}`, `ℱ = {{true}, {false}}`, `w ≡ 1`, `c(true) = 0`, `c(false) = 10`,
and unconstrained `SpecLUBounds`, both `F*` and `S \ F*` are nonempty, `IsSpecLU` and
`IsPaperSpecLU` hold, and the instance is feasible (`p = 0`) with `m3Prime = 10` and
`m4Prime = -10`, yet `canonDev ... (m4Prime - m3Prime) m3Prime` is infeasible whereas
`canonDev ... (max 0 m4Prime - min 0 m3Prime) (min 0 m3Prime)` is feasible. -/
theorem erratum_ns_cond_d_counterexample :
    let FStar : Finset Bool := {true}
    let ℱ : Set (Finset Bool) := {{true}, {false}}
    let c : Bool → ℝ := fun b ↦ if b then 0 else 10
    let w : Bool → ℝ := fun _ ↦ 1
    let b : SpecLUBounds Bool := ⟨∅, ⊥, ⊥, ⊤, ⊤⟩
    FStar.Nonempty ∧ (Finset.univ \ FStar).Nonempty ∧ HasIntReciprocalWeights w ∧
    IsSpecLU b FStar ∧ IsPaperSpecLU b FStar w ∧
    IsFeasibleProblem ℱ FStar c (b.lower FStar w) (b.upper FStar w) ∧
    m3Prime ℱ FStar c w b.S₀ = 10 ∧
    m4Prime ℱ FStar c w b.S₀ = -10 ∧
    ¬ IsFeasibleDeviation ℱ FStar c (b.lower FStar w) (b.upper FStar w)
        (canonDev FStar w (b.lower FStar w) (b.upper FStar w)
          (m4Prime ℱ FStar c w b.S₀ - m3Prime ℱ FStar c w b.S₀)
          (m3Prime ℱ FStar c w b.S₀)) ∧
    IsFeasibleDeviation ℱ FStar c (b.lower FStar w) (b.upper FStar w)
      (canonDev FStar w (b.lower FStar w) (b.upper FStar w)
        (max 0 (m4Prime ℱ FStar c w b.S₀) - min 0 (m3Prime ℱ FStar c w b.S₀))
        (min 0 (m3Prime ℱ FStar c w b.S₀))) := by
  intro FStar ℱ c w b
  have hsdiff_ft : ({false} : Finset Bool) \ {true} = {false} := by decide
  have hsdiff_tf : ({true} : Finset Bool) \ {false} = {true} := by decide
  have hm3Set_eq : m3Set ℱ FStar c w b.S₀ = {10} := by
    ext r
    rw [m3Set_def]
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨F, hF, hsub, rfl⟩
      rcases hF with rfl | rfl
      · exact absurd (fun _ h ↦ h) hsub
      · simp [mu_def, invWeightSum_def, setCost_def, hsdiff_ft, FStar, b, c, w]
    · rintro rfl
      refine ⟨{false}, by simp [ℱ], by decide, ?_⟩
      simp [mu_def, invWeightSum_def, setCost_def, hsdiff_ft, FStar, b, c, w]
  have hm4Set_eq : m4Set ℱ FStar c w b.S₀ = {-10} := by
    ext r
    rw [m4Set_def]
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨F, hF, hsub, rfl⟩
      rcases hF with rfl | rfl
      · exact absurd (fun _ h ↦ h) hsub
      · simp [mu_def, invWeightSum_def, setCost_def, hsdiff_tf, FStar, b, c, w]
    · rintro rfl
      refine ⟨{false}, by simp [ℱ], by decide, ?_⟩
      simp [mu_def, invWeightSum_def, setCost_def, hsdiff_tf, FStar, b, c, w]
  have hm3 : m3Prime ℱ FStar c w b.S₀ = 10 := by
    rw [m3Prime_eq_sInf _ _ _ _ _ (by rw [hm3Set_eq]; exact ⟨10, rfl⟩), hm3Set_eq,
      csInf_singleton]
  have hm4 : m4Prime ℱ FStar c w b.S₀ = -10 := by
    rw [m4Prime_eq_sSup _ _ _ _ _ (by rw [hm4Set_eq]; exact ⟨-10, rfl⟩), hm4Set_eq,
      csSup_singleton]
  have hspec : IsSpecLU b FStar := by simp [b]
  have hw_int : HasIntReciprocalWeights w := fun _ ↦ ⟨1, Nat.one_pos, by simp [w]⟩
  have hlow : ∀ s, b.lower FStar w s = ⊥ := fun s ↦ by
    have hs₀ : s ∉ b.S₀ := by simp [b]
    by_cases hsF : s ∈ FStar
    · rw [SpecLUBounds.lower_of_mem_FStar b FStar w hs₀ hsF]
      change scaleBot (w s)⁻¹ (⊥ : WithBot ℝ) = ⊥
      exact scaleBot_bot _
    · rw [SpecLUBounds.lower_of_notMem b FStar w hs₀ hsF]
      change scaleBot (w s)⁻¹ (⊥ : WithBot ℝ) = ⊥
      exact scaleBot_bot _
  have hupp : ∀ s, b.upper FStar w s = ⊤ := fun s ↦ by
    have hs₀ : s ∉ b.S₀ := by simp [b]
    by_cases hsF : s ∈ FStar
    · rw [SpecLUBounds.upper_of_mem_FStar b FStar w hs₀ hsF]
      change scaleTop (w s)⁻¹ (⊤ : WithTop ℝ) = ⊤
      exact scaleTop_top _
    · rw [SpecLUBounds.upper_of_notMem b FStar w hs₀ hsF]
      change scaleTop (w s)⁻¹ (⊤ : WithTop ℝ) = ⊤
      exact scaleTop_top _
  have hfeas : IsFeasibleProblem ℱ FStar c (b.lower FStar w) (b.upper FStar w) := by
    refine ⟨0, ⟨⟨by simp [ℱ, FStar], fun F hF ↦ ?_⟩, fun s ↦ ?_⟩⟩
    · rcases hF with rfl | rfl <;> simp [setCost_def, FStar, c]
    · rw [hlow s, hupp s]
      exact ⟨botLe_bot _, leTop_top _⟩
  refine ⟨by decide, by decide, hw_int, hspec, isPaperSpecLU_of_unit hspec, hfeas, hm3, hm4,
    ?_, ?_⟩
  · intro hbad
    have hopt := hbad.1.2 {false} (by simp [ℱ])
    simp only [hm3, hm4, setCost_def, Finset.sum_singleton, FStar] at hopt
    have hpt : canonDev {true} w (b.lower {true} w) (b.upper {true} w) (-10 - 10) 10 true =
        -10 := by
      rw [canonDev_of_mem w _ _ _ _ (by simp), hlow true, hupp true, clampBound_bot_top]
      norm_num [w]
    have hpf : canonDev {true} w (b.lower {true} w) (b.upper {true} w) (-10 - 10) 10 false =
        10 := by
      rw [canonDev_of_notMem w _ _ _ _ (by decide), hlow false, hupp false, clampBound_bot_top]
      norm_num [w]
    rw [hpt, hpf] at hopt
    simp only [c] at hopt
    norm_num at hopt
  · exact (lem_inv_min_cost_span_ns_cond_d hspec
      (pos_of_hasIntReciprocalWeights hw_int) rfl rfl).mp hfeas

/-- On `Fin 2` with `F* = {0}`, `ℱ = {{0}, {1}}`, `w = ![1, 1/4]`, `lin = uin = 1`, `lout = 2`,
`uout = 3`, and `c = ![2, 12]`, both `F*` and `S \ F*` are nonempty, `IsPaperSpecLU` holds, and the
bound-constrained problem is feasible (`p = ![1, 8]`), yet `IsSpecLU` fails, `(d₀, D₀) = (0, 3)`
violates `leTop (d₀ + D₀) b.uin`, and no `(δ, Δ)` satisfies `0 ≤ δ`, `inBound b.lout b.uout Δ`, and
`inBound b.lin b.uin (δ + Δ)`. -/
theorem erratum_paper_specLU_counterexample :
    let FStar : Finset (Fin 2) := {0}
    let ℱ : Set (Finset (Fin 2)) := {{0}, {1}}
    let w : Fin 2 → ℝ := ![1, (4 : ℝ)⁻¹]
    let c : Fin 2 → ℝ := ![2, 12]
    let b : SpecLUBounds (Fin 2) := ⟨∅, (1 : ℝ), (2 : ℝ), (1 : ℝ), (3 : ℝ)⟩
    let d₀ : ℝ := max (1 - 3) 0
    let D₀ : ℝ := 3
    FStar.Nonempty ∧ (Finset.univ \ FStar).Nonempty ∧ HasIntReciprocalWeights w ∧
    IsPaperSpecLU b FStar w ∧ ¬ IsSpecLU b FStar ∧
    IsFeasibleProblem ℱ FStar c (b.lower FStar w) (b.upper FStar w) ∧
    ¬ leTop (d₀ + D₀) b.uin ∧
    ¬ ∃ δ Δ : ℝ, 0 ≤ δ ∧ inBound b.lout b.uout Δ ∧ inBound b.lin b.uin (δ + Δ) := by
  intro FStar ℱ w c b d₀ D₀
  have hw_int : HasIntReciprocalWeights w := fun s ↦ by
    fin_cases s
    · exact ⟨1, Nat.one_pos, by simp [w]⟩
    · exact ⟨4, by norm_num, by simp [w]⟩
  have hp_paper : IsPaperSpecLU b FStar w := by
    refine ⟨?_, ?_, by simp [b], by simp [b], fun hF hc ↦ ?_⟩
    · rw [botLeTop_coe_coe]
    · rw [botLeTop_coe_coe]; norm_num
    · have hdiff : Finset.univ \ FStar = {1} := by decide
      have hsup : (Finset.univ \ FStar).sup' hc w = (4 : ℝ)⁻¹ := by simp [hdiff, w]
      have hinf : FStar.inf' hF w = 1 := by simp [FStar, w]
      rw [hsup, hinf]
      simp only [b, scaleBot_coe, scaleTop_coe, WithBot.coe_le_coe, WithTop.coe_le_coe]
      constructor <;> norm_num
  have hnot_spec : ¬ IsSpecLU b FStar := by
    intro h
    have h6 := h.2.2.2.2.2
    simp only [b, WithTop.coe_le_coe] at h6
    norm_num at h6
  have hfeas : IsFeasibleProblem ℱ FStar c (b.lower FStar w) (b.upper FStar w) := by
    refine ⟨![1, 8], ⟨⟨by simp [ℱ, FStar], fun F hF ↦ ?_⟩, fun s ↦ ?_⟩⟩
    · rcases hF with rfl | rfl
      · exact le_rfl
      · simp [setCost_def, FStar, c]; norm_num
    · have hs₀ : s ∉ b.S₀ := by simp [b]
      fin_cases s
      · rw [SpecLUBounds.lower_of_mem_FStar b FStar w hs₀ (by simp [FStar]),
          SpecLUBounds.upper_of_mem_FStar b FStar w hs₀ (by simp [FStar])]
        simp only [b, w, scaleBot_coe, scaleTop_coe, inBound_iff, botLe_coe, leTop_coe]
        norm_num
      · rw [SpecLUBounds.lower_of_notMem b FStar w hs₀ (by decide),
          SpecLUBounds.upper_of_notMem b FStar w hs₀ (by decide)]
        simp only [b, w, scaleBot_coe, scaleTop_coe, inBound_iff, botLe_coe, leTop_coe]
        norm_num
  have hnot_top : ¬ leTop (d₀ + D₀) b.uin := by
    intro h
    simp only [d₀, D₀, b, leTop_coe] at h
    norm_num at h
  have hno_pair :
      ¬ ∃ δ Δ : ℝ, 0 ≤ δ ∧ inBound b.lout b.uout Δ ∧ inBound b.lin b.uin (δ + Δ) := by
    rintro ⟨δ, Δ, hδ, hΔ, hsum⟩
    simp only [b, inBound_iff, botLe_coe, leTop_coe] at hΔ hsum
    linarith
  exact ⟨by decide, by decide, hw_int, hp_paper, hnot_spec, hfeas, hnot_top, hno_pair⟩

/-- On `Fin 2` with `F* = {0}`, `ℱ = {{0}, ∅}`, `w ≡ 1`, `ℓ = ![-10, 0]`, `u = ![-1, 10]`, and
`c = ![-2, 0]`, both `F*` and `S \ F*` are nonempty and `ℓ ≤ u` holds coordinatewise, yet replacing
`w(0)ℓ(0)` by `max_s w(s)ℓ(s) = 0` or `w(1)u(1)` by `min_s w(s)u(s) = -1` violates `botLeTop`, and
every `IsOptimalDeviation` vector `p` has `min_s w(s)p(s) ∉ [0, 10]` and
`max_s w(s)p(s) ∉ [-10, -1]`. -/
theorem erratum_sec31_guess_counterexample :
    let FStar : Finset (Fin 2) := {0}
    let ℱ : Set (Finset (Fin 2)) := {{0}, ∅}
    let w : Fin 2 → ℝ := fun _ ↦ 1
    let ℓ : Fin 2 → WithBot ℝ := ![((-10 : ℝ) : WithBot ℝ), ((0 : ℝ) : WithBot ℝ)]
    let u : Fin 2 → WithTop ℝ := ![((-1 : ℝ) : WithTop ℝ), ((10 : ℝ) : WithTop ℝ)]
    let c : Fin 2 → ℝ := ![-2, 0]
    let pStar := canonDev FStar w ℓ u 1 (-1)
    FStar.Nonempty ∧ (Finset.univ \ FStar).Nonempty ∧ HasIntReciprocalWeights w ∧
    (∀ s, botLeTop (ℓ s) (u s)) ∧ FStar ∈ ℱ ∧
    ¬ botLeTop ((0 : ℝ) : WithBot ℝ) (scaleTop (w 0) (u 0)) ∧
    ¬ botLeTop (scaleBot (w 1) (ℓ 1)) ((-1 : ℝ) : WithTop ℝ) ∧
    IsOptimalDeviation ℱ FStar c w ℓ u pStar ∧
    (∀ p, IsOptimalDeviation ℱ FStar c w ℓ u p →
      Finset.univ.inf' Finset.univ_nonempty (fun s ↦ w s * p s) ∉
        Set.Icc (w 1 * 0) (w 1 * 10) ∧
      Finset.univ.sup' Finset.univ_nonempty (fun s ↦ w s * p s) ∉
        Set.Icc (w 0 * (-10)) (w 0 * (-1))) := by
  intro FStar ℱ w ℓ u c pStar
  have hw_int : HasIntReciprocalWeights w := fun _ ↦ ⟨1, Nat.one_pos, by simp [w]⟩
  have hlu : ∀ s, botLeTop (ℓ s) (u s) := fun s ↦ by
    fin_cases s
    · change botLeTop ((-10 : ℝ) : WithBot ℝ) ((-1 : ℝ) : WithTop ℝ)
      rw [botLeTop_coe_coe]
      norm_num
    · change botLeTop ((0 : ℝ) : WithBot ℝ) ((10 : ℝ) : WithTop ℝ)
      rw [botLeTop_coe_coe]
      norm_num
  have hpStar_val : pStar 0 = -1 ∧ pStar 1 = 0 := by
    constructor
    · dsimp only [pStar]
      rw [canonDev_of_mem w ℓ u 1 (-1) (by simp [FStar])]
      change clampBound ((-10 : ℝ) : WithBot ℝ) ((-1 : ℝ) : WithTop ℝ) ((1 + -1) / 1) = -1
      rw [clampBound_coe_coe]
      norm_num
    · dsimp only [pStar]
      rw [canonDev_of_notMem w ℓ u 1 (-1) (by decide)]
      change clampBound ((0 : ℝ) : WithBot ℝ) ((10 : ℝ) : WithTop ℝ) ((-1 : ℝ) / 1) = 0
      rw [clampBound_coe_coe]
      norm_num
  have hpStar_feas : IsFeasibleDeviation ℱ FStar c ℓ u pStar := by
    refine ⟨⟨by simp [ℱ, FStar], fun F hF ↦ ?_⟩, fun s ↦ ?_⟩
    · rcases hF with rfl | rfl
      · exact le_rfl
      · simp [setCost_def, FStar, hpStar_val.1, c]
    · fin_cases s
      · change inBound ((-10 : ℝ) : WithBot ℝ) ((-1 : ℝ) : WithTop ℝ) (pStar 0)
        rw [hpStar_val.1, inBound_iff, botLe_coe, leTop_coe]
        norm_num
      · change inBound ((0 : ℝ) : WithBot ℝ) ((10 : ℝ) : WithTop ℝ) (pStar 1)
        rw [hpStar_val.2, inBound_iff, botLe_coe, leTop_coe]
        norm_num
  have hpStar_span : weightedSpan w pStar = 1 := by
    have hinf : Finset.univ.inf' Finset.univ_nonempty (fun s ↦ w s * pStar s) = -1 := by
      refine le_antisymm ?_ (Finset.le_inf' Finset.univ_nonempty _ fun s _ ↦ ?_)
      · exact (Finset.inf'_le (fun s ↦ w s * pStar s) (Finset.mem_univ 0)).trans_eq
          (by simp [w, hpStar_val.1])
      · fin_cases s <;> simp [w, hpStar_val.1, hpStar_val.2]
    have hsup : Finset.univ.sup' Finset.univ_nonempty (fun s ↦ w s * pStar s) = 0 := by
      refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun s _ ↦ ?_) ?_
      · fin_cases s <;> simp [w, hpStar_val.1, hpStar_val.2]
      · exact (by simp [w, hpStar_val.2] : (0 : ℝ) = w 1 * pStar 1).le.trans
          (Finset.le_sup' (fun s ↦ w s * pStar s) (Finset.mem_univ 1))
    rw [weightedSpan_def, hsup, hinf]
    norm_num
  have hpStar_opt : IsOptimalDeviation ℱ FStar c w ℓ u pStar := by
    refine ⟨hpStar_feas, fun q hq ↦ hpStar_span.le.trans ?_⟩
    have hq0 : q 0 ≤ -1 := (leTop_coe _ _).mp (hq.2 0).2
    have hq1 : 0 ≤ q 1 := (botLe_coe _ _).mp (hq.2 1).1
    have hlb := sub_le_weightedSpan w q 1 0
    simp only [w, one_mul] at hlb
    linarith
  refine ⟨by decide, by decide, hw_int, hlu, by simp [ℱ, FStar], ?_, ?_, hpStar_opt,
    fun q hq ↦ ?_⟩
  · change ¬ botLeTop ((0 : ℝ) : WithBot ℝ) (scaleTop (w 0) ((-1 : ℝ) : WithTop ℝ))
    rw [scaleTop_coe, botLeTop_coe_coe]
    simp [w]
  · change ¬ botLeTop (scaleBot (w 1) ((0 : ℝ) : WithBot ℝ)) ((-1 : ℝ) : WithTop ℝ)
    rw [scaleBot_coe, botLeTop_coe_coe]
    simp [w]
  · have hq0 : q 0 ≤ -1 := (leTop_coe _ _).mp (hq.1.2 0).2
    have hq1 : 0 ≤ q 1 := (botLe_coe _ _).mp (hq.1.2 1).1
    have hinf_le : Finset.univ.inf' Finset.univ_nonempty (fun s ↦ w s * q s) ≤ -1 :=
      (Finset.inf'_le (fun s ↦ w s * q s) (Finset.mem_univ 0)).trans
        (by simpa [w] using hq0)
    have hsup_ge : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun s ↦ w s * q s) := by
      have hq1w : 0 ≤ w 1 * q 1 := by simpa [w] using hq1
      exact hq1w.trans (Finset.le_sup' (fun s ↦ w s * q s) (Finset.mem_univ 1))
    constructor
    · rintro ⟨h1, _⟩; simp only [w, one_mul] at hinf_le h1; linarith
    · rintro ⟨_, h2⟩; simp only [w, one_mul] at hsup_ge h2; linarith

end CoreErrata

/-! ### Section 3.4 & Appendices A.2, A.5, A.6: Algorithm 1, Claims, and Runtime Counterexamples

Source correspondence (`main_part_2.tex`):
- `erratum_case1_eq_infeasible_counterexample`: Section 3.4, Algorithm 1 Case 1, lines 612–625 vs
  `f₁` line 574.
- `erratum_claim18_equality_counterexample`: Appendix A.2, Claim 18
  (, lines 1848–1857).
- `erratum_claim19_clamping_counterexample`: Appendix A.2, Claim 19
  (, lines 1930–1941).
- `erratum_lemma7_tiebreak_counterexample`: Section 3.4 & Appendix A.5, Lemma 7
  (, lines 824–830, 2029–2046).
- `erratum_lemma8_proof_counterexample`: Section 3.4 & Appendix A.6, Lemma 8
  (, lines 834–836, 2052–2056) and Corollary 2.
- `erratum_thm10_S0_nonempty_counterexample`: Section 3.4, Theorem 10
  (, lines 846–848, 1046). -/

section AlgorithmErrata

private lemma botLe_of_num {a x : ℝ} (h : a ≤ x) : botLe (a : WithBot ℝ) x :=
  (botLe_coe a x).mpr h

private lemma leTop_of_num {x b : ℝ} (h : x ≤ b) : leTop x (b : WithTop ℝ) :=
  (leTop_coe x b).mpr h

private lemma botLeTop_of_num {a b : ℝ} (h : a ≤ b) :
    botLeTop (a : WithBot ℝ) (b : WithTop ℝ) :=
  (botLeTop_coe_coe a b).mpr h

private lemma algoInit_unconstrained_dD {S : Type*} [DecidableEq S] (oracle : (S → ℝ) → Finset S)
    (FStar : Finset S) (c w : S → ℝ) :
    let st0 := algoInit oracle ⟨∅, ⊥, ⊥, ⊤, ⊤⟩ FStar c w
    st0.d = 0 ∧ st0.D = 0 := by
  refine ⟨?_, ?_⟩
  · rw [algoInit_d, initDelta_def]
  · rw [algoInit_D, initDeltaShift_def]

private lemma curCost_unconstrained_eq {S : Type*} [DecidableEq S]
    (FStar : Finset S) (c w : S → ℝ) (d D : ℝ) (s : S) :
    curCost ⟨∅, ⊥, ⊥, ⊤, ⊤⟩ FStar c w d D s =
      c s - if s ∈ FStar then (d + D) / w s else D / w s := by
  rw [curCost_def]
  by_cases hs : s ∈ FStar
  · rw [canonDev_of_mem w _ _ d D hs,
      SpecLUBounds.lower_of_mem_FStar _ _ _ (Finset.notMem_empty s) hs,
      SpecLUBounds.upper_of_mem_FStar _ _ _ (Finset.notMem_empty s) hs,
      scaleBot_bot, scaleTop_top, clampBound_bot_top, ite_eq_left hs]
  · rw [canonDev_of_notMem w _ _ d D hs,
      SpecLUBounds.lower_of_notMem _ _ _ (Finset.notMem_empty s) hs,
      SpecLUBounds.upper_of_notMem _ _ _ (Finset.notMem_empty s) hs,
      scaleBot_bot, scaleTop_top, clampBound_bot_top, ite_eq_right hs]

private lemma curCost_unconstrained_zero {S : Type*} [DecidableEq S]
    (FStar : Finset S) (c w : S → ℝ) :
    curCost ⟨∅, ⊥, ⊥, ⊤, ⊤⟩ FStar c w 0 0 = c := by
  funext s
  rw [curCost_unconstrained_eq]
  split_ifs <;> simp

private lemma algoStep_eq_c1_eq_infeasible {S : Type*} [DecidableEq S]
    {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S} {FStar : Finset S} {c w : S → ℝ}
    {st : AlgoState S}
    (hnot : ¬ setCost (curCost b FStar c w st.d st.D) FStar ≤
      setCost (curCost b FStar c w st.d st.D) st.F)
    (hmu : mu w b.S₀ st.F = mu w b.S₀ FStar)
    (heq : st.F \ b.S₀ = FStar \ b.S₀) :
    algoStep oracle b FStar c w st = .infeasible .c1_eq_infeasible := by
  cases hs : algoStep oracle b FStar c w st with
  | optimal d D => exact absurd (algoStep_optimal_iff.mp hs).1 hnot
  | infeasible case =>
    obtain ⟨_, _, hsp⟩ := algoStep_infeasible_spec hs
    cases case with
    | c1_eq_infeasible => rfl
    | c1_2_2 => exact absurd heq hsp.2.1
    | c2_1_2_2 | c2_2_2_2 | c3_1_2_2 | c3_2_2_2 => exact absurd hmu hsp.1.ne
    | c4_1_2_2 | c4_2_2_2 | c5_1_2_2 | c5_2_2_2 => exact absurd hmu hsp.1.ne'
    | _ => exact False.elim hsp
  | cont case δ Δ next =>
    have hsp := algoStep_cont_spec hs
    cases case with
    | c1_1 | c1_2_1 => exact absurd heq hsp.2.1
    | c2_1_1 | c2_1_2_1 | c2_2_1 | c2_2_2_1 | c3_1_1 | c3_1_2_1 | c3_2_1 | c3_2_2_1 =>
      exact absurd hmu hsp.1.ne
    | c4_1_1 | c4_1_2_1 | c4_2_1 | c4_2_2_1 | c5_1_1 | c5_1_2_1 | c5_2_1 | c5_2_2_1 =>
      exact absurd hmu hsp.1.ne'
    | _ => exact False.elim hsp

private lemma algoStep_eq_c121 {S : Type*} [DecidableEq S]
    {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S} {FStar : Finset S} {c w : S → ℝ}
    {st : AlgoState S} {uin : ℝ}
    (hnot : ¬ setCost (curCost b FStar c w st.d st.D) FStar ≤
      setCost (curCost b FStar c w st.d st.D) st.F)
    (hmu : mu w b.S₀ st.F = mu w b.S₀ FStar) (hne : st.F \ b.S₀ ≠ FStar \ b.S₀)
    (huin : b.uin = (uin : WithTop ℝ))
    (hltIn : uin < st.d + st.D + f1 w b.S₀ FStar (curCost b FStar c w st.d st.D) st.F)
    (hOut : botLe b.lout
      (st.D + f2 w b.S₀ FStar uin (curCost b FStar c w st.d st.D) st.d st.D st.F)) :
    let δ := f1 w b.S₀ FStar (curCost b FStar c w st.d st.D) st.F
    let Δ := f2 w b.S₀ FStar uin (curCost b FStar c w st.d st.D) st.d st.D st.F
    algoStep oracle b FStar c w st = .cont .c1_2_1 δ Δ
      ⟨st.d + δ, st.D + Δ, none, some st.F, none,
        oracle (curCost b FStar c w (st.d + δ) (st.D + Δ))⟩ := by
  classical
  cases hs : algoStep oracle b FStar c w st with
  | optimal d D => exact absurd (algoStep_optimal_iff.mp hs).1 hnot
  | infeasible case =>
    obtain ⟨_, _, hsp⟩ := algoStep_infeasible_spec hs
    cases case with
    | c1_eq_infeasible => exact absurd hsp.2 hne
    | c1_2_2 =>
      rcases hsp with ⟨_, _, uin', lout', huin', hlout', _, hltOut⟩
      rw [huin] at huin'; cases huin'
      rw [hlout', botLe_coe] at hOut; linarith
    | c2_1_2_2 | c2_2_2_2 | c3_1_2_2 | c3_2_2_2 => exact absurd hmu hsp.1.ne
    | c4_1_2_2 | c4_2_2_2 | c5_1_2_2 | c5_2_2_2 => exact absurd hmu hsp.1.ne'
    | _ => exact False.elim hsp
  | cont case δ Δ next =>
    have hneq := algoStep_cont_next_eq hs
    have hsp := algoStep_cont_spec hs
    cases case with
    | c1_1 =>
      have htop : leTop _ b.uin := hsp.2.2.2.2.1
      rw [hsp.2.2.1, huin, leTop_coe] at htop; linarith
    | c1_2_1 =>
      rcases hsp with ⟨_, _, uin', huin', _, rfl, rfl, _, hX, hY, hZ⟩
      rw [huin] at huin'; cases huin'
      have hn : next = ⟨st.d + f1 w b.S₀ FStar (curCost b FStar c w st.d st.D) st.F,
          st.D + f2 w b.S₀ FStar uin (curCost b FStar c w st.d st.D) st.d st.D st.F,
          none, some st.F, none, oracle (curCost b FStar c w
            (st.d + f1 w b.S₀ FStar (curCost b FStar c w st.d st.D) st.F)
            (st.D + f2 w b.S₀ FStar uin (curCost b FStar c w st.d st.D) st.d st.D st.F))⟩ := by
        ext <;> simp_all [hneq.2.1, hneq.2.2.1, hneq.2.2.2.1]
      rw [hn]
    | c2_1_1 | c2_1_2_1 | c2_2_1 | c2_2_2_1 | c3_1_1 | c3_1_2_1 | c3_2_1 | c3_2_2_1 =>
      exact absurd hmu hsp.1.ne
    | c4_1_1 | c4_1_2_1 | c4_2_1 | c4_2_2_1 | c5_1_1 | c5_1_2_1 | c5_2_1 | c5_2_2_1 =>
      exact absurd hmu hsp.1.ne'
    | _ => exact False.elim hsp

private lemma algoStep_eq_c211 {S : Type*} [DecidableEq S]
    {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S} {FStar : Finset S} {c w : S → ℝ}
    {st : AlgoState S}
    (hnot : ¬ setCost (curCost b FStar c w st.d st.D) FStar ≤
      setCost (curCost b FStar c w st.d st.D) st.F)
    (hmu : mu w b.S₀ st.F < mu w b.S₀ FStar) (hz : st.Z = none)
    (hOut : leTop (st.D + f3 w b.S₀ FStar (curCost b FStar c w st.d st.D) st.F) b.uout)
    (hIn : leTop (st.d + st.D + f3 w b.S₀ FStar (curCost b FStar c w st.d st.D) st.F) b.uin) :
    let Δ := f3 w b.S₀ FStar (curCost b FStar c w st.d st.D) st.F
    algoStep oracle b FStar c w st = .cont .c2_1_1 0 Δ
      ⟨st.d, st.D + Δ, some st.F, st.Y, none, oracle (curCost b FStar c w st.d (st.D + Δ))⟩ := by
  classical
  cases hs : algoStep oracle b FStar c w st with
  | optimal d D => exact absurd (algoStep_optimal_iff.mp hs).1 hnot
  | infeasible case =>
    obtain ⟨_, _, hsp⟩ := algoStep_infeasible_spec hs
    cases case with
    | c1_eq_infeasible => exact absurd hsp.1 hmu.ne
    | c1_2_2 => exact absurd hsp.1 hmu.ne
    | c2_1_2_2 => rcases hsp with ⟨_, _, uin, huin, hlt, _⟩; rw [huin, leTop_coe] at hIn; linarith
    | c2_2_2_2 =>
      rcases hsp with ⟨_, _, uout, _, huout, _, hlt, _⟩; rw [huout, leTop_coe] at hOut; linarith
    | c3_1_2_2 | c3_2_2_2 => rcases hsp with ⟨_, Z, hZ, _⟩; rw [hz] at hZ; cases hZ
    | c4_1_2_2 | c4_2_2_2 | c5_1_2_2 | c5_2_2_2 => exact absurd hsp.1 (not_lt_of_gt hmu)
    | _ => exact False.elim hsp
  | cont case δ Δ next =>
    have hneq := algoStep_cont_next_eq hs
    have hsp := algoStep_cont_spec hs
    cases case with
    | c2_1_1 =>
      rcases hsp with ⟨_, _, rfl, rfl, _, _, hX, hY, hZ⟩
      have hn : next = ⟨st.d, st.D + f3 w b.S₀ FStar (curCost b FStar c w st.d st.D) st.F,
          some st.F, st.Y, none, oracle (curCost b FStar c w st.d
            (st.D + f3 w b.S₀ FStar (curCost b FStar c w st.d st.D) st.F))⟩ := by
        ext <;> simp_all [hneq.2.1, hneq.2.2.1, hneq.2.2.2.1]
      rw [hn]
    | c1_1 | c1_2_1 => exact absurd hsp.1 hmu.ne
    | c2_1_2_1 =>
      rcases hsp with ⟨_, _, _, uin, huin, hlt, _⟩; rw [huin, leTop_coe] at hIn; linarith
    | c2_2_1 =>
      rcases hsp with ⟨_, _, uout, huout, hlt, _⟩; rw [huout, leTop_coe] at hOut; linarith
    | c2_2_2_1 =>
      rcases hsp with ⟨_, _, uout, _, huout, _, hlt, _⟩; rw [huout, leTop_coe] at hOut; linarith
    | c3_1_1 | c3_1_2_1 | c3_2_1 | c3_2_2_1 =>
      rcases hsp with ⟨_, Z, hZ, _⟩; rw [hz] at hZ; cases hZ
    | c4_1_1 | c4_1_2_1 | c4_2_1 | c4_2_2_1 | c5_1_1 | c5_1_2_1 | c5_2_1 | c5_2_2_1 =>
      exact absurd hsp.1 (not_lt_of_gt hmu)
    | _ => exact False.elim hsp

private lemma algoStep_eq_c511 {S : Type*} [DecidableEq S]
    {oracle : (S → ℝ) → Finset S} {b : SpecLUBounds S} {FStar : Finset S} {c w : S → ℝ}
    {st : AlgoState S} {X : Finset S}
    (hnot : ¬ setCost (curCost b FStar c w st.d st.D) FStar ≤
      setCost (curCost b FStar c w st.d st.D) st.F)
    (hmu : mu w b.S₀ FStar < mu w b.S₀ st.F) (hx : st.X = some X)
    (hIn : botLe b.lin (st.d + st.D +
      f7 w b.S₀ FStar (curCost b FStar c w st.d st.D) X st.F +
      f12 w b.S₀ FStar (curCost b FStar c w st.d st.D) X st.F))
    (hOut : botLe b.lout (st.D + f12 w b.S₀ FStar (curCost b FStar c w st.d st.D) X st.F)) :
    let δ := f7 w b.S₀ FStar (curCost b FStar c w st.d st.D) X st.F
    let Δ := f12 w b.S₀ FStar (curCost b FStar c w st.d st.D) X st.F
    algoStep oracle b FStar c w st = .cont .c5_1_1 δ Δ
      ⟨st.d + δ, st.D + Δ, some X, st.Y, some st.F,
        oracle (curCost b FStar c w (st.d + δ) (st.D + Δ))⟩ := by
  classical
  cases hs : algoStep oracle b FStar c w st with
  | optimal d D => exact absurd (algoStep_optimal_iff.mp hs).1 hnot
  | infeasible case =>
    obtain ⟨_, _, hsp⟩ := algoStep_infeasible_spec hs
    cases case with
    | c1_eq_infeasible => exact absurd hsp.1 hmu.ne'
    | c1_2_2 => exact absurd hsp.1 hmu.ne'
    | c2_1_2_2 | c2_2_2_2 | c3_1_2_2 | c3_2_2_2 => exact absurd hsp.1 (not_lt_of_gt hmu)
    | c4_1_2_2 | c4_2_2_2 => rcases hsp with ⟨_, hX, _⟩; rw [hx] at hX; cases hX
    | c5_1_2_2 =>
      rcases hsp with ⟨_, X', hX, lout, hlout, hlt, _⟩; rw [hx] at hX; cases hX
      rw [hlout, botLe_coe] at hOut; linarith
    | c5_2_2_2 =>
      rcases hsp with ⟨_, X', hX, lin, _, hlin, _, hlt, _⟩; rw [hx] at hX; cases hX
      rw [hlin, botLe_coe] at hIn; linarith
    | _ => exact False.elim hsp
  | cont case δ Δ next =>
    have hneq := algoStep_cont_next_eq hs
    have hsp := algoStep_cont_spec hs
    cases case with
    | c5_1_1 =>
      rcases hsp with ⟨_, X', hX', rfl, rfl, _, _, hX, hY, hZ⟩
      rw [hx] at hX'; cases hX'
      have hn : next = ⟨st.d + f7 w b.S₀ FStar (curCost b FStar c w st.d st.D) X st.F,
          st.D + f12 w b.S₀ FStar (curCost b FStar c w st.d st.D) X st.F,
          some X, st.Y, some st.F, oracle (curCost b FStar c w
            (st.d + f7 w b.S₀ FStar (curCost b FStar c w st.d st.D) X st.F)
            (st.D + f12 w b.S₀ FStar (curCost b FStar c w st.d st.D) X st.F))⟩ := by
        ext <;> simp_all [hneq.2.1, hneq.2.2.1, hneq.2.2.2.1]
      rw [hn]
    | c1_1 | c1_2_1 => exact absurd hsp.1 hmu.ne'
    | c2_1_1 | c2_1_2_1 | c2_2_1 | c2_2_2_1 | c3_1_1 | c3_1_2_1 | c3_2_1 | c3_2_2_1 =>
      exact absurd hsp.1 (not_lt_of_gt hmu)
    | c4_1_1 | c4_1_2_1 | c4_2_1 | c4_2_2_1 =>
      rcases hsp with ⟨_, hX, _⟩; rw [hx] at hX; cases hX
    | c5_1_2_1 =>
      rcases hsp with ⟨_, X', hX, _, lout, hlout, hlt, _⟩; rw [hx] at hX; cases hX
      rw [hlout, botLe_coe] at hOut; linarith
    | c5_2_1 =>
      rcases hsp with ⟨_, X', hX, lin, hlin, hlt, _⟩; rw [hx] at hX; cases hX
      rw [hlin, botLe_coe] at hIn; linarith
    | c5_2_2_1 =>
      rcases hsp with ⟨_, X', hX, lin, _, hlin, _, hlt, _⟩; rw [hx] at hX; cases hX
      rw [hlin, botLe_coe] at hIn; linarith
    | _ => exact False.elim hsp

private lemma isMinOracle_pair {S : Type*} (A B : Finset S) :
    IsMinOracle ({A, B} : Set (Finset S))
      (fun cost ↦ if setCost cost A ≤ setCost cost B then A else B) := by
  intro cost
  dsimp only
  split_ifs with h
  · refine ⟨by simp, fun F hF ↦ ?_⟩
    rcases hF with rfl | rfl <;> [exact le_rfl; exact h]
  · refine ⟨by simp, fun F hF ↦ ?_⟩
    rcases hF with rfl | rfl <;> [exact (lt_of_not_ge h).le; exact le_rfl]

/-- On `Fin 2` with `F* = {0}`, `S₀ = {0}`, `ℱ = {{0}, ∅}`, `w ≡ 1`, `c = ![1, 0]`, and
`b = ⟨{0}, 0, ⊥, ⊤, 0⟩`, both `F*` and `S \ F*` are nonempty, `IsSpecLU` and `IsPaperSpecLU` hold,
and the instance is infeasible; initialization gives `st0.F = ∅` with
`setCost c0 st0.F < setCost c0 F*`, `mu w b.S₀ st0.F = mu w b.S₀ F*`, `st0.F \ b.S₀ = F* \ b.S₀`,
and `mu w b.S₀ (F* \ st0.F) = 0`, where `algoStep` exits via `.infeasible .c1_eq_infeasible`. -/
theorem erratum_case1_eq_infeasible_counterexample :
    let FStar : Finset (Fin 2) := {0}
    let ℱ : Set (Finset (Fin 2)) := {{0}, ∅}
    let w : Fin 2 → ℝ := fun _ ↦ 1
    let c : Fin 2 → ℝ := ![1, 0]
    let b : SpecLUBounds (Fin 2) := ⟨{0}, ((0 : ℝ) : WithBot ℝ), ⊥, ⊤, ((0 : ℝ) : WithTop ℝ)⟩
    let oracle : (Fin 2 → ℝ) → Finset (Fin 2) :=
      fun cost ↦ if setCost cost ({0} : Finset (Fin 2)) ≤ setCost cost ∅ then {0} else ∅
    let st0 := algoInit oracle b FStar c w
    let c0 := curCost b FStar c w st0.d st0.D
    FStar.Nonempty ∧ (Finset.univ \ FStar).Nonempty ∧ HasIntReciprocalWeights w ∧
    IsSpecLU b FStar ∧ IsPaperSpecLU b FStar w ∧ FStar ∈ ℱ ∧ IsMinOracle ℱ oracle ∧
    ¬ IsFeasibleProblem ℱ FStar c (b.lower FStar w) (b.upper FStar w) ∧
    st0.F = ∅ ∧
    setCost c0 st0.F < setCost c0 FStar ∧
    mu w b.S₀ st0.F = mu w b.S₀ FStar ∧
    st0.F \ b.S₀ = FStar \ b.S₀ ∧
    mu w b.S₀ (FStar \ st0.F) = 0 ∧
    algoStep oracle b FStar c w st0 = .infeasible .c1_eq_infeasible ∧
    algoTrace oracle b FStar c w 1 = .infeasible := by
  intro FStar ℱ w c b oracle st0 c0
  have hw_int : HasIntReciprocalWeights w := fun _ ↦ ⟨1, Nat.one_pos, by simp [w]⟩
  have hspec : IsSpecLU b FStar := by simp [b]
  have hor : IsMinOracle ℱ oracle := isMinOracle_pair {0} ∅
  have hd0 : st0.d = 0 := by
    dsimp only [st0]; rw [algoInit_d, initDelta_def]; dsimp only [b]; norm_num
  have hD0 : st0.D = 0 := by
    dsimp only [st0]; rw [algoInit_D, initDeltaShift_def]
  have hc0 : ∀ s, c0 s = c s := fun s ↦ by
    dsimp only [c0]
    rw [curCost_def, hd0, hD0]
    fin_cases s
    · rw [canonDev_specLU_of_mem_S₀ _ _ _ _ _ (by simp [b])]; ring
    · rw [canonDev_specLU_of_notMem (by intro _; positivity)
          ⟨botLe_bot _, by dsimp only [b]; exact leTop_of_num le_rfl⟩ (by simp [FStar, b])]
      ring
  have hc0F : setCost c0 FStar = 1 := by
    simp [setCost_def, hc0, FStar, c]
  have hc0E : setCost c0 ∅ = 0 := setCost_empty c0
  have hst0F : st0.F = ∅ := by
    change oracle c0 = ∅
    dsimp only [oracle]
    rw [hc0F, hc0E]
    simp
  have hmuF : mu w b.S₀ FStar = 0 := by simp [mu_def, FStar, b]
  have hmuE : mu w b.S₀ ∅ = 0 := by simp
  have hsdiff : (∅ : Finset (Fin 2)) \ b.S₀ = FStar \ b.S₀ := by simp [FStar, b]
  have hsdiff2 : mu w b.S₀ (FStar \ ∅) = 0 := by simp [mu_def, FStar, b]
  have hstep : algoStep oracle b FStar c w st0 = .infeasible .c1_eq_infeasible := by
    have hnot : ¬ setCost c0 FStar ≤ setCost c0 st0.F := by rw [hst0F, hc0F, hc0E]; norm_num
    have hmu : mu w b.S₀ st0.F = mu w b.S₀ FStar := by rw [hst0F, hmuE, hmuF]
    exact algoStep_eq_c1_eq_infeasible hnot hmu (by rw [hst0F, hsdiff])
  refine ⟨by decide, by decide, hw_int, hspec, isPaperSpecLU_of_unit hspec, by simp [ℱ, FStar],
    hor, ?_, hst0F, ?_, ?_, ?_, ?_, hstep, ?_⟩
  · rintro ⟨p, ⟨_, hopt⟩, hbd⟩
    have h0 := hbd 0
    rw [SpecLUBounds.lower_of_mem_S₀ b FStar w (by simp [b]),
      SpecLUBounds.upper_of_mem_S₀ b FStar w (by simp [b]), inBound_iff, botLe_coe,
      leTop_coe] at h0
    have hp0 : p 0 = 0 := le_antisymm h0.2 h0.1
    have hle := hopt ∅ (by simp [ℱ])
    simp [setCost_def, FStar, c, hp0] at hle
    norm_num at hle
  · rw [hst0F, hc0F, hc0E]; norm_num
  · rw [hst0F, hmuE, hmuF]
  · rw [hst0F, hsdiff]
  · rw [hst0F]; exact hsdiff2
  · rw [algoTrace_succ_running (algoTrace_zero oracle b FStar c w), hstep]

/-- On `Fin 3` with `F* = {0, 1}`, `ℱ = {{0, 1}, {2}, {0, 1, 2}}`, `w ≡ 1`, `c = ![2, 2, 0]`, and
unconstrained `SpecLUBounds`, both `F*` and `S \ F*` are nonempty, `IsSpecLU` and `IsPaperSpecLU`
hold, and `algoTrace` produces states `st0`, `st1`, `st2` with `st1.X = st2.X = some {2}` having
equal `mu`-measure and equal `mu (· ∩ F*)`, yet `setCost c st0.F = 0 ≠ 4 = setCost c st1.F`. -/
theorem erratum_claim18_equality_counterexample :
    let FStar : Finset (Fin 3) := {0, 1}
    let ℱ : Set (Finset (Fin 3)) := {{0, 1}, {2}, {0, 1, 2}}
    let w : Fin 3 → ℝ := fun _ ↦ 1
    let c : Fin 3 → ℝ := ![2, 2, 0]
    let b : SpecLUBounds (Fin 3) := ⟨∅, ⊥, ⊥, ⊤, ⊤⟩
    let oracle : (Fin 3 → ℝ) → Finset (Fin 3) := fun cost ↦
      if setCost cost {2} ≤ setCost cost {0, 1} ∧ setCost cost {2} ≤ setCost cost {0, 1, 2} then {2}
      else if setCost cost {0, 1, 2} ≤ setCost cost {0, 1} then {0, 1, 2}
      else {0, 1}
    FStar.Nonempty ∧ (Finset.univ \ FStar).Nonempty ∧ HasIntReciprocalWeights w ∧
    IsSpecLU b FStar ∧ IsPaperSpecLU b FStar w ∧ FStar ∈ ℱ ∧ IsMinOracle ℱ oracle ∧
    ∃ st0 st1 st2 : AlgoState (Fin 3),
      algoTrace oracle b FStar c w 0 = .running st0 ∧
      algoTrace oracle b FStar c w 1 = .running st1 ∧
      algoTrace oracle b FStar c w 2 = .running st2 ∧
      st1.X = some ({2} : Finset (Fin 3)) ∧
      st2.X = some ({2} : Finset (Fin 3)) ∧
      mu w b.S₀ ({2} : Finset (Fin 3)) = mu w b.S₀ ({2} : Finset (Fin 3)) ∧
      mu w b.S₀ (({2} : Finset (Fin 3)) ∩ FStar) =
        mu w b.S₀ (({2} : Finset (Fin 3)) ∩ FStar) ∧
      setCost c st0.F ≠ setCost c st1.F := by
  intro FStar ℱ w c b oracle
  have hw_int : HasIntReciprocalWeights w := fun _ ↦ ⟨1, Nat.one_pos, by simp [w]⟩
  have hspec : IsSpecLU b FStar := by simp [b]
  have hor : IsMinOracle ℱ oracle := by
    intro cost
    dsimp only [oracle]
    split_ifs with h1 h2
    · refine ⟨by simp [ℱ], fun F hF ↦ ?_⟩
      rcases hF with rfl | rfl | rfl
      · exact h1.1
      · exact le_rfl
      · exact h1.2
    · refine ⟨by simp [ℱ], fun F hF ↦ ?_⟩
      rcases hF with rfl | rfl | rfl
      · exact h2
      · rw [not_and_or] at h1
        rcases h1 with h1a | h1b
        · exact h2.trans (lt_of_not_ge h1a).le
        · exact (lt_of_not_ge h1b).le
      · exact le_rfl
    · refine ⟨by simp [ℱ], fun F hF ↦ ?_⟩
      rcases hF with rfl | rfl | rfl
      · exact le_rfl
      · have h2lt : setCost cost {0, 1} < setCost cost {0, 1, 2} := lt_of_not_ge h2
        rw [not_and_or] at h1
        rcases h1 with h1a | h1b
        · exact (lt_of_not_ge h1a).le
        · exact (h2lt.trans (lt_of_not_ge h1b)).le
      · exact (lt_of_not_ge h2).le
  let st0 := algoInit oracle b FStar c w
  obtain ⟨hd0, hD0⟩ := algoInit_unconstrained_dD oracle FStar c w
  have hcur0 : curCost b FStar c w 0 0 = c := curCost_unconstrained_zero FStar c w
  have hcost0_2 : setCost (curCost b FStar c w 0 0) {2} = 0 := by
    simp [hcur0, setCost_def, c]
  have hcost0_F : setCost (curCost b FStar c w 0 0) {0, 1} = 4 := by
    rw [hcur0, setCost_def, Finset.sum_pair (by decide)]
    norm_num [c]
  have hcost0_all : setCost (curCost b FStar c w 0 0) {0, 1, 2} = 4 := by
    rw [hcur0, setCost_def, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    norm_num [c]
  have hst0F : st0.F = {2} := by
    change oracle (curCost b FStar c w st0.d st0.D) = {2}
    rw [hd0, hD0]
    dsimp only [oracle]
    rw [hcost0_2, hcost0_F, hcost0_all]
    norm_num
  have hmuF : mu w b.S₀ FStar = 2 := by
    simp [mu_def, b, FStar, invWeightSum_def, w]
  have hmu2 : mu w b.S₀ ({2} : Finset (Fin 3)) = 1 := by
    simp [mu_def, b, invWeightSum_def, w]
  have hf3_0 : f3 w b.S₀ FStar (curCost b FStar c w st0.d st0.D) st0.F = 4 := by
    rw [f3_def, hd0, hD0, hst0F, hcost0_F, hcost0_2, hmuF, hmu2]
    norm_num
  have hstep0 : algoStep oracle b FStar c w st0 =
      .cont .c2_1_1 0 4
        ⟨0, 4, some {2}, none, none, oracle (curCost b FStar c w 0 4)⟩ := by
    have hlt0 : ¬ setCost (curCost b FStar c w st0.d st0.D) FStar ≤
        setCost (curCost b FStar c w st0.d st0.D) st0.F := by
      rw [hd0, hD0, hst0F, hcost0_2, hcost0_F]; norm_num
    have hltmu : mu w b.S₀ st0.F < mu w b.S₀ FStar := by rw [hst0F, hmu2, hmuF]; norm_num
    have h := algoStep_eq_c211 (oracle := oracle) hlt0 hltmu rfl (leTop_top _) (leTop_top _)
    have hy0 : st0.Y = none := rfl
    rw [hf3_0, hd0, hD0, hst0F, hy0] at h
    dsimp only at h
    norm_num at h
    exact h
  let st1 : AlgoState (Fin 3) :=
    ⟨0, 4, some {2}, none, none, oracle (curCost b FStar c w 0 4)⟩
  have hcur1 : curCost b FStar c w 0 4 = ![-2, -2, -4] := by
    funext s
    rw [show b = ⟨∅, ⊥, ⊥, ⊤, ⊤⟩ from rfl, curCost_unconstrained_eq]
    fin_cases s <;> norm_num [FStar, c, w]
  have hcost1_2 : setCost (curCost b FStar c w 0 4) {2} = -4 := by
    simp [hcur1, setCost_def]
  have hcost1_F : setCost (curCost b FStar c w 0 4) {0, 1} = -4 := by
    rw [hcur1, setCost_def, Finset.sum_pair (by decide)]
    norm_num
  have hcost1_all : setCost (curCost b FStar c w 0 4) {0, 1, 2} = -8 := by
    rw [hcur1, setCost_def, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    norm_num
  have hst1F : st1.F = {0, 1, 2} := by
    change oracle (curCost b FStar c w 0 4) = {0, 1, 2}
    dsimp only [oracle]
    rw [hcost1_2, hcost1_F, hcost1_all]
    norm_num
  have hmu123 : mu w b.S₀ ({0, 1, 2} : Finset (Fin 3)) = 3 := by
    simp only [mu_def, b, Finset.sdiff_empty, invWeightSum_def, w]
    norm_num
  have hnot1 : ¬ setCost (curCost b FStar c w st1.d st1.D) FStar ≤
      setCost (curCost b FStar c w st1.d st1.D) st1.F := by
    change ¬ setCost (curCost b FStar c w 0 4) {0, 1} ≤ setCost (curCost b FStar c w 0 4) st1.F
    rw [hst1F, hcost1_F, hcost1_all]; norm_num
  have hgt1 : mu w b.S₀ FStar < mu w b.S₀ st1.F := by rw [hst1F, hmu123, hmuF]; norm_num
  let c1 := curCost b FStar c w 0 4
  let δ1 := f7 w b.S₀ FStar c1 {2} {0, 1, 2}
  let Δ1 := f12 w b.S₀ FStar c1 {2} {0, 1, 2}
  have hstep1' : algoStep oracle b FStar c w st1 =
      .cont .c5_1_1 δ1 Δ1 ⟨0 + δ1, 4 + Δ1, some {2}, none, some {0, 1, 2},
        oracle (curCost b FStar c w (0 + δ1) (4 + Δ1))⟩ := by
    have h := algoStep_eq_c511 (oracle := oracle) hnot1 hgt1 (rfl : st1.X = some {2})
      (botLe_bot _) (botLe_bot _)
    have hst1d : st1.d = 0 := rfl
    have hst1D : st1.D = 4 := rfl
    have hst1Y : st1.Y = none := rfl
    rwa [hst1d, hst1D, hst1F, hst1Y] at h
  refine ⟨by decide, by decide, hw_int, hspec, isPaperSpecLU_of_unit hspec, by simp [ℱ, FStar],
    hor, st0, st1, ⟨0 + δ1, 4 + Δ1, some {2}, none, some {0, 1, 2},
      oracle (curCost b FStar c w (0 + δ1) (4 + Δ1))⟩,
    algoTrace_zero oracle b FStar c w, ?_, ?_, rfl, rfl, rfl, rfl, ?_⟩
  · rw [algoTrace_succ_running (algoTrace_zero oracle b FStar c w), hstep0]
  · rw [algoTrace_succ_running (by rw [algoTrace_succ_running (algoTrace_zero _ _ _ _ _), hstep0]),
      hstep1']
  · rw [hst0F, hst1F]
    have hc0 : setCost c {2} = 0 := by simp [setCost_def, c]
    have hc1 : setCost c {0, 1, 2} = 4 := by
      rw [setCost_def, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
      norm_num [c]
    rw [hc0, hc1]
    norm_num

/-- On `Fin 2` with `F* = {0}`, `F' = ∅`, `F''' = {0, 1}`, `ℱ = {F', F*, F'''}`, `w ≡ 1`,
`c = ![1, 0]`, and `b = ⟨∅, 0, 0, 10, 10⟩`, both `F*` and `S \ F*` are nonempty, `IsSpecLU` and
`IsPaperSpecLU` hold, the instance is feasible (`p = ![1, 0]`), `mu w b.S₀ F' < mu w b.S₀ F* <
mu w b.S₀ F'''`, and `f7 w b.S₀ F* c F' F''' = 1 ≤ 2 = δ`, yet for `Δ = -10` outside
`[b.lout, b.uout]` the clamped modified cost `c' = curCost b F* c w δ Δ` satisfies
`setCost c' F' < setCost c' F*` and `setCost c' F* = setCost c' F'''`. -/
theorem erratum_claim19_clamping_counterexample :
    let FStar : Finset (Fin 2) := {0}
    let F' : Finset (Fin 2) := ∅
    let F''' : Finset (Fin 2) := {0, 1}
    let ℱ : Set (Finset (Fin 2)) := {F', FStar, F'''}
    let w : Fin 2 → ℝ := fun _ ↦ 1
    let c : Fin 2 → ℝ := ![1, 0]
    let b : SpecLUBounds (Fin 2) := ⟨∅, (0 : ℝ), (0 : ℝ), (10 : ℝ), (10 : ℝ)⟩
    let δ : ℝ := 2
    let Δ : ℝ := -10
    let c' := curCost b FStar c w δ Δ
    FStar.Nonempty ∧ (Finset.univ \ FStar).Nonempty ∧ HasIntReciprocalWeights w ∧
    IsSpecLU b FStar ∧ IsPaperSpecLU b FStar w ∧
    IsFeasibleProblem ℱ FStar c (b.lower FStar w) (b.upper FStar w) ∧
    F' ∈ ℱ ∧ FStar ∈ ℱ ∧ F''' ∈ ℱ ∧
    mu w b.S₀ F' < mu w b.S₀ FStar ∧
    mu w b.S₀ FStar < mu w b.S₀ F''' ∧
    f7 w b.S₀ FStar c F' F''' ≤ δ ∧
    setCost c' F' < setCost c' FStar ∧
    setCost c' FStar = setCost c' F''' := by
  intro FStar F' F''' ℱ w c b δ Δ c'
  have hw_int : HasIntReciprocalWeights w := fun _ ↦ ⟨1, Nat.one_pos, by simp [w]⟩
  have hspec : IsSpecLU b FStar :=
    ⟨botLeTop_of_num (by norm_num), botLeTop_of_num (by norm_num),
      by simp [b], by simp [b], le_rfl, le_rfl⟩
  have hlow : ∀ s, b.lower FStar w s = ((0 : ℝ) : WithBot ℝ) := fun s ↦ by
    fin_cases s
    · rw [SpecLUBounds.lower_of_mem_FStar b FStar w (by simp [b]) (by simp [FStar])]
      simp [b, w, scaleBot_one]
    · rw [SpecLUBounds.lower_of_notMem b FStar w (by simp [b]) (by decide)]
      simp [b, w, scaleBot_one]
  have hupp : ∀ s, b.upper FStar w s = ((10 : ℝ) : WithTop ℝ) := fun s ↦ by
    fin_cases s
    · rw [SpecLUBounds.upper_of_mem_FStar b FStar w (by simp [b]) (by simp [FStar])]
      simp [b, w, scaleTop_one]
    · rw [SpecLUBounds.upper_of_notMem b FStar w (by simp [b]) (by decide)]
      simp [b, w, scaleTop_one]
  have hfeas : IsFeasibleProblem ℱ FStar c (b.lower FStar w) (b.upper FStar w) := by
    refine ⟨![1, 0], ⟨⟨by simp [ℱ], fun F hF ↦ ?_⟩, fun s ↦ ?_⟩⟩
    · rcases hF with rfl | rfl | rfl
      · simp [setCost_def, FStar, F', c]
      · exact le_rfl
      · rw [setCost_def, setCost_def, Finset.sum_singleton, Finset.sum_pair (by decide)]
        norm_num [FStar, F''', c]
    · rw [hlow s, hupp s, inBound_iff, botLe_coe, leTop_coe]
      fin_cases s <;> norm_num
  have hmuF' : mu w b.S₀ F' = 0 := by simp [F']
  have hmuF : mu w b.S₀ FStar = 1 := by simp [mu_def, b, FStar, invWeightSum_def, w]
  have hmuF''' : mu w b.S₀ F''' = 2 := by
    simp only [mu_def, b, Finset.sdiff_empty, F''', invWeightSum_def, w]; norm_num
  have hcF' : setCost c F' = 0 := setCost_empty c
  have hcF : setCost c FStar = 1 := by simp [setCost_def, FStar, c]
  have hcF''' : setCost c F''' = 1 := by
    rw [setCost_def, Finset.sum_pair (by decide)]; norm_num [F''', c]
  have hf7 : f7 w b.S₀ FStar c F' F''' ≤ δ := by
    have hs1 : FStar \ F' = FStar := by decide
    have hs2 : FStar \ F''' = ∅ := by decide
    rw [f7_def, hs1, hs2, hmuF', hmuF, hmuF''', hcF', hcF, hcF''']
    norm_num [δ]
  have hc'_eq : c' = c := by
    funext s
    dsimp only [c']
    rw [curCost_def]
    fin_cases s
    · rw [canonDev_of_mem w _ _ _ _ (by simp [FStar]), hlow _, hupp _, clampBound_coe_coe]
      norm_num [c, w, δ, Δ]
    · rw [canonDev_of_notMem w _ _ _ _ (by decide), hlow _, hupp _, clampBound_coe_coe]
      norm_num [c, w, Δ]
  refine ⟨by decide, by decide, hw_int, hspec, isPaperSpecLU_of_unit hspec, hfeas,
    by simp [ℱ], by simp [ℱ], by simp [ℱ], by linarith, by linarith, hf7, ?_, ?_⟩
  · rw [hc'_eq, hcF', hcF]; norm_num
  · rw [hc'_eq, hcF, hcF''']

/-- On `Fin 3` with `F* = {0, 1}`, `ℱ = {{0, 1}, ∅}`, `w ≡ 1`, `c = ![1, 1, 0]`, unconstrained
`SpecLUBounds`, and a tie-breaking `IsMinOracle` selecting `∅` whenever `setCost cost ∅ ≤
setCost cost {0, 1}`, both `F*` and `S \ F*` are nonempty, `IsSpecLU` and `IsPaperSpecLU` hold, and
`algoTrace` reaches states `st0`, `st1` with `st0.Z = st1.Z = none`, `st0.F = st1.F = ∅`, and
`mu w b.S₀ st0.F = mu w b.S₀ st1.F < mu w b.S₀ F*`, violating both `mu w b.S₀ st0.F ≠
mu w b.S₀ st1.F` and `mu w b.S₀ (st0.F ∩ F*) < mu w b.S₀ (st1.F ∩ F*)`. -/
theorem erratum_lemma7_tiebreak_counterexample :
    let FStar : Finset (Fin 3) := {0, 1}
    let ℱ : Set (Finset (Fin 3)) := {{0, 1}, ∅}
    let w : Fin 3 → ℝ := fun _ ↦ 1
    let c : Fin 3 → ℝ := ![1, 1, 0]
    let b : SpecLUBounds (Fin 3) := ⟨∅, ⊥, ⊥, ⊤, ⊤⟩
    let oracle : (Fin 3 → ℝ) → Finset (Fin 3) :=
      fun cost ↦ if setCost cost ∅ ≤ setCost cost {0, 1} then ∅ else {0, 1}
    FStar.Nonempty ∧ (Finset.univ \ FStar).Nonempty ∧ HasIntReciprocalWeights w ∧
    IsSpecLU b FStar ∧ IsPaperSpecLU b FStar w ∧ FStar ∈ ℱ ∧ IsMinOracle ℱ oracle ∧
    ∃ st0 st1 : AlgoState (Fin 3),
      algoTrace oracle b FStar c w 0 = .running st0 ∧
      algoTrace oracle b FStar c w 1 = .running st1 ∧
      mu w b.S₀ st0.F < mu w b.S₀ FStar ∧
      mu w b.S₀ st1.F < mu w b.S₀ FStar ∧
      st0.Z = none ∧
      st1.Z = none ∧
      ¬ (mu w b.S₀ st0.F ≠ mu w b.S₀ st1.F ∨
        mu w b.S₀ (st0.F ∩ FStar) < mu w b.S₀ (st1.F ∩ FStar)) := by
  intro FStar ℱ w c b oracle
  have hw_int : HasIntReciprocalWeights w := fun _ ↦ ⟨1, Nat.one_pos, by simp [w]⟩
  have hspec : IsSpecLU b FStar := by simp [b]
  have hor : IsMinOracle ℱ oracle := by
    dsimp only [ℱ]; rw [Set.pair_comm]; exact isMinOracle_pair ∅ {0, 1}
  let st0 := algoInit oracle b FStar c w
  obtain ⟨hd0, hD0⟩ := algoInit_unconstrained_dD oracle FStar c w
  have hcur0 : curCost b FStar c w 0 0 = c := curCost_unconstrained_zero FStar c w
  have hcost0_E : setCost (curCost b FStar c w 0 0) ∅ = 0 := setCost_empty _
  have hcost0_F : setCost (curCost b FStar c w 0 0) {0, 1} = 2 := by
    rw [hcur0, setCost_def, Finset.sum_pair (by decide)]
    norm_num [c]
  have hst0F : st0.F = ∅ := by
    change oracle (curCost b FStar c w st0.d st0.D) = ∅
    rw [hd0, hD0]
    dsimp only [oracle]
    rw [hcost0_E, hcost0_F]
    norm_num
  have hmuF : mu w b.S₀ FStar = 2 := by
    simp [mu_def, b, FStar, invWeightSum_def, w]
  have hmuE : mu w b.S₀ (∅ : Finset (Fin 3)) = 0 := by simp
  have hf3_0 : f3 w b.S₀ FStar (curCost b FStar c w st0.d st0.D) st0.F = 1 := by
    rw [f3_def, hd0, hD0, hst0F, hcost0_F, hcost0_E, hmuF, hmuE]
    norm_num
  let st1 : AlgoState (Fin 3) :=
    ⟨0, 1, some ∅, none, none, oracle (curCost b FStar c w 0 1)⟩
  have hstep0 : algoStep oracle b FStar c w st0 = .cont .c2_1_1 0 1 st1 := by
    have hnot0 : ¬ setCost (curCost b FStar c w st0.d st0.D) FStar ≤
        setCost (curCost b FStar c w st0.d st0.D) st0.F := by
      rw [hd0, hD0, hst0F, hcost0_E, hcost0_F]; norm_num
    have hltmu : mu w b.S₀ st0.F < mu w b.S₀ FStar := by rw [hst0F, hmuE, hmuF]; norm_num
    have h := algoStep_eq_c211 (oracle := oracle) hnot0 hltmu rfl (leTop_top _) (leTop_top _)
    have hy0 : st0.Y = none := rfl
    rw [hf3_0, hd0, hD0, hst0F, hy0] at h
    dsimp only at h
    norm_num at h
    exact h
  have hcur1 : curCost b FStar c w 0 1 = ![0, 0, -1] := by
    funext s
    rw [show b = ⟨∅, ⊥, ⊥, ⊤, ⊤⟩ from rfl, curCost_unconstrained_eq]
    fin_cases s <;> norm_num [FStar, c, w]
  have hst1F : st1.F = ∅ := by
    change oracle (curCost b FStar c w 0 1) = ∅
    dsimp only [oracle]
    rw [hcur1, setCost_empty, setCost_def, Finset.sum_pair (by decide)]
    norm_num
  refine ⟨by decide, by decide, hw_int, hspec, isPaperSpecLU_of_unit hspec, by simp [ℱ, FStar],
    hor, st0, st1, algoTrace_zero _ _ _ _ _, ?_, ?_, ?_, rfl, rfl, ?_⟩
  · rw [algoTrace_succ_running (algoTrace_zero oracle b FStar c w), hstep0]
  · rw [hst0F, hmuE, hmuF]; norm_num
  · rw [hst1F, hmuE, hmuF]; norm_num
  · rw [hst0F, hst1F]; simp

/-- On `Fin 2` with `F* = {0}`, `ℱ = {{0}, {0, 1}}`, `w ≡ 1`, `c = ![0, 0]`, and
`b = ⟨{1}, ⊥, ⊥, ⊤, -5⟩`, both `F*` and `S \ F*` are nonempty, `IsSpecLU` and `IsPaperSpecLU` hold,
and `(δ', Δ') = (0, 0)` makes `p' = canonDev F* w (b.lower F* w) (b.upper F* w) δ' Δ'` an
`IsOptimalDeviation` vector with `min_s w(s)p'(s) = Δ'`, `max_s w(s)p'(s) = δ' + Δ'`, and
`Δ' ≤ w(s)u(s)`, `w(s)ℓ(s) ≤ δ' + Δ'` for all `s`, yet `¬ leTop Δ' b.uout`. -/
theorem erratum_lemma8_proof_counterexample :
    let FStar : Finset (Fin 2) := {0}
    let ℱ : Set (Finset (Fin 2)) := {{0}, {0, 1}}
    let w : Fin 2 → ℝ := fun _ ↦ 1
    let c : Fin 2 → ℝ := ![0, 0]
    let b : SpecLUBounds (Fin 2) := ⟨{1}, ⊥, ⊥, ⊤, ((-5 : ℝ) : WithTop ℝ)⟩
    let δ' : ℝ := 0
    let Δ' : ℝ := 0
    let p' := canonDev FStar w (b.lower FStar w) (b.upper FStar w) δ' Δ'
    FStar.Nonempty ∧ (Finset.univ \ FStar).Nonempty ∧ HasIntReciprocalWeights w ∧
    IsSpecLU b FStar ∧ IsPaperSpecLU b FStar w ∧ FStar ∈ ℱ ∧
    IsOptimalDeviation ℱ FStar c w (b.lower FStar w) (b.upper FStar w) p' ∧
    Finset.univ.inf' Finset.univ_nonempty (fun s ↦ w s * p' s) = Δ' ∧
    Finset.univ.sup' Finset.univ_nonempty (fun s ↦ w s * p' s) = δ' + Δ' ∧
    (∀ s, leTop Δ' (scaleTop (w s) (b.upper FStar w s)) ∧
      botLe (scaleBot (w s) (b.lower FStar w s)) (δ' + Δ')) ∧
    ¬ leTop Δ' b.uout := by
  intro FStar ℱ w c b δ' Δ' p'
  have hw_int : HasIntReciprocalWeights w := fun _ ↦ ⟨1, Nat.one_pos, by simp [w]⟩
  have hspec : IsSpecLU b FStar := by
    refine ⟨by simp [b], by simp [b], fun h ↦ absurd h (by decide),
      fun _ ↦ WithTop.coe_le_coe.mpr (by norm_num), le_rfl, le_top⟩
  have hp0 : p' = 0 := by
    funext s
    dsimp only [p']
    fin_cases s
    · rw [canonDev_of_mem w _ _ _ _ (by simp [FStar]),
        SpecLUBounds.lower_of_mem_FStar _ _ _ (by simp [b]) (by simp [FStar]),
        SpecLUBounds.upper_of_mem_FStar _ _ _ (by simp [b]) (by simp [FStar])]
      simp [b, scaleBot_bot, scaleTop_top, δ', Δ']
    · exact canonDev_specLU_of_mem_S₀ _ _ _ _ _ (by simp [b])
  have hfeas : IsFeasibleDeviation ℱ FStar c (b.lower FStar w) (b.upper FStar w) p' := by
    refine ⟨⟨by simp [ℱ, FStar], fun F hF ↦ ?_⟩, fun s ↦ ?_⟩
    · rcases hF with rfl | rfl
      · exact le_rfl
      · simp [hp0, setCost_def, FStar, c]
    · fin_cases s
      · rw [hp0, SpecLUBounds.lower_of_mem_FStar _ _ _ (by simp [b]) (by simp [FStar]),
          SpecLUBounds.upper_of_mem_FStar _ _ _ (by simp [b]) (by simp [FStar])]
        simp [b]
      · rw [hp0, SpecLUBounds.lower_of_mem_S₀ _ _ _ (by simp [b]),
          SpecLUBounds.upper_of_mem_S₀ _ _ _ (by simp [b])]
        exact ⟨botLe_of_num le_rfl, leTop_of_num le_rfl⟩
  have hopt : IsOptimalDeviation ℱ FStar c w (b.lower FStar w) (b.upper FStar w) p' := by
    refine ⟨hfeas, fun q _ ↦ ?_⟩
    rw [hp0]
    simp only [weightedSpan_def, Pi.zero_apply, mul_zero, Finset.sup'_const, Finset.inf'_const,
      sub_self]
    exact weightedSpan_nonneg w q
  refine ⟨by decide, by decide, hw_int, hspec, isPaperSpecLU_of_unit hspec, by simp [ℱ, FStar],
    hopt, ?_, ?_, fun s ↦ ?_, ?_⟩
  · simp [hp0, Δ']
  · simp [hp0, δ', Δ']
  · fin_cases s
    · rw [SpecLUBounds.lower_of_mem_FStar _ _ _ (by simp [b]) (by simp [FStar]),
        SpecLUBounds.upper_of_mem_FStar _ _ _ (by simp [b]) (by simp [FStar])]
      simp [b]
    · rw [SpecLUBounds.lower_of_mem_S₀ _ _ _ (by simp [b]),
        SpecLUBounds.upper_of_mem_S₀ _ _ _ (by simp [b])]
      dsimp only [w, δ', Δ']
      rw [scaleTop_one, scaleBot_one, add_zero]
      exact ⟨leTop_of_num le_rfl, botLe_of_num le_rfl⟩
  · simp only [Δ', b, leTop_coe]
    norm_num

private lemma weightedSpan_unit_fin3 {p : Fin 3 → ℝ} {hi : ℝ}
    (h0 : p 0 = 0) (h1 : p 1 = hi) (h2_lo : 0 ≤ p 2) (h2_hi : p 2 ≤ hi) :
    weightedSpan (fun _ : Fin 3 ↦ 1) p = hi := by
  have hhi : 0 ≤ hi := h2_lo.trans h2_hi
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun s : Fin 3 ↦ (1 : ℝ) * p s) = hi := by
    refine le_antisymm (Finset.sup'_le _ _ fun s _ ↦ ?_)
      ((by simp [h1] : hi = (1 : ℝ) * p 1).le.trans
        (Finset.le_sup' (fun s : Fin 3 ↦ (1 : ℝ) * p s) (Finset.mem_univ 1)))
    fin_cases s <;> simp [h0, h1, hhi, h2_hi]
  have hinf : Finset.univ.inf' Finset.univ_nonempty (fun s : Fin 3 ↦ (1 : ℝ) * p s) = 0 := by
    refine le_antisymm
      ((Finset.inf'_le (fun s : Fin 3 ↦ (1 : ℝ) * p s) (Finset.mem_univ 0)).trans_eq (by simp [h0]))
      (Finset.le_inf' _ _ fun s _ ↦ ?_)
    fin_cases s <;> simp [h0, h1, hhi, h2_lo]
  rw [weightedSpan_def, hsup, hinf, sub_zero]

/-- Two `Fin 3` counterexamples with nonempty `S₀`, `F*`, and `S \ F*` satisfying `IsSpecLU` and
`IsPaperSpecLU`:
1. For `F* = {0, 1}`, `S₀ = {0}`, `ℱ = {{0, 1}, {2}}`, `w ≡ 1`, `c = ![0, 2, 1]`, and
   `b = ⟨{0}, 2, 1, 10, 10⟩`, `algoTrace` terminates at `.optimal 1 9` where `canonDev ... 1 9` has
   `weightedSpan = 10`, whereas `canonDev ... 1 1` is feasible with `weightedSpan = 2`.
2. For `F* = {0, 1}`, `S₀ = {0}`, `ℱ = {{0, 1}, {0}}`, `w ≡ 1`, `c = ![0, 1, 0]`, and
   `b = ⟨{0}, 0, -10, ⊤, ⊤⟩`, `algoTrace` takes one `.cont .c2_1_1 0 1` step and terminates at
   `.optimal 0 1`, yet `weightedSpan w (canonDev ... 0 1) = 1 ≠ 0`. -/
theorem erratum_thm10_S0_nonempty_counterexample :
    (let FStar : Finset (Fin 3) := {0, 1}
     let ℱ : Set (Finset (Fin 3)) := {{0, 1}, {2}}
     let w : Fin 3 → ℝ := fun _ ↦ 1
     let c : Fin 3 → ℝ := ![0, 2, 1]
     let b : SpecLUBounds (Fin 3) := ⟨{0}, (2 : ℝ), (1 : ℝ), (10 : ℝ), (10 : ℝ)⟩
     let oracle : (Fin 3 → ℝ) → Finset (Fin 3) :=
       fun cost ↦ if setCost cost {0, 1} ≤ setCost cost {2} then {0, 1} else {2}
     FStar.Nonempty ∧ (Finset.univ \ FStar).Nonempty ∧ HasIntReciprocalWeights w ∧
     IsSpecLU b FStar ∧ IsPaperSpecLU b FStar w ∧ FStar ∈ ℱ ∧ IsMinOracle ℱ oracle ∧
     algoTrace oracle b FStar c w 2 = .optimal 1 9 ∧
     IsFeasibleDeviation ℱ FStar c (b.lower FStar w) (b.upper FStar w)
       (canonDev FStar w (b.lower FStar w) (b.upper FStar w) 1 1) ∧
     weightedSpan w (canonDev FStar w (b.lower FStar w) (b.upper FStar w) 1 1) = 2 ∧
     weightedSpan w (canonDev FStar w (b.lower FStar w) (b.upper FStar w) 1 9) = 10) ∧
    (let FStar : Finset (Fin 3) := {0, 1}
     let ℱ : Set (Finset (Fin 3)) := {{0, 1}, {0}}
     let w : Fin 3 → ℝ := fun _ ↦ 1
     let c : Fin 3 → ℝ := ![0, 1, 0]
     let b : SpecLUBounds (Fin 3) := ⟨{0}, (0 : ℝ), (-10 : ℝ), ⊤, ⊤⟩
     let oracle : (Fin 3 → ℝ) → Finset (Fin 3) :=
       fun cost ↦ if setCost cost {0, 1} ≤ setCost cost {0} then {0, 1} else {0}
     FStar.Nonempty ∧ (Finset.univ \ FStar).Nonempty ∧ HasIntReciprocalWeights w ∧
     IsSpecLU b FStar ∧ IsPaperSpecLU b FStar w ∧ FStar ∈ ℱ ∧ IsMinOracle ℱ oracle ∧
     (∃ st0 st1 : AlgoState (Fin 3),
       algoTrace oracle b FStar c w 0 = .running st0 ∧
       algoStep oracle b FStar c w st0 = .cont .c2_1_1 0 1 st1) ∧
     algoTrace oracle b FStar c w 2 = .optimal 0 1 ∧
     weightedSpan w (canonDev FStar w (b.lower FStar w) (b.upper FStar w) 0 1) = 1) := by
  constructor
  · intro FStar ℱ w c b oracle
    have hw_int : HasIntReciprocalWeights w := fun _ ↦ ⟨1, Nat.one_pos, by simp [w]⟩
    have hspec : IsSpecLU b FStar := by
      refine ⟨?_, ?_, fun _ ↦ ?_, fun h ↦ absurd h (by simp [b, FStar]), ?_, ?_⟩
      · dsimp only [b]; exact botLeTop_of_num (by norm_num)
      · dsimp only [b]; exact botLeTop_of_num (by norm_num)
      · dsimp only [b]; exact WithBot.coe_le_coe.mpr (by norm_num)
      · dsimp only [b]; exact WithBot.coe_le_coe.mpr (by norm_num)
      · dsimp only [b]; exact WithTop.coe_le_coe.mpr (by norm_num)
    have hor : IsMinOracle ℱ oracle := isMinOracle_pair {0, 1} {2}
    let st0 := algoInit oracle b FStar c w
    have hd0 : st0.d = 0 := by
      dsimp only [st0]; rw [algoInit_d, initDelta_def]; dsimp only [b]; norm_num
    have hD0 : st0.D = 10 := by
      dsimp only [st0]; rw [algoInit_D, initDeltaShift_def]
    have hcur0 : curCost b FStar c w 0 10 = ![0, -8, -9] := by
      funext s
      rw [curCost_def]
      fin_cases s
      · rw [canonDev_specLU_of_mem_S₀ _ _ _ _ _ (by simp [b])]; norm_num [c]
      · rw [canonDev_specLU_of_mem_FStar (by intro _; positivity)
          ⟨by dsimp only [b]; exact botLe_of_num (by norm_num),
           by dsimp only [b]; exact leTop_of_num (by norm_num)⟩
          (by simp [FStar, b])]; norm_num [c, w]
      · rw [canonDev_specLU_of_notMem (by intro _; positivity)
          ⟨by dsimp only [b]; exact botLe_of_num (by norm_num),
           by dsimp only [b]; exact leTop_of_num (by norm_num)⟩
          (by simp [FStar, b])]; norm_num [c, w]
    have hcost0_F : setCost (curCost b FStar c w 0 10) {0, 1} = -8 := by
      rw [hcur0, setCost_def, Finset.sum_pair (by decide)]; norm_num
    have hcost0_2 : setCost (curCost b FStar c w 0 10) {2} = -9 := by
      simp [hcur0, setCost_def]
    have hst0F : st0.F = {2} := by
      change oracle (curCost b FStar c w st0.d st0.D) = {2}
      rw [hd0, hD0]
      dsimp only [oracle]
      rw [hcost0_F, hcost0_2]
      norm_num
    have hmuF : mu w b.S₀ FStar = 1 := by
      have hsdiff : FStar \ b.S₀ = {1} := by decide
      simp [mu_def, hsdiff, invWeightSum_def, w]
    have hmu2 : mu w b.S₀ ({2} : Finset (Fin 3)) = 1 := by
      have hsdiff : ({2} : Finset (Fin 3)) \ b.S₀ = {2} := by decide
      simp [mu_def, hsdiff, invWeightSum_def, w]
    have hf1_0 : f1 w b.S₀ FStar (curCost b FStar c w 0 10) {2} = 1 := by
      have hsdiff : FStar \ ({2} : Finset (Fin 3)) = {0, 1} := by decide
      rw [f1_def, hsdiff, hmuF, hcost0_F, hcost0_2]
      norm_num
    have hf2_0 : f2 w b.S₀ FStar 10 (curCost b FStar c w 0 10) 0 10 {2} = -1 := by
      have hsdiff : FStar \ ({2} : Finset (Fin 3)) = {0, 1} := by decide
      rw [f2_def, hsdiff, hmuF, hcost0_F, hcost0_2]
      norm_num
    let st1 : AlgoState (Fin 3) :=
      ⟨1, 9, none, some {2}, none, oracle (curCost b FStar c w 1 9)⟩
    have hstep0 : algoStep oracle b FStar c w st0 = .cont .c1_2_1 1 (-1) st1 := by
      have hnot0 : ¬ setCost (curCost b FStar c w st0.d st0.D) FStar ≤
          setCost (curCost b FStar c w st0.d st0.D) st0.F := by
        rw [hd0, hD0, hst0F, hcost0_F, hcost0_2]; norm_num
      have hmu0 : mu w b.S₀ st0.F = mu w b.S₀ FStar := by rw [hst0F, hmu2, hmuF]
      have hne : st0.F \ b.S₀ ≠ FStar \ b.S₀ := by rw [hst0F]; decide
      have hltIn : (10 : ℝ) < st0.d + st0.D +
          f1 w b.S₀ FStar (curCost b FStar c w st0.d st0.D) st0.F := by
        rw [hd0, hD0, hst0F, hf1_0]; norm_num
      have hOut : botLe b.lout
          (st0.D + f2 w b.S₀ FStar 10 (curCost b FStar c w st0.d st0.D) st0.d st0.D st0.F) := by
        rw [hd0, hD0, hst0F, hf2_0]
        dsimp only [b]; exact botLe_of_num (by norm_num)
      have h := algoStep_eq_c121 (oracle := oracle) hnot0 hmu0 hne
        (rfl : b.uin = ((10 : ℝ) : WithTop ℝ)) hltIn hOut
      rw [hd0, hD0, hst0F, hf1_0, hf2_0] at h
      dsimp only at h
      norm_num at h
      exact h
    have hcur1 : curCost b FStar c w 1 9 = ![0, -8, -8] := by
      funext s
      rw [curCost_def]
      fin_cases s
      · rw [canonDev_specLU_of_mem_S₀ _ _ _ _ _ (by simp [b])]; norm_num [c]
      · rw [canonDev_specLU_of_mem_FStar (by intro _; positivity)
          ⟨by dsimp only [b]; exact botLe_of_num (by norm_num),
           by dsimp only [b]; exact leTop_of_num (by norm_num)⟩
          (by simp [FStar, b])]; norm_num [c, w]
      · rw [canonDev_specLU_of_notMem (by intro _; positivity)
          ⟨by dsimp only [b]; exact botLe_of_num (by norm_num),
           by dsimp only [b]; exact leTop_of_num (by norm_num)⟩
          (by simp [FStar, b])]; norm_num [c, w]
    have hst1_opt : setCost (curCost b FStar c w st1.d st1.D) FStar ≤
        setCost (curCost b FStar c w st1.d st1.D) st1.F := by
      have h1d : st1.d = 1 := rfl
      have h1D : st1.D = 9 := rfl
      have hcostF : setCost (curCost b FStar c w 1 9) {0, 1} = -8 := by
        rw [hcur1, setCost_def, Finset.sum_pair (by decide)]; norm_num
      have hcost2 : setCost (curCost b FStar c w 1 9) {2} = -8 := by
        simp [hcur1, setCost_def]
      have hor1 : st1.F = {0, 1} := by
        change oracle (curCost b FStar c w 1 9) = {0, 1}
        dsimp only [oracle]
        rw [hcostF, hcost2]; norm_num
      rw [h1d, h1D, hor1]
    have hopt1 : algoStep oracle b FStar c w st1 = .optimal 1 9 :=
      algoStep_optimal_iff.mpr ⟨hst1_opt, rfl, rfl⟩
    have htrace1 : algoTrace oracle b FStar c w 1 = .running st1 := by
      rw [algoTrace_succ_running (algoTrace_zero oracle b FStar c w), hstep0]
    have htrace2 : algoTrace oracle b FStar c w 2 = .optimal 1 9 := by
      rw [algoTrace_succ_running htrace1, hopt1]
    have hfeas11 : IsFeasibleDeviation ℱ FStar c (b.lower FStar w) (b.upper FStar w)
        (canonDev FStar w (b.lower FStar w) (b.upper FStar w) 1 1) := by
      refine ⟨⟨by simp [ℱ, FStar], fun F hF ↦ ?_⟩,
        inBound_canonDev FStar w (botLeTop_specLU hspec (fun _ ↦ by norm_num [w])) 1 1⟩
      have hin : inBound b.lin b.uin (1 + 1) :=
        ⟨by dsimp only [b]; exact botLe_of_num (by norm_num),
         by dsimp only [b]; exact leTop_of_num (by norm_num)⟩
      have hout : inBound b.lout b.uout 1 :=
        ⟨by dsimp only [b]; exact botLe_of_num (by norm_num),
         by dsimp only [b]; exact leTop_of_num (by norm_num)⟩
      rw [← sub_nonpos, setCost_sub_canonDev_specLU FStar F c (fun _ ↦ by norm_num [w]) hin hout]
      rcases hF with rfl | rfl
      · simp [FStar]
      · have hcF : setCost c {0, 1} = 2 := by
          rw [setCost_def, Finset.sum_pair (by decide)]; norm_num [c]
        have hc2 : setCost c {2} = 1 := by simp [setCost_def, c]
        have hsdiff : ({0, 1} : Finset (Fin 3)) \ {2} = {0, 1} := by decide
        have hmu1 : mu w b.S₀ ({0, 1} : Finset (Fin 3)) = 1 := hmuF
        rw [hcF, hc2, hsdiff, hmu1, hmu2]
        norm_num
    have hspan_11 : weightedSpan w
        (canonDev FStar w (b.lower FStar w) (b.upper FStar w) 1 1) = 2 := by
      let p11 := canonDev FStar w (b.lower FStar w) (b.upper FStar w) 1 1
      have hp11_0 : p11 0 = 0 := canonDev_specLU_of_mem_S₀ _ _ _ _ _ (by simp [b])
      have hp11_1 : p11 1 = 2 := by
        dsimp only [p11]
        rw [canonDev_specLU_of_mem_FStar (by intro _; positivity)
          ⟨by dsimp only [b]; exact botLe_of_num (by norm_num),
           by dsimp only [b]; exact leTop_of_num (by norm_num)⟩ (by simp [FStar, b])]
        norm_num [w]
      have hp11_2 : p11 2 = 1 := by
        dsimp only [p11]
        rw [canonDev_specLU_of_notMem (by intro _; positivity)
          ⟨by dsimp only [b]; exact botLe_of_num (by norm_num),
           by dsimp only [b]; exact leTop_of_num (by norm_num)⟩ (by simp [FStar, b])]
        norm_num [w]
      exact weightedSpan_unit_fin3 hp11_0 hp11_1 (by linarith) (by linarith)
    have hspan_19 : weightedSpan w
        (canonDev FStar w (b.lower FStar w) (b.upper FStar w) 1 9) = 10 := by
      let p19 := canonDev FStar w (b.lower FStar w) (b.upper FStar w) 1 9
      have hp19_0 : p19 0 = 0 := canonDev_specLU_of_mem_S₀ _ _ _ _ _ (by simp [b])
      have hp19_1 : p19 1 = 10 := by
        dsimp only [p19]
        rw [canonDev_specLU_of_mem_FStar (by intro _; positivity)
          ⟨by dsimp only [b]; exact botLe_of_num (by norm_num),
           by dsimp only [b]; exact leTop_of_num (by norm_num)⟩ (by simp [FStar, b])]
        norm_num [w]
      have hp19_2 : p19 2 = 9 := by
        dsimp only [p19]
        rw [canonDev_specLU_of_notMem (by intro _; positivity)
          ⟨by dsimp only [b]; exact botLe_of_num (by norm_num),
           by dsimp only [b]; exact leTop_of_num (by norm_num)⟩ (by simp [FStar, b])]
        norm_num [w]
      exact weightedSpan_unit_fin3 hp19_0 hp19_1 (by linarith) (by linarith)
    exact ⟨by decide, by decide, hw_int, hspec, isPaperSpecLU_of_unit hspec, by simp [ℱ, FStar],
      hor, htrace2, hfeas11, hspan_11, hspan_19⟩
  · intro FStar ℱ w c b oracle
    have hw_int : HasIntReciprocalWeights w := fun _ ↦ ⟨1, Nat.one_pos, by simp [w]⟩
    have hspec : IsSpecLU b FStar := by
      refine ⟨by simp [b], by simp [b], fun _ ↦ le_rfl, fun h ↦ absurd h (by decide),
        WithBot.coe_le_coe.mpr (by norm_num), le_rfl⟩
    have hor : IsMinOracle ℱ oracle := isMinOracle_pair {0, 1} {0}
    let st0 := algoInit oracle b FStar c w
    have hd0 : st0.d = 0 := by
      dsimp only [st0]; rw [algoInit_d, initDelta_def]
    have hD0 : st0.D = 0 := by
      dsimp only [st0]; rw [algoInit_D, initDeltaShift_def]
    have hcur0 : curCost b FStar c w 0 0 = c := by
      funext s
      rw [curCost_def]
      fin_cases s
      · rw [canonDev_specLU_of_mem_S₀ _ _ _ _ _ (by simp [b])]; ring
      · rw [canonDev_specLU_of_mem_FStar (by intro _; positivity)
          ⟨by dsimp only [b]; exact botLe_of_num (by norm_num), leTop_top _⟩
          (by simp [FStar, b])]; ring
      · rw [canonDev_specLU_of_notMem (by intro _; positivity)
          ⟨by dsimp only [b]; exact botLe_of_num (by norm_num), leTop_top _⟩
          (by simp [FStar, b])]; ring
    have hcost0_F : setCost (curCost b FStar c w 0 0) {0, 1} = 1 := by
      rw [hcur0, setCost_def, Finset.sum_pair (by decide)]; norm_num [c]
    have hcost0_0 : setCost (curCost b FStar c w 0 0) {0} = 0 := by
      simp [hcur0, setCost_def, c]
    have hst0F : st0.F = {0} := by
      change oracle (curCost b FStar c w st0.d st0.D) = {0}
      rw [hd0, hD0]
      dsimp only [oracle]
      rw [hcost0_F, hcost0_0]
      norm_num
    have hmuF : mu w b.S₀ FStar = 1 := by
      have hsdiff : FStar \ b.S₀ = {1} := by decide
      simp [mu_def, hsdiff, invWeightSum_def, w]
    have hmu0 : mu w b.S₀ ({0} : Finset (Fin 3)) = 0 := by
      have hsdiff : ({0} : Finset (Fin 3)) \ b.S₀ = ∅ := by decide
      simp [mu_def, hsdiff]
    have hf3_0 : f3 w b.S₀ FStar (curCost b FStar c w 0 0) {0} = 1 := by
      rw [f3_def, hcost0_F, hcost0_0, hmuF, hmu0]; norm_num
    let st1 : AlgoState (Fin 3) :=
      ⟨0, 1, some {0}, none, none, oracle (curCost b FStar c w 0 1)⟩
    have hstep0 : algoStep oracle b FStar c w st0 = .cont .c2_1_1 0 1 st1 := by
      have hnot0 : ¬ setCost (curCost b FStar c w st0.d st0.D) FStar ≤
          setCost (curCost b FStar c w st0.d st0.D) st0.F := by
        rw [hd0, hD0, hst0F, hcost0_F, hcost0_0]; norm_num
      have hlt : mu w b.S₀ st0.F < mu w b.S₀ FStar := by rw [hst0F, hmu0, hmuF]; norm_num
      have h := algoStep_eq_c211 (oracle := oracle) hnot0 hlt rfl (leTop_top _) (leTop_top _)
      have hy0 : st0.Y = none := rfl
      rw [hd0, hD0, hst0F, hf3_0, hy0] at h
      dsimp only at h
      norm_num at h
      exact h
    have hcur1 : curCost b FStar c w 0 1 = ![0, 0, -1] := by
      funext s
      rw [curCost_def]
      fin_cases s
      · rw [canonDev_specLU_of_mem_S₀ _ _ _ _ _ (by simp [b])]; norm_num [c]
      · rw [canonDev_specLU_of_mem_FStar (by intro _; positivity)
          ⟨by dsimp only [b]; exact botLe_of_num (by norm_num), leTop_top _⟩
          (by simp [FStar, b])]; norm_num [c, w]
      · rw [canonDev_specLU_of_notMem (by intro _; positivity)
          ⟨by dsimp only [b]; exact botLe_of_num (by norm_num), leTop_top _⟩
          (by simp [FStar, b])]; norm_num [c, w]
    have hst1_opt : setCost (curCost b FStar c w st1.d st1.D) FStar ≤
        setCost (curCost b FStar c w st1.d st1.D) st1.F := by
      have h1d : st1.d = 0 := rfl
      have h1D : st1.D = 1 := rfl
      have hcostF : setCost (curCost b FStar c w 0 1) {0, 1} = 0 := by
        rw [hcur1, setCost_def, Finset.sum_pair (by decide)]; norm_num
      have hcost0 : setCost (curCost b FStar c w 0 1) {0} = 0 := by
        simp [hcur1, setCost_def]
      have hor1 : st1.F = {0, 1} := by
        change oracle (curCost b FStar c w 0 1) = {0, 1}
        dsimp only [oracle]
        rw [hcostF, hcost0]
        simp
      rw [h1d, h1D, hor1]
    have hopt1 : algoStep oracle b FStar c w st1 = .optimal 0 1 :=
      algoStep_optimal_iff.mpr ⟨hst1_opt, rfl, rfl⟩
    have htrace1 : algoTrace oracle b FStar c w 1 = .running st1 := by
      rw [algoTrace_succ_running (algoTrace_zero oracle b FStar c w), hstep0]
    have htrace2 : algoTrace oracle b FStar c w 2 = .optimal 0 1 := by
      rw [algoTrace_succ_running htrace1, hopt1]
    have hspan01 : weightedSpan w
        (canonDev FStar w (b.lower FStar w) (b.upper FStar w) 0 1) = 1 := by
      let p01 := canonDev FStar w (b.lower FStar w) (b.upper FStar w) 0 1
      have hp0 : p01 0 = 0 := canonDev_specLU_of_mem_S₀ _ _ _ _ _ (by simp [b])
      have hp1 : p01 1 = 1 := by
        dsimp only [p01]
        rw [canonDev_specLU_of_mem_FStar (by intro _; positivity)
          ⟨by dsimp only [b]; exact botLe_of_num (by norm_num), leTop_top _⟩ (by simp [FStar, b])]
        norm_num [w]
      have hp2 : p01 2 = 1 := by
        dsimp only [p01]
        rw [canonDev_specLU_of_notMem (by intro _; positivity)
          ⟨by dsimp only [b]; exact botLe_of_num (by norm_num), leTop_top _⟩ (by simp [FStar, b])]
        norm_num [w]
      exact weightedSpan_unit_fin3 hp0 hp1 (by linarith) (by linarith)
    exact ⟨by decide, by decide, hw_int, hspec, isPaperSpecLU_of_unit hspec, by simp [ℱ, FStar],
      hor, ⟨st0, st1, algoTrace_zero oracle b FStar c w, hstep0⟩, htrace2, hspan01⟩

end AlgorithmErrata

end Papers.arxiv_2302_13414
