module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Cocco, Albert Guillén i Fàbregas,
   Josep Font-Segura, "A Refinement of Expurgation", arXiv:2307.12162,
   https://arxiv.org/abs/2307.12162, DOI: https://doi.org/10.1109/TIT.2024.3388563. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCoding.Basic
public import PaperLib.InformationTheory.ChannelCoding.Expurgation
public import Papers.arxiv_2307_12162.Basic
public import Papers.arxiv_2307_12162.ExpurgationRefinement

/-!
# $\mathrm{BSC}(1/5)$ Channel Computations, Lemma 1 Disproof, and Joint Non-Vacuity Witness

Concrete benchmark computations and non-vacuity / source-erratum witnesses for Giuseppe Cocco,
Albert Guill\'en i F\`abregas, and Josep Font-Segura, *A Refinement of Expurgation*
(`TIT_Expu_ArXiv.tex`):

1. Closed-form Bhattacharyya moment, positive-overlap mass, optimal expurgation order existence,
   and quantitative bounds on the $n$-shot $\mathrm{BSC}(1/5)$ channel `bscOneFifthZMod2` over
   `ZMod 2`.
2. `disproof_lemma1`: compiling counterexample disproving Lemma 1 (`\label{th:lb_exp}`) under all
   stated hypotheses (including optimal order $\hat{\rho}_n$, $\gamma_n \to \infty$,
   $\frac{1}{n}\log_2 \gamma_n \to 0$, and $\delta_n \to 0$) on the $n$-shot $\mathrm{BSC}(1/5)$
   with i.i.d. uniform mother codebooks at $R = 1/10$, $\epsilon = 3$, and $n = 1$.
3. `expurgationRefinement_subsetXor_witness`: joint intended-domain non-vacuity witness pairing
   the $n$-shot $\mathrm{BSC}(1/5)$ on `ZMod 2` with the strictly pairwise-independent non-i.i.d.
   `subsetXorCodebook` ensemble (`¬ iIndepFun`), simultaneously satisfying `repaired_lemma1` and
   `expurgationRefinement_with_vanishing_slack`.

## Main declarations

* `Papers.arxiv_2307_12162.bscOneFifthZMod2`,
  `Papers.arxiv_2307_12162.bscOneFifthZMod2_def`,
  `Papers.arxiv_2307_12162.bhattacharyyaMoment_bscOneFifthZMod2_uniform`,
  `Papers.arxiv_2307_12162.bhattacharyyaPosMass_bscOneFifthZMod2_uniform`,
  `Papers.arxiv_2307_12162.exists_isOptimalExpurgationOrder_bscOneFifthZMod2`,
  `Papers.arxiv_2307_12162.isOptimalExpurgationOrder_bscOneFifthZMod2_bounds`
* `Papers.arxiv_2307_12162.disproof_lemma1`
* `Papers.arxiv_2307_12162.expurgationRefinement_subsetXor_witness`

## Source correspondence

From `TIT_Expu_ArXiv.tex`:
* `\label{th:lb_exp}` (`lines 125–131`): `disproof_lemma1`.
* `\label{theo:1}` (`lines 100–106`): `expurgationRefinement_subsetXor_witness`.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory InformationTheory ProbabilityTheory Finset

namespace Papers.arxiv_2307_12162

/-! ### $\mathrm{BSC}(1/5)$ over `ZMod 2` -/

section BSCOneFifth

/-- Binary symmetric channel on `ZMod 2` with crossover probability `1 / 5`. -/
noncomputable def bscOneFifthZMod2 : ZMod 2 → PMF (ZMod 2) :=
  symChannel (ZMod 2) (by decide) (1 / 5) (by norm_num) (by norm_num)

/-- Definitional unfolding of `bscOneFifthZMod2`. -/
theorem bscOneFifthZMod2_def :
    bscOneFifthZMod2 = symChannel (ZMod 2) (by decide) (1 / 5) (by norm_num) (by norm_num) :=
  rfl

private lemma bhattacharyyaCoeff_bscOneFifthZMod2_ne {x x' : ZMod 2} (hxx' : x ≠ x') :
    bhattacharyyaCoeff bscOneFifthZMod2 x x' = 4 / 5 := by
  rw [bscOneFifthZMod2_def, bhattacharyyaCoeff_symChannel_two_ne (by decide) (ZMod.card 2)
    (1 / 5) (by norm_num) (by norm_num) hxx']
  have hsqrt : Real.sqrt ((1 / 5 : ℝ) * (1 - 1 / 5)) = 2 / 5 := by
    rw [show (1 / 5 : ℝ) * (1 - 1 / 5) = (2 / 5 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt]; norm_num

/-- Closed-form Bhattacharyya `s`-moment of `bscOneFifthZMod2` under the uniform input
distribution on `ZMod 2`: `(1 + (4 / 5 : ℝ) ^ s) / 2`. -/
theorem bhattacharyyaMoment_bscOneFifthZMod2_uniform (s : ℝ) :
    bhattacharyyaMoment bscOneFifthZMod2 (PMF.uniformFintype (ZMod 2)) s =
      (1 + (4 / 5 : ℝ) ^ s) / 2 := by
  have hsum : ∀ g : ZMod 2 → ℝ, ∑ x : ZMod 2, g x = g 0 + g 1 := fun g ↦ Fin.sum_univ_two g
  rw [bhattacharyyaMoment_def, hsum]
  simp_rw [hsum]
  have hQ : ∀ x : ZMod 2, (PMF.uniformFintype (ZMod 2) x).toReal = 1 / 2 := fun x ↦ by
    rw [PMF.uniformFintype_apply, ZMod.card, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Nat.cast_ofNat, one_div]
  simp only [hQ, bhattacharyyaCoeff_self, Real.one_rpow, mul_one,
    bhattacharyyaCoeff_bscOneFifthZMod2_ne (by decide : (0 : ZMod 2) ≠ 1),
    bhattacharyyaCoeff_bscOneFifthZMod2_ne (by decide : (1 : ZMod 2) ≠ 0)]
  ring

/-- Positive-overlap mass of `bscOneFifthZMod2` under the uniform input distribution on `ZMod 2`
equals `1`. -/
theorem bhattacharyyaPosMass_bscOneFifthZMod2_uniform :
    bhattacharyyaPosMass bscOneFifthZMod2 (PMF.uniformFintype (ZMod 2)) = 1 := by
  have hlim1 := tendsto_bhattacharyyaMoment_nhdsGT_zero
    bscOneFifthZMod2 (PMF.uniformFintype (ZMod 2))
  have hlim2 : Tendsto (fun s : ℝ ↦ (1 + (4 / 5 : ℝ) ^ s) / 2) (𝓝[>] 0) (𝓝 1) := by
    have h0 : Tendsto (fun s : ℝ ↦ (4 / 5 : ℝ) ^ s) (𝓝 0) (𝓝 1) := by
      simpa [Real.rpow_zero] using
        (Real.continuous_const_rpow (by norm_num : (4 / 5 : ℝ) ≠ 0)).tendsto 0
    have h1 : Tendsto (fun s : ℝ ↦ (1 + (4 / 5 : ℝ) ^ s) / 2) (𝓝 0) (𝓝 ((1 + 1) / 2)) :=
      (tendsto_const_nhds.add h0).div_const 2
    norm_num at h1
    exact h1.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique hlim1
    (hlim2.congr fun s ↦ (bhattacharyyaMoment_bscOneFifthZMod2_uniform s).symm)

private lemma expurgationObj_eq_of_moment_eq {α₁ β₁ α₂ β₂ : Type*} [Fintype α₁] [Fintype β₁]
    [Fintype α₂] [Fintype β₂] (n : ℕ) (W₁ : α₁ → PMF β₁) (Q₁ : PMF α₁)
    (W₂ : α₂ → PMF β₂) (Q₂ : PMF α₂) (R ρ : ℝ)
    (hmom : bhattacharyyaMoment W₁ Q₁ (1 / ρ) = bhattacharyyaMoment W₂ Q₂ (1 / ρ)) :
    expurgationObj n W₁ Q₁ R ρ = expurgationObj n W₂ Q₂ R ρ := by
  rw [expurgationObj_def, expurgationObj_def, expurgationAuxExponent_def,
    expurgationAuxExponent_def, hmom]

/-- Existence of a finite optimal expurgation order at blocklength `1` and rate `1 / 10` for
`bscOneFifthZMod2` under the uniform distribution on `ZMod 2`. -/
theorem exists_isOptimalExpurgationOrder_bscOneFifthZMod2 :
    ∃ ρ : ℝ,
      IsOptimalExpurgationOrder 1 bscOneFifthZMod2 (PMF.uniformFintype (ZMod 2)) (1 / 10) ρ := by
  have hQ_bool : ∀ b : Bool, PMF.uniformFintype Bool b = (2 : ℝ≥0∞)⁻¹ := fun b ↦ by
    rw [PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
  obtain ⟨ρ, hρ⟩ := exists_isOptimalExpurgationOrder_symChannel_bool_uniform hQ_bool
  refine ⟨ρ, hρ.one_le, fun ρ' hρ' ↦ ?_⟩
  change expurgationObj 1 bscOneFifthZMod2 (PMF.uniformFintype (ZMod 2)) (1 / 10) ρ' ≤
    expurgationObj 1 bscOneFifthZMod2 (PMF.uniformFintype (ZMod 2)) (1 / 10) ρ
  have heq : ∀ r : ℝ,
      expurgationObj 1 bscOneFifthZMod2 (PMF.uniformFintype (ZMod 2)) (1 / 10) r =
        expurgationObj 1 _ (PMF.uniformFintype Bool) (1 / 10) r := fun r ↦
    expurgationObj_eq_of_moment_eq 1 _ _ _ _ (1 / 10) r
      (by rw [bhattacharyyaMoment_bscOneFifthZMod2_uniform,
        bhattacharyyaMoment_symChannel_bool_uniform hQ_bool])
  rw [heq ρ', heq ρ]
  exact hρ.le hρ'

/-- Quantitative localization and strict positivity for every optimal expurgation order on
`bscOneFifthZMod2` at `n = 1`, `R = 1 / 10`, and uniform input on `ZMod 2`: `1 ≤ ρ < 5 / 3`,
`3 / 70 < expurgationObj 1 ...`, and `(3 / 70 : WithTop ℝ) < expurgatedExponent 1 ...`. -/
theorem isOptimalExpurgationOrder_bscOneFifthZMod2_bounds {ρ : ℝ}
    (hρ : IsOptimalExpurgationOrder 1 bscOneFifthZMod2 (PMF.uniformFintype (ZMod 2)) (1 / 10) ρ) :
    (1 ≤ ρ ∧ ρ < 5 / 3) ∧
      3 / 70 < expurgationObj 1 bscOneFifthZMod2 (PMF.uniformFintype (ZMod 2)) (1 / 10) ρ ∧
      ((3 / 70 : ℝ) : WithTop ℝ) <
        expurgatedExponent 1 bscOneFifthZMod2 (PMF.uniformFintype (ZMod 2)) (1 / 10) := by
  have hQ_bool : ∀ b : Bool, PMF.uniformFintype Bool b = (2 : ℝ≥0∞)⁻¹ := fun b ↦ by
    rw [PMF.uniformFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
  obtain ⟨hbd, hobj, _⟩ := isOptimalExpurgationOrder_symChannel_bool_uniform_bounds hQ_bool
    (by
      refine ⟨hρ.one_le, fun ρ' hρ' ↦ ?_⟩
      change expurgationObj 1 _ (PMF.uniformFintype Bool) (1 / 10) ρ' ≤
        expurgationObj 1 _ (PMF.uniformFintype Bool) (1 / 10) ρ
      have heq : ∀ r : ℝ,
          expurgationObj 1 _ (PMF.uniformFintype Bool) (1 / 10) r =
            expurgationObj 1 bscOneFifthZMod2 (PMF.uniformFintype (ZMod 2)) (1 / 10) r :=
        fun r ↦ expurgationObj_eq_of_moment_eq 1 _ _ _ _ (1 / 10) r
          (by rw [bhattacharyyaMoment_bscOneFifthZMod2_uniform,
            bhattacharyyaMoment_symChannel_bool_uniform hQ_bool])
      rw [heq ρ', heq ρ]
      exact hρ.le hρ')
  have hobj' : 3 / 70 <
      expurgationObj 1 bscOneFifthZMod2 (PMF.uniformFintype (ZMod 2)) (1 / 10) ρ := by
    have heq := expurgationObj_eq_of_moment_eq 1 bscOneFifthZMod2 (PMF.uniformFintype (ZMod 2))
      _ (PMF.uniformFintype Bool) (1 / 10) ρ
      (by rw [bhattacharyyaMoment_bscOneFifthZMod2_uniform,
        bhattacharyyaMoment_symChannel_bool_uniform hQ_bool])
    exact heq ▸ hobj
  have hexp' : ((3 / 70 : ℝ) : WithTop ℝ) <
      expurgatedExponent 1 bscOneFifthZMod2 (PMF.uniformFintype (ZMod 2)) (1 / 10) := by
    rw [hρ.expurgatedExponent_eq, WithTop.coe_lt_coe]; exact hobj'
  exact ⟨hbd, hobj', hexp'⟩

end BSCOneFifth

/-! ### Disproof of Lemma 1 (`\label{th:lb_exp}`) and joint intended-domain witness -/

section Lemma1DisproofAndWitness

private lemma tendsto_sqrt_atTop_witness : Tendsto Real.sqrt atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨max b 0 ^ 2, fun x hx ↦ ?_⟩
  exact (Real.sqrt_sq (le_max_right b 0) ▸ Real.sqrt_le_sqrt hx).trans' (le_max_left b 0)

private lemma tendsto_two_rpow_atTop_witness : Tendsto (fun x : ℝ ↦ (2 : ℝ) ^ x) atTop atTop := by
  have heq : (fun x : ℝ ↦ (2 : ℝ) ^ x) = fun x ↦ Real.exp (Real.log 2 * x) := by
    ext x; rw [Real.rpow_def_of_pos zero_lt_two, mul_comm]
  rw [heq]
  exact Real.tendsto_exp_atTop.comp
    (Tendsto.const_mul_atTop (Real.log_pos one_lt_two) tendsto_id)

/-- Counterexample refuting the naive `1 - 1 / γ n` tail bound for mother codebooks of size
`motherMsgCount R ε n`: for the $n$-shot $\mathrm{BSC}(1/5)$ on `ZMod 2` at `R = 1 / 10`, `ε = 3`,
i.i.d. uniform mother codebooks, constant optimal order `ρ_hat n = ρ₀`, and valid positive
sequences `γ n = 2 ^ (√n / 40)` (`γ n → ∞`, `log₂(γ n) / n → 0`) and
`δ n = (ρ_hat n / n) * log₂(γ n) → 0`, at blocklength `n = 1` (`motherMsgCount (1 / 10) 3 1 = 8`)
and message `0`, the tail probability strictly fails to reach `1 - 1 / γ 1`. -/
theorem disproof_lemma1 :
    ∃ (ρ₀ : ℝ),
      let R : ℝ := 1 / 10
      let ε : ℝ := 3
      let W : ∀ n, (Fin n → ZMod 2) → PMF (Fin n → ZMod 2) :=
        fun n ↦ dmcBlockChannel bscOneFifthZMod2 n
      let Q : ∀ n, PMF (Fin n → ZMod 2) := fun n ↦ PMF.uniformFintype (Fin n → ZMod 2)
      let μ : ∀ n, Measure (Fin (motherMsgCount R ε n) → (Fin n → ZMod 2)) :=
        fun n ↦ iidUniformCodebookMeasure (Fin n → ZMod 2) (motherMsgCount R ε n)
      let X : ∀ n, Fin (motherMsgCount R ε n) →
          (Fin (motherMsgCount R ε n) → (Fin n → ZMod 2)) → (Fin n → ZMod 2) :=
        fun _ m c ↦ c m
      let ρ_hat : ℕ → ℝ := fun _ ↦ ρ₀
      let γ : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ (Real.sqrt (n : ℝ) / 40)
      let δ : ℕ → ℝ := fun n ↦ (ρ_hat n / (n : ℝ)) * Real.logb 2 (γ n)
      (∀ n, IsPairwiseIndepCodebook (X n) (Q n) (μ n)) ∧
      (∀ n ≥ 1, IsOptimalExpurgationOrder n (W n) (Q n) R (ρ_hat n)) ∧
      (∀ n, 0 < γ n) ∧
      Tendsto γ atTop atTop ∧
      Tendsto (fun n ↦ Real.logb 2 (γ n) / (n : ℝ)) atTop (𝓝 0) ∧
      (∀ n ≥ 1, 0 < δ n) ∧
      Tendsto δ atTop (𝓝 0) ∧
      motherMsgCount R ε 1 = 8 ∧
      (μ 1).real {ω | ((expurgationObj 1 (W 1) (Q 1) R (ρ_hat 1) - δ 1 : ℝ) : WithTop ℝ) <
        errExponent 1 (mlErrProb (W 1) (fun i ↦ X 1 i ω)
          ⟨0, motherMsgCount_pos R (by norm_num) 1⟩)} < 1 - 1 / γ 1 := by
  obtain ⟨ρ₀, hρ₀⟩ := exists_isOptimalExpurgationOrder_bscOneFifthZMod2
  obtain ⟨⟨hρ₀_ge, hρ₀_lt⟩, hobj_gt, _⟩ := isOptimalExpurgationOrder_bscOneFifthZMod2_bounds hρ₀
  refine ⟨ρ₀, ?_⟩
  intro R ε W Q μ X ρ_hat γ δ
  have hcode : ∀ n, IsPairwiseIndepCodebook (X n) (Q n) (μ n) := fun n ↦
    ⟨fun m ↦ measurable_pi_apply m,
      fun m ↦ iidUniformCodebook_eval_map (Fin n → ZMod 2) (motherMsgCount R ε n) m,
      iidUniformCodebook_pairwise_indepFun (Fin n → ZMod 2) (motherMsgCount R ε n)⟩
  have hopt : ∀ n ≥ 1, IsOptimalExpurgationOrder n (W n) (Q n) R (ρ_hat n) := fun n hn ↦ by
    dsimp [W, Q, ρ_hat]; rw [pmfUniform_pi_zmod2 n]
    exact (isOptimalExpurgationOrder_dmcBlockChannel_pi hn bscOneFifthZMod2
      (PMF.uniformFintype (ZMod 2)) R ρ₀).mpr hρ₀
  have hγ_pos : ∀ n, 0 < γ n := fun n ↦ Real.rpow_pos_of_pos zero_lt_two _
  have hγ_tendsto : Tendsto γ atTop atTop := tendsto_two_rpow_atTop_witness.comp
    ((tendsto_sqrt_atTop_witness.comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num))
  have hlog_eq : ∀ n, Real.logb 2 (γ n) = Real.sqrt (n : ℝ) / 40 := fun n ↦ by
    dsimp [γ]; exact Real.logb_rpow zero_lt_two one_lt_two.ne'
  have hlog_div : Tendsto (fun n ↦ Real.logb 2 (γ n) / (n : ℝ)) atTop (𝓝 0) := by
    have hinv_sqrt : Tendsto (fun n : ℕ ↦ (40 * Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_sqrt_atTop_witness.comp tendsto_natCast_atTop_atTop).const_mul_atTop
          (by norm_num))
    have hlim' : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ) / 40) / (n : ℝ)) atTop (𝓝 0) := by
      refine hinv_sqrt.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
        Real.mul_self_sqrt hn_pos.le
      calc
        (40 * Real.sqrt (n : ℝ))⁻¹ =
            Real.sqrt (n : ℝ) / (40 * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ))) := by
          field_simp [hsqrt_ne]
        _ = (Real.sqrt (n : ℝ) / 40) / (n : ℝ) := by rw [hsq]; ring
    exact hlim'.congr fun n ↦ (hlog_eq n).symm ▸ rfl
  have hδ_pos : ∀ n ≥ 1, 0 < δ n := fun n hn ↦ by
    dsimp [δ, ρ_hat]; rw [hlog_eq n]
    exact mul_pos (div_pos (zero_lt_one.trans_le hρ₀_ge) (Nat.cast_pos.mpr hn))
      (div_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)) (by norm_num))
  have hδ_tendsto : Tendsto δ atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ ρ₀ * (Real.logb 2 (γ n) / (n : ℝ))) atTop (𝓝 (ρ₀ * 0)) :=
      tendsto_const_nhds.mul hlog_div
    rw [mul_zero] at h1
    exact h1.congr fun n ↦ by dsimp [δ, ρ_hat]; ring
  have hM1 : motherMsgCount R ε 1 = 8 := by
    dsimp [R, ε]; rw [motherMsgCount_def, msgCount_eq_two_at_one_one_tenth]; norm_num
  have hfail :
      (μ 1).real {ω | ((expurgationObj 1 (W 1) (Q 1) R (ρ_hat 1) - δ 1 : ℝ) : WithTop ℝ) <
        errExponent 1 (mlErrProb (W 1) (fun i ↦ X 1 i ω)
          ⟨0, motherMsgCount_pos R (by norm_num) 1⟩)} < 1 - 1 / γ 1 := by
    have hδ1 : δ 1 = ρ₀ / 40 := by
      dsimp [δ, ρ_hat]; rw [hlog_eq 1, Nat.cast_one, div_one, Real.sqrt_one]; ring
    have hobj1 : expurgationObj 1 (W 1) (Q 1) R (ρ_hat 1) =
        expurgationObj 1 bscOneFifthZMod2 (PMF.uniformFintype (ZMod 2)) R ρ₀ := by
      dsimp [W, Q, ρ_hat]; rw [pmfUniform_pi_zmod2 1]
      exact expurgationObj_dmcBlockChannel_pi le_rfl bscOneFifthZMod2
        (PMF.uniformFintype (ZMod 2)) R ρ₀
    have hthresh_pos : 0 < expurgationObj 1 (W 1) (Q 1) R (ρ_hat 1) - δ 1 := by
      rw [hobj1, hδ1]; dsimp [R] at hobj_gt ⊢; linarith
    let m₀ : Fin (motherMsgCount R ε 1) := ⟨0, motherMsgCount_pos R (by norm_num) 1⟩
    let S : Set (Fin (motherMsgCount R ε 1) → (Fin 1 → ZMod 2)) :=
      {ω | ((expurgationObj 1 (W 1) (Q 1) R (ρ_hat 1) - δ 1 : ℝ) : WithTop ℝ) <
        errExponent 1 (mlErrProb (W 1) (fun i ↦ X 1 i ω) m₀)}
    have hinj : ∀ ω₁ ∈ S, ∀ ω₂ ∈ S, ω₁ m₀ = ω₂ m₀ → ω₁ = ω₂ := by
      intro ω₁ hω₁ ω₂ hω₂ heq
      have hno_col : ∀ ω ∈ S, ∀ k : Fin (motherMsgCount R ε 1), k ≠ m₀ → ω k ≠ ω m₀ := by
        intro ω hω k hk heq_k
        have h1 := mlErrProb_eq_one_of_exists_ne_eq (W 1) (fun i ↦ X 1 i ω) m₀ ⟨k, hk, heq_k⟩
        have hlt_0 : ((0 : ℝ) : WithTop ℝ) < errExponent 1 1 :=
          (WithTop.coe_lt_coe.mpr hthresh_pos).trans (h1 ▸ hω)
        rw [errExponent_of_pos 1 zero_lt_one, Real.logb_one, neg_zero, zero_div,
          WithTop.coe_lt_coe] at hlt_0
        exact lt_irrefl 0 hlt_0
      funext k
      by_cases hk : k = m₀
      · subst hk; exact heq
      · have hk1 : ω₁ k ≠ ω₁ m₀ := hno_col ω₁ hω₁ k hk
        have hk2 : ω₂ k ≠ ω₁ m₀ := heq ▸ hno_col ω₂ hω₂ k hk
        by_contra hne
        have hcard3 : ({ω₁ m₀, ω₁ k, ω₂ k} : Finset (Fin 1 → ZMod 2)).card ≤ 2 := by
          have hle := Finset.card_le_univ ({ω₁ m₀, ω₁ k, ω₂ k} : Finset (Fin 1 → ZMod 2))
          simpa [Fintype.card_fun, ZMod.card] using hle
        rw [Finset.card_insert_of_notMem, Finset.card_pair hne] at hcard3
        · omega
        · simp [hk1.symm, hk2.symm]
    classical
    let F : Finset (Fin (motherMsgCount R ε 1) → (Fin 1 → ZMod 2)) :=
      Finset.univ.filter (· ∈ S)
    have hF_card : F.card ≤ 2 := by
      have hle : F.card ≤ (Finset.univ : Finset (Fin 1 → ZMod 2)).card :=
        Finset.card_le_card_of_injOn (fun ω ↦ ω m₀)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun ω₁ h₁ ω₂ h₂ heq ↦ hinj ω₁ (Finset.mem_filter.mp h₁).2 ω₂
            (Finset.mem_filter.mp h₂).2 heq)
      simpa [Fintype.card_fun, ZMod.card] using hle
    have hμ1_eq : μ 1 =
        (PMF.uniformFintype (Fin (motherMsgCount R ε 1) → (Fin 1 → ZMod 2))).toMeasure := by
      dsimp [μ]; rw [iidUniformCodebookMeasure_def, ← pmfUniformFintype_pi]
    have hS_real : (μ 1).real S ≤ 1 / 128 := by
      have hS_meas : MeasurableSet S := (Set.to_countable S).measurableSet
      rw [measureReal_def, hμ1_eq, PMF.toMeasure_apply _ hS_meas, tsum_fintype]
      have hsum_F : ∑ ω : Fin (motherMsgCount R ε 1) → (Fin 1 → ZMod 2),
          S.indicator (PMF.uniformFintype _) ω = (F.card : ℝ≥0∞) * (256 : ℝ≥0∞)⁻¹ := by
        have hind_F : ∀ ω, S.indicator (PMF.uniformFintype
            (Fin (motherMsgCount R ε 1) → (Fin 1 → ZMod 2))) ω =
            if ω ∈ F then (256 : ℝ≥0∞)⁻¹ else 0 := fun ω ↦ by
          by_cases hω : ω ∈ S
          · have hωF : ω ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω⟩
            rw [Set.indicator_of_mem hω, ite_eq_left hωF, PMF.uniformFintype_apply,
              Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ZMod.card,
              hM1]
            norm_num
          · exact (Set.indicator_of_notMem hω _).trans
              (ite_eq_right (fun h ↦ hω (Finset.mem_filter.mp h).2)).symm
        simp_rw [hind_F, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul]
      rw [hsum_F, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv,
        ENNReal.toReal_ofNat]
      have hF_real : (F.card : ℝ) ≤ 2 := by exact_mod_cast hF_card
      linarith
    have hγ1 : γ 1 = (2 : ℝ) ^ (1 / 40 : ℝ) := by dsimp [γ]; norm_num
    have hpow_cmp : ((2 : ℝ) ^ (-(1 / 40 : ℝ))) ^ (40 : ℕ) < (127 / 128 : ℝ) ^ (40 : ℕ) := by
      have h1 : ((2 : ℝ) ^ (-(1 / 40 : ℝ))) ^ (40 : ℕ) = 1 / 2 := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 40 : ℝ))) 40, ← Real.rpow_mul zero_le_two]
        norm_num
      have hbern := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ -(1 / 128)) 40
      have h127 : (127 / 128 : ℝ) = 1 + (-(1 / 128 : ℝ)) := by norm_num
      linarith
    have hpow_lt : (2 : ℝ) ^ (-(1 / 40 : ℝ)) < 127 / 128 :=
      (pow_lt_pow_iff_left₀ (Real.rpow_nonneg zero_le_two _) (by norm_num) (by decide)).mp hpow_cmp
    have hinv_γ1 : 1 / γ 1 = (2 : ℝ) ^ (-(1 / 40 : ℝ)) := by
      rw [hγ1, one_div, ← Real.rpow_neg zero_le_two]
    linarith
  exact ⟨hcode, hopt, hγ_pos, hγ_tendsto, hlog_div, hδ_pos, hδ_tendsto, hM1, hfail⟩

/-- Joint intended-domain non-vacuity witness pairing the $n$-shot $\mathrm{BSC}(1/5)$ on
`ZMod 2` and uniform input law with the strictly pairwise-independent non-i.i.d.
`subsetXorCodebook` ensemble (`R = 1 / 10`, `ε = 1`, `ε₁ = 1 / 2`,
`k n = Nat.clog 2 (motherMsgCount (1 / 10) 1 n + 1)`), simultaneously realizing pairwise
independence, `¬ iIndepFun`, optimal order attainment with strictly positive expurgated exponent
`> 3 / 70`, vanishing slack `δ n → 0`, the repaired per-message tail bound, and the asymptotic
concentration limit `Tendsto ... atTop (𝓝 1)`. -/
theorem expurgationRefinement_subsetXor_witness :
    ∃ (ρ₀ : ℝ),
      let R : ℝ := 1 / 10
      let ε : ℝ := 1
      let ε₁ : ℝ := 1 / 2
      let k : ℕ → ℕ := fun n ↦ Nat.clog 2 (motherMsgCount R ε n + 1)
      let W : ∀ n, (Fin n → ZMod 2) → PMF (Fin n → ZMod 2) :=
        fun n ↦ dmcBlockChannel bscOneFifthZMod2 n
      let Q : ∀ n, PMF (Fin n → ZMod 2) := fun n ↦ PMF.uniformFintype (Fin n → ZMod 2)
      let μ : ∀ n, Measure (Fin n → Fin (k n) → ZMod 2) :=
        fun n ↦ subsetXorMeasure (k n) n
      let X : ∀ n, Fin (motherMsgCount R ε n) →
          (Fin n → Fin (k n) → ZMod 2) → (Fin n → ZMod 2) :=
        fun n ↦ subsetXorCodebook (k n) (motherMsgCount R ε n) n
      let γ : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ Real.sqrt ((n : ℝ) / ρ₀)
      let δ : ℕ → ℝ := fun n ↦ (ρ₀ / (n : ℝ)) * Real.logb 2 (γ n)
      (∀ n ≥ 1, IsPairwiseIndepCodebook (X n) (Q n) (μ n)) ∧
      (∀ n ≥ 1, ¬ iIndepFun (X n) (μ n)) ∧
      (∀ n ≥ 1, IsOptimalExpurgationOrder n (W n) (Q n) R ρ₀ ∧
        ((3 / 70 : ℝ) : WithTop ℝ) < expurgatedExponent n (W n) (Q n) R) ∧
      (∀ n, 0 < γ n) ∧
      Tendsto γ atTop atTop ∧
      (∀ n ≥ 1, 0 < δ n) ∧
      Tendsto δ atTop (𝓝 0) ∧
      (∀ n ≥ 1, ∀ m : Fin (motherMsgCount R ε n),
        1 - ((motherMsgCount R ε n - 1 : ℕ) : ℝ) / ((2 : ℝ) ^ ((n : ℝ) * R) * γ n) ≤
          (μ n).real {ω | ((expurgationObj n (W n) (Q n) R ρ₀ - δ n : ℝ) : WithTop ℝ) <
            errExponent n (mlErrProb (W n) (fun i ↦ X n i ω) m)}) ∧
      Tendsto (fun n ↦ (μ n).real {ω | (msgCount R n : ℝ) * (1 + ε₁) ≤
        (goodCodewordCount (W n) n (expurgationObj n (W n) (Q n) R ρ₀ - δ n)
          (fun m ↦ X n m ω) : ℝ)}) atTop (𝓝 1) := by
  obtain ⟨ρ₀, hρ₀⟩ := exists_isOptimalExpurgationOrder_bscOneFifthZMod2
  obtain ⟨_, _, hexp_gt⟩ := isOptimalExpurgationOrder_bscOneFifthZMod2_bounds hρ₀
  refine ⟨ρ₀, ?_⟩
  intro R ε ε₁ k W Q μ X γ δ
  have hM'_lt : ∀ n, motherMsgCount R ε n < 2 ^ k n := fun n ↦ by
    have hle : motherMsgCount R ε n + 1 ≤ 2 ^ k n := Nat.le_pow_clog one_lt_two _
    omega
  have hcode_all : ∀ n, IsPairwiseIndepCodebook (X n) (Q n) (μ n) := fun n ↦
    ⟨subsetXorCodebook_measurable (k n) (motherMsgCount R ε n) n,
      fun m ↦ subsetXorMeasure_map_codebook (hM'_lt n) m,
      subsetXorCodebook_pairwise_indepFun (hM'_lt n)⟩
  have hnot_indep : ∀ n ≥ 1, ¬ iIndepFun (X n) (μ n) := fun n hn ↦
    not_iIndepFun_subsetXorCodebook
      (three_le_motherMsgCount_of_pos (by norm_num : (0 : ℝ) < R) zero_lt_one hn) hn (hM'_lt n)
  have hopt : ∀ n ≥ 1, IsOptimalExpurgationOrder n (W n) (Q n) R ρ₀ ∧
      ((3 / 70 : ℝ) : WithTop ℝ) < expurgatedExponent n (W n) (Q n) R := fun n hn ↦ by
    dsimp [W, Q]
    rw [pmfUniform_pi_zmod2 n, isOptimalExpurgationOrder_dmcBlockChannel_pi hn,
      expurgatedExponent_dmcBlockChannel_pi hn]
    exact ⟨hρ₀, hexp_gt⟩
  have hρ_lim : Tendsto (fun n : ℕ ↦ ρ₀ / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  obtain ⟨hγ_pos, hγ_tendsto, _, hδ_pos, hδ_tendsto, hthm1⟩ :=
    expurgationRefinement_with_vanishing_slack (by norm_num : (0 : ℝ) ≤ R) zero_lt_one
      (by norm_num : ε₁ < 1) hcode_all W (fun n hn ↦ (hopt n hn).1) hρ_lim
  have hlem1 : ∀ n ≥ 1, ∀ m : Fin (motherMsgCount R ε n),
      1 - ((motherMsgCount R ε n - 1 : ℕ) : ℝ) / ((2 : ℝ) ^ ((n : ℝ) * R) * γ n) ≤
        (μ n).real {ω | ((expurgationObj n (W n) (Q n) R ρ₀ - δ n : ℝ) : WithTop ℝ) <
          errExponent n (mlErrProb (W n) (fun i ↦ X n i ω) m)} := fun n hn m ↦
    repaired_lemma1 hn (hcode_all n) (W n) m hρ₀.one_le (hγ_pos n) R
  exact ⟨fun n _ ↦ hcode_all n, hnot_indep, hopt, hγ_pos, hγ_tendsto, hδ_pos, hδ_tendsto,
    hlem1, hthm1⟩

end Lemma1DisproofAndWitness

end Papers.arxiv_2307_12162
