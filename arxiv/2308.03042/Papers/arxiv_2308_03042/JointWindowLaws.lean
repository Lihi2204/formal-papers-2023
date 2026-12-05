module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fardad Vakilipoor, Luca Barletta, Stefano
   Bregni, Maurizio Magarini, "Achievable Information Rate Analysis in Diffusive Channels with
   Memory and Markov Source", arXiv:2308.03042 (v1), https://arxiv.org/abs/2308.03042. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_03042.MutualInfoFormulas

/-!
# Single-Letter Joint Window Laws and Conditional Entropy Identities

Constructs the finite single-letter window measures `(past window × current symbol × detected
output)` induced by the stationary Markov and independent Bernoulli sources together with a
binary-input memoryless threshold channel, proves probability normalization, and establishes the
exact conditional entropy identities connecting `InformationTheory.condEntropyRVReal` to the
closed-form sums in Section 3 of Vakilipoor, Barletta, Bregni, and Magarini, *Achievable
Information Rate Analysis in Diffusive Channels with Memory and Markov Source*
(`arXiv:2308.03042v1`).

## Main declarations
- `windowJointProb`, `windowJointProb_def`, `windowJointProb_nonneg`, `windowJointProb_sum_one`:
  single-letter joint mass function and normalization on `(Fin (M - 1) → Bool) × Bool × Bool`.
- `jointWindowPMF`, `jointWindowMeasure`, `instIsProbabilityMeasure_jointWindowMeasure`,
  `measureReal_jointWindowMeasure_singleton`: canonical `PMF` and `Measure` representations.
- `markovSeqProb_nonneg`, `markovSeqProb_sum_one`, `markovNextProb_nonneg`,
  `markovNextProb_sum_one`, `indSeqProb_nonneg`, `indSeqProb_sum_one`: finite-window source
  probability properties.
- `condEntropyBits_jointWindowMeasure_past_hat`, `condEntropyBits_jointWindowMeasure_hat`,
  `condEntropyBits_curr_given_past_corr`, `condEntropyBits_curr_given_past_ind`: exact
  equivalences between conditional entropies on `jointWindowMeasure` and the closed-form sums in
  Eqs. (45), (53), (57), and (58).

## Source correspondence
In `MAIN_double.tex` (`arXiv:2308.03042v1`):
- Section 3.1.1 (`\label{eq:SGpreShatS}`–`\label{eq:I_ISIA_CRR}`, Eqs. 39–45):
  `condEntropyBits_jointWindowMeasure_past_hat`, `condEntropyBits_curr_given_past_corr`.
- Section 3.1.2 (`\label{eq:SiJhatS}`–`\label{eq:I_ISIU_CRR}`, Eqs. 48–53):
  `condEntropyBits_jointWindowMeasure_hat`.
- Section 3.2 (`\label{eq:indSrc}`–`\label{eq:I_ISIU_IND}`, Eqs. 56–58):
  `indSeqProb_nonneg`, `indSeqProb_sum_one`, `condEntropyBits_curr_given_past_ind`.
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2308_03042

/-! ### Joint Single-Letter Window Distributions and Source Marginals -/

/-- Exact joint probability of `(sPast, sCurr, sHat)` under a window prior `piPast`, next-symbol
conditional `piNext`, and channel kernel `W`. -/
def windowJointProb {M : ℕ}
    (piPast : (Fin (M - 1) → Bool) → ℝ)
    (piNext : (Fin (M - 1) → Bool) → Bool → ℝ)
    (W : (Fin (M - 1) → Bool) → Bool → Bool → ℝ)
    (z : (Fin (M - 1) → Bool) × Bool × Bool) : ℝ :=
  piPast z.1 * piNext z.1 z.2.1 * W z.1 z.2.1 z.2.2

/-- Definitional unfolding of `windowJointProb`. -/
theorem windowJointProb_def {M : ℕ}
    (piPast : (Fin (M - 1) → Bool) → ℝ)
    (piNext : (Fin (M - 1) → Bool) → Bool → ℝ)
    (W : (Fin (M - 1) → Bool) → Bool → Bool → ℝ)
    (z : (Fin (M - 1) → Bool) × Bool × Bool) :
    windowJointProb piPast piNext W z =
      piPast z.1 * piNext z.1 z.2.1 * W z.1 z.2.1 z.2.2 := by
  unfold windowJointProb; rfl

/-- Non-negativity of `windowJointProb` when its factors are non-negative. -/
theorem windowJointProb_nonneg {M : ℕ}
    {piPast : (Fin (M - 1) → Bool) → ℝ}
    {piNext : (Fin (M - 1) → Bool) → Bool → ℝ}
    {W : (Fin (M - 1) → Bool) → Bool → Bool → ℝ}
    (hPast : ∀ s, 0 ≤ piPast s)
    (hNext : ∀ s b, 0 ≤ piNext s b)
    (hW : ∀ s b b', 0 ≤ W s b b')
    (z : (Fin (M - 1) → Bool) × Bool × Bool) :
    0 ≤ windowJointProb piPast piNext W z :=
  mul_nonneg (mul_nonneg (hPast z.1) (hNext z.1 z.2.1)) (hW z.1 z.2.1 z.2.2)

/-- Normalization of `windowJointProb` to `1`. -/
theorem windowJointProb_sum_one {M : ℕ}
    {piPast : (Fin (M - 1) → Bool) → ℝ}
    {piNext : (Fin (M - 1) → Bool) → Bool → ℝ}
    {W : (Fin (M - 1) → Bool) → Bool → Bool → ℝ}
    (hPast1 : ∑ s : Fin (M - 1) → Bool, piPast s = 1)
    (hNext1 : ∀ s, ∑ b : Bool, piNext s b = 1)
    (hW1 : ∀ s b, ∑ b' : Bool, W s b b' = 1) :
    ∑ z : (Fin (M - 1) → Bool) × Bool × Bool, windowJointProb piPast piNext W z = 1 := by
  unfold windowJointProb
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum, hW1, mul_one, hNext1, mul_one]
  exact hPast1

/-- Joint `PMF` on `(Fin (M - 1) → Bool) × Bool × Bool`. -/
def jointWindowPMF {M : ℕ}
    (piPast : (Fin (M - 1) → Bool) → ℝ)
    (piNext : (Fin (M - 1) → Bool) → Bool → ℝ)
    (W : (Fin (M - 1) → Bool) → Bool → Bool → ℝ)
    (hPast : ∀ s, 0 ≤ piPast s)
    (hNext : ∀ s b, 0 ≤ piNext s b)
    (hW : ∀ s b b', 0 ≤ W s b b')
    (hPast1 : ∑ s : Fin (M - 1) → Bool, piPast s = 1)
    (hNext1 : ∀ s, ∑ b : Bool, piNext s b = 1)
    (hW1 : ∀ s b, ∑ b' : Bool, W s b b' = 1) :
    PMF ((Fin (M - 1) → Bool) × Bool × Bool) :=
  PMF.ofFintype (fun z ↦ ENNReal.ofReal (windowJointProb piPast piNext W z)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ windowJointProb_nonneg hPast hNext hW z),
      windowJointProb_sum_one hPast1 hNext1 hW1, ENNReal.ofReal_one])

/-- Canonical `Measure` on `(Fin (M - 1) → Bool) × Bool × Bool` associated with
`jointWindowPMF`. -/
def jointWindowMeasure {M : ℕ}
    (piPast : (Fin (M - 1) → Bool) → ℝ)
    (piNext : (Fin (M - 1) → Bool) → Bool → ℝ)
    (W : (Fin (M - 1) → Bool) → Bool → Bool → ℝ)
    (hPast : ∀ s, 0 ≤ piPast s)
    (hNext : ∀ s b, 0 ≤ piNext s b)
    (hW : ∀ s b b', 0 ≤ W s b b')
    (hPast1 : ∑ s : Fin (M - 1) → Bool, piPast s = 1)
    (hNext1 : ∀ s, ∑ b : Bool, piNext s b = 1)
    (hW1 : ∀ s b, ∑ b' : Bool, W s b b' = 1) :
    Measure ((Fin (M - 1) → Bool) × Bool × Bool) :=
  (jointWindowPMF piPast piNext W hPast hNext hW hPast1 hNext1 hW1).toMeasure

instance instIsProbabilityMeasure_jointWindowMeasure {M : ℕ}
    (piPast : (Fin (M - 1) → Bool) → ℝ)
    (piNext : (Fin (M - 1) → Bool) → Bool → ℝ)
    (W : (Fin (M - 1) → Bool) → Bool → Bool → ℝ)
    (hPast : ∀ s, 0 ≤ piPast s)
    (hNext : ∀ s b, 0 ≤ piNext s b)
    (hW : ∀ s b b', 0 ≤ W s b b')
    (hPast1 : ∑ s : Fin (M - 1) → Bool, piPast s = 1)
    (hNext1 : ∀ s, ∑ b : Bool, piNext s b = 1)
    (hW1 : ∀ s b, ∑ b' : Bool, W s b b' = 1) :
    IsProbabilityMeasure
      (jointWindowMeasure piPast piNext W hPast hNext hW hPast1 hNext1 hW1) :=
  PMF.toMeasure.isProbabilityMeasure _

/-- Non-negativity of `markovSeqProb` for $p, q \in [0, 1]$. -/
theorem markovSeqProb_nonneg {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {k : ℕ} (s : Fin k → Bool) :
    0 ≤ markovSeqProb p q s := by
  cases k with
  | zero => rw [markovSeqProb_zero]; exact zero_le_one
  | succ m =>
    rw [markovSeqProb_succ]
    exact mul_nonneg (markovStatProb_nonneg hp0 hq0 (s 0))
      (Finset.prod_nonneg fun j _ ↦ markovTransProb_nonneg hp0 hp1 hq0 hq1 _ _)

/-- Sum of `markovSeqProb` over all length-`k` binary vectors equals `1`. -/
theorem markovSeqProb_sum_one {p q : ℝ} (k : ℕ) :
    ∑ s : Fin k → Bool, markovSeqProb p q s = 1 := by
  induction k with
  | zero =>
    simp [markovSeqProb_zero]
  | succ m ih =>
    have heq : (∑ s : Fin (m + 1) → Bool, markovSeqProb p q s) =
        ∑ p0 : (Fin m → Bool) × Bool, markovSeqProb p q (Fin.snoc p0.1 p0.2) := by
      refine Fintype.sum_equiv
        { toFun := fun s ↦ (fun i : Fin m ↦ s i.castSucc, s (Fin.last m))
          invFun := fun p0 ↦ Fin.snoc p0.1 p0.2
          left_inv := fun s ↦ by
            ext i
            refine Fin.lastCases ?_ (fun j ↦ by simp) i
            simp
          right_inv := fun p0 ↦ by ext <;> simp } _ _ fun s ↦ by
        congr 1
        ext i
        refine Fin.lastCases ?_ (fun j ↦ by simp) i
        simp
    rw [heq, Fintype.sum_prod_type]
    cases m with
    | zero =>
      simp only [Finset.univ_unique, Finset.sum_singleton]
      have hsub : ∀ (x : Fin 0 → Bool) (b : Bool),
          markovSeqProb p q (Fin.snoc x b) = markovStatProb p q b := by
        intro x b
        rw [markovSeqProb_succ]
        exact mul_one _
      simp_rw [hsub, markovStatProb_sum_one]
    | succ r =>
      have hstep : ∀ (s : Fin (r + 1) → Bool) (b : Bool),
          markovSeqProb p q (Fin.snoc s b) =
            markovSeqProb p q s * markovTransProb p q (s (Fin.last r)) b := by
        intro s b
        rw [markovSeqProb_succ, markovSeqProb_succ, Fin.prod_univ_castSucc]
        have h0 : (0 : Fin (r + 2)) = (0 : Fin (r + 1)).castSucc := rfl
        simp only [h0, Fin.succ_castSucc, Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last]
        ring
      simp_rw [hstep, ← Finset.mul_sum, markovTransProb_sum_one, mul_one]
      exact ih

/-- Non-negativity of `markovNextProb` for $p, q \in [0, 1]$. -/
theorem markovNextProb_nonneg {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {M : ℕ} (sPast : Fin (M - 1) → Bool) (sCurr : Bool) :
    0 ≤ markovNextProb p q sPast sCurr := by
  rw [markovNextProb_def]
  split_ifs
  · exact markovTransProb_nonneg hp0 hp1 hq0 hq1 _ _
  · exact markovStatProb_nonneg hp0 hq0 _

/-- Normalization of `markovNextProb` over `sCurr : Bool`. -/
theorem markovNextProb_sum_one (p q : ℝ) {M : ℕ} (sPast : Fin (M - 1) → Bool) :
    ∑ sCurr : Bool, markovNextProb p q sPast sCurr = 1 := by
  rw [Finset.sum_congr rfl fun sCurr _ ↦ markovNextProb_def p q sPast sCurr]
  split_ifs
  · exact markovTransProb_sum_one p q _
  · exact markovStatProb_sum_one p q

/-- Non-negativity of `indSeqProb` for $\lambda_0 \in [0, 1]$. -/
theorem indSeqProb_nonneg {lam0 : ℝ} (h0 : 0 ≤ lam0) (h1 : lam0 ≤ 1)
    {k : ℕ} (s : Fin k → Bool) :
    0 ≤ indSeqProb lam0 s := by
  rw [indSeqProb_def]
  exact mul_nonneg (pow_nonneg h0 _) (pow_nonneg (sub_nonneg.mpr h1) _)

/-- Normalization of `indSeqProb` over all length-`k` binary vectors to `1`. -/
theorem indSeqProb_sum_one (lam0 : ℝ) (k : ℕ) :
    ∑ s : Fin k → Bool, indSeqProb lam0 s = 1 := by
  induction k with
  | zero =>
    have hw0 : ∀ s : Fin 0 → Bool, hammingWeight s = 0 := fun s ↦ by
      rw [hammingWeight_def]; simp
    rw [Finset.univ_unique, Finset.sum_singleton, indSeqProb_def, hw0]
    simp
  | succ m ih =>
    have heq : (∑ s : Fin (m + 1) → Bool, indSeqProb lam0 s) =
        ∑ p0 : (Fin m → Bool) × Bool, indSeqProb lam0 (Fin.snoc p0.1 p0.2) := by
      refine Fintype.sum_equiv
        { toFun := fun s ↦ (fun i : Fin m ↦ s i.castSucc, s (Fin.last m))
          invFun := fun p0 ↦ Fin.snoc p0.1 p0.2
          left_inv := fun s ↦ by
            ext i
            refine Fin.lastCases ?_ (fun j ↦ by simp) i
            simp
          right_inv := fun p0 ↦ by ext <;> simp } _ _ fun s ↦ by
        congr 1
        ext i
        refine Fin.lastCases ?_ (fun j ↦ by simp) i
        simp
    rw [heq, Fintype.sum_prod_type]
    have hstep : ∀ (s : Fin m → Bool) (b : Bool),
        indSeqProb lam0 (Fin.snoc s b) =
          indSeqProb lam0 s * (if b then 1 - lam0 else lam0) := by
      intro s b
      rw [indSeqProb_def, indSeqProb_def, hammingWeight_snoc]
      have hw : hammingWeight s ≤ m := hammingWeight_le s
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        have hexp : m + 1 - hammingWeight s = (m - hammingWeight s) + 1 := by omega
        rw [hexp, pow_succ]
        ring
      · simp only [↓reduceIte]
        have hexp : m + 1 - (hammingWeight s + 1) = m - hammingWeight s := by omega
        rw [hexp, pow_succ]
        ring
    simp_rw [hstep, ← Finset.mul_sum, Fintype.sum_bool]
    simp [ih]

/-! ### Singleton Probabilities and Conditional Entropy Window Identities -/

/-- Singleton real measure under `jointWindowMeasure` equals `windowJointProb`. -/
theorem measureReal_jointWindowMeasure_singleton {M : ℕ}
    (piPast : (Fin (M - 1) → Bool) → ℝ)
    (piNext : (Fin (M - 1) → Bool) → Bool → ℝ)
    (W : (Fin (M - 1) → Bool) → Bool → Bool → ℝ)
    (hPast : ∀ s, 0 ≤ piPast s)
    (hNext : ∀ s b, 0 ≤ piNext s b)
    (hW : ∀ s b b', 0 ≤ W s b b')
    (hPast1 : ∑ s : Fin (M - 1) → Bool, piPast s = 1)
    (hNext1 : ∀ s, ∑ b : Bool, piNext s b = 1)
    (hW1 : ∀ s b, ∑ b' : Bool, W s b b' = 1)
    (z : (Fin (M - 1) → Bool) × Bool × Bool) :
    (jointWindowMeasure piPast piNext W hPast hNext hW hPast1 hNext1 hW1).real {z} =
      windowJointProb piPast piNext W z := by
  unfold jointWindowMeasure jointWindowPMF
  rw [MeasureTheory.measureReal_def, PMF.toMeasure_apply_singleton _ z (measurableSet_singleton z)]
  simp [ENNReal.toReal_ofReal (windowJointProb_nonneg hPast hNext hW z)]

private lemma measureReal_map_singleton {Ω α : Type*} [MeasurableSpace Ω]
    [Fintype Ω] [MeasurableSingletonClass Ω] [MeasurableSpace α] [MeasurableSingletonClass α]
    [DecidableEq α] (P : Measure Ω) [IsFiniteMeasure P] {f : Ω → α} (hf : Measurable f) (a : α) :
    (P.map f).real {a} = ∑ ω : Ω, if f ω = a then P.real {ω} else 0 := by
  have hpre : f ⁻¹' {a} =
      ⋃ ω ∈ Finset.univ.filter (fun ω ↦ f ω = a), ({ω} : Set Ω) := by
    ext ω; simp
  have hdisj : (↑(Finset.univ.filter (fun ω : Ω ↦ f ω = a)) : Set Ω).PairwiseDisjoint
      (fun ω ↦ ({ω} : Set Ω)) := by
    intro ω₁ _ ω₂ _ hne
    simp [Function.onFun, hne]
  have hmeas : ∀ ω ∈ Finset.univ.filter (fun ω : Ω ↦ f ω = a),
      MeasurableSet ({ω} : Set Ω) := fun _ _ ↦ measurableSet_singleton _
  rw [MeasureTheory.measureReal_def, Measure.map_apply hf (measurableSet_singleton a),
    hpre, ← MeasureTheory.measureReal_def,
    MeasureTheory.measureReal_biUnion_finset hdisj hmeas, Finset.sum_filter]

/-- Conditional entropy $H_2(S_i \mid S_{i-M+1}^{i-1}, \hat{S}_i)$ on `jointWindowMeasure`
matches the inner conditional-entropy sum in `miISIACorr` and `miISIAInd`. -/
theorem condEntropyBits_jointWindowMeasure_past_hat {M : ℕ}
    (piPast : (Fin (M - 1) → Bool) → ℝ)
    (piNext : (Fin (M - 1) → Bool) → Bool → ℝ)
    (W : (Fin (M - 1) → Bool) → Bool → Bool → ℝ)
    (hPast : ∀ s, 0 ≤ piPast s)
    (hNext : ∀ s b, 0 ≤ piNext s b)
    (hW : ∀ s b b', 0 ≤ W s b b')
    (hPast1 : ∑ s : Fin (M - 1) → Bool, piPast s = 1)
    (hNext1 : ∀ s, ∑ b : Bool, piNext s b = 1)
    (hW1 : ∀ s b, ∑ b' : Bool, W s b b' = 1) :
    let P := jointWindowMeasure piPast piNext W hPast hNext hW hPast1 hNext1 hW1
    condEntropyBits (fun z ↦ z.2.1) (fun z ↦ (z.1, z.2.2)) P =
      ∑ sPast : Fin (M - 1) → Bool, ∑ sHat : Bool,
        let denom := ∑ x : Bool, W sPast x sHat * piNext sPast x
        (denom * piPast sPast) *
          ∑ sCurr : Bool, negMulLog2 ((W sPast sCurr sHat * piNext sPast sCurr) / denom) := by
  intro P
  let ρ : Measure (Bool × ((Fin (M - 1) → Bool) × Bool)) :=
    P.map fun z ↦ (z.2.1, (z.1, z.2.2))
  have hcond_def :
      condEntropyBits (fun z ↦ z.2.1) (fun z ↦ (z.1, z.2.2)) P =
        InformationTheory.condEntropyReal ρ / Real.log 2 := by
    rw [condEntropyBits_def]; rfl
  rw [hcond_def, InformationTheory.condEntropyReal_def, Finset.sum_div, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun sPast _ ↦ ?_
  refine Finset.sum_congr rfl fun sHat _ ↦ ?_
  set denom := ∑ x : Bool, W sPast x sHat * piNext sPast x
  have hdenom_nn : 0 ≤ denom :=
    Finset.sum_nonneg fun x _ ↦ mul_nonneg (hW sPast x sHat) (hNext sPast x)
  have hAtom : ∀ sCurr : Bool,
      ρ.real {(sCurr, (sPast, sHat))} =
        piPast sPast * (W sPast sCurr sHat * piNext sPast sCurr) := by
    intro sCurr
    have hmeas : Measurable (fun z : (Fin (M - 1) → Bool) × Bool × Bool ↦ (z.2.1, (z.1, z.2.2))) :=
      (measurable_fst.comp measurable_snd).prodMk
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    have hpre : (fun z : (Fin (M - 1) → Bool) × Bool × Bool ↦ (z.2.1, (z.1, z.2.2))) ⁻¹'
        {(sCurr, (sPast, sHat))} = {(sPast, sCurr, sHat)} := by
      ext ⟨a, b, c⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
      tauto
    have hval : P.real {(sPast, sCurr, sHat)} =
        windowJointProb piPast piNext W (sPast, sCurr, sHat) :=
      measureReal_jointWindowMeasure_singleton _ _ _ _ _ _ _ _ _ (sPast, sCurr, sHat)
    rw [MeasureTheory.measureReal_def,
      Measure.map_apply hmeas (measurableSet_singleton _), hpre,
      ← MeasureTheory.measureReal_def, hval, windowJointProb_def]
    ring
  have hSnd : ρ.snd.real {(sPast, sHat)} = denom * piPast sPast := by
    have hmeas_snd : Measurable (Prod.snd : Bool × ((Fin (M - 1) → Bool) × Bool) →
        (Fin (M - 1) → Bool) × Bool) := measurable_snd
    have hmap : ρ.snd = P.map (fun z ↦ (z.1, z.2.2)) := by
      dsimp only [ρ]
      rw [Measure.snd, Measure.map_map hmeas_snd Measurable.of_discrete]
      rfl
    have hpre : (fun z : (Fin (M - 1) → Bool) × Bool × Bool ↦ (z.1, z.2.2)) ⁻¹'
        {(sPast, sHat)} = {(sPast, false, sHat), (sPast, true, sHat)} := by
      ext ⟨a, b, c⟩
      cases b <;> simp [Prod.ext_iff, and_comm]
    have hmeas_map : Measurable (fun z : (Fin (M - 1) → Bool) × Bool × Bool ↦ (z.1, z.2.2)) :=
      measurable_fst.prodMk (measurable_snd.comp measurable_snd)
    rw [hmap, MeasureTheory.measureReal_def,
      Measure.map_apply hmeas_map (measurableSet_singleton _), hpre]
    have hdisj : Disjoint ({(sPast, false, sHat)} :
        Set ((Fin (M - 1) → Bool) × Bool × Bool)) {(sPast, true, sHat)} := by simp
    have hunion : ({(sPast, false, sHat), (sPast, true, sHat)} :
        Set ((Fin (M - 1) → Bool) × Bool × Bool)) =
        {(sPast, false, sHat)} ∪ {(sPast, true, sHat)} := by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
    rw [hunion, measure_union hdisj (measurableSet_singleton _), ENNReal.toReal_add
      (measure_ne_top _ _) (measure_ne_top _ _)]
    have h0 : (P {(sPast, false, sHat)}).toReal =
        windowJointProb piPast piNext W (sPast, false, sHat) := by
      rw [← MeasureTheory.measureReal_def]
      exact measureReal_jointWindowMeasure_singleton _ _ _ _ _ _ _ _ _ (sPast, false, sHat)
    have h1 : (P {(sPast, true, sHat)}).toReal =
        windowJointProb piPast piNext W (sPast, true, sHat) := by
      rw [← MeasureTheory.measureReal_def]
      exact measureReal_jointWindowMeasure_singleton _ _ _ _ _ _ _ _ _ (sPast, true, sHat)
    rw [h0, h1, windowJointProb_def, windowJointProb_def]
    simp only [denom, Fintype.sum_bool]
    ring
  simp_rw [Fintype.sum_bool, negMulLog2_def]
  have hpi_nn : 0 ≤ piPast sPast := hPast sPast
  by_cases hpi0 : piPast sPast = 0
  · simp [hpi0, hAtom]
  · have hpi_pos : 0 < piPast sPast := lt_of_le_of_ne hpi_nn (Ne.symm hpi0)
    by_cases hden0 : denom = 0
    · have h0_le : W sPast false sHat * piNext sPast false ≤ denom := by
        simp only [denom, Fintype.sum_bool]
        linarith [mul_nonneg (hW sPast true sHat) (hNext sPast true)]
      have h1_le : W sPast true sHat * piNext sPast true ≤ denom := by
        simp only [denom, Fintype.sum_bool]
        linarith [mul_nonneg (hW sPast false sHat) (hNext sPast false)]
      have ht0 : W sPast false sHat * piNext sPast false = 0 :=
        le_antisymm (h0_le.trans hden0.le) (mul_nonneg (hW sPast false sHat) (hNext sPast false))
      have ht1 : W sPast true sHat * piNext sPast true = 0 :=
        le_antisymm (h1_le.trans hden0.le) (mul_nonneg (hW sPast true sHat) (hNext sPast true))
      simp [hAtom, hden0, ht0, ht1]
    · have hden_pos : 0 < denom := lt_of_le_of_ne hdenom_nn (Ne.symm hden0)
      have hterm : ∀ b : Bool,
          ρ.real {(b, (sPast, sHat))} * Real.log (ρ.snd.real {(sPast, sHat)} /
            ρ.real {(b, (sPast, sHat))}) / Real.log 2 =
          (denom * piPast sPast) *
            (Real.negMulLog ((W sPast b sHat * piNext sPast b) / denom) / Real.log 2) := by
        intro b
        rw [hAtom b, hSnd]
        set t := W sPast b sHat * piNext sPast b
        have ht_nn : 0 ≤ t := mul_nonneg (hW sPast b sHat) (hNext sPast b)
        by_cases ht0 : t = 0
        · simp [ht0]
        · have ht_pos : 0 < t := lt_of_le_of_ne ht_nn (Ne.symm ht0)
          rw [Real.negMulLog_def]
          dsimp only
          have hdiv_eq : (denom * piPast sPast) / (piPast sPast * t) = (t / denom)⁻¹ := by
            field_simp [hpi_pos.ne', hden_pos.ne', ht_pos.ne']
          rw [hdiv_eq, Real.log_inv]
          field_simp [hden_pos.ne']
      rw [add_div, hterm true, hterm false]
      ring

/-- Conditional entropy $H_2(S_i \mid \hat{S}_i)$ on `jointWindowMeasure` matches the
ISI-unaware entropy term in `miISIUCorr` and `miISIUInd`. -/
theorem condEntropyBits_jointWindowMeasure_hat {M : ℕ}
    (piPast : (Fin (M - 1) → Bool) → ℝ)
    (piNext : (Fin (M - 1) → Bool) → Bool → ℝ)
    (W : (Fin (M - 1) → Bool) → Bool → Bool → ℝ)
    (hPast : ∀ s, 0 ≤ piPast s)
    (hNext : ∀ s b, 0 ≤ piNext s b)
    (hW : ∀ s b b', 0 ≤ W s b b')
    (hPast1 : ∑ s : Fin (M - 1) → Bool, piPast s = 1)
    (hNext1 : ∀ s, ∑ b : Bool, piNext s b = 1)
    (hW1 : ∀ s b, ∑ b' : Bool, W s b b' = 1) :
    let P := jointWindowMeasure piPast piNext W hPast hNext hW hPast1 hNext1 hW1
    condEntropyBits (fun z ↦ z.2.1) (fun z ↦ z.2.2) P =
      ∑ sCurr : Bool, ∑ sHat : Bool,
        let num := ∑ sPast : Fin (M - 1) → Bool,
          W sPast sCurr sHat * piPast sPast * piNext sPast sCurr
        let den := ∑ x : Bool, ∑ sPast : Fin (M - 1) → Bool,
          W sPast x sHat * piPast sPast * piNext sPast x
        num * (-Real.log (num / den) / Real.log 2) := by
  intro P
  let ρ : Measure (Bool × Bool) := P.map fun z ↦ (z.2.1, z.2.2)
  have hcond_def :
      condEntropyBits (fun z ↦ z.2.1) (fun z ↦ z.2.2) P =
        InformationTheory.condEntropyReal ρ / Real.log 2 := by
    rw [condEntropyBits_def]; rfl
  rw [hcond_def, InformationTheory.condEntropyReal_def, Finset.sum_div]
  have hswap :
      ∑ x : Bool, (∑ y : Bool,
          ρ.real {(y, x)} * Real.log (ρ.snd.real {x} / ρ.real {(y, x)})) / Real.log 2 =
      ∑ sCurr : Bool, (∑ sHat : Bool,
          ρ.real {(sCurr, sHat)} * Real.log (ρ.snd.real {sHat} / ρ.real {(sCurr, sHat)})) /
        Real.log 2 := by
    simp_rw [← Finset.sum_div]
    congr 1
    exact Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun sCurr _ ↦ ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun sHat _ ↦ ?_
  have hmeas : Measurable (fun z : (Fin (M - 1) → Bool) × Bool × Bool ↦ (z.2.1, z.2.2)) :=
    (measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_snd)
  have hAtom : ∀ b : Bool,
      ρ.real {(b, sHat)} =
        ∑ sPast : Fin (M - 1) → Bool, W sPast b sHat * piPast sPast * piNext sPast b := by
    intro b
    rw [measureReal_map_singleton P hmeas (b, sHat), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun sPast _ ↦ ?_
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool]
    cases b <;> cases sHat <;>
      simp only [Prod.mk.injEq, and_self, and_false, and_true,
        ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, zero_add, add_zero] <;>
      rw [measureReal_jointWindowMeasure_singleton, windowJointProb_def] <;>
      dsimp only <;> ring
  have hSnd : ρ.snd.real {sHat} =
      ∑ x : Bool, ∑ sPast : Fin (M - 1) → Bool,
        W sPast x sHat * piPast sPast * piNext sPast x := by
    have hmap : ρ.snd = (P.map fun z ↦ (z.2.1, z.2.2)).snd := rfl
    have hpre_snd : Prod.snd ⁻¹' ({sHat} : Set Bool) = {(false, sHat), (true, sHat)} := by
      ext ⟨b, c⟩; cases b <;> simp [Prod.ext_iff]
    have hdisj : Disjoint ({(false, sHat)} : Set (Bool × Bool)) {(true, sHat)} := by simp
    have hunion : ({(false, sHat), (true, sHat)} : Set (Bool × Bool)) =
        {(false, sHat)} ∪ {(true, sHat)} := by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
    rw [hmap, MeasureTheory.measureReal_def, Measure.snd_apply (measurableSet_singleton _),
      hpre_snd, hunion, measure_union hdisj (measurableSet_singleton _),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    have h0 := hAtom false
    have h1 := hAtom true
    rw [MeasureTheory.measureReal_def] at h0 h1
    rw [h0, h1, Fintype.sum_bool, add_comm]
  rw [hAtom sCurr, hSnd]
  set num := ∑ sPast : Fin (M - 1) → Bool, W sPast sCurr sHat * piPast sPast * piNext sPast sCurr
  set den := ∑ x : Bool, ∑ sPast : Fin (M - 1) → Bool,
    W sPast x sHat * piPast sPast * piNext sPast x
  have hnum_nn : 0 ≤ num :=
    Finset.sum_nonneg fun sPast _ ↦
      mul_nonneg (mul_nonneg (hW sPast sCurr sHat) (hPast sPast)) (hNext sPast sCurr)
  have hnum_le_den : num ≤ den := by
    simp only [den, Fintype.sum_bool]
    cases sCurr
    · linarith [Finset.sum_nonneg (s := Finset.univ) fun sPast _ ↦
        mul_nonneg (mul_nonneg (hW sPast true sHat) (hPast sPast)) (hNext sPast true)]
    · linarith [Finset.sum_nonneg (s := Finset.univ) fun sPast _ ↦
        mul_nonneg (mul_nonneg (hW sPast false sHat) (hPast sPast)) (hNext sPast false)]
  by_cases hnum0 : num = 0
  · simp [hnum0]
  · have hnum_pos : 0 < num := lt_of_le_of_ne hnum_nn (Ne.symm hnum0)
    have hden_pos : 0 < den := lt_of_lt_of_le hnum_pos hnum_le_den
    dsimp only
    rw [← Real.log_inv, inv_div]
    ring

private lemma markovSeqProb_filter_last {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) : ∀ (m : ℕ) (b : Bool),
    (∑ sPast ∈ Finset.univ.filter (fun s : Fin (m + 1) → Bool ↦ s (Fin.last m) = b),
        markovSeqProb p q sPast) = markovStatProb p q b := by
  intro m
  induction m with
  | zero =>
    intro b
    have hfilt : (Finset.univ.filter fun s : Fin 1 → Bool ↦ s (Fin.last 0) = b) = {fun _ ↦ b} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h; ext i; rw [Fin.eq_zero i]; exact h
      · intro h; rw [h]
    rw [hfilt, Finset.sum_singleton, markovSeqProb_succ]
    simp
  | succ r ih =>
    intro b
    have hbij :
        (∑ sPast ∈ Finset.univ.filter
            (fun s : Fin (r + 2) → Bool ↦ s (Fin.last (r + 1)) = b),
          markovSeqProb p q sPast) =
        ∑ s0 : Fin (r + 1) → Bool,
          markovSeqProb p q s0 * markovTransProb p q (s0 (Fin.last r)) b := by
      refine Finset.sum_bij (fun s _ ↦ fun i : Fin (r + 1) ↦ s i.castSucc) ?_ ?_ ?_ ?_
      · intro s _; simp
      · intro s₁ hs₁ s₂ hs₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
        ext i
        refine Fin.lastCases ?_ (fun j ↦ congrFun h j) i
        exact hs₁.trans hs₂.symm
      · intro s0 _
        refine ⟨Fin.snoc s0 b, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.snoc_last]
        · ext j; simp
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        have hs_eq : s = Fin.snoc (fun i : Fin (r + 1) ↦ s i.castSucc) b := by
          ext i
          refine Fin.lastCases ?_ (fun j ↦ by simp) i
          simp [hs]
        conv_lhs => rw [hs_eq]
        rw [markovSeqProb_succ, markovSeqProb_succ, Fin.prod_univ_castSucc]
        have h0 : (0 : Fin (r + 2)) = (0 : Fin (r + 1)).castSucc := rfl
        simp only [h0, Fin.succ_castSucc, Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last]
        ring
    have hpart :
        (∑ s0 : Fin (r + 1) → Bool,
          markovSeqProb p q s0 * markovTransProb p q (s0 (Fin.last r)) b) =
        ∑ x : Bool,
          (∑ s0 ∈ Finset.univ.filter
            (fun s : Fin (r + 1) → Bool ↦ s (Fin.last r) = x),
            markovSeqProb p q s0) * markovTransProb p q x b := by
      have hite : ∀ s0 : Fin (r + 1) → Bool,
          markovSeqProb p q s0 * markovTransProb p q (s0 (Fin.last r)) b =
            (if s0 (Fin.last r) = false then
                markovSeqProb p q s0 * markovTransProb p q false b else 0) +
            (if s0 (Fin.last r) = true then
                markovSeqProb p q s0 * markovTransProb p q true b else 0) := by
        intro s0
        cases h : s0 (Fin.last r) <;> simp
      simp_rw [hite, Finset.sum_add_distrib, ← Finset.sum_filter]
      have hmul : ∀ (c : Bool) (A : Finset (Fin (r + 1) → Bool)),
          (∑ s0 ∈ A, markovSeqProb p q s0 * markovTransProb p q c b) =
            (∑ s0 ∈ A, markovSeqProb p q s0) * markovTransProb p q c b := by
        intro c A; rw [Finset.sum_mul]
      rw [hmul false, hmul true, Fintype.sum_bool, add_comm]
    rw [hbij, hpart]
    simp_rw [ih]
    exact markovStatProb_invariant hp hq b

/-- Equivalence of `condEntropyBits (fun z ↦ z.2.1) (fun z ↦ z.1) P` with `markovEntropyRate`
when `M ≥ 2`. -/
theorem condEntropyBits_curr_given_past_corr {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {M : ℕ} (hM : 2 ≤ M)
    (W : (Fin (M - 1) → Bool) → Bool → Bool → ℝ)
    (hW : ∀ s b b', 0 ≤ W s b b')
    (hW1 : ∀ s b, ∑ b' : Bool, W s b b' = 1) :
    let P := jointWindowMeasure (markovSeqProb p q) (markovNextProb p q) W
      (markovSeqProb_nonneg hp0 hp1 hq0 hq1) (markovNextProb_nonneg hp0 hp1 hq0 hq1)
      hW (markovSeqProb_sum_one (M - 1)) (markovNextProb_sum_one p q) hW1
    condEntropyBits (fun z ↦ z.2.1) (fun z ↦ z.1) P = markovEntropyRate p q := by
  intro P
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 2 := ⟨M - 2, by omega⟩
  have hM' : 2 ≤ m + 2 := by omega
  let ρ : Measure (Bool × (Fin (m + 2 - 1) → Bool)) := P.map fun z ↦ (z.2.1, z.1)
  have hmeas : Measurable (fun z : (Fin (m + 2 - 1) → Bool) × Bool × Bool ↦ (z.2.1, z.1)) :=
    (measurable_fst.comp measurable_snd).prodMk measurable_fst
  have hAtom : ∀ (b : Bool) (sPast : Fin (m + 2 - 1) → Bool),
      ρ.real {(b, sPast)} = markovSeqProb p q sPast * markovNextProb p q sPast b := by
    intro b sPast
    rw [measureReal_map_singleton P hmeas (b, sPast), Fintype.sum_prod_type]
    have houter : ∀ s : Fin (m + 2 - 1) → Bool,
        (∑ p0 : Bool × Bool, if (p0.1, s) = (b, sPast) then P.real {(s, p0)} else 0) =
        if s = sPast then markovSeqProb p q sPast * markovNextProb p q sPast b else 0 := by
      intro s
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_bool]
      by_cases hs : s = sPast
      · subst hs
        cases b <;>
          simp only [Prod.mk.injEq, and_true, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
            zero_add, add_zero] <;>
          rw [measureReal_jointWindowMeasure_singleton, measureReal_jointWindowMeasure_singleton,
            windowJointProb_def, windowJointProb_def] <;>
          dsimp only
        · have hw := hW1 s false
          rw [Fintype.sum_bool] at hw
          calc markovSeqProb p q s * markovNextProb p q s false * W s false true +
              markovSeqProb p q s * markovNextProb p q s false * W s false false
            = markovSeqProb p q s * markovNextProb p q s false *
                (W s false true + W s false false) := by ring
            _ = markovSeqProb p q s * markovNextProb p q s false := by rw [hw, mul_one]
        · have hw := hW1 s true
          rw [Fintype.sum_bool] at hw
          calc markovSeqProb p q s * markovNextProb p q s true * W s true true +
              markovSeqProb p q s * markovNextProb p q s true * W s true false
            = markovSeqProb p q s * markovNextProb p q s true *
                (W s true true + W s true false) := by ring
            _ = markovSeqProb p q s * markovNextProb p q s true := by rw [hw, mul_one]
      · simp [hs]
    simp_rw [houter]
    simp
  have hSnd : ∀ sPast : Fin (m + 2 - 1) → Bool, ρ.snd.real {sPast} = markovSeqProb p q sPast := by
    intro sPast
    have hpre : Prod.snd ⁻¹' ({sPast} : Set (Fin (m + 2 - 1) → Bool)) =
        {(false, sPast), (true, sPast)} := by
      ext ⟨a, c⟩; cases a <;> simp [Prod.ext_iff]
    have hdisj : Disjoint ({(false, sPast)} : Set (Bool × (Fin (m + 2 - 1) → Bool)))
        {(true, sPast)} := by simp
    have hunion : ({(false, sPast), (true, sPast)} : Set (Bool × (Fin (m + 2 - 1) → Bool))) =
        {(false, sPast)} ∪ {(true, sPast)} := by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
    rw [MeasureTheory.measureReal_def, Measure.snd_apply (measurableSet_singleton _),
      hpre, hunion, measure_union hdisj (measurableSet_singleton _),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    have h0 := hAtom false sPast
    have h1 := hAtom true sPast
    rw [MeasureTheory.measureReal_def] at h0 h1
    rw [h0, h1, ← mul_add]
    have hsum : markovNextProb p q sPast false + markovNextProb p q sPast true = 1 := by
      simpa [Fintype.sum_bool, add_comm] using markovNextProb_sum_one p q sPast
    rw [hsum, mul_one]
  have hcond_def :
      condEntropyBits (fun z ↦ z.2.1) (fun z ↦ z.1) P =
        InformationTheory.condEntropyReal ρ / Real.log 2 := by
    rw [condEntropyBits_def]; rfl
  rw [hcond_def, InformationTheory.condEntropyReal_def, Finset.sum_div]
  simp_rw [Fintype.sum_bool, hAtom, hSnd]
  have hsplit : (Finset.univ : Finset (Fin (m + 1) → Bool)) =
      (Finset.univ.filter fun s : Fin (m + 1) → Bool ↦ s (Fin.last m) = false) ∪
      (Finset.univ.filter fun s : Fin (m + 1) → Bool ↦ s (Fin.last m) = true) := by
    ext s; cases hsb : s (Fin.last m) <;> simp [hsb]
  have hdisj : Disjoint
      (Finset.univ.filter fun s : Fin (m + 1) → Bool ↦ s (Fin.last m) = false)
      (Finset.univ.filter fun s : Fin (m + 1) → Bool ↦ s (Fin.last m) = true) := by
    rw [Finset.disjoint_filter]
    intro s _ h1 h2; simp [h1] at h2
  rw [← Finset.sum_div]
  have heq_idx :
      (∑ x : Fin (m + 2 - 1) → Bool,
        (markovSeqProb p q x * markovNextProb p q x true *
            Real.log (markovSeqProb p q x / (markovSeqProb p q x * markovNextProb p q x true)) +
          markovSeqProb p q x * markovNextProb p q x false *
            Real.log (markovSeqProb p q x /
              (markovSeqProb p q x * markovNextProb p q x false)))) =
      ∑ x : Fin (m + 1) → Bool,
        (markovSeqProb p q x * markovNextProb p q x (M := m + 2) true *
            Real.log (markovSeqProb p q x /
              (markovSeqProb p q x * markovNextProb p q x (M := m + 2) true)) +
          markovSeqProb p q x * markovNextProb p q x (M := m + 2) false *
            Real.log (markovSeqProb p q x /
              (markovSeqProb p q x * markovNextProb p q x (M := m + 2) false))) := rfl
  rw [heq_idx, hsplit, Finset.sum_union hdisj]
  have hbranch0 :
      (∑ sPast ∈ Finset.univ.filter (fun s : Fin (m + 1) → Bool ↦ s (Fin.last m) = false),
        (markovSeqProb p q sPast * markovNextProb p q sPast (M := m + 2) true *
            Real.log (markovSeqProb p q sPast /
              (markovSeqProb p q sPast * markovNextProb p q sPast (M := m + 2) true)) +
          markovSeqProb p q sPast * markovNextProb p q sPast (M := m + 2) false *
            Real.log (markovSeqProb p q sPast /
              (markovSeqProb p q sPast * markovNextProb p q sPast (M := m + 2) false)))) =
      markovStatProbZero p q * (-p * Real.log p - (1 - p) * Real.log (1 - p)) := by
    have hinner : ∀ sPast ∈ Finset.univ.filter
        (fun s : Fin (m + 1) → Bool ↦ s (Fin.last m) = false),
        markovSeqProb p q sPast * markovNextProb p q sPast (M := m + 2) true *
            Real.log (markovSeqProb p q sPast /
              (markovSeqProb p q sPast * markovNextProb p q sPast (M := m + 2) true)) +
          markovSeqProb p q sPast * markovNextProb p q sPast (M := m + 2) false *
            Real.log (markovSeqProb p q sPast /
              (markovSeqProb p q sPast * markovNextProb p q sPast (M := m + 2) false)) =
        markovSeqProb p q sPast * (-p * Real.log p - (1 - p) * Real.log (1 - p)) := by
      intro sPast hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      have hlast : sPast ⟨m, by omega⟩ = false := by simpa [Fin.last] using hs
      have hnt : markovNextProb p q sPast (M := m + 2) true = p := by
        simp [markovNextProb_def, hM', hlast, markovTransProb_def]
      have hnf : markovNextProb p q sPast (M := m + 2) false = 1 - p := by
        simp [markovNextProb_def, hM', hlast, markovTransProb_def]
      rw [hnt, hnf]
      by_cases hs0 : markovSeqProb p q sPast = 0
      · simp [hs0]
      · have ht1 : markovSeqProb p q sPast * p *
            Real.log (markovSeqProb p q sPast / (markovSeqProb p q sPast * p)) =
            markovSeqProb p q sPast * (-p * Real.log p) := by
          by_cases hp_eq : p = 0
          · simp [hp_eq]
          · have : markovSeqProb p q sPast / (markovSeqProb p q sPast * p) = p⁻¹ := by
              field_simp [hs0, hp_eq]
            rw [this, Real.log_inv]; ring
        have ht0 : markovSeqProb p q sPast * (1 - p) *
            Real.log (markovSeqProb p q sPast / (markovSeqProb p q sPast * (1 - p))) =
            markovSeqProb p q sPast * (-(1 - p) * Real.log (1 - p)) := by
          by_cases hp_eq : 1 - p = 0
          · simp [hp_eq]
          · have : markovSeqProb p q sPast / (markovSeqProb p q sPast * (1 - p)) = (1 - p)⁻¹ := by
              field_simp [hs0, hp_eq]
            rw [this, Real.log_inv]; ring
        rw [ht1, ht0]; ring
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul,
      markovSeqProb_filter_last hp0 hq0 m false, markovStatProb_def]
    simp
  have hbranch1 :
      (∑ sPast ∈ Finset.univ.filter (fun s : Fin (m + 1) → Bool ↦ s (Fin.last m) = true),
        (markovSeqProb p q sPast * markovNextProb p q sPast (M := m + 2) true *
            Real.log (markovSeqProb p q sPast /
              (markovSeqProb p q sPast * markovNextProb p q sPast (M := m + 2) true)) +
          markovSeqProb p q sPast * markovNextProb p q sPast (M := m + 2) false *
            Real.log (markovSeqProb p q sPast /
              (markovSeqProb p q sPast * markovNextProb p q sPast (M := m + 2) false)))) =
      markovStatProbOne p q * (-q * Real.log q - (1 - q) * Real.log (1 - q)) := by
    have hinner : ∀ sPast ∈ Finset.univ.filter
        (fun s : Fin (m + 1) → Bool ↦ s (Fin.last m) = true),
        markovSeqProb p q sPast * markovNextProb p q sPast (M := m + 2) true *
            Real.log (markovSeqProb p q sPast /
              (markovSeqProb p q sPast * markovNextProb p q sPast (M := m + 2) true)) +
          markovSeqProb p q sPast * markovNextProb p q sPast (M := m + 2) false *
            Real.log (markovSeqProb p q sPast /
              (markovSeqProb p q sPast * markovNextProb p q sPast (M := m + 2) false)) =
        markovSeqProb p q sPast * (-q * Real.log q - (1 - q) * Real.log (1 - q)) := by
      intro sPast hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      have hlast : sPast ⟨m, by omega⟩ = true := by simpa [Fin.last] using hs
      have hnt : markovNextProb p q sPast (M := m + 2) true = 1 - q := by
        simp [markovNextProb_def, hM', hlast, markovTransProb_def]
      have hnf : markovNextProb p q sPast (M := m + 2) false = q := by
        simp [markovNextProb_def, hM', hlast, markovTransProb_def]
      rw [hnt, hnf]
      by_cases hs0 : markovSeqProb p q sPast = 0
      · simp [hs0]
      · have ht1 : markovSeqProb p q sPast * (1 - q) *
            Real.log (markovSeqProb p q sPast / (markovSeqProb p q sPast * (1 - q))) =
            markovSeqProb p q sPast * (-(1 - q) * Real.log (1 - q)) := by
          by_cases hq_eq : 1 - q = 0
          · simp [hq_eq]
          · have : markovSeqProb p q sPast / (markovSeqProb p q sPast * (1 - q)) = (1 - q)⁻¹ := by
              field_simp [hs0, hq_eq]
            rw [this, Real.log_inv]; ring
        have ht0 : markovSeqProb p q sPast * q *
            Real.log (markovSeqProb p q sPast / (markovSeqProb p q sPast * q)) =
            markovSeqProb p q sPast * (-q * Real.log q) := by
          by_cases hq_eq : q = 0
          · simp [hq_eq]
          · have : markovSeqProb p q sPast / (markovSeqProb p q sPast * q) = q⁻¹ := by
              field_simp [hs0, hq_eq]
            rw [this, Real.log_inv]; ring
        rw [ht1, ht0]; ring
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul,
      markovSeqProb_filter_last hp0 hq0 m true, markovStatProb_def]
    simp
  rw [hbranch0, hbranch1, markovEntropyRate_def, binEntropy2_def, binEntropy2_def,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog_def]
  ring

/-- Equivalence of both conditional entropy $H_2(S_i \mid S_{i-M+1}^{i-1})$ and marginal entropy
$H_2(S_i)$ with $H_2(\lambda_0)$ for an independent Bernoulli source on `jointWindowMeasure`. -/
theorem condEntropyBits_curr_given_past_ind {lam0 : ℝ}
    (h0 : 0 ≤ lam0) (h1 : lam0 ≤ 1)
    {M : ℕ}
    (W : (Fin (M - 1) → Bool) → Bool → Bool → ℝ)
    (hW : ∀ s b b', 0 ≤ W s b b')
    (hW1 : ∀ s b, ∑ b' : Bool, W s b b' = 1) :
    let piNext : (Fin (M - 1) → Bool) → Bool → ℝ := fun _ b ↦ if b then 1 - lam0 else lam0
    let P := jointWindowMeasure (indSeqProb lam0) piNext W
      (indSeqProb_nonneg h0 h1)
      (fun _ b ↦ by cases b <;> dsimp [piNext] <;> linarith)
      hW (indSeqProb_sum_one lam0 (M - 1))
      (fun _ ↦ by simp only [piNext, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]; ring) hW1
    condEntropyBits (fun z ↦ z.2.1) (fun z ↦ z.1) P = binEntropy2 lam0 ∧
    shannonEntropyBits (fun z ↦ z.2.1) P = binEntropy2 lam0 := by
  intro piNext P
  have hmS : Measurable (fun z : (Fin (M - 1) → Bool) × Bool × Bool ↦ z.2.1) :=
    measurable_fst.comp measurable_snd
  have hmPast : Measurable (fun z : (Fin (M - 1) → Bool) × Bool × Bool ↦ z.1) :=
    measurable_fst
  have hMarg : ∀ b : Bool, (P.map (fun z ↦ z.2.1)).real {b} = piNext default b := by
    intro b
    rw [measureReal_map_singleton P hmS b, Fintype.sum_prod_type]
    have hinner : ∀ sPast : Fin (M - 1) → Bool,
        (∑ p0 : Bool × Bool, if p0.1 = b then P.real {(sPast, p0)} else 0) =
        indSeqProb lam0 sPast * piNext default b := by
      intro sPast
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_bool]
      cases b <;>
        simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, zero_add, add_zero] <;>
        rw [measureReal_jointWindowMeasure_singleton, measureReal_jointWindowMeasure_singleton,
          windowJointProb_def, windowJointProb_def] <;>
        dsimp only
      · have hw := hW1 sPast false
        rw [Fintype.sum_bool] at hw
        calc indSeqProb lam0 sPast * piNext sPast false * W sPast false true +
            indSeqProb lam0 sPast * piNext sPast false * W sPast false false
          = indSeqProb lam0 sPast * piNext default false *
              (W sPast false true + W sPast false false) := by simp only [piNext]; ring
          _ = indSeqProb lam0 sPast * piNext default false := by rw [hw, mul_one]
      · have hw := hW1 sPast true
        rw [Fintype.sum_bool] at hw
        calc indSeqProb lam0 sPast * piNext sPast true * W sPast true true +
            indSeqProb lam0 sPast * piNext sPast true * W sPast true false
          = indSeqProb lam0 sPast * piNext default true *
              (W sPast true true + W sPast true false) := by simp only [piNext]; ring
          _ = indSeqProb lam0 sPast * piNext default true := by rw [hw, mul_one]
    simp_rw [hinner, ← Finset.sum_mul, indSeqProb_sum_one, one_mul]
  have hShannon : shannonEntropyBits (fun z ↦ z.2.1) P = binEntropy2 lam0 := by
    rw [shannonEntropyBits_def, InformationTheory.shannonEntropyRVReal_def,
      InformationTheory.shannonEntropyReal_def, Fintype.sum_bool, hMarg true, hMarg false,
      binEntropy2_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [piNext, ↓reduceIte, Bool.false_eq_true]
    ring
  have hAtom : ∀ (b : Bool) (sPast : Fin (M - 1) → Bool),
      (P.map fun z ↦ (z.2.1, z.1)).real {(b, sPast)} =
        indSeqProb lam0 sPast * piNext sPast b := by
    intro b sPast
    rw [measureReal_map_singleton P (hmS.prodMk hmPast) (b, sPast), Fintype.sum_prod_type]
    have houter : ∀ s : Fin (M - 1) → Bool,
        (∑ p0 : Bool × Bool, if (p0.1, s) = (b, sPast) then P.real {(s, p0)} else 0) =
        if s = sPast then indSeqProb lam0 sPast * piNext sPast b else 0 := by
      intro s
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_bool]
      by_cases hs : s = sPast
      · subst hs
        cases b <;>
          simp only [Prod.mk.injEq, and_true, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
            zero_add, add_zero] <;>
          rw [measureReal_jointWindowMeasure_singleton, measureReal_jointWindowMeasure_singleton,
            windowJointProb_def, windowJointProb_def] <;>
          dsimp only
        · have hw := hW1 s false
          rw [Fintype.sum_bool] at hw
          calc indSeqProb lam0 s * piNext s false * W s false true +
              indSeqProb lam0 s * piNext s false * W s false false
            = indSeqProb lam0 s * piNext s false * (W s false true + W s false false) := by ring
            _ = indSeqProb lam0 s * piNext s false := by rw [hw, mul_one]
        · have hw := hW1 s true
          rw [Fintype.sum_bool] at hw
          calc indSeqProb lam0 s * piNext s true * W s true true +
              indSeqProb lam0 s * piNext s true * W s true false
            = indSeqProb lam0 s * piNext s true * (W s true true + W s true false) := by ring
            _ = indSeqProb lam0 s * piNext s true := by rw [hw, mul_one]
      · simp [hs]
    simp_rw [houter]
    simp
  have hSnd : ∀ sPast : Fin (M - 1) → Bool,
      (P.map fun z ↦ (z.2.1, z.1)).snd.real {sPast} = indSeqProb lam0 sPast := by
    intro sPast
    have hpre : Prod.snd ⁻¹' ({sPast} : Set (Fin (M - 1) → Bool)) =
        {(false, sPast), (true, sPast)} := by
      ext ⟨a, c⟩; cases a <;> simp [Prod.ext_iff]
    have hdisj : Disjoint ({(false, sPast)} : Set (Bool × (Fin (M - 1) → Bool)))
        {(true, sPast)} := by simp
    have hunion : ({(false, sPast), (true, sPast)} : Set (Bool × (Fin (M - 1) → Bool))) =
        {(false, sPast)} ∪ {(true, sPast)} := by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
    rw [MeasureTheory.measureReal_def, Measure.snd_apply (measurableSet_singleton _),
      hpre, hunion, measure_union hdisj (measurableSet_singleton _),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    have ha0 := hAtom false sPast
    have ha1 := hAtom true sPast
    rw [MeasureTheory.measureReal_def] at ha0 ha1
    rw [ha0, ha1]
    simp [piNext]; ring
  have hCond : condEntropyBits (fun z ↦ z.2.1) (fun z ↦ z.1) P = binEntropy2 lam0 := by
    rw [condEntropyBits_def, InformationTheory.condEntropyRVReal_def,
      InformationTheory.condEntropyReal_def, Finset.sum_div]
    simp_rw [Fintype.sum_bool, hAtom, hSnd]
    have hinner : ∀ sPast : Fin (M - 1) → Bool,
        indSeqProb lam0 sPast * piNext sPast true *
            Real.log (indSeqProb lam0 sPast / (indSeqProb lam0 sPast * piNext sPast true)) +
          indSeqProb lam0 sPast * piNext sPast false *
            Real.log (indSeqProb lam0 sPast / (indSeqProb lam0 sPast * piNext sPast false)) =
        indSeqProb lam0 sPast * (-(1 - lam0) * Real.log (1 - lam0) - lam0 * Real.log lam0) := by
      intro sPast
      by_cases hs0 : indSeqProb lam0 sPast = 0
      · simp [hs0]
      · simp only [piNext, ↓reduceIte, Bool.false_eq_true]
        have ht1 : indSeqProb lam0 sPast * (1 - lam0) *
            Real.log (indSeqProb lam0 sPast / (indSeqProb lam0 sPast * (1 - lam0))) =
            indSeqProb lam0 sPast * (-(1 - lam0) * Real.log (1 - lam0)) := by
          by_cases hl : 1 - lam0 = 0
          · simp [hl]
          · have : indSeqProb lam0 sPast / (indSeqProb lam0 sPast * (1 - lam0)) = (1 - lam0)⁻¹ := by
              field_simp [hs0, hl]
            rw [this, Real.log_inv]; ring
        have ht0 : indSeqProb lam0 sPast * lam0 *
            Real.log (indSeqProb lam0 sPast / (indSeqProb lam0 sPast * lam0)) =
            indSeqProb lam0 sPast * (-lam0 * Real.log lam0) := by
          by_cases hl : lam0 = 0
          · simp [hl]
          · have : indSeqProb lam0 sPast / (indSeqProb lam0 sPast * lam0) = lam0⁻¹ := by
              field_simp [hs0, hl]
            rw [this, Real.log_inv]; ring
        rw [ht1, ht0]; ring
    rw [← Finset.sum_div, Finset.sum_congr rfl fun sPast _ ↦ hinner sPast, ← Finset.sum_mul,
      indSeqProb_sum_one, one_mul, binEntropy2_def,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog_def]
    ring
  exact ⟨hCond, hShannon⟩

end Papers.arxiv_2308_03042
