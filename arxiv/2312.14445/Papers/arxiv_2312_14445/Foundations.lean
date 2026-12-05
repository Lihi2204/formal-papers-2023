module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Bender, S. E. Ferrando, K. Gajewski, A.
   L. Gonzalez, "Superhedging Supermartingales", arXiv:2312.14445,
   https://arxiv.org/abs/2312.14445. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Martingale.Superhedging.Basic
public import PaperLib.Probability.Martingale.Superhedging.Operators
public import PaperLib.Probability.Martingale.Superhedging.Supermartingale
public import Papers.arxiv_2312_14445.Conditions
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Foundations, Supermartingales, and Decomposition for *Superhedging Supermartingales*

Formalization of Sections 2–4 and Appendices A–B of Bender–Ferrando–Gajewski–Gonzalez
(*Superhedging Supermartingales*, `arXiv:2312.14445`) on canonical
`ProbabilityTheory.Superhedging` carriers under standard Lean axioms, together with two finite
arbitrage-free tree counterexamples witnessing sharpness of the finiteness hypotheses in
Proposition B.1(d) and Corollary 3.5(b).

## Main declarations

* `Papers.arxiv_2312_14445.ElementaryAt`, `Papers.arxiv_2312_14445.ElementaryGlobal`,
  `Papers.arxiv_2312_14445.elementaryAt_vector_space`: elementary portfolio spaces `ℰ_{(S, j)}`,
  `ℰ_j`.
* `Papers.arxiv_2312_14445.prop_overlineI_basic`, `Papers.arxiv_2312_14445.prop_leinert_null`,
  `Papers.arxiv_2312_14445.remark_propertyL_iff_zero_le`,
  `Papers.arxiv_2312_14445.remark_badLSet_eq_carrier_of_not_propertyL0`,
  `Papers.arxiv_2312_14445.remark_overlineI0_compl_null_eq_one`: basic operator, nullity, and
  continuity-from-below properties.
* `Papers.arxiv_2312_14445.remark_martingale_condIntegrable_and_iff`,
  `Papers.arxiv_2312_14445.example_supermart_a`–`example_supermart_d`,
  `Papers.arxiv_2312_14445.lemma_st_portfolio`,
  `Papers.arxiv_2312_14445.prop_tower_inequality`,
  `Papers.arxiv_2312_14445.cor_martingale_a`, `Papers.arxiv_2312_14445.cor_martingale_b`:
  trajectorial supermartingales, stopping-time portfolios, tower inequality, and martingale
  criteria.
* `Papers.arxiv_2312_14445.theorem_supermartingale_decomposition`,
  `Papers.arxiv_2312_14445.lemma_finite_maturity`, `Papers.arxiv_2312_14445.lemma_aggregation`:
  supermartingale decomposition, Finite Maturity Lemma, and Aggregation Lemma.
* `Papers.arxiv_2312_14445.lemma_price_minus_infinity`,
  `Papers.arxiv_2312_14445.partitionIndexSet`, `Papers.arxiv_2312_14445.partitionPortfolio`,
  `Papers.arxiv_2312_14445.lemma_nullity_of_Nj`,
  `Papers.arxiv_2312_14445.prop_required_properties_a`–`prop_required_properties_e`,
  `Papers.arxiv_2312_14445.cor_leq_ae`, `Papers.arxiv_2312_14445.prop_properties_L`,
  `Papers.arxiv_2312_14445.lemma_integ_property`,
  `Papers.arxiv_2312_14445.cor_linearity_of_sigma`: Appendix A–B partition and superhedging
  calculus.
* `Papers.arxiv_2312_14445.prop_required_properties_d_counterexample`,
  `Papers.arxiv_2312_14445.cor_martingale_b_counterexample`: finite arbitrage-free tree
  counterexamples witnessing sharpness of the finiteness hypotheses in Proposition B.1(d) and
  Corollary 3.5(b).

## Source correspondence

Reference: `main.tex` (`arXiv:2312.14445`).

* Section 2: `ElementaryAt`, `ElementaryGlobal`,
  `elementaryAt_vector_space`, `prop_overlineI_basic`, `prop_leinert_null`,
  `remark_propertyL_iff_zero_le`, `remark_badLSet_eq_carrier_of_not_propertyL0`,
  `remark_overlineI0_compl_null_eq_one`.
* Section 3:
  `remark_martingale_condIntegrable_and_iff`, `example_supermart_a`–`example_supermart_d`,
  `lemma_st_portfolio`, `prop_tower_inequality`, `cor_martingale_a`, `cor_martingale_b`.
* Section 4: `theorem_supermartingale_decomposition`,
  `lemma_finite_maturity`, `lemma_aggregation`.
* Appendix A:
  `lemma_price_minus_infinity`, `partitionIndexSet`, `partitionRep_properties`,
  `isNonAnticipativeSeq_partitionPortfolio`, `lemma_nullity_of_Nj`.
* Appendix B:
  `prop_required_properties_a`–`prop_required_properties_e`, `cor_leq_ae`, `prop_properties_L`,
  `lemma_integ_property`, `cor_linearity_of_sigma`.

## Formalization Notes

See `README.md#formalization-notes` for the two repaired finiteness omissions in Proposition
B.1(d) and Corollary 3.5(b), witnessed by
`prop_required_properties_d_counterexample` and `cor_martingale_b_counterexample`.
-/

public section

namespace Papers.arxiv_2312_14445

open PaperLib.ProbabilityTheory.Superhedging Filter Set

/-! ### Basic setting and fundamental operators -/

/-- Conditional elementary portfolio space `ℰ_{(S, j)}`. -/
def ElementaryAt (𝒮 : TrajectorySpace) (S : ℕ → ℝ) (j : ℕ) (f : (ℕ → ℝ) → ℝ) : Prop :=
  ∃ (V : ℝ) (H : ℕ → (ℕ → ℝ) → ℝ) (nf : ℕ),
    IsCondPortfolio 𝒮 S j H ∧ ∀ T ∈ condSpace 𝒮 S j, f T = portfolioVal V H j nf T
lemma elementaryAt_def (𝒮 : TrajectorySpace) (S : ℕ → ℝ) (j : ℕ) (f : (ℕ → ℝ) → ℝ) :
    ElementaryAt 𝒮 S j f ↔ ∃ (V : ℝ) (H : ℕ → (ℕ → ℝ) → ℝ) (nf : ℕ),
      IsCondPortfolio 𝒮 S j H ∧ ∀ T ∈ condSpace 𝒮 S j, f T = portfolioVal V H j nf T := Iff.rfl
/-- Global time-`j` elementary space `ℰ_j`. -/
def ElementaryGlobal (𝒮 : TrajectorySpace) (j : ℕ) (f : (ℕ → ℝ) → ℝ) : Prop :=
  ∀ S ∈ 𝒮, ElementaryAt 𝒮 S j f
lemma elementaryGlobal_def (𝒮 : TrajectorySpace) (j : ℕ) (f : (ℕ → ℝ) → ℝ) :
    ElementaryGlobal 𝒮 j f ↔ ∀ S ∈ 𝒮, ElementaryAt 𝒮 S j f := Iff.rfl
/-- `ElementaryAt 𝒮 S j` contains constants and is closed under addition and scaling. -/
theorem elementaryAt_vector_space (𝒮 : TrajectorySpace) (S : ℕ → ℝ) (j : ℕ) :
    (∀ c : ℝ, ElementaryAt 𝒮 S j (fun _ ↦ c)) ∧
    (∀ f g : (ℕ → ℝ) → ℝ, ElementaryAt 𝒮 S j f → ElementaryAt 𝒮 S j g →
      ElementaryAt 𝒮 S j (fun T ↦ f T + g T)) ∧
    (∀ (c : ℝ) (f : (ℕ → ℝ) → ℝ), ElementaryAt 𝒮 S j f →
      ElementaryAt 𝒮 S j (fun T ↦ c * f T)) :=
  ⟨fun c ↦ ⟨c, fun _ _ ↦ 0, j, isCondPortfolio_zero 𝒮 S j,
      fun T _ ↦ (portfolioVal_self c _ j T).symm⟩,
    fun _ _ ⟨V₁, H₁, n₁, hH₁, hf⟩ ⟨V₂, H₂, n₂, hH₂, hg⟩ ↦
      ⟨V₁ + V₂, fun i U ↦ (if i < max j n₁ then H₁ i U else 0) +
        (if i < max j n₂ then H₂ i U else 0), max j (max n₁ n₂),
        (hH₁.truncate (max j n₁)).add (hH₂.truncate (max j n₂)), fun T hT ↦ by
          dsimp only; rw [hf T hT, hg T hT, portfolioVal_add,
            portfolioVal_truncate_max V₁ H₁ (max_le_max_left j (le_max_left n₁ n₂)) T,
            portfolioVal_truncate_max V₂ H₂ (max_le_max_left j (le_max_right n₁ n₂)) T]⟩,
    fun c _ ⟨V, H, nf, hH, hf⟩ ↦ ⟨c * V, fun i U ↦ c * H i U, nf, hH.smul c,
      fun T hT ↦ by dsimp only; rw [hf T hT, portfolioVal_smul]⟩⟩
/-- Isotonicity, positive homogeneity, countable subadditivity, and unit bound for `overlineI0`. -/
theorem prop_overlineI_basic (𝒮 : TrajectorySpace) :
    (∀ f g : (ℕ → ℝ) → EReal, (∀ T ∈ 𝒮, f T ≤ g T) → overlineI0 𝒮 f ≤ overlineI0 𝒮 g) ∧
    (∀ (c : ℝ), 0 ≤ c → ∀ f : (ℕ → ℝ) → EReal,
      overlineI0 𝒮 (fun T ↦ (c : EReal) * f T) = (c : EReal) * overlineI0 𝒮 f) ∧
    (∀ f : ℕ → (ℕ → ℝ) → EReal, overlineI0 𝒮 (fun T ↦ nonnegSeries (fun k ↦ f k T)) ≤
      nonnegSeries (fun k ↦ overlineI0 𝒮 (f k))) ∧
    overlineI0 𝒮 (indicatorEReal 𝒮.carrier) ≤ 1 :=
  ⟨fun _ _ h ↦ overlineI_mono h _, fun _ hc f ↦ overlineI_smul_of_nonneg hc f _,
    fun f ↦ overlineI_nonnegSeries_le 𝒮 0 f _, overlineI0_indicator_carrier_le_one 𝒮⟩
/-- Characterization of null functions via a.e. vanishing and countable stability of null sets. -/
theorem prop_leinert_null (𝒮 : TrajectorySpace) :
    (∀ g : (ℕ → ℝ) → EReal, IsNullFn 𝒮 g ↔ HoldsAE 𝒮 (fun S ↦ g S = 0)) ∧
    (∀ E : ℕ → Set (ℕ → ℝ), (∀ k, IsNullSet 𝒮 (E k)) → IsNullSet 𝒮 (⋃ k, E k)) :=
  ⟨fun _ ↦ isNullFn_iff_ae_eq_zero, fun _ ↦ isNullSet_iUnion⟩
private lemma neg_coe_le_iff_zero_le_upperAdd (a : ℝ) {b : EReal} (hb : 0 ≤ b) :
    ((-a : ℝ) : EReal) ≤ b ↔ (0 : EReal) ≤ upperAdd (a : EReal) b := by
  induction b with
  | bot => exact absurd hb (not_le_of_gt EReal.bot_lt_zero)
  | top => simp
  | coe r =>
    rw [upperAdd_coe, ← EReal.coe_zero, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    constructor <;> intro h <;> linarith
/-- Equivalence between `PropertyL 𝒮 S j` and its zero-lower-bound formulation. -/
theorem remark_propertyL_iff_zero_le (𝒮 : TrajectorySpace) (S : ℕ → ℝ) (j : ℕ) :
    PropertyL 𝒮 S j ↔ ∀ (V0 : ℝ) (H0 : ℕ → (ℕ → ℝ) → ℝ) (n0 : ℕ) (V : ℕ → ℝ)
      (H : ℕ → ℕ → (ℕ → ℝ) → ℝ), IsCondPortfolio 𝒮 S j H0 →
      (∀ m, IsNonnegCondPortfolio 𝒮 S j (V m) (H m)) →
      (∀ T ∈ condSpace 𝒮 S j, (0 : EReal) ≤ upperAdd (portfolioVal V0 H0 j n0 T : EReal)
        (nonnegSeries (fun m ↦ liminfPortfolio (V m) (H m) j T))) →
      (0 : EReal) ≤ upperAdd (V0 : EReal) (nonnegSeries (fun m ↦ (V m : EReal))) := by
  rw [propertyL_def]; refine ⟨fun hL V0 H0 n0 V H hcp0 hnp hcov ↦
    (neg_coe_le_iff_zero_le_upperAdd V0 (nonnegSeries_nonneg _)).mp <|
      hL (-V0) (fun i U ↦ -H0 i U) n0 V H hcp0.neg hnp fun T hT ↦ by
        rw [portfolioVal_neg]
        exact (neg_coe_le_iff_zero_le_upperAdd _ (nonnegSeries_nonneg _)).mpr (hcov T hT),
    fun hz V0 H0 nf V H hcp0 hnp hcov ↦ ?_⟩
  have hV0 := hz (-V0) (fun i U ↦ -H0 i U) nf V H hcp0.neg hnp fun T hT ↦ by
    rw [portfolioVal_neg, ← neg_coe_le_iff_zero_le_upperAdd _ (nonnegSeries_nonneg _), neg_neg]
    exact hcov T hT
  simpa [neg_neg] using (neg_coe_le_iff_zero_le_upperAdd (-V0) (nonnegSeries_nonneg _)).mpr hV0
/-- If `PropertyL0 𝒮` fails, then `badLSet 𝒮` equals `𝒮.carrier`. -/
theorem remark_badLSet_eq_carrier_of_not_propertyL0 {𝒮 : TrajectorySpace}
    (hnL0 : ¬ PropertyL0 𝒮) : badLSet 𝒮 = 𝒮.carrier := by
  ext S; rw [badLSet_def, Set.mem_ofPred_eq, mem_carrier_iff]
  exact ⟨fun h ↦ h.1, fun hS ↦ ⟨hS, 0, fun hL ↦ hnL0 ((propertyL_zero_iff hS).mp hL)⟩⟩
/-- Under `PropertyL0 𝒮`, `1_𝒮` and complements of null sets have outer integral `1` (in
particular `𝒮 \ badLSet 𝒮` under `AssumptionLAE 𝒮`). -/
theorem remark_overlineI0_compl_null_eq_one {𝒮 : TrajectorySpace} (hL0 : PropertyL0 𝒮) :
    overlineI0 𝒮 (indicatorEReal 𝒮.carrier) = 1 ∧
    (∀ M : Set (ℕ → ℝ), IsNullSet 𝒮 M → overlineI0 𝒮 (indicatorEReal (𝒮.carrier \ M)) = 1) ∧
    (AssumptionLAE 𝒮 → overlineI0 𝒮 (indicatorEReal (𝒮.carrier \ badLSet 𝒮)) = 1) :=
  ⟨by simpa only [sdiff_empty] using
      overlineI0_indicator_compl_eq_one_of_propertyL0 hL0 (isNullSet_empty 𝒮),
    fun _ hM ↦ overlineI0_indicator_compl_eq_one_of_propertyL0 hL0 hM,
    fun hLAE ↦ overlineI0_indicator_compl_eq_one_of_propertyL0 hL0 hLAE.2⟩

/-! ### Supermartingales: definition, examples, tower inequality, and martingale criteria -/

/-- Martingales have conditionally integrable successors and coincide with super- and
submartingales under `AssumptionLAE 𝒮`. -/
theorem remark_martingale_condIntegrable_and_iff {𝒮 : TrajectorySpace} {f : ℕ → (ℕ → ℝ) → EReal} :
    (IsMartingale 𝒮 f → ∀ j, IsCondIntegrable 𝒮 j (f (j + 1))) ∧
    (AssumptionLAE 𝒮 → (IsSupermartingale 𝒮 f ∧ IsSubmartingale 𝒮 f ↔ IsMartingale 𝒮 f)) :=
  ⟨fun hf j ↦ hf.isCondIntegrable_succ j, fun hLAE ↦
    ⟨fun ⟨h1, h2⟩ ↦ isMartingale_of_isSupermartingale_of_isSubmartingale hLAE h1 h2,
      fun hm ↦ ⟨hm.isSupermartingale, hm.isSubmartingale⟩⟩⟩
/-- Under `AssumptionLAE 𝒮`, non-anticipative portfolio processes and coordinates are martingales,
with `σ̄_j M_{j+1}(S) = M_j(S)` whenever `PropertyL 𝒮 S j` holds. -/
theorem example_supermart_a {𝒮 : TrajectorySpace} (hLAE : AssumptionLAE 𝒮) :
    (∀ (V : ℝ) (H : ℕ → (ℕ → ℝ) → ℝ), IsNonAnticipativeSeq 𝒮 H →
      IsMartingale 𝒮 (fun j S ↦ (portfolioVal V H 0 j S : EReal)) ∧
      ∀ (S : ℕ → ℝ) (j : ℕ), S ∈ 𝒮 → PropertyL 𝒮 S j →
        overlineSigma 𝒮 j (fun T ↦ (portfolioVal V H 0 (j + 1) T : EReal)) S =
          (portfolioVal V H 0 j S : EReal)) ∧
    IsMartingale 𝒮 (fun j S ↦ (S j : EReal)) := by
  refine ⟨fun V H hH ↦ ⟨isMartingale_portfolioVal_of_assumptionLAE hLAE V hH,
    fun S j hS hL ↦ ?_⟩, isMartingale_coord_of_assumptionLAE hLAE⟩
  have hEq : ∀ T ∈ condSpace 𝒮 S j, (portfolioVal V H 0 (j + 1) T : EReal) =
      (portfolioVal (portfolioVal V H 0 j S) H j (j + 1) T : EReal) := fun T hT ↦ by
    rw [portfolioVal_split V H (Nat.zero_le j) (Nat.le_succ j) T,
      portfolioVal_congr_on_condSpace (hH.isCondPortfolio (fun _ ↦ 𝒮.s0) 0) V
        (by simpa using hT.1) (by simpa using hS) hT.2]
  rw [le_antisymm (overlineSigma_mono_on_condSpace fun T hT ↦ (hEq T hT).le)
    (overlineSigma_mono_on_condSpace fun T hT ↦ (hEq T hT).symm.le)]
  exact overlineSigma_portfolioVal_eq_of_propertyL hL _ (hH.isCondPortfolio S j)
/-- `(σ̄_j f)_{j ≥ 0}` is a supermartingale and `(σ̲_j f)_{j ≥ 0}` is a submartingale. -/
theorem example_supermart_b (𝒮 : TrajectorySpace) (f : (ℕ → ℝ) → EReal) :
    IsSupermartingale 𝒮 (fun j S ↦ overlineSigma 𝒮 j f S) ∧
    IsSubmartingale 𝒮 (fun j S ↦ underlineSigma 𝒮 j f S) :=
  ⟨isSupermartingale_overlineSigma 𝒮 f, isSubmartingale_underlineSigma 𝒮 f⟩
/-- Stability of real-valued supermartingales and submartingales under nonnegative transforms. -/
theorem example_supermart_c {𝒮 : TrajectorySpace} {f D : ℕ → (ℕ → ℝ) → ℝ}
    (hD : IsNonAnticipativeSeq 𝒮 D) (hD_nonneg : ∀ j, ∀ S ∈ 𝒮, 0 ≤ D j S) :
    (IsSupermartingale 𝒮 (fun j S ↦ (f j S : EReal)) →
      IsSupermartingale 𝒮 (fun j S ↦ (martingaleTransform f D j S : EReal))) ∧
    (IsSubmartingale 𝒮 (fun j S ↦ (f j S : EReal)) →
      IsSubmartingale 𝒮 (fun j S ↦ (martingaleTransform f D j S : EReal))) :=
  ⟨fun hf ↦ isSupermartingale_transform hf hD hD_nonneg,
    fun hf ↦ isSubmartingale_transform hf hD hD_nonneg⟩
/-- The stopped sequence of an extended-real supermartingale is a supermartingale. -/
theorem example_supermart_d {𝒮 : TrajectorySpace} {f : ℕ → (ℕ → ℝ) → EReal}
    (hf : IsSupermartingale 𝒮 f) {τ : (ℕ → ℝ) → ℕ∞} (hτ : IsStoppingTime 𝒮 τ) :
    IsSupermartingale 𝒮 (stoppedSeq f τ) :=
  isSupermartingale_stopped hf hτ
/-- Switching non-anticipative sequences or conditional portfolios at a stopping time preserves
non-anticipativity. -/
theorem lemma_st_portfolio {𝒮 : TrajectorySpace} {τ : (ℕ → ℝ) → ℕ∞} (hτ : IsStoppingTime 𝒮 τ) :
    (∀ {α : Type*} (H1 H2 : ℕ → (ℕ → ℝ) → α), IsNonAnticipativeSeq 𝒮 H1 →
      IsNonAnticipativeSeq 𝒮 H2 → IsNonAnticipativeSeq 𝒮 (stPortfolio τ H1 H2)) ∧
    (∀ (S : ℕ → ℝ) (j : ℕ) (H1 H2 : ℕ → (ℕ → ℝ) → ℝ), IsCondPortfolio 𝒮 S j H1 →
      IsCondPortfolio 𝒮 S j H2 → IsCondPortfolio 𝒮 S j (stPortfolio τ H1 H2)) :=
  ⟨fun _ _ h1 h2 ↦ isNonAnticipativeSeq_stPortfolio hτ h1 h2,
    fun _ _ _ _ h1 h2 ↦ h1.stPortfolio hτ h2⟩
/-- Conditional tower inequality `σ̄_j (σ̄_k f)(S) ≤ σ̄_j f(S)` for `j ≤ k`. -/
theorem prop_tower_inequality {𝒮 : TrajectorySpace} {j k : ℕ} (hjk : j ≤ k)
    (f : (ℕ → ℝ) → EReal) (S : ℕ → ℝ) :
    overlineSigma 𝒮 j (overlineSigma 𝒮 k f) S ≤ overlineSigma 𝒮 j f S :=
  overlineSigma_overlineSigma_le hjk f S
/-- Under `AssumptionLAE 𝒮`, conditional integrability at every `j` yields a martingale. -/
theorem cor_martingale_a {𝒮 : TrajectorySpace} (hLAE : AssumptionLAE 𝒮)
    {f : (ℕ → ℝ) → EReal} (hint : ∀ j, IsCondIntegrable 𝒮 j f) :
    IsMartingale 𝒮 (fun j S ↦ overlineSigma 𝒮 j f S) :=
  isMartingale_overlineSigma_of_condIntegrable hLAE hint
/-- Under `AssumptionLAE 𝒮`, `σ̄_0 f - σ̲_0 f = 0` and `overlineI0 = overlineSigma0` on nonnegative
finite-maturity functions make `(σ̄_j f)` a martingale. -/
theorem cor_martingale_b {𝒮 : TrajectorySpace} (hLAE : AssumptionLAE 𝒮)
    {f : (ℕ → ℝ) → EReal} (hint0 : upperSub (overlineSigma0 𝒮 f) (underlineSigma0 𝒮 f) = 0)
    (hI_eq_sig : ∀ g : (ℕ → ℝ) → EReal, (∀ S ∈ 𝒮, 0 ≤ g S) → IsFiniteMaturity 𝒮 g →
      overlineI0 𝒮 g = overlineSigma0 𝒮 g) :
    IsMartingale 𝒮 (fun j S ↦ overlineSigma 𝒮 j f S) :=
  isMartingale_overlineSigma_of_integrable hLAE hint0 hI_eq_sig

/-! ### Supermartingale decomposition and supporting lemmas -/

/-- Trajectorial supermartingale decomposition characterization under `AssumptionLAE 𝒮`. -/
theorem theorem_supermartingale_decomposition {𝒮 : TrajectorySpace} (hLAE : AssumptionLAE 𝒮)
    {f : ℕ → (ℕ → ℝ) → ℝ} (hf : IsNonAnticipativeSeq 𝒮 f) :
    IsSupermartingale 𝒮 (fun j S ↦ (f j S : EReal)) ↔ ∃ Nf : Set (ℕ → ℝ), IsNullSet 𝒮 Nf ∧
      ∀ δ : ℕ → ℝ, (∀ j, 0 < δ j) → ∃ H A : ℕ → (ℕ → ℝ) → ℝ,
        IsNonAnticipativeSeq 𝒮 H ∧ IsNonAnticipativeSeq 𝒮 A ∧
        (∀ S ∈ 𝒮, Monotone (fun i ↦ A i S)) ∧ (∀ S ∈ 𝒮, A 0 S = 0) ∧
        ∀ S ∈ 𝒮.carrier \ Nf, ∀ i : ℕ, f i S = f 0 S +
          (∑ j ∈ Finset.range i, H j S * delta S j) - A i S + (∑ j ∈ Finset.range i, δ j) :=
  supermartingale_decomposition_iff hLAE hf
/-- Finite-maturity superhedging bound at `nf` and constancy on `condSpace 𝒮 S nf`. -/
theorem lemma_finite_maturity {𝒮 : TrajectorySpace} {f : (ℕ → ℝ) → ℝ} {j nf n0 : ℕ}
    {S : ℕ → ℝ} (hf : HasMaturity 𝒮 nf f) (hj : j ≤ nf) (hS : S ∈ 𝒮) (hL : PropertyL 𝒮 S nf)
    {V0 : ℝ} {H0 : ℕ → (ℕ → ℝ) → ℝ} {V : ℕ → ℝ} {H : ℕ → ℕ → (ℕ → ℝ) → ℝ}
    (hcp0 : IsCondPortfolio 𝒮 S j H0) (hnp : ∀ m, IsNonnegCondPortfolio 𝒮 S j (V m) (H m))
    (hcov : ∀ T ∈ condSpace 𝒮 S j, (f T : EReal) ≤ upperAdd (portfolioVal V0 H0 j n0 T : EReal)
      (nonnegSeries (fun m ↦ liminfPortfolio (V m) (H m) j T))) :
    (∀ T ∈ condSpace 𝒮 S nf, (f T : EReal) ≤ upperAdd (portfolioVal V0 H0 j (min nf n0) T : EReal)
      (nonnegSeries (fun m ↦ (portfolioVal (V m) (H m) j nf T : EReal)))) ∧
    (∀ T ∈ condSpace 𝒮 S nf, f T = f S) ∧
    (∀ T ∈ condSpace 𝒮 S nf, upperAdd (portfolioVal V0 H0 j (min nf n0) T : EReal)
        (nonnegSeries (fun m ↦ (portfolioVal (V m) (H m) j nf T : EReal))) =
      upperAdd (portfolioVal V0 H0 j (min nf n0) S : EReal)
        (nonnegSeries (fun m ↦ (portfolioVal (V m) (H m) j nf S : EReal)))) :=
  ⟨finite_maturity_superhedging hf hj hS hL hcp0 hnp hcov, fun T hT ↦ hf S hS T hT, fun T hT ↦ by
    rw [portfolioVal_congr_on_condSpace hcp0 V0 (condSpace_mono hj hT) (self_mem_condSpace hS j)
      (fun k hk ↦ hT.2 k (hk.trans (min_le_left nf n0)))]
    congr 2; ext m; exact congrArg Real.toEReal <|
      portfolioVal_congr_on_condSpace (hnp m).1 (V m) (condSpace_mono hj hT)
        (self_mem_condSpace hS j) hT.2⟩
/-- Portfolio coordinate convergence in `ℝ` at up-down nodes and termwise aggregation. -/
theorem lemma_aggregation {𝒮 : TrajectorySpace} {S T : ℕ → ℝ} {j k : ℕ}
    {V : ℕ → ℝ} {H : ℕ → ℕ → (ℕ → ℝ) → ℝ}
    (hnp : ∀ m, IsNonnegCondPortfolio 𝒮 S j (V m) (H m)) (hV : Summable V)
    (hjk : j ≤ k) (hT : T ∈ condSpace 𝒮 S j)
    (hpath : ∀ p, j ≤ p → p < k → IsUpDownNode 𝒮 T p ∨ delta T p = 0) :
    (IsUpDownNode 𝒮 T k → Summable (fun m ↦ H m k T)) ∧ (∑' m, portfolioVal (V m) (H m) j k T) =
      portfolioVal (∑' m, V m) (fun i U ↦ ∑' m, H m i U) j k T :=
  ⟨fun hud ↦ summable_portfolio_coord hnp hV hjk hT hud hpath,
    tsum_portfolioVal_eq hnp hV hjk hT hpath⟩

/-! ### Partitions, arbitrage nodes, and null sets -/

/-- At every type II arbitrage node `(S, j)`, `σ̄_j f(S) = ⊥` for all `f`. -/
theorem lemma_price_minus_infinity {𝒮 : TrajectorySpace} {S : ℕ → ℝ} {j : ℕ}
    (hII : IsTypeIIArbitrageNode 𝒮 S j) (f : (ℕ → ℝ) → EReal) : overlineSigma 𝒮 j f S = ⊥ :=
  overlineSigma_eq_bot_of_typeII hII f
/-- Index set `Λ_j` of distinct time-`j` conditional spaces partitioning `𝒮`. -/
def partitionIndexSet (𝒮 : TrajectorySpace) (j : ℕ) : Set (Set (ℕ → ℝ)) :=
  {C | ∃ S ∈ 𝒮, C = condSpace 𝒮 S j}
lemma partitionIndexSet_def (𝒮 : TrajectorySpace) (j : ℕ) :
    partitionIndexSet 𝒮 j = {C | ∃ S ∈ 𝒮, C = condSpace 𝒮 S j} := by rw [partitionIndexSet]
/-- Representative `S^λ ∈ 𝒮` for each `λ ∈ Λ_j`, chosen with `Δ_j S^λ ≠ 0` whenever possible. -/
noncomputable def partitionRep (𝒮 : TrajectorySpace) (j : ℕ)
    (lam : partitionIndexSet 𝒮 j) : ℕ → ℝ := by
  classical exact if h : ∃ T ∈ lam.1, delta T j ≠ 0 then h.choose else lam.2.choose
lemma partitionRep_mem (𝒮 : TrajectorySpace) (j : ℕ) (lam : partitionIndexSet 𝒮 j) :
    partitionRep 𝒮 j lam ∈ 𝒮 := by
  classical rw [partitionRep]; split_ifs with h
  · rcases lam.2 with ⟨S, _, hC⟩; exact (hC ▸ h.choose_spec.1 : h.choose ∈ condSpace 𝒮 S j).1
  · exact lam.2.choose_spec.1
lemma condSpace_partitionRep (𝒮 : TrajectorySpace) (j : ℕ) (lam : partitionIndexSet 𝒮 j) :
    condSpace 𝒮 (partitionRep 𝒮 j lam) j = lam.1 := by
  classical rw [partitionRep]; split_ifs with h
  · rcases lam.2 with ⟨S, _, hC⟩
    rw [condSpace_eq_of_mem (hC ▸ h.choose_spec.1 : h.choose ∈ condSpace 𝒮 S j), ← hC]
  · exact lam.2.choose_spec.2.symm
/-- Disjointness, covering, and nonzero arbitrage-step properties of `{S^λ : λ ∈ Λ_j}`. -/
theorem partitionRep_properties (𝒮 : TrajectorySpace) (j : ℕ) :
    (∀ lam₁ lam₂ : partitionIndexSet 𝒮 j, lam₁ ≠ lam₂ →
      partitionRep 𝒮 j lam₂ ∉ condSpace 𝒮 (partitionRep 𝒮 j lam₁) j) ∧
    (𝒮.carrier = ⋃ lam : partitionIndexSet 𝒮 j, condSpace 𝒮 (partitionRep 𝒮 j lam) j) ∧
    (∀ lam : partitionIndexSet 𝒮 j,
      IsArbitrageNode 𝒮 (partitionRep 𝒮 j lam) j → 0 < |delta (partitionRep 𝒮 j lam) j|) :=
  ⟨fun _ _ hne hmem ↦ hne (Subtype.ext <| by
      have hEq := condSpace_eq_of_mem hmem
      rwa [condSpace_partitionRep, condSpace_partitionRep, eq_comm] at hEq),
    Set.ext fun T ↦ by simp only [mem_carrier_iff, Set.mem_iUnion]; exact
      ⟨fun hT ↦ ⟨⟨condSpace 𝒮 T j, T, hT, rfl⟩,
        by rw [condSpace_partitionRep]; exact self_mem_condSpace hT j⟩, fun ⟨_, hT⟩ ↦ hT.1⟩,
    fun lam harb ↦ by
      have hex : ∃ T ∈ lam.1, delta T j ≠ 0 := by
        rcases (isArbitrageNode_iff.mp harb).2 with ⟨_, T, hT, hpos⟩ | ⟨_, T, hT, hneg⟩
        · exact ⟨T, condSpace_partitionRep 𝒮 j lam ▸ hT, hpos.ne'⟩
        · exact ⟨T, condSpace_partitionRep 𝒮 j lam ▸ hT, hneg.ne⟩
      classical rw [show partitionRep 𝒮 j lam = hex.choose by simp [partitionRep, hex]]
      exact abs_pos.mpr hex.choose_spec.2⟩
/-- Union `𝒮^Γ = ⋃_{λ ∈ Γ} 𝒮_{(S^λ, j)}` selected by `Γ ⊆ Λ_j`. -/
noncomputable def partitionSubspace (𝒮 : TrajectorySpace) (j : ℕ)
    (Γ : Set (partitionIndexSet 𝒮 j)) : Set (ℕ → ℝ) :=
  ⋃ lam ∈ Γ, condSpace 𝒮 (partitionRep 𝒮 j lam) j
lemma partitionSubspace_def (𝒮 : TrajectorySpace) (j : ℕ) (Γ : Set (partitionIndexSet 𝒮 j)) :
    partitionSubspace 𝒮 j Γ = ⋃ lam ∈ Γ, condSpace 𝒮 (partitionRep 𝒮 j lam) j := by
  rw [partitionSubspace]
/-- Indicator portfolio `H^Γ` vanishing for `i ≠ j` and equal to `1_{𝒮^Γ}` at step `j`. -/
noncomputable def partitionPortfolio (𝒮 : TrajectorySpace) (j : ℕ)
    (Γ : Set (partitionIndexSet 𝒮 j)) (i : ℕ) (S : ℕ → ℝ) : ℝ := by
  classical exact if i = j ∧ S ∈ partitionSubspace 𝒮 j Γ then 1 else 0
lemma partitionPortfolio_def (𝒮 : TrajectorySpace) (j : ℕ)
    (Γ : Set (partitionIndexSet 𝒮 j)) (i : ℕ) (S : ℕ → ℝ) :
    partitionPortfolio 𝒮 j Γ i S =
      by classical exact if i = j ∧ S ∈ partitionSubspace 𝒮 j Γ then 1 else 0 := by
  rw [partitionPortfolio]
/-- The partition indicator portfolio `H^Γ` is non-anticipative on `𝒮`. -/
theorem isNonAnticipativeSeq_partitionPortfolio (𝒮 : TrajectorySpace) (j : ℕ)
    (Γ : Set (partitionIndexSet 𝒮 j)) : IsNonAnticipativeSeq 𝒮 (partitionPortfolio 𝒮 j Γ) := by
  intro i S hS T hT; classical simp only [partitionPortfolio_def]
  by_cases hij : i = j
  · subst hij
    have hiff : T ∈ partitionSubspace 𝒮 i Γ ↔ S ∈ partitionSubspace 𝒮 i Γ := by
      simp only [partitionSubspace_def, Set.mem_iUnion, mem_condSpace_iff]
      exact exists_congr fun _ ↦ exists_congr fun _ ↦
        ⟨fun ⟨_, hTU⟩ ↦ ⟨hS, fun k hk ↦ (hT.2 k hk).symm.trans (hTU k hk)⟩,
          fun ⟨_, hSU⟩ ↦ ⟨hT.1, fun k hk ↦ (hT.2 k hk).trans (hSU k hk)⟩⟩
    by_cases hmem : S ∈ partitionSubspace 𝒮 i Γ <;> simp [hmem, hiff]
  · simp [hij]
/-- Conditional nullity of `arbStepSet 𝒮 j` and `arbTailSet 𝒮 j` at any `(S, k)` (`k ≤ j`). -/
theorem lemma_nullity_of_Nj (𝒮 : TrajectorySpace) (S : ℕ → ℝ) {k j : ℕ} (hkj : k ≤ j) :
    IsCondNullSet 𝒮 S k (arbStepSet 𝒮 j) ∧ IsCondNullSet 𝒮 S k (arbTailSet 𝒮 j) :=
  ⟨isCondNullSet_arbStepSet 𝒮 S hkj, isCondNullSet_arbTailSet 𝒮 S hkj⟩

/-! ### Basic properties of the superhedging functional `overlineSigma` -/

/-- Constancy bound `σ̄_j f(S) ≤ f(S) ≤ σ̲_j f(S)` and `σ̄_j 0(S) ≤ 0`. -/
theorem prop_required_properties_a {𝒮 : TrajectorySpace} {j : ℕ} {S : ℕ → ℝ}
    {f : (ℕ → ℝ) → EReal} (hconst : ∀ T ∈ condSpace 𝒮 S j, f T = f S) :
    overlineSigma 𝒮 j f S ≤ f S ∧ f S ≤ underlineSigma 𝒮 j f S ∧
      overlineSigma 𝒮 j (fun _ ↦ 0) S ≤ 0 :=
  ⟨overlineSigma_le_of_const_on_condSpace hconst,
    le_underlineSigma_of_const_on_condSpace hconst, overlineSigma_zero_le 𝒮 j S⟩
/-- Conditional almost-everywhere monotonicity of `overlineSigma`. -/
theorem prop_required_properties_b {𝒮 : TrajectorySpace} {j : ℕ} {f g : (ℕ → ℝ) → EReal}
    {S : ℕ → ℝ} (h : HoldsCondAE 𝒮 S j (fun T ↦ f T ≤ g T)) :
    overlineSigma 𝒮 j f S ≤ overlineSigma 𝒮 j g S := overlineSigma_mono_of_condAE_le h
/-- Subadditivity of `overlineSigma` with respect to upper addition. -/
theorem prop_required_properties_c (𝒮 : TrajectorySpace) (j : ℕ) (f g : (ℕ → ℝ) → EReal)
    (S : ℕ → ℝ) : overlineSigma 𝒮 j (fun T ↦ upperAdd (f T) (g T)) S ≤
      upperAdd (overlineSigma 𝒮 j f S) (overlineSigma 𝒮 j g S) :=
  overlineSigma_upperAdd_le 𝒮 j f g S
/-- Pulling out a finite nonnegative `g` constant on `condSpace 𝒮 S j` (equality if `0 < g S`). -/
theorem prop_required_properties_d {𝒮 : TrajectorySpace} {j : ℕ} {S : ℕ → ℝ}
    {f g : (ℕ → ℝ) → EReal} (hg_const : ∀ T ∈ condSpace 𝒮 S j, g T = g S)
    (hg_nonneg : 0 ≤ g S) (hg_top : g S ≠ ⊤) :
    overlineSigma 𝒮 j (fun T ↦ g T * f T) S ≤ g S * overlineSigma 𝒮 j f S ∧
    (0 < g S → overlineSigma 𝒮 j (fun T ↦ g T * f T) S = g S * overlineSigma 𝒮 j f S) := by
  refine ⟨overlineSigma_mul_const_le hg_const hg_nonneg hg_top, fun hpos ↦ ?_⟩
  induction hval : g S with
  | bot => exact absurd hg_nonneg (not_le_of_gt (hval ▸ EReal.bot_lt_zero))
  | top => exact absurd hval hg_top
  | coe c =>
    rw [le_antisymm (overlineSigma_mono_on_condSpace fun T hT ↦ by rw [hg_const T hT, hval])
      (overlineSigma_mono_on_condSpace fun T hT ↦ by rw [hg_const T hT, hval])]
    exact overlineSigma_smul_of_pos 𝒮 j (EReal.coe_pos.mp (hval ▸ hpos)) f S
/-- Tower inequality for `overlineI0` and preservation of null functions under `overlineI`. -/
theorem prop_required_properties_e {𝒮 : TrajectorySpace} (k : ℕ) {f : (ℕ → ℝ) → EReal}
    (hf : ∀ T ∈ 𝒮, 0 ≤ f T) :
    0 ≤ overlineI0 𝒮 (overlineI 𝒮 k f) ∧ overlineI0 𝒮 (overlineI 𝒮 k f) ≤ overlineI0 𝒮 f ∧
    (IsNullFn 𝒮 f → IsNullFn 𝒮 (overlineI 𝒮 k f)) :=
  ⟨overlineI_nonneg 𝒮 0 _ _, overlineI0_overlineI_le 𝒮 k f,
    fun hnull ↦ isNullFn_overlineI_of_isNullFn hf hnull k⟩
/-- Global almost-everywhere monotonicity of `overlineSigma`. -/
theorem cor_leq_ae {𝒮 : TrajectorySpace} (j : ℕ) {f g : (ℕ → ℝ) → EReal}
    (h : HoldsAE 𝒮 (fun S ↦ f S ≤ g S)) :
    HoldsAE 𝒮 (fun S ↦ overlineSigma 𝒮 j f S ≤ overlineSigma 𝒮 j g S) :=
  overlineSigma_mono_of_ae_le j h
/-- Four-way equivalence characterizing `PropertyL 𝒮 S j`. -/
theorem prop_properties_L (𝒮 : TrajectorySpace) (S : ℕ → ℝ) (j : ℕ) :
    List.TFAE [overlineSigma 𝒮 j (fun _ ↦ 0) S = 0,
      ∀ f : (ℕ → ℝ) → EReal, underlineSigma 𝒮 j f S ≤ overlineSigma 𝒮 j f S, PropertyL 𝒮 S j,
      ∀ (V : ℝ) (H : ℕ → (ℕ → ℝ) → ℝ) (nf : ℕ), IsCondPortfolio 𝒮 S j H →
        underlineSigma 𝒮 j (fun T ↦ (portfolioVal V H j nf T : EReal)) S = (V : EReal) ∧
        overlineSigma 𝒮 j (fun T ↦ (portfolioVal V H j nf T : EReal)) S = (V : EReal)] :=
  propertyL_tfae 𝒮 S j
/-- Evaluation and absorption of earlier conditional integrals (`j ≤ k`) under `PropertyL 𝒮 S k`. -/
theorem lemma_integ_property {𝒮 : TrajectorySpace} {S : ℕ → ℝ} {j k : ℕ} (hjk : j ≤ k)
    (f : (ℕ → ℝ) → EReal) :
    ((∀ T ∈ condSpace 𝒮 S j, f T = f S) →
      overlineSigma 𝒮 k f S ≤ f S ∧ f S ≤ underlineSigma 𝒮 k f S) ∧
    (PropertyL 𝒮 S k →
      ((∀ T ∈ condSpace 𝒮 S j, f T = f S) →
        underlineSigma 𝒮 k f S = f S ∧ overlineSigma 𝒮 k f S = f S) ∧
      overlineSigma 𝒮 k (overlineSigma 𝒮 j f) S = overlineSigma 𝒮 j f S ∧
      underlineSigma 𝒮 k (overlineSigma 𝒮 j f) S = overlineSigma 𝒮 j f S ∧
      overlineSigma 𝒮 k (underlineSigma 𝒮 j f) S = underlineSigma 𝒮 j f S ∧
      underlineSigma 𝒮 k (underlineSigma 𝒮 j f) S = underlineSigma 𝒮 j f S) :=
  ⟨fun h ↦ overlineSigma_le_and_le_underlineSigma_of_const hjk h, fun hLk ↦
    ⟨fun h ↦ overlineSigma_eq_and_underlineSigma_eq_of_const_of_propertyL hjk hLk h,
      overlineSigma_overlineSigma_of_le_of_propertyL hjk hLk f⟩⟩
/-- Linearity and finiteness of `overlineSigma` and `underlineSigma` at `(S, j)` under
`PropertyL 𝒮 S j` and `σ̄_j f(S) - σ̲_j f(S) = 0 = σ̄_j g(S) - σ̲_j g(S)`. -/
theorem cor_linearity_of_sigma {𝒮 : TrajectorySpace} {S : ℕ → ℝ} {j : ℕ}
    (hL : PropertyL 𝒮 S j) {f g : (ℕ → ℝ) → EReal}
    (hf : upperSub (overlineSigma 𝒮 j f S) (underlineSigma 𝒮 j f S) = 0)
    (hg : upperSub (overlineSigma 𝒮 j g S) (underlineSigma 𝒮 j g S) = 0) :
    overlineSigma 𝒮 j f S ≠ ⊤ ∧ overlineSigma 𝒮 j f S ≠ ⊥ ∧
    overlineSigma 𝒮 j g S ≠ ⊤ ∧ overlineSigma 𝒮 j g S ≠ ⊥ ∧
    (overlineSigma 𝒮 j (fun T ↦ upperAdd (f T) (g T)) S =
        upperAdd (overlineSigma 𝒮 j f S) (overlineSigma 𝒮 j g S) ∧
      upperAdd (overlineSigma 𝒮 j f S) (overlineSigma 𝒮 j g S) =
        upperAdd (underlineSigma 𝒮 j f S) (underlineSigma 𝒮 j g S) ∧
      underlineSigma 𝒮 j (fun T ↦ upperAdd (f T) (g T)) S =
        upperAdd (underlineSigma 𝒮 j f S) (underlineSigma 𝒮 j g S)) ∧
    ∀ c : ℝ,
      overlineSigma 𝒮 j (fun T ↦ (c : EReal) * f T) S = (c : EReal) * overlineSigma 𝒮 j f S ∧
      (c : EReal) * overlineSigma 𝒮 j f S = (c : EReal) * underlineSigma 𝒮 j f S ∧
      underlineSigma 𝒮 j (fun T ↦ (c : EReal) * f T) S =
        (c : EReal) * underlineSigma 𝒮 j f S := by
  obtain ⟨hft, hfb, hgt, hgb, hadd_o, hadd_u⟩ :=
    overlineSigma_upperAdd_eq_of_integrable_at hL hf hg
  have hfeq := (upperSub_eq_zero_iff.mp hf).1; have hgeq := (upperSub_eq_zero_iff.mp hg).1
  refine ⟨hft, hfb, hgt, hgb, ⟨hadd_o, by rw [hfeq, hgeq], le_antisymm
    ((underlineSigma_le_overlineSigma_of_propertyL hL _).trans (by rw [hadd_o, hfeq, hgeq])) <|
      hadd_u ▸ underlineSigma_mono_of_condAE_le
        (holdsCondAE_of_forall fun _ _ ↦ add_le_upperAdd _ _)⟩,
    fun c ↦ let ⟨ho, hu⟩ := overlineSigma_smul_eq_of_integrable_at hL hf c; ⟨ho, by rw [hfeq], hu⟩⟩

/-! ### Finite martingale-measure toolkit and sharpness counterexamples -/

private lemma portfolioVal_eq_of_flat_tail {T : ℕ → ℝ} {j N n : ℕ} (hjN : j ≤ N) (hNn : N ≤ n)
    (hflat : ∀ i ≥ N, delta T i = 0) (V : ℝ) (H : ℕ → (ℕ → ℝ) → ℝ) :
    portfolioVal V H j n T = portfolioVal V H j N T := by
  rw [portfolioVal_split V H hjN hNn T, portfolioVal_def,
    Finset.sum_eq_zero fun i hi ↦ by rw [hflat i (Finset.mem_Ico.mp hi).1, mul_zero], add_zero]
private lemma liminfPortfolio_eq_of_flat_tail {T : ℕ → ℝ} {j N : ℕ} (hjN : j ≤ N)
    (hflat : ∀ i ≥ N, delta T i = 0) (V : ℝ) (H : ℕ → (ℕ → ℝ) → ℝ) :
    liminfPortfolio V H j T = (portfolioVal V H j N T : EReal) := by
  have hev : (fun n ↦ (portfolioVal V H j n T : EReal)) =ᶠ[atTop]
      fun _ ↦ (portfolioVal V H j N T : EReal) := eventually_atTop.mpr ⟨N, fun n hn ↦ by
    dsimp only; rw [portfolioVal_eq_of_flat_tail hjN hn hflat]⟩
  rw [liminfPortfolio_def, liminf_congr hev, liminf_const]
private def IsFiniteMM (𝒮 : TrajectorySpace) (S : ℕ → ℝ) (j N : ℕ) {k : ℕ}
    (w : Fin k → ℝ) (pts : Fin k → (ℕ → ℝ)) : Prop :=
  j ≤ N ∧ (∀ r, 0 < w r) ∧ (∀ r, pts r ∈ condSpace 𝒮 S j) ∧
  (∀ r, ∀ i ≥ N, delta (pts r) i = 0) ∧ ∀ (V : ℝ) (H : ℕ → (ℕ → ℝ) → ℝ),
    IsCondPortfolio 𝒮 S j H → ∀ n, ∑ r, w r * portfolioVal V H j n (pts r) = V
private lemma IsFiniteMM.summable_at {𝒮 S j N k w pts} (hM : IsFiniteMM 𝒮 S j N (k := k) w pts)
    {V : ℕ → ℝ} {H : ℕ → ℕ → (ℕ → ℝ) → ℝ}
    (hnp : ∀ m, IsNonnegCondPortfolio 𝒮 S j (V m) (H m)) (hV : Summable V) (r : Fin k) :
    Summable (fun m ↦ portfolioVal (V m) (H m) j N (pts r)) := by
  rcases hM with ⟨hjN, hw, hpts, _, havg⟩
  refine Summable.of_nonneg_of_le (fun m ↦ (hnp m).2.2 N hjN (pts r) (hpts r))
    (fun m ↦ ?_) (hV.mul_left (w r)⁻¹)
  have hle : w r * portfolioVal (V m) (H m) j N (pts r) ≤ V m :=
    (Finset.single_le_sum (f := fun s ↦ w s * portfolioVal (V m) (H m) j N (pts s))
      (fun s _ ↦ mul_nonneg (hw s).le ((hnp m).2.2 N hjN (pts s) (hpts s)))
      (Finset.mem_univ r)).trans_eq (havg (V m) (H m) (hnp m).1 N)
  calc portfolioVal (V m) (H m) j N (pts r) =
        (w r)⁻¹ * (w r * portfolioVal (V m) (H m) j N (pts r)) := by field_simp [(hw r).ne']
    _ ≤ (w r)⁻¹ * V m := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr (hw r).le)
private lemma IsFiniteMM.sum_le_overlineSigma {𝒮 S j N k w pts}
    (hM : IsFiniteMM 𝒮 S j N (k := k) w pts) {f : (ℕ → ℝ) → EReal} {g : Fin k → ℝ}
    (hg : ∀ r, (g r : EReal) ≤ f (pts r)) :
    ((∑ r, w r * g r : ℝ) : EReal) ≤ overlineSigma 𝒮 j f S := by
  rw [overlineSigma_def]; refine le_sInf fun c ⟨V0, H0, n0, V, H, hcp0, hnp, hcov, hc⟩ ↦ ?_
  subst hc; by_cases hV : Summable V
  · have hs := hM.summable_at hnp hV; rcases hM with ⟨hjN, hw, hpts, hflat, havg⟩
    have hpt : ∀ r, g r ≤ portfolioVal V0 H0 j n0 (pts r) +
        ∑' m, portfolioVal (V m) (H m) j N (pts r) := fun r ↦ by
      have h := (hg r).trans (hcov (pts r) (hpts r))
      simp_rw [liminfPortfolio_eq_of_flat_tail hjN (hflat r)] at h
      rwa [nonnegSeries_coe_eq_tsum (fun m ↦ (hnp m).2.2 N hjN (pts r) (hpts r)) (hs r),
        upperAdd_coe, EReal.coe_le_coe_iff] at h
    rw [nonnegSeries_coe_eq_tsum (fun m ↦ (hnp m).2.1) hV, upperAdd_coe, EReal.coe_le_coe_iff]
    calc ∑ r, w r * g r ≤ ∑ r, w r * (portfolioVal V0 H0 j n0 (pts r) +
            ∑' m, portfolioVal (V m) (H m) j N (pts r)) :=
          Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hpt r) (hw r).le
      _ = (∑ r, w r * portfolioVal V0 H0 j n0 (pts r)) +
          ∑ r, ∑' m, w r * portfolioVal (V m) (H m) j N (pts r) := by
        simp_rw [mul_add, Finset.sum_add_distrib, tsum_mul_left]
      _ = V0 + ∑' m, ∑ r, w r * portfolioVal (V m) (H m) j N (pts r) := by
        rw [havg V0 H0 hcp0 n0, Summable.tsum_finsetSum fun r _ ↦ (hs r).mul_left (w r)]
      _ = V0 + ∑' m, V m := by simp_rw [havg _ _ (hnp _).1 N]
  · rw [nonnegSeries_coe_eq_top_of_not_summable (fun m ↦ (hnp m).2.1) hV, upperAdd_top]
    exact le_top
private lemma IsFiniteMM.propertyL {𝒮 S j N k w pts} (hM : IsFiniteMM 𝒮 S j N (k := k) w pts) :
    PropertyL 𝒮 S j :=
  overlineSigma_zero_eq_zero_iff_propertyL.mp <| le_antisymm (overlineSigma_zero_le 𝒮 j S) <| by
    simpa using hM.sum_le_overlineSigma (f := fun _ ↦ 0) (g := fun _ ↦ 0) (fun _ ↦ le_rfl)
private lemma IsFiniteMM.overlineSigma_eq_top {𝒮 S j N k w pts}
    (hM : IsFiniteMM 𝒮 S j N (k := k) w pts) {f : (ℕ → ℝ) → EReal} {r : Fin k}
    (htop : f (pts r) = ⊤) : overlineSigma 𝒮 j f S = ⊤ := by
  rw [overlineSigma_def, top_unique (le_sInf _)]; rintro c ⟨V0, H0, n0, V, H, _, hnp, hcov, rfl⟩
  by_cases hV : Summable V
  · exfalso; have hs := hM.summable_at hnp hV r; have h := hcov (pts r) (hM.2.2.1 r)
    simp_rw [htop, liminfPortfolio_eq_of_flat_tail hM.1 (hM.2.2.2.1 r)] at h
    rw [nonnegSeries_coe_eq_tsum (fun m ↦ (hnp m).2.2 N hM.1 (pts r) (hM.2.2.1 r)) hs,
      upperAdd_coe] at h; exact not_le_of_gt (EReal.coe_lt_top _) h
  · rw [nonnegSeries_coe_eq_top_of_not_summable (fun m ↦ (hnp m).2.1) hV, upperAdd_top]
private lemma isFiniteMM_flat {𝒮 : TrajectorySpace} {S : ℕ → ℝ} {j : ℕ}
    (hS : S ∈ 𝒮) (hflat : ∀ i ≥ j, delta S i = 0) :
    IsFiniteMM 𝒮 S j j (k := 1) (fun _ ↦ 1) (fun _ ↦ S) :=
  ⟨le_rfl, fun _ ↦ zero_lt_one, fun _ ↦ self_mem_condSpace hS j, fun _ ↦ hflat, fun V H _ n ↦ by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul]
    rcases le_or_gt n j with hn | hn
    · exact portfolioVal_of_le V H hn S
    · rw [portfolioVal_eq_of_flat_tail le_rfl hn.le hflat, portfolioVal_self]⟩
private lemma isFiniteMM_two {𝒮 : TrajectorySpace} {S A B : ℕ → ℝ} {j : ℕ}
    (hA : A ∈ condSpace 𝒮 S j) (hB : B ∈ condSpace 𝒮 S j) (hdA : delta A j = 1)
    (hdB : delta B j = -1) (hflA : ∀ i ≥ j + 1, delta A i = 0) (hflB : ∀ i ≥ j + 1, delta B i = 0) :
    IsFiniteMM 𝒮 S j (j + 1) (![1 / 2, 1 / 2] : Fin 2 → ℝ) ![A, B] :=
  ⟨Nat.le_succ j, fun r ↦ by fin_cases r <;> norm_num,
    fun r ↦ by fin_cases r <;> first | exact hA | exact hB,
    fun r ↦ by fin_cases r <;> first | exact hflA | exact hflB, fun V H hH n ↦ by
      have hAB := hH j le_rfl B hB A hA fun k hk ↦ (hB.2 k hk).trans (hA.2 k hk).symm
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
      rcases le_or_gt n j with hn | hn
      · simp [portfolioVal_of_le V H hn]; ring
      · rw [portfolioVal_eq_of_flat_tail (Nat.le_succ j) hn hflA,
          portfolioVal_eq_of_flat_tail (Nat.le_succ j) hn hflB, portfolioVal_succ _ _ le_rfl,
          portfolioVal_succ _ _ le_rfl, portfolioVal_self, portfolioVal_self, hAB, hdA, hdB]; ring⟩
private lemma assumptionLAE_of_forall_propertyL {𝒮 : TrajectorySpace} (hL0 : PropertyL0 𝒮)
    (hall : ∀ S ∈ 𝒮, ∀ j, PropertyL 𝒮 S j) : AssumptionLAE 𝒮 := ⟨hL0, by
  rw [show badLSet 𝒮 = ∅ by ext S; simp only [badLSet_def, Set.mem_ofPred_eq,
    Set.mem_empty_iff_false, iff_false, not_and, not_exists, Classical.not_not]; exact hall S]
  exact isNullSet_empty 𝒮⟩

private def trajP : ℕ → ℝ := fun i ↦ if i = 0 then 0 else 1
private def trajM : ℕ → ℝ := fun i ↦ if i = 0 then 0 else -1
private def twoTrajSpace : TrajectorySpace := ⟨0, {trajP, trajM}, by rintro S (rfl | rfl) <;> rfl⟩

/-- Counterexample showing that finiteness `g S ≠ ⊤` cannot be omitted from the homogeneity bound
`σ̄_j(g f)(S) ≤ g(S) σ̄_j f(S)`: on a 2-trajectory binary model satisfying `AssumptionLAE`, taking
`f(S) = S_1` and `g ≡ ⊤` yields `σ̄_0(g f) = ⊤` while `g · σ̄_0 f = ⊤ · 0 = 0`. -/
theorem prop_required_properties_d_counterexample :
    ∃ (𝒮 : TrajectorySpace) (S : ℕ → ℝ) (j : ℕ) (f g : (ℕ → ℝ) → EReal),
      AssumptionLAE 𝒮 ∧ S ∈ 𝒮 ∧ (∀ T ∈ 𝒮, 0 ≤ g T) ∧ (∀ T ∈ condSpace 𝒮 S j, g T = g S) ∧
      ¬ (overlineSigma 𝒮 j (fun T ↦ g T * f T) S ≤ g S * overlineSigma 𝒮 j f S) := by
  have hP : trajP ∈ twoTrajSpace := Or.inl rfl
  have hfl : ∀ T ∈ twoTrajSpace, ∀ i ≥ 1, delta T i = 0 := fun T hT i hi ↦ by
    rcases hT with rfl | rfl <;>
      simp [delta_def, trajP, trajM, Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hi)]
  have hMM := isFiniteMM_two (self_mem_condSpace hP 0) (by rw [condSpace_zero hP]; exact Or.inr rfl)
    (by norm_num [delta_def, trajP]) (by norm_num [delta_def, trajM])
    (hfl trajP hP) (hfl trajM (Or.inr rfl))
  have hLAE := assumptionLAE_of_forall_propertyL ((propertyL_zero_iff hP).mp hMM.propertyL)
    fun S hS j ↦ by rcases Nat.eq_zero_or_pos j with rfl | hj
                    · exact (propertyL_zero_iff hS).mpr ((propertyL_zero_iff hP).mp hMM.propertyL)
                    · exact (isFiniteMM_flat hS fun i hi ↦ hfl S hS i (hj.trans_le hi)).propertyL
  let f : (ℕ → ℝ) → EReal := fun T ↦ (T 1 : EReal); let g : (ℕ → ℝ) → EReal := fun _ ↦ ⊤
  refine ⟨twoTrajSpace, trajP, 0, f, g, hLAE, hP, fun _ _ ↦ le_top, fun _ _ ↦ rfl, ?_⟩
  have hsig_f : overlineSigma twoTrajSpace 0 f trajP = 0 := by
    have hEq : ∀ T ∈ condSpace twoTrajSpace trajP 0,
        f T = (portfolioVal 0 (fun _ _ ↦ 1) 0 1 T : EReal) := fun T hT ↦ by
      have hT0 : T 0 = 0 := twoTrajSpace.eval_zero hT.1
      simp [f, portfolioVal_succ, hT0, delta_def]
    rw [le_antisymm (overlineSigma_mono_on_condSpace fun T hT ↦ (hEq T hT).le)
      (overlineSigma_mono_on_condSpace fun T hT ↦ (hEq T hT).symm.le)]
    simpa using overlineSigma_portfolioVal_eq_of_propertyL hMM.propertyL 0
      (isCondPortfolio_const twoTrajSpace trajP 0 (fun _ ↦ 1)) (nf := 1)
  have hsig_gf : overlineSigma twoTrajSpace 0 (fun T ↦ g T * f T) trajP = ⊤ :=
    hMM.overlineSigma_eq_top (r := 0) <| by
      change (⊤ : EReal) * ((1 : ℝ) : EReal) = ⊤; exact EReal.top_mul_coe_of_pos zero_lt_one
  rw [hsig_f, hsig_gf, mul_zero]; exact not_le_of_gt EReal.zero_lt_top

private def tPP : ℕ → ℝ | 0 => 0 | 1 => 1 | _ + 2 => 2
private def tPM : ℕ → ℝ | 0 => 0 | 1 => 1 | _ + 2 => 0
private def tMP : ℕ → ℝ | 0 => 0 | 1 => -1 | _ + 2 => 0
private def tM0 : ℕ → ℝ | 0 => 0 | 1 => -1 | _ + 2 => -1
private def tMM : ℕ → ℝ | 0 => 0 | 1 => -1 | _ + 2 => -2
private def fiveTrajSpace : TrajectorySpace :=
  ⟨0, {tPP, tPM, tMP, tM0, tMM}, by rintro S (rfl | rfl | rfl | rfl | rfl) <;> rfl⟩
private lemma mem_five {T : ℕ → ℝ} :
    T ∈ fiveTrajSpace ↔ T = tPP ∨ T = tPM ∨ T = tMP ∨ T = tM0 ∨ T = tMM := Iff.rfl
private lemma delta_five_of_two_le {T : ℕ → ℝ} (hT : T ∈ fiveTrajSpace) {i : ℕ} (hi : 2 ≤ i) :
    delta T i = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rcases hT with rfl | rfl | rfl | rfl | rfl <;> simp [delta_def, tPP, tPM, tMP, tM0, tMM]
private lemma isCondPortfolio_five_step2 (c0 cP cM : ℝ) :
    IsCondPortfolio fiveTrajSpace (fun _ ↦ fiveTrajSpace.s0) 0
      (fun i T ↦ if i = 0 then c0 else if i = 1 then (if T 1 = 1 then cP else cM) else 0) := by
  intro i _ _ _ _ _ h; rcases i with _ | _ | i <;> [rfl; (dsimp only; rw [h 1 le_rfl]); rfl]
private lemma five_portfolioVal (V : ℝ) {H : ℕ → (ℕ → ℝ) → ℝ}
    (hH : IsCondPortfolio fiveTrajSpace (fun _ ↦ fiveTrajSpace.s0) 0 H) (n : ℕ) :
    ∃ a b c : ℝ, ∀ T ∈ fiveTrajSpace,
      portfolioVal V H 0 n T = V + a * T 1 + (if T 1 = 1 then b else c) * delta T 1 := by
  have hm : ∀ T ∈ fiveTrajSpace, T ∈ condSpace fiveTrajSpace (fun _ ↦ fiveTrajSpace.s0) 0 :=
    fun T hT ↦ by rw [condSpace_zero_const]; exact hT
  have h0 : ∀ T ∈ fiveTrajSpace, H 0 T = H 0 tPP := fun T hT ↦
    hH 0 le_rfl T (hm T hT) tPP (hm tPP (Or.inl rfl)) fun k hk ↦ by
      have hk0 := Nat.eq_zero_of_le_zero hk; subst hk0; rw [fiveTrajSpace.eval_zero hT]; rfl
  rcases n with _ | _ | n
  · exact ⟨0, 0, 0, fun T _ ↦ by simp⟩
  · exact ⟨H 0 tPP, 0, 0, fun T hT ↦ by
      have hT0 : T 0 = 0 := fiveTrajSpace.eval_zero hT
      simp [portfolioVal_succ, h0 T hT, delta_def, hT0]⟩
  · refine ⟨H 0 tPP, H 1 tPP, H 1 tMP, fun T hT ↦ ?_⟩
    have hT0 : T 0 = 0 := fiveTrajSpace.eval_zero hT
    rw [portfolioVal_eq_of_flat_tail (Nat.zero_le 2) (by omega)
      (fun i hi ↦ delta_five_of_two_le hT hi), portfolioVal_succ _ _ (Nat.zero_le 1),
      portfolioVal_succ _ _ le_rfl, portfolioVal_self, h0 T hT, delta_def, hT0, sub_zero]
    have h1 : ∀ W ∈ fiveTrajSpace, T 1 = W 1 → H 1 T = H 1 W := fun W hW hEq ↦
      hH 1 (Nat.zero_le 1) T (hm T hT) W (hm W hW) fun k hk ↦ by
        interval_cases k <;>
          [exact (fiveTrajSpace.eval_zero hT).trans (fiveTrajSpace.eval_zero hW).symm; exact hEq]
    rcases hT with rfl | rfl | rfl | rfl | rfl
    · simp [tPP]
    · rw [h1 tPP (by simp [mem_five]) rfl]; simp [tPM]
    · norm_num [tMP]
    · rw [h1 tMP (by simp [mem_five]) rfl]; norm_num [tM0]
    · rw [h1 tMP (by simp [mem_five]) rfl]; norm_num [tMM]
private lemma mmFiveA : IsFiniteMM fiveTrajSpace (fun _ ↦ fiveTrajSpace.s0) 0 2
    (![1 / 4, 1 / 4, 1 / 2] : Fin 3 → ℝ) ![tPP, tPM, tM0] :=
  ⟨Nat.zero_le 2, fun r ↦ by fin_cases r <;> norm_num,
    fun r ↦ by rw [condSpace_zero_const]; fin_cases r <;> simp [mem_five],
    fun r _ hi ↦ delta_five_of_two_le (by fin_cases r <;> simp [mem_five]) hi, fun V H hH n ↦ by
      obtain ⟨a, b, c, h⟩ := five_portfolioVal V hH n
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [h tPP (by simp [mem_five]), h tPM (by simp [mem_five]), h tM0 (by simp [mem_five])]
      norm_num [delta_def, tPP, tPM, tM0]; ring⟩
private lemma mmFiveB : IsFiniteMM fiveTrajSpace (fun _ ↦ fiveTrajSpace.s0) 0 2
    (![1 / 4, 1 / 4, 1 / 4, 1 / 4] : Fin 4 → ℝ) ![tPP, tPM, tMP, tMM] :=
  ⟨Nat.zero_le 2, fun r ↦ by fin_cases r <;> norm_num,
    fun r ↦ by rw [condSpace_zero_const]; fin_cases r <;> simp [mem_five],
    fun r _ hi ↦ delta_five_of_two_le (by fin_cases r <;> simp [mem_five]) hi, fun V H hH n ↦ by
      obtain ⟨a, b, c, h⟩ := five_portfolioVal V hH n
      simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [h tPP (by simp [mem_five]), h tPM (by simp [mem_five]), h tMP (by simp [mem_five]),
        h tMM (by simp [mem_five])]; norm_num [delta_def, tPP, tPM, tMP, tMM]; ring⟩
private lemma overlineI0_eq_overlineSigma0_five {g : (ℕ → ℝ) → EReal}
    (hg : ∀ T ∈ fiveTrajSpace, 0 ≤ g T) :
    overlineI0 fiveTrajSpace g = overlineSigma0 fiveTrajSpace g := by
  refine le_antisymm ?_ (overlineSigma_le_overlineI fiveTrajSpace 0 g _)
  by_cases htop : ∃ T ∈ fiveTrajSpace, g T = ⊤
  · rcases htop with ⟨T, hT, hEq⟩; suffices overlineSigma0 fiveTrajSpace g = ⊤ by simp [this]
    rw [overlineSigma0_def]; rcases hT with rfl | rfl | rfl | rfl | rfl
    exacts [mmFiveA.overlineSigma_eq_top (r := 0) hEq, mmFiveA.overlineSigma_eq_top (r := 1) hEq,
      mmFiveB.overlineSigma_eq_top (r := 2) hEq, mmFiveA.overlineSigma_eq_top (r := 2) hEq,
      mmFiveB.overlineSigma_eq_top (r := 3) hEq]
  · push Not at htop; let y : (ℕ → ℝ) → ℝ := fun T ↦ (g T).toReal
    have hy : ∀ T ∈ fiveTrajSpace, g T = (y T : EReal) ∧ 0 ≤ y T := fun T hT ↦
      ⟨(EReal.coe_toReal (htop T hT) (ne_of_gt (EReal.bot_lt_zero.trans_le (hg T hT)))).symm,
        EReal.toReal_nonneg (hg T hT)⟩
    let a := (y tPP + y tPM) / 2; let b := max (y tM0) ((y tMP + y tMM) / 2); let U := (a + b) / 2
    let K : ℕ → (ℕ → ℝ) → ℝ := fun i T ↦ if i = 0 then (a - b) / 2
      else if i = 1 then (if T 1 = 1 then (y tPP - y tPM) / 2 else (y tMP - y tMM) / 2) else 0
    have hnn : ∀ T ∈ fiveTrajSpace, 0 ≤ y T := fun T hT ↦ (hy T hT).2
    have ha : 0 ≤ a := by
      dsimp only [a]; linarith [hnn tPP (by simp [mem_five]), hnn tPM (by simp [mem_five])]
    have hb : 0 ≤ b := le_trans (hnn tM0 (by simp [mem_five])) (le_max_left _ _)
    have hK2 : ∀ T ∈ fiveTrajSpace, y T ≤ portfolioVal U K 0 2 T := fun T hT ↦ by
      rcases hT with rfl | rfl | rfl | rfl | rfl <;>
        · rw [portfolioVal_succ _ _ (Nat.zero_le 1), portfolioVal_succ _ _ le_rfl,
            portfolioVal_self]; norm_num [K, delta_def, tPP, tPM, tMP, tM0, tMM]
          dsimp only [U, a, b]; linarith [le_max_left (y tM0) ((y tMP + y tMM) / 2),
            le_max_right (y tM0) ((y tMP + y tMM) / 2)]
    have hK_np : IsNonnegCondPortfolio fiveTrajSpace (fun _ ↦ fiveTrajSpace.s0) 0 U K := by
      refine ⟨isCondPortfolio_five_step2 _ _ _, by dsimp only [U]; linarith, fun n _ T hT ↦ ?_⟩
      rcases n with _ | _ | n
      · simpa only [portfolioVal_self] using (by dsimp only [U]; linarith : 0 ≤ U)
      · rcases hT.1 with rfl | rfl | rfl | rfl | rfl <;>
          · rw [portfolioVal_succ _ _ le_rfl, portfolioVal_self]
            norm_num [K, delta_def, tPP, tPM, tMP, tM0, tMM]; dsimp only [U]; linarith
      · rw [portfolioVal_eq_of_flat_tail (Nat.zero_le 2) (by omega)
          (fun i hi ↦ delta_five_of_two_le hT.1 hi)]; exact (hnn T hT.1).trans (hK2 T hT.1)
    let V' : ℕ → ℝ := fun m ↦ if m = 0 then U else 0
    let H' : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun m ↦ if m = 0 then K else fun _ _ ↦ 0
    have hI_le : overlineI0 fiveTrajSpace g ≤ (U : EReal) := by
      rw [overlineI0_def]
      refine (overlineI_le_of_cover (𝒮 := fiveTrajSpace) (j := 0) (f := g)
        (S := fun _ ↦ fiveTrajSpace.s0) (V := V') (H := H')
        (fun m ↦ by by_cases hm0 : m = 0 <;> simp [V', H', hm0, hK_np, isNonnegCondPortfolio_const])
        fun T hT ↦ (hy T hT.1).1.le.trans <| (EReal.coe_le_coe_iff.mpr (hK2 T hT.1)).trans <| by
          simpa [V', H', liminfPortfolio_eq_of_flat_tail (Nat.zero_le 2)
            (fun i hi ↦ delta_five_of_two_le hT.1 hi)] using
            le_nonnegSeries (fun m ↦ liminfPortfolio (V' m) (H' m) 0 T) 0).trans_eq ?_
      rw [show (fun m ↦ (V' m : EReal)) = fun m ↦ if m = 0 then (U : EReal) else 0 from
        funext fun m ↦ by split_ifs <;> simp [V', *],
        nonnegSeries_single 0 (EReal.coe_nonneg.mpr hK_np.2.1)]
    refine hI_le.trans ?_; rw [overlineSigma0_def]
    rcases le_total (y tM0) ((y tMP + y tMM) / 2) with hle | hle
    · rw [show U = ∑ r, (![1 / 4, 1 / 4, 1 / 4, 1 / 4] : Fin 4 → ℝ) r *
          (![y tPP, y tPM, y tMP, y tMM] r) by
        simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          U, a, b, max_eq_right hle]; ring]
      exact mmFiveB.sum_le_overlineSigma fun r ↦ by
        fin_cases r <;> exact (hy _ (by simp [mem_five])).1.symm.le
    · rw [show U = ∑ r, (![1 / 4, 1 / 4, 1 / 2] : Fin 3 → ℝ) r * (![y tPP, y tPM, y tM0] r) by
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          U, a, b, max_eq_left hle]; ring]
      exact mmFiveA.sum_le_overlineSigma fun r ↦ by
        fin_cases r <;> exact (hy _ (by simp [mem_five])).1.symm.le

private noncomputable def counterexF (S : ℕ → ℝ) : EReal :=
  if S 1 = 1 ∧ S 2 = 2 then ⊤ else if S 1 = -1 ∧ S 2 = -1 then 1 else 0

/-- Counterexample showing that finiteness (`σ̄_0 f - σ̲_0 f = 0`) cannot be dropped from the
global-integrability martingale criterion: on a 5-trajectory finite arbitrage-free tree satisfying
`AssumptionLAE` and `overlineI0 = overlineSigma0` on nonnegative functions, there exists `f` with
`underlineSigma0 f = overlineSigma0 f = ⊤` for which `(σ̄_j f)` is not a martingale. -/
theorem cor_martingale_b_counterexample :
    ∃ (𝒮 : TrajectorySpace) (f : (ℕ → ℝ) → EReal), AssumptionLAE 𝒮 ∧
      (∀ g : (ℕ → ℝ) → EReal, (∀ S ∈ 𝒮, 0 ≤ g S) → IsFiniteMaturity 𝒮 g →
        overlineI0 𝒮 g = overlineSigma0 𝒮 g) ∧
      IsIntegrable 𝒮 f ∧ underlineSigma0 𝒮 f = ⊤ ∧ overlineSigma0 𝒮 f = ⊤ ∧
      ¬ IsMartingale 𝒮 (fun j S ↦ overlineSigma 𝒮 j f S) := by
  have hM0 : tM0 ∈ fiveTrajSpace := by simp [mem_five]
  have hL0 : PropertyL0 fiveTrajSpace := mmFiveA.propertyL
  have h1m : ∀ U ∈ fiveTrajSpace, ∀ W ∈ fiveTrajSpace, U 1 = W 1 →
      U ∈ condSpace fiveTrajSpace W 1 := fun U hU W hW h1 ↦ ⟨hU, fun k hk ↦ by
    interval_cases k <;>
      [exact (fiveTrajSpace.eval_zero hU).trans (fiveTrajSpace.eval_zero hW).symm; exact h1]⟩
  have hPM1 := h1m tPM (by simp [mem_five]) tPP (by simp [mem_five]) rfl
  have hMP1 := h1m tMP (by simp [mem_five]) tM0 hM0 rfl
  have hMM1 := h1m tMM (by simp [mem_five]) tM0 hM0 rfl
  have hM1P := isFiniteMM_two (self_mem_condSpace (Or.inl rfl) 1) hPM1
    (by norm_num [delta_def, tPP]) (by norm_num [delta_def, tPM])
    (fun _ hi ↦ delta_five_of_two_le (Or.inl rfl) hi) (fun _ hi ↦ delta_five_of_two_le hPM1.1 hi)
  have hM1M := isFiniteMM_two hMP1 hMM1 (by norm_num [delta_def, tMP])
    (by norm_num [delta_def, tMM]) (fun _ hi ↦ delta_five_of_two_le hMP1.1 hi)
    (fun _ hi ↦ delta_five_of_two_le hMM1.1 hi)
  have hL_all : ∀ S ∈ fiveTrajSpace, ∀ j, PropertyL fiveTrajSpace S j := fun S hS j ↦ by
    rcases j with _ | _ | j
    · exact (propertyL_zero_iff hS).mpr hL0
    · rcases hS with rfl | rfl | rfl | rfl | rfl
      exacts [hM1P.propertyL, (propertyL_iff_of_mem_condSpace hPM1).mpr hM1P.propertyL,
        (propertyL_iff_of_mem_condSpace hMP1).mpr hM1M.propertyL, hM1M.propertyL,
        (propertyL_iff_of_mem_condSpace hMM1).mpr hM1M.propertyL]
    · exact (isFiniteMM_flat hS fun i hi ↦ delta_five_of_two_le hS (by omega)).propertyL
  have hover0 : overlineSigma0 fiveTrajSpace counterexF = ⊤ := by
    rw [overlineSigma0_def]; exact mmFiveA.overlineSigma_eq_top (r := 0) (by simp [counterexF, tPP])
  have hunder0 : underlineSigma0 fiveTrajSpace counterexF = ⊤ := by
    rw [underlineSigma0_def, underlineSigma_def]
    suffices hbot : overlineSigma fiveTrajSpace 0 (fun T ↦ -counterexF T)
        (fun _ ↦ fiveTrajSpace.s0) = ⊥ by rw [hbot]; rfl
    have hleK : ∀ K : ℝ, overlineSigma fiveTrajSpace 0 (fun T ↦ -counterexF T)
        (fun _ ↦ fiveTrajSpace.s0) ≤ (K : EReal) := fun K ↦ by
      refine overlineSigma_le_of_portfolioVal (f := fun T ↦ -counterexF T) (n0 := 2) (V0 := K)
        (isCondPortfolio_five_step2 K (2 * K) 0) fun T hT ↦ ?_
      rcases hT.1 with rfl | rfl | rfl | rfl | rfl
      · simp [counterexF, tPP]
      all_goals
        rw [portfolioVal_succ _ _ (Nat.zero_le 1), portfolioVal_succ _ _ le_rfl, portfolioVal_self]
        refine le_trans (b := ((0 : ℝ) : EReal)) (by norm_num [counterexF, tPM, tMP, tM0, tMM]) ?_
        rw [EReal.coe_le_coe_iff]; first | norm_num [delta_def, tPM, tMP, tM0, tMM]; done |
          (norm_num [delta_def, tPM, tMP, tM0, tMM]; linarith)
    induction hval : overlineSigma fiveTrajSpace 0 (fun T ↦ -counterexF T)
        (fun _ ↦ fiveTrajSpace.s0) with
    | bot => rfl
    | top => exact absurd (hval ▸ hleK 0) (not_le_of_gt (EReal.coe_lt_top 0))
    | coe r => have h := EReal.coe_le_coe_iff.mp (hval ▸ hleK (r - 1)); linarith
  refine ⟨fiveTrajSpace, counterexF, assumptionLAE_of_forall_propertyL hL0 hL_all,
    fun g hg _ ↦ overlineI0_eq_overlineSigma0_five hg,
    by rw [isIntegrable_def, hunder0, hover0], hunder0, hover0, fun hmart ↦ ?_⟩
  have hnot_null : ¬ IsNullSet fiveTrajSpace {tM0} := fun hnull ↦ by
    rw [isNullSet_def, norm0_def, condNorm_indicatorEReal, ← overlineI0_def] at hnull
    have hge : ((1 / 2 : ℝ) : EReal) ≤ overlineI0 fiveTrajSpace (indicatorEReal {tM0}) :=
      le_trans (le_of_eq <| congrArg Real.toEReal <| by norm_num [Fin.sum_univ_three])
        ((mmFiveA.sum_le_overlineSigma (g := ![0, 0, 1]) fun r ↦ by
          fin_cases r <;> simp [indicatorEReal_nonneg]).trans (overlineSigma_le_overlineI _ 0 _ _))
    exact not_le_of_gt (EReal.coe_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2)) (hnull ▸ hge)
  have heq_tM0 : underlineSigma fiveTrajSpace 1 (overlineSigma fiveTrajSpace 2 counterexF) tM0 =
      overlineSigma fiveTrajSpace 1 counterexF tM0 := by
    by_contra hne; refine hnot_null (isNullSet_subset ?_ (hmart.2 1))
    rintro T ⟨rfl, _⟩; exact ⟨hM0, fun h ↦ hne h.1⟩
  have hsig2 : ∀ T ∈ condSpace fiveTrajSpace tM0 1,
      overlineSigma fiveTrajSpace 2 counterexF T = counterexF T := fun T hT ↦
    (overlineSigma_eq_and_underlineSigma_eq_of_const_of_propertyL le_rfl (hL_all T hT.1 2)
      fun U hU ↦ congrArg counterexF <| by
        rcases hT.1 with rfl | rfl | rfl | rfl | rfl <;>
          rcases hU.1 with rfl | rfl | rfl | rfl | rfl
        all_goals first | rfl |
          (exfalso; have h1 := hU.2 1 (by omega); have h2 := hU.2 2 le_rfl
           revert h1 h2; norm_num [tPP, tPM, tMP, tM0, tMM])).2
  have hunder_eq : underlineSigma fiveTrajSpace 1 (overlineSigma fiveTrajSpace 2 counterexF) tM0 =
      underlineSigma fiveTrajSpace 1 counterexF tM0 := le_antisymm
    (underlineSigma_mono_of_condAE_le (holdsCondAE_of_forall fun T hT ↦ (hsig2 T hT).le))
    (underlineSigma_mono_of_condAE_le (holdsCondAE_of_forall fun T hT ↦ (hsig2 T hT).symm.le))
  have hover_ge1 : (1 : EReal) ≤ overlineSigma fiveTrajSpace 1 counterexF tM0 := by
    have hdM0 : ∀ i ≥ 1, delta tM0 i = 0 := fun i hi ↦ by
      rcases i with _ | _ | i <;>
        [omega; norm_num [delta_def, tM0]; exact delta_five_of_two_le hM0 (by omega)]
    simpa using (isFiniteMM_flat hM0 hdM0).sum_le_overlineSigma
      (f := counterexF) (g := fun _ ↦ 1) fun _ ↦ by norm_num [counterexF, tM0]
  have hunder_le0 : underlineSigma fiveTrajSpace 1 counterexF tM0 ≤ 0 := by
    rw [underlineSigma_def, ← neg_zero, EReal.neg_le_neg_iff]
    simpa using hM1M.sum_le_overlineSigma (f := fun T ↦ -counterexF T) (g := fun _ ↦ 0) fun r ↦ by
      fin_cases r <;> norm_num [counterexF, tMP, tMM]
  rw [hunder_eq] at heq_tM0
  exact not_le_of_gt (EReal.coe_pos.mpr zero_lt_one) (hover_ge1.trans (heq_tM0 ▸ hunder_le0))
end Papers.arxiv_2312_14445
