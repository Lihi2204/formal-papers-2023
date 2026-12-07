module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laszlo E. Szabo, Marton Gomori, Zalan
   Gyenis, "Questionable and Unquestionable in Quantum Mechanics", arXiv:2309.01928 (v3),
   https://arxiv.org/abs/2309.01928v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01928.OrthantDynamics
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Operator and Dimension Deviations (D1)–(D3) (`arXiv:2309.01928v3`)

This module formalizes the first three deviations from standard quantum folklore in Section 8 of
László E. Szabó, Márton Gömöri, and Zalán Gyenis, *Questionable and Unquestionable in Quantum
Mechanics* (`arXiv:2309.01928v3`):

1. **Shared test setups**: `incompatTwoMeasSetup` (two mutually incompatible two-outcome
   measurements), `coinChoice0`, `coinChoice1`, `biasedCoinSetup_choice_sum`.
2. **(D1)**: Not every self-adjoint operator on the representation Hilbert space corresponds to an
   operationally meaningful observable (`choiceSwapOp`, `choiceSwapOp_isSymmetric`,
   `inner_choiceBasisVec_observableOp_of_ne`, `exists_isSymmetric_ne_observableOp`).
3. **(D2)** (`\label{-no_commutation}`, eq. `\label{eq:functional}`): All outcome projections and
   observable operators commute regardless of joint measurability
   (`commute_subspaceProjOp_outcomeSubspace`, `commute_observableOp`,
   `exists_impossibleMeas_commute_observableOp`), while a contingent empirical functional relation
   $\alpha_{r_1} = f(\alpha_{r_2}, \alpha_{r_3})$ (`HasThreeMeasFunctionalRel`) induces neither
   $A_{r_1} = A_{r_2} + A_{r_3}$ nor any functional relation across the representation space
   (`funcRelSetup_functionalRel_ne_algebraicRelation`,
   `exists_functionalRel_ne_algebraicRelation`).
4. **(D3)**: The canonical representation Hilbert space $\mathbb{R}^{\mathrm{ChoiceIdx}(S)}$ is
   finite-dimensional of dimension $\prod_r m_r$ (`finrank_choiceSpace`), giving a lower bound on
   Hilbert-space dimension (`prod_numOutcomes_le_finrank_of_nontrivial_meets`).

## Formalization Notes

None for **(D1)**–**(D3)** on `biasedCoinSetup`, `funcRelSetup`, and `incompatTwoMeasSetup`; see
`README.md#formalization-notes` for Theorem 9's scope when $\mathfrak{P} \ne \emptyset$ (relevant to
the remark on
Cirel'son inequalities at the end of **(D2)**).
-/

@[expose] public section

namespace Papers.arxiv_2309_01928

open scoped RealInnerProductSpace

/-! ### Shared Finite Setups and Choice-Basis Helpers -/

/-- A two-measurement, two-outcome operational setup in which the two measurements cannot be
performed simultaneously ($\mathfrak{I} = \{\{0, 1\}\}$, so $\mathfrak{P} = \emptyset$). -/
@[reducible]
def incompatTwoMeasSetup : OperationalSetup where
  numMeas := 2
  numOutcomes := fun _ ↦ 2
  numOutcomes_pos := fun _ ↦ by decide
  impossibleMeas := {{0, 1}}
  impossibleMeas_card := by simp
  impossibleMeas_upward := by
    intro P hP Q hPQ
    rw [Finset.mem_singleton] at hP
    subst hP
    rw [Finset.mem_singleton]
    refine Finset.Subset.antisymm (fun x _ ↦ ?_) hPQ
    fin_cases x <;> simp

lemma incompatTwoMeasSetup_impossibleMeas :
    incompatTwoMeasSetup.impossibleMeas = {{0, 1}} := rfl

lemma incompatTwoMeasSetup_possibleMeas_eq_empty :
    incompatTwoMeasSetup.possibleMeas = ∅ := by
  ext P
  simp only [Finset.notMem_empty, iff_false]
  intro hP
  rw [OperationalSetup.mem_possibleMeas] at hP
  have hle : P.card ≤ 2 := by simpa using Finset.card_le_univ P
  have huniv : P = Finset.univ := Finset.eq_univ_of_card P (by simp; omega)
  have h01 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  subst huniv
  exact hP.2 (by rw [h01]; exact Finset.mem_singleton_self _)

/-- Deterministic coin choice selecting Heads ($0$). -/
def coinChoice0 : biasedCoinSetup.ChoiceIdx := fun _ ↦ 0

@[simp, grind =]
lemma coinChoice0_apply (r : Fin biasedCoinSetup.numMeas) : coinChoice0 r = 0 := rfl

/-- Deterministic coin choice selecting Tails ($1$). -/
def coinChoice1 : biasedCoinSetup.ChoiceIdx := fun _ ↦ 1

@[simp, grind =]
lemma coinChoice1_apply (r : Fin biasedCoinSetup.numMeas) : coinChoice1 r = 1 := rfl

lemma coinChoice0_ne_coinChoice1 : coinChoice0 ≠ coinChoice1 := by
  intro h
  have : (0 : Fin 2) = 1 := congr_fun h 0
  revert this; decide

lemma biasedCoinSetup_choice_sum (f : biasedCoinSetup.ChoiceIdx → ℝ) :
    ∑ c : biasedCoinSetup.ChoiceIdx, f c = f coinChoice0 + f coinChoice1 := by
  have huniv :
      (Finset.univ : Finset biasedCoinSetup.ChoiceIdx) = {coinChoice0, coinChoice1} := by
    ext c
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have h01 : c 0 = 0 ∨ c 0 = 1 := by
      match hc : c 0 with
      | ⟨0, _⟩ => left; rfl
      | ⟨1, _⟩ => right; rfl
    rcases h01 with h0 | h1
    · left; funext r; fin_cases r; exact h0
    · right; funext r; fin_cases r; exact h1
  rw [huniv, Finset.sum_pair coinChoice0_ne_coinChoice1]

/-! ### Deviation (D1): Self-Adjoint Operators Without Operational Meaning -/

/-- Involution exchanging the two deterministic choices of `biasedCoinSetup`. -/
def coinChoiceSwap (c : biasedCoinSetup.ChoiceIdx) : biasedCoinSetup.ChoiceIdx :=
  fun _ ↦ if c 0 = 0 then 1 else 0

lemma coinChoiceSwap_coinChoice0 : coinChoiceSwap coinChoice0 = coinChoice1 := by
  funext r; fin_cases r; simp [coinChoiceSwap, coinChoice0, coinChoice1]

lemma coinChoiceSwap_coinChoice1 : coinChoiceSwap coinChoice1 = coinChoice0 := by
  funext r; fin_cases r; simp [coinChoiceSwap, coinChoice0, coinChoice1]

/-- The self-adjoint coordinate-swap operator on $\mathbb{R}^{\mathrm{ChoiceIdx}(\mathrm{coin})}$
exchanging the two deterministic coin-choice basis vectors. -/
noncomputable def choiceSwapOp :
    EuclideanSpace ℝ biasedCoinSetup.ChoiceIdx →ₗ[ℝ]
      EuclideanSpace ℝ biasedCoinSetup.ChoiceIdx where
  toFun ψ := WithLp.toLp 2 (fun c ↦ ψ (coinChoiceSwap c))
  map_add' _ _ := by ext _; rfl
  map_smul' _ _ := by ext _; rfl

@[simp, grind =]
lemma choiceSwapOp_apply (ψ : EuclideanSpace ℝ biasedCoinSetup.ChoiceIdx)
    (c : biasedCoinSetup.ChoiceIdx) :
    choiceSwapOp ψ c = ψ (coinChoiceSwap c) := rfl

/-- `choiceSwapOp` is self-adjoint (symmetric) on
$\mathbb{R}^{\mathrm{ChoiceIdx}(\mathrm{coin})}$. -/
theorem choiceSwapOp_isSymmetric : choiceSwapOp.IsSymmetric := by
  intro u v
  rw [euclidean_inner_eq, euclidean_inner_eq,
    biasedCoinSetup_choice_sum, biasedCoinSetup_choice_sum]
  simp only [choiceSwapOp_apply, coinChoiceSwap_coinChoice0, coinChoiceSwap_coinChoice1]
  ring

/-- For any setup $S$ and outcome labeling $L$, `observableOp L` has vanishing off-diagonal
matrix elements in the choice basis. -/
theorem inner_choiceBasisVec_observableOp_of_ne {S : OperationalSetup} {r : Fin S.numMeas}
    (L : S.OutcomeLabeling r) {c₁ c₂ : S.ChoiceIdx} (hne : c₁ ≠ c₂) :
    ⟪choiceBasisVec S c₁, OperationalSetup.observableOp L (choiceBasisVec S c₂)⟫ = 0 := by
  rw [euclidean_inner_eq]
  refine Finset.sum_eq_zero (fun c _ ↦ ?_)
  by_cases hc : c = c₁
  · have hc2 : c ≠ c₂ := hc ▸ hne
    have h0 : choiceBasisVec S c₂ c = 0 := by
      rw [choiceBasisVec_apply]; simp [hc2]
    rw [OperationalSetup.observableOp_apply, h0, mul_zero, mul_zero]
  · have h0 : choiceBasisVec S c₁ c = 0 := by
      rw [choiceBasisVec_apply]; simp [hc]
    rw [h0, zero_mul]

/-- **(D1)**: There exists a self-adjoint operator (`choiceSwapOp`) on the representation Hilbert
space that is not equal to `observableOp L` for any measurement $r$ and any outcome labeling $L$,
nor to any real linear combination of the outcome projections. -/
theorem exists_isSymmetric_ne_observableOp :
    ∃ A : EuclideanSpace ℝ biasedCoinSetup.ChoiceIdx →ₗ[ℝ]
        EuclideanSpace ℝ biasedCoinSetup.ChoiceIdx,
      A.IsSymmetric ∧
      (∀ (α : Fin (biasedCoinSetup.numOutcomes 0) → ℝ),
        A ≠ ∑ i : Fin (biasedCoinSetup.numOutcomes 0),
          α i • subspaceProjOp (biasedCoinSetup.outcomeSubspace ⟨0, i⟩)) ∧
      (∀ (r : Fin biasedCoinSetup.numMeas) (L : biasedCoinSetup.OutcomeLabeling r),
        A ≠ OperationalSetup.observableOp L) := by
  have hswap :
      ⟪choiceBasisVec biasedCoinSetup coinChoice0,
        choiceSwapOp (choiceBasisVec biasedCoinSetup coinChoice1)⟫ = 1 := by
    rw [euclidean_inner_eq, biasedCoinSetup_choice_sum]
    simp [choiceSwapOp_apply, choiceBasisVec_apply, coinChoiceSwap_coinChoice0,
      coinChoiceSwap_coinChoice1, coinChoice0_ne_coinChoice1.symm]
  refine ⟨choiceSwapOp, choiceSwapOp_isSymmetric, ?_, ?_⟩
  · intro α heq
    have hdiag :
        ⟪choiceBasisVec biasedCoinSetup coinChoice0,
          (∑ i : Fin (biasedCoinSetup.numOutcomes 0),
            α i • subspaceProjOp (biasedCoinSetup.outcomeSubspace ⟨0, i⟩))
            (choiceBasisVec biasedCoinSetup coinChoice1)⟫ = 0 := by
      rw [LinearMap.sum_apply, inner_sum]
      refine Finset.sum_eq_zero (fun i _ ↦ ?_)
      rw [LinearMap.smul_apply, real_inner_smul_right, euclidean_inner_eq,
        biasedCoinSetup_choice_sum]
      simp [subspaceProjOp_apply, OperationalSetup.starProjection_outcomeSubspace_apply,
        choiceBasisVec_apply, coinChoice0_ne_coinChoice1, coinChoice0_ne_coinChoice1.symm]
    rw [← heq, hswap] at hdiag
    norm_num at hdiag
  · intro r L heq
    have hr : r = 0 := Subsingleton.elim r 0
    subst hr
    have hdiag := inner_choiceBasisVec_observableOp_of_ne L coinChoice0_ne_coinChoice1
    rw [← heq, hswap] at hdiag
    norm_num at hdiag

/-! ### Deviation (D2): Commutation Without Joint Measurability & Functional Relations -/

/-- **(D2), part 1 (projector commutativity)**: In the canonical Hilbert representation, any two
outcome projections $E_{i_1}^{r_1}$ and $E_{i_2}^{r_2}$ commute, regardless of whether $a_{r_1}$
and $a_{r_2}$ are jointly measurable. -/
theorem commute_subspaceProjOp_outcomeSubspace (S : OperationalSetup)
    (x₁ x₂ : S.OutcomeIdx) :
    (subspaceProjOp (S.outcomeSubspace x₁)).comp (subspaceProjOp (S.outcomeSubspace x₂)) =
      (subspaceProjOp (S.outcomeSubspace x₂)).comp (subspaceProjOp (S.outcomeSubspace x₁)) := by
  ext ψ c
  simp only [LinearMap.comp_apply, subspaceProjOp_apply,
    OperationalSetup.starProjection_outcomeSubspace_apply]
  split_ifs <;> rfl

/-- **(D2), part 1 (observable commutativity)**: Any two observable operators `observableOp L₁`
and `observableOp L₂` commute on $\mathbb{R}^{\mathrm{ChoiceIdx}(S)}$. -/
theorem commute_observableOp {S : OperationalSetup} {r₁ r₂ : Fin S.numMeas}
    (L₁ : S.OutcomeLabeling r₁) (L₂ : S.OutcomeLabeling r₂) :
    (OperationalSetup.observableOp L₁).comp (OperationalSetup.observableOp L₂) =
      (OperationalSetup.observableOp L₂).comp (OperationalSetup.observableOp L₁) := by
  ext ψ c
  simp only [LinearMap.comp_apply, OperationalSetup.observableOp_apply]
  ring

/-- Concrete **(D2)** witness: in `incompatTwoMeasSetup`, measurements $0$ and $1$ are
incompatible ($\{0, 1\} \in \mathfrak{I}$), yet all observable operators `observableOp L₀` and
`observableOp L₁` commute. -/
theorem exists_impossibleMeas_commute_observableOp :
    ({0, 1} : Finset (Fin incompatTwoMeasSetup.numMeas)) ∈
        incompatTwoMeasSetup.impossibleMeas ∧
      ∀ (L₀ : incompatTwoMeasSetup.OutcomeLabeling 0)
        (L₁ : incompatTwoMeasSetup.OutcomeLabeling 1),
        (OperationalSetup.observableOp L₀).comp (OperationalSetup.observableOp L₁) =
          (OperationalSetup.observableOp L₁).comp (OperationalSetup.observableOp L₀) :=
  ⟨Finset.mem_singleton_self _, fun L₀ L₁ ↦ commute_observableOp L₀ L₁⟩

/-- The empirical functional relationship $\alpha_{r_1} = f(\alpha_{r_2}, \alpha_{r_3})$ under
joint measurement $a_{r_1} \wedge a_{r_2} \wedge a_{r_3}$ (Section 8, **(D2)**, equation
`\label{eq:functional}`). -/
def HasThreeMeasFunctionalRel {S : OperationalSetup} (p : S.RelFreqFunc)
    {r₁ r₂ r₃ : Fin S.numMeas} (L₁ : S.OutcomeLabeling r₁) (L₂ : S.OutcomeLabeling r₂)
    (L₃ : S.OutcomeLabeling r₃) (f : ℝ → ℝ → ℝ) : Prop :=
  ({r₁, r₂, r₃} : Finset (Fin S.numMeas)) ∈ S.possibleMeas ∧
  ∀ (i₂ : Fin (S.numOutcomes r₂)) (i₃ : Fin (S.numOutcomes r₃)),
    ∃ i₁ : Fin (S.numOutcomes r₁),
      L₁.val i₁ = f (L₂.val i₂) (L₃.val i₃) ∧
      condEventProb p (S.conjOutcomeEvent {⟨r₁, i₁⟩, ⟨r₂, i₂⟩, ⟨r₃, i₃⟩})
          (S.conjMeasEvent {r₁, r₂, r₃}) =
        condEventProb p (S.conjOutcomeEvent {⟨r₂, i₂⟩, ⟨r₃, i₃⟩})
          (S.conjMeasEvent {r₁, r₂, r₃})

/-- Three-measurement setup ($N = 3$, outcome counts $3, 2, 2$, $\mathfrak{I} = \emptyset$) used to
exhibit an empirical functional relation `\label{eq:functional}` without any operator relation. -/
def funcRelSetup : OperationalSetup where
  numMeas := 3
  numOutcomes r := if r.1 = 0 then 3 else 2
  numOutcomes_pos r := by split_ifs <;> decide
  impossibleMeas := ∅
  impossibleMeas_card := by simp
  impossibleMeas_upward := by simp

/-- Outcome sum index `(b₁ : Fin 2) + (b₂ : Fin 2)` in measurement `0` of `funcRelSetup`. -/
def pairSumIdx (b₁ b₂ : Fin 2) : Fin (funcRelSetup.numOutcomes ⟨0, by decide⟩) :=
  ⟨b₁.1 + b₂.1, by
    change b₁.1 + b₂.1 < if (0 : ℕ) = 0 then 3 else 2
    have h1 := b₁.2; have h2 := b₂.2
    simp; omega⟩

/-- Choice vector in `funcRelSetup` realizing `i₁ = i₂ + i₃` on outcomes. -/
def funcRelChoice (b₁ b₂ : Fin 2) (r : Fin funcRelSetup.numMeas) :
    Fin (funcRelSetup.numOutcomes r) :=
  ⟨if r.1 = 0 then b₁.1 + b₂.1 else if r.1 = 1 then b₁.1 else b₂.1, by
    have hb1 := b₁.2; have hb2 := b₂.2
    change (if r.1 = 0 then b₁.1 + b₂.1 else if r.1 = 1 then b₁.1 else b₂.1) <
      if r.1 = 0 then 3 else 2
    split_ifs <;> omega⟩

/-- Atom of `funcRelSetup` executing all three measurements with outcomes `funcRelChoice b₁ b₂`. -/
def funcRelAtom (b₁ b₂ : Fin 2) : funcRelSetup.Atom :=
  (fun x ↦ decide (x.2 = funcRelChoice b₁ b₂ x.1), fun _ ↦ true)

/-- Pointwise probability weight assigning `1/4` to each correlated atom `funcRelAtom b₁ b₂`. -/
noncomputable def funcRelWeight (a : funcRelSetup.Atom) : ℝ :=
  ∑ p : Fin 2 × Fin 2, if a = funcRelAtom p.1 p.2 then (1 / 4 : ℝ) else 0

/-- Uniform relative frequency function on the four correlated atoms `funcRelAtom b₁ b₂`. -/
noncomputable def funcRelFreq : funcRelSetup.RelFreqFunc :=
  simplexOfFun funcRelWeight
    (fun _ ↦ Finset.sum_nonneg (fun _ _ ↦ by split_ifs <;> norm_num))
    (by
      dsimp only [funcRelWeight]
      rw [Finset.sum_comm]
      simp [Finset.sum_const, Finset.card_univ])

private lemma funcRelFreq_weights (a : funcRelSetup.Atom) :
    funcRelFreq.weights a = funcRelWeight a :=
  simplexOfFun_weights _ _ _ a

private lemma eventProb_funcRelFreq (E : funcRelSetup.Event) :
    eventProb funcRelFreq E =
      ∑ p : Fin 2 × Fin 2, if funcRelAtom p.1 p.2 ∈ E then (1 / 4 : ℝ) else 0 := by
  rw [eventProb_def]
  simp_rw [funcRelFreq_weights, funcRelWeight]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun ⟨b₁, b₂⟩ _ ↦ ?_)
  rw [Finset.sum_ite_eq']

private lemma eventProb_funcRelFreq_eq (E : funcRelSetup.Event) (P : Fin 2 × Fin 2 → Prop)
    [DecidablePred P] (hiff : ∀ p : Fin 2 × Fin 2, funcRelAtom p.1 p.2 ∈ E ↔ P p) :
    eventProb funcRelFreq E = ∑ p : Fin 2 × Fin 2, if P p then (1 / 4 : ℝ) else 0 := by
  rw [eventProb_funcRelFreq]
  refine Finset.sum_congr rfl (fun p _ ↦ ?_)
  by_cases hp : P p
  · have hE : funcRelAtom p.1 p.2 ∈ E := (hiff p).2 hp
    simp [hp, hE]
  · have hE : funcRelAtom p.1 p.2 ∉ E := fun h ↦ hp ((hiff p).1 h)
    simp [hp, hE]

private lemma eventProb_funcRelFreq_measEvent (r : Fin funcRelSetup.numMeas) :
    eventProb funcRelFreq (funcRelSetup.measEvent r) = 1 := by
  rw [eventProb_funcRelFreq_eq _ (fun _ ↦ True) (fun ⟨b₁, b₂⟩ ↦ by simp [funcRelAtom])]
  simp

private lemma eventProb_funcRelFreq_conjMeasEvent (P : Finset (Fin funcRelSetup.numMeas)) :
    eventProb funcRelFreq (funcRelSetup.conjMeasEvent P) = 1 := by
  rw [eventProb_funcRelFreq_eq _ (fun _ ↦ True) (fun ⟨b₁, b₂⟩ ↦ by simp [funcRelAtom])]
  simp

private lemma funcRelFreq_satisfiesE1 : funcRelSetup.SatisfiesE1 funcRelFreq := by
  rw [OperationalSetup.SatisfiesE1_def]
  refine ⟨fun P hP ↦ ?_, fun P _ ↦ ?_, fun r ↦ ?_⟩
  · have hmt : funcRelSetup.impossibleMeas = ∅ := rfl
    rw [hmt] at hP
    exact (Finset.notMem_empty P hP).elim
  · rw [eventProb_funcRelFreq_conjMeasEvent]; norm_num
  · rw [eventProb_funcRelFreq_measEvent]; norm_num

private lemma funcRelFreq_satisfiesE2_sameMeas (x : funcRelSetup.OutcomeIdx) :
    eventProb funcRelFreq (funcRelSetup.measEvent x.1 ∩ funcRelSetup.outcomeEvent x) =
      eventProb funcRelFreq (funcRelSetup.outcomeEvent x) := by
  let P : Fin 2 × Fin 2 → Prop := fun p ↦ x.2 = funcRelChoice p.1 p.2 x.1
  rw [eventProb_funcRelFreq_eq _ P (fun p ↦ by
      rw [Finset.mem_inter, OperationalSetup.mem_measEvent, OperationalSetup.mem_outcomeEvent]
      simp [funcRelAtom, P]),
    eventProb_funcRelFreq_eq _ P (fun p ↦ by
      rw [OperationalSetup.mem_outcomeEvent]
      simp [funcRelAtom, P])]

private lemma funcRelFreq_satisfiesE2_disjoint (x y : funcRelSetup.OutcomeIdx)
    (hxy : x.1 = y.1) (hne : x ≠ y) :
    eventProb funcRelFreq (funcRelSetup.outcomeEvent x ∩ funcRelSetup.outcomeEvent y) = 0 := by
  rw [eventProb_funcRelFreq_eq _ (fun _ ↦ False) (fun p ↦ by
    rw [Finset.mem_inter, OperationalSetup.mem_outcomeEvent, OperationalSetup.mem_outcomeEvent]
    refine ⟨fun ⟨hx, hy⟩ ↦ ?_, False.elim⟩
    simp only [funcRelAtom, decide_eq_true_eq] at hx hy
    rcases x with ⟨rx, ix⟩
    rcases y with ⟨ry, iy⟩
    dsimp only at hxy hx hy
    subst hxy
    exact hne (by rw [hx, hy]))]
  simp

private lemma funcRelFreq_satisfiesE2_single (r : Fin funcRelSetup.numMeas) :
    ∑ i : Fin (funcRelSetup.numOutcomes r),
      condEventProb funcRelFreq (funcRelSetup.outcomeEvent ⟨r, i⟩)
        (funcRelSetup.measEvent r) = 1 := by
  have hprob : ∀ i : Fin (funcRelSetup.numOutcomes r),
      condEventProb funcRelFreq (funcRelSetup.outcomeEvent ⟨r, i⟩) (funcRelSetup.measEvent r) =
        ∑ p : Fin 2 × Fin 2, if i = funcRelChoice p.1 p.2 r then (1 / 4 : ℝ) else 0 := by
    intro i
    rw [condEventProb_def, eventProb_funcRelFreq_measEvent, div_one]
    exact eventProb_funcRelFreq_eq _ (fun p ↦ i = funcRelChoice p.1 p.2 r) (fun p ↦ by
      rw [Finset.mem_inter, OperationalSetup.mem_outcomeEvent, OperationalSetup.mem_measEvent]
      simp [funcRelAtom])
  simp_rw [hprob]
  rw [Finset.sum_comm]
  calc
    (∑ p : Fin 2 × Fin 2, ∑ i : Fin (funcRelSetup.numOutcomes r),
        if i = funcRelChoice p.1 p.2 r then (1 / 4 : ℝ) else 0)
        = ∑ _p : Fin 2 × Fin 2, (1 / 4 : ℝ) := by
      refine Finset.sum_congr rfl (fun p _ ↦ ?_)
      simp
    _ = 1 := by norm_num

private lemma funcRelFreq_satisfiesE2_fiber (P : Finset (Fin funcRelSetup.numMeas))
    (hP : P ∈ funcRelSetup.possibleMeas) :
    ∑ s ∈ funcRelSetup.fiberOutcomeConj P,
      condEventProb funcRelFreq (funcRelSetup.conjOutcomeEvent s)
        (funcRelSetup.conjMeasEvent P) = 1 := by
  have hprob : ∀ s : Finset funcRelSetup.OutcomeIdx,
      condEventProb funcRelFreq (funcRelSetup.conjOutcomeEvent s)
          (funcRelSetup.conjMeasEvent P) =
        ∑ p : Fin 2 × Fin 2,
          if ∀ x ∈ s, x.2 = funcRelChoice p.1 p.2 x.1 then (1 / 4 : ℝ) else 0 := by
    intro s
    rw [condEventProb_def, eventProb_funcRelFreq_conjMeasEvent, div_one]
    exact eventProb_funcRelFreq_eq _ (fun p ↦ ∀ x ∈ s, x.2 = funcRelChoice p.1 p.2 x.1) (fun p ↦ by
      rw [Finset.mem_inter, OperationalSetup.mem_conjOutcomeEvent,
        OperationalSetup.mem_conjMeasEvent]
      simp [funcRelAtom])
  simp_rw [hprob]
  rw [Finset.sum_comm]
  calc
    (∑ p : Fin 2 × Fin 2, ∑ s ∈ funcRelSetup.fiberOutcomeConj P,
        if ∀ x ∈ s, x.2 = funcRelChoice p.1 p.2 x.1 then (1 / 4 : ℝ) else 0)
        = ∑ _p : Fin 2 × Fin 2, (1 / 4 : ℝ) := by
      refine Finset.sum_congr rfl (fun p _ ↦ ?_)
      let f : Fin funcRelSetup.numMeas → funcRelSetup.OutcomeIdx :=
        fun r ↦ ⟨r, funcRelChoice p.1 p.2 r⟩
      have hf_inj : Function.Injective f := fun _ _ h ↦ congr_arg Sigma.fst h
      let s₀ : Finset funcRelSetup.OutcomeIdx := P.image f
      have hs₀_poss : s₀ ∈ funcRelSetup.possibleOutcomeConj := by
        rw [OperationalSetup.mem_possibleOutcomeConj, Finset.card_image_of_injective P hf_inj]
        refine ⟨(OperationalSetup.mem_possibleMeas.1 hP).1, ?_⟩
        have hmt : funcRelSetup.impossibleMeas = ∅ := rfl
        rw [hmt]
        exact Finset.notMem_empty _
      have hs₀_not_conf : s₀ ∉ funcRelSetup.conflictConj := by
        rw [OperationalSetup.mem_conflictConj]
        rintro ⟨_, x, hx, y, hy, hne, hfst⟩
        rcases Finset.mem_image.1 hx with ⟨r₁, _, rfl⟩
        rcases Finset.mem_image.1 hy with ⟨r₂, _, rfl⟩
        dsimp only [f] at hfst
        exact hne (by rw [hfst])
      have hs₀_meas : funcRelSetup.conjMeasOf s₀ = P := by
        ext r; rw [OperationalSetup.mem_conjMeasOf]; simp [s₀, f]
      have hs₀_fib : s₀ ∈ funcRelSetup.fiberOutcomeConj P :=
        OperationalSetup.mem_fiberOutcomeConj.2 ⟨hs₀_poss, hs₀_not_conf, hs₀_meas⟩
      have hiff : ∀ s ∈ funcRelSetup.fiberOutcomeConj P,
          ((∀ x ∈ s, x.2 = funcRelChoice p.1 p.2 x.1) ↔ s = s₀) := by
        intro s hs
        have hs_meas : funcRelSetup.conjMeasOf s = P :=
          (OperationalSetup.mem_fiberOutcomeConj.1 hs).2.2
        constructor
        · intro hall
          apply Finset.Subset.antisymm
          · intro ⟨r, i⟩ hx
            have hr : r ∈ P := by
              rw [← hs_meas]; exact OperationalSetup.mem_conjMeasOf.2 ⟨⟨r, i⟩, hx, rfl⟩
            have hi : i = funcRelChoice p.1 p.2 r := hall ⟨r, i⟩ hx
            subst hi
            exact Finset.mem_image_of_mem f hr
          · intro x hx
            rcases Finset.mem_image.1 hx with ⟨r, hr, rfl⟩
            rw [← hs_meas, OperationalSetup.mem_conjMeasOf] at hr
            rcases hr with ⟨⟨r', i⟩, hx_s, hr'⟩
            dsimp only at hr'
            subst hr'
            have hi : i = funcRelChoice p.1 p.2 r' := hall ⟨r', i⟩ hx_s
            subst hi
            exact hx_s
        · rintro rfl x hx
          rcases Finset.mem_image.1 hx with ⟨r, _, rfl⟩
          rfl
      rw [Finset.sum_eq_single s₀]
      · have h0 : ∀ x ∈ s₀, x.2 = funcRelChoice p.1 p.2 x.1 := (hiff s₀ hs₀_fib).2 rfl
        split_ifs; rfl
      · intro s hs hne
        have hnot : ¬ (∀ x ∈ s, x.2 = funcRelChoice p.1 p.2 x.1) := by
          rw [hiff s hs]; exact hne
        split_ifs; rfl
      · intro hnot; exact (hnot hs₀_fib).elim
    _ = 1 := by norm_num

private lemma funcRelFreq_satisfiesE2 : funcRelSetup.SatisfiesE2 funcRelFreq :=
  ⟨funcRelFreq_satisfiesE2_sameMeas, funcRelFreq_satisfiesE2_disjoint,
    funcRelFreq_satisfiesE2_single, funcRelFreq_satisfiesE2_fiber⟩

/-- Canonical integer-valued outcome labeling for measurement $0$ in `funcRelSetup`. -/
def funcRelLabel0 : funcRelSetup.OutcomeLabeling ⟨0, by decide⟩ where
  val i := (i : ℝ)
  injective _ _ h := Fin.ext (Nat.cast_injective (R := ℝ) h)

/-- Canonical integer-valued outcome labeling for measurement $1$ in `funcRelSetup`. -/
def funcRelLabel1 : funcRelSetup.OutcomeLabeling ⟨1, by decide⟩ where
  val i := (i : ℝ)
  injective _ _ h := Fin.ext (Nat.cast_injective (R := ℝ) h)

/-- Canonical integer-valued outcome labeling for measurement $2$ in `funcRelSetup`. -/
def funcRelLabel2 : funcRelSetup.OutcomeLabeling ⟨2, by decide⟩ where
  val i := (i : ℝ)
  injective _ _ h := Fin.ext (Nat.cast_injective (R := ℝ) h)

private lemma funcRelFreq_hasFunctionalRel :
    HasThreeMeasFunctionalRel funcRelFreq funcRelLabel0 funcRelLabel1 funcRelLabel2
      (fun x y ↦ x + y) := by
  refine ⟨?_, fun i₂ i₃ ↦ ⟨pairSumIdx i₂ i₃, ?_, ?_⟩⟩
  · rw [OperationalSetup.mem_possibleMeas]
    refine ⟨?_, ?_⟩
    · have hcard : ({⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} :
          Finset (Fin funcRelSetup.numMeas)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
          intro h <;> simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at h <;>
          omega
      omega
    · have hmt : funcRelSetup.impossibleMeas = ∅ := rfl
      rw [hmt]
      exact Finset.notMem_empty _
  · simp [funcRelLabel0, funcRelLabel1, funcRelLabel2, pairSumIdx]
  · let P : Fin 2 × Fin 2 → Prop := fun p ↦ i₂.1 = p.1.1 ∧ i₃.1 = p.2.1
    rw [condEventProb_def, condEventProb_def, eventProb_funcRelFreq_conjMeasEvent, div_one,
      div_one]
    have hL :
        eventProb funcRelFreq
            (funcRelSetup.conjOutcomeEvent
              {⟨⟨0, by decide⟩, pairSumIdx i₂ i₃⟩, ⟨⟨1, by decide⟩, i₂⟩, ⟨⟨2, by decide⟩, i₃⟩} ∩
              funcRelSetup.conjMeasEvent {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩}) =
          ∑ p : Fin 2 × Fin 2, if P p then (1 / 4 : ℝ) else 0 := by
      refine eventProb_funcRelFreq_eq _ P (fun p ↦ ?_)
      rw [Finset.mem_inter, OperationalSetup.mem_conjOutcomeEvent,
        OperationalSetup.mem_conjMeasEvent]
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
        funcRelAtom, decide_eq_true_eq, implies_true, and_true]
      constructor
      · rintro ⟨_, h1, h2⟩
        exact ⟨by simpa [funcRelChoice] using congrArg Fin.val h1,
          by simpa [funcRelChoice] using congrArg Fin.val h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩
        · change (pairSumIdx i₂ i₃).1 = (funcRelChoice p.1 p.2 ⟨0, by decide⟩).1
          simp [pairSumIdx, funcRelChoice, h1, h2]
        · simpa [funcRelChoice] using h1
        · simpa [funcRelChoice] using h2
    have hR :
        eventProb funcRelFreq
            (funcRelSetup.conjOutcomeEvent {⟨⟨1, by decide⟩, i₂⟩, ⟨⟨2, by decide⟩, i₃⟩} ∩
              funcRelSetup.conjMeasEvent {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩}) =
          ∑ p : Fin 2 × Fin 2, if P p then (1 / 4 : ℝ) else 0 := by
      refine eventProb_funcRelFreq_eq _ P (fun p ↦ ?_)
      rw [Finset.mem_inter, OperationalSetup.mem_conjOutcomeEvent,
        OperationalSetup.mem_conjMeasEvent]
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
        funcRelAtom, decide_eq_true_eq, implies_true, and_true]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by simpa [funcRelChoice] using congrArg Fin.val h1,
          by simpa [funcRelChoice] using congrArg Fin.val h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨Fin.ext ?_, Fin.ext ?_⟩
        · simpa [funcRelChoice] using h1
        · simpa [funcRelChoice] using h2
    rw [hL, hR]

/-- Concrete **(D2), part 2 (eq. `\label{eq:functional}`)**: On `funcRelSetup` with `funcRelFreq`,
**(E1)–(E2)** and the empirical functional relation $\alpha_0 = \alpha_1 + \alpha_2$ hold, yet
$A_0 \ne A_1 + A_2$ and no binary relation $g$ satisfies $\alpha_0(c(0)) = g(\alpha_1(c(1)),
\alpha_2(c(2)))$ across the representation basis. -/
theorem funcRelSetup_functionalRel_ne_algebraicRelation :
    funcRelSetup.SatisfiesE1 funcRelFreq ∧
    funcRelSetup.SatisfiesE2 funcRelFreq ∧
    HasThreeMeasFunctionalRel funcRelFreq funcRelLabel0 funcRelLabel1 funcRelLabel2
      (fun x y ↦ x + y) ∧
    OperationalSetup.observableOp funcRelLabel0 ≠
      OperationalSetup.observableOp funcRelLabel1 +
        OperationalSetup.observableOp funcRelLabel2 ∧
    ∀ g : ℝ → ℝ → ℝ, ∃ c : funcRelSetup.ChoiceIdx,
      funcRelLabel0.val (c ⟨0, by decide⟩) ≠
        g (funcRelLabel1.val (c ⟨1, by decide⟩)) (funcRelLabel2.val (c ⟨2, by decide⟩)) := by
  refine ⟨funcRelFreq_satisfiesE1, funcRelFreq_satisfiesE2, funcRelFreq_hasFunctionalRel, ?_, ?_⟩
  · intro heq
    let c₀ : funcRelSetup.ChoiceIdx := fun r ↦
      ⟨if r.1 = 0 then 1 else 0, by
        dsimp [funcRelSetup]; split_ifs <;> decide⟩
    have hpt := congr_fun (congr_arg DFunLike.coe heq) (choiceBasisVec funcRelSetup c₀)
    have hcoord := congr($hpt c₀)
    simp only [LinearMap.add_apply, PiLp.add_apply, OperationalSetup.observableOp_apply,
      choiceBasisVec_apply, ↓reduceIte, mul_one] at hcoord
    change ((c₀ ⟨0, by decide⟩).1 : ℝ) =
      (c₀ ⟨1, by decide⟩).1 + (c₀ ⟨2, by decide⟩).1 at hcoord
    have h0v : (c₀ ⟨0, by decide⟩).1 = 1 := rfl
    have h1v : (c₀ ⟨1, by decide⟩).1 = 0 := rfl
    have h2v : (c₀ ⟨2, by decide⟩).1 = 0 := rfl
    rw [h0v, h1v, h2v] at hcoord
    norm_num at hcoord
  · intro g
    let c0 : funcRelSetup.ChoiceIdx := fun _ ↦ ⟨0, by dsimp [funcRelSetup]; split_ifs <;> decide⟩
    let c1 : funcRelSetup.ChoiceIdx := fun r ↦
      ⟨if r.1 = 0 then 1 else 0, by dsimp [funcRelSetup]; split_ifs <;> decide⟩
    by_cases h0 : funcRelLabel0.val (c0 ⟨0, by decide⟩) =
        g (funcRelLabel1.val (c0 ⟨1, by decide⟩)) (funcRelLabel2.val (c0 ⟨2, by decide⟩))
    · refine ⟨c1, fun h1 ↦ ?_⟩
      simp only [c0, c1, funcRelLabel0, funcRelLabel1, funcRelLabel2] at h0 h1
      norm_num at h0 h1
      linarith
    · exact ⟨c0, h0⟩

/-- Existential **(D2), part 2**: There exist an operational setup $S$ with at least three
measurements, a relative frequency function $p$ satisfying **(E1)–(E2)**, and outcome labelings
$L_0, L_1, L_2$ satisfying the empirical functional relation `\label{eq:functional}`
(`HasThreeMeasFunctionalRel p L₀ L₁ L₂ (fun x y ↦ x + y)`), while $A_0 \ne A_1 + A_2$ and no
eigenvalue relation $\alpha_0(c(0)) = g(\alpha_1(c(1)), \alpha_2(c(2)))$ holds across the
representation Hilbert space. -/
theorem exists_functionalRel_ne_algebraicRelation :
    ∃ (S : OperationalSetup) (hM : 2 < S.numMeas) (p : S.RelFreqFunc)
      (L₀ : S.OutcomeLabeling ⟨0, by omega⟩) (L₁ : S.OutcomeLabeling ⟨1, by omega⟩)
      (L₂ : S.OutcomeLabeling ⟨2, by omega⟩),
      S.SatisfiesE1 p ∧ S.SatisfiesE2 p ∧
      HasThreeMeasFunctionalRel p L₀ L₁ L₂ (fun x y ↦ x + y) ∧
      OperationalSetup.observableOp L₀ ≠
        OperationalSetup.observableOp L₁ + OperationalSetup.observableOp L₂ ∧
      ∀ g : ℝ → ℝ → ℝ, ∃ c : S.ChoiceIdx,
        L₀.val (c ⟨0, by omega⟩) ≠
          g (L₁.val (c ⟨1, by omega⟩)) (L₂.val (c ⟨2, by omega⟩)) :=
  ⟨funcRelSetup, by decide, funcRelFreq, funcRelLabel0, funcRelLabel1, funcRelLabel2,
    funcRelSetup_functionalRel_ne_algebraicRelation⟩

/-! ### Deviation (D3): Finite-Dimensional Real Hilbert Space & Minimal Dimension -/

/-- **(D3)**: The canonical representation Hilbert space $\mathbb{R}^{\mathrm{ChoiceIdx}(S)}$ is
finite-dimensional over $\mathbb{R}$, with dimension $\prod_{r=1}^N m_r$. -/
theorem finrank_choiceSpace (S : OperationalSetup) :
    Module.finrank ℝ (EuclideanSpace ℝ S.ChoiceIdx) = ∏ r : Fin S.numMeas, S.numOutcomes r := by
  rw [finrank_euclideanSpace, Fintype.card_pi]
  refine Finset.prod_congr rfl (fun r _ ↦ Fintype.card_fin (S.numOutcomes r))

/-- **(D3)**: In any real inner-product representation where distinct outcomes of the same
measurement map to orthogonal subspaces and every choice combination has a nontrivial common
eigenvector, the Hilbert space dimension is at least $\prod_{r=1}^N m_r$. -/
theorem prod_numOutcomes_le_finrank_of_nontrivial_meets {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] (S : OperationalSetup)
    (E : S.OutcomeIdx → Submodule ℝ H)
    (horth : ∀ {r : Fin S.numMeas} {i j : Fin (S.numOutcomes r)},
      i ≠ j → E ⟨r, i⟩ ⟂ E ⟨r, j⟩)
    (hne : ∀ c : S.ChoiceIdx, ∃ v : H, v ≠ 0 ∧ ∀ r : Fin S.numMeas, v ∈ E ⟨r, c r⟩) :
    ∏ r : Fin S.numMeas, S.numOutcomes r ≤ Module.finrank ℝ H := by
  choose v hv_ne hv_mem using hne
  have hv_orth : Pairwise (fun c₁ c₂ ↦ ⟪v c₁, v c₂⟫ = 0) := by
    intro c₁ c₂ hne_c
    have hdiff : ∃ r : Fin S.numMeas, c₁ r ≠ c₂ r := by
      by_contra! hsame
      exact hne_c (funext hsame)
    obtain ⟨r, hr⟩ := hdiff
    exact (Submodule.isOrtho_iff_inner_eq.1 (horth hr)) (v c₁) (hv_mem c₁ r) (v c₂) (hv_mem c₂ r)
  have hli : LinearIndependent ℝ v := linearIndependent_of_ne_zero_of_inner_eq_zero hv_ne hv_orth
  calc
    ∏ r : Fin S.numMeas, S.numOutcomes r = Fintype.card S.ChoiceIdx := by
      rw [Fintype.card_pi]
      refine Finset.prod_congr rfl (fun r _ ↦ (Fintype.card_fin (S.numOutcomes r)).symm)
    _ ≤ Module.finrank ℝ H := hli.fintype_card_le_finrank

end Papers.arxiv_2309_01928
