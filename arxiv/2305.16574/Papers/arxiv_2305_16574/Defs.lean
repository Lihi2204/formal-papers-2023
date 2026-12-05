module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Camillo, Víctor H. Cervantes,
   "Measures of contextuality in cyclic systems and the negative probabilities measure CNT3",
   arXiv:2305.16574 (v1), https://arxiv.org/abs/2305.16574v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Contextuality-by-Default Systems, Multimaximal Couplings, and Consistification

Foundational structures and theorems for general binary Contextuality-by-Default systems, cyclic
systems of rank $n \ge 2$, multimaximal couplings, and consistification, formalizing Section 1 and
Section 1.1 of Giulio Camillo and Víctor H. Cervantes, *"Measures of contextuality in cyclic
systems and the negative probabilities measure CNT3"* (`arXiv:2305.16574v1`,
`main.tex`) under standard Lean axioms.

## Main declarations

- **General binary systems**: `BinarySystem`, `BinarySystem.marginal`,
  `BinarySystem.IsConsistentlyConnected`, `IsCyclicBinarySystem`,
  `IsCyclicBinarySystem.two_le_card_context`, `IsCyclicBinarySystem.two_le_card_content`.
- **Multimaximal couplings**: `boolProbTrue`, `multimaximalWeight`, `multimaximalCoupling`,
  `multimaximalCoupling_prob_eq_ge`, `BinarySystem.consistify`,
  `BinarySystem.isConsistentlyConnected_consistify`.
- **Canonical cyclic systems**: `CyclicSystem`, `CyclicSystem.toBinarySystem`,
  `CyclicSystem.isCyclicBinarySystem_toBinarySystem`,
  `CyclicSystem.toBinarySystem_isConsistentlyConnected_iff`, `CyclicSystem.fstMarginal`,
  `CyclicSystem.sndMarginal`, `CyclicSystem.IsConsistentlyConnected`,
  `CyclicSystem.connectionCoupling`, `CyclicSystem.flipContent`, `CyclicSystem.consistify`,
  `CyclicSystem.isConsistentlyConnected_consistify`.

## Source correspondence

- Section 1: context-content systems of binary random variables, bunches,
  connections, consistent connectedness, multimaximal couplings, and cyclic systems of rank
  $n \ge 2$.
- Section 1.1: consistification $\mathcal{R}^\ddagger$ for general
  degree-2 binary systems and rank-$n$ cyclic systems.
- Section 2, Footnote 3 (`main.tex:709-716`): content bit-flip transformation $1 - R_i^c$.

## Formalization Notes

None in Section 1 or Section 1.1.
-/

public section

namespace Papers.arxiv_2305_16574

open scoped BigOperators

section GeneralSystems

/-- A Contextuality-by-Default system of binary random variables indexed by contexts `C` and
contents `Q` with incidence relation `inc q c`, assigning a joint bunch probability mass function
on `({q // inc q c} → Bool)` to each context `c`. -/
structure BinarySystem (C Q : Type*) where
  /-- Incidence relation recording whether content `q` is measured in context `c`. -/
  inc : Q → C → Prop
  /-- Finiteness of the content fiber measured in each context. -/
  instFintypeFiber : ∀ c, Fintype {q // inc q c}
  /-- Joint probability mass function of the bunch of random variables in context `c`. -/
  bunch : ∀ c, PMF ({q // inc q c} → Bool)

attribute [instance] BinarySystem.instFintypeFiber

/-- Marginal probability mass function of a single random variable `R_q^c` inside the bunch of
context `c`. -/
noncomputable def BinarySystem.marginal {C Q : Type*} (R : BinarySystem C Q)
    (c : C) (q : Q) (hq : R.inc q c) : PMF Bool :=
  (R.bunch c).map (fun f ↦ f ⟨q, hq⟩)

lemma BinarySystem.marginal_def {C Q : Type*} (R : BinarySystem C Q)
    (c : C) (q : Q) (hq : R.inc q c) :
    R.marginal c q hq = (R.bunch c).map (fun f ↦ f ⟨q, hq⟩) := by
  rfl

@[simp]
lemma BinarySystem.marginal_apply {C Q : Type*} (R : BinarySystem C Q)
    (c : C) (q : Q) (hq : R.inc q c) (b : Bool) :
    R.marginal c q hq b =
      ∑' f : {q' // R.inc q' c} → Bool, if b = f ⟨q, hq⟩ then R.bunch c f else 0 := by
  rw [marginal_def, PMF.map_apply]
  refine tsum_congr fun f ↦ ?_
  congr 1

/-- A binary system is *consistently connected* if for every content `q` and any two contexts
`c₁, c₂` in which `q` is measured, the marginal distributions of `R_q^{c₁}` and `R_q^{c₂}`
coincide. -/
def BinarySystem.IsConsistentlyConnected {C Q : Type*} (R : BinarySystem C Q) : Prop :=
  ∀ (q : Q) (c₁ c₂ : C) (h₁ : R.inc q c₁) (h₂ : R.inc q c₂),
    R.marginal c₁ q h₁ = R.marginal c₂ q h₂

@[simp]
lemma BinarySystem.isConsistentlyConnected_iff {C Q : Type*} (R : BinarySystem C Q) :
    R.IsConsistentlyConnected ↔
      ∀ (q : Q) (c₁ c₂ : C) (h₁ : R.inc q c₁) (h₂ : R.inc q c₂),
        R.marginal c₁ q h₁ = R.marginal c₂ q h₂ := by
  exact Iff.rfl

/-- Real-valued probability of outcome `true` under a binary `PMF Bool`. -/
noncomputable def boolProbTrue (μ : PMF Bool) : ℝ :=
  (μ true).toReal

lemma boolProbTrue_def (μ : PMF Bool) : boolProbTrue μ = (μ true).toReal := by rfl

lemma boolProbTrue_nonneg (μ : PMF Bool) : 0 ≤ boolProbTrue μ := by
  rw [boolProbTrue_def]
  exact ENNReal.toReal_nonneg

lemma boolProbTrue_le_one (μ : PMF Bool) : boolProbTrue μ ≤ 1 := by
  have hsum := PMF.sum_toReal_eq_one μ
  have h0 : 0 ≤ (μ false).toReal := ENNReal.toReal_nonneg
  simp only [Fintype.sum_bool, boolProbTrue_def] at hsum ⊢
  linarith

lemma boolProbFalse_eq_one_sub (μ : PMF Bool) :
    (μ false).toReal = 1 - boolProbTrue μ := by
  have hsum := PMF.sum_toReal_eq_one μ
  simp only [Fintype.sum_bool, boolProbTrue_def] at hsum ⊢
  linarith

/-- Joint weight table on `Bool × Bool` for the multimaximal coupling of two binary distributions
`μ₁, μ₂ : PMF Bool`, maximizing `Pr(T₁ = T₂)`. -/
noncomputable def multimaximalWeight (μ₁ μ₂ : PMF Bool) (b : Bool × Bool) : ℝ :=
  let p₁ := boolProbTrue μ₁
  let p₂ := boolProbTrue μ₂
  let c₁₁ := min p₁ p₂
  let c₀₀ := min (1 - p₁) (1 - p₂)
  match b with
  | (false, false) => c₀₀
  | (false, true) => p₂ - c₁₁
  | (true, false) => p₁ - c₁₁
  | (true, true) => c₁₁

@[simp]
lemma multimaximalWeight_false_false (μ₁ μ₂ : PMF Bool) :
    multimaximalWeight μ₁ μ₂ (false, false) = min (1 - boolProbTrue μ₁) (1 - boolProbTrue μ₂) := by
  rfl

@[simp]
lemma multimaximalWeight_false_true (μ₁ μ₂ : PMF Bool) :
    multimaximalWeight μ₁ μ₂ (false, true) =
      boolProbTrue μ₂ - min (boolProbTrue μ₁) (boolProbTrue μ₂) := by
  rfl

@[simp]
lemma multimaximalWeight_true_false (μ₁ μ₂ : PMF Bool) :
    multimaximalWeight μ₁ μ₂ (true, false) =
      boolProbTrue μ₁ - min (boolProbTrue μ₁) (boolProbTrue μ₂) := by
  rfl

@[simp]
lemma multimaximalWeight_true_true (μ₁ μ₂ : PMF Bool) :
    multimaximalWeight μ₁ μ₂ (true, true) = min (boolProbTrue μ₁) (boolProbTrue μ₂) := by
  rfl

lemma multimaximalWeight_nonneg (μ₁ μ₂ : PMF Bool) (b : Bool × Bool) :
    0 ≤ multimaximalWeight μ₁ μ₂ b := by
  have h₁0 := boolProbTrue_nonneg μ₁
  have h₁1 := boolProbTrue_le_one μ₁
  have h₂0 := boolProbTrue_nonneg μ₂
  have h₂1 := boolProbTrue_le_one μ₂
  rcases b with ⟨_ | _, _ | _⟩ <;> simp only [multimaximalWeight]
  · exact le_min (sub_nonneg.mpr h₁1) (sub_nonneg.mpr h₂1)
  · exact sub_nonneg.mpr (min_le_right _ _)
  · exact sub_nonneg.mpr (min_le_left _ _)
  · exact le_min h₁0 h₂0

private lemma min_one_sub_eq (x y : ℝ) : min (1 - x) (1 - y) = 1 - max x y := by
  rcases le_total x y with h | h
  · rw [min_eq_right (by linarith), max_eq_right h]
  · rw [min_eq_left (by linarith), max_eq_left h]

lemma sum_multimaximalWeight (μ₁ μ₂ : PMF Bool) :
    ∑ b : Bool × Bool, multimaximalWeight μ₁ μ₂ b = 1 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, multimaximalWeight_false_false,
    multimaximalWeight_false_true, multimaximalWeight_true_false, multimaximalWeight_true_true,
    min_one_sub_eq]
  linarith [min_add_max (boolProbTrue μ₁) (boolProbTrue μ₂)]

lemma sum_ennreal_multimaximalWeight (μ₁ μ₂ : PMF Bool) :
    ∑ b : Bool × Bool, ENNReal.ofReal (multimaximalWeight μ₁ μ₂ b) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ ↦ multimaximalWeight_nonneg μ₁ μ₂ b),
    sum_multimaximalWeight, ENNReal.ofReal_one]

/-- The multimaximal coupling `PMF (Bool × Bool)` of two binary probability mass functions
`μ₁, μ₂ : PMF Bool`. -/
noncomputable def multimaximalCoupling (μ₁ μ₂ : PMF Bool) : PMF (Bool × Bool) :=
  PMF.ofFintype (fun b ↦ ENNReal.ofReal (multimaximalWeight μ₁ μ₂ b))
    (sum_ennreal_multimaximalWeight μ₁ μ₂)

lemma multimaximalCoupling_def (μ₁ μ₂ : PMF Bool) :
    multimaximalCoupling μ₁ μ₂ =
      PMF.ofFintype (fun b ↦ ENNReal.ofReal (multimaximalWeight μ₁ μ₂ b))
        (sum_ennreal_multimaximalWeight μ₁ μ₂) := by
  rfl

@[simp]
lemma multimaximalCoupling_apply (μ₁ μ₂ : PMF Bool) (b : Bool × Bool) :
    multimaximalCoupling μ₁ μ₂ b = ENNReal.ofReal (multimaximalWeight μ₁ μ₂ b) := by
  simp [multimaximalCoupling_def]

@[simp]
lemma toReal_ofReal_multimaximalWeight (μ₁ μ₂ : PMF Bool) (b : Bool × Bool) :
    (ENNReal.ofReal (multimaximalWeight μ₁ μ₂ b)).toReal = multimaximalWeight μ₁ μ₂ b :=
  ENNReal.toReal_ofReal (multimaximalWeight_nonneg μ₁ μ₂ b)

lemma multimaximalCoupling_toReal_apply (μ₁ μ₂ : PMF Bool) (b : Bool × Bool) :
    (multimaximalCoupling μ₁ μ₂ b).toReal = multimaximalWeight μ₁ μ₂ b := by
  simp

@[simp]
lemma multimaximalCoupling_map_fst (μ₁ μ₂ : PMF Bool) :
    (multimaximalCoupling μ₁ μ₂).map Prod.fst = μ₁ := by
  ext a
  rw [PMF.map_fst_apply_fintype, Fintype.sum_bool]
  refine (ENNReal.toReal_eq_toReal_iff'
    (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩)
    (PMF.apply_ne_top _ _)).mp ?_
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  simp only [multimaximalCoupling_toReal_apply]
  cases a
  · simp only [boolProbFalse_eq_one_sub, multimaximalWeight_false_false,
      multimaximalWeight_false_true, min_one_sub_eq]
    linarith [min_add_max (boolProbTrue μ₁) (boolProbTrue μ₂)]
  · simp [boolProbTrue_def]

@[simp]
lemma multimaximalCoupling_map_snd (μ₁ μ₂ : PMF Bool) :
    (multimaximalCoupling μ₁ μ₂).map Prod.snd = μ₂ := by
  ext b
  rw [PMF.map_snd_apply_fintype, Fintype.sum_bool]
  refine (ENNReal.toReal_eq_toReal_iff'
    (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩)
    (PMF.apply_ne_top _ _)).mp ?_
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  simp only [multimaximalCoupling_toReal_apply]
  cases b
  · simp only [boolProbFalse_eq_one_sub, multimaximalWeight_false_false,
      multimaximalWeight_true_false, min_one_sub_eq]
    linarith [min_add_max (boolProbTrue μ₁) (boolProbTrue μ₂)]
  · simp [boolProbTrue_def]

/-- Among all couplings `π : PMF (Bool × Bool)` with marginals `μ₁` and `μ₂`,
`multimaximalCoupling μ₁ μ₂` maximizes the agreement probability
`π (false, false) + π (true, true)`. -/
theorem multimaximalCoupling_prob_eq_ge (μ₁ μ₂ : PMF Bool) (π : PMF (Bool × Bool))
    (h₁ : π.map Prod.fst = μ₁) (h₂ : π.map Prod.snd = μ₂) :
    (π (false, false)).toReal + (π (true, true)).toReal ≤
      (multimaximalCoupling μ₁ μ₂ (false, false)).toReal +
        (multimaximalCoupling μ₁ μ₂ (true, true)).toReal := by
  have hm₁ : ∀ a, (π (a, false)).toReal + (π (a, true)).toReal = (μ₁ a).toReal := by
    intro a
    have ha : ((π.map Prod.fst) a).toReal = (μ₁ a).toReal :=
      congrArg (fun p : PMF Bool ↦ (p a).toReal) h₁
    rw [PMF.map_fst_apply_fintype, Fintype.sum_bool,
      ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)] at ha
    linarith
  have hm₂ : ∀ b, (π (false, b)).toReal + (π (true, b)).toReal = (μ₂ b).toReal := by
    intro b
    have hb : ((π.map Prod.snd) b).toReal = (μ₂ b).toReal :=
      congrArg (fun p : PMF Bool ↦ (p b).toReal) h₂
    rw [PMF.map_snd_apply_fintype, Fintype.sum_bool,
      ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)] at hb
    linarith
  have h00 : (π (false, false)).toReal ≤ min (1 - boolProbTrue μ₁) (1 - boolProbTrue μ₂) := by
    refine le_min ?_ ?_
    · have := hm₁ false
      have := boolProbFalse_eq_one_sub μ₁
      have : 0 ≤ (π (false, true)).toReal := ENNReal.toReal_nonneg
      linarith
    · have := hm₂ false
      have := boolProbFalse_eq_one_sub μ₂
      have : 0 ≤ (π (true, false)).toReal := ENNReal.toReal_nonneg
      linarith
  have h11 : (π (true, true)).toReal ≤ min (boolProbTrue μ₁) (boolProbTrue μ₂) := by
    refine le_min ?_ ?_
    · have := hm₁ true
      have : 0 ≤ (π (true, false)).toReal := ENNReal.toReal_nonneg
      rw [boolProbTrue_def]; linarith
    · have := hm₂ true
      have : 0 ≤ (π (false, true)).toReal := ENNReal.toReal_nonneg
      rw [boolProbTrue_def]; linarith
  simp only [multimaximalCoupling_toReal_apply, multimaximalWeight_false_false,
    multimaximalWeight_true_true]
  linarith

lemma multimaximalCoupling_offDiag_zero (μ₁ μ₂ : PMF Bool) :
    multimaximalCoupling μ₁ μ₂ (false, true) = 0 ∨
      multimaximalCoupling μ₁ μ₂ (true, false) = 0 := by
  simp only [multimaximalCoupling_apply, multimaximalWeight_false_true,
    multimaximalWeight_true_false, ENNReal.ofReal_eq_zero]
  rcases le_total (boolProbTrue μ₁) (boolProbTrue μ₂) with h | h
  · right; simp [min_eq_left h]
  · left; simp [min_eq_right h]

lemma multimaximalCoupling_self (μ : PMF Bool) :
    multimaximalCoupling μ μ = μ.map (fun b ↦ (b, b)) := by
  ext ⟨a, b⟩
  rw [PMF.map_apply]
  cases a <;> cases b <;>
    simp only [multimaximalCoupling_apply, multimaximalWeight_false_false,
      multimaximalWeight_false_true, multimaximalWeight_true_false, multimaximalWeight_true_true,
      min_self, sub_self, ENNReal.ofReal_zero, boolProbTrue_def]
  · rw [← boolProbTrue_def, ← boolProbFalse_eq_one_sub,
      ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
    simp
  · simp
  · simp
  · rw [ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
    simp

/-- A binary system `R` is *cyclic* if every context measures precisely 2 contents, every content
is measured in precisely 2 contexts, and no proper nonempty subsystem is closed under incidence. -/
def IsCyclicBinarySystem {C Q : Type*} (R : BinarySystem C Q) : Prop :=
  (∀ c, Fintype.card {q // R.inc q c} = 2) ∧
  (∀ q, ∃ (inst : Fintype {c // R.inc q c}), @Fintype.card {c // R.inc q c} inst = 2) ∧
  (∀ (C' : Set C) (Q' : Set Q),
    (∃ c, c ∈ C') →
    (∀ c ∈ C', ∀ q, R.inc q c → q ∈ Q') →
    (∀ q ∈ Q', ∀ c, R.inc q c → c ∈ C') →
    C' = Set.univ ∧ Q' = Set.univ)

@[simp]
lemma isCyclicBinarySystem_iff {C Q : Type*} (R : BinarySystem C Q) :
    IsCyclicBinarySystem R ↔
      (∀ c, Fintype.card {q // R.inc q c} = 2) ∧
      (∀ q, ∃ (inst : Fintype {c // R.inc q c}), @Fintype.card {c // R.inc q c} inst = 2) ∧
      (∀ (C' : Set C) (Q' : Set Q),
        (∃ c, c ∈ C') →
        (∀ c ∈ C', ∀ q, R.inc q c → q ∈ Q') →
        (∀ q ∈ Q', ∀ c, R.inc q c → c ∈ C') →
        C' = Set.univ ∧ Q' = Set.univ) := by
  exact Iff.rfl

/-- Every nonempty finite cyclic binary system has at least two contexts. -/
theorem IsCyclicBinarySystem.two_le_card_context {C Q : Type*} [Fintype C] [Nonempty C]
    {R : BinarySystem C Q} (h : IsCyclicBinarySystem R) :
    2 ≤ Fintype.card C := by
  obtain ⟨c₀⟩ := ‹Nonempty C›
  have hpos : 0 < Fintype.card {q // R.inc q c₀} := by rw [h.1 c₀]; omega
  obtain ⟨⟨q₀, _⟩⟩ := Fintype.card_pos_iff.mp hpos
  obtain ⟨instF, hcard_c⟩ := h.2.1 q₀
  have hle : @Fintype.card {c // R.inc q₀ c} instF ≤ Fintype.card C :=
    @Fintype.card_le_of_injective {c // R.inc q₀ c} C instF _ Subtype.val Subtype.val_injective
  omega

/-- Every nonempty finite cyclic binary system has at least two contents. -/
theorem IsCyclicBinarySystem.two_le_card_content {C Q : Type*} [Fintype Q] [Nonempty C]
    {R : BinarySystem C Q} (h : IsCyclicBinarySystem R) :
    2 ≤ Fintype.card Q := by
  obtain ⟨c₀⟩ := ‹Nonempty C›
  have hle : Fintype.card {q // R.inc q c₀} ≤ Fintype.card Q :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hcard := h.1 c₀
  omega

private def substContext {C Q : Type*} {inc : Q → C → Prop} {q : Q} {c' c : C}
    (hq : inc q c') (hc : c' = c) : {q' // inc q' c} :=
  ⟨q, hc ▸ hq⟩

private def substContent {C Q : Type*} {inc : Q → C → Prop} {q' q : Q} {c : C}
    (hq : inc q' c) (hqeq : q' = q) : {c' // inc q c'} :=
  ⟨c, hqeq ▸ hq⟩

/-- Consistification of a binary system `R` with contexts `C ⊕ Q` and contents
`{p : Q × C // R.inc p.1 p.2}`, given a two-element indexing `connEquiv` of each content
connection. -/
noncomputable def BinarySystem.consistify {C Q : Type*}
    (R : BinarySystem C Q) (connEquiv : ∀ q, {c // R.inc q c} ≃ Bool) :
    BinarySystem (C ⊕ Q) {p : Q × C // R.inc p.1 p.2} where
  inc x d := match d with
    | Sum.inl c => x.1.2 = c
    | Sum.inr q => x.1.1 = q
  instFintypeFiber d := by
    cases d with
    | inl c =>
      exact Fintype.ofEquiv {q // R.inc q c}
        { toFun := fun q ↦ ⟨⟨⟨q.1, c⟩, q.2⟩, rfl⟩
          invFun := fun x ↦ substContext x.1.2 x.2
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨⟨⟨q, c'⟩, hq⟩, hc⟩ ↦ by cases hc; rfl }
    | inr q =>
      exact Fintype.ofEquiv Bool
        { toFun := fun b ↦ ⟨⟨⟨q, ((connEquiv q).symm b).1⟩, ((connEquiv q).symm b).2⟩, rfl⟩
          invFun := fun x ↦ connEquiv q (substContent x.1.2 x.2)
          left_inv := fun b ↦ by simp [substContent]
          right_inv := fun ⟨⟨⟨q', c⟩, hq⟩, hqeq⟩ ↦ by
            cases hqeq
            have hsymm : (connEquiv q').symm (connEquiv q' ⟨c, hq⟩) = ⟨c, hq⟩ :=
              (connEquiv q').symm_apply_apply _
            exact Subtype.ext (Subtype.ext (Prod.ext rfl (congrArg Subtype.val hsymm))) }
  bunch d := match d with
    | Sum.inl c =>
      (R.bunch c).map (fun f x ↦ f (substContext x.1.2 x.2))
    | Sum.inr q =>
      let c₀ := (connEquiv q).symm false
      let c₁ := (connEquiv q).symm true
      (multimaximalCoupling (R.marginal c₀.1 q c₀.2) (R.marginal c₁.1 q c₁.2)).map
        (fun p x ↦ cond (connEquiv q (substContent x.1.2 x.2)) p.2 p.1)

/-- The consistification of any degree-2 binary system is consistently connected. -/
theorem BinarySystem.isConsistentlyConnected_consistify {C Q : Type*} (R : BinarySystem C Q)
    (connEquiv : ∀ q, {c // R.inc q c} ≃ Bool) :
    (R.consistify connEquiv).IsConsistentlyConnected := by
  intro x d₁ d₂ h₁ h₂
  have h1_cases : d₁ = Sum.inl x.1.2 ∨ d₁ = Sum.inr x.1.1 := by
    cases d₁ with
    | inl c => exact Or.inl (congrArg Sum.inl h₁.symm)
    | inr q => exact Or.inr (congrArg Sum.inr h₁.symm)
  have h2_cases : d₂ = Sum.inl x.1.2 ∨ d₂ = Sum.inr x.1.1 := by
    cases d₂ with
    | inl c => exact Or.inl (congrArg Sum.inl h₂.symm)
    | inr q => exact Or.inr (congrArg Sum.inr h₂.symm)
  have h_key : ∀ (h_inl : (R.consistify connEquiv).inc x (Sum.inl x.1.2))
      (h_inr : (R.consistify connEquiv).inc x (Sum.inr x.1.1)),
      (R.consistify connEquiv).marginal (Sum.inl x.1.2) x h_inl =
        (R.consistify connEquiv).marginal (Sum.inr x.1.1) x h_inr := by
    intro h_inl h_inr
    have hinl_rfl : h_inl = rfl := Subsingleton.elim _ _
    have hinr_rfl : h_inr = rfl := Subsingleton.elim _ _
    subst hinl_rfl hinr_rfl
    simp only [BinarySystem.marginal_def, BinarySystem.consistify, PMF.map_comp, Function.comp_def,
      substContext, substContent]
    cases hb : connEquiv x.1.1 ⟨x.1.2, x.2⟩ with
    | false =>
      have h_eq_c0 : (connEquiv x.1.1).symm false = ⟨x.1.2, x.2⟩ :=
        (connEquiv x.1.1).symm_apply_eq.mpr hb.symm
      simp only [Bool.cond_false]
      change R.marginal x.1.2 x.1.1 x.2 =
        (multimaximalCoupling
          (R.marginal ((connEquiv x.1.1).symm false).1 x.1.1 ((connEquiv x.1.1).symm false).2)
          (R.marginal ((connEquiv x.1.1).symm true).1 x.1.1 ((connEquiv x.1.1).symm true).2)).map
          Prod.fst
      rw [multimaximalCoupling_map_fst]
      exact (congrArg (fun u : {c // R.inc x.1.1 c} ↦ R.marginal u.1 x.1.1 u.2) h_eq_c0).symm
    | true =>
      have h_eq_c1 : (connEquiv x.1.1).symm true = ⟨x.1.2, x.2⟩ :=
        (connEquiv x.1.1).symm_apply_eq.mpr hb.symm
      simp only [Bool.cond_true]
      change R.marginal x.1.2 x.1.1 x.2 =
        (multimaximalCoupling
          (R.marginal ((connEquiv x.1.1).symm false).1 x.1.1 ((connEquiv x.1.1).symm false).2)
          (R.marginal ((connEquiv x.1.1).symm true).1 x.1.1 ((connEquiv x.1.1).symm true).2)).map
          Prod.snd
      rw [multimaximalCoupling_map_snd]
      exact (congrArg (fun u : {c // R.inc x.1.1 c} ↦ R.marginal u.1 x.1.1 u.2) h_eq_c1).symm
  rcases h1_cases with rfl | rfl <;> rcases h2_cases with rfl | rfl
  · rfl
  · exact h_key h₁ h₂
  · exact (h_key h₂ h₁).symm
  · rfl

end GeneralSystems

section CyclicSystems

/-- Canonical presentation of a cyclic system of rank `n ≥ 2` indexed by `i : ZMod n`. For each
context `i`, `bunch i : PMF (Bool × Bool)` gives the joint distribution of
`(R_i^i, R_{i ⊕ 1}^i)`. -/
@[ext]
structure CyclicSystem (n : ℕ) [NeZero n] where
  /-- Every cyclic system has rank at least `2` as each context measures two distinct contents. -/
  two_le : 2 ≤ n
  /-- Joint distribution of `(R_i^i, R_{i ⊕ 1}^i)` in context `i : ZMod n`. -/
  bunch : ZMod n → PMF (Bool × Bool)

lemma CyclicSystem.one_ne_zero {n : ℕ} [NeZero n] (R : CyclicSystem n) :
    (1 : ZMod n) ≠ 0 := by
  intro h10
  have hdvd : n ∣ 1 := (ZMod.natCast_eq_zero_iff 1 n).mp (by simpa using h10)
  have hle := Nat.le_of_dvd Nat.one_pos hdvd
  have := R.two_le
  omega

/-- View a canonical rank-`n` cyclic system `R : CyclicSystem n` as a
`BinarySystem (ZMod n) (ZMod n)` with incidence `q = c ∨ q = c + 1`. -/
noncomputable def CyclicSystem.toBinarySystem {n : ℕ} [NeZero n] (R : CyclicSystem n) :
    BinarySystem (ZMod n) (ZMod n) where
  inc q c := q = c ∨ q = c + 1
  instFintypeFiber c :=
    Fintype.ofEquiv Bool
      { toFun := fun b ↦ if b then ⟨c + 1, Or.inr rfl⟩ else ⟨c, Or.inl rfl⟩
        invFun := fun q ↦ decide (q.1 = c + 1)
        left_inv := fun b ↦ by
          cases b
          · simp [R.one_ne_zero]
          · simp
        right_inv := fun ⟨q, hq⟩ ↦ by
          rcases hq with rfl | rfl
          · simp [R.one_ne_zero]
          · simp }
  bunch c :=
    (R.bunch c).map (fun p q ↦ if q.1 = c + 1 then p.2 else p.1)

/-- Every `R : CyclicSystem n` satisfies the abstract three-condition definition
`IsCyclicBinarySystem`. -/
theorem CyclicSystem.isCyclicBinarySystem_toBinarySystem {n : ℕ} [NeZero n] (R : CyclicSystem n) :
    IsCyclicBinarySystem R.toBinarySystem := by
  have h10 : (1 : ZMod n) ≠ 0 := R.one_ne_zero
  have hne_sub : ∀ x : ZMod n, x ≠ x - 1 := fun x hx ↦ h10 (by linear_combination hx)
  refine ⟨?_, ?_, ?_⟩
  · intro c
    let e : Bool ≃ {q // R.toBinarySystem.inc q c} :=
      { toFun := fun b ↦ if b then ⟨c + 1, Or.inr rfl⟩ else ⟨c, Or.inl rfl⟩
        invFun := fun q ↦ decide (q.1 = c + 1)
        left_inv := fun b ↦ by cases b <;> simp [h10]
        right_inv := fun ⟨q, hq⟩ ↦ by rcases hq with rfl | rfl <;> simp [h10] }
    simpa using (Fintype.card_congr e).symm
  · intro q
    let e : Bool ≃ {c // R.toBinarySystem.inc q c} :=
      { toFun := fun b ↦
          if b then ⟨q - 1, Or.inr (sub_add_cancel q 1).symm⟩ else ⟨q, Or.inl rfl⟩
        invFun := fun c ↦ decide (c.1 = q - 1)
        left_inv := fun b ↦ by
          cases b
          · simp [hne_sub q]
          · simp
        right_inv := fun ⟨c, hc⟩ ↦ by
          rcases hc with rfl | hqc
          · simp [hne_sub q]
          · have hcq : c = q - 1 := by linear_combination -hqc
            subst hcq
            simp }
    refine ⟨Fintype.ofEquiv Bool e, ?_⟩
    exact @Fintype.card_congr Bool {c // R.toBinarySystem.inc q c} _ (Fintype.ofEquiv Bool e) e ▸
      Fintype.card_bool
  · intro C' Q' ⟨c₀, hc₀⟩ hCQ hQC
    have hstep : ∀ c ∈ C', c + 1 ∈ C' := fun c hc ↦
      hQC (c + 1) (hCQ c hc (c + 1) (Or.inr rfl)) (c + 1) (Or.inl rfl)
    have hall_nat : ∀ k : ℕ, c₀ + (k : ZMod n) ∈ C' := by
      intro k
      induction k with
      | zero => simpa using hc₀
      | succ k ih =>
        have := hstep (c₀ + (k : ZMod n)) ih
        simpa [Nat.cast_add, add_assoc] using this
    have hC_univ : C' = Set.univ := by
      ext c
      simp only [Set.mem_univ, iff_true]
      have h := hall_nat (c - c₀).val
      rwa [ZMod.natCast_zmod_val, add_sub_cancel] at h
    refine ⟨hC_univ, ?_⟩
    ext q
    simp only [Set.mem_univ, iff_true]
    exact hCQ q (by simp [hC_univ]) q (Or.inl rfl)

/-- Marginal distribution of `R_i^i` (the first variable in context `i`). -/
noncomputable def CyclicSystem.fstMarginal {n : ℕ} [NeZero n] (R : CyclicSystem n)
    (i : ZMod n) : PMF Bool :=
  (R.bunch i).map Prod.fst

/-- Marginal distribution of `R_{i ⊕ 1}^i` (the second variable in context `i`). -/
noncomputable def CyclicSystem.sndMarginal {n : ℕ} [NeZero n] (R : CyclicSystem n)
    (i : ZMod n) : PMF Bool :=
  (R.bunch i).map Prod.snd

lemma CyclicSystem.fstMarginal_def {n : ℕ} [NeZero n] (R : CyclicSystem n) (i : ZMod n) :
    R.fstMarginal i = (R.bunch i).map Prod.fst := by rfl

lemma CyclicSystem.sndMarginal_def {n : ℕ} [NeZero n] (R : CyclicSystem n) (i : ZMod n) :
    R.sndMarginal i = (R.bunch i).map Prod.snd := by rfl

@[simp]
lemma CyclicSystem.fstMarginal_apply {n : ℕ} [NeZero n] (R : CyclicSystem n)
    (i : ZMod n) (a : Bool) :
    R.fstMarginal i a = R.bunch i (a, false) + R.bunch i (a, true) := by
  rw [fstMarginal_def, PMF.map_fst_apply_fintype, Fintype.sum_bool, add_comm]

@[simp]
lemma CyclicSystem.sndMarginal_apply {n : ℕ} [NeZero n] (R : CyclicSystem n)
    (i : ZMod n) (b : Bool) :
    R.sndMarginal i b = R.bunch i (false, b) + R.bunch i (true, b) := by
  rw [sndMarginal_def, PMF.map_snd_apply_fintype, Fintype.sum_bool, add_comm]

/-- A canonical cyclic system `R` is *consistently connected* if for every content `i : ZMod n`,
the marginal of `R_i^i` in context `i` equals the marginal of `R_i^{i ⊖ 1}` in context `i ⊖ 1`. -/
def CyclicSystem.IsConsistentlyConnected {n : ℕ} [NeZero n] (R : CyclicSystem n) : Prop :=
  ∀ i : ZMod n, R.fstMarginal i = R.sndMarginal (i - 1)

@[simp]
lemma CyclicSystem.isConsistentlyConnected_iff {n : ℕ} [NeZero n] (R : CyclicSystem n) :
    R.IsConsistentlyConnected ↔ ∀ i : ZMod n, R.fstMarginal i = R.sndMarginal (i - 1) := by
  exact Iff.rfl

/-- Consistent connectedness of `R : CyclicSystem n` agrees with consistent connectedness of its
associated `BinarySystem (ZMod n) (ZMod n)`. -/
theorem CyclicSystem.toBinarySystem_isConsistentlyConnected_iff {n : ℕ} [NeZero n]
    (R : CyclicSystem n) :
    R.toBinarySystem.IsConsistentlyConnected ↔ R.IsConsistentlyConnected := by
  have h10 : (1 : ZMod n) ≠ 0 := R.one_ne_zero
  have hm_eq : ∀ c : ZMod n,
      R.toBinarySystem.marginal c c (Or.inl rfl) = R.fstMarginal c := by
    intro c
    simp [BinarySystem.marginal_def, CyclicSystem.toBinarySystem, CyclicSystem.fstMarginal_def,
      PMF.map_comp, Function.comp_def, h10]
  have hm_succ : ∀ c : ZMod n,
      R.toBinarySystem.marginal c (c + 1) (Or.inr rfl) = R.sndMarginal c := by
    intro c
    simp [BinarySystem.marginal_def, CyclicSystem.toBinarySystem, CyclicSystem.sndMarginal_def,
      PMF.map_comp, Function.comp_def]
  constructor
  · intro h i
    have hq := h i i (i - 1) (Or.inl rfl) (Or.inr (sub_add_cancel i 1).symm)
    have hm_prev :
        R.toBinarySystem.marginal (i - 1) i (Or.inr (sub_add_cancel i 1).symm) =
          R.sndMarginal (i - 1) := by
      simpa [sub_add_cancel] using hm_succ (i - 1)
    rw [← hm_eq i, ← hm_prev]
    exact hq
  · intro h q c₁ c₂ h₁ h₂
    have hval : ∀ c (hc : R.toBinarySystem.inc q c),
        R.toBinarySystem.marginal c q hc = R.fstMarginal q := by
      intro c hc
      rcases hc with rfl | rfl
      · exact hm_eq q
      · rw [hm_succ c]
        simpa [add_sub_cancel_right] using (h (c + 1)).symm
    rw [hval c₁ h₁, hval c₂ h₂]

/-- Multimaximal coupling `T_{q_i} = (T_i^i, T_i^{i ⊖ 1})` for connection `i : ZMod n`. -/
noncomputable def CyclicSystem.connectionCoupling {n : ℕ} [NeZero n] (R : CyclicSystem n)
    (i : ZMod n) : PMF (Bool × Bool) :=
  multimaximalCoupling (R.fstMarginal i) (R.sndMarginal (i - 1))

lemma CyclicSystem.connectionCoupling_def {n : ℕ} [NeZero n] (R : CyclicSystem n) (i : ZMod n) :
    R.connectionCoupling i = multimaximalCoupling (R.fstMarginal i) (R.sndMarginal (i - 1)) := by
  rfl

@[simp]
lemma CyclicSystem.connectionCoupling_apply {n : ℕ} [NeZero n] (R : CyclicSystem n)
    (i : ZMod n) (b : Bool × Bool) :
    R.connectionCoupling i b =
      ENNReal.ofReal (multimaximalWeight (R.fstMarginal i) (R.sndMarginal (i - 1)) b) := by
  simp [connectionCoupling_def]

lemma CyclicSystem.connectionCoupling_toReal_apply {n : ℕ} [NeZero n] (R : CyclicSystem n)
    (i : ZMod n) (b : Bool × Bool) :
    (R.connectionCoupling i b).toReal =
      multimaximalWeight (R.fstMarginal i) (R.sndMarginal (i - 1)) b := by
  rw [connectionCoupling_def, multimaximalCoupling_toReal_apply]

@[simp]
lemma CyclicSystem.connectionCoupling_map_fst {n : ℕ} [NeZero n] (R : CyclicSystem n)
    (i : ZMod n) :
    (R.connectionCoupling i).map Prod.fst = R.fstMarginal i := by
  simp [connectionCoupling_def]

@[simp]
lemma CyclicSystem.connectionCoupling_map_snd {n : ℕ} [NeZero n] (R : CyclicSystem n)
    (i : ZMod n) :
    (R.connectionCoupling i).map Prod.snd = R.sndMarginal (i - 1) := by
  simp [connectionCoupling_def]

/-- Replace both variables `R_{i₀}^{i₀}` and `R_{i₀}^{i₀ ⊖ 1}` of content `i₀` by their binary
negations `1 - R_{i₀}^c` (`!b`). -/
noncomputable def CyclicSystem.flipContent {n : ℕ} [NeZero n] (R : CyclicSystem n)
    (i₀ : ZMod n) : CyclicSystem n where
  two_le := R.two_le
  bunch i :=
    (R.bunch i).map (fun p ↦
      (if i = i₀ then !p.1 else p.1, if i + 1 = i₀ then !p.2 else p.2))

lemma CyclicSystem.flipContent_bunch {n : ℕ} [NeZero n] (R : CyclicSystem n)
    (i₀ i : ZMod n) :
    (R.flipContent i₀).bunch i =
      (R.bunch i).map (fun p ↦
        (if i = i₀ then !p.1 else p.1, if i + 1 = i₀ then !p.2 else p.2)) := by
  rfl

/-- Consistification of a rank-`n` cyclic system as a rank-`2n` cyclic system. Even contexts `2k`
carry `R.bunch k`, and odd contexts `2k + 1` carry the multimaximal coupling of
`(R_{k ⊕ 1}^k, R_{k ⊕ 1}^{k ⊕ 1})`. -/
noncomputable def CyclicSystem.consistify {n : ℕ} [NeZero n] (R : CyclicSystem n) :
    CyclicSystem (2 * n) where
  two_le := by have := R.two_le; omega
  bunch j :=
    if Even j.val then
      R.bunch (j.val / 2 : ℕ)
    else
      let k : ZMod n := (j.val / 2 : ℕ)
      multimaximalCoupling (R.sndMarginal k) (R.fstMarginal (k + 1))

lemma CyclicSystem.consistify_bunch {n : ℕ} [NeZero n] (R : CyclicSystem n)
    (j : ZMod (2 * n)) :
    R.consistify.bunch j =
      if Even j.val then
        R.bunch (j.val / 2 : ℕ)
      else
        multimaximalCoupling (R.sndMarginal (j.val / 2 : ℕ))
          (R.fstMarginal (((j.val / 2 : ℕ) : ZMod n) + 1)) := by
  rfl

private lemma two_mul_ne_one_of_neZero (n : ℕ) [NeZero n] : 2 * n ≠ 1 := by
  have := NeZero.pos n; omega

lemma even_zmod_two_mul_add_one {n : ℕ} [NeZero n] (j : ZMod (2 * n)) :
    Even (j + 1).val ↔ ¬ Even j.val := by
  have h1 : (1 : ZMod (2 * n)).val = 1 :=
    ZMod.val_one'' (two_mul_ne_one_of_neZero n)
  rw [ZMod.val_add, h1]
  by_cases hwrap : j.val + 1 = 2 * n
  · rw [hwrap, Nat.mod_self]
    have hjodd : ¬ Even j.val := by
      have : j.val = 2 * n - 1 := by omega
      rw [this]; intro he; obtain ⟨m, hm⟩ := he; omega
    simp [hjodd]
  · have hlt : j.val + 1 < 2 * n := by
      have := ZMod.val_lt j; omega
    rw [Nat.mod_eq_of_lt hlt, Nat.even_add_one]

lemma div_two_zmod_two_mul_add_one_of_odd {n : ℕ} [NeZero n] (j : ZMod (2 * n))
    (hj : ¬ Even j.val) :
    (((j + 1).val / 2 : ℕ) : ZMod n) = ((j.val / 2 : ℕ) : ZMod n) + 1 := by
  have h1 : (1 : ZMod (2 * n)).val = 1 :=
    ZMod.val_one'' (two_mul_ne_one_of_neZero n)
  rw [ZMod.val_add, h1]
  by_cases hwrap : j.val + 1 = 2 * n
  · rw [hwrap, Nat.mod_self, Nat.zero_div, Nat.cast_zero]
    have hjval : j.val / 2 = n - 1 := by omega
    rw [hjval, Nat.cast_sub (Nat.succ_le_of_lt (NeZero.pos n)), Nat.cast_one,
      ZMod.natCast_self, zero_sub]
    ring
  · have hlt : j.val + 1 < 2 * n := by
      have := ZMod.val_lt j; omega
    rw [Nat.mod_eq_of_lt hlt]
    have hdiv : (j.val + 1) / 2 = j.val / 2 + 1 := by
      rw [Nat.not_even_iff] at hj; omega
    rw [hdiv, Nat.cast_add, Nat.cast_one]

lemma div_two_zmod_two_mul_add_one_of_even {n : ℕ} [NeZero n] (j : ZMod (2 * n))
    (hj : Even j.val) :
    (((j + 1).val / 2 : ℕ) : ZMod n) = ((j.val / 2 : ℕ) : ZMod n) := by
  have h1 : (1 : ZMod (2 * n)).val = 1 :=
    ZMod.val_one'' (two_mul_ne_one_of_neZero n)
  rw [ZMod.val_add, h1]
  have hlt : j.val + 1 < 2 * n := by
    have := ZMod.val_lt j
    obtain ⟨m, hm⟩ := hj
    omega
  rw [Nat.mod_eq_of_lt hlt]
  have hdiv : (j.val + 1) / 2 = j.val / 2 := by
    obtain ⟨m, hm⟩ := hj; omega
  rw [hdiv]

/-- The consistification of any canonical cyclic system is consistently connected. -/
theorem CyclicSystem.isConsistentlyConnected_consistify {n : ℕ} [NeZero n] (R : CyclicSystem n) :
    R.consistify.IsConsistentlyConnected := by
  intro j
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, (sub_add_cancel j 1).symm⟩
  simp only [add_sub_cancel_right, CyclicSystem.fstMarginal_def, CyclicSystem.sndMarginal_def,
    CyclicSystem.consistify_bunch]
  by_cases hi : Even i.val
  · have hi1 : ¬ Even (i + 1).val := by rw [even_zmod_two_mul_add_one]; exact not_not.mpr hi
    simp only [hi, hi1, ↓reduceIte, multimaximalCoupling_map_fst,
      div_two_zmod_two_mul_add_one_of_even i hi]
  · have hi1 : Even (i + 1).val := (even_zmod_two_mul_add_one i).mpr hi
    simp only [hi, hi1, ↓reduceIte, multimaximalCoupling_map_snd,
      div_two_zmod_two_mul_add_one_of_odd i hi]

end CyclicSystems

end Papers.arxiv_2305_16574
