module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahel Torkamani, Javad B. Ebrahimi,
   Parastoo Sadeghi, Rafael G. L. D'Oliveira, Muriel Médard, "Optimal Binary Differential
   Privacy via Graphs", arXiv:2310.20486 (v1), https://arxiv.org/abs/2310.20486. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ColoringBoundary
public import PaperLib.InformationTheory.DifferentialPrivacy.Basic
public import PaperLib.InformationTheory.DifferentialPrivacy.Defs
public import PaperLib.InformationTheory.DifferentialPrivacy.GraphPrivacy
public import PaperLib.InformationTheory.DifferentialPrivacy.SuitablePair

/-!
# Binary Differential Privacy, Reasonable Utilities, and Graph Colorings

This module formalizes the binary query setting, four-inequality $(\varepsilon, \delta)$-DP
equivalence, reasonable and strong reasonable utility functions, global utility optimality,
closed-form shortest-path privacy bounds, and the 22-vertex graph-coloring example from Torkamani,
Ebrahimi, Sadeghi, D'Oliveira, and Médard, *Optimal Binary Differential Privacy via Graphs*
(`arXiv:2310.20486v1`).

## Main declarations

- `Papers.arxiv_2310_20486.BinaryColor`: two-element binary query output space
  $\{\texttt{blue}, \texttt{red}\}$ with complement involution `BinaryColor.other`.
- `Papers.arxiv_2310_20486.isApproxDP_binary_iff`: four-inequality characterization of
  $(\varepsilon, \delta)$-differential privacy for binary mechanisms.
- `Papers.arxiv_2310_20486.dpMechanisms`: subtype $\mathfrak{M}_{\varepsilon, \delta}(V, Q)$
  of $(\varepsilon, \delta)$-differentially private discrete Markov kernels on a graph $G$.
- `Papers.arxiv_2310_20486.IsReasonableUtility`,
  `Papers.arxiv_2310_20486.IsStrongReasonableUtility`,
  `Papers.arxiv_2310_20486.IsGlobalOptimalMechanism`: reasonable utility functions, strong
  reasonable utility functions, and maximal elements under utility dominance.
- `Papers.arxiv_2310_20486.IsGlobalOptimalMechanism.isOptimalDPExtension`,
  `Papers.arxiv_2310_20486.IsOptimalDPExtension.maximize_reasonableUtility`,
  `Papers.arxiv_2310_20486.IsOptimalDPExtension.strictMaximize_strongReasonableUtility`,
  `Papers.arxiv_2310_20486.IsGlobalOptimalMechanism.maximize_reasonableUtility`: optimality
  with respect to every reasonable and strong reasonable utility function.
- `Papers.arxiv_2310_20486.isApproxDP_iff_forall_le_dpUpperBound`: closed-form shortest-path
  upper-bound characterization of binary $(\varepsilon, \delta)$-differential privacy.
- `Papers.arxiv_2310_20486.figOneGraph`, `Papers.arxiv_2310_20486.figOneColoring`,
  `Papers.arxiv_2310_20486.figOneHittingSet`: formalization of the 22-vertex graph coloring
  and boundary-hitting set example.

## Source correspondence

Corresponds to `JSAIT_Running_File.tex` (`arXiv:2310.20486v1`):
- Section II.A: `BinaryColor`, `dpMechanisms` (Definition 1),
  `isApproxDP_binary_iff` (Eqs. (1)–(4)), `IsReasonableUtility`
  (Definition 2), `IsGlobalOptimalMechanism`.
- Section II.B: `figOneGraph`, `figOneColoring`, `figOneHittingSet`
  (Figure 1), `isApproxDP_iff_forall_le_dpUpperBound`
  (Proposition 1 via `InformationTheory.dpUpperBound`).
- Section III.A–III.D: bridges to `SimpleGraph.dist_adj_le_succ`
  (Lemma 2), `InformationTheory.dpUpperFn_eq_of_le` / `dpUpperFn_eq_of_mem_Icc` /
  `dpUpperFn_eq_one_of_le` (Lemma 3), `InformationTheory.dpLowerFn_eq_zero_of_le` /
  `dpLowerFn_eq_of_mem_Icc` / `dpLowerFn_eq_of_le` (Lemma 4),
  `InformationTheory.IsSuitablePair.symm_mem_Icc` (Lemma 5),
  `InformationTheory.isLUPrivate_iff_forall_mem_Icc` (Lemma 6),
  `InformationTheory.IsSuitablePair.iterate_upper_le_one_sub_lower` (Lemma 7),
  `InformationTheory.IsSuitablePair.self_le_iterate_comp` (Lemma 8),
  `InformationTheory.IsSuitablePair.sufficient_of_upper` (Lemma 9), and
  `InformationTheory.isSuitablePair_dp` (Proposition 2).
- Section IV: `IsStrongReasonableUtility` and
  `IsOptimalDPExtension.strictMaximize_strongReasonableUtility`.

## Formalization notes

The clamping and boundary-regime notes for `dpUpperBound` and
`IsSuitablePair.sufficient_of_upper` are detailed in
`PaperLib/InformationTheory/DifferentialPrivacy/SuitablePair.lean` and
`ExamplesAndErrata.lean`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2310_20486

open InformationTheory ProbabilityTheory SimpleGraph

/-! ### Binary Output Space and Four-Inequality DP Equivalence -/

/-- Two-element binary output space $\{\texttt{blue}, \texttt{red}\}$ for binary queries. -/
inductive BinaryColor : Type
  | blue : BinaryColor
  | red : BinaryColor
  deriving DecidableEq, Repr

namespace BinaryColor

/-- Complement involution swapping `blue` and `red`. -/
def other : BinaryColor → BinaryColor
  | blue => red
  | red => blue

/-- Definitional expansion of `BinaryColor.other`. -/
lemma other_def (c : BinaryColor) :
    c.other = match c with | blue => red | red => blue := rfl

@[simp, grind =]
lemma other_blue : blue.other = red := rfl

@[simp, grind =]
lemma other_red : red.other = blue := rfl

@[simp, grind =]
lemma other_other (c : BinaryColor) : c.other.other = c := by
  cases c <;> rfl

lemma other_ne (c : BinaryColor) : c.other ≠ c := by
  cases c <;> decide

instance instFintype : Fintype BinaryColor where
  elems := {blue, red}
  complete := fun c ↦ by cases c <;> simp

@[simp]
lemma card_eq_two : Fintype.card BinaryColor = 2 := rfl

lemma univ_eq : (Finset.univ : Finset BinaryColor) = {blue, red} := rfl

end BinaryColor

private lemma isProbDist_eq_one_sub_of_card_two {Q : Type*} [Fintype Q]
    (hQ : Fintype.card Q = 2) {P : Q → ℝ} (hP : IsProbDist P) {j₀ j₁ : Q} (hne : j₁ ≠ j₀) :
    P j₁ = 1 - P j₀ := by
  classical
  have huniv : (Finset.univ : Finset Q) = {j₀, j₁} := by
    refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
    rw [Finset.card_pair hne.symm]
    exact hQ.le
  have hsum := hP.sum_eq_one
  rw [huniv, Finset.sum_pair hne.symm] at hsum
  linarith

private lemma eq_of_isProbDist_eq_at_card_two {Q : Type*} [Fintype Q]
    (hQ : Fintype.card Q = 2) {P₁ P₂ : Q → ℝ} (h₁ : IsProbDist P₁) (h₂ : IsProbDist P₂)
    {j₀ : Q} (heq : P₁ j₀ = P₂ j₀) : P₁ = P₂ := by
  obtain ⟨j₁, hne⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card Q) j₀
  funext j
  by_cases hj : j = j₀
  · rw [hj, heq]
  · have hj₁ : j = j₁ := by
      classical
      have huniv : (Finset.univ : Finset Q) = {j₀, j₁} := by
        refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
        rw [Finset.card_pair hne.symm]
        exact hQ.le
      have hmem : j ∈ ({j₀, j₁} : Finset Q) := huniv ▸ Finset.mem_univ j
      simpa [hj] using hmem
    rw [hj₁, isProbDist_eq_one_sub_of_card_two hQ h₁ hne,
      isProbDist_eq_one_sub_of_card_two hQ h₂ hne, heq]

/-- For a discrete Markov kernel `M : V → BinaryColor → ℝ` and privacy parameters `ε ≥ 0`,
`δ ≥ 0`, `(ε, δ)`-differential privacy on `G` is equivalent to the four single-color inequalities
across every adjacent pair `G.Adj u v`. -/
theorem isApproxDP_binary_iff {V : Type*} (G : SimpleGraph V) (M : V → BinaryColor → ℝ)
    (hM : IsDiscreteMarkovKernel M) {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    IsApproxDP G.Adj M ε δ ↔
      ∀ ⦃u v : V⦄, G.Adj u v →
        M u .blue ≤ Real.exp ε * M v .blue + δ ∧
        1 - M u .blue ≤ Real.exp ε * (1 - M v .blue) + δ := by
  have hQ : Fintype.card BinaryColor = 2 := BinaryColor.card_eq_two
  rw [← isLUPrivate_dp_iff_isApproxDP hQ G M hM hε hδ, isLUPrivate_iff]
  have hred : ∀ x : V, M x .red = 1 - M x .blue := fun x ↦ by
    have hsum := hM.sum_eq_one x
    rw [BinaryColor.univ_eq, Finset.sum_pair (by decide : BinaryColor.blue ≠ .red)] at hsum
    linarith
  constructor
  · intro hLU u v hadj
    have hvu := hLU hadj.symm
    have hblue := (hvu .blue).2
    have hred_ineq := (hvu .red).2
    rw [hred u, hred v] at hred_ineq
    rw [dpUpperFn_apply] at hblue hred_ineq
    exact ⟨le_trans hblue (min_le_left _ _), le_trans hred_ineq (min_le_left _ _)⟩
  · intro h4 u v hadj j
    have huv := h4 hadj
    have hvu := h4 hadj.symm
    have hblue_v_mem : M v .blue ∈ Set.Icc (0 : ℝ) 1 := ⟨hM.nonneg v .blue, hM.le_one v .blue⟩
    have hexp_pos : 0 < Real.exp ε := Real.exp_pos ε
    have hUblue : M v .blue ≤ dpUpperFn ε δ (M u .blue) := by
      rw [dpUpperFn_apply]
      refine le_min hvu.1 (le_min ?_ hblue_v_mem.2)
      rw [le_div_iff₀ hexp_pos]
      linarith [huv.2]
    have hLblue : dpLowerFn ε δ (M u .blue) ≤ M v .blue := by
      rw [dpLowerFn_apply]
      refine max_le ?_ (max_le ?_ hblue_v_mem.1)
      · linarith [hvu.2]
      · rw [div_le_iff₀ hexp_pos]
        linarith [huv.1]
    cases j with
    | blue => exact ⟨hLblue, hUblue⟩
    | red =>
        rw [hred u, hred v]
        refine ⟨?_, ?_⟩
        · rw [dpLowerFn_eq_one_sub_dpUpperFn, sub_sub_cancel]
          linarith
        · rw [dpLowerFn_eq_one_sub_dpUpperFn] at hLblue
          linarith

/-! ### Mechanism Space, Reasonable Utilities, and Global Optimality -/

/-- The family $\mathfrak{M}_{\varepsilon, \delta}(V, Q)$ of $(\varepsilon, \delta)$-differentially
private discrete Markov kernels on `G`. -/
def dpMechanisms {V : Type*} (Q : Type*) [Fintype Q] (G : SimpleGraph V) (ε δ : ℝ) : Type _ :=
  {M : V → Q → ℝ // IsDiscreteMarkovKernel M ∧ IsApproxDP G.Adj M ε δ}

/-- Unfolding formula for `dpMechanisms`. -/
lemma dpMechanisms_def {V : Type*} (Q : Type*) [Fintype Q] (G : SimpleGraph V) (ε δ : ℝ) :
    dpMechanisms Q G ε δ = {M : V → Q → ℝ // IsDiscreteMarkovKernel M ∧ IsApproxDP G.Adj M ε δ} :=
  rfl

/-- A utility functional `U : dpMechanisms Q G ε δ → ℝ` is reasonable with respect to true
function `T` if whenever `M₁` utility-dominates `M₂` (meaning `M₂.1 v (T v) ≤ M₁.1 v (T v)` for
all `v`), we have `U M₂ ≤ U M₁`. -/
def IsReasonableUtility {V Q : Type*} [Fintype Q] (G : SimpleGraph V) (T : V → Q) (ε δ : ℝ)
    (U : dpMechanisms Q G ε δ → ℝ) : Prop :=
  ∀ ⦃M₁ M₂ : dpMechanisms Q G ε δ⦄, UtilityDominates T M₁.1 M₂.1 → U M₂ ≤ U M₁

/-- Definitional expansion of `IsReasonableUtility`. -/
lemma isReasonableUtility_def {V Q : Type*} [Fintype Q] (G : SimpleGraph V) (T : V → Q)
    (ε δ : ℝ) (U : dpMechanisms Q G ε δ → ℝ) :
    IsReasonableUtility G T ε δ U =
      (∀ ⦃M₁ M₂ : dpMechanisms Q G ε δ⦄, UtilityDominates T M₁.1 M₂.1 → U M₂ ≤ U M₁) := rfl

/-- Logical characterization of `IsReasonableUtility`. -/
@[simp, grind =]
lemma isReasonableUtility_iff {V Q : Type*} [Fintype Q] (G : SimpleGraph V) (T : V → Q)
    (ε δ : ℝ) (U : dpMechanisms Q G ε δ → ℝ) :
    IsReasonableUtility G T ε δ U ↔
      ∀ ⦃M₁ M₂ : dpMechanisms Q G ε δ⦄,
        (∀ v : V, M₂.1 v (T v) ≤ M₁.1 v (T v)) → U M₂ ≤ U M₁ :=
  Iff.rfl

/-- A utility functional `U : dpMechanisms Q G ε δ → ℝ` is strong reasonable with respect to true
function `T` if `U` takes nonnegative values on `dpMechanisms Q G ε δ`, is reasonable, and strictly
increases whenever `M₁` utility-dominates `M₂` with strict inequality at some vertex `x : V`. -/
def IsStrongReasonableUtility {V Q : Type*} [Fintype Q] (G : SimpleGraph V) (T : V → Q)
    (ε δ : ℝ) (U : dpMechanisms Q G ε δ → ℝ) : Prop :=
  (∀ M : dpMechanisms Q G ε δ, 0 ≤ U M) ∧
    IsReasonableUtility G T ε δ U ∧
    ∀ ⦃M₁ M₂ : dpMechanisms Q G ε δ⦄, UtilityDominates T M₁.1 M₂.1 →
      (∃ x : V, M₂.1 x (T x) < M₁.1 x (T x)) → U M₂ < U M₁

/-- Definitional expansion of `IsStrongReasonableUtility`. -/
lemma isStrongReasonableUtility_def {V Q : Type*} [Fintype Q] (G : SimpleGraph V) (T : V → Q)
    (ε δ : ℝ) (U : dpMechanisms Q G ε δ → ℝ) :
    IsStrongReasonableUtility G T ε δ U =
      ((∀ M : dpMechanisms Q G ε δ, 0 ≤ U M) ∧
        IsReasonableUtility G T ε δ U ∧
        ∀ ⦃M₁ M₂ : dpMechanisms Q G ε δ⦄, UtilityDominates T M₁.1 M₂.1 →
          (∃ x : V, M₂.1 x (T x) < M₁.1 x (T x)) → U M₂ < U M₁) := rfl

/-- Logical characterization of `IsStrongReasonableUtility`. -/
@[simp, grind =]
lemma isStrongReasonableUtility_iff {V Q : Type*} [Fintype Q] (G : SimpleGraph V) (T : V → Q)
    (ε δ : ℝ) (U : dpMechanisms Q G ε δ → ℝ) :
    IsStrongReasonableUtility G T ε δ U ↔
      (∀ M : dpMechanisms Q G ε δ, 0 ≤ U M) ∧
        IsReasonableUtility G T ε δ U ∧
        ∀ ⦃M₁ M₂ : dpMechanisms Q G ε δ⦄, UtilityDominates T M₁.1 M₂.1 →
          (∃ x : V, M₂.1 x (T x) < M₁.1 x (T x)) → U M₂ < U M₁ := Iff.rfl

/-- A mechanism `M : V → Q → ℝ` is globally optimal in $\mathfrak{M}_{\varepsilon, \delta}$ with
respect to `G` and `T` if it is an $(\varepsilon, \delta)$-DP Markov kernel that is maximal under
utility dominance (any $(\varepsilon, \delta)$-DP Markov kernel dominating `M` is also dominated
by `M`). -/
def IsGlobalOptimalMechanism {V Q : Type*} [Fintype Q] (G : SimpleGraph V) (T : V → Q)
    (ε δ : ℝ) (M : V → Q → ℝ) : Prop :=
  IsDiscreteMarkovKernel M ∧ IsApproxDP G.Adj M ε δ ∧
    ∀ ⦃M₂ : V → Q → ℝ⦄, IsDiscreteMarkovKernel M₂ → IsApproxDP G.Adj M₂ ε δ →
      UtilityDominates T M₂ M → UtilityDominates T M M₂

/-- Definitional expansion of `IsGlobalOptimalMechanism`. -/
lemma isGlobalOptimalMechanism_def {V Q : Type*} [Fintype Q] (G : SimpleGraph V) (T : V → Q)
    (ε δ : ℝ) (M : V → Q → ℝ) :
    IsGlobalOptimalMechanism G T ε δ M =
      (IsDiscreteMarkovKernel M ∧ IsApproxDP G.Adj M ε δ ∧
        ∀ ⦃M₂ : V → Q → ℝ⦄, IsDiscreteMarkovKernel M₂ → IsApproxDP G.Adj M₂ ε δ →
          UtilityDominates T M₂ M → UtilityDominates T M M₂) := rfl

/-- Logical characterization of `IsGlobalOptimalMechanism`. -/
@[simp, grind =]
lemma isGlobalOptimalMechanism_iff {V Q : Type*} [Fintype Q] (G : SimpleGraph V) (T : V → Q)
    (ε δ : ℝ) (M : V → Q → ℝ) :
    IsGlobalOptimalMechanism G T ε δ M ↔
      IsDiscreteMarkovKernel M ∧ IsApproxDP G.Adj M ε δ ∧
        ∀ ⦃M₂ : V → Q → ℝ⦄, IsDiscreteMarkovKernel M₂ → IsApproxDP G.Adj M₂ ε δ →
          UtilityDominates T M₂ M → UtilityDominates T M M₂ := Iff.rfl

/-- Any globally optimal $(\varepsilon, \delta)$-DP mechanism on a two-color graph is also optimal
among $(\varepsilon, \delta)$-DP extensions of its restriction to any boundary-hitting set `H`. -/
theorem IsGlobalOptimalMechanism.isOptimalDPExtension {V Q : Type*} [Fintype Q]
    (hQ : Fintype.card Q = 2) {G : SimpleGraph V} {T : V → Q}
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    {H : Set V} (hH : G.IsBoundaryHittingSet T H)
    {M : V → Q → ℝ} (hopt : IsGlobalOptimalMechanism G T ε δ M) :
    IsOptimalDPExtension G T ε δ H (restrictKernel M H) M := by
  classical
  refine ⟨hopt.1, hopt.2.1, rfl, fun M₂ hM₂ hDP₂ hres₂ ↦ ?_⟩
  let M_sup : V → Q → ℝ := fun v j ↦
    if M v (T v) ≤ M₂ v (T v) then M₂ v j else M v j
  have hM_sup : IsDiscreteMarkovKernel M_sup := fun v ↦ by
    dsimp [M_sup]
    split_ifs
    · exact hM₂ v
    · exact hopt.1 v
  have hdom_sup_M : UtilityDominates T M_sup M := fun v ↦ by
    dsimp [M_sup]
    split_ifs with h
    · exact h
    · exact le_rfl
  have hdom_sup_M₂ : UtilityDominates T M_sup M₂ := fun v ↦ by
    dsimp [M_sup]
    split_ifs with h
    · exact le_rfl
    · exact le_of_not_ge h
  have hLU := isSuitablePair_dp hε hδ0 hδ1
  have hpriv₁ := (isLUPrivate_dp_iff_isApproxDP hQ G M hopt.1 hε hδ0).mpr hopt.2.1
  have hpriv₂ := (isLUPrivate_dp_iff_isApproxDP hQ G M₂ hM₂ hε hδ0).mpr hDP₂
  have hM_eq_on_H : ∀ {x : V}, x ∈ H → M₂ x = M x := fun {x} hx ↦ by
    funext j
    simpa [restrictKernel_apply] using congr_fun (congr_fun hres₂ ⟨x, hx⟩) j
  have hpriv_sup : IsLUPrivate G (dpLowerFn ε δ) (dpUpperFn ε δ) M_sup := by
    intro u v hadj j
    by_cases hu : u ∈ H
    · have hMu : M₂ u = M u := hM_eq_on_H hu
      have hsup_u : M_sup u = M₂ u := by
        dsimp [M_sup]
        rw [hMu]
        split_ifs <;> rfl
      by_cases hv : M v (T v) ≤ M₂ v (T v)
      · have hsup_v : M_sup v = M₂ v := by simp [M_sup, hv]
        rw [hsup_u, hsup_v]
        exact hpriv₂ hadj j
      · have hsup_u' : M_sup u = M u := by rw [hsup_u, hMu]
        have hsup_v : M_sup v = M v := by simp [M_sup, hv]
        rw [hsup_u', hsup_v]
        exact hpriv₁ hadj j
    · by_cases hv : v ∈ H
      · have hMv : M₂ v = M v := hM_eq_on_H hv
        have hsup_v : M_sup v = M₂ v := by
          dsimp [M_sup]
          rw [hMv]
          split_ifs <;> rfl
        by_cases hu_le : M u (T u) ≤ M₂ u (T u)
        · have hsup_u : M_sup u = M₂ u := by simp [M_sup, hu_le]
          rw [hsup_u, hsup_v]
          exact hpriv₂ hadj j
        · have hsup_u : M_sup u = M u := by simp [M_sup, hu_le]
          have hsup_v' : M_sup v = M v := by rw [hsup_v, hMv]
          rw [hsup_u, hsup_v']
          exact hpriv₁ hadj j
      · have hTuv : T u = T v := by
          by_contra hne_T
          rcases hH hadj hne_T with hu' | hv'
          · exact hu hu'
          · exact hv hv'
        set j₀ : Q := T u
        have hj₀v : T v = j₀ := hTuv.symm
        have hu_mem : M_sup u j₀ ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨(hM_sup u).nonneg j₀, (hM_sup u).le_one j₀⟩
        have hv_mem : M_sup v j₀ ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨(hM_sup v).nonneg j₀, (hM_sup v).le_one j₀⟩
        have hle_u_sup : M u j₀ ≤ M_sup u j₀ := hdom_sup_M u
        have hle_u₂_sup : M₂ u j₀ ≤ M_sup u j₀ := hdom_sup_M₂ u
        have hle_v_sup : M v j₀ ≤ M_sup v j₀ := by
          simpa [j₀, hj₀v] using hdom_sup_M v
        have hle_v₂_sup : M₂ v j₀ ≤ M_sup v j₀ := by
          simpa [j₀, hj₀v] using hdom_sup_M₂ v
        have huv : M_sup v j₀ ≤ (dpUpperFn ε δ)^[1] (M_sup u j₀) := by
          rw [Function.iterate_one]
          by_cases hv_le : M v (T v) ≤ M₂ v (T v)
          · have hsup_v : M_sup v j₀ = M₂ v j₀ := by simp [M_sup, hv_le]
            rw [hsup_v]
            exact le_trans (hpriv₂ hadj j₀).2
              (hLU.mono_right ⟨(hM₂ u).nonneg j₀, (hM₂ u).le_one j₀⟩ hu_mem hle_u₂_sup)
          · have hsup_v : M_sup v j₀ = M v j₀ := by simp [M_sup, hv_le]
            rw [hsup_v]
            exact le_trans (hpriv₁ hadj j₀).2
              (hLU.mono_right ⟨(hopt.1 u).nonneg j₀, (hopt.1 u).le_one j₀⟩ hu_mem hle_u_sup)
        have hvu : M_sup u j₀ ≤ (dpUpperFn ε δ)^[1] (M_sup v j₀) := by
          rw [Function.iterate_one]
          by_cases hu_le : M u (T u) ≤ M₂ u (T u)
          · have hsup_u : M_sup u j₀ = M₂ u j₀ := by simp [M_sup, hu_le]
            rw [hsup_u]
            exact le_trans (hpriv₂ hadj.symm j₀).2
              (hLU.mono_right ⟨(hM₂ v).nonneg j₀, (hM₂ v).le_one j₀⟩ hv_mem hle_v₂_sup)
          · have hsup_u : M_sup u j₀ = M u j₀ := by simp [M_sup, hu_le]
            rw [hsup_u]
            exact le_trans (hpriv₁ hadj.symm j₀).2
              (hLU.mono_right ⟨(hopt.1 v).nonneg j₀, (hopt.1 v).le_one j₀⟩ hv_mem hle_v_sup)
        have hsuff := hLU.sufficient_of_upper hu_mem hv_mem 1 hvu huv
        obtain ⟨j₁, hne⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card Q) j₀
        by_cases hj : j = j₀
        · rw [hj]
          exact ⟨by simpa using hsuff.2.2.2.2.2, by simpa using huv⟩
        · have hj₁ : j = j₁ := by
            have huniv : (Finset.univ : Finset Q) = {j₀, j₁} := by
              refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
              rw [Finset.card_pair hne.symm]
              exact hQ.le
            have hmem : j ∈ ({j₀, j₁} : Finset Q) := huniv ▸ Finset.mem_univ j
            simpa [hj] using hmem
          rw [hj₁, isProbDist_eq_one_sub_of_card_two hQ (hM_sup u) hne,
            isProbDist_eq_one_sub_of_card_two hQ (hM_sup v) hne]
          exact ⟨by simpa using hsuff.1, by simpa using hsuff.2.2.2.1⟩
  have hDP_sup := (isLUPrivate_dp_iff_isApproxDP hQ G M_sup hM_sup hε hδ0).mp hpriv_sup
  have hdom_M_sup := hopt.2.2 hM_sup hDP_sup hdom_sup_M
  exact fun v ↦ le_trans (hdom_sup_M₂ v) (hdom_M_sup v)

/-- Every optimal $(\varepsilon, \delta)$-DP extension `M` of `M'` maximizes every reasonable
utility function among all $(\varepsilon, \delta)$-DP extensions of `M'`. -/
theorem IsOptimalDPExtension.maximize_reasonableUtility {V Q : Type*} [Fintype Q]
    {G : SimpleGraph V} {T : V → Q} {ε δ : ℝ} {H : Set V} {M' : H → Q → ℝ}
    {M : V → Q → ℝ} (hopt : IsOptimalDPExtension G T ε δ H M' M)
    {U : dpMechanisms Q G ε δ → ℝ} (hU : IsReasonableUtility G T ε δ U)
    {M₂ : V → Q → ℝ} (hM₂ : IsDiscreteMarkovKernel M₂) (hDP₂ : IsApproxDP G.Adj M₂ ε δ)
    (hres₂ : restrictKernel M₂ H = M') :
    U ⟨M₂, hM₂, hDP₂⟩ ≤ U ⟨M, hopt.1, hopt.2.1⟩ :=
  hU (hopt.2.2.2 hM₂ hDP₂ hres₂)

/-- On a binary output space, an optimal $(\varepsilon, \delta)$-DP extension `M` of `M'` strictly
maximizes every strong reasonable utility function over every distinct $(\varepsilon, \delta)$-DP
extension `M₂ ≠ M`. -/
theorem IsOptimalDPExtension.strictMaximize_strongReasonableUtility {V Q : Type*} [Fintype Q]
    (hQ : Fintype.card Q = 2) {G : SimpleGraph V} {T : V → Q} {ε δ : ℝ} {H : Set V}
    {M' : H → Q → ℝ} {M : V → Q → ℝ} (hopt : IsOptimalDPExtension G T ε δ H M' M)
    {U : dpMechanisms Q G ε δ → ℝ} (hU : IsStrongReasonableUtility G T ε δ U)
    {M₂ : V → Q → ℝ} (hM₂ : IsDiscreteMarkovKernel M₂) (hDP₂ : IsApproxDP G.Adj M₂ ε δ)
    (hres₂ : restrictKernel M₂ H = M') (hne : M₂ ≠ M) :
    U ⟨M₂, hM₂, hDP₂⟩ < U ⟨M, hopt.1, hopt.2.1⟩ := by
  have hdom : UtilityDominates T M M₂ := hopt.2.2.2 hM₂ hDP₂ hres₂
  refine hU.2.2 (M₁ := ⟨M, hopt.1, hopt.2.1⟩) (M₂ := ⟨M₂, hM₂, hDP₂⟩) hdom ?_
  by_contra hnot
  push Not at hnot
  apply hne
  funext v
  exact eq_of_isProbDist_eq_at_card_two hQ (hM₂ v) (hopt.1 v)
    (le_antisymm (hdom v) (hnot v))

/-- Every globally optimal $(\varepsilon, \delta)$-DP mechanism `M` maximizes every reasonable
utility function over any mechanism in `dpMechanisms Q G ε δ` that dominates `M`. -/
theorem IsGlobalOptimalMechanism.maximize_reasonableUtility {V Q : Type*} [Fintype Q]
    {G : SimpleGraph V} {T : V → Q} {ε δ : ℝ} {M : V → Q → ℝ}
    (hopt : IsGlobalOptimalMechanism G T ε δ M) {U : dpMechanisms Q G ε δ → ℝ}
    (hU : IsReasonableUtility G T ε δ U) {M₂ : V → Q → ℝ}
    (hM₂ : IsDiscreteMarkovKernel M₂) (hDP₂ : IsApproxDP G.Adj M₂ ε δ)
    (hdom : UtilityDominates T M₂ M) :
    U ⟨M₂, hM₂, hDP₂⟩ ≤ U ⟨M, hopt.1, hopt.2.1⟩ :=
  hU (hopt.2.2 hM₂ hDP₂ hdom)

/-! ### Closed-Form Shortest-Path Characterization and Figure 1 Graph -/

/-- Closed-form shortest-path characterization of binary $(\varepsilon, \delta)$-DP on a connected
graph `G`: a discrete Markov kernel `M` is $(\varepsilon, \delta)$-DP if and only if for every
color `j` and every pair of vertices `u, v : V`,
`M v j ≤ dpUpperBound ε δ (G.dist u v) (M u j)`. -/
theorem isApproxDP_iff_forall_le_dpUpperBound {V Q : Type*} [Fintype Q]
    (hQ : Fintype.card Q = 2) {G : SimpleGraph V} (hconn : G.Connected)
    (M : V → Q → ℝ) (hM : IsDiscreteMarkovKernel M)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    IsApproxDP G.Adj M ε δ ↔
      ∀ u v : V, ∀ j : Q, M v j ≤ dpUpperBound ε δ (G.dist u v) (M u j) := by
  have hLU := isSuitablePair_dp hε hδ0 hδ1
  rw [← isLUPrivate_dp_iff_isApproxDP hQ G M hM hε hδ0]
  constructor
  · intro hpriv u v j
    have hmem := (isLUPrivate_iff_forall_mem_Icc hconn hLU hM).mp hpriv u v j
    rw [dpUpperFn_iterate_eq_dpUpperBound hε hδ0 hδ1
      ⟨(hM u).nonneg j, (hM u).le_one j⟩ (G.dist u v)] at hmem
    exact hmem.2
  · intro hbound
    obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card Q)
    rw [isLUPrivate_iff_forall_le_iterate hQ hconn hLU hM j₀]
    intro u v
    rw [dpUpperFn_iterate_eq_dpUpperBound hε hδ0 hδ1
      ⟨(hM u).nonneg j₀, (hM u).le_one j₀⟩ (G.dist u v)]
    exact hbound u v j₀

/-- Distinct-vertex formulation of `isApproxDP_iff_forall_le_dpUpperBound`: a discrete Markov kernel
`M` on a connected graph `G` is $(\varepsilon, \delta)$-DP if and only if for every color `j` and
all distinct vertices `u ≠ v`, `M v j ≤ dpUpperBound ε δ (G.dist u v) (M u j)`. -/
theorem isApproxDP_iff_forall_ne_le_dpUpperBound {V Q : Type*} [Fintype Q]
    (hQ : Fintype.card Q = 2) {G : SimpleGraph V} (hconn : G.Connected)
    (M : V → Q → ℝ) (hM : IsDiscreteMarkovKernel M)
    {ε δ : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    IsApproxDP G.Adj M ε δ ↔
      ∀ ⦃u v : V⦄, u ≠ v → ∀ j : Q, M v j ≤ dpUpperBound ε δ (G.dist u v) (M u j) := by
  rw [isApproxDP_iff_forall_le_dpUpperBound hQ hconn M hM hε hδ0 hδ1]
  refine ⟨fun h u v _ j ↦ h u v j, fun h u v j ↦ ?_⟩
  by_cases huv : u = v
  · subst huv
    rw [G.dist_self, dpUpperBound_zero ε δ ⟨(hM u).nonneg j, (hM u).le_one j⟩]
  · exact h huv j

/-- True binary coloring $T$ on `figOneGraph`: `{a, b, c, g, h, k, l, s, t, u, v}` are `blue`
and `{d, e, f, i, j, m, n, o, p, q, r}` are `red`. -/
def figOneColoring (x : Fin 22) : BinaryColor :=
  if x.1 ∈ ({0, 1, 2, 6, 7, 10, 11, 18, 19, 20, 21} : Finset ℕ) then .blue else .red

/-- Boundary-hitting set $\mathcal{H}_T = \{\ell, h, u, s, t\} = \{11, 7, 20, 18, 19\}$ on
`figOneGraph`. -/
def figOneHittingSet : Set (Fin 22) := {11, 7, 20, 18, 19}

/-- Directed edge list of the 22-vertex dataset graph `figOneGraph` (`a=0` through `v=21`). -/
def figOneEdges : List (Fin 22 × Fin 22) :=
  [(0, 1), (1, 6), (0, 6), (2, 6), (2, 7), (7, 13), (13, 16), (11, 16),
   (10, 11), (12, 16), (13, 14), (9, 14), (5, 9), (4, 5), (4, 9), (3, 9),
   (3, 8), (7, 8), (14, 15), (14, 17), (17, 18), (17, 19), (20, 21), (5, 20)]

/-- Symmetric Boolean adjacency predicate for `figOneGraph`. -/
def figOneAdjBool (u v : Fin 22) : Bool :=
  (u, v) ∈ figOneEdges || (v, u) ∈ figOneEdges

/-- 22-vertex dataset graph on `Fin 22` (`a=0, b=1, c=2, d=3, e=4, f=5, g=6, h=7, i=8, j=9,
k=10, l=11, m=12, n=13, o=14, p=15, q=16, r=17, s=18, t=19, u=20, v=21`). -/
def figOneGraph : SimpleGraph (Fin 22) where
  Adj u v := figOneAdjBool u v = true
  symm := ⟨fun _ _ h ↦ by simpa only [figOneAdjBool, Bool.or_comm] using h⟩
  loopless := ⟨fun u h ↦ by
    have hall : (List.finRange 22).all (fun x ↦ !figOneAdjBool x x) = true := by decide
    have hx := (List.all_eq_true.mp hall) u (List.mem_finRange u)
    simp_all⟩

/-- Decidable adjacency instance for `figOneGraph`. -/
instance instDecidableRelFigOneGraphAdj : DecidableRel figOneGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (figOneAdjBool u v = true))

/-- Characterization of adjacency in `figOneGraph` via `figOneEdges`. -/
lemma figOneGraph_adj_iff (u v : Fin 22) :
    figOneGraph.Adj u v ↔ (u, v) ∈ figOneEdges ∨ (v, u) ∈ figOneEdges := by
  change figOneAdjBool u v = true ↔ _
  simp only [figOneAdjBool, Bool.or_eq_true, decide_eq_true_eq]

private lemma mem_figOneHittingSet_iff (x : Fin 22) :
    x ∈ figOneHittingSet ↔ x.1 ∈ ({11, 7, 20, 18, 19} : Finset ℕ) := by
  simp only [figOneHittingSet, Set.mem_insert_iff, Set.mem_singleton_iff,
    Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
  rfl

/-- `figOneHittingSet = {l, h, u, s, t}` is a boundary-hitting set of `figOneGraph` with respect
to `figOneColoring`. -/
theorem figOneHittingSet_isBoundaryHittingSet :
    figOneGraph.IsBoundaryHittingSet figOneColoring figOneHittingSet := by
  let checkHit : Fin 22 × Fin 22 → Bool := fun e ↦
    decide (figOneColoring e.1 = figOneColoring e.2 ∨
      e.1.1 ∈ ({11, 7, 20, 18, 19} : Finset ℕ) ∨
      e.2.1 ∈ ({11, 7, 20, 18, 19} : Finset ℕ))
  have hall : figOneEdges.all checkHit = true := by decide
  intro u v hadj hT
  rw [figOneGraph_adj_iff] at hadj
  rcases hadj with hmem | hmem
  · have hcheck := List.all_eq_true.mp hall (u, v) hmem
    simp only [checkHit, decide_eq_true_eq] at hcheck
    rcases hcheck with hcol | hu | hv
    · exact False.elim (hT hcol)
    · exact Or.inl ((mem_figOneHittingSet_iff u).mpr hu)
    · exact Or.inr ((mem_figOneHittingSet_iff v).mpr hv)
  · have hcheck := List.all_eq_true.mp hall (v, u) hmem
    simp only [checkHit, decide_eq_true_eq] at hcheck
    rcases hcheck with hcol | hv | hu
    · exact False.elim (hT hcol.symm)
    · exact Or.inr ((mem_figOneHittingSet_iff v).mpr hv)
    · exact Or.inl ((mem_figOneHittingSet_iff u).mpr hu)

/-- The set `{a, l, n, s, t, j, u} = {0, 11, 13, 18, 19, 9, 20}` is not a boundary-hitting set
of `figOneGraph` because it misses the boundary edge `(h, i) = (7, 8)`. -/
theorem not_isBoundaryHittingSet_figOne_miss :
    ¬ figOneGraph.IsBoundaryHittingSet figOneColoring {0, 11, 13, 18, 19, 9, 20} := by
  intro hH
  have hadj : figOneGraph.Adj 7 8 := (figOneGraph_adj_iff 7 8).mpr (by decide)
  have hT : figOneColoring 7 ≠ figOneColoring 8 := by decide
  rcases hH hadj hT with h | h <;> simp at h

private def figOneDistLevel (x : Fin 22) : ℕ :=
  if x.1 ∈ ({0, 1} : Finset ℕ) then 0
  else if x.1 = 6 then 1
  else if x.1 = 2 then 2
  else if x.1 ∈ ({7, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21} : Finset ℕ) then 3
  else if x.1 ∈ ({4, 5, 8, 9} : Finset ℕ) then 4
  else 5

/-- On `figOneGraph`, the shortest-path distance between `a = 0` and `d = 3` equals `5`. -/
theorem figOneGraph_dist_a_d : figOneGraph.dist 0 3 = 5 := by
  have h06 : figOneGraph.Adj 0 6 := (figOneGraph_adj_iff 0 6).mpr (by decide)
  have h62 : figOneGraph.Adj 6 2 := (figOneGraph_adj_iff 6 2).mpr (by decide)
  have h27 : figOneGraph.Adj 2 7 := (figOneGraph_adj_iff 2 7).mpr (by decide)
  have h78 : figOneGraph.Adj 7 8 := (figOneGraph_adj_iff 7 8).mpr (by decide)
  have h83 : figOneGraph.Adj 8 3 := (figOneGraph_adj_iff 8 3).mpr (by decide)
  have hle : figOneGraph.dist 0 3 ≤ 5 := by
    simpa using dist_le
      (Walk.cons h06 (Walk.cons h62 (Walk.cons h27 (Walk.cons h78 (Walk.cons h83 Walk.nil)))))
  have hge : 5 ≤ figOneGraph.dist 0 3 := by
    have hall : figOneEdges.all (fun e ↦
        decide (figOneDistLevel e.2 ≤ figOneDistLevel e.1 + 1 ∧
          figOneDistLevel e.1 ≤ figOneDistLevel e.2 + 1)) = true := by decide
    have hstep : ∀ {u v : Fin 22}, figOneGraph.Adj u v →
        figOneDistLevel v ≤ figOneDistLevel u + 1 := by
      intro u v hadj
      rw [figOneGraph_adj_iff] at hadj
      rcases hadj with hmem | hmem
      · exact (decide_eq_true_eq.mp (List.all_eq_true.mp hall (u, v) hmem)).1
      · exact (decide_eq_true_eq.mp (List.all_eq_true.mp hall (v, u) hmem)).2
    have hwalk : ∀ {u v : Fin 22} (p : figOneGraph.Walk u v),
        figOneDistLevel v ≤ figOneDistLevel u + p.length := by
      intro u v p
      induction p with
      | nil => simp
      | @cons _ w _ hadj q ih =>
          rw [Walk.length_cons]
          have h1 := hstep hadj
          omega
    have hreach : figOneGraph.Reachable 0 3 :=
      ⟨Walk.cons h06 (Walk.cons h62 (Walk.cons h27 (Walk.cons h78 (Walk.cons h83 Walk.nil))))⟩
    obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
    have hw := hwalk p
    rw [hp] at hw
    have h0 : figOneDistLevel 0 = 0 := by decide
    have h3 : figOneDistLevel 3 = 5 := by decide
    omega
  omega

end Papers.arxiv_2310_20486
