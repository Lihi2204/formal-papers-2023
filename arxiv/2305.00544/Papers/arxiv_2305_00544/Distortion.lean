module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Siyao Li and Giuseppe Caire,
"On the State Estimation Error of \"Beam-Pointing\" Channels: The Binary Case",
arXiv:2305.00544 (v1), https://arxiv.org/abs/2305.00544.
Original paper copyright (c) 2023 Siyao Li and Giuseppe Caire, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2305_00544.MinimumDistortion

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Single-Block Distortion Reduction and Multi-Block Decomposition

Single-block causal feedback strategies, candidate transmission-direction sets
$\mathcal{B}_{y^j}(\underline{x}^j)$, posterior distributions, distortion reduction, and
multi-block decomposition of average per-block state estimation distortion $\Delta^{(\ell)}$.

## Main declarations

- `Papers.«arxiv-2305.00544».CausalStrategy`, `Papers.«arxiv-2305.00544».WithinPeakCost`,
  `Papers.«arxiv-2305.00544».WithinRealPeakCost`: single-block causal feedback transmission
  strategies and peak Hamming weight constraints.
- `Papers.«arxiv-2305.00544».causalCondProb`,
  `Papers.«arxiv-2305.00544».singleBlockJointPMF`,
  `Papers.«arxiv-2305.00544».singleBlockXYPMF`,
  `Papers.«arxiv-2305.00544».condOutputProb`: causal conditioning kernel
  $P_{\underline{X}^L \| Y^{L-1}}(\underline{x}^L \| y^{L-1})$, single-block joint
  distributions, and conditional output probability $P_{Y^L \mid \underline{S}}$.
- `Papers.«arxiv-2305.00544».activeBeams`, `Papers.«arxiv-2305.00544».probeSubset`,
  `Papers.«arxiv-2305.00544».indicatorInput`,
  `Papers.«arxiv-2305.00544».prefixCandidateBeams`,
  `Papers.«arxiv-2305.00544».candidateBeams`: explored beam sets $\mathcal{B}_i^e$ and
  surviving candidate direction sets $\mathcal{B}_{y^j}(\underline{x}^j)$ with set-update
  identities.
- `Papers.«arxiv-2305.00544».strategyDistortion`,
  `Papers.«arxiv-2305.00544».sum_singleBlockJointPMF_bayes_eq_strategyDistortion`,
  `Papers.«arxiv-2305.00544».strategyDistortion_le_avgBlockDistortion`: single-block Bayes
  distortion formula and multi-block reduction from $\Delta^{(\ell)}$.

## Source correspondence

Corresponds to Section II (`\label{def:C-Dmax}`), Section III-A
(`\label{sub:minimumdistortion}`, equations `\eqref{eq:joint-xys}`–`\eqref{eq:simplified-D}`),
and Section III-B (equations
`\eqref{eq:transmission-set-update}`–`\eqref{eq:bound-transmission-set}`)
of `ITW2023SL_v3.tex` (`arXiv:2305.00544v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_00544

open scoped BigOperators ENNReal

/-! ### Helper Equivalences and Finite PMF Identities -/

/-- Appends `last` to the end of a length-`n` vector `init`. -/
@[expose] def vecSnoc {β : Type*} {n : ℕ} (init : Fin n → β) (last : β) : Fin (n + 1) → β :=
  Fin.snoc (α := fun _ ↦ β) init last

/-- Evaluates `vecSnoc init last` on an embedded index `i.castSucc`. -/
@[simp]
theorem vecSnoc_castSucc {β : Type*} {n : ℕ} (init : Fin n → β) (last : β) (i : Fin n) :
    vecSnoc init last i.castSucc = init i :=
  Fin.snoc_castSucc (α := fun _ ↦ β) (p := init) (x := last) i

/-- Evaluates `vecSnoc init last` at the final index `Fin.last n`. -/
@[simp]
theorem vecSnoc_last {β : Type*} {n : ℕ} (init : Fin n → β) (last : β) :
    vecSnoc init last (Fin.last n) = last :=
  Fin.snoc_last (α := fun _ ↦ β) (p := init) (x := last)

/-- Reconstructs `f : Fin (n + 1) → β` by appending its last entry to `Fin.init f`. -/
theorem vecSnoc_init_self {β : Type*} {n : ℕ} (f : Fin (n + 1) → β) :
    vecSnoc (Fin.init f) (f (Fin.last n)) = f :=
  Fin.snoc_init_self (α := fun _ ↦ β) f

private def finSnocEquiv (β : Type*) (n : ℕ) : (Fin n → β) × β ≃ (Fin (n + 1) → β) where
  toFun p := vecSnoc p.1 p.2
  invFun f := (Fin.init f, f (Fin.last n))
  left_inv p := Prod.ext (by ext i; exact vecSnoc_castSucc p.1 p.2 i) (vecSnoc_last p.1 p.2)
  right_inv f := vecSnoc_init_self f

/-- Splits a finite sum over `Fin (n + 1) → β` into prefix and last-coordinate sums. -/
theorem sum_fin_succ_eq_snoc {β : Type*} [Fintype β] (n : ℕ)
    (g : (Fin (n + 1) → β) → ℝ) :
    (∑ f : Fin (n + 1) → β, g f) =
      ∑ xInit : Fin n → β, ∑ xLast : β, g (vecSnoc xInit xLast) := by
  rw [← (finSnocEquiv β n).sum_comp, Fintype.sum_prod_type]
  rfl

/-- The real-valued probabilities of a `PMF` over a finite type sum to `1`. -/
theorem pmf_sum_toReal_eq_one {α : Type*} [Fintype α] (p : PMF α) :
    (∑ a : α, (p a).toReal) = 1 := by
  have hsum : (∑ a : α, p a) = 1 := by
    simpa [tsum_fintype] using p.tsum_coe
  have hne : ∀ a ∈ (Finset.univ : Finset α), p a ≠ ⊤ := fun a _ ↦ p.apply_ne_top a
  rw [← ENNReal.toReal_sum hne, hsum, ENNReal.toReal_one]

/-! ### Causal Strategies and Peak Cost Constraints -/

/-- Single-block causal feedback strategy $P(\underline{x}_j \mid \underline{x}^{j-1}, y^{j-1})$
generating channel inputs at channel use `j` from prior block inputs and outputs. -/
abbrev CausalStrategy (M L : ℕ) : Type :=
  (j : Fin L) → (Fin j → InputVec M) → (Fin j → Fin 2) → PMF (InputVec M)

/-- Restricts a causal strategy on `L + 1` channel uses to its first `L` channel uses. -/
@[expose] def CausalStrategy.init {M L : ℕ} (strat : CausalStrategy M (L + 1)) :
    CausalStrategy M L :=
  fun j xPrev yPrev ↦ strat j.castSucc xPrev yPrev

/-- Integer peak Hamming weight constraint $b(\underline{x}_j) \le B$ on every input vector in the
support of a single-block causal strategy `strat`. -/
def WithinPeakCost {M L : ℕ} (strat : CausalStrategy M L) (B : ℕ) : Prop :=
  ∀ (j : Fin L) (xPrev : Fin j → InputVec M) (yPrev : Fin j → Fin 2) (x : InputVec M),
    x ∈ (strat j xPrev yPrev).support → inputCost x ≤ B

/-- Definitional unfolding of `WithinPeakCost`. -/
lemma withinPeakCost_def {M L : ℕ} (strat : CausalStrategy M L) (B : ℕ) :
    WithinPeakCost strat B ↔
      ∀ (j : Fin L) (xPrev : Fin j → InputVec M) (yPrev : Fin j → Fin 2) (x : InputVec M),
        x ∈ (strat j xPrev yPrev).support → inputCost x ≤ B := Iff.rfl

/-- Real-valued peak Hamming weight constraint $b(\underline{x}_j) \le B_{\mathrm{peak}}$ on every
input vector in the support of a single-block causal strategy `strat` (Definition 2). -/
def WithinRealPeakCost {M L : ℕ} (strat : CausalStrategy M L) (B : ℝ) : Prop :=
  ∀ (j : Fin L) (xPrev : Fin j → InputVec M) (yPrev : Fin j → Fin 2) (x : InputVec M),
    x ∈ (strat j xPrev yPrev).support → (inputCost x : ℝ) ≤ B

/-- Definitional unfolding of `WithinRealPeakCost`. -/
lemma withinRealPeakCost_def {M L : ℕ} (strat : CausalStrategy M L) (B : ℝ) :
    WithinRealPeakCost strat B ↔
      ∀ (j : Fin L) (xPrev : Fin j → InputVec M) (yPrev : Fin j → Fin 2) (x : InputVec M),
        x ∈ (strat j xPrev yPrev).support → (inputCost x : ℝ) ≤ B := Iff.rfl

/-- For `0 ≤ B`, a real peak cost constraint `WithinRealPeakCost strat B` is equivalent to the
integer peak cost constraint `WithinPeakCost strat ⌊B⌋₊` since Hamming weights are integers. -/
theorem withinRealPeakCost_iff_natFloor {M L : ℕ} (strat : CausalStrategy M L)
    {B : ℝ} (hB : 0 ≤ B) :
    WithinRealPeakCost strat B ↔ WithinPeakCost strat ⌊B⌋₊ := by
  refine forall₅_congr fun _ _ _ _ _ ↦ ?_
  exact (Nat.le_floor_iff hB).symm

/-- Real-valued peak Hamming weight constraint on a multi-block `GeneralCausalEncoder`. -/
def EncoderWithinRealPeakCost {W : Type*} {M L ℓ : ℕ}
    (enc : GeneralCausalEncoder W M L ℓ) (B : ℝ) : Prop :=
  ∀ (i : Fin ℓ) (j : Fin L) (w : W)
    (past : Fin i → (Fin L → InputVec M) × (Fin L → Fin 2))
    (inBlock : Fin j → InputVec M × Fin 2) (x : InputVec M),
    x ∈ (enc.encode i j w past inBlock).support → (inputCost x : ℝ) ≤ B

/-- Extracts the single-block causal strategy induced by a `GeneralCausalEncoder` on block `i`
given message `w` and realized prior blocks `past`. -/
@[expose] def GeneralCausalEncoder.blockStrategy {W : Type*} {M L ℓ : ℕ}
    (enc : GeneralCausalEncoder W M L ℓ) (w : W) (i : Fin ℓ)
    (past : Fin i → (Fin L → InputVec M) × (Fin L → Fin 2)) : CausalStrategy M L :=
  fun j xPrev yPrev ↦ enc.encode i j w past (fun r ↦ (xPrev r, yPrev r))

/-- Any induced block strategy of a peak-cost-constrained `GeneralCausalEncoder` satisfies
`WithinRealPeakCost`. -/
theorem GeneralCausalEncoder.withinRealPeakCost_blockStrategy {W : Type*} {M L ℓ : ℕ}
    {enc : GeneralCausalEncoder W M L ℓ} {B : ℝ} (henc : EncoderWithinRealPeakCost enc B)
    (w : W) (i : Fin ℓ) (past : Fin i → (Fin L → InputVec M) × (Fin L → Fin 2)) :
    WithinRealPeakCost (enc.blockStrategy w i past) B :=
  fun j xPrev yPrev x hx ↦ henc i j w past (fun r ↦ (xPrev r, yPrev r)) x hx

/-- Restricts a general causal encoder on `ℓ + 1` blocks to its first `ℓ` blocks. -/
@[expose] def GeneralCausalEncoder.init {W : Type*} {M L ℓ : ℕ}
    (enc : GeneralCausalEncoder W M L (ℓ + 1)) : GeneralCausalEncoder W M L ℓ where
  encode i j w past inBlock := enc.encode i.castSucc j w past inBlock

/-! ### Causal Conditioning Kernel and Single-Block Joint Distribution -/

/-- Causal conditioning probability
$P_{\underline{X}^L \| Y^{L-1}}(\underline{x}^L \| y^{L-1}) =
\prod_{j=1}^L P(\underline{x}_j \mid \underline{x}^{j-1}, y^{j-1})$ from
\eqref{def:PX^L||Y^L-1}. -/
@[expose] def causalCondProb {M L : ℕ} (strat : CausalStrategy M L)
    (xSeq : Fin L → InputVec M) (ySeq : Fin L → Fin 2) : ℝ :=
  ∏ j : Fin L,
    (strat j
      (fun r : Fin j ↦ xSeq ⟨r.1, lt_trans r.2 j.2⟩)
      (fun r : Fin j ↦ ySeq ⟨r.1, lt_trans r.2 j.2⟩)
      (xSeq j)).toReal

/-- Definitional unfolding of `causalCondProb`. -/
lemma causalCondProb_def {M L : ℕ} (strat : CausalStrategy M L)
    (xSeq : Fin L → InputVec M) (ySeq : Fin L → Fin 2) :
    causalCondProb strat xSeq ySeq =
      ∏ j : Fin L,
        (strat j
          (fun r : Fin j ↦ xSeq ⟨r.1, lt_trans r.2 j.2⟩)
          (fun r : Fin j ↦ ySeq ⟨r.1, lt_trans r.2 j.2⟩)
          (xSeq j)).toReal := rfl

/-- Non-negativity of `causalCondProb`. -/
@[simp]
theorem causalCondProb_nonneg {M L : ℕ} (strat : CausalStrategy M L)
    (xSeq : Fin L → InputVec M) (ySeq : Fin L → Fin 2) :
    0 ≤ causalCondProb strat xSeq ySeq := by
  rw [causalCondProb_def]
  exact Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- Strict causality of `causalCondProb`: on `L + 1` channel uses, `causalCondProb` depends on
`ySeq` only through its prefix `Fin.init ySeq` ($Y^{L-1}$). -/
theorem causalCondProb_eq_of_init_eq {M L : ℕ} (strat : CausalStrategy M (L + 1))
    (xSeq : Fin (L + 1) → InputVec M) {ySeq ySeq' : Fin (L + 1) → Fin 2}
    (hinit : Fin.init ySeq = Fin.init ySeq') :
    causalCondProb strat xSeq ySeq = causalCondProb strat xSeq ySeq' := by
  simp only [causalCondProb_def]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hy : (fun r : Fin j ↦ ySeq ⟨r.1, lt_trans r.2 j.2⟩) =
      (fun r : Fin j ↦ ySeq' ⟨r.1, lt_trans r.2 j.2⟩) := by
    ext r
    have hr : r.1 < L := lt_of_lt_of_le r.2 (Nat.le_of_lt_succ j.2)
    have hcongr : ySeq ⟨r.1, Nat.lt_succ_of_lt hr⟩ = ySeq' ⟨r.1, Nat.lt_succ_of_lt hr⟩ :=
      congrFun hinit ⟨r.1, hr⟩
    exact congrArg Fin.val hcongr
  rw [hy]

/-- One-step causal factorization of `causalCondProb` under `vecSnoc`. -/
theorem causalCondProb_snoc {M L : ℕ} (strat : CausalStrategy M (L + 1))
    (xInit : Fin L → InputVec M) (xLast : InputVec M) (ySeq : Fin (L + 1) → Fin 2) :
    causalCondProb strat (vecSnoc xInit xLast) ySeq =
      causalCondProb strat.init xInit (Fin.init ySeq) *
        (strat (Fin.last L) xInit (Fin.init ySeq) xLast).toReal := by
  rw [causalCondProb_def, Fin.prod_univ_castSucc, causalCondProb_def]
  have hinit_prod :
      (∏ j : Fin L,
        (strat j.castSucc
          (fun r : Fin j.castSucc ↦ vecSnoc xInit xLast ⟨r.1, lt_trans r.2 j.castSucc.2⟩)
          (fun r : Fin j.castSucc ↦ ySeq ⟨r.1, lt_trans r.2 j.castSucc.2⟩)
          (vecSnoc xInit xLast j.castSucc)).toReal) =
      ∏ j : Fin L,
        (strat.init j
          (fun r : Fin j ↦ xInit ⟨r.1, lt_trans r.2 j.2⟩)
          (fun r : Fin j ↦ Fin.init ySeq ⟨r.1, lt_trans r.2 j.2⟩)
          (xInit j)).toReal := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [vecSnoc_castSucc]
    have hx : (fun r : Fin j.castSucc ↦ vecSnoc xInit xLast ⟨r.1, lt_trans r.2 j.castSucc.2⟩) =
        (fun r : Fin j ↦ xInit ⟨r.1, lt_trans r.2 j.2⟩) := by
      funext r
      exact vecSnoc_castSucc xInit xLast ⟨r.1, lt_trans r.2 j.2⟩
    have hy : (fun r : Fin j.castSucc ↦ ySeq ⟨r.1, lt_trans r.2 j.castSucc.2⟩) =
        (fun r : Fin j ↦ Fin.init ySeq ⟨r.1, lt_trans r.2 j.2⟩) := rfl
    rw [hx, hy]
    rfl
  rw [hinit_prod, vecSnoc_last]
  have hxLast :
      (fun r : Fin (Fin.last L).1 ↦
        vecSnoc xInit xLast ⟨r.1, lt_trans r.2 (Fin.last L).2⟩) = xInit := by
    funext r
    exact vecSnoc_castSucc xInit xLast r
  have hyLast :
      (fun r : Fin (Fin.last L).1 ↦
        ySeq ⟨r.1, lt_trans r.2 (Fin.last L).2⟩) = Fin.init ySeq := rfl
  rw [hxLast, hyLast]

/-- Marginal sum of `causalCondProb strat xSeq ySeq` over all block input sequences `xSeq` equals
`1` for every output sequence `ySeq`. -/
theorem sum_causalCondProb_eq_one {M : ℕ} :
    ∀ {L : ℕ} (strat : CausalStrategy M L) (ySeq : Fin L → Fin 2),
      (∑ xSeq : Fin L → InputVec M, causalCondProb strat xSeq ySeq) = 1
  | 0, strat, ySeq => by
    rw [Finset.univ_unique, Finset.sum_singleton, causalCondProb_def]
    simp
  | L + 1, strat, ySeq => by
    rw [sum_fin_succ_eq_snoc L (fun xSeq ↦ causalCondProb strat xSeq ySeq)]
    simp_rw [causalCondProb_snoc, ← Finset.mul_sum,
      pmf_sum_toReal_eq_one (strat (Fin.last L) _ (Fin.init ySeq)), mul_one]
    exact sum_causalCondProb_eq_one strat.init (Fin.init ySeq)

private def singleBlockTracePMF {M : ℕ} :
    ∀ (L : ℕ), CausalStrategy M L → OneHotState M →
      PMF ((Fin L → InputVec M) × (Fin L → Fin 2))
  | 0, _, _ => PMF.pure (Fin.elim0, Fin.elim0)
  | L + 1, strat, s =>
    (singleBlockTracePMF L strat.init s).bind fun xyPrev ↦
      (strat (Fin.last L) xyPrev.1 xyPrev.2).map fun xLast ↦
        (vecSnoc xyPrev.1 xLast, vecSnoc xyPrev.2 (bbpOutput s xLast))

private lemma toReal_singleBlockTracePMF_apply {M : ℕ} :
    ∀ (L : ℕ) (strat : CausalStrategy M L) (s : OneHotState M)
      (xSeq : Fin L → InputVec M) (ySeq : Fin L → Fin 2),
      (singleBlockTracePMF L strat s (xSeq, ySeq)).toReal =
        causalCondProb strat xSeq ySeq * ∏ j : Fin L, channelTransition (ySeq j) (xSeq j) s
  | 0, strat, s, xSeq, ySeq => by
    have hx : xSeq = Fin.elim0 := Subsingleton.elim xSeq Fin.elim0
    have hy : ySeq = Fin.elim0 := Subsingleton.elim ySeq Fin.elim0
    subst hx; subst hy
    simp [singleBlockTracePMF, causalCondProb_def]
  | L + 1, strat, s, xSeq, ySeq => by
    classical
    rw [singleBlockTracePMF, PMF.bind_apply,
      tsum_eq_single (Fin.init xSeq, Fin.init ySeq)]
    · rw [PMF.map_apply, tsum_eq_single (xSeq (Fin.last L))]
      · have hx : vecSnoc (Fin.init xSeq) (xSeq (Fin.last L)) = xSeq :=
          vecSnoc_init_self xSeq
        by_cases hyLast : ySeq (Fin.last L) = bbpOutput s (xSeq (Fin.last L))
        · have hy : vecSnoc (Fin.init ySeq) (bbpOutput s (xSeq (Fin.last L))) = ySeq := by
            rw [← hyLast]
            exact vecSnoc_init_self ySeq
          have hpair :
              (vecSnoc (Fin.init xSeq) (xSeq (Fin.last L)),
               vecSnoc (Fin.init ySeq) (bbpOutput s (xSeq (Fin.last L)))) = (xSeq, ySeq) :=
            Prod.ext hx hy
          simp only [hpair, ↓reduceIte, ENNReal.toReal_mul]
          rw [toReal_singleBlockTracePMF_apply L strat.init s (Fin.init xSeq) (Fin.init ySeq)]
          have hcond : causalCondProb strat xSeq ySeq =
              causalCondProb strat.init (Fin.init xSeq) (Fin.init ySeq) *
                (strat (Fin.last L) (Fin.init xSeq) (Fin.init ySeq) (xSeq (Fin.last L))).toReal :=
            by
              have hsnoc := causalCondProb_snoc strat (Fin.init xSeq) (xSeq (Fin.last L)) ySeq
              rwa [hx] at hsnoc
          have hchan : channelTransition (ySeq (Fin.last L)) (xSeq (Fin.last L)) s = 1 := by
            rw [channelTransition_def]
            simp [hyLast]
          rw [hcond]
          conv_rhs => rw [Fin.prod_univ_castSucc]
          rw [hchan, mul_one]
          have hinit_chan :
              (∏ j : Fin L, channelTransition (Fin.init ySeq j) (Fin.init xSeq j) s) =
              ∏ j : Fin L, channelTransition (ySeq j.castSucc) (xSeq j.castSucc) s := rfl
          rw [hinit_chan]
          ring
        · have hpair : (xSeq, ySeq) ≠
              (vecSnoc (Fin.init xSeq) (xSeq (Fin.last L)),
               vecSnoc (Fin.init ySeq) (bbpOutput s (xSeq (Fin.last L)))) := by
            intro heq
            apply hyLast
            have h := congrFun (congrArg Prod.snd heq) (Fin.last L)
            simp only [vecSnoc_last] at h
            exact h
          simp only [hpair, ↓reduceIte, mul_zero, ENNReal.toReal_zero]
          have hchan : channelTransition (ySeq (Fin.last L)) (xSeq (Fin.last L)) s = 0 := by
            rw [channelTransition_def]
            simp [Ne.symm hyLast]
          conv_rhs => rw [Fin.prod_univ_castSucc]
          rw [hchan, mul_zero, mul_zero]
      · intro xLast hxLast
        have hne : (xSeq, ySeq) ≠
            (vecSnoc (Fin.init xSeq) xLast,
             vecSnoc (Fin.init ySeq) (bbpOutput s xLast)) := by
          intro heq
          apply hxLast
          have h := congrFun (congrArg Prod.fst heq) (Fin.last L)
          simp only [vecSnoc_last] at h
          exact h.symm
        simp [hne]
    · intro xyPrev hxyPrev
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun xLast ↦ ?_, mul_zero]
      split_ifs with heq
      · exfalso
        apply hxyPrev
        refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
        · have h := congrFun (congrArg Prod.fst heq) i.castSucc
          simp only [vecSnoc_castSucc] at h
          exact h.symm
        · have h := congrFun (congrArg Prod.snd heq) i.castSucc
          simp only [vecSnoc_castSucc] at h
          exact h.symm
      · rfl

/-- Single-block joint probability distribution $P_{\underline{X}^L, \underline{S}, Y^L}$
induced by a causal strategy `strat` and uniform state prior when `0 < M`. -/
def singleBlockJointPMF {M L : ℕ} (hM : 0 < M) (strat : CausalStrategy M L) :
    PMF ((Fin L → InputVec M) × OneHotState M × (Fin L → Fin 2)) :=
  (uniformStatePMF M hM).bind fun s ↦
    (singleBlockTracePMF L strat s).map fun xy ↦ (xy.1, s, xy.2)

/-- Exact product formula for `singleBlockJointPMF` at `(xSeq, s, ySeq)`. -/
theorem toReal_singleBlockJointPMF_apply {M L : ℕ} (hM : 0 < M) (strat : CausalStrategy M L)
    (xSeq : Fin L → InputVec M) (s : OneHotState M) (ySeq : Fin L → Fin 2) :
    (singleBlockJointPMF hM strat (xSeq, s, ySeq)).toReal =
      (1 / (M : ℝ)) * causalCondProb strat xSeq ySeq *
        ∏ j : Fin L, channelTransition (ySeq j) (xSeq j) s := by
  classical
  rw [singleBlockJointPMF, PMF.bind_apply, tsum_eq_single s]
  · rw [PMF.map_apply, tsum_eq_single (xSeq, ySeq)]
    · simp only [↓reduceIte, ENNReal.toReal_mul, toReal_uniformStatePMF,
        toReal_singleBlockTracePMF_apply]
      ring
    · intro xy hxy
      have hne : (xSeq, s, ySeq) ≠ (xy.1, s, xy.2) := by
        intro heq
        apply hxy
        exact Prod.ext (congrArg Prod.fst heq).symm (congrArg (fun z ↦ z.2.2) heq).symm
      simp [hne]
  · intro s' hs'
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun xy ↦ ?_, mul_zero]
    split_ifs with heq
    · exact False.elim (hs' (congrArg (fun z ↦ z.2.1) heq).symm)
    · rfl

/-- Single-block marginal joint distribution $P_{\underline{X}^L, Y^L}$ of inputs and outputs. -/
def singleBlockXYPMF {M L : ℕ} (hM : 0 < M) (strat : CausalStrategy M L) :
    PMF ((Fin L → InputVec M) × (Fin L → Fin 2)) :=
  (singleBlockJointPMF hM strat).map fun z ↦ (z.1, z.2.2)

/-- Marginalization of `singleBlockXYPMF` as a sum over `OneHotState M`. -/
theorem toReal_singleBlockXYPMF_eq_sum {M L : ℕ} (hM : 0 < M) (strat : CausalStrategy M L)
    (xSeq : Fin L → InputVec M) (ySeq : Fin L → Fin 2) :
    (singleBlockXYPMF hM strat (xSeq, ySeq)).toReal =
      ∑ s : OneHotState M, (singleBlockJointPMF hM strat (xSeq, s, ySeq)).toReal := by
  classical
  rw [singleBlockXYPMF, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun z _ ↦ by
    split_ifs
    · exact (singleBlockJointPMF hM strat).apply_ne_top z
    · exact ENNReal.zero_ne_top)]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_eq_single xSeq]
  · rw [Finset.sum_eq_single ySeq]
    · simp
    · intro y' _ hy'
      have hne_pair : (xSeq, ySeq) ≠ (xSeq, y') := fun h ↦ hy' (congrArg Prod.snd h).symm
      simp [hne_pair]
    · intro hy
      exact False.elim (hy (Finset.mem_univ ySeq))
  · intro x' _ hx'
    refine Finset.sum_eq_zero fun y' _ ↦ ?_
    have hne_pair : (xSeq, ySeq) ≠ (x', y') := fun h ↦ hx' (congrArg Prod.fst h).symm
    simp [hne_pair]
  · intro hx
    exact False.elim (hx (Finset.mem_univ xSeq))

/-! ### Active Beam Sets and Candidate Direction Sets -/

/-- Set of beam indices $\mathcal{B}^e(\underline{x}) = \{m \in [M] : x_m = 1\}$ actively
probed by an input vector $\underline{x} \in \{0,1\}^M$. -/
@[expose] def activeBeams {M : ℕ} (x : InputVec M) : Finset (Fin M) :=
  Finset.univ.filter fun m ↦ x m = 1

/-- Membership characterization for `activeBeams`. -/
@[simp, grind =]
theorem mem_activeBeams {M : ℕ} (x : InputVec M) (m : Fin M) :
    m ∈ activeBeams x ↔ x m = 1 := by
  simp [activeBeams]

/-- The cardinality of `activeBeams x` equals `inputCost x`. -/
@[simp, grind =]
theorem card_activeBeams {M : ℕ} (x : InputVec M) :
    (activeBeams x).card = inputCost x := by
  rw [activeBeams, inputCost_def, hammingNorm]
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-- Canonical deterministic subset of cardinality `min k S.card` extracted from `S` by taking
its smallest `k` elements. -/
@[expose] def probeSubset {M : ℕ} (S : Finset (Fin M)) (k : ℕ) : Finset (Fin M) :=
  ((S.sort (· ≤ ·)).take k).toFinset

/-- `probeSubset S k` is always a subset of `S`. -/
theorem probeSubset_subset {M : ℕ} (S : Finset (Fin M)) (k : ℕ) :
    probeSubset S k ⊆ S := by
  intro m hm
  rw [probeSubset, List.mem_toFinset] at hm
  exact (S.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hm)

/-- When `k ≤ S.card`, `probeSubset S k` has exact cardinality `k`. -/
theorem card_probeSubset_of_le {M : ℕ} (S : Finset (Fin M)) {k : ℕ} (hk : k ≤ S.card) :
    (probeSubset S k).card = k := by
  have hnd : ((S.sort (· ≤ ·)).take k).Nodup := (S.sort_nodup (· ≤ ·)).take
  rw [probeSubset, List.toFinset_card_of_nodup hnd, List.length_take, S.length_sort,
    Nat.min_eq_left hk]

/-- Binary channel input vector $\underline{x} \in \{0,1\}^M$ probing the beams in `A`. -/
@[expose] def indicatorInput {M : ℕ} (A : Finset (Fin M)) : InputVec M :=
  fun m ↦ if m ∈ A then 1 else 0

/-- The active beams of `indicatorInput A` coincide with `A`. -/
@[simp, grind =]
theorem activeBeams_indicatorInput {M : ℕ} (A : Finset (Fin M)) :
    activeBeams (indicatorInput A) = A := by
  ext m
  rw [mem_activeBeams, indicatorInput]
  split_ifs with hm
  · exact iff_of_true rfl hm
  · exact iff_of_false (by decide) hm

/-- The Hamming weight cost of `indicatorInput A` equals `A.card`. -/
@[simp, grind =]
theorem inputCost_indicatorInput {M : ℕ} (A : Finset (Fin M)) :
    inputCost (indicatorInput A) = A.card := by
  rw [← card_activeBeams, activeBeams_indicatorInput]

/-- Surviving candidate beam set $\mathcal{B}_{y^j}(\underline{x}^j)$ after `j` channel uses:
beam indices `m : Fin M` consistent with all prior outputs `(xSeq r) m = ySeq r` for `r < j`. -/
@[expose] def prefixCandidateBeams {M L : ℕ} (j : ℕ)
    (xSeq : Fin L → InputVec M) (ySeq : Fin L → Fin 2) : Finset (Fin M) :=
  Finset.univ.filter fun m ↦ ∀ r : Fin L, r.1 < j → (xSeq r) m = ySeq r

/-- Membership characterization for `prefixCandidateBeams`. -/
@[simp, grind =]
theorem mem_prefixCandidateBeams {M L : ℕ} (j : ℕ)
    (xSeq : Fin L → InputVec M) (ySeq : Fin L → Fin 2) (m : Fin M) :
    m ∈ prefixCandidateBeams j xSeq ySeq ↔ ∀ r : Fin L, r.1 < j → (xSeq r) m = ySeq r := by
  simp [prefixCandidateBeams]

/-- Initial candidate beam set $\mathcal{B}_{y^0}(\underline{x}^0) = [M]$. -/
@[simp]
theorem prefixCandidateBeams_zero {M L : ℕ}
    (xSeq : Fin L → InputVec M) (ySeq : Fin L → Fin 2) :
    prefixCandidateBeams 0 xSeq ySeq = Finset.univ := by
  ext m
  simp

/-- Surviving candidate beam set $\mathcal{B}_{y^L}(\underline{x}^L)$ at the end of a block of
length `L`. -/
@[expose] def candidateBeams {M L : ℕ}
    (xSeq : Fin L → InputVec M) (ySeq : Fin L → Fin 2) : Finset (Fin M) :=
  Finset.univ.filter fun m ↦ ∀ j : Fin L, (xSeq j) m = ySeq j

/-- Membership characterization for `candidateBeams`. -/
@[simp, grind =]
theorem mem_candidateBeams {M L : ℕ}
    (xSeq : Fin L → InputVec M) (ySeq : Fin L → Fin 2) (m : Fin M) :
    m ∈ candidateBeams xSeq ySeq ↔ ∀ j : Fin L, (xSeq j) m = ySeq j := by
  simp [candidateBeams]

/-- `prefixCandidateBeams L` coincides with `candidateBeams`. -/
@[simp]
theorem prefixCandidateBeams_self {M L : ℕ}
    (xSeq : Fin L → InputVec M) (ySeq : Fin L → Fin 2) :
    prefixCandidateBeams L xSeq ySeq = candidateBeams xSeq ySeq := by
  ext m
  simp only [mem_prefixCandidateBeams, mem_candidateBeams]
  exact ⟨fun h j ↦ h j j.2, fun h j _ ↦ h j⟩

/-- Recursive update of `prefixCandidateBeams` when `ySeq i = 1`:
$\mathcal{B}_{y^{i+1}}(\underline{x}^{i+1}) = \mathcal{B}_{y^i}(\underline{x}^i) \cap
\mathcal{B}_i^e$. -/
theorem prefixCandidateBeams_succ_of_eq_one {M L : ℕ} {i : ℕ} (hi : i < L)
    (xSeq : Fin L → InputVec M) (ySeq : Fin L → Fin 2) (hy : ySeq ⟨i, hi⟩ = 1) :
    prefixCandidateBeams (i + 1) xSeq ySeq =
      prefixCandidateBeams i xSeq ySeq ∩ activeBeams (xSeq ⟨i, hi⟩) := by
  ext m
  simp only [mem_prefixCandidateBeams, Finset.mem_inter, mem_activeBeams]
  constructor
  · intro h
    refine ⟨fun r hr ↦ h r (Nat.lt_succ_of_lt hr), ?_⟩
    rw [← hy]
    exact h ⟨i, hi⟩ (Nat.lt_succ_self i)
  · rintro ⟨hprev, hcur⟩ r hr
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
    · exact hprev r hlt
    · have hr_eq : r = ⟨i, hi⟩ := Fin.ext heq
      rw [hr_eq, hcur, hy]

/-- Recursive update of `prefixCandidateBeams` when `ySeq i = 0`:
$\mathcal{B}_{y^{i+1}}(\underline{x}^{i+1}) = \mathcal{B}_{y^i}(\underline{x}^i) \setminus
\mathcal{B}_i^e$. -/
theorem prefixCandidateBeams_succ_of_eq_zero {M L : ℕ} {i : ℕ} (hi : i < L)
    (xSeq : Fin L → InputVec M) (ySeq : Fin L → Fin 2) (hy : ySeq ⟨i, hi⟩ = 0) :
    prefixCandidateBeams (i + 1) xSeq ySeq =
      prefixCandidateBeams i xSeq ySeq \ activeBeams (xSeq ⟨i, hi⟩) := by
  ext m
  simp only [mem_prefixCandidateBeams, Finset.mem_sdiff, mem_activeBeams]
  constructor
  · intro h
    refine ⟨fun r hr ↦ h r (Nat.lt_succ_of_lt hr), ?_⟩
    have hm := h ⟨i, hi⟩ (Nat.lt_succ_self i)
    rw [hy] at hm
    simp [hm]
  · rintro ⟨hprev, hcur⟩ r hr
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | heq
    · exact hprev r hlt
    · have hr_eq : r = ⟨i, hi⟩ := Fin.ext heq
      rw [hr_eq, hy]
      have hlt2 : (xSeq ⟨i, hi⟩ m).1 < 2 := (xSeq ⟨i, hi⟩ m).isLt
      have hne1 : (xSeq ⟨i, hi⟩ m).1 ≠ 1 := fun h1 ↦ hcur (Fin.ext h1)
      exact Fin.ext (by omega)

/-- Monotonicity of surviving candidate sets:
$\mathcal{B}_{y^{i+1}}(\underline{x}^{i+1}) \subseteq \mathcal{B}_{y^i}(\underline{x}^i)$. -/
theorem prefixCandidateBeams_succ_subset {M L : ℕ} (i : ℕ)
    (xSeq : Fin L → InputVec M) (ySeq : Fin L → Fin 2) :
    prefixCandidateBeams (i + 1) xSeq ySeq ⊆ prefixCandidateBeams i xSeq ySeq := by
  intro m hm
  rw [mem_prefixCandidateBeams] at hm ⊢
  exact fun r hr ↦ hm r (Nat.lt_succ_of_lt hr)

/-- Cardinality update identity \eqref{eq:transmission-set-update} for surviving candidate sets. -/
theorem card_prefixCandidateBeams_succ {M L : ℕ} {i : ℕ} (hi : i < L)
    (xSeq : Fin L → InputVec M) (ySeq : Fin L → Fin 2) :
    ((prefixCandidateBeams (i + 1) xSeq ySeq).card : ℝ) =
      ((ySeq ⟨i, hi⟩).1 : ℝ) *
        ((prefixCandidateBeams i xSeq ySeq ∩ activeBeams (xSeq ⟨i, hi⟩)).card : ℝ) +
      (1 - ((ySeq ⟨i, hi⟩).1 : ℝ)) *
        ((prefixCandidateBeams i xSeq ySeq \ activeBeams (xSeq ⟨i, hi⟩)).card : ℝ) := by
  rcases Fin.exists_fin_two.mp ⟨ySeq ⟨i, hi⟩, rfl⟩ with hy0 | hy1
  · rw [prefixCandidateBeams_succ_of_eq_zero hi xSeq ySeq hy0, hy0]
    simp
  · rw [prefixCandidateBeams_succ_of_eq_one hi xSeq ySeq hy1, hy1]
    simp

/-- Equality case of \eqref{eq:bound-transmission-set}: when
$\mathcal{B}_i^e \subseteq \mathcal{B}_{y^i}(\underline{x}^i)$, the surviving candidate set
cardinality satisfies
$|\mathcal{B}_{y^{i+1}}(\underline{x}^{i+1})| = y_{i+1} |\mathcal{B}_i^e| +
(1 - y_{i+1})(|\mathcal{B}_{y^i}(\underline{x}^i)| - |\mathcal{B}_i^e|)$. -/
theorem card_prefixCandidateBeams_succ_of_subset {M L : ℕ} {i : ℕ} (hi : i < L)
    (xSeq : Fin L → InputVec M) (ySeq : Fin L → Fin 2)
    (hsub : activeBeams (xSeq ⟨i, hi⟩) ⊆ prefixCandidateBeams i xSeq ySeq) :
    ((prefixCandidateBeams (i + 1) xSeq ySeq).card : ℝ) =
      ((ySeq ⟨i, hi⟩).1 : ℝ) * ((activeBeams (xSeq ⟨i, hi⟩)).card : ℝ) +
      (1 - ((ySeq ⟨i, hi⟩).1 : ℝ)) *
        (((prefixCandidateBeams i xSeq ySeq).card : ℝ) -
          ((activeBeams (xSeq ⟨i, hi⟩)).card : ℝ)) := by
  rw [card_prefixCandidateBeams_succ hi xSeq ySeq,
    Finset.inter_eq_right.mpr hsub,
    Finset.card_sdiff_of_subset hsub,
    Nat.cast_sub (Finset.card_le_card hsub)]

/-! ### Joint Likelihoods, Posterior Distribution, and Single-Block Distortion -/

/-- Evaluates the block channel transition product as a candidate-set indicator:
$\prod_{j=1}^L \mathbbm{1}\{\underline{s}^T \underline{x}_j = y_j\} =
\mathbbm{1}\{\underline{s} \in \mathcal{B}_{y^L}(\underline{x}^L)\}$. -/
theorem prod_channelTransition_eq_ite {M L : ℕ}
    (xSeq : Fin L → InputVec M) (ySeq : Fin L → Fin 2) (s : OneHotState M) :
    (∏ j : Fin L, channelTransition (ySeq j) (xSeq j) s) =
      if (oneHotStateEquivFin M).symm s ∈ candidateBeams xSeq ySeq then 1 else 0 := by
  let m : Fin M := (oneHotStateEquivFin M).symm s
  have hs : s = oneHotStateEquivFin M m := (oneHotStateEquivFin M).right_inv s |>.symm
  have hfactor : ∀ j : Fin L,
      channelTransition (ySeq j) (xSeq j) s = if (xSeq j) m = ySeq j then 1 else 0 := by
    intro j
    rw [channelTransition_def, hs, bbpOutput_oneHot]
  simp_rw [hfactor]
  change (∏ j : Fin L, if (xSeq j) m = ySeq j then (1 : ℝ) else 0) =
    if m ∈ candidateBeams xSeq ySeq then 1 else 0
  by_cases hm : m ∈ candidateBeams xSeq ySeq
  · simp only [hm, ↓reduceIte]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    simp [(mem_candidateBeams xSeq ySeq m).mp hm j]
  · simp only [hm, ↓reduceIte]
    have hex : ∃ j : Fin L, (xSeq j) m ≠ ySeq j := by
      by_contra hall
      push Not at hall
      exact hm ((mem_candidateBeams xSeq ySeq m).mpr hall)
    obtain ⟨j₀, hj₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])

/-- Summing the channel transition product over all one-hot states yields the candidate set
cardinality $|\mathcal{B}_{y^L}(\underline{x}^L)|$. -/
theorem sum_prod_channelTransition_eq_card {M L : ℕ}
    (xSeq : Fin L → InputVec M) (ySeq : Fin L → Fin 2) :
    (∑ s : OneHotState M, ∏ j : Fin L, channelTransition (ySeq j) (xSeq j) s) =
      ((candidateBeams xSeq ySeq).card : ℝ) := by
  simp_rw [prod_channelTransition_eq_ite]
  rw [Fintype.sum_equiv (oneHotStateEquivFin M).symm _
    (fun m : Fin M ↦ if m ∈ candidateBeams xSeq ySeq then (1 : ℝ) else 0) (fun _ ↦ rfl),
    ← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Exact block joint probability formulas \eqref{eq:joint-xys}–\eqref{eq:PXLYL}:
$$P_{\underline{X}^L, Y^L}(\underline{x}^L, y^L) =
\frac{|\mathcal{B}_{y^L}(\underline{x}^L)|}{M}
P_{\underline{X}^L \| Y^{L-1}}(\underline{x}^L \| y^{L-1}).$$ -/
theorem toReal_singleBlockXYPMF_eq_card_mul {M L : ℕ} (hM : 0 < M)
    (strat : CausalStrategy M L) (xSeq : Fin L → InputVec M) (ySeq : Fin L → Fin 2) :
    (singleBlockXYPMF hM strat (xSeq, ySeq)).toReal =
      ((candidateBeams xSeq ySeq).card : ℝ) / (M : ℝ) * causalCondProb strat xSeq ySeq := by
  rw [toReal_singleBlockXYPMF_eq_sum]
  simp_rw [toReal_singleBlockJointPMF_apply, mul_assoc, ← Finset.mul_sum,
    sum_prod_channelTransition_eq_card]
  ring

/-- Conditional output probability $P_{Y^L \mid \underline{S}}(y^L \mid \underline{s})$
of observing output sequence `ySeq` given channel state `s` under causal strategy `strat`. -/
def condOutputProb {M L : ℕ} (strat : CausalStrategy M L)
    (s : OneHotState M) (ySeq : Fin L → Fin 2) : ℝ :=
  ∑ xSeq : Fin L → InputVec M,
    causalCondProb strat xSeq ySeq * ∏ j : Fin L, channelTransition (ySeq j) (xSeq j) s

/-- Definitional unfolding of `condOutputProb`. -/
lemma condOutputProb_def {M L : ℕ} (strat : CausalStrategy M L)
    (s : OneHotState M) (ySeq : Fin L → Fin 2) :
    condOutputProb strat s ySeq =
      ∑ xSeq : Fin L → InputVec M,
        causalCondProb strat xSeq ySeq * ∏ j : Fin L, channelTransition (ySeq j) (xSeq j) s :=
  condOutputProb.eq_1 strat s ySeq

/-- Non-negativity of `condOutputProb`. -/
@[simp]
theorem condOutputProb_nonneg {M L : ℕ} (strat : CausalStrategy M L)
    (s : OneHotState M) (ySeq : Fin L → Fin 2) :
    0 ≤ condOutputProb strat s ySeq := by
  rw [condOutputProb_def]
  exact Finset.sum_nonneg fun xSeq _ ↦
    mul_nonneg (causalCondProb_nonneg strat xSeq ySeq)
      (Finset.prod_nonneg fun j _ ↦ channelTransition_nonneg (ySeq j) (xSeq j) s)

/-- Relationship between `condOutputProb` and the single-block joint distribution:
$P_{\underline{S}, Y^L}(\underline{s}, y^L) =
\frac{1}{M} P_{Y^L \mid \underline{S}}(y^L \mid \underline{s})$. -/
theorem sum_singleBlockJointPMF_eq_div_mul_condOutputProb {M L : ℕ} (hM : 0 < M)
    (strat : CausalStrategy M L) (s : OneHotState M) (ySeq : Fin L → Fin 2) :
    (∑ xSeq : Fin L → InputVec M, (singleBlockJointPMF hM strat (xSeq, s, ySeq)).toReal) =
      (1 / (M : ℝ)) * condOutputProb strat s ySeq := by
  rw [condOutputProb_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun xSeq _ ↦ ?_
  rw [toReal_singleBlockJointPMF_apply, mul_assoc]

/-- Normalization denominator of `posteriorStateNumerator` equals
$|\mathcal{B}_{y^L}(\underline{x}^L)| / M$. -/
theorem sum_posteriorStateNumerator_eq_card_div {M L : ℕ}
    (xSeq : Fin L → InputVec M) (ySeq : Fin L → Fin 2) :
    (∑ s : OneHotState M, posteriorStateNumerator M L xSeq ySeq s) =
      ((candidateBeams xSeq ySeq).card : ℝ) / (M : ℝ) := by
  simp_rw [posteriorStateNumerator_def, ← Finset.mul_sum, sum_prod_channelTransition_eq_card]
  ring

/-- Posterior state distribution \eqref{eq:hat-s-prob}: when `0 < M` and
`0 < (candidateBeams xSeq ySeq).card`, the posterior `posteriorStatePMF M L xSeq ySeq` is uniform
on `candidateBeams xSeq ySeq` and zero outside. -/
theorem posteriorStatePMF_eq_uniform_on_candidateBeams {M L : ℕ} (hM : 0 < M)
    {xSeq : Fin L → InputVec M} {ySeq : Fin L → Fin 2}
    (hc : 0 < (candidateBeams xSeq ySeq).card) (s : OneHotState M) :
    posteriorStatePMF M L xSeq ySeq s =
      if (oneHotStateEquivFin M).symm s ∈ candidateBeams xSeq ySeq then
        1 / ((candidateBeams xSeq ySeq).card : ℝ)
      else 0 := by
  rw [posteriorStatePMF_def, posteriorStateNumerator_def,
    sum_posteriorStateNumerator_eq_card_div, prod_channelTransition_eq_ite]
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hc_ne : ((candidateBeams xSeq ySeq).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  split_ifs
  · field_simp [hM_ne, hc_ne]
  · simp

private lemma sum_posteriorStatePMF_eq_one {M L : ℕ} (hM : 0 < M)
    {xSeq : Fin L → InputVec M} {ySeq : Fin L → Fin 2}
    (hc : 0 < (candidateBeams xSeq ySeq).card) :
    (∑ s : OneHotState M, posteriorStatePMF M L xSeq ySeq s) = 1 := by
  simp_rw [posteriorStatePMF_eq_uniform_on_candidateBeams hM hc]
  rw [Fintype.sum_equiv (oneHotStateEquivFin M).symm _
    (fun m : Fin M ↦
      if m ∈ candidateBeams xSeq ySeq then 1 / ((candidateBeams xSeq ySeq).card : ℝ) else 0)
    (fun _ ↦ rfl),
    ← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul]
  have hc_ne : ((candidateBeams xSeq ySeq).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
  exact mul_one_div_cancel hc_ne

private lemma bayesStepEstimator_expected_dist {M L : ℕ} (hM : 0 < M) [NeZero M]
    (xSeq : Fin L → InputVec M) (ySeq : Fin L → Fin 2) :
    ((candidateBeams xSeq ySeq).card : ℝ) *
      (∑ s : OneHotState M,
        posteriorStatePMF M L xSeq ySeq s *
          hammingOneHotDist s (bayesStepEstimator M L hammingOneHotDist xSeq ySeq)) =
      2 * max 0 (((candidateBeams xSeq ySeq).card : ℝ) - 1) := by
  by_cases hc : (candidateBeams xSeq ySeq).card = 0
  · rw [hc]
    norm_num
  · have hc_pos : 0 < (candidateBeams xSeq ySeq).card := Nat.pos_of_ne_zero hc
    have hc_ne : ((candidateBeams xSeq ySeq).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc
    have hcard_ge : (1 : ℝ) ≤ ((candidateBeams xSeq ySeq).card : ℝ) := by exact_mod_cast hc_pos
    have hmax : max 0 (((candidateBeams xSeq ySeq).card : ℝ) - 1) =
        ((candidateBeams xSeq ySeq).card : ℝ) - 1 := max_eq_right (by linarith)
    rw [hmax]
    have heval : ∀ u : OneHotState M,
        (∑ s : OneHotState M, posteriorStatePMF M L xSeq ySeq s * hammingOneHotDist s u) =
          2 * (1 - posteriorStatePMF M L xSeq ySeq u) := by
      intro u
      have hite : ∀ s : OneHotState M,
          posteriorStatePMF M L xSeq ySeq s * hammingOneHotDist s u =
            2 * posteriorStatePMF M L xSeq ySeq s -
              if s = u then 2 * posteriorStatePMF M L xSeq ySeq u else 0 := by
        intro s
        rw [hammingOneHotDist_eq_ite]
        split_ifs with hsu
        · subst hsu
          ring
        · ring
      simp_rw [hite]
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Finset.mem_univ u))),
        ← Finset.mul_sum, sum_posteriorStatePMF_eq_one hM hc_pos]
      ring
    have hub :
        (∑ s : OneHotState M,
          posteriorStatePMF M L xSeq ySeq s *
            hammingOneHotDist s (bayesStepEstimator M L hammingOneHotDist xSeq ySeq)) ≤
          2 * (1 - 1 / ((candidateBeams xSeq ySeq).card : ℝ)) := by
      obtain ⟨m₀, hm₀⟩ := Finset.card_pos.mp hc_pos
      let u₀ : OneHotState M := oneHotStateEquivFin M m₀
      have hspec := bayesStepEstimator_spec M L hammingOneHotDist xSeq ySeq u₀
      rw [heval u₀, posteriorStatePMF_eq_uniform_on_candidateBeams hM hc_pos u₀] at hspec
      have hu₀_mem : (oneHotStateEquivFin M).symm u₀ ∈ candidateBeams xSeq ySeq := by
        simpa [u₀] using hm₀
      simpa [hu₀_mem] using hspec
    have hlb :
        2 * (1 - 1 / ((candidateBeams xSeq ySeq).card : ℝ)) ≤
          ∑ s : OneHotState M,
            posteriorStatePMF M L xSeq ySeq s *
              hammingOneHotDist s (bayesStepEstimator M L hammingOneHotDist xSeq ySeq) := by
      let uStar := bayesStepEstimator M L hammingOneHotDist xSeq ySeq
      change 2 * (1 - 1 / ((candidateBeams xSeq ySeq).card : ℝ)) ≤
        ∑ s : OneHotState M, posteriorStatePMF M L xSeq ySeq s * hammingOneHotDist s uStar
      rw [heval uStar, posteriorStatePMF_eq_uniform_on_candidateBeams hM hc_pos uStar]
      split_ifs
      · exact le_rfl
      · have hpos_inv : 0 < 1 / ((candidateBeams xSeq ySeq).card : ℝ) := by positivity
        linarith
    have heq :
        (∑ s : OneHotState M,
          posteriorStatePMF M L xSeq ySeq s *
            hammingOneHotDist s (bayesStepEstimator M L hammingOneHotDist xSeq ySeq)) =
          2 * (1 - 1 / ((candidateBeams xSeq ySeq).card : ℝ)) := le_antisymm hub hlb
    rw [heq]
    field_simp [hc_ne]

/-- Simplified single-block expected Hamming distortion formula \eqref{eq:simplified-D}:
$$D(\text{strat}) = \sum_{\underline{x}^L, y^L} P_{\underline{X}^L \| Y^{L-1}}(\underline{x}^L \|
y^{L-1}) \frac{2 [|\mathcal{B}_{y^L}(\underline{x}^L)| - 1]^+}{M}.$$ -/
@[expose] def strategyDistortion {M L : ℕ} (_hM : 0 < M) (strat : CausalStrategy M L) : ℝ :=
  ∑ xSeq : Fin L → InputVec M, ∑ ySeq : Fin L → Fin 2,
    causalCondProb strat xSeq ySeq *
      (2 * max 0 (((candidateBeams xSeq ySeq).card : ℝ) - 1) / (M : ℝ))

/-- Definitional unfolding of `strategyDistortion`. -/
lemma strategyDistortion_def {M L : ℕ} (hM : 0 < M) (strat : CausalStrategy M L) :
    strategyDistortion hM strat =
      ∑ xSeq : Fin L → InputVec M, ∑ ySeq : Fin L → Fin 2,
        causalCondProb strat xSeq ySeq *
          (2 * max 0 (((candidateBeams xSeq ySeq).card : ℝ) - 1) / (M : ℝ)) := rfl

/-- Exact single-block distortion identity
\eqref{eq:condition-on-each-i-det}–\eqref{eq:simplified-D}: the single-block expected Hamming
distortion achieved by the Bayes-optimal estimator `bayesStepEstimator M L hammingOneHotDist`
equals `strategyDistortion hM strat`. -/
theorem sum_singleBlockJointPMF_bayes_eq_strategyDistortion {M L : ℕ} (hM : 0 < M) [NeZero M]
    (strat : CausalStrategy M L) :
    (∑ z, (singleBlockJointPMF hM strat z).toReal *
      hammingOneHotDist z.2.1 (bayesStepEstimator M L hammingOneHotDist z.1 z.2.2)) =
      strategyDistortion hM strat := by
  simp_rw [Fintype.sum_prod_type]
  rw [strategyDistortion_def]
  refine Finset.sum_congr rfl fun xSeq _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ySeq _ ↦ ?_
  by_cases hc : (candidateBeams xSeq ySeq).card = 0
  · have hnum_zero : ∀ s : OneHotState M, posteriorStateNumerator M L xSeq ySeq s = 0 := by
      intro s
      rw [posteriorStateNumerator_def, prod_channelTransition_eq_ite]
      have hnmem : (oneHotStateEquivFin M).symm s ∉ candidateBeams xSeq ySeq := by
        intro hmem
        have hpos : 0 < (candidateBeams xSeq ySeq).card := Finset.card_pos.mpr ⟨_, hmem⟩
        omega
      simp [hnmem]
    have hterm_zero : ∀ s : OneHotState M,
        (singleBlockJointPMF hM strat (xSeq, s, ySeq)).toReal = 0 := by
      intro s
      rw [toReal_singleBlockJointPMF_apply]
      have hnum := hnum_zero s
      rw [posteriorStateNumerator_def] at hnum
      have hprod_zero :
          (1 / (M : ℝ)) * ∏ j : Fin L, channelTransition (ySeq j) (xSeq j) s = 0 := hnum
      calc
        (1 / (M : ℝ)) * causalCondProb strat xSeq ySeq *
            ∏ j : Fin L, channelTransition (ySeq j) (xSeq j) s
          = causalCondProb strat xSeq ySeq *
              ((1 / (M : ℝ)) * ∏ j : Fin L, channelTransition (ySeq j) (xSeq j) s) := by ring
        _ = causalCondProb strat xSeq ySeq * 0 := by rw [hprod_zero]
        _ = 0 := mul_zero _
    simp [hterm_zero, hc]
  · have hc_pos : 0 < (candidateBeams xSeq ySeq).card := Nat.pos_of_ne_zero hc
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have hdenom :
        (∑ s' : OneHotState M, posteriorStateNumerator M L xSeq ySeq s') =
          ((candidateBeams xSeq ySeq).card : ℝ) / (M : ℝ) :=
      sum_posteriorStateNumerator_eq_card_div xSeq ySeq
    have hrew : ∀ s : OneHotState M,
        (singleBlockJointPMF hM strat (xSeq, s, ySeq)).toReal =
          causalCondProb strat xSeq ySeq * (((candidateBeams xSeq ySeq).card : ℝ) / (M : ℝ)) *
            posteriorStatePMF M L xSeq ySeq s := by
      intro s
      rw [toReal_singleBlockJointPMF_apply, posteriorStatePMF_def, hdenom,
        posteriorStateNumerator_def]
      have hprod :
          (1 / (M : ℝ)) * ∏ j : Fin L, channelTransition (ySeq j) (xSeq j) s =
          (((candidateBeams xSeq ySeq).card : ℝ) / (M : ℝ)) *
            (((1 / (M : ℝ)) * ∏ j : Fin L, channelTransition (ySeq j) (xSeq j) s) /
              (((candidateBeams xSeq ySeq).card : ℝ) / (M : ℝ))) := by
        have hc_ne : ((candidateBeams xSeq ySeq).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc
        field_simp [hM_ne, hc_ne]
      calc
        (1 / (M : ℝ)) * causalCondProb strat xSeq ySeq *
            ∏ j : Fin L, channelTransition (ySeq j) (xSeq j) s
          = causalCondProb strat xSeq ySeq *
              ((1 / (M : ℝ)) * ∏ j : Fin L, channelTransition (ySeq j) (xSeq j) s) := by ring
        _ = causalCondProb strat xSeq ySeq *
              ((((candidateBeams xSeq ySeq).card : ℝ) / (M : ℝ)) *
                (((1 / (M : ℝ)) * ∏ j : Fin L, channelTransition (ySeq j) (xSeq j) s) /
                  (((candidateBeams xSeq ySeq).card : ℝ) / (M : ℝ)))) := by rw [← hprod]
        _ = causalCondProb strat xSeq ySeq * (((candidateBeams xSeq ySeq).card : ℝ) / (M : ℝ)) *
              (((1 / (M : ℝ)) * ∏ j : Fin L, channelTransition (ySeq j) (xSeq j) s) /
                (((candidateBeams xSeq ySeq).card : ℝ) / (M : ℝ))) := by ring
    simp_rw [hrew, mul_assoc, ← Finset.mul_sum]
    have hbayes := bayesStepEstimator_expected_dist hM xSeq ySeq
    calc
      causalCondProb strat xSeq ySeq *
          ((((candidateBeams xSeq ySeq).card : ℝ) / (M : ℝ)) *
            ∑ s : OneHotState M,
              posteriorStatePMF M L xSeq ySeq s *
                hammingOneHotDist s (bayesStepEstimator M L hammingOneHotDist xSeq ySeq))
        = causalCondProb strat xSeq ySeq *
            ((((candidateBeams xSeq ySeq).card : ℝ) *
              ∑ s : OneHotState M,
                posteriorStatePMF M L xSeq ySeq s *
                  hammingOneHotDist s (bayesStepEstimator M L hammingOneHotDist xSeq ySeq)) /
              (M : ℝ)) := by ring
      _ = causalCondProb strat xSeq ySeq *
            (2 * max 0 (((candidateBeams xSeq ySeq).card : ℝ) - 1) / (M : ℝ)) := by rw [hbayes]

/-! ### Multi-Block Reduction -/

/-- Blockwise Markov factorization of `generalJointSystemPMF` under `vecSnoc`. -/
theorem toReal_generalJointSystemPMF_snoc {W : Type*} {M L ℓ : ℕ} (hM : 0 < M)
    (pW : PMF W) (enc : GeneralCausalEncoder W M L (ℓ + 1)) (w : W)
    (xInit : Fin ℓ → Fin L → InputVec M) (xLast : Fin L → InputVec M)
    (sInit : Fin ℓ → OneHotState M) (sLast : OneHotState M)
    (yInit : Fin ℓ → Fin L → Fin 2) (yLast : Fin L → Fin 2) :
    (generalJointSystemPMF hM pW enc
      (w, vecSnoc xInit xLast, vecSnoc sInit sLast, vecSnoc yInit yLast)).toReal =
      (generalJointSystemPMF hM pW enc.init (w, xInit, sInit, yInit)).toReal *
        (singleBlockJointPMF hM
          (enc.blockStrategy w (Fin.last ℓ) (fun r ↦ (xInit r, yInit r)))
          (xLast, sLast, yLast)).toReal := by
  rw [toReal_generalJointSystemPMF_apply, toReal_generalJointSystemPMF_apply,
    toReal_singleBlockJointPMF_apply, Fin.prod_univ_castSucc, causalCondProb_def]
  have hinit :
      (∏ i : Fin ℓ, ((1 / (M : ℝ)) *
        ∏ j : Fin L,
          channelTransition (vecSnoc yInit yLast i.castSucc j)
            (vecSnoc xInit xLast i.castSucc j) (vecSnoc sInit sLast i.castSucc) *
          (enc.encode i.castSucc j w
            (fun r : Fin i.castSucc ↦
              (vecSnoc xInit xLast ⟨r.1, lt_trans r.2 i.castSucc.2⟩,
               vecSnoc yInit yLast ⟨r.1, lt_trans r.2 i.castSucc.2⟩))
            (fun r : Fin j ↦
              (vecSnoc xInit xLast i.castSucc ⟨r.1, lt_trans r.2 j.2⟩,
               vecSnoc yInit yLast i.castSucc ⟨r.1, lt_trans r.2 j.2⟩))
            (vecSnoc xInit xLast i.castSucc j)).toReal)) =
      ∏ i : Fin ℓ, ((1 / (M : ℝ)) *
        ∏ j : Fin L, channelTransition (yInit i j) (xInit i j) (sInit i) *
          (enc.init.encode i j w
            (fun r : Fin i ↦ (xInit ⟨r.1, lt_trans r.2 i.2⟩, yInit ⟨r.1, lt_trans r.2 i.2⟩))
            (fun r : Fin j ↦ (xInit i ⟨r.1, lt_trans r.2 j.2⟩, yInit i ⟨r.1, lt_trans r.2 j.2⟩))
            (xInit i j)).toReal) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [vecSnoc_castSucc, vecSnoc_castSucc, vecSnoc_castSucc]
    have hpast :
        (fun r : Fin i.castSucc ↦
          (vecSnoc xInit xLast ⟨r.1, lt_trans r.2 i.castSucc.2⟩,
           vecSnoc yInit yLast ⟨r.1, lt_trans r.2 i.castSucc.2⟩)) =
        fun r : Fin i ↦ (xInit ⟨r.1, lt_trans r.2 i.2⟩, yInit ⟨r.1, lt_trans r.2 i.2⟩) := by
      funext r
      exact Prod.ext
        (vecSnoc_castSucc xInit xLast ⟨r.1, lt_trans r.2 i.2⟩)
        (vecSnoc_castSucc yInit yLast ⟨r.1, lt_trans r.2 i.2⟩)
    rw [hpast]
    rfl
  have hlast :
      ((1 / (M : ℝ)) *
        ∏ j : Fin L,
          channelTransition (vecSnoc yInit yLast (Fin.last ℓ) j)
            (vecSnoc xInit xLast (Fin.last ℓ) j) (vecSnoc sInit sLast (Fin.last ℓ)) *
          (enc.encode (Fin.last ℓ) j w
            (fun r : Fin (Fin.last ℓ) ↦
              (vecSnoc xInit xLast ⟨r.1, lt_trans r.2 (Fin.last ℓ).2⟩,
               vecSnoc yInit yLast ⟨r.1, lt_trans r.2 (Fin.last ℓ).2⟩))
            (fun r : Fin j ↦
              (vecSnoc xInit xLast (Fin.last ℓ) ⟨r.1, lt_trans r.2 j.2⟩,
               vecSnoc yInit yLast (Fin.last ℓ) ⟨r.1, lt_trans r.2 j.2⟩))
            (vecSnoc xInit xLast (Fin.last ℓ) j)).toReal) =
      (1 / (M : ℝ)) *
        (∏ j : Fin L,
          ((enc.blockStrategy w (Fin.last ℓ) (fun r ↦ (xInit r, yInit r))) j
            (fun r : Fin j ↦ xLast ⟨r.1, lt_trans r.2 j.2⟩)
            (fun r : Fin j ↦ yLast ⟨r.1, lt_trans r.2 j.2⟩)
            (xLast j)).toReal) *
        (∏ j : Fin L, channelTransition (yLast j) (xLast j) sLast) := by
    rw [vecSnoc_last, vecSnoc_last, vecSnoc_last, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hpast :
        (fun r : Fin (Fin.last ℓ) ↦
          (vecSnoc xInit xLast ⟨r.1, lt_trans r.2 (Fin.last ℓ).2⟩,
           vecSnoc yInit yLast ⟨r.1, lt_trans r.2 (Fin.last ℓ).2⟩)) =
        fun r : Fin (Fin.last ℓ) ↦ (xInit r, yInit r) := by
      funext r
      exact Prod.ext
        (vecSnoc_castSucc xInit xLast r)
        (vecSnoc_castSucc yInit yLast r)
    rw [hpast]
    simp only [GeneralCausalEncoder.blockStrategy]
    ring
  rw [hinit, hlast]
  ring

private lemma block_i_bayes_ge {W : Type*} [Fintype W] {M L : ℕ} (hM : 0 < M) [NeZero M] :
    ∀ (ℓ : ℕ) (pW : PMF W) (enc : GeneralCausalEncoder W M L ℓ) (i : Fin ℓ) {D : ℝ},
      (∀ w (past : Fin i → (Fin L → InputVec M) × (Fin L → Fin 2)),
        D ≤ strategyDistortion hM (enc.blockStrategy w i past)) →
      D ≤ ∑ z, (generalJointSystemPMF hM pW enc z).toReal *
        hammingOneHotDist (z.2.2.1 i)
          (bayesBlockEstimator M L ℓ hammingOneHotDist z.2.1 z.2.2.2 i)
  | 0, _, _, i, _, _ => i.elim0
  | ℓ + 1, pW, enc, i, D, hD => by
    simp_rw [Fintype.sum_prod_type, bayesBlockEstimator_apply]
    have hsplit :
        (∑ w : W, ∑ xAll : Fin (ℓ + 1) → Fin L → InputVec M,
          ∑ sAll : Fin (ℓ + 1) → OneHotState M, ∑ yAll : Fin (ℓ + 1) → Fin L → Fin 2,
            (generalJointSystemPMF hM pW enc (w, xAll, sAll, yAll)).toReal *
              hammingOneHotDist (sAll i)
                (bayesStepEstimator M L hammingOneHotDist (xAll i) (yAll i))) =
        ∑ w : W, ∑ xInit : Fin ℓ → Fin L → InputVec M, ∑ sInit : Fin ℓ → OneHotState M,
          ∑ yInit : Fin ℓ → Fin L → Fin 2,
            (generalJointSystemPMF hM pW enc.init (w, xInit, sInit, yInit)).toReal *
              (∑ xLast : Fin L → InputVec M, ∑ sLast : OneHotState M, ∑ yLast : Fin L → Fin 2,
                (singleBlockJointPMF hM
                  (enc.blockStrategy w (Fin.last ℓ) (fun r ↦ (xInit r, yInit r)))
                  (xLast, sLast, yLast)).toReal *
                  hammingOneHotDist ((vecSnoc sInit sLast) i)
                    (bayesStepEstimator M L hammingOneHotDist
                      ((vecSnoc xInit xLast) i) ((vecSnoc yInit yLast) i))) := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [sum_fin_succ_eq_snoc ℓ]
      refine Finset.sum_congr rfl fun xInit _ ↦ ?_
      rw [Finset.sum_comm, sum_fin_succ_eq_snoc ℓ]
      refine Finset.sum_congr rfl fun sInit _ ↦ ?_
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext xLast; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext sLast; rw [Finset.sum_comm]
      simp_rw [sum_fin_succ_eq_snoc ℓ]
      refine Finset.sum_congr rfl fun yInit _ ↦ ?_
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext xLast; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      simp_rw [toReal_generalJointSystemPMF_snoc, mul_assoc, ← Finset.mul_sum]
    rw [hsplit]
    refine Fin.lastCases
      (motive := fun i ↦
        (∀ w (past : Fin i → (Fin L → InputVec M) × (Fin L → Fin 2)),
          D ≤ strategyDistortion hM (enc.blockStrategy w i past)) →
        D ≤ ∑ w : W, ∑ xInit : Fin ℓ → Fin L → InputVec M, ∑ sInit : Fin ℓ → OneHotState M,
          ∑ yInit : Fin ℓ → Fin L → Fin 2,
            (generalJointSystemPMF hM pW enc.init (w, xInit, sInit, yInit)).toReal *
              (∑ xLast : Fin L → InputVec M, ∑ sLast : OneHotState M, ∑ yLast : Fin L → Fin 2,
                (singleBlockJointPMF hM
                  (enc.blockStrategy w (Fin.last ℓ) (fun r ↦ (xInit r, yInit r)))
                  (xLast, sLast, yLast)).toReal *
                  hammingOneHotDist ((vecSnoc sInit sLast) i)
                    (bayesStepEstimator M L hammingOneHotDist
                      ((vecSnoc xInit xLast) i) ((vecSnoc yInit yLast) i))))
      ?_ ?_ i hD
    · intro hD_last
      have hterm : ∀ w xInit sInit yInit,
          (generalJointSystemPMF hM pW enc.init (w, xInit, sInit, yInit)).toReal * D ≤
            (generalJointSystemPMF hM pW enc.init (w, xInit, sInit, yInit)).toReal *
              (∑ xLast : Fin L → InputVec M, ∑ sLast : OneHotState M, ∑ yLast : Fin L → Fin 2,
                (singleBlockJointPMF hM
                  (enc.blockStrategy w (Fin.last ℓ) (fun r ↦ (xInit r, yInit r)))
                  (xLast, sLast, yLast)).toReal *
                  hammingOneHotDist ((vecSnoc sInit sLast) (Fin.last ℓ))
                    (bayesStepEstimator M L hammingOneHotDist
                      ((vecSnoc xInit xLast) (Fin.last ℓ))
                      ((vecSnoc yInit yLast) (Fin.last ℓ)))) := by
        intro w xInit sInit yInit
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        simp_rw [vecSnoc_last]
        have hbayes :
            (∑ xLast : Fin L → InputVec M, ∑ sLast : OneHotState M, ∑ yLast : Fin L → Fin 2,
              (singleBlockJointPMF hM
                (enc.blockStrategy w (Fin.last ℓ) (fun r ↦ (xInit r, yInit r)))
                (xLast, sLast, yLast)).toReal *
                hammingOneHotDist sLast
                  (bayesStepEstimator M L hammingOneHotDist xLast yLast)) =
              strategyDistortion hM
                (enc.blockStrategy w (Fin.last ℓ) (fun r ↦ (xInit r, yInit r))) := by
          simpa [Fintype.sum_prod_type] using
            sum_singleBlockJointPMF_bayes_eq_strategyDistortion hM
              (enc.blockStrategy w (Fin.last ℓ) (fun r ↦ (xInit r, yInit r)))
        rw [hbayes]
        exact hD_last w (fun r ↦ (xInit r, yInit r))
      have htot_one :
          (∑ w : W, ∑ xInit : Fin ℓ → Fin L → InputVec M, ∑ sInit : Fin ℓ → OneHotState M,
            ∑ yInit : Fin ℓ → Fin L → Fin 2,
              (generalJointSystemPMF hM pW enc.init (w, xInit, sInit, yInit)).toReal * D) = D := by
        simp_rw [← Finset.sum_mul]
        have hp_one :
            (∑ w : W, ∑ xInit : Fin ℓ → Fin L → InputVec M, ∑ sInit : Fin ℓ → OneHotState M,
              ∑ yInit : Fin ℓ → Fin L → Fin 2,
                (generalJointSystemPMF hM pW enc.init (w, xInit, sInit, yInit)).toReal) = 1 := by
          simpa [Fintype.sum_prod_type] using
            pmf_sum_toReal_eq_one (generalJointSystemPMF hM pW enc.init)
        rw [hp_one, one_mul]
      calc
        D = _ := htot_one.symm
        _ ≤ _ := Finset.sum_le_sum fun w _ ↦ Finset.sum_le_sum fun xInit _ ↦
            Finset.sum_le_sum fun sInit _ ↦ Finset.sum_le_sum fun yInit _ ↦
              hterm w xInit sInit yInit
    · intro i' hD_cast
      have hinner : ∀ w xInit sInit yInit,
          (generalJointSystemPMF hM pW enc.init (w, xInit, sInit, yInit)).toReal *
            (∑ xLast : Fin L → InputVec M, ∑ sLast : OneHotState M, ∑ yLast : Fin L → Fin 2,
              (singleBlockJointPMF hM
                (enc.blockStrategy w (Fin.last ℓ) (fun r ↦ (xInit r, yInit r)))
                (xLast, sLast, yLast)).toReal *
                hammingOneHotDist ((vecSnoc sInit sLast) i'.castSucc)
                  (bayesStepEstimator M L hammingOneHotDist
                    ((vecSnoc xInit xLast) i'.castSucc)
                    ((vecSnoc yInit yLast) i'.castSucc))) =
          (generalJointSystemPMF hM pW enc.init (w, xInit, sInit, yInit)).toReal *
            hammingOneHotDist (sInit i')
              (bayesStepEstimator M L hammingOneHotDist (xInit i') (yInit i')) := by
        intro w xInit sInit yInit
        simp_rw [vecSnoc_castSucc, ← Finset.sum_mul]
        have hp_one :
            (∑ xLast : Fin L → InputVec M, ∑ sLast : OneHotState M, ∑ yLast : Fin L → Fin 2,
              (singleBlockJointPMF hM
                (enc.blockStrategy w (Fin.last ℓ) (fun r ↦ (xInit r, yInit r)))
                (xLast, sLast, yLast)).toReal) = 1 := by
          simpa [Fintype.sum_prod_type] using pmf_sum_toReal_eq_one
            (singleBlockJointPMF hM
              (enc.blockStrategy w (Fin.last ℓ) (fun r ↦ (xInit r, yInit r))))
        rw [hp_one, one_mul]
      simp_rw [hinner]
      have hD' : ∀ w (past : Fin i' → (Fin L → InputVec M) × (Fin L → Fin 2)),
          D ≤ strategyDistortion hM (enc.init.blockStrategy w i' past) := by
        intro w past
        exact hD_cast w past
      simpa [Fintype.sum_prod_type, bayesBlockEstimator_apply] using
        block_i_bayes_ge hM ℓ pW enc.init i' hD'

/-- Multi-block distortion reduction: if every single-block causal strategy satisfying
`WithinRealPeakCost` has `strategyDistortion` at least `D`, then for any `ℓ > 0`, any message
distribution `pW`, any peak-constrained `GeneralCausalEncoder` `enc`, and any state estimator
`q`, the average per-block distortion $\Delta^{(\ell)}$ is at least `D`. -/
theorem strategyDistortion_le_generalAvgBlockDistortion {W S' : Type*} [Fintype W]
    {M L ℓ : ℕ} (hM : 0 < M) (hℓ : 0 < ℓ) (pW : PMF W)
    (enc : GeneralCausalEncoder W M L ℓ) {B D : ℝ} (henc : EncoderWithinRealPeakCost enc B)
    (hD : ∀ strat : CausalStrategy M L, WithinRealPeakCost strat B →
      D ≤ strategyDistortion hM strat)
    (q : (Fin ℓ → Fin L → InputVec M) → (Fin ℓ → Fin L → Fin 2) → (Fin ℓ → S'))
    (d : OneHotState M → S' → ℝ)
    (hd_eq : ∃ e : S' ≃ OneHotState M, ∀ s s', d s s' = hammingOneHotDist s (e s')) :
    D ≤ generalAvgBlockDistortion hM pW enc d q := by
  have : NeZero M := ⟨hM.ne'⟩
  obtain ⟨e, he⟩ := hd_eq
  let q' : (Fin ℓ → Fin L → InputVec M) → (Fin ℓ → Fin L → Fin 2) → (Fin ℓ → OneHotState M) :=
    fun xAll yAll i ↦ e (q xAll yAll i)
  have hq_eq : generalAvgBlockDistortion hM pW enc d q =
      generalAvgBlockDistortion hM pW enc hammingOneHotDist q' := by
    simp only [generalAvgBlockDistortion_def, he, q']
  rw [hq_eq]
  have hbayes_le :=
    bayesBlockEstimator_minimizes_general_distortion hM pW enc hammingOneHotDist q'
  refine le_trans ?_ hbayes_le
  rw [generalAvgBlockDistortion_def]
  have hblock : ∀ i : Fin ℓ,
      D ≤ ∑ z, (generalJointSystemPMF hM pW enc z).toReal *
        hammingOneHotDist (z.2.2.1 i)
          (bayesBlockEstimator M L ℓ hammingOneHotDist z.2.1 z.2.2.2 i) := by
    intro i
    exact block_i_bayes_ge hM ℓ pW enc i fun w past ↦
      hD (enc.blockStrategy w i past) (enc.withinRealPeakCost_blockStrategy henc w i past)
  have hsum_blocks : (ℓ : ℝ) * D ≤ ∑ i : Fin ℓ,
      ∑ z, (generalJointSystemPMF hM pW enc z).toReal *
        hammingOneHotDist (z.2.2.1 i)
          (bayesBlockEstimator M L ℓ hammingOneHotDist z.2.1 z.2.2.2 i) := by
    calc
      (ℓ : ℝ) * D = ∑ _i : Fin ℓ, D := by simp [nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ hblock i
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  exact (le_div_iff₀ hℓ_pos).mpr (by simpa [mul_comm] using hsum_blocks)

/-- Multi-block distortion reduction for `WithinBlockEncoder`s with one-hot state estimation. -/
theorem strategyDistortion_le_avgBlockDistortion {W : Type*} [Fintype W] {M L ℓ : ℕ}
    (hM : 0 < M) (hℓ : 0 < ℓ) (pW : PMF W) (enc : WithinBlockEncoder W M L ℓ) {B D : ℝ}
    (henc : ∀ i j w yPrev x, x ∈ (enc.encode i j w yPrev).support → (inputCost x : ℝ) ≤ B)
    (hD : ∀ strat : CausalStrategy M L, WithinRealPeakCost strat B →
      D ≤ strategyDistortion hM strat)
    (q : (Fin ℓ → Fin L → InputVec M) → (Fin ℓ → Fin L → Fin 2) → (Fin ℓ → OneHotState M)) :
    D ≤ avgBlockDistortion hM pW enc hammingOneHotDist q := by
  rw [avgBlockDistortion_def]
  exact strategyDistortion_le_generalAvgBlockDistortion hM hℓ pW enc.toGeneral
    (fun i j w _ inBlock x hx ↦ henc i j w (fun r ↦ (inBlock r).2) x hx)
    hD q hammingOneHotDist ⟨Equiv.refl _, fun _ _ ↦ rfl⟩

end Papers.arxiv_2305_00544
