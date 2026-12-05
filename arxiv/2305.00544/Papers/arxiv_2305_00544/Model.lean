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

public import Mathlib.InformationTheory.Hamming
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Binary Beam-Pointing Channel Model with In-Block Memory and Optimal Estimator

System model and blockwise Bayes-optimal state estimator for the binary beam-pointing (BBP)
channel with in-block memory (iBM) of block length $L$ over $\ell$ blocks ($n = \ell L$) and
one-unit delayed noiseless feedback.

## Main declarations

- `Papers.«arxiv-2305.00544».InputVec`, `Papers.«arxiv-2305.00544».inputCost`: binary channel input
  vectors $\underline{x} \in \{0,1\}^M$ and their Hamming weight cost $b(\underline{x})$.
- `Papers.«arxiv-2305.00544».OneHotState`, `Papers.«arxiv-2305.00544».oneHotStateEquivFin`,
  `Papers.«arxiv-2305.00544».hammingDist_oneHotState`: $M$-dimensional one-hot channel state
  vectors $\underline{s} \in \mathcal{S} \subset \{0,1\}^M$ and the $\{0,2\}$-valued Hamming
  distortion.
- `Papers.«arxiv-2305.00544».bbpOutput`,
  `Papers.«arxiv-2305.00544».channelTransition`: inner-product channel law
  $Y_{i,j} = \underline{S}_i^T \underline{X}_{i,j} \in \{0,1\}$.
- `Papers.«arxiv-2305.00544».WithinBlockEncoder`, `Papers.«arxiv-2305.00544».GeneralCausalEncoder`,
  `Papers.«arxiv-2305.00544».jointSystemPMF`, `Papers.«arxiv-2305.00544».avgBlockDistortion`:
  multi-block iBM joint distribution and average per-block distortion $\Delta^{(\ell)}$.
- `Papers.«arxiv-2305.00544».posteriorStatePMF`, `Papers.«arxiv-2305.00544».bayesStepEstimator`,
  `Papers.«arxiv-2305.00544».bayesBlockEstimator`,
  `Papers.«arxiv-2305.00544».bayesBlockEstimator_minimizes_distortion`,
  `Papers.«arxiv-2305.00544».bayesBlockEstimator_minimizes_general_distortion`: blockwise
  Bayes-optimal state estimator $q^\star$ and its distortion optimality over all encoders and
  estimators.

## Source correspondence

Corresponds to Section II (`\label{sec:generalized}`: equations `\eqref{eq:channel-model}`,
`\eqref{eq:joint-distribution}`, Definition 1 `\eqref{eq:hat-S}`–`\eqref{eq:delta-ell}`,
Lemma 1 `\label{lemma-s-star}`, and Hamming cost/distortion `\eqref{eq:d}`) of
`ITW2023SL_v3.tex` (`arXiv:2305.00544v1`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_00544

open scoped BigOperators ENNReal

/-! ### Channel Alphabets, One-Hot States, and Inner-Product Channel Law -/

/-- Binary channel input vector $\underline{x} \in \{0, 1\}^M$ across $M$ quantized directions. -/
abbrev InputVec (M : ℕ) : Type := Fin M → Fin 2

/-- Hamming weight input cost $b(\underline{x}) = \|\underline{x}\|_H$ (number of active beams). -/
@[expose] def inputCost {M : ℕ} (x : InputVec M) : ℕ := hammingNorm x

/-- Definitional unfolding of `inputCost`. -/
lemma inputCost_def {M : ℕ} (x : InputVec M) : inputCost x = hammingNorm x := rfl

/-- The Hamming weight cost of an $M$-dimensional input vector is at most $M$. -/
theorem inputCost_le {M : ℕ} (x : InputVec M) : inputCost x ≤ M := by
  simpa [inputCost_def, Fintype.card_fin] using (hammingNorm_le_card_fintype (x := x))

/-- An $M$-dimensional one-hot binary state vector $\underline{s} \in \{0,1\}^M$ with
$\|\underline{s}\|_H = 1$. -/
@[expose] def OneHotState (M : ℕ) : Type := { s : Fin M → Fin 2 // hammingNorm s = 1 }

/-- Underlying binary vector of a `OneHotState`. -/
@[expose] def OneHotState.vec {M : ℕ} (s : OneHotState M) : Fin M → Fin 2 := s.1

/-- Extensionality for `OneHotState M` via underlying binary vectors. -/
@[ext]
theorem OneHotState.ext {M : ℕ} {s t : OneHotState M} (h : s.1 = t.1) : s = t :=
  Subtype.ext h

instance instDecidableEqOneHotState (M : ℕ) : DecidableEq (OneHotState M) :=
  Subtype.instDecidableEq

/-- Canonical bijection between beam indices `Fin M` and one-hot state vectors `OneHotState M`. -/
@[expose] def oneHotStateEquivFin (M : ℕ) : Fin M ≃ OneHotState M :=
  let existsUnique : ∀ s : OneHotState M,
      ∃! m : Fin M, s.1 = (fun i : Fin M ↦ if i = m then 1 else 0) := by
    intro s
    have hcard : (Finset.univ.filter fun i : Fin M ↦ s.1 i ≠ 0).card = 1 := s.2
    obtain ⟨m, hm⟩ := Finset.card_eq_one.mp hcard
    refine ⟨m, ?_, ?_⟩
    · ext i
      by_cases him : i = m
      · subst him
        have hmem : i ∈ Finset.univ.filter (fun j : Fin M ↦ s.1 j ≠ 0) := by
          rw [hm]; exact Finset.mem_singleton_self i
        have hne : s.1 i ≠ 0 := (Finset.mem_filter.mp hmem).2
        have hlt : (s.1 i).val < 2 := (s.1 i).isLt
        have hpos : (s.1 i).val ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
        have hval : (s.1 i).val = 1 := by omega
        simp [hval]
      · have hnmem : i ∉ Finset.univ.filter (fun j : Fin M ↦ s.1 j ≠ 0) := by
          rw [hm]; exact Finset.notMem_singleton.mpr him
        have heq : s.1 i = 0 := by
          by_contra hne
          exact hnmem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
        simp [him, heq]
    · intro m' hm'
      have h1 : (if m = m' then (1 : Fin 2) else 0) = s.1 m := congrFun hm'.symm m
      have h2 : s.1 m = (if m = m then (1 : Fin 2) else 0) := by
        have hmem : m ∈ Finset.univ.filter (fun j : Fin M ↦ s.1 j ≠ 0) := by
          rw [hm]; exact Finset.mem_singleton_self m
        have hne : s.1 m ≠ 0 := (Finset.mem_filter.mp hmem).2
        have hlt : (s.1 m).val < 2 := (s.1 m).isLt
        have hpos : (s.1 m).val ≠ 0 := fun h0 ↦ hne (Fin.ext h0)
        have hval : (s.1 m).val = 1 := by omega
        exact Fin.ext (by simp [hval])
      have h12 : (if m = m' then (1 : Fin 2) else 0) = (if m = m then 1 else 0) := h1.trans h2
      by_contra hne
      simp at h12
      exact hne h12.symm
  { toFun := fun m ↦ ⟨fun i ↦ if i = m then 1 else 0, by
      have hfilt : (Finset.univ.filter fun i : Fin M ↦
          (if i = m then (1 : Fin 2) else 0) ≠ 0) = {m} := by
        ext i
        simp
      rw [hammingNorm, hfilt, Finset.card_singleton]⟩
    invFun := fun s ↦ Classical.choose (existsUnique s)
    left_inv := fun m ↦ by
      have hspec := (Classical.choose_spec (existsUnique
        ⟨fun i ↦ if i = m then 1 else 0, by
          have hfilt : (Finset.univ.filter fun i : Fin M ↦
              (if i = m then (1 : Fin 2) else 0) ≠ 0) = {m} := by
            ext i
            simp
          rw [hammingNorm, hfilt, Finset.card_singleton]⟩)).1
      have h1 : (if m = Classical.choose (existsUnique
          ⟨fun i ↦ if i = m then 1 else 0, by
            have hfilt : (Finset.univ.filter fun i : Fin M ↦
                (if i = m then (1 : Fin 2) else 0) ≠ 0) = {m} := by
              ext i
              simp
            rw [hammingNorm, hfilt, Finset.card_singleton]⟩) then (1 : Fin 2) else 0) =
          (if m = m then 1 else 0) :=
        congrFun hspec.symm m
      by_contra hne
      simp at h1
      exact hne h1.symm
    right_inv := fun s ↦ OneHotState.ext (Classical.choose_spec (existsUnique s)).1.symm }

/-- Evaluates the $i$-th coordinate of the canonical one-hot state at beam index `m`. -/
@[simp, grind =]
theorem oneHotStateEquivFin_apply_coe {M : ℕ} (m i : Fin M) :
    (oneHotStateEquivFin M m).1 i = if i = m then 1 else 0 := rfl

/-- Evaluates the inverse equivalence on a canonical one-hot state `oneHotStateEquivFin M m`. -/
@[grind =]
theorem oneHotStateEquivFin_symm_apply {M : ℕ} (m : Fin M) :
    (oneHotStateEquivFin M).symm (oneHotStateEquivFin M m) = m :=
  (oneHotStateEquivFin M).left_inv m

/-- Reconstructs a one-hot state from its canonical beam index. -/
@[grind =]
theorem oneHotStateEquivFin_apply_symm {M : ℕ} (s : OneHotState M) :
    oneHotStateEquivFin M ((oneHotStateEquivFin M).symm s) = s :=
  (oneHotStateEquivFin M).right_inv s

instance instFintypeOneHotState (M : ℕ) : Fintype (OneHotState M) :=
  Fintype.ofEquiv (Fin M) (oneHotStateEquivFin M)

instance instNonemptyOneHotState (M : ℕ) [NeZero M] : Nonempty (OneHotState M) :=
  ⟨oneHotStateEquivFin M 0⟩

/-- The cardinality of the one-hot state alphabet $\mathcal{S}$ in $\{0,1\}^M$ is $M$. -/
@[simp]
theorem card_oneHotState (M : ℕ) : Fintype.card (OneHotState M) = M := by
  rw [Fintype.card_congr (oneHotStateEquivFin M).symm, Fintype.card_fin]

/-- For one-hot state vectors $\underline{s}, \hat{\underline{s}} \in \mathcal{S}$, the Hamming
distance equals $0$ when $\underline{s} = \hat{\underline{s}}$ and $2$ otherwise. -/
theorem hammingDist_oneHotState {M : ℕ} (s s' : OneHotState M) :
    (hammingDist s.1 s'.1 : ℝ) = if s = s' then 0 else 2 := by
  obtain ⟨m, rfl⟩ := (oneHotStateEquivFin M).surjective s
  obtain ⟨m', rfl⟩ := (oneHotStateEquivFin M).surjective s'
  by_cases hmm : m = m'
  · subst hmm
    simp
  · have hne : oneHotStateEquivFin M m ≠ oneHotStateEquivFin M m' :=
      fun h ↦ hmm ((oneHotStateEquivFin M).injective h)
    have hfilt : (Finset.univ.filter fun i : Fin M ↦
        (oneHotStateEquivFin M m).1 i ≠ (oneHotStateEquivFin M m').1 i) = {m, m'} := by
      ext i
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        oneHotStateEquivFin_apply_coe, oneHotStateEquivFin_apply_coe]
      by_cases him : i = m <;> by_cases him' : i = m' <;>
        simp [him, him', hmm, Ne.symm hmm]
    simp only [hne, ↓reduceIte]
    rw [hammingDist, hfilt, Finset.card_pair hmm]
    norm_num

/-- Real-valued Hamming distortion $d(\underline{s}, \hat{\underline{s}}) \in \{0, 2\}$ on
one-hot state vectors. -/
@[expose] def hammingOneHotDist {M : ℕ} (s s' : OneHotState M) : ℝ :=
  (hammingDist s.1 s'.1 : ℝ)

/-- Evaluates `hammingOneHotDist` as `0` on equal states and `2` on distinct states. -/
@[simp, grind =]
theorem hammingOneHotDist_eq_ite {M : ℕ} (s s' : OneHotState M) :
    hammingOneHotDist s s' = if s = s' then 0 else 2 :=
  hammingDist_oneHotState s s'

/-- Raw natural-number inner product $\underline{s}^T \underline{x} = \sum_{m} s_m x_m$ of two
binary vectors in $\{0,1\}^M$. -/
@[expose] def bbpInnerProd {M : ℕ} (s x : Fin M → Fin 2) : ℕ :=
  ∑ m : Fin M, (s m).val * (x m).val

/-- Definitional unfolding of `bbpInnerProd`. -/
lemma bbpInnerProd_def {M : ℕ} (s x : Fin M → Fin 2) :
    bbpInnerProd s x = ∑ m : Fin M, (s m).val * (x m).val := rfl

/-- When $\underline{s}$ is a one-hot vector, the inner product $\underline{s}^T \underline{x}$
takes values in $\{0, 1\}$. -/
theorem bbpInnerProd_lt_two {M : ℕ} (s : OneHotState M) (x : InputVec M) :
    bbpInnerProd s.1 x < 2 := by
  obtain ⟨m, rfl⟩ := (oneHotStateEquivFin M).surjective s
  rw [bbpInnerProd_def, Finset.sum_eq_single m]
  · simp only [oneHotStateEquivFin_apply_coe, ↓reduceIte, Fin.val_one, one_mul]
    exact (x m).isLt
  · intro i _ him
    simp [him]
  · intro hm
    exact False.elim (hm (Finset.mem_univ m))

/-- Binary channel output $Y = \underline{S}^T \underline{X} \in \{0, 1\}$. -/
@[expose] def bbpOutput {M : ℕ} (s : OneHotState M) (x : InputVec M) : Fin 2 :=
  ⟨bbpInnerProd s.1 x, bbpInnerProd_lt_two s x⟩

/-- For the canonical one-hot state at beam index `m`, `bbpOutput` equals the `m`-th coordinate of
the channel input `x`. -/
@[simp, grind =]
theorem bbpOutput_oneHot {M : ℕ} (m : Fin M) (x : InputVec M) :
    bbpOutput (oneHotStateEquivFin M m) x = x m := by
  ext
  change bbpInnerProd (oneHotStateEquivFin M m).1 x = (x m).val
  rw [bbpInnerProd_def, Finset.sum_eq_single m]
  · simp
  · intro i _ him
    simp [him]
  · intro hm
    exact False.elim (hm (Finset.mem_univ m))

/-- Deterministic channel transition indicator $P_{Y \mid \underline{X}, \underline{S}}(y \mid
\underline{x}, \underline{s}) = \mathbbm{1}\{\underline{s}^T \underline{x} = y\}$. -/
@[expose] def channelTransition {M : ℕ} (y : Fin 2) (x : InputVec M) (s : OneHotState M) : ℝ :=
  if bbpOutput s x = y then 1 else 0

/-- Definitional unfolding of `channelTransition`. -/
lemma channelTransition_def {M : ℕ} (y : Fin 2) (x : InputVec M) (s : OneHotState M) :
    channelTransition y x s = if bbpOutput s x = y then 1 else 0 := rfl

/-- Non-negativity of `channelTransition`. -/
@[simp]
theorem channelTransition_nonneg {M : ℕ} (y : Fin 2) (x : InputVec M) (s : OneHotState M) :
    0 ≤ channelTransition y x s := by
  rw [channelTransition_def]
  split_ifs <;> norm_num

/-! ### Multi-Block In-Block Memory Joint Distribution and Estimators -/

/-- Uniform prior distribution $P_{\underline{S}}(\underline{s}) = 1/M$ over the $M$ one-hot
channel states when $M > 0$. -/
@[expose] def uniformStatePMF (M : ℕ) (hM : 0 < M) : PMF (OneHotState M) :=
  PMF.ofFintype (fun _ ↦ ((M : ℝ≥0∞))⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, card_oneHotState, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hM.ne') (ENNReal.natCast_ne_top M)])

/-- Pointwise evaluation of `uniformStatePMF M hM`. -/
@[simp, grind =]
theorem uniformStatePMF_apply (M : ℕ) (hM : 0 < M) (s : OneHotState M) :
    uniformStatePMF M hM s = ((M : ℝ≥0∞))⁻¹ := rfl

/-- Real-valued probability `(uniformStatePMF M hM s).toReal = 1 / M`. -/
@[grind =]
theorem toReal_uniformStatePMF (M : ℕ) (hM : 0 < M) (s : OneHotState M) :
    (uniformStatePMF M hM s).toReal = 1 / (M : ℝ) := by
  rw [uniformStatePMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, one_div]

private def finPMFPi {β : Type*} : ∀ {n : ℕ} (_p : Fin n → PMF β), PMF (Fin n → β)
  | 0, _ => PMF.pure Fin.elim0
  | n + 1, p =>
    (finPMFPi (fun i ↦ p i.castSucc)).bind fun xPrev ↦
      (p (Fin.last n)).map fun xLast ↦ Fin.snoc xPrev xLast

private lemma finPMFPi_apply {β : Type*} :
    ∀ {n : ℕ} (p : Fin n → PMF β) (x : Fin n → β),
      finPMFPi p x = ∏ i : Fin n, p i (x i)
  | 0, _, x => by
    have hx : x = Fin.elim0 := Subsingleton.elim x Fin.elim0
    subst hx
    simp [finPMFPi]
  | n + 1, p, x => by
    classical
    rw [finPMFPi, PMF.bind_apply, tsum_eq_single (Fin.init x)]
    · rw [PMF.map_apply, tsum_eq_single (x (Fin.last n))]
      · have hsnoc : Fin.snoc (Fin.init x) (x (Fin.last n)) = x :=
          Fin.snoc_init_self x
        simp only [hsnoc, ↓reduceIte, finPMFPi_apply, Fin.init]
        rw [← Fin.prod_univ_castSucc (fun i : Fin (n + 1) ↦ p i (x i))]
      · intro xLast hxLast
        have hne : x ≠ Fin.snoc (Fin.init x) xLast := by
          intro heq
          apply hxLast
          have hlast := congrFun heq (Fin.last n)
          simp only [Fin.snoc_last] at hlast
          exact hlast.symm
        simp [hne]
    · intro xPrev hxPrev
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun xLast ↦ ?_, mul_zero]
      split_ifs with heq
      · exfalso
        apply hxPrev
        ext i
        have hi := congrFun heq i.castSucc
        simpa [Fin.init] using hi.symm
      · rfl

private lemma toReal_finPMFPi_apply {β : Type*} {n : ℕ} (p : Fin n → PMF β) (x : Fin n → β) :
    (finPMFPi p x).toReal = ∏ i : Fin n, (p i (x i)).toReal := by
  rw [finPMFPi_apply, ENNReal.toReal_prod]

/-- Within-block causal feedback encoder $P(\underline{x}_{i,j} \mid w, y_i^{j-1})$ from
\eqref{eq:joint-distribution}, generating channel inputs at block `i` and channel use `j` from
message `w` and prior outputs $y_i^{j-1}$ in block `i`. -/
structure WithinBlockEncoder (W : Type*) (M L ℓ : ℕ) where
  /-- Conditional input distribution at block `i` and channel use `j` given message `w` and
  within-block feedback prefix `y_i^{j-1}`. -/
  encode : (i : Fin ℓ) → (j : Fin L) → W → (Fin j → Fin 2) → PMF (InputVec M)

/-- General causal feedback encoder, allowing dependence on all completed prior blocks
$(\underline{x}^{<i}, y^{<i})$ as well as within-block history
$(\underline{x}_i^{<j}, y_i^{<j})$. -/
structure GeneralCausalEncoder (W : Type*) (M L ℓ : ℕ) where
  /-- Conditional input distribution at block `i` and channel use `j` given message `w`,
  completed prior blocks `(x^{<i}, y^{<i})`, and current-block prefix `(x_i^{<j}, y_i^{<j})`. -/
  encode : (i : Fin ℓ) → (j : Fin L) → W →
    (Fin i → (Fin L → InputVec M) × (Fin L → Fin 2)) →
    (Fin j → InputVec M × Fin 2) → PMF (InputVec M)

/-- Embeds a `WithinBlockEncoder` into a `GeneralCausalEncoder`. -/
@[expose] def WithinBlockEncoder.toGeneral {W : Type*} {M L ℓ : ℕ}
    (enc : WithinBlockEncoder W M L ℓ) : GeneralCausalEncoder W M L ℓ where
  encode i j w _ inBlock := enc.encode i j w (fun r ↦ (inBlock r).2)

/-- Evaluates the encoding distribution of `WithinBlockEncoder.toGeneral`. -/
@[simp, grind =]
theorem WithinBlockEncoder.toGeneral_encode {W : Type*} {M L ℓ : ℕ}
    (enc : WithinBlockEncoder W M L ℓ) (i : Fin ℓ) (j : Fin L) (w : W)
    (past : Fin i → (Fin L → InputVec M) × (Fin L → Fin 2))
    (inBlock : Fin j → InputVec M × Fin 2) :
    enc.toGeneral.encode i j w past inBlock = enc.encode i j w (fun r ↦ (inBlock r).2) := rfl

private def singleBlockCausalTracePMF {M : ℕ} :
    ∀ (L : ℕ), ((j : Fin L) → (Fin j → InputVec M × Fin 2) → PMF (InputVec M)) →
      OneHotState M → PMF ((Fin L → InputVec M) × (Fin L → Fin 2))
  | 0, _, _ => PMF.pure (Fin.elim0, Fin.elim0)
  | L + 1, step, s =>
    (singleBlockCausalTracePMF L (fun j hist ↦ step j.castSucc hist) s).bind fun xyPrev ↦
      (step (Fin.last L) (fun r ↦ (xyPrev.1 r, xyPrev.2 r))).map fun xLast ↦
        (Fin.snoc xyPrev.1 xLast, Fin.snoc xyPrev.2 (bbpOutput s xLast))

private lemma toReal_singleBlockCausalTracePMF_apply {M : ℕ} :
    ∀ (L : ℕ) (step : (j : Fin L) → (Fin j → InputVec M × Fin 2) → PMF (InputVec M))
      (s : OneHotState M) (xSeq : Fin L → InputVec M) (ySeq : Fin L → Fin 2),
      (singleBlockCausalTracePMF L step s (xSeq, ySeq)).toReal =
        ∏ j : Fin L, channelTransition (ySeq j) (xSeq j) s *
          (step j (fun r : Fin j ↦
            (xSeq ⟨r.1, lt_trans r.2 j.2⟩, ySeq ⟨r.1, lt_trans r.2 j.2⟩)) (xSeq j)).toReal
  | 0, _, _, xSeq, ySeq => by
    have hx : xSeq = Fin.elim0 := Subsingleton.elim xSeq Fin.elim0
    have hy : ySeq = Fin.elim0 := Subsingleton.elim ySeq Fin.elim0
    subst hx; subst hy
    simp [singleBlockCausalTracePMF]
  | L + 1, step, s, xSeq, ySeq => by
    classical
    rw [singleBlockCausalTracePMF, PMF.bind_apply,
      tsum_eq_single (Fin.init xSeq, Fin.init ySeq)]
    · rw [PMF.map_apply, tsum_eq_single (xSeq (Fin.last L))]
      · have hx : Fin.snoc (Fin.init xSeq) (xSeq (Fin.last L)) = xSeq :=
          Fin.snoc_init_self xSeq
        by_cases hyLast : ySeq (Fin.last L) = bbpOutput s (xSeq (Fin.last L))
        · have hy : Fin.snoc (Fin.init ySeq) (bbpOutput s (xSeq (Fin.last L))) = ySeq := by
            rw [← hyLast]
            exact Fin.snoc_init_self ySeq
          have hpair :
              (Fin.snoc (Fin.init xSeq) (xSeq (Fin.last L)),
               Fin.snoc (Fin.init ySeq) (bbpOutput s (xSeq (Fin.last L)))) = (xSeq, ySeq) :=
            Prod.ext hx hy
          simp only [hpair, ↓reduceIte, ENNReal.toReal_mul]
          rw [toReal_singleBlockCausalTracePMF_apply L
              (fun j hist ↦ step j.castSucc hist) s (Fin.init xSeq) (Fin.init ySeq)]
          have hchan : channelTransition (ySeq (Fin.last L)) (xSeq (Fin.last L)) s = 1 := by
            simp [channelTransition_def, hyLast.symm]
          conv_rhs => rw [Fin.prod_univ_castSucc]
          rw [hchan, one_mul]
          congr 1
        · have hpair : (xSeq, ySeq) ≠
              (Fin.snoc (Fin.init xSeq) (xSeq (Fin.last L)),
               Fin.snoc (Fin.init ySeq) (bbpOutput s (xSeq (Fin.last L)))) := by
            intro heq
            apply hyLast
            have h := congrFun (congrArg Prod.snd heq) (Fin.last L)
            simp only [Fin.snoc_last] at h
            exact h
          simp only [hpair, ↓reduceIte, mul_zero, ENNReal.toReal_zero]
          have hchan : channelTransition (ySeq (Fin.last L)) (xSeq (Fin.last L)) s = 0 := by
            simp [channelTransition_def, Ne.symm hyLast]
          conv_rhs => rw [Fin.prod_univ_castSucc]
          rw [hchan, zero_mul, mul_zero]
      · intro xLast hxLast
        have hne : (xSeq, ySeq) ≠
            (Fin.snoc (Fin.init xSeq) xLast,
             Fin.snoc (Fin.init ySeq) (bbpOutput s xLast)) := by
          intro heq
          apply hxLast
          have h := congrFun (congrArg Prod.fst heq) (Fin.last L)
          simp only [Fin.snoc_last] at h
          exact h.symm
        simp [hne]
    · intro xyPrev hxyPrev
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun xLast ↦ ?_, mul_zero]
      split_ifs with heq
      · exfalso
        apply hxyPrev
        refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
        · have h := congrFun (congrArg Prod.fst heq) i.castSucc
          simp only [Fin.snoc_castSucc] at h
          exact h.symm
        · have h := congrFun (congrArg Prod.snd heq) i.castSucc
          simp only [Fin.snoc_castSucc] at h
          exact h.symm
      · rfl

private def multiBlockCausalTracePMF {W : Type*} {M L : ℕ} :
    ∀ (ℓ : ℕ),
      ((i : Fin ℓ) → (j : Fin L) → W →
        (Fin i → (Fin L → InputVec M) × (Fin L → Fin 2)) →
        (Fin j → InputVec M × Fin 2) → PMF (InputVec M)) →
      W → (Fin ℓ → OneHotState M) →
      PMF (Fin ℓ → (Fin L → InputVec M) × (Fin L → Fin 2))
  | 0, _, _, _ => PMF.pure Fin.elim0
  | ℓ + 1, enc, w, sSeq =>
    (multiBlockCausalTracePMF ℓ (fun i j w' past inB ↦ enc i.castSucc j w' past inB)
        w (fun i ↦ sSeq i.castSucc)).bind fun prev ↦
      (singleBlockCausalTracePMF L
        (fun j inB ↦ enc (Fin.last ℓ) j w prev inB)
        (sSeq (Fin.last ℓ))).map fun cur ↦
          Fin.snoc prev cur

/-- Multi-block joint probability mass function of `(W, X^n, S^ℓ, Y^n)` for a general causal
feedback encoder. -/
def generalJointSystemPMF {W : Type*} {M L ℓ : ℕ} (hM : 0 < M) (pW : PMF W)
    (enc : GeneralCausalEncoder W M L ℓ) :
    PMF (W × (Fin ℓ → Fin L → InputVec M) × (Fin ℓ → OneHotState M) ×
      (Fin ℓ → Fin L → Fin 2)) :=
  pW.bind fun w ↦
    (finPMFPi (fun _ : Fin ℓ ↦ uniformStatePMF M hM)).bind fun sSeq ↦
      (multiBlockCausalTracePMF ℓ (fun i j w' past inB ↦ enc.encode i j w' past inB)
        w sSeq).map fun tr ↦
          (w, fun i ↦ (tr i).1, sSeq, fun i ↦ (tr i).2)

/-- Multi-block joint probability mass function of `(W, X^n, S^ℓ, Y^n)` from
\eqref{eq:joint-distribution} for a within-block causal feedback encoder `enc`. -/
def jointSystemPMF {W : Type*} {M L ℓ : ℕ} (hM : 0 < M) (pW : PMF W)
    (enc : WithinBlockEncoder W M L ℓ) :
    PMF (W × (Fin ℓ → Fin L → InputVec M) × (Fin ℓ → OneHotState M) ×
      (Fin ℓ → Fin L → Fin 2)) :=
  generalJointSystemPMF hM pW enc.toGeneral

private lemma toReal_multiBlockCausalTracePMF_apply {W : Type*} {M L : ℕ} :
    ∀ (ℓ : ℕ)
      (enc : (i : Fin ℓ) → (j : Fin L) → W →
        (Fin i → (Fin L → InputVec M) × (Fin L → Fin 2)) →
        (Fin j → InputVec M × Fin 2) → PMF (InputVec M))
      (w : W) (sSeq : Fin ℓ → OneHotState M)
      (xAll : Fin ℓ → Fin L → InputVec M) (yAll : Fin ℓ → Fin L → Fin 2),
      (multiBlockCausalTracePMF ℓ enc w sSeq (fun i ↦ (xAll i, yAll i))).toReal =
        ∏ i : Fin ℓ, ∏ j : Fin L, channelTransition (yAll i j) (xAll i j) (sSeq i) *
          (enc i j w (fun r : Fin i ↦ (xAll ⟨r.1, lt_trans r.2 i.2⟩, yAll ⟨r.1, lt_trans r.2 i.2⟩))
            (fun r : Fin j ↦ (xAll i ⟨r.1, lt_trans r.2 j.2⟩, yAll i ⟨r.1, lt_trans r.2 j.2⟩))
            (xAll i j)).toReal
  | 0, _, _, _, xAll, yAll => by
    have hsub : (fun i : Fin 0 ↦ (xAll i, yAll i)) = Fin.elim0 := Subsingleton.elim _ _
    rw [hsub]
    simp [multiBlockCausalTracePMF]
  | ℓ + 1, enc, w, sSeq, xAll, yAll => by
    classical
    let target : Fin (ℓ + 1) → (Fin L → InputVec M) × (Fin L → Fin 2) :=
      fun i ↦ (xAll i, yAll i)
    rw [multiBlockCausalTracePMF, PMF.bind_apply, tsum_eq_single (Fin.init target)]
    · rw [PMF.map_apply,
        tsum_eq_single (xAll (Fin.last ℓ), yAll (Fin.last ℓ))]
      · have hsnoc : Fin.snoc (Fin.init target)
            (xAll (Fin.last ℓ), yAll (Fin.last ℓ)) = (fun i ↦ (xAll i, yAll i)) :=
          Fin.snoc_init_self target
        rw [hsnoc]
        simp only [↓reduceIte, ENNReal.toReal_mul]
        have hprev := toReal_multiBlockCausalTracePMF_apply ℓ
          (fun i j w' past inB ↦ enc i.castSucc j w' past inB) w
          (fun i ↦ sSeq i.castSucc) (fun i ↦ xAll i.castSucc) (fun i ↦ yAll i.castSucc)
        have hcur := toReal_singleBlockCausalTracePMF_apply L
          (fun j inB ↦ enc (Fin.last ℓ) j w
            (fun i : Fin ℓ ↦ (xAll i.castSucc, yAll i.castSucc)) inB)
          (sSeq (Fin.last ℓ))
          (xAll (Fin.last ℓ)) (yAll (Fin.last ℓ))
        have hinit_eq : Fin.init target =
            (fun i : Fin ℓ ↦ (xAll i.castSucc, yAll i.castSucc)) := rfl
        rw [hinit_eq, hprev, hcur]
        conv_rhs => rw [Fin.prod_univ_castSucc]
        congr 1
      · intro cur hcur
        have hne : target ≠ Fin.snoc (Fin.init target) cur := by
          intro heq
          apply hcur
          have h := congrFun heq (Fin.last ℓ)
          simp only [Fin.snoc_last, target] at h
          exact h.symm
        split_ifs with heq
        · exact False.elim (hne heq)
        · rfl
    · intro prev hprev
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun cur ↦ ?_, mul_zero]
      split_ifs with heq
      · exfalso
        apply hprev
        funext i
        refine Prod.ext ?_ ?_
        · have h := congrArg Prod.fst (congrFun heq i.castSucc)
          simp only [Fin.snoc_castSucc] at h
          exact h.symm
        · have h := congrArg Prod.snd (congrFun heq i.castSucc)
          simp only [Fin.snoc_castSucc] at h
          exact h.symm
      · rfl

/-- Exact product formula for `generalJointSystemPMF` at `(w, xAll, sAll, yAll)`. -/
theorem toReal_generalJointSystemPMF_apply {W : Type*} {M L ℓ : ℕ} (hM : 0 < M) (pW : PMF W)
    (enc : GeneralCausalEncoder W M L ℓ) (w : W) (xAll : Fin ℓ → Fin L → InputVec M)
    (sAll : Fin ℓ → OneHotState M) (yAll : Fin ℓ → Fin L → Fin 2) :
    (generalJointSystemPMF hM pW enc (w, xAll, sAll, yAll)).toReal =
      (pW w).toReal * ∏ i : Fin ℓ, ((1 / (M : ℝ)) *
        ∏ j : Fin L, channelTransition (yAll i j) (xAll i j) (sAll i) *
          (enc.encode i j w
            (fun r : Fin i ↦ (xAll ⟨r.1, lt_trans r.2 i.2⟩, yAll ⟨r.1, lt_trans r.2 i.2⟩))
            (fun r : Fin j ↦ (xAll i ⟨r.1, lt_trans r.2 j.2⟩, yAll i ⟨r.1, lt_trans r.2 j.2⟩))
            (xAll i j)).toReal) := by
  classical
  rw [generalJointSystemPMF, PMF.bind_apply, tsum_eq_single w]
  · rw [PMF.bind_apply, tsum_eq_single sAll]
    · rw [PMF.map_apply, tsum_eq_single (fun i ↦ (xAll i, yAll i))]
      · simp only [↓reduceIte, ENNReal.toReal_mul, toReal_finPMFPi_apply,
          toReal_multiBlockCausalTracePMF_apply ℓ enc.encode w sAll xAll yAll,
          toReal_uniformStatePMF, Finset.prod_mul_distrib]
      · intro tr htr
        have hne : (w, xAll, sAll, yAll) ≠ (w, fun i ↦ (tr i).1, sAll, fun i ↦ (tr i).2) := by
          intro heq
          apply htr
          funext i
          refine Prod.ext ?_ ?_
          · exact (congrFun (congrArg (fun z ↦ z.2.1) heq) i).symm
          · exact (congrFun (congrArg (fun z ↦ z.2.2.2) heq) i).symm
        simp [hne]
    · intro s' hs'
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun tr ↦ ?_, mul_zero]
      split_ifs with heq
      · exact False.elim (hs' (congrArg (fun z ↦ z.2.2.1) heq).symm)
      · rfl
  · intro w' hw'
    rw [PMF.bind_apply]
    have hzero : (∑' s', (finPMFPi (fun _ : Fin ℓ ↦ uniformStatePMF M hM)) s' *
        (multiBlockCausalTracePMF ℓ (fun i j w' past inB ↦ enc.encode i j w' past inB) w' s').map
          (fun tr ↦ (w', fun i ↦ (tr i).1, s', fun i ↦ (tr i).2))
          (w, xAll, sAll, yAll)) = 0 := by
      refine tsum_eq_zero_iff.mpr fun s' ↦ ?_
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun tr ↦ ?_, mul_zero]
      split_ifs with heq
      · exact False.elim (hw' (congrArg Prod.fst heq).symm)
      · rfl
    rw [hzero, mul_zero]

/-- Exact product formula \eqref{eq:joint-distribution} for `jointSystemPMF` at
`(w, xAll, sAll, yAll)`. -/
theorem toReal_jointSystemPMF_apply {W : Type*} {M L ℓ : ℕ} (hM : 0 < M) (pW : PMF W)
    (enc : WithinBlockEncoder W M L ℓ) (w : W) (xAll : Fin ℓ → Fin L → InputVec M)
    (sAll : Fin ℓ → OneHotState M) (yAll : Fin ℓ → Fin L → Fin 2) :
    (jointSystemPMF hM pW enc (w, xAll, sAll, yAll)).toReal =
      (pW w).toReal * ∏ i : Fin ℓ, ((1 / (M : ℝ)) *
        ∏ j : Fin L, channelTransition (yAll i j) (xAll i j) (sAll i) *
          (enc.encode i j w (fun r : Fin j ↦ yAll i ⟨r.1, lt_trans r.2 j.2⟩)
            (xAll i j)).toReal) :=
  toReal_generalJointSystemPMF_apply hM pW enc.toGeneral w xAll sAll yAll

/-- Average per-block state estimation distortion $\Delta^{(\ell)}$ from \eqref{eq:delta-ell}
under a general causal feedback encoder. -/
def generalAvgBlockDistortion {W S' : Type*} [Fintype W] {M L ℓ : ℕ} (hM : 0 < M)
    (pW : PMF W) (enc : GeneralCausalEncoder W M L ℓ) (d : OneHotState M → S' → ℝ)
    (q : (Fin ℓ → Fin L → InputVec M) → (Fin ℓ → Fin L → Fin 2) → (Fin ℓ → S')) : ℝ :=
  (∑ i : Fin ℓ, ∑ z,
    (generalJointSystemPMF hM pW enc z).toReal * d (z.2.2.1 i) (q z.2.1 z.2.2.2 i)) / (ℓ : ℝ)

/-- Definitional unfolding of `generalAvgBlockDistortion`. -/
lemma generalAvgBlockDistortion_def {W S' : Type*} [Fintype W] {M L ℓ : ℕ} (hM : 0 < M)
    (pW : PMF W) (enc : GeneralCausalEncoder W M L ℓ) (d : OneHotState M → S' → ℝ)
    (q : (Fin ℓ → Fin L → InputVec M) → (Fin ℓ → Fin L → Fin 2) → (Fin ℓ → S')) :
    generalAvgBlockDistortion hM pW enc d q =
      (∑ i : Fin ℓ, ∑ z,
        (generalJointSystemPMF hM pW enc z).toReal *
          d (z.2.2.1 i) (q z.2.1 z.2.2.2 i)) / (ℓ : ℝ) :=
  generalAvgBlockDistortion.eq_1 hM pW enc d q

/-- Average per-block state estimation distortion $\Delta^{(\ell)}$ from \eqref{eq:delta-ell}
for a within-block causal feedback encoder `enc` and state estimator `q`. -/
def avgBlockDistortion {W S' : Type*} [Fintype W] {M L ℓ : ℕ} (hM : 0 < M)
    (pW : PMF W) (enc : WithinBlockEncoder W M L ℓ) (d : OneHotState M → S' → ℝ)
    (q : (Fin ℓ → Fin L → InputVec M) → (Fin ℓ → Fin L → Fin 2) → (Fin ℓ → S')) : ℝ :=
  generalAvgBlockDistortion hM pW enc.toGeneral d q

/-- Definitional unfolding of `avgBlockDistortion`. -/
lemma avgBlockDistortion_def {W S' : Type*} [Fintype W] {M L ℓ : ℕ} (hM : 0 < M)
    (pW : PMF W) (enc : WithinBlockEncoder W M L ℓ) (d : OneHotState M → S' → ℝ)
    (q : (Fin ℓ → Fin L → InputVec M) → (Fin ℓ → Fin L → Fin 2) → (Fin ℓ → S')) :
    avgBlockDistortion hM pW enc d q =
      generalAvgBlockDistortion hM pW enc.toGeneral d q :=
  avgBlockDistortion.eq_1 hM pW enc d q

/-! ### Blockwise Bayes-Optimal State Estimator (Lemma 1) -/

/-- Unnormalized conditional likelihood $P_{\underline{S}}(\underline{s}) P_{Y^L \mid \underline{S},
\underline{X}^L}(y^L \mid \underline{s}, \underline{x}^L)$ of state $\underline{s}$ given
block inputs $\underline{x}^L$ and outputs $y^L$. -/
@[expose] def posteriorStateNumerator (M L : ℕ) (xSeq : Fin L → InputVec M) (ySeq : Fin L → Fin 2)
    (s : OneHotState M) : ℝ :=
  (1 / (M : ℝ)) * ∏ j : Fin L, channelTransition (ySeq j) (xSeq j) s

/-- Definitional unfolding of `posteriorStateNumerator`. -/
lemma posteriorStateNumerator_def (M L : ℕ) (xSeq : Fin L → InputVec M)
    (ySeq : Fin L → Fin 2) (s : OneHotState M) :
    posteriorStateNumerator M L xSeq ySeq s =
      (1 / (M : ℝ)) * ∏ j : Fin L, channelTransition (ySeq j) (xSeq j) s := rfl

/-- Non-negativity of `posteriorStateNumerator`. -/
@[simp]
theorem posteriorStateNumerator_nonneg (M L : ℕ) (xSeq : Fin L → InputVec M)
    (ySeq : Fin L → Fin 2) (s : OneHotState M) :
    0 ≤ posteriorStateNumerator M L xSeq ySeq s := by
  rw [posteriorStateNumerator_def]
  exact mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ ↦ channelTransition_nonneg _ _ _)

/-- Posterior state probability mass function
$P_{\underline{S}_i \mid \underline{X}_i^L, Y_i^L}(\underline{s}_i \mid \underline{x}_i^L, y_i^L)$
from Lemma 1. -/
@[expose] def posteriorStatePMF (M L : ℕ) (xSeq : Fin L → InputVec M) (ySeq : Fin L → Fin 2)
    (s : OneHotState M) : ℝ :=
  posteriorStateNumerator M L xSeq ySeq s /
    ∑ s' : OneHotState M, posteriorStateNumerator M L xSeq ySeq s'

/-- Definitional unfolding of `posteriorStatePMF`. -/
lemma posteriorStatePMF_def (M L : ℕ) (xSeq : Fin L → InputVec M)
    (ySeq : Fin L → Fin 2) (s : OneHotState M) :
    posteriorStatePMF M L xSeq ySeq s =
      posteriorStateNumerator M L xSeq ySeq s /
        ∑ s' : OneHotState M, posteriorStateNumerator M L xSeq ySeq s' := rfl

/-- Non-negativity of `posteriorStatePMF`. -/
@[simp]
theorem posteriorStatePMF_nonneg (M L : ℕ) (xSeq : Fin L → InputVec M)
    (ySeq : Fin L → Fin 2) (s : OneHotState M) :
    0 ≤ posteriorStatePMF M L xSeq ySeq s :=
  div_nonneg (posteriorStateNumerator_nonneg M L xSeq ySeq s)
    (Finset.sum_nonneg fun s' _ ↦ posteriorStateNumerator_nonneg M L xSeq ySeq s')

/-- Single-block Bayes-optimal state estimator
$\hat{\underline{s}}^\star(\underline{x}_i^L, y_i^L)$ from Lemma 1, minimizing expected
posterior distortion over $\hat{\mathcal{S}}$. -/
@[expose] def bayesStepEstimator (M L : ℕ) {S' : Type*} [Fintype S'] [Nonempty S']
    (d : OneHotState M → S' → ℝ) (xSeq : Fin L → InputVec M) (ySeq : Fin L → Fin 2) : S' :=
  Classical.choose <|
    Finset.exists_min_image Finset.univ
      (fun s' ↦ ∑ s : OneHotState M, posteriorStatePMF M L xSeq ySeq s * d s s')
      Finset.univ_nonempty

/-- Definitional unfolding of `bayesStepEstimator`. -/
lemma bayesStepEstimator_def (M L : ℕ) {S' : Type*} [Fintype S'] [Nonempty S']
    (d : OneHotState M → S' → ℝ) (xSeq : Fin L → InputVec M) (ySeq : Fin L → Fin 2) :
    bayesStepEstimator M L d xSeq ySeq = Classical.choose (Finset.exists_min_image Finset.univ
      (fun s' ↦ ∑ s : OneHotState M, posteriorStatePMF M L xSeq ySeq s * d s s')
      Finset.univ_nonempty) := rfl

/-- Optimality specification of `bayesStepEstimator`: for every candidate reproduction
`s' : S'`, the posterior expected distortion at `bayesStepEstimator M L d xSeq ySeq` is at most
that at `s'`. -/
theorem bayesStepEstimator_spec (M L : ℕ) {S' : Type*} [Fintype S'] [Nonempty S']
    (d : OneHotState M → S' → ℝ) (xSeq : Fin L → InputVec M) (ySeq : Fin L → Fin 2)
    (s' : S') :
    (∑ s : OneHotState M,
      posteriorStatePMF M L xSeq ySeq s * d s (bayesStepEstimator M L d xSeq ySeq)) ≤
      ∑ s : OneHotState M, posteriorStatePMF M L xSeq ySeq s * d s s' :=
  (Classical.choose_spec <|
    Finset.exists_min_image Finset.univ
      (fun u ↦ ∑ s : OneHotState M, posteriorStatePMF M L xSeq ySeq s * d s u)
      Finset.univ_nonempty).2 s' (Finset.mem_univ s')

/-- Blockwise Bayes-optimal state estimator
$q^\star(\underline{x}^n, y^n) = (\hat{\underline{s}}^\star(\underline{x}_1^L, y_1^L), \dots,
\hat{\underline{s}}^\star(\underline{x}_\ell^L, y_\ell^L))$ from Lemma 1. -/
@[expose] def bayesBlockEstimator (M L ℓ : ℕ) {S' : Type*} [Fintype S'] [Nonempty S']
    (d : OneHotState M → S' → ℝ)
    (xAll : Fin ℓ → Fin L → InputVec M) (yAll : Fin ℓ → Fin L → Fin 2) (i : Fin ℓ) : S' :=
  bayesStepEstimator M L d (xAll i) (yAll i)

/-- Evaluates `bayesBlockEstimator` at block `i`. -/
@[simp, grind =]
theorem bayesBlockEstimator_apply (M L ℓ : ℕ) {S' : Type*} [Fintype S'] [Nonempty S']
    (d : OneHotState M → S' → ℝ)
    (xAll : Fin ℓ → Fin L → InputVec M) (yAll : Fin ℓ → Fin L → Fin 2) (i : Fin ℓ) :
    bayesBlockEstimator M L ℓ d xAll yAll i = bayesStepEstimator M L d (xAll i) (yAll i) := rfl

private lemma sum_posteriorStateNumerator_mul_le (M L : ℕ) {S' : Type*} [Fintype S'] [Nonempty S']
    (d : OneHotState M → S' → ℝ) (xSeq : Fin L → InputVec M) (ySeq : Fin L → Fin 2)
    (s' : S') :
    (∑ s : OneHotState M,
      posteriorStateNumerator M L xSeq ySeq s * d s (bayesStepEstimator M L d xSeq ySeq)) ≤
      ∑ s : OneHotState M, posteriorStateNumerator M L xSeq ySeq s * d s s' := by
  let denom : ℝ := ∑ u : OneHotState M, posteriorStateNumerator M L xSeq ySeq u
  have hdenom_nonneg : 0 ≤ denom :=
    Finset.sum_nonneg fun u _ ↦ posteriorStateNumerator_nonneg M L xSeq ySeq u
  rcases eq_or_lt_of_le hdenom_nonneg with hzero | hpos
  · have hterm : ∀ s : OneHotState M, posteriorStateNumerator M L xSeq ySeq s = 0 := by
      intro s
      exact (Finset.sum_eq_zero_iff_of_nonneg (s := (Finset.univ : Finset (OneHotState M)))
        (fun u _ ↦ posteriorStateNumerator_nonneg M L xSeq ySeq u)).mp hzero.symm s
        (Finset.mem_univ s)
    simp only [hterm, zero_mul, Finset.sum_const_zero, le_refl]
  · have hrew : ∀ u : S',
        (∑ s : OneHotState M, posteriorStateNumerator M L xSeq ySeq s * d s u) =
          denom * ∑ s : OneHotState M, posteriorStatePMF M L xSeq ySeq s * d s u := by
      intro u
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [posteriorStatePMF_def]
      change posteriorStateNumerator M L xSeq ySeq s * d s u =
        denom * (posteriorStateNumerator M L xSeq ySeq s / denom * d s u)
      field_simp [hpos.ne']
    rw [hrew (bayesStepEstimator M L d xSeq ySeq), hrew s']
    exact mul_le_mul_of_nonneg_left (bayesStepEstimator_spec M L d xSeq ySeq s') hdenom_nonneg

private lemma block_i_expected_distortion_le {W S' : Type*} [Fintype W] [Fintype S'] [Nonempty S']
    {M L ℓ : ℕ} (hM : 0 < M) (pW : PMF W) (enc : GeneralCausalEncoder W M L ℓ)
    (d : OneHotState M → S' → ℝ)
    (q : (Fin ℓ → Fin L → InputVec M) → (Fin ℓ → Fin L → Fin 2) → (Fin ℓ → S'))
    (i : Fin ℓ) :
    (∑ z, (generalJointSystemPMF hM pW enc z).toReal *
      d (z.2.2.1 i) (bayesBlockEstimator M L ℓ d z.2.1 z.2.2.2 i)) ≤
      ∑ z, (generalJointSystemPMF hM pW enc z).toReal * d (z.2.2.1 i) (q z.2.1 z.2.2.2 i) := by
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun xAll _ ↦ ?_
  conv_lhs => arg 2; ext w; rw [Finset.sum_comm]
  conv_rhs => arg 2; ext w; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun yAll _ ↦ ?_
  let eqv := (Equiv.funSplitAt i (OneHotState M)).symm
  have hsum_s : ∀ est : S',
      (∑ w : W, ∑ sAll : Fin ℓ → OneHotState M,
        (generalJointSystemPMF hM pW enc (w, xAll, sAll, yAll)).toReal * d (sAll i) est) =
        (∑ w : W, (pW w).toReal *
          (∏ j : Fin L, (enc.encode i j w
            (fun r : Fin i ↦ (xAll ⟨r.1, lt_trans r.2 i.2⟩, yAll ⟨r.1, lt_trans r.2 i.2⟩))
            (fun r : Fin j ↦ (xAll i ⟨r.1, lt_trans r.2 j.2⟩, yAll i ⟨r.1, lt_trans r.2 j.2⟩))
            (xAll i j)).toReal) *
          (∑ sRest : {k : Fin ℓ // k ≠ i} → OneHotState M,
            ∏ k : {k : Fin ℓ // k ≠ i}, ((1 / (M : ℝ)) *
              ∏ j : Fin L, channelTransition (yAll k.1 j) (xAll k.1 j) (sRest k) *
                (enc.encode k.1 j w
                  (fun r : Fin k.1 ↦
                    (xAll ⟨r.1, lt_trans r.2 k.1.2⟩, yAll ⟨r.1, lt_trans r.2 k.1.2⟩))
                  (fun r : Fin j ↦
                    (xAll k.1 ⟨r.1, lt_trans r.2 j.2⟩, yAll k.1 ⟨r.1, lt_trans r.2 j.2⟩))
                  (xAll k.1 j)).toReal))) *
        (∑ s : OneHotState M, posteriorStateNumerator M L (xAll i) (yAll i) s * d s est) := by
    intro est
    have hinner : ∀ w : W,
        (∑ sAll : Fin ℓ → OneHotState M,
          (generalJointSystemPMF hM pW enc (w, xAll, sAll, yAll)).toReal * d (sAll i) est) =
          (pW w).toReal *
            (∏ j : Fin L, (enc.encode i j w
              (fun r : Fin i ↦ (xAll ⟨r.1, lt_trans r.2 i.2⟩, yAll ⟨r.1, lt_trans r.2 i.2⟩))
              (fun r : Fin j ↦ (xAll i ⟨r.1, lt_trans r.2 j.2⟩, yAll i ⟨r.1, lt_trans r.2 j.2⟩))
              (xAll i j)).toReal) *
            (∑ sRest : {k : Fin ℓ // k ≠ i} → OneHotState M,
              ∏ k : {k : Fin ℓ // k ≠ i}, ((1 / (M : ℝ)) *
                ∏ j : Fin L, channelTransition (yAll k.1 j) (xAll k.1 j) (sRest k) *
                  (enc.encode k.1 j w
                    (fun r : Fin k.1 ↦
                      (xAll ⟨r.1, lt_trans r.2 k.1.2⟩, yAll ⟨r.1, lt_trans r.2 k.1.2⟩))
                    (fun r : Fin j ↦
                      (xAll k.1 ⟨r.1, lt_trans r.2 j.2⟩, yAll k.1 ⟨r.1, lt_trans r.2 j.2⟩))
                    (xAll k.1 j)).toReal)) *
            (∑ s : OneHotState M, posteriorStateNumerator M L (xAll i) (yAll i) s * d s est) := by
      intro w
      rw [← eqv.sum_comp, Fintype.sum_prod_type]
      simp_rw [toReal_generalJointSystemPMF_apply]
      have hterm : ∀ (s : OneHotState M) (sRest : {k : Fin ℓ // k ≠ i} → OneHotState M),
          (pW w).toReal * (∏ k : Fin ℓ, ((1 / (M : ℝ)) *
            ∏ j : Fin L, channelTransition (yAll k j) (xAll k j) (eqv (s, sRest) k) *
              (enc.encode k j w
                (fun r : Fin k ↦ (xAll ⟨r.1, lt_trans r.2 k.2⟩, yAll ⟨r.1, lt_trans r.2 k.2⟩))
                (fun r : Fin j ↦ (xAll k ⟨r.1, lt_trans r.2 j.2⟩, yAll k ⟨r.1, lt_trans r.2 j.2⟩))
                (xAll k j)).toReal)) * d (eqv (s, sRest) i) est =
          ((pW w).toReal *
            (∏ j : Fin L, (enc.encode i j w
              (fun r : Fin i ↦ (xAll ⟨r.1, lt_trans r.2 i.2⟩, yAll ⟨r.1, lt_trans r.2 i.2⟩))
              (fun r : Fin j ↦ (xAll i ⟨r.1, lt_trans r.2 j.2⟩, yAll i ⟨r.1, lt_trans r.2 j.2⟩))
              (xAll i j)).toReal) *
            (∏ k : {k : Fin ℓ // k ≠ i}, ((1 / (M : ℝ)) *
              ∏ j : Fin L, channelTransition (yAll k.1 j) (xAll k.1 j) (sRest k) *
                (enc.encode k.1 j w
                  (fun r : Fin k.1 ↦
                    (xAll ⟨r.1, lt_trans r.2 k.1.2⟩, yAll ⟨r.1, lt_trans r.2 k.1.2⟩))
                  (fun r : Fin j ↦
                    (xAll k.1 ⟨r.1, lt_trans r.2 j.2⟩, yAll k.1 ⟨r.1, lt_trans r.2 j.2⟩))
                  (xAll k.1 j)).toReal))) *
            (posteriorStateNumerator M L (xAll i) (yAll i) s * d s est) := by
        intro s sRest
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
        have hi : eqv (s, sRest) i = s := by simp [eqv]
        rw [hi]
        have herase : (∏ k ∈ Finset.univ.erase i, ((1 / (M : ℝ)) *
            ∏ j : Fin L, channelTransition (yAll k j) (xAll k j) (eqv (s, sRest) k) *
              (enc.encode k j w
                (fun r : Fin k ↦ (xAll ⟨r.1, lt_trans r.2 k.2⟩, yAll ⟨r.1, lt_trans r.2 k.2⟩))
                (fun r : Fin j ↦ (xAll k ⟨r.1, lt_trans r.2 j.2⟩, yAll k ⟨r.1, lt_trans r.2 j.2⟩))
                (xAll k j)).toReal)) =
            ∏ k : {k : Fin ℓ // k ≠ i}, ((1 / (M : ℝ)) *
              ∏ j : Fin L, channelTransition (yAll k.1 j) (xAll k.1 j) (sRest k) *
                (enc.encode k.1 j w
                  (fun r : Fin k.1 ↦
                    (xAll ⟨r.1, lt_trans r.2 k.1.2⟩, yAll ⟨r.1, lt_trans r.2 k.1.2⟩))
                  (fun r : Fin j ↦
                    (xAll k.1 ⟨r.1, lt_trans r.2 j.2⟩, yAll k.1 ⟨r.1, lt_trans r.2 j.2⟩))
                  (xAll k.1 j)).toReal) := by
          rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
          let esub : ↥(Finset.univ.erase i) ≃ {k : Fin ℓ // k ≠ i} :=
            { toFun := fun k ↦ ⟨k.1, (Finset.mem_erase.mp k.2).1⟩
              invFun := fun k ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
          rw [← esub.symm.prod_comp]
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          have hk : eqv (s, sRest) k.1 = sRest k := by
            dsimp [eqv]
            rw [Equiv.funSplitAt_symm_apply]
            split_ifs with hki
            · exact False.elim (k.2 hki)
            · rfl
          simp only [esub, Equiv.coe_fn_symm_mk, hk]
        rw [herase, posteriorStateNumerator_def, Finset.prod_mul_distrib]
        ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    simp_rw [hinner, ← Finset.sum_mul]
  rw [hsum_s (bayesBlockEstimator M L ℓ d xAll yAll i), hsum_s (q xAll yAll i)]
  have hweight_nonneg : 0 ≤ ∑ w : W, (pW w).toReal *
      (∏ j : Fin L, (enc.encode i j w
        (fun r : Fin i ↦ (xAll ⟨r.1, lt_trans r.2 i.2⟩, yAll ⟨r.1, lt_trans r.2 i.2⟩))
        (fun r : Fin j ↦ (xAll i ⟨r.1, lt_trans r.2 j.2⟩, yAll i ⟨r.1, lt_trans r.2 j.2⟩))
        (xAll i j)).toReal) *
      (∑ sRest : {k : Fin ℓ // k ≠ i} → OneHotState M,
        ∏ k : {k : Fin ℓ // k ≠ i}, ((1 / (M : ℝ)) *
          ∏ j : Fin L, channelTransition (yAll k.1 j) (xAll k.1 j) (sRest k) *
            (enc.encode k.1 j w
              (fun r : Fin k.1 ↦
                (xAll ⟨r.1, lt_trans r.2 k.1.2⟩, yAll ⟨r.1, lt_trans r.2 k.1.2⟩))
              (fun r : Fin j ↦
                (xAll k.1 ⟨r.1, lt_trans r.2 j.2⟩, yAll k.1 ⟨r.1, lt_trans r.2 j.2⟩))
              (xAll k.1 j)).toReal)) := by
    refine Finset.sum_nonneg fun w _ ↦ mul_nonneg
      (mul_nonneg ENNReal.toReal_nonneg (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg))
      (Finset.sum_nonneg fun sRest _ ↦ Finset.prod_nonneg fun k _ ↦
        mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ ↦
          mul_nonneg (channelTransition_nonneg _ _ _) ENNReal.toReal_nonneg))
  exact mul_le_mul_of_nonneg_left
    (sum_posteriorStateNumerator_mul_le M L d (xAll i) (yAll i) (q xAll yAll i))
    hweight_nonneg

/-- **Lemma 1 (Optimality of Blockwise Bayes Estimator, general causal encoders)**:
Irrespective of the choice of causal encoding and decoding functions, the average per-block
distortion $\Delta^{(\ell)}$ is minimized by the blockwise Bayes-optimal estimator
`bayesBlockEstimator M L ℓ d`. -/
theorem bayesBlockEstimator_minimizes_general_distortion {W S' : Type*} [Fintype W]
    [Fintype S'] [Nonempty S'] {M L ℓ : ℕ} (hM : 0 < M) (pW : PMF W)
    (enc : GeneralCausalEncoder W M L ℓ) (d : OneHotState M → S' → ℝ)
    (q : (Fin ℓ → Fin L → InputVec M) → (Fin ℓ → Fin L → Fin 2) → (Fin ℓ → S')) :
    generalAvgBlockDistortion hM pW enc d (bayesBlockEstimator M L ℓ d) ≤
      generalAvgBlockDistortion hM pW enc d q := by
  rw [generalAvgBlockDistortion, generalAvgBlockDistortion]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg ℓ)
  exact Finset.sum_le_sum fun i _ ↦ block_i_expected_distortion_le hM pW enc d q i

/-- **Lemma 1 (Optimality of Blockwise Bayes Estimator, within-block causal encoders)**:
Irrespective of the choice of encoding and decoding functions in \eqref{eq:joint-distribution}, the
average per-block distortion $\Delta^{(\ell)}$ in \eqref{eq:delta-ell} is minimized by
`bayesBlockEstimator M L ℓ d`. -/
theorem bayesBlockEstimator_minimizes_distortion {W S' : Type*} [Fintype W]
    [Fintype S'] [Nonempty S'] {M L ℓ : ℕ} (hM : 0 < M) (pW : PMF W)
    (enc : WithinBlockEncoder W M L ℓ) (d : OneHotState M → S' → ℝ)
    (q : (Fin ℓ → Fin L → InputVec M) → (Fin ℓ → Fin L → Fin 2) → (Fin ℓ → S')) :
    avgBlockDistortion hM pW enc d (bayesBlockEstimator M L ℓ d) ≤
      avgBlockDistortion hM pW enc d q :=
  bayesBlockEstimator_minimizes_general_distortion hM pW enc.toGeneral d q

end Papers.arxiv_2305_00544
