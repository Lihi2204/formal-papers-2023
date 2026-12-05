module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gecia Bravo-Hermsdorff, Róbert Busa-Fekete,
   Mohammad Ghavamzadeh, Andres Muñoz Medina, Umar Syed, "Private and Communication-Efficient
   Algorithms for Entropy Estimation", arXiv:2305.07751 (v1), https://arxiv.org/abs/2305.07751.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07751.PrivateMarginalEstimator
public import PaperLib.InformationTheory.Entropy.Conditional
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Private Mutual Information and Conditional Mutual Information Estimators

Formalization of the multi-batch 1-bit $\alpha$-locally differentially private estimators for mutual
information $I(X_i; X_j)$ and conditional mutual information $I(X_i; X_j \mid X_k)$ from Section 5.1
of Bravo-Hermsdorff, Busa-Fekete, Ghavamzadeh, Muñoz Medina, and Syed (*Private and
Communication-Efficient Algorithms for Entropy Estimation*, `arXiv:2305.07751v1`).

## Main declarations

- `Papers.arxiv_2305_07751.MultiBatchAdjacent`,
  `Papers.arxiv_2305_07751.rademacherMultiBatchChannel`,
  `Papers.arxiv_2305_07751.rademacherMultiBatchChannel_isDiscreteMarkovKernel`,
  `Papers.arxiv_2305_07751.rademacherMultiBatchChannel_isPureDP`: $k$-batch 1-bit Rademacher
  mechanism and its pure $\alpha$-differential privacy under single-user dataset adjacency.
- `Papers.arxiv_2305_07751.pairMargFst`,
  `Papers.arxiv_2305_07751.pairMargSnd`,
  `Papers.arxiv_2305_07751.pairJointFlat`,
  `Papers.arxiv_2305_07751.finiteMutualInfo`,
  `Papers.arxiv_2305_07751.toReal_mutualInfoRV_eq_finiteMutualInfo`,
  `Papers.arxiv_2305_07751.privateMISampleCountPerBatch`,
  `Papers.arxiv_2305_07751.rademacherMutualInfoEst`,
  `Papers.arxiv_2305_07751.rademacherMutualInfoMeasure`,
  `Papers.arxiv_2305_07751.privateMutualInfo_guarantee`: $(\alpha, \varepsilon, \delta)$-good
  3-batch 1-bit $\alpha$-LDP estimator for mutual information $I(X_i; X_j)$.
- `Papers.arxiv_2305_07751.tripleMarg13`,
  `Papers.arxiv_2305_07751.tripleMarg23`,
  `Papers.arxiv_2305_07751.tripleJointFlat`,
  `Papers.arxiv_2305_07751.tripleMarg3`,
  `Papers.arxiv_2305_07751.finiteCondMutualInfo`,
  `Papers.arxiv_2305_07751.privateCMISampleCountPerBatch`,
  `Papers.arxiv_2305_07751.rademacherCondMutualInfoEst`,
  `Papers.arxiv_2305_07751.rademacherCondMutualInfoMeasure`,
  `Papers.arxiv_2305_07751.privateCondMutualInfo_guarantee`: $(\alpha, \varepsilon, \delta)$-good
  4-batch 1-bit $\alpha$-LDP estimator for conditional mutual information $I(X_i; X_j \mid X_k)$.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open Finset InformationTheory MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2305_07751

private lemma privateEntropySampleCount_mono_card {c₁ c₂ : ℕ} (hc₁ : 2 ≤ c₁) (hc₁₂ : c₁ ≤ c₂)
    {α ε δ : ℝ} (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2) (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    privateEntropySampleCount c₁ α ε δ ≤ privateEntropySampleCount c₂ α ε δ := by
  rw [privateEntropySampleCount_def, privateEntropySampleCount_def]
  apply Nat.ceil_mono
  have hc1R : (2 : ℝ) ≤ (c₁ : ℝ) := by exact_mod_cast hc₁
  have hc12R : (c₁ : ℝ) ≤ (c₂ : ℝ) := by exact_mod_cast hc₁₂
  have hlog_e_nn : 0 ≤ Real.log (2 * (c₁ : ℝ) / ε) :=
    Real.log_nonneg (by rw [one_le_div hε₀]; linarith)
  have hlog_d_nn : 0 ≤ Real.log (2 * (c₁ : ℝ) / δ) :=
    Real.log_nonneg (by rw [one_le_div hδ₀]; linarith)
  have hlog_e_le : Real.log (2 * (c₁ : ℝ) / ε) ≤ Real.log (2 * (c₂ : ℝ) / ε) :=
    Real.log_le_log (by positivity) (by gcongr)
  have hlog_d_le : Real.log (2 * (c₁ : ℝ) / δ) ≤ Real.log (2 * (c₂ : ℝ) / δ) :=
    Real.log_le_log (by positivity) (by gcongr)
  gcongr

/-- Single-user dataset adjacency across $k$ disjoint user batches of size $n$. -/
def MultiBatchAdjacent {k : ℕ} (cs : Fin k → ℕ) (n : ℕ)
    (S S' : ∀ b : Fin k, Fin n → Fin (cs b)) : Prop :=
  ∃ (b₀ : Fin k) (i₀ : Fin n),
    (∀ b : Fin k, b ≠ b₀ → S b = S' b) ∧ (∀ i : Fin n, i ≠ i₀ → S b₀ i = S' b₀ i)

/-- $k$-batch independent 1-bit Rademacher product channel over $k \cdot n$ distinct users. -/
def rademacherMultiBatchChannel (k : ℕ) (cs : Fin k → ℕ) (α : ℝ) (n : ℕ)
    (S : ∀ b : Fin k, Fin n → Fin (cs b)) (T : ∀ b : Fin k, Fin n → RademacherObs (cs b)) : ℝ :=
  ∏ b : Fin k, rademacherProdChannel (cs b) α n (S b) (T b)

/-- `rademacherMultiBatchChannel` is a discrete Markov kernel. -/
theorem rademacherMultiBatchChannel_isDiscreteMarkovKernel (k : ℕ) (cs : Fin k → ℕ) (α : ℝ)
    (n : ℕ) :
    IsDiscreteMarkovKernel (rademacherMultiBatchChannel k cs α n) := by
  have hB : ∀ b : Fin k, IsDiscreteMarkovKernel (rademacherProdChannel (cs b) α n) :=
    fun b ↦ rademacherProdChannel_isDiscreteMarkovKernel (cs b) α n
  rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
  refine ⟨fun S T ↦ Finset.prod_nonneg fun b _ ↦ (hB b).nonneg (S b) (T b), fun S ↦ ?_⟩
  simp_rw [rademacherMultiBatchChannel]
  rw [← Fintype.prod_sum (fun (b : Fin k) (Tb : Fin n → RademacherObs (cs b)) ↦
    rademacherProdChannel (cs b) α n (S b) Tb)]
  exact Finset.prod_eq_one fun b _ ↦ (hB b).sum_eq_one (S b)

/-- For $\alpha \ge 0$, the $k$-batch 1-bit Rademacher mechanism satisfies pure $\alpha$-DP
under single-user adjacency across all $k \cdot n$ users. -/
theorem rademacherMultiBatchChannel_isPureDP (k : ℕ) (cs : Fin k → ℕ) {α : ℝ} (hα : 0 ≤ α)
    (n : ℕ) :
    IsPureDP (MultiBatchAdjacent cs n) (rademacherMultiBatchChannel k cs α n) α := by
  have hB : ∀ b : Fin k, IsDiscreteMarkovKernel (rademacherProdChannel (cs b) α n) :=
    fun b ↦ rademacherProdChannel_isDiscreteMarkovKernel (cs b) α n
  have hDP : ∀ b : Fin k, IsPureDP AdjacentDatasets (rademacherProdChannel (cs b) α n) α :=
    fun b ↦ rademacherProdChannel_isPureDP (cs b) hα n
  rw [isPureDP_iff_pointwise]
  intro S S' ⟨b₀, i₀, hBatch, hUser⟩ T
  simp_rw [rademacherMultiBatchChannel]
  rw [← Finset.mul_prod_erase Finset.univ
      (fun b ↦ rademacherProdChannel (cs b) α n (S b) (T b)) (Finset.mem_univ b₀),
    ← Finset.mul_prod_erase Finset.univ
      (fun b ↦ rademacherProdChannel (cs b) α n (S' b) (T b)) (Finset.mem_univ b₀)]
  have hrest : (∏ b ∈ Finset.univ.erase b₀, rademacherProdChannel (cs b) α n (S b) (T b)) =
      ∏ b ∈ Finset.univ.erase b₀, rademacherProdChannel (cs b) α n (S' b) (T b) :=
    Finset.prod_congr rfl fun b hb ↦ by rw [hBatch b (Finset.ne_of_mem_erase hb)]
  have hrest_nn : 0 ≤ ∏ b ∈ Finset.univ.erase b₀,
      rademacherProdChannel (cs b) α n (S' b) (T b) :=
    Finset.prod_nonneg fun b _ ↦ (hB b).nonneg (S' b) (T b)
  rw [hrest]
  have hAdj₀ : AdjacentDatasets (S b₀) (S' b₀) :=
    (adjacentDatasets_iff (S b₀) (S' b₀)).2 ⟨i₀, hUser⟩
  have h0 := (hDP b₀).pointwise hAdj₀ (T b₀)
  calc rademacherProdChannel (cs b₀) α n (S b₀) (T b₀) *
        ∏ b ∈ Finset.univ.erase b₀, rademacherProdChannel (cs b) α n (S' b) (T b)
      ≤ (Real.exp α * rademacherProdChannel (cs b₀) α n (S' b₀) (T b₀)) *
          ∏ b ∈ Finset.univ.erase b₀, rademacherProdChannel (cs b) α n (S' b) (T b) :=
        mul_le_mul_of_nonneg_right h0 hrest_nn
    _ = Real.exp α * (rademacherProdChannel (cs b₀) α n (S' b₀) (T b₀) *
          ∏ b ∈ Finset.univ.erase b₀, rademacherProdChannel (cs b) α n (S' b) (T b)) := by ring

/-- First marginal of a 2-variable distribution on $\mathrm{Fin}\, c \times \mathrm{Fin}\, c$. -/
def pairMargFst {c : ℕ} (p : Fin c × Fin c → ℝ) (x : Fin c) : ℝ := ∑ y : Fin c, p (x, y)

/-- Pointwise evaluation of `pairMargFst`. -/
@[simp]
lemma pairMargFst_apply {c : ℕ} (p : Fin c × Fin c → ℝ) (x : Fin c) :
    pairMargFst p x = ∑ y : Fin c, p (x, y) := rfl

/-- Second marginal of a 2-variable distribution on $\mathrm{Fin}\, c \times \mathrm{Fin}\, c$. -/
def pairMargSnd {c : ℕ} (p : Fin c × Fin c → ℝ) (y : Fin c) : ℝ := ∑ x : Fin c, p (x, y)

/-- Pointwise evaluation of `pairMargSnd`. -/
@[simp]
lemma pairMargSnd_apply {c : ℕ} (p : Fin c × Fin c → ℝ) (y : Fin c) :
    pairMargSnd p y = ∑ x : Fin c, p (x, y) := rfl

/-- Flattened joint distribution of a pair $(X_i, X_j)$ on $\mathrm{Fin}\, (c \cdot c)$. -/
def pairJointFlat {c : ℕ} (p : Fin c × Fin c → ℝ) (k : Fin (c * c)) : ℝ :=
  p (finProdFinEquiv.symm k)

/-- Pointwise evaluation of `pairJointFlat`. -/
@[simp]
lemma pairJointFlat_apply {c : ℕ} (p : Fin c × Fin c → ℝ) (k : Fin (c * c)) :
    pairJointFlat p k = p (finProdFinEquiv.symm k) := rfl

lemma isProbDist_pairMargFst {c : ℕ} {p : Fin c × Fin c → ℝ} (hp : IsProbDist p) :
    IsProbDist (pairMargFst p) :=
  isProbDist_iff.2 ⟨fun x ↦ Finset.sum_nonneg fun y _ ↦ hp.nonneg (x, y),
    by simp_rw [pairMargFst, ← Fintype.sum_prod_type]; exact hp.sum_eq_one⟩

lemma isProbDist_pairMargSnd {c : ℕ} {p : Fin c × Fin c → ℝ} (hp : IsProbDist p) :
    IsProbDist (pairMargSnd p) :=
  isProbDist_iff.2 ⟨fun y ↦ Finset.sum_nonneg fun x _ ↦ hp.nonneg (x, y),
    by simp_rw [pairMargSnd]; rw [Finset.sum_comm, ← Fintype.sum_prod_type]; exact hp.sum_eq_one⟩

lemma isProbDist_pairJointFlat {c : ℕ} {p : Fin c × Fin c → ℝ} (hp : IsProbDist p) :
    IsProbDist (pairJointFlat p) :=
  isProbDist_iff.2 ⟨fun k ↦ hp.nonneg _,
    by simp_rw [pairJointFlat]; rw [Equiv.sum_comp finProdFinEquiv.symm p]; exact hp.sum_eq_one⟩

/-- Discrete mutual information $I(X_i; X_j) = H(X_i) + H(X_j) - H(X_i, X_j)$. -/
def finiteMutualInfo {c : ℕ} (p : Fin c × Fin c → ℝ) : ℝ :=
  finiteShannonEntropy (pairMargFst p) + finiteShannonEntropy (pairMargSnd p) -
    finiteShannonEntropy (pairJointFlat p)

/-- Unfolding formula for `finiteMutualInfo`. -/
lemma finiteMutualInfo_def {c : ℕ} (p : Fin c × Fin c → ℝ) :
    finiteMutualInfo p =
      finiteShannonEntropy (pairMargFst p) + finiteShannonEntropy (pairMargSnd p) -
        finiteShannonEntropy (pairJointFlat p) := rfl

private lemma shannonEntropyRVReal_toPMF_eq {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {m : ℕ} {p : α → ℝ} (hP : IsProbDist p) (f : α → Fin m) :
    shannonEntropyRVReal f hP.toPMF.toMeasure =
      finiteShannonEntropy (fun y : Fin m ↦ ∑ x : α, if f x = y then p x else 0) := by
  set q : Fin m → ℝ := fun y ↦ ∑ x : α, if f x = y then p x else 0
  have hq : IsProbDist q := isProbDist_iff.2 ⟨
    fun y ↦ Finset.sum_nonneg fun x _ ↦ by split_ifs <;> [exact hP.nonneg x; exact le_rfl], by
      dsimp [q]; rw [Finset.sum_comm]
      have h1 : ∀ x : α, (∑ y : Fin m, if f x = y then p x else 0) = p x := fun x ↦ by simp
      simp_rw [h1]
      exact hP.sum_eq_one⟩
  have hpmf : hP.toPMF.map f = hq.toPMF := by
    ext y
    rw [PMF.map_apply, tsum_fintype, hq.toPMF_apply]
    have hof := ENNReal.ofReal_sum_of_nonneg (s := (Finset.univ : Finset α))
      (f := fun x ↦ if f x = y then p x else 0)
      (fun x _ ↦ by split_ifs <;> [exact hP.nonneg x; exact le_rfl])
    dsimp only [q]
    rw [hof]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hfx : f x = y
    · subst hfx; simp [hP.toPMF_apply]
    · simp [hfx, Ne.symm hfx]
  have hmeas : hP.toPMF.toMeasure.map f = hq.toPMF.toMeasure := by
    rw [PMF.toMeasure_map f hP.toPMF Measurable.of_discrete, hpmf]
  rw [shannonEntropyRVReal_def, hmeas, shannonEntropyReal_toMeasure,
    hq.finiteShannonEntropy_eq_pmfShannonEntropyReal]

/-- Bridge between `PaperLib`'s `mutualInfoRV` and `finiteMutualInfo` on `hp.toPMF.toMeasure`. -/
theorem toReal_mutualInfoRV_eq_finiteMutualInfo {c : ℕ} {p : Fin c × Fin c → ℝ}
    (hp : IsProbDist p) :
    (mutualInfoRV Prod.fst Prod.snd hp.toPMF.toMeasure).toReal = finiteMutualInfo p := by
  have hf : Measurable (Prod.fst : Fin c × Fin c → Fin c) := measurable_fst
  have hs : Measurable (Prod.snd : Fin c × Fin c → Fin c) := measurable_snd
  rw [toReal_mutualInfoRV_eq_add_sub_joint hf.aemeasurable hs.aemeasurable]
  have h1 : shannonEntropyRVReal Prod.fst hp.toPMF.toMeasure =
      finiteShannonEntropy (pairMargFst p) := by
    rw [shannonEntropyRVReal_toPMF_eq hp Prod.fst]
    congr 1; ext x
    rw [Fintype.sum_prod_type]
    have hite : ∀ a : Fin c, (∑ b : Fin c, if a = x then p (a, b) else 0) =
        if a = x then ∑ b : Fin c, p (a, b) else 0 := fun a ↦ by split_ifs <;> simp
    simp_rw [hite]
    simp [pairMargFst]
  have h2 : shannonEntropyRVReal Prod.snd hp.toPMF.toMeasure =
      finiteShannonEntropy (pairMargSnd p) := by
    rw [shannonEntropyRVReal_toPMF_eq hp Prod.snd]
    congr 1; ext y
    rw [Fintype.sum_prod_type]
    dsimp only
    have hite : ∀ a : Fin c, (∑ b : Fin c, if b = y then p (a, b) else 0) = p (a, y) :=
      fun a ↦ by rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ y)]
    rw [Finset.sum_congr rfl fun a _ ↦ hite a]
    rfl
  have h3 : shannonEntropyRVReal (fun ω : Fin c × Fin c ↦ (ω.1, ω.2)) hp.toPMF.toMeasure =
      finiteShannonEntropy (pairJointFlat p) := by
    let e : (Fin c × Fin c) ≃ᵐ Fin (c * c) :=
      ⟨finProdFinEquiv, Measurable.of_discrete, Measurable.of_discrete⟩
    have hcomp : shannonEntropyRVReal (fun ω : Fin c × Fin c ↦ (ω.1, ω.2)) hp.toPMF.toMeasure =
        shannonEntropyRVReal finProdFinEquiv hp.toPMF.toMeasure :=
      (shannonEntropyRVReal_comp_equiv e measurable_id.aemeasurable).symm
    rw [hcomp, shannonEntropyRVReal_toPMF_eq hp finProdFinEquiv]
    congr 1; ext k
    rw [← Equiv.sum_comp finProdFinEquiv.symm]
    simp only [Equiv.apply_symm_apply, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl
  rw [h1, h2, h3, finiteMutualInfo]

/-- Batch size per sub-estimator for private $(\alpha, \varepsilon, \delta)$-good mutual information
estimation: $n = \mathrm{privateEntropySampleCount}(c^2, \alpha, \varepsilon/3, \delta/3)$. -/
def privateMISampleCountPerBatch (c : ℕ) (α ε δ : ℝ) : ℕ :=
  privateEntropySampleCount (c * c) α (ε / 3) (δ / 3)

/-- Unfolding formula for `privateMISampleCountPerBatch`. -/
lemma privateMISampleCountPerBatch_def (c : ℕ) (α ε δ : ℝ) :
    privateMISampleCountPerBatch c α ε δ =
      privateEntropySampleCount (c * c) α (ε / 3) (δ / 3) := rfl

/-- 3-batch 1-bit $\alpha$-LDP estimator $\hat{I}(X_i; X_j) = \hat{H}(X_i) + \hat{H}(X_j) -
\hat{H}(X_i, X_j)$ using $3n$ total user samples. -/
def rademacherMutualInfoEst (c : ℕ) (α : ℝ) (n : ℕ)
    (ω : (Fin n → RademacherObs c) × (Fin n → RademacherObs c) ×
      (Fin n → RademacherObs (c * c))) : ℝ :=
  rademacherEntropyEst c α n ω.1 + rademacherEntropyEst c α n ω.2.1 -
    rademacherEntropyEst (c * c) α n ω.2.2

/-- Joint 3-batch product probability measure on $3n$ independent user transcripts for mutual
information estimation. -/
def rademacherMutualInfoMeasure (c : ℕ) (α : ℝ) {p : Fin c × Fin c → ℝ} (hp : IsProbDist p)
    (n : ℕ) :
    Measure ((Fin n → RademacherObs c) × (Fin n → RademacherObs c) ×
      (Fin n → RademacherObs (c * c))) :=
  (rademacherSampleMeasure c α (isProbDist_pairMargFst hp) n).prod
    ((rademacherSampleMeasure c α (isProbDist_pairMargSnd hp) n).prod
      (rademacherSampleMeasure (c * c) α (isProbDist_pairJointFlat hp) n))

instance rademacherMutualInfoMeasure_isProbabilityMeasure (c : ℕ) (α : ℝ)
    {p : Fin c × Fin c → ℝ} (hp : IsProbDist p) (n : ℕ) :
    IsProbabilityMeasure (rademacherMutualInfoMeasure c α hp n) := by
  rw [rademacherMutualInfoMeasure]; infer_instance

private lemma union_two_compl_le {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {E₁ : Set Ω₁} {E₂ : Set Ω₂} (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂)
    {δ₁ δ₂ : ℝ} (h₁ : 1 - δ₁ ≤ μ₁.real E₁) (h₂ : 1 - δ₂ ≤ μ₂.real E₂) :
    1 - (δ₁ + δ₂) ≤ (μ₁.prod μ₂).real (E₁ ×ˢ E₂) := by
  set B₁ : Set (Ω₁ × Ω₂) := Prod.fst ⁻¹' E₁ᶜ
  set B₂ : Set (Ω₁ × Ω₂) := Prod.snd ⁻¹' E₂ᶜ
  have hB₁ : (μ₁.prod μ₂).real B₁ ≤ δ₁ := by
    have hm : (μ₁.prod μ₂) B₁ = μ₁ E₁ᶜ := by
      calc (μ₁.prod μ₂) (Prod.fst ⁻¹' E₁ᶜ) = (μ₁.prod μ₂).fst E₁ᶜ :=
            (Measure.fst_apply hE₁.compl).symm
        _ = μ₁ E₁ᶜ := by rw [Measure.fst_prod]
    rw [Measure.real, hm, ← Measure.real, measureReal_compl hE₁, probReal_univ]; linarith
  have hB₂ : (μ₁.prod μ₂).real B₂ ≤ δ₂ := by
    have hm : (μ₁.prod μ₂) B₂ = μ₂ E₂ᶜ := by
      calc (μ₁.prod μ₂) (Prod.snd ⁻¹' E₂ᶜ) = (μ₁.prod μ₂).snd E₂ᶜ :=
            (Measure.snd_apply hE₂.compl).symm
        _ = μ₂ E₂ᶜ := by rw [Measure.snd_prod]
    rw [Measure.real, hm, ← Measure.real, measureReal_compl hE₂, probReal_univ]; linarith
  have hsub : (B₁ ∪ B₂)ᶜ ⊆ E₁ ×ˢ E₂ := fun ω hω ↦ by
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_preimage, not_or, not_not,
      Set.mem_prod, B₁, B₂] at hω ⊢
    exact hω
  have hc : 1 - (δ₁ + δ₂) ≤ (μ₁.prod μ₂).real (B₁ ∪ B₂)ᶜ := by
    rw [measureReal_compl ((measurable_fst hE₁.compl).union (measurable_snd hE₂.compl)),
      probReal_univ]
    linarith [measureReal_union_le B₁ B₂ (μ := μ₁.prod μ₂)]
  exact hc.trans (measureReal_mono hsub)

/-- **Private Mutual Information Estimation Guarantee**: for $c \ge 2$, $\alpha \in (0, 1)$,
$\varepsilon \in (0, 1/2]$, and $\delta \in (0, 1)$, using $3n$ total 1-bit $\alpha$-LDP samples
with $n = \mathrm{privateMISampleCountPerBatch}(c, \alpha, \varepsilon, \delta)$,
$\Pr[|\hat{I}(X_i; X_j) - I(X_i; X_j)| \le \varepsilon] \ge 1 - \delta$. -/
theorem privateMutualInfo_guarantee {c : ℕ} (hc : 2 ≤ c) {α ε δ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) {p : Fin c × Fin c → ℝ} (hp : IsProbDist p) :
    1 - δ ≤ (rademacherMutualInfoMeasure c α hp (privateMISampleCountPerBatch c α ε δ)).real
      {ω | |rademacherMutualInfoEst c α (privateMISampleCountPerBatch c α ε δ) ω -
        finiteMutualInfo p| ≤ ε} := by
  set n := privateMISampleCountPerBatch c α ε δ
  have hc2 : 2 ≤ c * c := by nlinarith
  have hn_c : privateEntropySampleCount c α (ε / 3) (δ / 3) ≤ n :=
    privateEntropySampleCount_mono_card hc (Nat.le_mul_self c)
      (by linarith) (by linarith) (by linarith) (by linarith)
  have hb₁ := privateShannonEntropy_guarantee_of_le hc hα₀ hα₁ (by linarith) (by linarith)
    (by linarith) (by linarith) (isProbDist_pairMargFst hp) hn_c
  have hb₂ := privateShannonEntropy_guarantee_of_le hc hα₀ hα₁ (by linarith) (by linarith)
    (by linarith) (by linarith) (isProbDist_pairMargSnd hp) hn_c
  have hb₃ := privateShannonEntropy_guarantee_of_le hc2 hα₀ hα₁
    (ε := ε / 3) (δ := δ / 3) (by linarith) (by linarith) (by linarith) (by linarith)
    (isProbDist_pairJointFlat hp) (le_rfl : n ≤ n)
  have h23 := union_two_compl_le _ _ (Set.toFinite _).measurableSet
    (Set.toFinite _).measurableSet hb₂ hb₃
  have h123 := union_two_compl_le _ _ (Set.toFinite _).measurableSet
    ((Set.toFinite _).measurableSet.prod (Set.toFinite _).measurableSet) hb₁ h23
  have hge : 1 - δ ≤ (rademacherMutualInfoMeasure c α hp n).real
      ({ω | |rademacherEntropyEst c α n ω - finiteShannonEntropy (pairMargFst p)| ≤ ε / 3} ×ˢ
        ({ω | |rademacherEntropyEst c α n ω - finiteShannonEntropy (pairMargSnd p)| ≤ ε / 3} ×ˢ
          {ω | |rademacherEntropyEst (c * c) α n ω -
            finiteShannonEntropy (pairJointFlat p)| ≤ ε / 3})) := by
    rw [rademacherMutualInfoMeasure]
    linarith
  refine hge.trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_prod, Set.mem_ofPred_eq] at hω ⊢
  rcases hω with ⟨h₁, h₂, h₃⟩
  rw [rademacherMutualInfoEst, finiteMutualInfo]
  have hid : (rademacherEntropyEst c α n ω.1 + rademacherEntropyEst c α n ω.2.1 -
      rademacherEntropyEst (c * c) α n ω.2.2) -
      (finiteShannonEntropy (pairMargFst p) + finiteShannonEntropy (pairMargSnd p) -
        finiteShannonEntropy (pairJointFlat p)) =
      ((rademacherEntropyEst c α n ω.1 - finiteShannonEntropy (pairMargFst p)) +
        (rademacherEntropyEst c α n ω.2.1 - finiteShannonEntropy (pairMargSnd p))) -
      (rademacherEntropyEst (c * c) α n ω.2.2 - finiteShannonEntropy (pairJointFlat p)) := by ring
  have htri : |(rademacherEntropyEst c α n ω.1 + rademacherEntropyEst c α n ω.2.1 -
      rademacherEntropyEst (c * c) α n ω.2.2) -
      (finiteShannonEntropy (pairMargFst p) + finiteShannonEntropy (pairMargSnd p) -
        finiteShannonEntropy (pairJointFlat p))| ≤
      |rademacherEntropyEst c α n ω.1 - finiteShannonEntropy (pairMargFst p)| +
      |rademacherEntropyEst c α n ω.2.1 - finiteShannonEntropy (pairMargSnd p)| +
      |rademacherEntropyEst (c * c) α n ω.2.2 - finiteShannonEntropy (pairJointFlat p)| := by
    rw [hid]
    exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith

/-- Marginal $(X_i, X_k)$ on $\mathrm{Fin}\, (c \cdot c)$ of a 3-variable distribution
$p : \mathrm{Fin}\, c \times \mathrm{Fin}\, c \times \mathrm{Fin}\, c \to \mathbb{R}$. -/
def tripleMarg13 {c : ℕ} (p : Fin c × Fin c × Fin c → ℝ) (k : Fin (c * c)) : ℝ :=
  let xz := finProdFinEquiv.symm k
  ∑ y : Fin c, p (xz.1, y, xz.2)

/-- Pointwise evaluation of `tripleMarg13`. -/
@[simp]
lemma tripleMarg13_apply {c : ℕ} (p : Fin c × Fin c × Fin c → ℝ) (k : Fin (c * c)) :
    tripleMarg13 p k =
      let xz := finProdFinEquiv.symm k
      ∑ y : Fin c, p (xz.1, y, xz.2) := rfl

/-- Marginal $(X_j, X_k)$ on $\mathrm{Fin}\, (c \cdot c)$ of a 3-variable distribution. -/
def tripleMarg23 {c : ℕ} (p : Fin c × Fin c × Fin c → ℝ) (k : Fin (c * c)) : ℝ :=
  let yz := finProdFinEquiv.symm k
  ∑ x : Fin c, p (x, yz.1, yz.2)

/-- Pointwise evaluation of `tripleMarg23`. -/
@[simp]
lemma tripleMarg23_apply {c : ℕ} (p : Fin c × Fin c × Fin c → ℝ) (k : Fin (c * c)) :
    tripleMarg23 p k =
      let yz := finProdFinEquiv.symm k
      ∑ x : Fin c, p (x, yz.1, yz.2) := rfl

/-- Flattened 3-variable joint distribution $(X_i, X_j, X_k)$ on
$\mathrm{Fin}\, (c \cdot c \cdot c)$. -/
def tripleJointFlat {c : ℕ} (p : Fin c × Fin c × Fin c → ℝ) (k : Fin (c * c * c)) : ℝ :=
  let u := finProdFinEquiv.symm k
  let xy := finProdFinEquiv.symm u.1
  p (xy.1, xy.2, u.2)

/-- Pointwise evaluation of `tripleJointFlat`. -/
@[simp]
lemma tripleJointFlat_apply {c : ℕ} (p : Fin c × Fin c × Fin c → ℝ) (k : Fin (c * c * c)) :
    tripleJointFlat p k =
      let u := finProdFinEquiv.symm k
      let xy := finProdFinEquiv.symm u.1
      p (xy.1, xy.2, u.2) := rfl

/-- Conditioning marginal $X_k$ on $\mathrm{Fin}\, c$ of a 3-variable distribution. -/
def tripleMarg3 {c : ℕ} (p : Fin c × Fin c × Fin c → ℝ) (z : Fin c) : ℝ :=
  ∑ x : Fin c, ∑ y : Fin c, p (x, y, z)

/-- Pointwise evaluation of `tripleMarg3`. -/
@[simp]
lemma tripleMarg3_apply {c : ℕ} (p : Fin c × Fin c × Fin c → ℝ) (z : Fin c) :
    tripleMarg3 p z = ∑ x : Fin c, ∑ y : Fin c, p (x, y, z) := rfl

private lemma triple_sum_eq_one {c : ℕ} {p : Fin c × Fin c × Fin c → ℝ} (hp : IsProbDist p) :
    ∑ x : Fin c, ∑ y : Fin c, ∑ z : Fin c, p (x, y, z) = 1 := by
  have h := hp.sum_eq_one
  rw [Fintype.sum_prod_type] at h
  simp_rw [Fintype.sum_prod_type] at h
  exact h

lemma isProbDist_tripleMarg13 {c : ℕ} {p : Fin c × Fin c × Fin c → ℝ} (hp : IsProbDist p) :
    IsProbDist (tripleMarg13 p) := by
  refine isProbDist_iff.2 ⟨fun k ↦ Finset.sum_nonneg fun y _ ↦ hp.nonneg _, ?_⟩
  simp_rw [tripleMarg13]
  rw [Equiv.sum_comp finProdFinEquiv.symm (fun xz : Fin c × Fin c ↦ ∑ y : Fin c, p (xz.1, y, xz.2)),
    Fintype.sum_prod_type, Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
  exact triple_sum_eq_one hp

lemma isProbDist_tripleMarg23 {c : ℕ} {p : Fin c × Fin c × Fin c → ℝ} (hp : IsProbDist p) :
    IsProbDist (tripleMarg23 p) := by
  refine isProbDist_iff.2 ⟨fun k ↦ Finset.sum_nonneg fun x _ ↦ hp.nonneg _, ?_⟩
  simp_rw [tripleMarg23]
  rw [Equiv.sum_comp finProdFinEquiv.symm (fun yz : Fin c × Fin c ↦ ∑ x : Fin c, p (x, yz.1, yz.2)),
    Fintype.sum_prod_type]
  dsimp only
  calc ∑ y : Fin c, ∑ z : Fin c, ∑ x : Fin c, p (x, y, z)
      = ∑ y : Fin c, ∑ x : Fin c, ∑ z : Fin c, p (x, y, z) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ x : Fin c, ∑ y : Fin c, ∑ z : Fin c, p (x, y, z) := Finset.sum_comm
    _ = 1 := triple_sum_eq_one hp

lemma isProbDist_tripleJointFlat {c : ℕ} {p : Fin c × Fin c × Fin c → ℝ} (hp : IsProbDist p) :
    IsProbDist (tripleJointFlat p) := by
  refine isProbDist_iff.2 ⟨fun k ↦ hp.nonneg _, ?_⟩
  simp_rw [tripleJointFlat]
  rw [Equiv.sum_comp finProdFinEquiv.symm (fun u : Fin (c * c) × Fin c ↦
    p ((finProdFinEquiv.symm u.1).1, (finProdFinEquiv.symm u.1).2, u.2)), Fintype.sum_prod_type]
  simp_rw [Equiv.sum_comp finProdFinEquiv.symm
    (fun xy : Fin c × Fin c ↦ ∑ z : Fin c, p (xy.1, xy.2, z)), Fintype.sum_prod_type]
  exact triple_sum_eq_one hp

lemma isProbDist_tripleMarg3 {c : ℕ} {p : Fin c × Fin c × Fin c → ℝ} (hp : IsProbDist p) :
    IsProbDist (tripleMarg3 p) := by
  refine isProbDist_iff.2 ⟨fun z ↦ Finset.sum_nonneg fun x _ ↦
    Finset.sum_nonneg fun y _ ↦ hp.nonneg _, ?_⟩
  simp_rw [tripleMarg3]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
  exact triple_sum_eq_one hp

/-- Discrete conditional mutual information $I(X_i; X_j \mid X_k) = H(X_i, X_k) + H(X_j, X_k) -
H(X_i, X_j, X_k) - H(X_k)$. -/
def finiteCondMutualInfo {c : ℕ} (p : Fin c × Fin c × Fin c → ℝ) : ℝ :=
  finiteShannonEntropy (tripleMarg13 p) + finiteShannonEntropy (tripleMarg23 p) -
    finiteShannonEntropy (tripleJointFlat p) - finiteShannonEntropy (tripleMarg3 p)

/-- Unfolding formula for `finiteCondMutualInfo`. -/
lemma finiteCondMutualInfo_def {c : ℕ} (p : Fin c × Fin c × Fin c → ℝ) :
    finiteCondMutualInfo p =
      finiteShannonEntropy (tripleMarg13 p) + finiteShannonEntropy (tripleMarg23 p) -
        finiteShannonEntropy (tripleJointFlat p) - finiteShannonEntropy (tripleMarg3 p) := rfl

/-- Batch size per sub-estimator for private $(\alpha, \varepsilon, \delta)$-good conditional mutual
information estimation:
$n = \mathrm{privateEntropySampleCount}(c^3, \alpha, \varepsilon/4, \delta/4)$. -/
def privateCMISampleCountPerBatch (c : ℕ) (α ε δ : ℝ) : ℕ :=
  privateEntropySampleCount (c * c * c) α (ε / 4) (δ / 4)

/-- Unfolding formula for `privateCMISampleCountPerBatch`. -/
lemma privateCMISampleCountPerBatch_def (c : ℕ) (α ε δ : ℝ) :
    privateCMISampleCountPerBatch c α ε δ =
      privateEntropySampleCount (c * c * c) α (ε / 4) (δ / 4) := rfl

/-- 4-batch 1-bit $\alpha$-LDP estimator $\hat{I}(X_i; X_j \mid X_k) = \hat{H}(X_i, X_k) +
\hat{H}(X_j, X_k) - \hat{H}(X_i, X_j, X_k) - \hat{H}(X_k)$ using $4n$ total user samples. -/
def rademacherCondMutualInfoEst (c : ℕ) (α : ℝ) (n : ℕ)
    (ω : (Fin n → RademacherObs (c * c)) × (Fin n → RademacherObs (c * c)) ×
      (Fin n → RademacherObs (c * c * c)) × (Fin n → RademacherObs c)) : ℝ :=
  rademacherEntropyEst (c * c) α n ω.1 + rademacherEntropyEst (c * c) α n ω.2.1 -
    rademacherEntropyEst (c * c * c) α n ω.2.2.1 - rademacherEntropyEst c α n ω.2.2.2

/-- Joint 4-batch product probability measure on $4n$ independent user transcripts for conditional
mutual information estimation. -/
def rademacherCondMutualInfoMeasure (c : ℕ) (α : ℝ) {p : Fin c × Fin c × Fin c → ℝ}
    (hp : IsProbDist p) (n : ℕ) :
    Measure ((Fin n → RademacherObs (c * c)) × (Fin n → RademacherObs (c * c)) ×
      (Fin n → RademacherObs (c * c * c)) × (Fin n → RademacherObs c)) :=
  (rademacherSampleMeasure (c * c) α (isProbDist_tripleMarg13 hp) n).prod
    ((rademacherSampleMeasure (c * c) α (isProbDist_tripleMarg23 hp) n).prod
      ((rademacherSampleMeasure (c * c * c) α (isProbDist_tripleJointFlat hp) n).prod
        (rademacherSampleMeasure c α (isProbDist_tripleMarg3 hp) n)))

instance rademacherCondMutualInfoMeasure_isProbabilityMeasure (c : ℕ) (α : ℝ)
    {p : Fin c × Fin c × Fin c → ℝ} (hp : IsProbDist p) (n : ℕ) :
    IsProbabilityMeasure (rademacherCondMutualInfoMeasure c α hp n) := by
  rw [rademacherCondMutualInfoMeasure]; infer_instance

/-- **Private Conditional Mutual Information Estimation Guarantee**: for $c \ge 2$,
$\alpha \in (0, 1)$, $\varepsilon \in (0, 1/2]$, and $\delta \in (0, 1)$, using $4n$ total 1-bit
$\alpha$-LDP samples with
$n = \mathrm{privateCMISampleCountPerBatch}(c, \alpha, \varepsilon, \delta)$,
$\Pr[|\hat{I}(X_i; X_j \mid X_k) - I(X_i; X_j \mid X_k)| \le \varepsilon] \ge 1 - \delta$. -/
theorem privateCondMutualInfo_guarantee {c : ℕ} (hc : 2 ≤ c) {α ε δ : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1 / 2)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) {p : Fin c × Fin c × Fin c → ℝ} (hp : IsProbDist p) :
    1 - δ ≤
      (rademacherCondMutualInfoMeasure c α hp (privateCMISampleCountPerBatch c α ε δ)).real
        {ω | |rademacherCondMutualInfoEst c α (privateCMISampleCountPerBatch c α ε δ) ω -
          finiteCondMutualInfo p| ≤ ε} := by
  set n := privateCMISampleCountPerBatch c α ε δ
  have hc2 : 2 ≤ c * c := by nlinarith
  have hc3 : 2 ≤ c * c * c := by nlinarith
  have h13 : c ≤ c * c * c := by nlinarith
  have h23 : c * c ≤ c * c * c := Nat.le_mul_of_pos_right (c * c) (by omega)
  have hn_c : privateEntropySampleCount c α (ε / 4) (δ / 4) ≤ n :=
    privateEntropySampleCount_mono_card hc h13
      (by linarith) (by linarith) (by linarith) (by linarith)
  have hn_cc : privateEntropySampleCount (c * c) α (ε / 4) (δ / 4) ≤ n :=
    privateEntropySampleCount_mono_card hc2 h23
      (by linarith) (by linarith) (by linarith) (by linarith)
  have hb₁ := privateShannonEntropy_guarantee_of_le hc2 hα₀ hα₁ (by linarith) (by linarith)
    (by linarith) (by linarith) (isProbDist_tripleMarg13 hp) hn_cc
  have hb₂ := privateShannonEntropy_guarantee_of_le hc2 hα₀ hα₁ (by linarith) (by linarith)
    (by linarith) (by linarith) (isProbDist_tripleMarg23 hp) hn_cc
  have hb₃ := privateShannonEntropy_guarantee_of_le hc3 hα₀ hα₁
    (ε := ε / 4) (δ := δ / 4) (by linarith) (by linarith) (by linarith) (by linarith)
    (isProbDist_tripleJointFlat hp) (le_rfl : n ≤ n)
  have hb₄ := privateShannonEntropy_guarantee_of_le hc hα₀ hα₁ (by linarith) (by linarith)
    (by linarith) (by linarith) (isProbDist_tripleMarg3 hp) hn_c
  have h34 := union_two_compl_le _ _ (Set.toFinite _).measurableSet
    (Set.toFinite _).measurableSet hb₃ hb₄
  have h234 := union_two_compl_le _ _ (Set.toFinite _).measurableSet
    ((Set.toFinite _).measurableSet.prod (Set.toFinite _).measurableSet) hb₂ h34
  have h1234 := union_two_compl_le _ _ (Set.toFinite _).measurableSet
    ((Set.toFinite _).measurableSet.prod
      ((Set.toFinite _).measurableSet.prod (Set.toFinite _).measurableSet)) hb₁ h234
  have hge : 1 - δ ≤ (rademacherCondMutualInfoMeasure c α hp n).real
      ({ω | |rademacherEntropyEst (c * c) α n ω -
          finiteShannonEntropy (tripleMarg13 p)| ≤ ε / 4} ×ˢ
        ({ω | |rademacherEntropyEst (c * c) α n ω -
            finiteShannonEntropy (tripleMarg23 p)| ≤ ε / 4} ×ˢ
          ({ω | |rademacherEntropyEst (c * c * c) α n ω -
              finiteShannonEntropy (tripleJointFlat p)| ≤ ε / 4} ×ˢ
            {ω | |rademacherEntropyEst c α n ω -
              finiteShannonEntropy (tripleMarg3 p)| ≤ ε / 4}))) := by
    rw [rademacherCondMutualInfoMeasure]
    linarith
  refine hge.trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_prod, Set.mem_ofPred_eq] at hω ⊢
  rcases hω with ⟨h₁, h₂, h₃, h₄⟩
  rw [rademacherCondMutualInfoEst, finiteCondMutualInfo]
  have hid : (rademacherEntropyEst (c * c) α n ω.1 + rademacherEntropyEst (c * c) α n ω.2.1 -
      rademacherEntropyEst (c * c * c) α n ω.2.2.1 - rademacherEntropyEst c α n ω.2.2.2) -
      (finiteShannonEntropy (tripleMarg13 p) + finiteShannonEntropy (tripleMarg23 p) -
        finiteShannonEntropy (tripleJointFlat p) - finiteShannonEntropy (tripleMarg3 p)) =
      ((rademacherEntropyEst (c * c) α n ω.1 - finiteShannonEntropy (tripleMarg13 p)) +
        (rademacherEntropyEst (c * c) α n ω.2.1 - finiteShannonEntropy (tripleMarg23 p))) -
      ((rademacherEntropyEst (c * c * c) α n ω.2.2.1 - finiteShannonEntropy (tripleJointFlat p)) +
        (rademacherEntropyEst c α n ω.2.2.2 - finiteShannonEntropy (tripleMarg3 p))) := by ring
  have htri : |(rademacherEntropyEst (c * c) α n ω.1 + rademacherEntropyEst (c * c) α n ω.2.1 -
      rademacherEntropyEst (c * c * c) α n ω.2.2.1 - rademacherEntropyEst c α n ω.2.2.2) -
      (finiteShannonEntropy (tripleMarg13 p) + finiteShannonEntropy (tripleMarg23 p) -
        finiteShannonEntropy (tripleJointFlat p) - finiteShannonEntropy (tripleMarg3 p))| ≤
      (|rademacherEntropyEst (c * c) α n ω.1 - finiteShannonEntropy (tripleMarg13 p)| +
        |rademacherEntropyEst (c * c) α n ω.2.1 - finiteShannonEntropy (tripleMarg23 p)|) +
      (|rademacherEntropyEst (c * c * c) α n ω.2.2.1 - finiteShannonEntropy (tripleJointFlat p)| +
        |rademacherEntropyEst c α n ω.2.2.2 - finiteShannonEntropy (tripleMarg3 p)|) := by
    rw [hid]
    exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
  linarith

end Papers.arxiv_2305_07751
