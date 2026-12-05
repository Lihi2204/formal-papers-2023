module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Liang, Venugopal V. Veeravalli,
   "Quickest Change Detection With Post-Change Density Estimation", arXiv:2311.15128,
   https://arxiv.org/abs/2311.15128, DOI: https://doi.org/10.1109/tit.2024.3418379. Original
   paper copyright (c) 2024 Yuchen Liang, Venugopal V. Veeravalli, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_15128.Basic

/-!
# Leave-One-Out and Sliding-Window Non-Parametric Density Estimators

Leave-one-out ($\widehat{p}^{n,k}_{-i}$) and sliding-window ($\widehat{p}^w_n$) density estimators,
joint product distributions under i.i.d. sampling, Kullback–Leibler and mean-integrated squared
error (MISE) risks (`klLoss`, `looKLLoss`, `mise`), shift invariance, sample homogeneity, and
polynomial decay predicates (`SatisfiesWindowKLBound`, `SatisfiesWindowMomentTwoBound`,
`SatisfiesLOOKLBound`, `SatisfiesLOOMomentTwoBound`).

## Main declarations

* `Papers.arxiv_2311_15128.IsLOODensityEstimator`, `Papers.arxiv_2311_15128.looSample`,
  `Papers.arxiv_2311_15128.looEstimate`, `Papers.arxiv_2311_15128.windowEstimate`,
  `Papers.arxiv_2311_15128.windowEstimate_eq_looEstimate`.
* `Papers.arxiv_2311_15128.indepFun_looSample_seqObs_iidSeqMeasure`,
  `Papers.arxiv_2311_15128.indepFun_windowTuple_seqObs_iidSeqMeasure`.
* `Papers.arxiv_2311_15128.klLoss`, `Papers.arxiv_2311_15128.looKLLoss`,
  `Papers.arxiv_2311_15128.mise`,
  `Papers.arxiv_2311_15128.SatisfiesWindowKLBound`,
  `Papers.arxiv_2311_15128.SatisfiesWindowMomentTwoBound`,
  `Papers.arxiv_2311_15128.SatisfiesLOOKLBound`,
  `Papers.arxiv_2311_15128.SatisfiesLOOMomentTwoBound`,
  `Papers.arxiv_2311_15128.satisfiesLOOKLBound_iff_satisfiesWindowKLBound`.

## Source correspondence

From `main.tex`:

* `\label{sec:de_property}` (lines 152–209): `IsLOODensityEstimator`, `looSample`, `looEstimate`,
  `windowEstimate`, `windowEstimate_eq_looEstimate`, `klLoss`, `looKLLoss`, `mise`.
* `\label{eq:converg_m1_bound}` (line 170): `SatisfiesWindowKLBound`.
* `\label{eq:converg_m2_bound}` (line 185): `SatisfiesWindowMomentTwoBound`.
* `\label{eq:converg_m1_bound_loo}` (line 196): `SatisfiesLOOKLBound`.
* `\label{eq:converg_m2_bound_loo}` (line 201): `SatisfiesLOOMomentTwoBound`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_15128

local notation "ObsSpace " d:arg => EuclideanSpace ℝ (Fin d)
local notation "TrajSpace " d:arg => ℕ → EuclideanSpace ℝ (Fin d)

section DensityEstimators

private lemma estimator_congr {α β : Type*} (T : (w : ℕ) → (Fin w → α) → β)
    {w₁ w₂ : ℕ} (hw : w₁ = w₂) {s₁ : Fin w₁ → α} {s₂ : Fin w₂ → α}
    (hs : ∀ (j : ℕ) (h₁ : j < w₁) (h₂ : j < w₂), s₁ ⟨j, h₁⟩ = s₂ ⟨j, h₂⟩) :
    T w₁ s₁ = T w₂ s₂ := by subst hw; congr 1; ext ⟨j, hj⟩; exact hs j hj hj

private def blockSwap (s w : ℕ) : ℕ ≃ ℕ where
  toFun t := if t < w then s + t else if t < w + s then t - w else t
  invFun u := if u < s then w + u else if u < s + w then u - s else u
  left_inv t := by dsimp only; split_ifs <;> omega
  right_inv u := by dsimp only; split_ifs <;> omega

private lemma blockSwap_of_lt {s w t : ℕ} (ht : t < w) : blockSwap s w t = s + t := by
  change (if t < w then _ else _) = _; split_ifs; rfl

private def insertAt {m w : ℕ} (hmw : m ≤ w) : ℕ ≃ ℕ where
  toFun t := if t < m then t else if t < w then t + 1 else if t = w then m else t
  invFun u := if u < m then u else if u = m then w else if u ≤ w then u - 1 else u
  left_inv t := by dsimp only; split_ifs <;> omega
  right_inv u := by dsimp only; split_ifs <;> omega

private lemma insertAt_of_lt {m w t : ℕ} (hmw : m ≤ w) (ht : t < m) : insertAt hmw t = t := by
  change (if t < m then _ else _) = _; split_ifs; rfl

private lemma insertAt_of_ge_of_lt {m w t : ℕ} (hmw : m ≤ w) (hmt : m ≤ t) (htw : t < w) :
    insertAt hmw t = t + 1 := by change (if t < m then _ else _) = _; split_ifs <;> omega

private lemma insertAt_self {m w : ℕ} (hmw : m ≤ w) : insertAt hmw w = m := by
  change (if w < m then _ else _) = _; split_ifs <;> omega

private def permSeq {α : Type*} [MeasurableSpace α] (e : ℕ ≃ ℕ) : (ℕ → α) ≃ᵐ (ℕ → α) where
  toFun ω k := ω (e k)
  invFun ω k := ω (e.symm k)
  left_inv ω := funext fun k ↦ by simp
  right_inv ω := funext fun k ↦ by simp
  measurable_toFun := Measurable.of_eval fun k ↦ measurable_pi_apply (e k)
  measurable_invFun := Measurable.of_eval fun k ↦ measurable_pi_apply (e.symm k)

variable {d : ℕ} {μ : Measure (ObsSpace d)}

private lemma map_permSeq_iidSeqMeasure {p : ObsSpace d → ℝ} (hp : IsProbDensity μ p) (e : ℕ ≃ ℕ) :
    (iidSeqMeasure μ p).map (permSeq e) = iidSeqMeasure μ p := by
  let _ := hp.isProbabilityMeasure_densityMeasure
  exact Measure.map_infinitePi_infinitePi_of_inj e.injective

private lemma lintegral_comp_permSeq_iidSeqMeasure {p : ObsSpace d → ℝ}
    (hp : IsProbDensity μ p) (e : ℕ ≃ ℕ) (F : TrajSpace d → ℝ≥0∞) :
    ∫⁻ ω, F (permSeq e ω) ∂iidSeqMeasure μ p = ∫⁻ ω, F ω ∂iidSeqMeasure μ p := by
  rw [← (permSeq e).measurableEmbedding.lintegral_map, map_permSeq_iidSeqMeasure hp e]

/-- Predicate characterizing a measurable family `T` of non-parametric density estimators indexed
by sample size `w ≥ 1`, outputting a probability density relative to `μ` for every sample. -/
def IsLOODensityEstimator (μ : Measure (ObsSpace d))
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ) : Prop :=
  ∀ w, 1 ≤ w → Measurable (Function.uncurry (T w)) ∧
    ∀ s : Fin w → ObsSpace d, IsProbDensity μ (T w s)

theorem isLOODensityEstimator_def (μ : Measure (ObsSpace d))
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ) :
    IsLOODensityEstimator μ T = (∀ w, 1 ≤ w → Measurable (Function.uncurry (T w)) ∧
      ∀ s : Fin w → ObsSpace d, IsProbDensity μ (T w s)) := rfl

@[simp, grind =] theorem isLOODensityEstimator_iff
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ} :
    IsLOODensityEstimator μ T ↔ ∀ w, 1 ≤ w → Measurable (Function.uncurry (T w)) ∧
      ∀ s : Fin w → ObsSpace d, IsProbDensity μ (T w s) := Iff.rfl

/-- Joint measurability of `Function.uncurry (T w)` for `1 ≤ w`. -/
theorem IsLOODensityEstimator.measurable_uncurry
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ} (hT : IsLOODensityEstimator μ T)
    {w : ℕ} (hw : 1 ≤ w) : Measurable (Function.uncurry (T w)) := (hT w hw).1

/-- Output probability-density guarantee `IsProbDensity μ (T w s)` for `1 ≤ w`. -/
theorem IsLOODensityEstimator.isProbDensity
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ} (hT : IsLOODensityEstimator μ T)
    {w : ℕ} (hw : 1 ≤ w) (s : Fin w → ObsSpace d) : IsProbDensity μ (T w s) := (hT w hw).2 s

/-- Leave-one-out sample tuple `X^{[k, n]}_{-i} = (X_k, …, X_{i-1}, X_{i+1}, …, X_n)` of length
`n - k` extracted from `ω : ℕ → α` for `1 ≤ k ≤ i ≤ n`. -/
def looSample {α : Type*} (k n i : ℕ) (ω : ℕ → α) (j : Fin (n - k)) : α :=
  if k + j.1 < i then ω (k - 1 + j.1) else ω (k + j.1)

theorem looSample_def {α : Type*} (k n i : ℕ) (ω : ℕ → α) (j : Fin (n - k)) :
    looSample k n i ω j = if k + j.1 < i then ω (k - 1 + j.1) else ω (k + j.1) := rfl

@[simp, grind =] theorem looSample_self_right {α : Type*} (k n : ℕ) (ω : ℕ → α) (j : Fin (n - k)) :
    looSample k n n ω j = ω (k - 1 + j.1) := by
  rw [looSample_def]
  split_ifs with h
  · rfl
  · omega

/-- `looSample k n i` is measurable with respect to the product `σ`-algebra. -/
@[fun_prop] theorem measurable_looSample {α : Type*} [MeasurableSpace α] (k n i : ℕ) :
    Measurable (looSample (α := α) k n i) :=
  Measurable.of_eval fun j ↦ by
    change Measurable (fun ω : ℕ → α ↦ if k + j.1 < i then ω (k - 1 + j.1) else ω (k + j.1))
    split_ifs <;> exact measurable_pi_apply _

/-- Leave-one-out density estimate `p̂^{n, k}_{-i}` evaluated on `looSample k n i ω`. -/
def looEstimate
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ)
    (k n i : ℕ) (ω : TrajSpace d) (x : ObsSpace d) : ℝ :=
  T (n - k) (looSample k n i ω) x

theorem looEstimate_def
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ)
    (k n i : ℕ) (ω : TrajSpace d) (x : ObsSpace d) :
    looEstimate T k n i ω x = T (n - k) (looSample k n i ω) x := rfl

@[simp, grind =] theorem looEstimate_apply
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ) (k n i : ℕ) (ω : TrajSpace d)
    (x : ObsSpace d) : looEstimate T k n i ω x = T (n - k) (looSample k n i ω) x := rfl

/-- Joint measurability of `(ω, x) ↦ looEstimate T k n i ω x` when `k < n`. -/
theorem IsLOODensityEstimator.measurable_looEstimate
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    (hT : IsLOODensityEstimator μ T) {k n : ℕ} (hkn : k < n) (i : ℕ) :
    Measurable (fun p : TrajSpace d × ObsSpace d ↦ looEstimate T k n i p.1 p.2) :=
  (hT.measurable_uncurry (Nat.sub_pos_of_lt hkn)).comp
    (((measurable_looSample k n i).comp measurable_fst).prodMk measurable_snd)

/-- Sliding-window density estimate `p̂^w_n` formed from `X_{n-w}, …, X_{n-1}`. -/
def windowEstimate
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ)
    (w n : ℕ) (ω : TrajSpace d) (x : ObsSpace d) : ℝ :=
  T w (fun j : Fin w ↦ seqObs d (n - w + j.1) ω) x

theorem windowEstimate_def
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ)
    (w n : ℕ) (ω : TrajSpace d) (x : ObsSpace d) :
    windowEstimate T w n ω x = T w (fun j : Fin w ↦ seqObs d (n - w + j.1) ω) x := rfl

@[simp, grind =] theorem windowEstimate_apply
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ) (w n : ℕ) (ω : TrajSpace d)
    (x : ObsSpace d) :
    windowEstimate T w n ω x = T w (fun j : Fin w ↦ seqObs d (n - w + j.1) ω) x := rfl

/-- Joint measurability of `(ω, x) ↦ windowEstimate T w n ω x` when `1 ≤ w`. -/
theorem IsLOODensityEstimator.measurable_windowEstimate
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    (hT : IsLOODensityEstimator μ T) {w : ℕ} (hw : 1 ≤ w) (n : ℕ) :
    Measurable (fun p : TrajSpace d × ObsSpace d ↦ windowEstimate T w n p.1 p.2) :=
  (hT.measurable_uncurry hw).comp
    (((Measurable.of_eval fun j : Fin w ↦ measurable_seqObs d (n - w + j.1)).comp
      measurable_fst).prodMk measurable_snd)

/-- For `1 ≤ w < n`, `windowEstimate T w n · x` is `obsFiltration d (n - 1)`-measurable. -/
theorem IsLOODensityEstimator.measurable_windowEstimate_obsFiltration
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    (hT : IsLOODensityEstimator μ T) {w n : ℕ} (hw : 1 ≤ w) (hwn : w < n) (x : ObsSpace d) :
    Measurable[obsFiltration d (n - 1)] (fun ω ↦ windowEstimate T w n ω x) := by
  have htuple : Measurable[obsFiltration d (n - 1)]
      (fun ω : TrajSpace d ↦ fun j : Fin w ↦ seqObs d (n - w + j.1) ω) :=
    @Measurable.of_eval _ _ _ (obsFiltration d (n - 1)) _ _ fun j ↦
      measurable_seqObs_obsFiltration (d := d) (ℓ := n - w + j.1) (by omega) (by omega)
  exact ((hT.measurable_uncurry hw).comp (measurable_id.prodMk measurable_const)).comp htuple

/-- Exact bridge `p̂^w_n = p̂^{n, n-w}_{-n}` whenever `w < n`. -/
theorem windowEstimate_eq_looEstimate
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ) {w n : ℕ} (hwn : w < n) :
    windowEstimate T w n = looEstimate T (n - w) n n := by
  ext ω x
  refine estimator_congr (fun m s ↦ T m s x) (Nat.sub_sub_self hwn.le).symm fun j hj1 _ ↦ ?_
  rw [looSample_self_right, seqObs_def]; congr 1; omega

private lemma map_initTuple_prod_eval_iidSeqMeasure {p : ObsSpace d → ℝ}
    (hp : IsProbDensity μ p) (w : ℕ) :
    (iidSeqMeasure μ p).map (fun ω ↦ (fun j : Fin w ↦ ω j.1, ω w)) =
      (Measure.pi (fun _ : Fin w ↦ densityMeasure μ p)).prod (densityMeasure μ p) := by
  let _ := hp.isProbabilityMeasure_densityMeasure
  let _ := hp.isProbabilityMeasure_iidSeqMeasure
  let f : TrajSpace d → Fin w → ObsSpace d := fun ω j ↦ ω j.1
  let g : TrajSpace d → ObsSpace d := fun ω ↦ ω w
  have hf_meas : Measurable f := Measurable.of_eval fun j : Fin w ↦ measurable_pi_apply j.1
  have hg_meas : Measurable g := measurable_pi_apply w
  have hind_fg : IndepFun f g (iidSeqMeasure μ p) := by
    have hfin := (iIndepFun_iidSeqMeasure hp).indepFun_finset (Finset.range w) {w}
      (Finset.disjoint_singleton_right.mpr Finset.notMem_range_self) measurable_pi_apply
    exact hfin.comp
      (Measurable.of_eval fun j : Fin w ↦
        measurable_pi_apply (⟨j.1, Finset.mem_range.mpr j.2⟩ : Finset.range w))
      (measurable_pi_apply (⟨w, Finset.mem_singleton_self w⟩ : ({w} : Finset ℕ)))
  have hmap_f : (iidSeqMeasure μ p).map f = Measure.pi (fun _ : Fin w ↦ densityMeasure μ p) := by
    let eRange : Fin w ≃ Finset.range w :=
      { toFun := fun j ↦ ⟨j.1, Finset.mem_range.mpr j.2⟩
        invFun := fun i ↦ ⟨i.1, Finset.mem_range.mp i.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let Φr := MeasurableEquiv.piCongrLeft (fun _ : Fin w ↦ ObsSpace d) eRange.symm
    have heq : f = Φr ∘ (Finset.range w).restrict := by
      ext ω j : 2
      change ω j.1 = Equiv.piCongrLeft (fun _ : Fin w ↦ ObsSpace d) eRange.symm
        ((Finset.range w).restrict ω) j
      rw [show j = eRange.symm (eRange j) from (eRange.symm_apply_apply j).symm,
        Equiv.piCongrLeft_apply_apply]
      rfl
    rw [heq, ← Measure.map_map Φr.measurable (Finset.measurable_restrict (Finset.range w)),
      iidSeqMeasure_def, Measure.infinitePi_map_restrict]
    exact Measure.pi_map_piCongrLeft eRange.symm (fun _ ↦ densityMeasure μ p)
  rw [IndepFun.map_prod_eq_prod_map_map hf_meas.aemeasurable hg_meas.aemeasurable hind_fg,
    hmap_f, map_eval_iidSeqMeasure hp w]

/-- Joint product distribution of `(looSample k n i, seqObs d i)` under `iidSeqMeasure μ p`
for `1 ≤ k ≤ i ≤ n`. -/
theorem map_looSample_prod_seqObs_iidSeqMeasure {p : ObsSpace d → ℝ}
    (hp : IsProbDensity μ p) {k n i : ℕ} (hk1 : 1 ≤ k) (hki : k ≤ i) (hin : i ≤ n) :
    (iidSeqMeasure μ p).map (fun ω ↦ (looSample k n i ω, seqObs d i ω)) =
      (Measure.pi (fun _ : Fin (n - k) ↦ densityMeasure μ p)).prod (densityMeasure μ p) := by
  have hmw : i - k ≤ n - k := Nat.sub_le_sub_right hin k
  let e : ℕ ≃ ℕ := (insertAt hmw).trans (blockSwap (k - 1) (n - k + 1))
  let Φ := permSeq (α := ObsSpace d) e.symm
  have hcomp : (fun ω : TrajSpace d ↦ (looSample k n i ω, seqObs d i ω)) ∘ Φ =
      fun ω ↦ (fun j : Fin (n - k) ↦ ω j.1, ω (n - k)) := by
    ext ω : 1; refine Prod.ext (funext fun j ↦ ?_) ?_
    · change looSample k n i (Φ ω) j = ω j.1; rw [looSample_def]; split_ifs with hlt
      · have he : e j.1 = k - 1 + j.1 := by
          change blockSwap _ _ (insertAt hmw j.1) = _
          rw [insertAt_of_lt hmw (by omega), blockSwap_of_lt (by omega)]
        change ω (e.symm (k - 1 + j.1)) = ω j.1; rw [← he, e.symm_apply_apply]
      · have he : e j.1 = k + j.1 := by
          change blockSwap _ _ (insertAt hmw j.1) = _
          rw [insertAt_of_ge_of_lt hmw (by omega) j.2, blockSwap_of_lt (by omega)]; omega
        change ω (e.symm (k + j.1)) = ω j.1; rw [← he, e.symm_apply_apply]
    · change ω (e.symm (i - 1)) = ω (n - k)
      have he : e (n - k) = i - 1 := by
        change blockSwap _ _ (insertAt hmw (n - k)) = _
        rw [insertAt_self hmw, blockSwap_of_lt (by omega)]; omega
      rw [← he, e.symm_apply_apply]
  rw [← map_permSeq_iidSeqMeasure hp e.symm,
    Measure.map_map ((measurable_looSample k n i).prodMk (measurable_seqObs d i)) Φ.measurable,
    hcomp, map_initTuple_prod_eval_iidSeqMeasure hp (n - k)]

/-- Under `iidSeqMeasure μ p` (`1 ≤ k ≤ i ≤ n`), `looSample k n i` has product law
`Measure.pi (fun _ : Fin (n - k) ↦ densityMeasure μ p)`. -/
theorem map_looSample_iidSeqMeasure {p : ObsSpace d → ℝ}
    (hp : IsProbDensity μ p) {k n i : ℕ} (hk1 : 1 ≤ k) (hki : k ≤ i) (hin : i ≤ n) :
    (iidSeqMeasure μ p).map (looSample k n i) =
      Measure.pi (fun _ : Fin (n - k) ↦ densityMeasure μ p) := by
  let _ := hp.isProbabilityMeasure_densityMeasure
  have hprod := congrArg (Measure.map Prod.fst)
    (map_looSample_prod_seqObs_iidSeqMeasure hp hk1 hki hin)
  rwa [Measure.map_map measurable_fst
    ((measurable_looSample k n i).prodMk (measurable_seqObs d i)),
    Measure.map_fst_prod, measure_univ, one_smul] at hprod

/-- Under `iidSeqMeasure μ p` (`1 ≤ k ≤ i ≤ n`), `looSample k n i` and `seqObs d i` are
independent. -/
theorem indepFun_looSample_seqObs_iidSeqMeasure {p : ObsSpace d → ℝ}
    (hp : IsProbDensity μ p) {k n i : ℕ} (hk1 : 1 ≤ k) (hki : k ≤ i) (hin : i ≤ n) :
    IndepFun (looSample k n i) (seqObs d i) (iidSeqMeasure μ p) := by
  let _ := hp.isProbabilityMeasure_iidSeqMeasure
  rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_looSample k n i).aemeasurable
      (measurable_seqObs d i).aemeasurable,
    map_looSample_prod_seqObs_iidSeqMeasure hp hk1 hki hin,
    map_looSample_iidSeqMeasure hp hk1 hki hin, map_seqObs_iidSeqMeasure hp i]

/-- Joint product distribution of `(fun j : Fin w ↦ seqObs d (n - w + j.1) ω, seqObs d n ω)`
under `iidSeqMeasure μ p` when `w < n`. -/
theorem map_windowTuple_prod_seqObs_iidSeqMeasure {p : ObsSpace d → ℝ}
    (hp : IsProbDensity μ p) {w n : ℕ} (hwn : w < n) :
    (iidSeqMeasure μ p).map (fun ω ↦ (fun j : Fin w ↦ seqObs d (n - w + j.1) ω, seqObs d n ω)) =
      (Measure.pi (fun _ : Fin w ↦ densityMeasure μ p)).prod (densityMeasure μ p) := by
  let e := blockSwap (n - w - 1) (w + 1)
  let Φ := permSeq (α := ObsSpace d) e.symm
  have hcomp : (fun ω : TrajSpace d ↦
        (fun j : Fin w ↦ seqObs d (n - w + j.1) ω, seqObs d n ω)) ∘ Φ =
      fun ω ↦ (fun j : Fin w ↦ ω j.1, ω w) := by
    ext ω : 1; refine Prod.ext (funext fun j ↦ ?_) ?_
    · change ω (e.symm (n - w + j.1 - 1)) = ω j.1
      have he : e j.1 = n - w + j.1 - 1 := by rw [blockSwap_of_lt (by omega)]; omega
      rw [← he, e.symm_apply_apply]
    · change ω (e.symm (n - 1)) = ω w
      have he : e w = n - 1 := by rw [blockSwap_of_lt (Nat.lt_succ_self w)]; omega
      rw [← he, e.symm_apply_apply]
  have hm : Measurable (fun ω : TrajSpace d ↦
      (fun j : Fin w ↦ seqObs d (n - w + j.1) ω, seqObs d n ω)) :=
    (Measurable.of_eval fun j : Fin w ↦ measurable_seqObs d (n - w + j.1)).prodMk
      (measurable_seqObs d n)
  rw [← map_permSeq_iidSeqMeasure hp e.symm, Measure.map_map hm Φ.measurable,
    hcomp, map_initTuple_prod_eval_iidSeqMeasure hp w]

/-- Under `iidSeqMeasure μ p` (`w < n`), the window tuple and `seqObs d n` are independent. -/
theorem indepFun_windowTuple_seqObs_iidSeqMeasure {p : ObsSpace d → ℝ}
    (hp : IsProbDensity μ p) {w n : ℕ} (hwn : w < n) :
    IndepFun (fun ω (j : Fin w) ↦ seqObs d (n - w + j.1) ω) (seqObs d n) (iidSeqMeasure μ p) := by
  let _ := hp.isProbabilityMeasure_iidSeqMeasure
  let _ := hp.isProbabilityMeasure_densityMeasure
  have hm1 : Measurable (fun ω : TrajSpace d ↦ fun j : Fin w ↦ seqObs d (n - w + j.1) ω) :=
    Measurable.of_eval fun j : Fin w ↦ measurable_seqObs d (n - w + j.1)
  have hprod := map_windowTuple_prod_seqObs_iidSeqMeasure hp hwn
  have hfst : (iidSeqMeasure μ p).map (fun ω (j : Fin w) ↦ seqObs d (n - w + j.1) ω) =
      Measure.pi (fun _ : Fin w ↦ densityMeasure μ p) := by
    have hf := congrArg (Measure.map Prod.fst) hprod
    rwa [Measure.map_map measurable_fst (hm1.prodMk (measurable_seqObs d n)),
      Measure.map_fst_prod, measure_univ, one_smul] at hf
  rw [indepFun_iff_map_prod_eq_prod_map_map hm1.aemeasurable (measurable_seqObs d n).aemeasurable,
    hprod, hfst, map_seqObs_iidSeqMeasure hp n]

private lemma windowEstimate_comp_blockSwap
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ) {w n : ℕ} (hwn : w < n)
    (ω : TrajSpace d) :
    windowEstimate T w n (permSeq (blockSwap (n - w - 1) w).symm ω) =
      windowEstimate T w (w + 1) ω := by
  let e := blockSwap (n - w - 1) w
  ext x; rw [windowEstimate_apply, windowEstimate_apply]
  refine congrArg (fun s ↦ T w s x) (funext fun j ↦ ?_)
  change ω (e.symm (n - w + j.1 - 1)) = ω (w + 1 - w + j.1 - 1)
  have he : e j.1 = n - w + j.1 - 1 := by rw [blockSwap_of_lt j.2]; omega
  rw [← he, e.symm_apply_apply, show w + 1 - w + j.1 - 1 = j.1 by omega]

/-- Expected KL risk `KL-loss(p̂^w_n) = E_p[D(p ‖ p̂^w_n)] ∈ ℝ≥0∞` of `windowEstimate`. -/
noncomputable def klLoss (μ : Measure (ObsSpace d)) (p : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ)
    (w n : ℕ) : ℝ≥0∞ := ∫⁻ ω, densityKLDiv μ p (windowEstimate T w n ω) ∂iidSeqMeasure μ p

theorem klLoss_def (μ : Measure (ObsSpace d)) (p : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ) (w n : ℕ) :
    klLoss μ p T w n = ∫⁻ ω, densityKLDiv μ p (windowEstimate T w n ω) ∂iidSeqMeasure μ p := rfl

/-- Shift invariance of `klLoss`: for `w < n`, `klLoss μ p T w n = klLoss μ p T w (w + 1)`. -/
theorem klLoss_eq_base {p : ObsSpace d → ℝ} (hp : IsProbDensity μ p)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ)
    {w n : ℕ} (hwn : w < n) : klLoss μ p T w n = klLoss μ p T w (w + 1) := by
  rw [klLoss_def, klLoss_def,
    ← lintegral_comp_permSeq_iidSeqMeasure hp (blockSwap (n - w - 1) w).symm]
  exact lintegral_congr fun ω ↦ by rw [windowEstimate_comp_blockSwap T hwn ω]

/-- Expected KL risk `E_p[D(p ‖ p̂^{n, k}_{-i})] ∈ ℝ≥0∞` of `looEstimate`. -/
noncomputable def looKLLoss (μ : Measure (ObsSpace d)) (p : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ)
    (k n i : ℕ) : ℝ≥0∞ := ∫⁻ ω, densityKLDiv μ p (looEstimate T k n i ω) ∂iidSeqMeasure μ p

theorem looKLLoss_def (μ : Measure (ObsSpace d)) (p : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ)
    (k n i : ℕ) :
    looKLLoss μ p T k n i = ∫⁻ ω, densityKLDiv μ p (looEstimate T k n i ω) ∂iidSeqMeasure μ p := rfl

/-- Sample homogeneity: for `1 ≤ k ≤ i ≤ n`,
`looKLLoss μ p T k n i = klLoss μ p T (n - k) (n - k + 1)`. -/
theorem looKLLoss_eq_klLoss {p : ObsSpace d → ℝ} (hp : IsProbDensity μ p)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ)
    {k n i : ℕ} (hk1 : 1 ≤ k) (hki : k ≤ i) (hin : i ≤ n) :
    looKLLoss μ p T k n i = klLoss μ p T (n - k) (n - k + 1) := by
  have hmw : i - k ≤ n - k := Nat.sub_le_sub_right hin k
  let e : ℕ ≃ ℕ := (insertAt hmw).trans (blockSwap (k - 1) (n - k + 1))
  rw [looKLLoss_def, klLoss_def, ← lintegral_comp_permSeq_iidSeqMeasure hp e.symm]
  refine lintegral_congr fun ω ↦ congrArg (densityKLDiv μ p) (funext fun x ↦ ?_)
  rw [looEstimate_apply, windowEstimate_apply]
  refine congrArg (fun s ↦ T (n - k) s x) (funext fun j ↦ ?_)
  change looSample k n i (permSeq e.symm ω) j = ω (n - k + 1 - (n - k) + j.1 - 1)
  rw [show n - k + 1 - (n - k) + j.1 - 1 = j.1 by omega, looSample_def]
  split_ifs with hlt
  · have he : e j.1 = k - 1 + j.1 := by
      change blockSwap _ _ (insertAt hmw j.1) = _
      rw [insertAt_of_lt hmw (by omega), blockSwap_of_lt (by omega)]
    change ω (e.symm (k - 1 + j.1)) = ω j.1; rw [← he, e.symm_apply_apply]
  · have he : e j.1 = k + j.1 := by
      change blockSwap _ _ (insertAt hmw j.1) = _
      rw [insertAt_of_ge_of_lt hmw (by omega) j.2, blockSwap_of_lt (by omega)]; omega
    change ω (e.symm (k + j.1)) = ω j.1; rw [← he, e.symm_apply_apply]

/-- Mean-integrated squared error `MISE(p, p̂^w_n) = E_p[∫ (p̂^w_n(x) - p(x))^2 dμ(x)] ∈ ℝ≥0∞`. -/
noncomputable def mise (μ : Measure (ObsSpace d)) (p : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ)
    (w n : ℕ) : ℝ≥0∞ :=
  ∫⁻ ω, (∫⁻ x, ENNReal.ofReal ((windowEstimate T w n ω x - p x) ^ 2) ∂μ) ∂iidSeqMeasure μ p

theorem mise_def (μ : Measure (ObsSpace d)) (p : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ) (w n : ℕ) :
    mise μ p T w n =
      ∫⁻ ω, (∫⁻ x, ENNReal.ofReal ((windowEstimate T w n ω x - p x) ^ 2) ∂μ)
        ∂iidSeqMeasure μ p := rfl

/-- Shift invariance of `mise`: for `w < n`, `mise μ p T w n = mise μ p T w (w + 1)`. -/
theorem mise_eq_base {p : ObsSpace d → ℝ} (hp : IsProbDensity μ p)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ)
    {w n : ℕ} (hwn : w < n) : mise μ p T w n = mise μ p T w (w + 1) := by
  rw [mise_def, mise_def,
    ← lintegral_comp_permSeq_iidSeqMeasure hp (blockSwap (n - w - 1) w).symm]
  exact lintegral_congr fun ω ↦ by rw [windowEstimate_comp_blockSwap T hwn ω]

/-- Polynomial KL-loss decay `KL-loss(p̂^w_n) ≤ C₁ / w^{β₁}` eventually as `w → ∞` (`w < n`). -/
def SatisfiesWindowKLBound (μ : Measure (ObsSpace d)) (p : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ)
    (C₁ β₁ : ℝ) : Prop :=
  ∀ᶠ w in Filter.atTop, ∀ n, w < n → klLoss μ p T w n ≤ ENNReal.ofReal (C₁ / (w : ℝ) ^ β₁)

theorem satisfiesWindowKLBound_def (μ : Measure (ObsSpace d)) (p : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ)
    (C₁ β₁ : ℝ) : SatisfiesWindowKLBound μ p T C₁ β₁ =
      (∀ᶠ w in Filter.atTop, ∀ n, w < n →
        klLoss μ p T w n ≤ ENNReal.ofReal (C₁ / (w : ℝ) ^ β₁)) := rfl

@[simp, grind =] theorem satisfiesWindowKLBound_iff {p : ObsSpace d → ℝ}
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    {C₁ β₁ : ℝ} : SatisfiesWindowKLBound μ p T C₁ β₁ ↔
      ∀ᶠ w in Filter.atTop, ∀ n, w < n →
        klLoss μ p T w n ≤ ENNReal.ofReal (C₁ / (w : ℝ) ^ β₁) := Iff.rfl

/-- Polynomial second-moment decay `E_p[(log (p(X_n) / p̂^w_n(X_n)))^2] ≤ C₂ / w^{β₂}` eventually
as `w → ∞` (`w < n`), with almost-sure positivity of `p̂^w_n(X_n)`. -/
def SatisfiesWindowMomentTwoBound (μ : Measure (ObsSpace d)) (p : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ)
    (C₂ β₂ : ℝ) : Prop :=
  ∀ᶠ w in Filter.atTop, ∀ n, w < n →
    (∀ᵐ ω ∂iidSeqMeasure μ p, 0 < windowEstimate T w n ω (seqObs d n ω)) ∧
    ∫⁻ ω, ENNReal.ofReal
      ((Real.log (p (seqObs d n ω) / windowEstimate T w n ω (seqObs d n ω))) ^ 2)
      ∂iidSeqMeasure μ p ≤ ENNReal.ofReal (C₂ / (w : ℝ) ^ β₂)

theorem satisfiesWindowMomentTwoBound_def (μ : Measure (ObsSpace d)) (p : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ)
    (C₂ β₂ : ℝ) : SatisfiesWindowMomentTwoBound μ p T C₂ β₂ =
      (∀ᶠ w in Filter.atTop, ∀ n, w < n →
        (∀ᵐ ω ∂iidSeqMeasure μ p, 0 < windowEstimate T w n ω (seqObs d n ω)) ∧
        ∫⁻ ω, ENNReal.ofReal
          ((Real.log (p (seqObs d n ω) / windowEstimate T w n ω (seqObs d n ω))) ^ 2)
          ∂iidSeqMeasure μ p ≤ ENNReal.ofReal (C₂ / (w : ℝ) ^ β₂)) := rfl

@[simp, grind =] theorem satisfiesWindowMomentTwoBound_iff {p : ObsSpace d → ℝ}
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    {C₂ β₂ : ℝ} : SatisfiesWindowMomentTwoBound μ p T C₂ β₂ ↔
      ∀ᶠ w in Filter.atTop, ∀ n, w < n →
        (∀ᵐ ω ∂iidSeqMeasure μ p, 0 < windowEstimate T w n ω (seqObs d n ω)) ∧
        ∫⁻ ω, ENNReal.ofReal
          ((Real.log (p (seqObs d n ω) / windowEstimate T w n ω (seqObs d n ω))) ^ 2)
          ∂iidSeqMeasure μ p ≤ ENNReal.ofReal (C₂ / (w : ℝ) ^ β₂) := Iff.rfl

/-- Polynomial LOO KL-loss decay `looKLLoss ≤ C₁ / (n - k)^{β₁}` as `w = n - k → ∞`. -/
def SatisfiesLOOKLBound (μ : Measure (ObsSpace d)) (p : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ)
    (C₁ β₁ : ℝ) : Prop :=
  ∀ᶠ w in Filter.atTop, ∀ k n i, 1 ≤ k → k ≤ i → i ≤ n → n - k = w →
    looKLLoss μ p T k n i ≤ ENNReal.ofReal (C₁ / ((n - k : ℕ) : ℝ) ^ β₁)

theorem satisfiesLOOKLBound_def (μ : Measure (ObsSpace d)) (p : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ)
    (C₁ β₁ : ℝ) : SatisfiesLOOKLBound μ p T C₁ β₁ =
      (∀ᶠ w in Filter.atTop, ∀ k n i, 1 ≤ k → k ≤ i → i ≤ n → n - k = w →
        looKLLoss μ p T k n i ≤ ENNReal.ofReal (C₁ / ((n - k : ℕ) : ℝ) ^ β₁)) := rfl

@[simp, grind =] theorem satisfiesLOOKLBound_iff {p : ObsSpace d → ℝ}
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ} {C₁ β₁ : ℝ} :
    SatisfiesLOOKLBound μ p T C₁ β₁ ↔
      ∀ᶠ w in Filter.atTop, ∀ k n i, 1 ≤ k → k ≤ i → i ≤ n → n - k = w →
        looKLLoss μ p T k n i ≤ ENNReal.ofReal (C₁ / ((n - k : ℕ) : ℝ) ^ β₁) := Iff.rfl

/-- Equivalence between `SatisfiesLOOKLBound` and `SatisfiesWindowKLBound`. -/
theorem satisfiesLOOKLBound_iff_satisfiesWindowKLBound {p : ObsSpace d → ℝ}
    (hp : IsProbDensity μ p) {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ} {C₁ β₁ : ℝ} :
    SatisfiesLOOKLBound μ p T C₁ β₁ ↔ SatisfiesWindowKLBound μ p T C₁ β₁ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h] with w hw n hwn
    have hnk : n - (n - w) = w := Nat.sub_sub_self hwn.le
    rw [klLoss_def, windowEstimate_eq_looEstimate T hwn, ← looKLLoss_def]
    simpa [hnk] using hw (n - w) n n (Nat.sub_pos_of_lt hwn) (Nat.sub_le n w) le_rfl hnk
  · filter_upwards [h] with w hw k n i hk1 hki hin rfl
    rw [looKLLoss_eq_klLoss hp T hk1 hki hin]
    exact hw (n - k + 1) (Nat.lt_succ_self _)

/-- Polynomial LOO averaged log-ratio second-moment decay condition as `w = n - k → ∞`. -/
def SatisfiesLOOMomentTwoBound (μ : Measure (ObsSpace d)) (p : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ)
    (C₂ β₂ : ℝ) : Prop :=
  ∀ᶠ w in Filter.atTop, ∀ k n, 1 ≤ k → k < n → n - k = w →
    (∀ i ∈ Finset.Icc k n, ∀ᵐ ω ∂iidSeqMeasure μ p, 0 < looEstimate T k n i ω (seqObs d i ω)) ∧
    ∫⁻ ω, ENNReal.ofReal
      (((1 / ((n - k + 1 : ℕ) : ℝ)) *
        ∑ i ∈ Finset.Icc k n, Real.log (p (seqObs d i ω) / looEstimate T k n i ω (seqObs d i ω))) ^
        2)
      ∂iidSeqMeasure μ p ≤ ENNReal.ofReal (C₂ / ((n - k + 1 : ℕ) : ℝ) ^ β₂)

theorem satisfiesLOOMomentTwoBound_def (μ : Measure (ObsSpace d)) (p : ObsSpace d → ℝ)
    (T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ)
    (C₂ β₂ : ℝ) : SatisfiesLOOMomentTwoBound μ p T C₂ β₂ =
      (∀ᶠ w in Filter.atTop, ∀ k n, 1 ≤ k → k < n → n - k = w →
        (∀ i ∈ Finset.Icc k n,
          ∀ᵐ ω ∂iidSeqMeasure μ p, 0 < looEstimate T k n i ω (seqObs d i ω)) ∧
        ∫⁻ ω, ENNReal.ofReal (((1 / ((n - k + 1 : ℕ) : ℝ)) *
          ∑ i ∈ Finset.Icc k n,
            Real.log (p (seqObs d i ω) / looEstimate T k n i ω (seqObs d i ω))) ^ 2)
          ∂iidSeqMeasure μ p ≤ ENNReal.ofReal (C₂ / ((n - k + 1 : ℕ) : ℝ) ^ β₂)) := rfl

@[simp, grind =] theorem satisfiesLOOMomentTwoBound_iff {p : ObsSpace d → ℝ}
    {T : (w : ℕ) → (Fin w → ObsSpace d) → ObsSpace d → ℝ}
    {C₂ β₂ : ℝ} : SatisfiesLOOMomentTwoBound μ p T C₂ β₂ ↔
      ∀ᶠ w in Filter.atTop, ∀ k n, 1 ≤ k → k < n → n - k = w →
        (∀ i ∈ Finset.Icc k n,
          ∀ᵐ ω ∂iidSeqMeasure μ p, 0 < looEstimate T k n i ω (seqObs d i ω)) ∧
        ∫⁻ ω, ENNReal.ofReal (((1 / ((n - k + 1 : ℕ) : ℝ)) *
          ∑ i ∈ Finset.Icc k n,
            Real.log (p (seqObs d i ω) / looEstimate T k n i ω (seqObs d i ω))) ^ 2)
          ∂iidSeqMeasure μ p ≤ ENNReal.ofReal (C₂ / ((n - k + 1 : ℕ) : ℝ) ^ β₂) := Iff.rfl

end DensityEstimators

end Papers.arxiv_2311_15128

end
