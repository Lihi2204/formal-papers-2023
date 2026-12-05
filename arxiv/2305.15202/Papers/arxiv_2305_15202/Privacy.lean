module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaomeng Chen, Wei Jiang, Themistoklis
   Charalambous, Ling Shi, "A Privacy-Preserving Finite-Time Push-Sum based Gradient Method for
   Distributed Optimization over Digraphs", arXiv:2305.15202, https://arxiv.org/abs/2305.15202.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15202.Convergence
public import Papers.arxiv_2305_15202.Defs
public import Papers.arxiv_2305_15202.PushSum

/-!
# Privacy-Preserving Performance Analysis of PrFTPS and PrFTPS-GD (`Section III.D`, `Theorem 2`)

Formalizes the uncertainty-based privacy guarantees of `Algorithm 1` (PrFTPS) and `Algorithm 2`
(PrFTPS-GD) against honest-but-curious node coalitions and external link eavesdroppers from
Xiaomeng Chen, Wei Jiang, Themistoklis Charalambous, and Ling Shi, *"A Privacy-Preserving
Finite-Time Push-Sum based Gradient Method for Distributed Optimization over Digraphs"*
(`arXiv:2305.15202`):

1. **Perturbation invariance (`Situation I` & `Situation II`, `Appendix B`)**: shifting a scalar
   multiple `e = c • x_{m,1}^α(0)` between the `β`-substates of `j` and an in-neighbor `m ∈ N_j^-`
   while adjusting `p_{mm}(0)` and `p_{jm}(0)` by `± 2c` preserves step-`0` weight admissibility,
   the initial state decomposition, all `k ≥ 1` coupled substates, and all denominator trajectories.
2. **Privacy against honest-but-curious nodes (`Theorem 2(1)`)**:
   `honestCurious_privacy` and `honestCurious_privacy_of_loopless`, proving
   `Metric.ediam (honestCuriousUncertainty ...) = ⊤` whenever `j ∉ N` and some neighbor `m ∉ N`
   has nonzero initial `α`-substate (`x_{m,1}^α(0) ≠ 0` if `m ∈ N_j^-`, or `x_{j,1}^α(0) ≠ 0` if
   `m ∈ N_j^+`).
3. **Privacy against external eavesdroppers (`Theorem 2(2)`)**:
   `eavesdropper_privacy`, `eavesdropper_privacy_of_no_selfLoops`, and
   `eavesdropper_privacy_of_subset_arcSet`, proving `Metric.ediam (eavesdropperUncertainty ...) = ⊤`
   whenever an incident directed link (`ε_{jm}` with `m ∈ N_j^-` or `ε_{mj}` with `m ∈ N_j^+`) and
   its sender self-loop are unmonitored by `E_R` with nonzero initial `α`-substate.
4. **Gradient privacy in `PrFTPS-GD` (`Definition 2`) & joint witness**:
   `prftpsGd_gradient_privacy`, `prftpsGd_gradient_privacy_of_subset_arcSet`, and
   `section_iii_privacy_witness`.

## Main declarations

* `honestCurious_privacy`, `honestCurious_privacy_of_loopless`: `Theorem 2(1)` (`Metric.ediam = ⊤`).
* `eavesdropper_privacy`, `eavesdropper_privacy_of_no_selfLoops`,
  `eavesdropper_privacy_of_subset_arcSet`: `Theorem 2(2)` (`Metric.ediam = ⊤`).
* `prftpsGd_gradient_privacy`, `prftpsGd_gradient_privacy_of_subset_arcSet`: gradient privacy
  preservation at each `Algorithm 2` round.
* `section_iii_privacy_witness`: joint non-vacuity witness on `simDigraphFive` (`n = 5`).

## Source correspondence

Corresponds to `pr_arxiv.tex` (`arXiv:2305.15202`):
* `Section II.C` (`\label{dfprivacy}`, L137–L177).
* `Section III.D` (`\label{asp3_1}`, L437–L486) & `Appendix B` (`\label{pt2}`,
  L587–L632).

## Formalization notes

See `Papers/arxiv_2305_15202/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2305_15202/Errata.lean` for the omitted target exclusion `j ∉ N`, the non-vanishing
initial `α`-substate guard (`x_{m,1}^α(0) ≠ 0` / `x_{j,1}^α(0) ≠ 0` required by the division in
Eqs. `(13)`–`(14)`), and the directed edge orientation in `Theorem 2(2)`.
-/

public section

open Filter Set
open scoped ENNReal Matrix Topology

namespace Papers.arxiv_2305_15202

/-! ### 1. Step-`0` Perturbation Invariance (`Appendix B`, Eqs. `(12)`–`(14)`) -/

section PerturbationInvariance

variable {V : Type*} [DecidableEq V]

private def perturbInNeighborWeight (p₀ : Matrix V V ℝ) (j m : V) (c : ℝ) : Matrix V V ℝ :=
  Matrix.of fun r s ↦
    if r = m ∧ s = m then p₀ m m + 2 * c
    else if r = j ∧ s = m then p₀ j m - 2 * c
    else p₀ r s

private def perturbBetaInit {E : Type*} [AddCommGroup E] [Module ℝ E]
    (xβ₀ : V → E) (j m : V) (e : E) : V → E :=
  fun q ↦ if q = j then xβ₀ j + (2 : ℝ) • e else if q = m then xβ₀ m - (2 : ℝ) • e else xβ₀ q

private def perturbInitState {E : Type*} [AddCommGroup E]
    (x₀ : V → E) (j m : V) (e : E) : V → E :=
  fun q ↦ if q = j then x₀ j + e else if q = m then x₀ m - e else x₀ q

private lemma isZeroStepWeight_perturbInNeighborWeight [Fintype V]
    {G : Digraph V} {p₀ : Matrix V V ℝ} {aβα₀ : V → ℝ}
    (hw : IsZeroStepWeight G p₀ aβα₀) {j m : V} (hmj : G.Adj m j) (hjm : j ≠ m) (c : ℝ) :
    IsZeroStepWeight G (perturbInNeighborWeight p₀ j m c) aβα₀ := by
  obtain ⟨hsupp, hcol⟩ := isZeroStepWeight_iff.mp hw
  refine isZeroStepWeight_iff.mpr ⟨fun i r hadj hne ↦ ?_, fun i ↦ ?_⟩
  · simp only [perturbInNeighborWeight, Matrix.of_apply]
    split_ifs with h1 h2
    · exact absurd h1.2.symm (h1.1 ▸ hne.symm)
    · exact absurd (h2.2 ▸ h2.1 ▸ hmj) hadj
    · exact hsupp i r hadj hne
  · by_cases him : i = m
    · subst him
      have hsplit :
          (∑ r : V, perturbInNeighborWeight p₀ j i c r i) =
            (∑ r : V, p₀ r i) +
              ∑ r : V, (if r = i then 2 * c else if r = j then -2 * c else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [perturbInNeighborWeight, Matrix.of_apply, and_true]
        by_cases hri : r = i
        · subst hri
          simp
        · by_cases hrj : r = j <;> simp [hri, hrj, hjm]
          ring
      have hdelta :
          (∑ r : V, (if r = i then 2 * c else if r = j then -2 * c else (0 : ℝ))) = 0 := by
        have h1 :
            (∑ r : V, (if r = i then 2 * c else if r = j then -2 * c else (0 : ℝ))) =
              (∑ r : V, if r = i then (2 * c : ℝ) else 0) +
                ∑ r : V, if r = j then (-2 * c : ℝ) else 0 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          by_cases hri : r = i
          · subst hri
            simp [hjm.symm]
          · by_cases hrj : r = j <;> simp [hri, hrj, hjm]
        rw [h1, Finset.sum_ite_eq', Finset.sum_ite_eq']
        simp
      rw [hsplit, hdelta, add_zero]
      exact hcol i
    · have hcol_eq : (∑ r : V, perturbInNeighborWeight p₀ j m c r i) = ∑ r : V, p₀ r i := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp [perturbInNeighborWeight, him]
      rw [hcol_eq]
      exact hcol i

private lemma isDecompInit_perturbBetaInit {E : Type*} [AddCommGroup E] [Module ℝ E]
    {x₀ xα₀ xβ₀ : V → E} (hinit : IsDecompInit x₀ xα₀ xβ₀) {j m : V} (hjm : j ≠ m) (e : E) :
    IsDecompInit (perturbInitState x₀ j m e) xα₀ (perturbBetaInit xβ₀ j m e) := by
  refine isDecompInit_iff.mpr fun q ↦ ?_
  have hq := (isDecompInit_iff.mp hinit) q
  simp only [perturbInitState, perturbBetaInit]
  by_cases hqj : q = j
  · subst hqj
    simp only [↓reduceIte, smul_add]
    rw [← hq]
    abel
  · by_cases hqm : q = m
    · subst hqm
      simp only [hqj, ↓reduceIte, smul_sub]
      rw [← hq]
      abel
    · simp [hqj, hqm, hq]

private lemma prftpsJointTraj_perturbInNeighbor_one [Fintype V]
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : Digraph V) (p₀ : Matrix V V ℝ) (aβα₀ : V → ℝ) (xα₀ xβ₀ : V → E)
    {j m : V} (hjm : j ≠ m) (c : ℝ) :
    prftpsJointTraj G (perturbInNeighborWeight p₀ j m c) aβα₀ xα₀
        (perturbBetaInit xβ₀ j m (c • xα₀ m)) 1 =
      prftpsJointTraj G p₀ aβα₀ xα₀ xβ₀ 1 := by
  ext s
  cases s with
  | inr r =>
    simp [prftpsJointTraj_one, packDecomp_inr, prftpsBetaOne_def]
  | inl r =>
    simp only [prftpsJointTraj_one, packDecomp_inl, prftpsAlphaOne_def]
    by_cases hrm : r = m
    · subst hrm
      have hsum :
          (∑ q : V, perturbInNeighborWeight p₀ j r c r q • xα₀ q) =
            (∑ q : V, p₀ r q • xα₀ q) + (2 * c) • xα₀ r := by
        have hdiff :
            (∑ q : V, (perturbInNeighborWeight p₀ j r c r q • xα₀ q - p₀ r q • xα₀ q)) =
              (2 * c) • xα₀ r := by
          have hterm : ∀ q : V,
              perturbInNeighborWeight p₀ j r c r q • xα₀ q - p₀ r q • xα₀ q =
                if q = r then (2 * c) • xα₀ r else 0 := fun q ↦ by
            by_cases hqr : q = r
            · subst hqr
              simp [perturbInNeighborWeight, add_smul]
            · simp [perturbInNeighborWeight, hqr]
          simp_rw [hterm]
          rw [Finset.sum_ite_eq']
          simp
        have hsub :
            (∑ q : V, perturbInNeighborWeight p₀ j r c r q • xα₀ q) -
              (∑ q : V, p₀ r q • xα₀ q) = (2 * c) • xα₀ r := by
          rw [← Finset.sum_sub_distrib]
          exact hdiff
        rw [← add_sub_cancel (∑ q : V, p₀ r q • xα₀ q)
          (∑ q : V, perturbInNeighborWeight p₀ j r c r q • xα₀ q), hsub]
      rw [hsum]
      simp only [perturbBetaInit, hjm.symm, ↓reduceIte, smul_smul]
      abel
    · by_cases hrj : r = j
      · subst hrj
        have hsum :
            (∑ q : V, perturbInNeighborWeight p₀ r m c r q • xα₀ q) =
              (∑ q : V, p₀ r q • xα₀ q) - (2 * c) • xα₀ m := by
          have hdiff :
              (∑ q : V, (perturbInNeighborWeight p₀ r m c r q • xα₀ q - p₀ r q • xα₀ q)) =
                -((2 * c) • xα₀ m) := by
            have hterm : ∀ q : V,
                perturbInNeighborWeight p₀ r m c r q • xα₀ q - p₀ r q • xα₀ q =
                  if q = m then -((2 * c) • xα₀ m) else 0 := fun q ↦ by
              by_cases hqm : q = m
              · subst hqm
                simp only [perturbInNeighborWeight, Matrix.of_apply, hjm, false_and, ↓reduceIte,
                  and_self, sub_smul]
                abel
              · simp [perturbInNeighborWeight, hqm]
            simp_rw [hterm]
            rw [Finset.sum_ite_eq']
            simp
          have hsub :
              (∑ q : V, perturbInNeighborWeight p₀ r m c r q • xα₀ q) -
                (∑ q : V, p₀ r q • xα₀ q) = -((2 * c) • xα₀ m) := by
            rw [← Finset.sum_sub_distrib]
            exact hdiff
          rw [← add_sub_cancel (∑ q : V, p₀ r q • xα₀ q)
            (∑ q : V, perturbInNeighborWeight p₀ r m c r q • xα₀ q), hsub, sub_eq_add_neg]
        rw [hsum]
        simp only [perturbBetaInit, ↓reduceIte, smul_smul]
        abel
      · have hsum :
            (∑ q : V, perturbInNeighborWeight p₀ j m c r q • xα₀ q) =
              ∑ q : V, p₀ r q • xα₀ q := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          simp [perturbInNeighborWeight, hrm, hrj]
        rw [hsum]
        simp [perturbBetaInit, hrj, hrm]

private lemma prftpsJointTraj_perturbInNeighbor_eq [Fintype V]
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : Digraph V) (p₀ : Matrix V V ℝ) (aβα₀ : V → ℝ) (xα₀ xβ₀ : V → E)
    {j m : V} (hjm : j ≠ m) (c : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    prftpsJointTraj G (perturbInNeighborWeight p₀ j m c) aβα₀ xα₀
        (perturbBetaInit xβ₀ j m (c • xα₀ m)) k =
      prftpsJointTraj G p₀ aβα₀ xα₀ xβ₀ k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction d with
  | zero => exact prftpsJointTraj_perturbInNeighbor_one G p₀ aβα₀ xα₀ xβ₀ hjm c
  | succ d ih =>
    rw [show d + 1 + 1 = (d + 1) + 1 from rfl, prftpsJointTraj_succ_succ,
      prftpsJointTraj_succ_succ, ih (by omega)]

private lemma prftpsDenomJointTraj_perturbInNeighbor_eq [Fintype V]
    (G : Digraph V) (p₀ : Matrix V V ℝ) (aβα₀ : V → ℝ) (j m : V) (c : ℝ) (k : ℕ) :
    prftpsDenomJointTraj G (perturbInNeighborWeight p₀ j m c) aβα₀ k =
      prftpsDenomJointTraj G p₀ aβα₀ k := by
  induction k with
  | zero => simp [prftpsDenomJointTraj_def]
  | succ k ih =>
    cases k with
    | zero =>
      ext s
      cases s <;>
        simp [prftpsDenomJointTraj_def, prftpsJointTraj_one, packDecomp_inl, packDecomp_inr,
          prftpsAlphaOne_def, prftpsBetaOne_def]
    | succ k =>
      rw [prftpsDenomJointTraj_def, prftpsJointTraj_succ_succ, ← prftpsDenomJointTraj_def, ih,
        prftpsDenomJointTraj_def, prftpsJointTraj_succ_succ]

end PerturbationInvariance

/-! ### 2. Observation Invariance and `Theorem 2` -/

section PrivacyTheorems

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma honestCuriousObs_perturbInNeighbor_eq
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : Digraph V) {N : Set V} (p₀ : Matrix V V ℝ) (aβα₀ : V → ℝ) (xα₀ xβ₀ : V → E)
    {j m : V} (hjN : j ∉ N) (hmN : m ∉ N) (hjm : j ≠ m) (c : ℝ) (k : ℕ) :
    honestCuriousObs G N (perturbInNeighborWeight p₀ j m c) aβα₀ xα₀
        (perturbBetaInit xβ₀ j m (c • xα₀ m)) k =
      honestCuriousObs G N p₀ aβα₀ xα₀ xβ₀ k := by
  cases k with
  | zero =>
    ext a
    · simp [prftpsAlphaTraj_def]
    · simp only [honestCuriousObs_betaSub, prftpsBetaTraj_def, prftpsJointTraj_zero, packDecomp_inr,
        perturbBetaInit]
      have haj : a.1 ≠ j := fun h ↦ hjN (h ▸ a.2)
      have ham : a.1 ≠ m := fun h ↦ hmN (h ▸ a.2)
      simp [haj, ham]
    · simp [prftpsDenomAlphaTraj_def, prftpsDenomJointTraj_def]
    · simp [prftpsDenomBetaTraj_def, prftpsDenomJointTraj_def]
    · simp only [honestCuriousObs_outWeight, ↓reduceIte, perturbInNeighborWeight, Matrix.of_apply]
      have ham : a.1 ≠ m := fun h ↦ hmN (h ▸ a.2)
      simp [ham]
    · simp only [honestCuriousObs_inWeight, ↓reduceIte, perturbInNeighborWeight, Matrix.of_apply]
      have haj : a.1 ≠ j := fun h ↦ hjN (h ▸ a.2)
      have ham : a.1 ≠ m := fun h ↦ hmN (h ▸ a.2)
      simp [haj, ham]
    · simp [prftpsAlphaTraj_def]
    · simp [prftpsDenomAlphaTraj_def, prftpsDenomJointTraj_def]
  | succ k =>
    have htraj := prftpsJointTraj_perturbInNeighbor_eq G p₀ aβα₀ xα₀ xβ₀ hjm c
      (Nat.succ_pos k)
    have hdenom := prftpsDenomJointTraj_perturbInNeighbor_eq G p₀ aβα₀ j m c (k + 1)
    ext a
    · simp [prftpsAlphaTraj_def, htraj]
    · simp [prftpsBetaTraj_def, htraj]
    · simp [prftpsDenomAlphaTraj_def, hdenom]
    · simp [prftpsDenomBetaTraj_def, hdenom]
    · simp
    · simp
    · simp [prftpsAlphaTraj_def, htraj]
    · simp [prftpsDenomAlphaTraj_def, hdenom]

private lemma eavesdropperObs_perturbInNeighbor_eq
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (G : Digraph V) {E_R : Set (V × V)} (p₀ : Matrix V V ℝ) (aβα₀ : V → ℝ) (xα₀ xβ₀ : V → E)
    {j m : V} (hjm : j ≠ m) (hmm : (m, m) ∉ E_R) (hjm_edge : (j, m) ∉ E_R)
    (c : ℝ) (k : ℕ) :
    eavesdropperObs G E_R (perturbInNeighborWeight p₀ j m c) aβα₀ xα₀
        (perturbBetaInit xβ₀ j m (c • xα₀ m)) k =
      eavesdropperObs G E_R p₀ aβα₀ xα₀ xβ₀ k := by
  cases k with
  | zero =>
    ext e
    · simp [prftpsAlphaTraj_def]
    · simp [prftpsDenomAlphaTraj_def, prftpsDenomJointTraj_def]
    · simp only [eavesdropperObs_edgeWeight, ↓reduceIte, perturbInNeighborWeight, Matrix.of_apply]
      have h1 : ¬ (e.1.1 = m ∧ e.1.2 = m) := fun h ↦
        hmm (by rcases e with ⟨⟨u, v⟩, he⟩; simp only at h; rcases h with ⟨rfl, rfl⟩; exact he)
      have h2 : ¬ (e.1.1 = j ∧ e.1.2 = m) := fun h ↦
        hjm_edge (by rcases e with ⟨⟨u, v⟩, he⟩; simp only at h; rcases h with ⟨rfl, rfl⟩; exact he)
      simp [h1, h2]
  | succ k =>
    have htraj := prftpsJointTraj_perturbInNeighbor_eq G p₀ aβα₀ xα₀ xβ₀ hjm c
      (Nat.succ_pos k)
    have hdenom := prftpsDenomJointTraj_perturbInNeighbor_eq G p₀ aβα₀ j m c (k + 1)
    ext e
    · simp [prftpsAlphaTraj_def, htraj]
    · simp [prftpsDenomAlphaTraj_def, hdenom]
    · simp

private lemma ediam_eq_top_of_line_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (x₀ v : E) (hv : v ≠ 0) (hline : ∀ c : ℝ, x₀ + c • v ∈ S) :
    Metric.ediam S = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let c : ℝ := ((r : ℝ) + 1) / ‖v‖
  have hc_nonneg : 0 ≤ c := by positivity
  have hx₀ : x₀ ∈ S := by simpa using hline 0
  have hxc : x₀ + c • v ∈ S := hline c
  have hdist : edist x₀ (x₀ + c • v) = ENNReal.ofReal ((r : ℝ) + 1) := by
    rw [edist_dist, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hc_nonneg]
    dsimp only [c]
    rw [div_mul_cancel₀ _ hv_pos.ne']
  have hr_le : (r : ℝ≥0∞) ≤ ENNReal.ofReal ((r : ℝ) + 1) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  exact hr_le.trans (hdist ▸ Metric.edist_le_ediam_of_mem hx₀ hxc)

/-- **Theorem 2(1)** (`\label{t2}`, honest-but-curious adversary): if `j ∉ N` and there is a
legitimate neighbor `m ∉ N` (`j ≠ m`) such that either `m ∈ N_j^-` with `x_{m,1}^α(0) ≠ 0` or
`m ∈ N_j^+` with `x_{j,1}^α(0) ≠ 0`, then `honestCuriousUncertainty` has infinite extended
diameter (`Metric.ediam = ⊤`) over every horizon `K : ℕ`. -/
theorem honestCurious_privacy
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Digraph V} {N : Set V} {p₀ : Matrix V V ℝ} {aβα₀ : V → ℝ}
    {x₀ xα₀ xβ₀ : V → E} (hw : IsZeroStepWeight G p₀ aβα₀) (hinit : IsDecompInit x₀ xα₀ xβ₀)
    {j : V} (hjN : j ∉ N)
    (hleg : ∃ m : V, m ∉ N ∧ j ≠ m ∧
      ((G.Adj m j ∧ xα₀ m ≠ 0) ∨ (G.Adj j m ∧ xα₀ j ≠ 0)))
    (K : ℕ) :
    Metric.ediam (honestCuriousUncertainty G N p₀ aβα₀ xα₀ xβ₀ K j) = ⊤ := by
  obtain ⟨m, hmN, hjm, hcase⟩ := hleg
  rcases hcase with ⟨hmj, hxm⟩ | ⟨hjm_adj, hxj⟩
  · refine ediam_eq_top_of_line_subset (x₀ j) (xα₀ m) hxm fun c ↦ ?_
    refine mem_honestCuriousUncertainty_iff.mpr
      ⟨perturbInNeighborWeight p₀ j m c, aβα₀, perturbInitState x₀ j m (c • xα₀ m), xα₀,
        perturbBetaInit xβ₀ j m (c • xα₀ m),
        isZeroStepWeight_perturbInNeighborWeight hw hmj hjm c,
        isDecompInit_perturbBetaInit hinit hjm (c • xα₀ m),
        by simp [perturbInitState],
        fun k _ ↦ honestCuriousObs_perturbInNeighbor_eq G p₀ aβα₀ xα₀ xβ₀ hjN hmN hjm c k⟩
  · refine ediam_eq_top_of_line_subset (x₀ j) (xα₀ j) hxj fun c ↦ ?_
    have hj_eq : perturbInitState x₀ m j ((-c) • xα₀ j) j = x₀ j + c • xα₀ j := by
      simp only [perturbInitState, hjm, ↓reduceIte, neg_smul]
      abel
    refine mem_honestCuriousUncertainty_iff.mpr
      ⟨perturbInNeighborWeight p₀ m j (-c), aβα₀,
        perturbInitState x₀ m j ((-c) • xα₀ j), xα₀,
        perturbBetaInit xβ₀ m j ((-c) • xα₀ j),
        isZeroStepWeight_perturbInNeighborWeight hw hjm_adj hjm.symm (-c),
        isDecompInit_perturbBetaInit hinit hjm.symm ((-c) • xα₀ j),
        hj_eq,
        fun k _ ↦ honestCuriousObs_perturbInNeighbor_eq G p₀ aβα₀ xα₀ xβ₀ hmN hjN hjm.symm (-c) k⟩

/-- Loopless digraph specialization of **Theorem 2(1)**: `G.IsLoopless` supplies `j ≠ m`
automatically from adjacency. -/
theorem honestCurious_privacy_of_loopless
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Digraph V} (hloop : G.IsLoopless) {N : Set V} {p₀ : Matrix V V ℝ} {aβα₀ : V → ℝ}
    {x₀ xα₀ xβ₀ : V → E} (hw : IsZeroStepWeight G p₀ aβα₀) (hinit : IsDecompInit x₀ xα₀ xβ₀)
    {j : V} (hjN : j ∉ N)
    (hleg : ∃ m : V, m ∉ N ∧
      ((G.Adj m j ∧ xα₀ m ≠ 0) ∨ (G.Adj j m ∧ xα₀ j ≠ 0)))
    (K : ℕ) :
    Metric.ediam (honestCuriousUncertainty G N p₀ aβα₀ xα₀ xβ₀ K j) = ⊤ := by
  obtain ⟨m, hmN, hcase⟩ := hleg
  have hjm : j ≠ m := by
    rcases hcase with ⟨hmj, _⟩ | ⟨hjm_adj, _⟩
    · exact fun h ↦ hloop.not_adj_self j (h ▸ hmj)
    · exact fun h ↦ hloop.not_adj_self j (h ▸ hjm_adj)
  exact honestCurious_privacy hw hinit hjN ⟨m, hmN, hjm, hcase⟩ K

/-- **Theorem 2(2)** (`\label{t2}`, external eavesdropper): if there is a neighbor `m : V` (`j ≠ m`)
such that either `m ∈ N_j^-` with `(j, m) ∉ E_R`, `(m, m) ∉ E_R`, and `x_{m,1}^α(0) ≠ 0`, or
`m ∈ N_j^+` with `(m, j) ∉ E_R`, `(j, j) ∉ E_R`, and `x_{j,1}^α(0) ≠ 0`, then
`eavesdropperUncertainty` has infinite extended diameter (`Metric.ediam = ⊤`) over every horizon
`K : ℕ`. -/
theorem eavesdropper_privacy
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Digraph V} {E_R : Set (V × V)} {p₀ : Matrix V V ℝ} {aβα₀ : V → ℝ}
    {x₀ xα₀ xβ₀ : V → E} (hw : IsZeroStepWeight G p₀ aβα₀) (hinit : IsDecompInit x₀ xα₀ xβ₀)
    {j : V}
    (hedge : ∃ m : V, j ≠ m ∧
      ((G.Adj m j ∧ (j, m) ∉ E_R ∧ (m, m) ∉ E_R ∧ xα₀ m ≠ 0) ∨
        (G.Adj j m ∧ (m, j) ∉ E_R ∧ (j, j) ∉ E_R ∧ xα₀ j ≠ 0)))
    (K : ℕ) :
    Metric.ediam (eavesdropperUncertainty G E_R p₀ aβα₀ xα₀ xβ₀ K j) = ⊤ := by
  obtain ⟨m, hjm, hcase⟩ := hedge
  rcases hcase with ⟨hmj, hjm_e, hmm_e, hxm⟩ | ⟨hjm_adj, hmj_e, hjj_e, hxj⟩
  · refine ediam_eq_top_of_line_subset (x₀ j) (xα₀ m) hxm fun c ↦ ?_
    refine mem_eavesdropperUncertainty_iff.mpr
      ⟨perturbInNeighborWeight p₀ j m c, aβα₀, perturbInitState x₀ j m (c • xα₀ m), xα₀,
        perturbBetaInit xβ₀ j m (c • xα₀ m),
        isZeroStepWeight_perturbInNeighborWeight hw hmj hjm c,
        isDecompInit_perturbBetaInit hinit hjm (c • xα₀ m),
        by simp [perturbInitState],
        fun k _ ↦ eavesdropperObs_perturbInNeighbor_eq G p₀ aβα₀ xα₀ xβ₀ hjm hmm_e hjm_e c k⟩
  · refine ediam_eq_top_of_line_subset (x₀ j) (xα₀ j) hxj fun c ↦ ?_
    have hj_eq : perturbInitState x₀ m j ((-c) • xα₀ j) j = x₀ j + c • xα₀ j := by
      simp only [perturbInitState, hjm, ↓reduceIte, neg_smul]
      abel
    refine mem_eavesdropperUncertainty_iff.mpr
      ⟨perturbInNeighborWeight p₀ m j (-c), aβα₀,
        perturbInitState x₀ m j ((-c) • xα₀ j), xα₀,
        perturbBetaInit xβ₀ m j ((-c) • xα₀ j),
        isZeroStepWeight_perturbInNeighborWeight hw hjm_adj hjm.symm (-c),
        isDecompInit_perturbBetaInit hinit hjm.symm ((-c) • xα₀ j),
        hj_eq,
        fun k _ ↦
          eavesdropperObs_perturbInNeighbor_eq G p₀ aβα₀ xα₀ xβ₀ hjm.symm hjj_e hmj_e (-c) k⟩

/-- Specialization of **Theorem 2(2)** when `G` is loopless and `E_R` contains no self-loops
(`∀ r : V, (r, r) ∉ E_R`). -/
theorem eavesdropper_privacy_of_no_selfLoops
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Digraph V} (hloop : G.IsLoopless) {E_R : Set (V × V)} (hnoloop : ∀ r : V, (r, r) ∉ E_R)
    {p₀ : Matrix V V ℝ} {aβα₀ : V → ℝ} {x₀ xα₀ xβ₀ : V → E}
    (hw : IsZeroStepWeight G p₀ aβα₀) (hinit : IsDecompInit x₀ xα₀ xβ₀)
    {j : V}
    (hedge : ∃ m : V,
      ((G.Adj m j ∧ (j, m) ∉ E_R ∧ xα₀ m ≠ 0) ∨
        (G.Adj j m ∧ (m, j) ∉ E_R ∧ xα₀ j ≠ 0)))
    (K : ℕ) :
    Metric.ediam (eavesdropperUncertainty G E_R p₀ aβα₀ xα₀ xβ₀ K j) = ⊤ := by
  obtain ⟨m, hcase⟩ := hedge
  rcases hcase with ⟨hmj, hjm_e, hxm⟩ | ⟨hjm_adj, hmj_e, hxj⟩
  · have hjm : j ≠ m := fun h ↦ hloop.not_adj_self j (h ▸ hmj)
    exact eavesdropper_privacy hw hinit ⟨m, hjm, .inl ⟨hmj, hjm_e, hnoloop m, hxm⟩⟩ K
  · have hjm : j ≠ m := fun h ↦ hloop.not_adj_self j (h ▸ hjm_adj)
    exact eavesdropper_privacy hw hinit ⟨m, hjm, .inr ⟨hjm_adj, hmj_e, hnoloop j, hxj⟩⟩ K

/-- Specialization of **Theorem 2(2)** when `G` is loopless and the
eavesdropped edge set `E_R` is a subset of `G`'s directed edges
(`∀ u v, (u, v) ∈ E_R → G.Adj v u`), matching `E_r ⊆ E` in `Section II.C` (`L138`) and
non-transmission of self-weights `p_{jj}(0), p_{mm}(0)` in `Appendix B` (`L631`). -/
theorem eavesdropper_privacy_of_subset_arcSet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Digraph V} (hloop : G.IsLoopless) {E_R : Set (V × V)}
    (hsub : ∀ u v : V, (u, v) ∈ E_R → G.Adj v u)
    {p₀ : Matrix V V ℝ} {aβα₀ : V → ℝ} {x₀ xα₀ xβ₀ : V → E}
    (hw : IsZeroStepWeight G p₀ aβα₀) (hinit : IsDecompInit x₀ xα₀ xβ₀)
    {j : V}
    (hedge : ∃ m : V,
      ((G.Adj m j ∧ (j, m) ∉ E_R ∧ xα₀ m ≠ 0) ∨
        (G.Adj j m ∧ (m, j) ∉ E_R ∧ xα₀ j ≠ 0)))
    (K : ℕ) :
    Metric.ediam (eavesdropperUncertainty G E_R p₀ aβα₀ xα₀ xβ₀ K j) = ⊤ := by
  have hnoloop : ∀ r : V, (r, r) ∉ E_R := fun r hrr ↦ hloop.not_adj_self r (hsub r r hrr)
  exact eavesdropper_privacy_of_no_selfLoops hloop hnoloop hw hinit hedge K

/-! ### 3. Gradient Privacy in `PrFTPS-GD` (`Definition 2`, `Algorithm 2`) & Joint Witness -/

/-- **Gradient privacy preservation in `PrFTPS-GD`** (`Definition 2`, `\label{pr}` & `Section III.D`
L447): at optimization round `t : ℕ`, when `Algorithm 1` is initialized with the decomposition
`(xα₀ t, xβ₀ t)` of the local gradients `i ↦ grad i (x t i)`, the privacy of agent `j`'s gradient
`grad j (x t j)` is preserved against both honest-but-curious coalitions `N` and external
eavesdroppers `E_R`. -/
theorem prftpsGd_gradient_privacy
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Digraph V} (hloop : G.IsLoopless)
    (grad : V → E → E) (x : ℕ → V → E)
    (p₀ : ℕ → Matrix V V ℝ) (aβα₀ : ℕ → V → ℝ) (xα₀ xβ₀ : ℕ → V → E)
    (hw : ∀ t : ℕ, IsZeroStepWeight G (p₀ t) (aβα₀ t))
    (hinit : ∀ t : ℕ, IsDecompInit (fun i : V ↦ grad i (x t i)) (xα₀ t) (xβ₀ t))
    {N : Set V} {E_R : Set (V × V)} (hnoloop : ∀ r : V, (r, r) ∉ E_R)
    {j : V} (hjN : j ∉ N) (t K : ℕ)
    (hleg : ∃ m : V, m ∉ N ∧
      ((G.Adj m j ∧ xα₀ t m ≠ 0) ∨ (G.Adj j m ∧ xα₀ t j ≠ 0)))
    (hedge : ∃ m : V,
      ((G.Adj m j ∧ (j, m) ∉ E_R ∧ xα₀ t m ≠ 0) ∨
        (G.Adj j m ∧ (m, j) ∉ E_R ∧ xα₀ t j ≠ 0))) :
    Metric.ediam (honestCuriousUncertainty G N (p₀ t) (aβα₀ t) (xα₀ t) (xβ₀ t) K j) = ⊤ ∧
      Metric.ediam (eavesdropperUncertainty G E_R (p₀ t) (aβα₀ t) (xα₀ t) (xβ₀ t) K j) = ⊤ :=
  ⟨honestCurious_privacy_of_loopless hloop (hw t) (hinit t) hjN hleg K,
    eavesdropper_privacy_of_no_selfLoops hloop hnoloop (hw t) (hinit t) hedge K⟩

/-- Specialization of **gradient privacy preservation in `PrFTPS-GD`** (`Definition 2`) when `G` is
loopless and `E_R` is a subset of `G`'s directed edges (`∀ u v, (u, v) ∈ E_R → G.Adj v u`). -/
theorem prftpsGd_gradient_privacy_of_subset_arcSet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Digraph V} (hloop : G.IsLoopless)
    (grad : V → E → E) (x : ℕ → V → E)
    (p₀ : ℕ → Matrix V V ℝ) (aβα₀ : ℕ → V → ℝ) (xα₀ xβ₀ : ℕ → V → E)
    (hw : ∀ t : ℕ, IsZeroStepWeight G (p₀ t) (aβα₀ t))
    (hinit : ∀ t : ℕ, IsDecompInit (fun i : V ↦ grad i (x t i)) (xα₀ t) (xβ₀ t))
    {N : Set V} {E_R : Set (V × V)}
    (hsub : ∀ u v : V, (u, v) ∈ E_R → G.Adj v u)
    {j : V} (hjN : j ∉ N) (t K : ℕ)
    (hleg : ∃ m : V, m ∉ N ∧
      ((G.Adj m j ∧ xα₀ t m ≠ 0) ∨ (G.Adj j m ∧ xα₀ t j ≠ 0)))
    (hedge : ∃ m : V,
      ((G.Adj m j ∧ (j, m) ∉ E_R ∧ xα₀ t m ≠ 0) ∨
        (G.Adj j m ∧ (m, j) ∉ E_R ∧ xα₀ t j ≠ 0))) :
    Metric.ediam (honestCuriousUncertainty G N (p₀ t) (aβα₀ t) (xα₀ t) (xβ₀ t) K j) = ⊤ ∧
      Metric.ediam (eavesdropperUncertainty G E_R (p₀ t) (aβα₀ t) (xα₀ t) (xβ₀ t) K j) = ⊤ :=
  ⟨honestCurious_privacy_of_loopless hloop (hw t) (hinit t) hjN hleg K,
    eavesdropper_privacy_of_subset_arcSet hloop hsub (hw t) (hinit t) hedge K⟩

/-- **Joint Non-Vacuity Witness for `Theorem 2`**: on the `n = 5` directed cycle `simDigraphFive`
(`0 → 1 → 2 → 3 → 4 → 0`), for target node `j = 0`, curious coalition `N = {2, 3, 4}` (leaving
out-neighbor `1 ∈ N_0^+ \ N` legitimate), and monitored edge set `E_R` omitting incoming link
`(0, 4)` (`4 ∈ N_0^-`), all hypotheses of `Theorem 2(1)` and `Theorem 2(2)` hold jointly (including
`E_R ⊆ G.arcSet`) and both uncertainty sets have infinite diameter `⊤` at every horizon `K : ℕ`. -/
theorem section_iii_privacy_witness (K : ℕ) :
    let N : Set (Fin 5) := {2, 3, 4}
    let E_R : Set (Fin 5 × Fin 5) := {(1, 0), (2, 1), (3, 2), (4, 3)}
    let p₀ : Matrix (Fin 5) (Fin 5) ℝ := pushSumMatrix simDigraphFive
    let aβα₀ : Fin 5 → ℝ := 0
    let x₀ : Fin 5 → ℝ := fun _ ↦ 1
    let xα₀ : Fin 5 → ℝ := fun _ ↦ 1
    let xβ₀ : Fin 5 → ℝ := fun _ ↦ 1
    simDigraphFive.IsLoopless ∧
      simDigraphFive.IsStronglyConnected ∧
      IsZeroStepWeight simDigraphFive p₀ aβα₀ ∧
      IsDecompInit x₀ xα₀ xβ₀ ∧
      (0 : Fin 5) ∉ N ∧
      (∀ u v : Fin 5, (u, v) ∈ E_R → simDigraphFive.Adj v u) ∧
      Metric.ediam (honestCuriousUncertainty simDigraphFive N p₀ aβα₀ xα₀ xβ₀ K 0) = ⊤ ∧
      Metric.ediam (eavesdropperUncertainty simDigraphFive E_R p₀ aβα₀ xα₀ xβ₀ K 0) = ⊤ := by
  intro N E_R p₀ aβα₀ x₀ xα₀ xβ₀
  have hw : IsZeroStepWeight simDigraphFive p₀ aβα₀ := by
    refine isZeroStepWeight_iff.mpr ⟨fun i r hadj hne ↦ ?_, fun i ↦ ?_⟩
    · classical
      simp only [p₀, pushSumMatrix_apply]
      rw [pushSumWeight_apply]
      simp [hne.symm, hadj]
    · have hcol := Matrix.sum_col_of_mem_colStochastic
        (pushSumMatrix_mem_colStochastic simDigraphFive simDigraphFive_isLoopless) i
      simpa [p₀, aβα₀, pushSumMatrix_apply] using hcol
  have hinit : IsDecompInit x₀ xα₀ xβ₀ := by
    refine isDecompInit_iff.mpr fun i ↦ ?_
    norm_num [x₀, xα₀, xβ₀]
  have hjN : (0 : Fin 5) ∉ N := by simp [N]
  have hsub : ∀ u v : Fin 5, (u, v) ∈ E_R → simDigraphFive.Adj v u := by
    intro u v huv
    simp only [E_R, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at huv
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [simDigraphFive_adj_iff]
  have hleg : ∃ m : Fin 5, m ∉ N ∧
      ((simDigraphFive.Adj m 0 ∧ xα₀ m ≠ 0) ∨ (simDigraphFive.Adj 0 m ∧ xα₀ 0 ≠ 0)) :=
    ⟨1, by simp [N], .inr ⟨(simDigraphFive_adj_iff 0 1).mpr rfl, by norm_num [xα₀]⟩⟩
  have hedge : ∃ m : Fin 5,
      ((simDigraphFive.Adj m 0 ∧ (0, m) ∉ E_R ∧ xα₀ m ≠ 0) ∨
        (simDigraphFive.Adj 0 m ∧ (m, 0) ∉ E_R ∧ xα₀ 0 ≠ 0)) :=
    ⟨4, .inl ⟨(simDigraphFive_adj_iff 4 0).mpr rfl, by simp [E_R], by norm_num [xα₀]⟩⟩
  exact ⟨simDigraphFive_isLoopless,
    simDigraphFive_isStronglyConnected,
    hw,
    hinit,
    hjN,
    hsub,
    honestCurious_privacy_of_loopless simDigraphFive_isLoopless hw hinit hjN hleg K,
    eavesdropper_privacy_of_subset_arcSet simDigraphFive_isLoopless hsub hw hinit hedge K⟩

end PrivacyTheorems

end Papers.arxiv_2305_15202
