
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry A. Pasechnyuk, Michael Persiianov,
   Pavel Dvurechensky, Alexander Gasnikov, "Algorithms for Euclidean-regularised Optimal
   Transport", arXiv:2307.00321 (v2), https://arxiv.org/abs/2307.00321. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00321.SinkhornOps

/-!
# Convergence Analysis of Euclidean Sinkhorn--Knopp and Approximate OT (Section 3.2)

Formalizes the convergence analysis of Section 3.2 of Pasechnyuk–Persiianov–Dvurechensky–Gasnikov
(`arXiv:2307.00321v2`): Lemma 1 (`main.tex:212-218`), Lemma 2 (`main.tex:243-247`), Theorem 3.1
(`main.tex:261-262`), Algorithm 2 (`main.tex:309-323`), and Theorem 3.2 (`main.tex:302-306`),
together with explicit `Fin 2` counterexamples documenting the source discrepancies in Lemma 1 and
Theorem 3.1.

## Main declarations

* `Papers.arxiv_2307_00321.sinkhornUpdateLam_between`,
  `Papers.arxiv_2307_00321.sinkhornUpdateMu_between`,
  `Papers.arxiv_2307_00321.sinkhornIter_span_le`,
  `Papers.arxiv_2307_00321.exists_optimal_dual_span_le`:
  uniform coordinate-span bound `max_i λ_i - min_i λ_i ≤ R` and `max_j μ_j - min_j μ_j ≤ R`
  along all iterates of Algorithm 1 and for optimal dual multipliers `(λ^*, μ^*)` with
  `R = infNorm C + γ` (corrected Lemma 1).
* `Papers.arxiv_2307_00321.sinkhorn_dual_subopt_le`:
  Lemma 2, bounding `φ(λ^*, μ^*) - φ(λ_k, μ_k)` by
  `4 * R * √(n + m) * (‖X_k 1_m - a‖_2 + ‖X_k^T 1_n - b‖_2)`.
* `Papers.arxiv_2307_00321.sinkhornIter_dual_progress`,
  `Papers.arxiv_2307_00321.sinkhorn_iteration_complexity`,
  `Papers.arxiv_2307_00321.sinkhornRun_stopCond_of_ge`:
  corrected one-step dual ascent and Theorem 3.1, proving Algorithm 1 reaches
  `marginalL1Err ≤ ε` in at most `2 + 24 * (n + m)^2 * R / (γ * ε)` iterations.
* `Papers.arxiv_2307_00321.approxOTSinkhorn`,
  `Papers.arxiv_2307_00321.approxOT_sinkhorn_mem_transportPolytope`,
  `Papers.arxiv_2307_00321.isEpsOTOptimal_approxOT_sinkhorn`,
  `Papers.arxiv_2307_00321.isEpsOTOptimal_approxOT_sinkhorn_infNorm`:
  Algorithm 2 and Theorem 3.2, returning an `ε`-optimal feasible transport plan in
  `O((n + m)^2 ‖C‖_∞^2 / ε^2)` iterations.
* `Papers.arxiv_2307_00321.lem_radius_paper_counterexample`,
  `Papers.arxiv_2307_00321.thm_sinkhorn_it_step_counterexample`:
  explicit `2 × 2` (`Fin 2`) counterexamples to the unadjusted radius formula in Lemma 1 and the
  single-step lower bound in Theorem 3.1 of `main.tex`.

## Source correspondence

* Section 3.2 (`main.tex:212-218`): `sinkhornIter_span_le`, `exists_optimal_dual_span_le`,
  `lem_radius_paper_counterexample`.
* Section 3.2 (`main.tex:243-247`): `sinkhorn_dual_subopt_le`.
* Section 3.2 (`main.tex:261-262`): `sinkhornIter_dual_progress`,
  `sinkhorn_iteration_complexity`, `sinkhornRun_stopCond_of_ge`,
  `thm_sinkhorn_it_step_counterexample`.
* Section 3.2 (`main.tex:302-323`):
  `approxOTSinkhorn`, `approxOT_sinkhorn_mem_transportPolytope`,
  `isEpsOTOptimal_approxOT_sinkhorn`, `isEpsOTOptimal_approxOT_sinkhorn_infNorm`.

## Formalization Notes

1. **Lemma 1 (`main.tex:212-241`)**: `main.tex` defines
   `R = ‖C‖_∞ + (γ / min{n, m}) (1 - max_{i,j} {a_i, b_j})` and claims `λ_i ≤ 0, μ_j ≤ 0` via
   an erroneous sum identity (`(n - 1) μ_j / γ + b_j = (1 / γ) ∑_i (-c_{ij} - λ_i - μ_j)`).
   For `n = m = 2`, `C = 0`, `γ = 1`, `a = (1, 0)`, `b = (1/2, 1/2)`, `main.tex` gives `R = 0`,
   whereas `max_i λ_1(i) - min_i λ_1(i) = 1/2 > 0` (`lem_radius_paper_counterexample`). Taking
   `R = ‖C‖_∞ + γ` restores the uniform span bound across all iterations and optimal duals.
2. **Theorem 3.1 (`main.tex:261-293`)**: `main.tex` invokes an unspecified "small enough `γ`"
   hypothesis and claims `φ(λ_+, μ_+) - φ(λ, μ) ≥ (γ / n) ‖a - X 1_m‖_2^2` (and `(γ / n) ε^2` in
   Equation (7)), which fails for `n = m = 2`, `C = 0`, `γ = 1`, `a = (1/2, 1/2)`,
   `b = (1, 0)` where `φ(λ_1, 0) - φ(0, 0) = 1/8 < 1/4` (`thm_sinkhorn_it_step_counterexample`).
   Using coordinate block smoothness `m / γ` and `n / γ` yields unconditional per-step ascent
   `(γ / (2 * (n + m))) ‖∇φ(λ_k, μ_k)‖_2^2` and iteration bound
   `2 + 24 * (n + m)^2 * R / (γ * ε)` (giving `O((n + m)^2 ‖C‖_∞^2 / ε^2)` in Theorem 3.2).
-/

public section

noncomputable section

open scoped BigOperators Matrix.Norms.Frobenius RealInnerProductSpace

namespace Papers.arxiv_2307_00321

/-! ### Lemma 1: Uniform dual iterate span bound -/

section RadiusBound

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- After updating `λ' := sinkhornUpdateLam C γ a mu`, every coordinate satisfies
`-(infNorm C + γ) - min_j μ_j ≤ λ'_i ≤ -min_j μ_j` whenever `0 ≤ C`, `0 < γ`, and `a` is a
simplex vector. -/
theorem sinkhornUpdateLam_between [Nonempty κ] {C : Matrix ι κ ℝ} (hC : ∀ i j, 0 ≤ C i j)
    {γ : ℝ} (hγ : 0 < γ) {a : ι → ℝ} (ha : isSimplexVec a) (mu : κ → ℝ) (i : ι) :
    -(infNorm C + γ) - Finset.univ.inf' Finset.univ_nonempty mu ≤
        sinkhornUpdateLam C γ a mu i ∧
      sinkhornUpdateLam C γ a mu i ≤ -Finset.univ.inf' Finset.univ_nonempty mu := by
  set mumin : ℝ := Finset.univ.inf' Finset.univ_nonempty mu
  set lam' : ℝ := sinkhornUpdateLam C γ a mu i
  have hrow : rowPosSum C mu i lam' = γ * a i :=
    rowPosSum_sinkhornUpdateLam C hγ ha.nonneg mu i
  refine ⟨?_, ?_⟩
  · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty mu
    have hterm : -C i j₀ - lam' - mu j₀ ≤ rowPosSum C mu i lam' := by
      rw [rowPosSum_def]
      calc -C i j₀ - lam' - mu j₀
          ≤ max 0 (-C i j₀ - lam' - mu j₀) := le_max_right _ _
        _ ≤ ∑ j : κ, max 0 (-C i j - lam' - mu j) :=
            Finset.single_le_sum (fun j _ ↦ le_max_left 0 (-C i j - lam' - mu j))
              (Finset.mem_univ j₀)
    have hga : γ * a i ≤ γ := mul_le_of_le_one_right hγ.le (ha.le_one i)
    have hCbd : C i j₀ ≤ infNorm C := apply_le_infNorm C i j₀
    have hmueq : mu j₀ = mumin := hj₀.symm
    linarith
  · rcases (ha.nonneg i).eq_or_lt with hai0 | haipos
    · have hxs : ((Finset.univ : Finset κ).toList.map fun j ↦ C i j + mu j) ≠ [] := by
        simp [Finset.univ_nonempty.ne_empty]
      have hzero : lam' = -((opInsertSort
          (Finset.univ.toList.map fun j ↦ C i j + mu j)).val.getD 0 0) := by
        rw [show lam' = sinkhornUpdateLam C γ a mu i from rfl, sinkhornUpdateLam_def,
          ← hai0, mul_zero]
        exact orderStatRoot_zero_eq _ hxs
      have hperm := perm_opInsertSort (Finset.univ.toList.map fun j ↦ C i j + mu j)
      have hmem0 : (opInsertSort
          (Finset.univ.toList.map fun j ↦ C i j + mu j)).val.getD 0 0 ∈
          Finset.univ.toList.map fun j ↦ C i j + mu j := by
        apply hperm.mem_iff.1
        have hlen : (opInsertSort
            (Finset.univ.toList.map fun j ↦ C i j + mu j)).val.length =
            (Finset.univ.toList.map fun j ↦ C i j + mu j).length :=
          length_opInsertSort _
        have hpos : 0 < (opInsertSort
            (Finset.univ.toList.map fun j ↦ C i j + mu j)).val.length :=
          hlen ▸ List.length_pos_of_ne_nil hxs
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos, Option.getD_some]
        exact List.getElem_mem hpos
      obtain ⟨j₁, _, hj₁⟩ := List.mem_map.1 hmem0
      have hmu_le : mumin ≤ mu j₁ := Finset.inf'_le mu (Finset.mem_univ j₁)
      have hC_nn : 0 ≤ C i j₁ := hC i j₁
      linarith
    · by_contra hgt
      push Not at hgt
      have hall0 : ∀ j : κ, max 0 (-C i j - lam' - mu j) = 0 := fun j ↦ by
        have hmu_le : mumin ≤ mu j := Finset.inf'_le mu (Finset.mem_univ j)
        have hC_nn : 0 ≤ C i j := hC i j
        exact max_eq_left (by linarith)
      have hsum0 : rowPosSum C mu i lam' = 0 := by
        rw [rowPosSum_def]
        simp [hall0]
      have hgapos : 0 < γ * a i := mul_pos hγ haipos
      linarith

/-- After updating `μ' := sinkhornUpdateMu C γ b lam`, every coordinate satisfies
`-(infNorm C + γ) - min_i λ_i ≤ μ'_j ≤ -min_i λ_i` whenever `0 ≤ C`, `0 < γ`, and `b` is a
simplex vector. -/
theorem sinkhornUpdateMu_between [Nonempty ι] {C : Matrix ι κ ℝ} (hC : ∀ i j, 0 ≤ C i j)
    {γ : ℝ} (hγ : 0 < γ) {b : κ → ℝ} (hb : isSimplexVec b) (lam : ι → ℝ) (j : κ) :
    -(infNorm C + γ) - Finset.univ.inf' Finset.univ_nonempty lam ≤
        sinkhornUpdateMu C γ b lam j ∧
      sinkhornUpdateMu C γ b lam j ≤ -Finset.univ.inf' Finset.univ_nonempty lam := by
  set lammin : ℝ := Finset.univ.inf' Finset.univ_nonempty lam
  set mu' : ℝ := sinkhornUpdateMu C γ b lam j
  have hcol : colPosSum C lam j mu' = γ * b j :=
    colPosSum_sinkhornUpdateMu C hγ hb.nonneg lam j
  refine ⟨?_, ?_⟩
  · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty lam
    have hterm : -C i₀ j - lam i₀ - mu' ≤ colPosSum C lam j mu' := by
      rw [colPosSum_def]
      calc -C i₀ j - lam i₀ - mu'
          ≤ max 0 (-C i₀ j - lam i₀ - mu') := le_max_right _ _
        _ ≤ ∑ i : ι, max 0 (-C i j - lam i - mu') :=
            Finset.single_le_sum (fun i _ ↦ le_max_left 0 (-C i j - lam i - mu'))
              (Finset.mem_univ i₀)
    have hgb : γ * b j ≤ γ := mul_le_of_le_one_right hγ.le (hb.le_one j)
    have hCbd : C i₀ j ≤ infNorm C := apply_le_infNorm C i₀ j
    have hlameq : lam i₀ = lammin := hi₀.symm
    linarith
  · rcases (hb.nonneg j).eq_or_lt with hbj0 | hbjpos
    · have hxs : ((Finset.univ : Finset ι).toList.map fun i ↦ C i j + lam i) ≠ [] := by
        simp [Finset.univ_nonempty.ne_empty]
      have hzero : mu' = -((opInsertSort
          (Finset.univ.toList.map fun i ↦ C i j + lam i)).val.getD 0 0) := by
        rw [show mu' = sinkhornUpdateMu C γ b lam j from rfl, sinkhornUpdateMu_def,
          ← hbj0, mul_zero]
        exact orderStatRoot_zero_eq _ hxs
      have hperm := perm_opInsertSort (Finset.univ.toList.map fun i ↦ C i j + lam i)
      have hmem0 : (opInsertSort
          (Finset.univ.toList.map fun i ↦ C i j + lam i)).val.getD 0 0 ∈
          Finset.univ.toList.map fun i ↦ C i j + lam i := by
        apply hperm.mem_iff.1
        have hlen : (opInsertSort
            (Finset.univ.toList.map fun i ↦ C i j + lam i)).val.length =
            (Finset.univ.toList.map fun i ↦ C i j + lam i).length :=
          length_opInsertSort _
        have hpos : 0 < (opInsertSort
            (Finset.univ.toList.map fun i ↦ C i j + lam i)).val.length :=
          hlen ▸ List.length_pos_of_ne_nil hxs
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hpos, Option.getD_some]
        exact List.getElem_mem hpos
      obtain ⟨i₁, _, hi₁⟩ := List.mem_map.1 hmem0
      have hlam_le : lammin ≤ lam i₁ := Finset.inf'_le lam (Finset.mem_univ i₁)
      have hC_nn : 0 ≤ C i₁ j := hC i₁ j
      linarith
    · by_contra hgt
      push Not at hgt
      have hall0 : ∀ i : ι, max 0 (-C i j - lam i - mu') = 0 := fun i ↦ by
        have hlam_le : lammin ≤ lam i := Finset.inf'_le lam (Finset.mem_univ i)
        have hC_nn : 0 ≤ C i j := hC i j
        exact max_eq_left (by linarith)
      have hsum0 : colPosSum C lam j mu' = 0 := by
        rw [colPosSum_def]
        simp [hall0]
      have hgbpos : 0 < γ * b j := mul_pos hγ hbjpos
      linarith

/-- **Lemma 1 (`main.tex:212-218`, uniform coordinate span bound)**: along every iteration `k`
of Algorithm 1 with `R = infNorm C + γ`, both dual blocks have coordinate oscillation at most `R`,
and every pairwise sum `|λ_k(i) + μ_k(j)|` is bounded by `2 * R`. -/
theorem sinkhornIter_span_le {C : Matrix ι κ ℝ} (hC : ∀ i j, 0 ≤ C i j)
    {γ : ℝ} (hγ : 0 < γ) {a : ι → ℝ} {b : κ → ℝ}
    (ha : isSimplexVec a) (hb : isSimplexVec b) (k : ℕ) :
    let p := sinkhornIter C γ a b k
    let R := infNorm C + γ
    (∀ i₁ i₂, p.1 i₁ - p.1 i₂ ≤ R) ∧
    (∀ j₁ j₂, p.2 j₁ - p.2 j₂ ≤ R) ∧
    (∀ i j, |p.1 i + p.2 j| ≤ 2 * R) := by
  have : Nonempty ι := ha.nonempty
  have : Nonempty κ := hb.nonempty
  set R : ℝ := infNorm C + γ
  have hR : 0 ≤ R := add_nonneg (infNorm_nonneg C) hγ.le
  induction k with
  | zero =>
    simp only [sinkhornIter_zero, Pi.zero_apply, sub_zero, add_zero, abs_zero]
    exact ⟨fun _ _ ↦ hR, fun _ _ ↦ hR, fun _ _ ↦ by linarith⟩
  | succ k ih =>
    obtain ⟨ih_lam, ih_mu, _⟩ := ih
    set pk := sinkhornIter C γ a b k
    dsimp only
    rw [sinkhornIter_succ, sinkhornStep_def]
    by_cases hk : Even k
    · simp only [hk, ↓reduceIte]
      have hlam_bd : ∀ i, -R - Finset.univ.inf' Finset.univ_nonempty pk.2 ≤
          sinkhornUpdateLam C γ a pk.2 i ∧
          sinkhornUpdateLam C γ a pk.2 i ≤ -Finset.univ.inf' Finset.univ_nonempty pk.2 :=
        fun i ↦ sinkhornUpdateLam_between hC hγ ha pk.2 i
      refine ⟨fun i₁ i₂ ↦ ?_, ih_mu, fun i j ↦ ?_⟩
      · linarith [(hlam_bd i₁).2, (hlam_bd i₂).1]
      · have hmumin_le : Finset.univ.inf' Finset.univ_nonempty pk.2 ≤ pk.2 j :=
          Finset.inf'_le pk.2 (Finset.mem_univ j)
        obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty pk.2
        have hmu_diff : pk.2 j - Finset.univ.inf' Finset.univ_nonempty pk.2 ≤ R := by
          rw [hj₀]; exact ih_mu j j₀
        exact abs_le.2 ⟨by linarith [(hlam_bd i).1], by linarith [(hlam_bd i).2]⟩
    · simp only [hk, ↓reduceIte]
      have hmu_bd : ∀ j, -R - Finset.univ.inf' Finset.univ_nonempty pk.1 ≤
          sinkhornUpdateMu C γ b pk.1 j ∧
          sinkhornUpdateMu C γ b pk.1 j ≤ -Finset.univ.inf' Finset.univ_nonempty pk.1 :=
        fun j ↦ sinkhornUpdateMu_between hC hγ hb pk.1 j
      refine ⟨ih_lam, fun j₁ j₂ ↦ ?_, fun i j ↦ ?_⟩
      · linarith [(hmu_bd j₁).2, (hmu_bd j₂).1]
      · have hlammin_le : Finset.univ.inf' Finset.univ_nonempty pk.1 ≤ pk.1 i :=
          Finset.inf'_le pk.1 (Finset.mem_univ i)
        obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty pk.1
        have hlam_diff : pk.1 i - Finset.univ.inf' Finset.univ_nonempty pk.1 ≤ R := by
          rw [hi₀]; exact ih_lam i i₀
        exact abs_le.2 ⟨by linarith [(hmu_bd j).1], by linarith [(hmu_bd j).2]⟩

/-- **Lemma 1 (optimal dual oscillation bound)**: there exists an optimal dual pair
`(lamStar, muStar)` achieving `primalFromDual C γ lamStar muStar = regOptPlan C γ a b` and
`dualObj C γ a b lamStar muStar = regObj C γ (regOptPlan C γ a b)` whose coordinate oscillations
both satisfy `max - min ≤ infNorm C + γ`. -/
theorem exists_optimal_dual_span_le {C : Matrix ι κ ℝ} (hC : ∀ i j, 0 ≤ C i j)
    {γ : ℝ} (hγ : 0 < γ) {a : ι → ℝ} {b : κ → ℝ}
    (ha : isSimplexVec a) (hb : isSimplexVec b) :
    ∃ (lamStar : ι → ℝ) (muStar : κ → ℝ),
      primalFromDual C γ lamStar muStar = regOptPlan C γ a b ∧
      dualObj C γ a b lamStar muStar = regObj C γ (regOptPlan C γ a b) ∧
      (∀ i₁ i₂, lamStar i₁ - lamStar i₂ ≤ infNorm C + γ) ∧
      (∀ j₁ j₂, muStar j₁ - muStar j₂ ≤ infNorm C + γ) := by
  have : Nonempty ι := ha.nonempty
  have : Nonempty κ := hb.nonempty
  obtain ⟨lam0, mu0, _, hdeq0, _, _, _⟩ := exists_optimal_dual_bounded hC hγ ha hb
  set lamStar : ι → ℝ := sinkhornUpdateLam C γ a mu0
  set muStar : κ → ℝ := sinkhornUpdateMu C γ b lamStar
  set XStar : Matrix ι κ ℝ := regOptPlan C γ a b
  have hXStar_mem : XStar ∈ Matrix.transportPolytope a b :=
    regOptPlan_mem_transportPolytope C hγ ha hb
  have hle1 : dualObj C γ a b lam0 mu0 ≤ dualObj C γ a b lamStar mu0 :=
    isMaxOn_dualObj_lam_sinkhornUpdateLam C hγ ha.nonneg b mu0 lam0
  have hle2 : dualObj C γ a b lamStar mu0 ≤ dualObj C γ a b lamStar muStar :=
    isMaxOn_dualObj_mu_sinkhornUpdateMu C hγ a hb.nonneg lamStar mu0
  have hweak : dualObj C γ a b lamStar muStar ≤ regObj C γ XStar :=
    weak_duality C hγ a b hXStar_mem lamStar muStar
  have hdeq : dualObj C γ a b lamStar muStar = regObj C γ XStar := by linarith
  have hsq : primalFromDual C γ lamStar muStar = XStar := by
    have hsd := dualObj_add_half_mul_norm_sq_le_lagrangian C hγ a b
      (Matrix.mem_transportPolytope.1 hXStar_mem).1 lamStar muStar
    rw [lagrangian_eq_regObj_of_hasMarginals C γ
      (Matrix.mem_transportPolytope.1 hXStar_mem).2, hdeq] at hsd
    ext i j
    have hterm : (XStar i j - primalFromDual C γ lamStar muStar i j) ^ 2 ≤ 0 := by
      have hsum_le : ∑ i', ∑ j',
          (XStar i' j' - primalFromDual C γ lamStar muStar i' j') ^ 2 ≤ 0 := by
        nlinarith [hsd, half_pos hγ]
      exact (Finset.single_le_sum (fun j' _ ↦
          sq_nonneg (XStar i j' - primalFromDual C γ lamStar muStar i j'))
          (Finset.mem_univ j)).trans
        ((Finset.single_le_sum (fun i' _ ↦
          Finset.sum_nonneg fun j' _ ↦
            sq_nonneg (XStar i' j' - primalFromDual C γ lamStar muStar i' j'))
          (Finset.mem_univ i)).trans hsum_le)
    nlinarith [sq_nonneg (XStar i j - primalFromDual C γ lamStar muStar i j)]
  refine ⟨lamStar, muStar, hsq, hdeq, fun i₁ i₂ ↦ ?_, fun j₁ j₂ ↦ ?_⟩
  · have h1 := sinkhornUpdateLam_between hC hγ ha mu0 i₁
    have h2 := sinkhornUpdateLam_between hC hγ ha mu0 i₂
    linarith
  · have h1 := sinkhornUpdateMu_between hC hγ hb lamStar j₁
    have h2 := sinkhornUpdateMu_between hC hγ hb lamStar j₂
    linarith

end RadiusBound

/-! ### Lemma 2: Dual suboptimality bound via marginal error -/

section Lemma2

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private lemma dualObj_shift_invariant (C : Matrix ι κ ℝ) (γ : ℝ) {a : ι → ℝ} {b : κ → ℝ}
    (ha : isSimplexVec a) (hb : isSimplexVec b) (lam : ι → ℝ) (mu : κ → ℝ) (c : ℝ) :
    dualObj C γ a b (fun i ↦ lam i + c) (fun j ↦ mu j - c) = dualObj C γ a b lam mu := by
  rw [dualObj_def, dualObj_def]
  have hmax : ∀ j i, max 0 (-C i j - (lam i + c) - (mu j - c)) =
      max 0 (-C i j - lam i - mu j) := fun j i ↦ by
    congr 1; ring
  have h1 : ∑ i, (lam i + c) * a i = (∑ i, lam i * a i) + c := by
    simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ha.sum_eq_one, mul_one]
  have h2 : ∑ j, (mu j - c) * b j = (∑ j, mu j * b j) - c := by
    simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hb.sum_eq_one, mul_one]
  simp_rw [hmax]
  rw [h1, h2]
  ring

/-- **Lemma 2**: for `(λ_k, μ_k)` and `X_k = sinkhornPlan C γ a b k` at
any iteration `k` of Algorithm 1 and any bounded optimal dual pair `(lamStar, muStar)` with
`‖lamStar‖_∞ ≤ R`, `‖muStar‖_∞ ≤ R` where `R = infNorm C + γ`,
`φ(λ^*, μ^*) - φ(λ_k, μ_k) ≤ 4 * R * √(n + m) * (‖X_k 1_m - a‖_2 + ‖X_k^T 1_n - b‖_2)`. -/
theorem sinkhorn_dual_subopt_le {C : Matrix ι κ ℝ} (hC : ∀ i j, 0 ≤ C i j)
    {γ : ℝ} (hγ : 0 < γ) {a : ι → ℝ} {b : κ → ℝ}
    (ha : isSimplexVec a) (hb : isSimplexVec b)
    {lamStar : ι → ℝ} {muStar : κ → ℝ}
    (hlamStar : ∀ i, |lamStar i| ≤ infNorm C + γ)
    (hmuStar : ∀ j, |muStar j| ≤ infNorm C + γ) (k : ℕ) :
    let pk := sinkhornIter C γ a b k
    let Xk := sinkhornPlan C γ a b k
    let R := infNorm C + γ
    dualObj C γ a b lamStar muStar - dualObj C γ a b pk.1 pk.2 ≤
      4 * R * Real.sqrt ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) *
        (Real.sqrt (∑ i, (∑ j, Xk i j - a i) ^ 2) +
          Real.sqrt (∑ j, (∑ i, Xk i j - b j) ^ 2)) := by
  have hneI : Nonempty ι := ha.nonempty
  have hneK : Nonempty κ := hb.nonempty
  obtain ⟨i₀⟩ := hneI
  set R : ℝ := infNorm C + γ
  have hR : 0 ≤ R := add_nonneg (infNorm_nonneg C) hγ.le
  set pk := sinkhornIter C γ a b k
  set Xk := sinkhornPlan C γ a b k
  set c : ℝ := lamStar i₀ - pk.1 i₀
  let lamS : ι → ℝ := fun i ↦ pk.1 i + c
  let muS : κ → ℝ := fun j ↦ pk.2 j - c
  have hspan := sinkhornIter_span_le hC hγ ha hb k
  have hlam_diff : ∀ i, |lamStar i - lamS i| ≤ 4 * R := fun i ↦ by
    have heq : lamStar i - lamS i = (lamStar i - lamStar i₀) + (pk.1 i₀ - pk.1 i) := by
      dsimp [lamS, c]; ring
    have h1 : |lamStar i - lamStar i₀| ≤ 2 * R := by
      have hi := abs_le.1 (hlamStar i)
      have hi₀ := abs_le.1 (hlamStar i₀)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have h2 : |pk.1 i₀ - pk.1 i| ≤ R :=
      abs_le.2 ⟨by linarith [hspan.1 i i₀], hspan.1 i₀ i⟩
    calc |lamStar i - lamS i|
        = |(lamStar i - lamStar i₀) + (pk.1 i₀ - pk.1 i)| := by rw [heq]
      _ ≤ |lamStar i - lamStar i₀| + |pk.1 i₀ - pk.1 i| := abs_add_le _ _
      _ ≤ 2 * R + R := add_le_add h1 h2
      _ ≤ 4 * R := by linarith
  have hmu_diff : ∀ j, |muStar j - muS j| ≤ 4 * R := fun j ↦ by
    have heq : muStar j - muS j = (lamStar i₀ + muStar j) - (pk.1 i₀ + pk.2 j) := by
      dsimp [muS, c]; ring
    have h1 : |lamStar i₀ + muStar j| ≤ 2 * R := by
      have hi₀ := abs_le.1 (hlamStar i₀)
      have hj := abs_le.1 (hmuStar j)
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have h2 : |pk.1 i₀ + pk.2 j| ≤ 2 * R := hspan.2.2 i₀ j
    calc |muStar j - muS j|
        = |(lamStar i₀ + muStar j) - (pk.1 i₀ + pk.2 j)| := by rw [heq]
      _ ≤ |lamStar i₀ + muStar j| + |pk.1 i₀ + pk.2 j| := abs_sub _ _
      _ ≤ 2 * R + 2 * R := add_le_add h1 h2
      _ = 4 * R := by ring
  let v := pairToVec lamS muS
  let h := pairToVec (fun i ↦ lamStar i - lamS i) (fun j ↦ muStar j - muS j)
  have hvh : v + h = pairToVec lamStar muStar := by
    ext x
    cases x with
    | inl i => simp [v, h]
    | inr j => simp [v, h]
  have hs := (negDualFun_sandwich C hγ a b v h).1
  rw [hvh, negDualFun_def, negDualFun_def, negDualGrad_def] at hs
  have hlam_v : vecLam v = lamS := funext fun i ↦ vecLam_pairToVec lamS muS i
  have hmu_v : vecMu v = muS := funext fun j ↦ vecMu_pairToVec lamS muS j
  have hlam_vh : vecLam (pairToVec lamStar muStar) = lamStar :=
    funext fun i ↦ vecLam_pairToVec lamStar muStar i
  have hmu_vh : vecMu (pairToVec lamStar muStar) = muStar :=
    funext fun j ↦ vecMu_pairToVec lamStar muStar j
  rw [hlam_v, hmu_v, hlam_vh, hmu_vh, inner_pairToVec] at hs
  have hpr_shift : primalFromDual C γ lamS muS = Xk := by
    ext i j
    simp only [Xk, sinkhornPlan_def, pk, primalFromDual_apply hγ, lamS, muS]
    ring_nf
  rw [hpr_shift] at hs
  have hdual_shift : dualObj C γ a b lamS muS = dualObj C γ a b pk.1 pk.2 :=
    dualObj_shift_invariant C γ ha hb pk.1 pk.2 c
  rw [hdual_shift] at hs
  have hnorm_h : ‖h‖ ≤ 4 * R * Real.sqrt ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) := by
    have hbd := norm_pairToVec_le_of_abs_le (by positivity : 0 ≤ 4 * R) hlam_diff hmu_diff
    have hmul : Real.sqrt ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) * (4 * R) =
        4 * R * Real.sqrt ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) := mul_comm _ _
    exact hmul ▸ hbd
  have hcs :
      -(∑ i, (a i - ∑ j, Xk i j) * (lamStar i - lamS i) +
          ∑ j, (b j - ∑ i, Xk i j) * (muStar j - muS j)) ≤
      ‖h‖ * (Real.sqrt (∑ i, (∑ j, Xk i j - a i) ^ 2) +
        Real.sqrt (∑ j, (∑ i, Xk i j - b j) ^ 2)) := by
    have hcs1 : -(∑ i, (a i - ∑ j, Xk i j) * (lamStar i - lamS i)) ≤
        Real.sqrt (∑ i, (lamStar i - lamS i) ^ 2) *
          Real.sqrt (∑ i, (∑ j, Xk i j - a i) ^ 2) := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i ↦ lamStar i - lamS i) (fun i ↦ a i - ∑ j, Xk i j)
      have hsq_eq : ∑ i, (a i - ∑ j, Xk i j) ^ 2 = ∑ i, (∑ j, Xk i j - a i) ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsq_eq] at hsq
      have hcomm : ∑ i, (a i - ∑ j, Xk i j) * (lamStar i - lamS i) =
          ∑ i, (lamStar i - lamS i) * (a i - ∑ j, Xk i j) :=
        Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [hcomm]
      calc -(∑ i, (lamStar i - lamS i) * (a i - ∑ j, Xk i j))
          ≤ |∑ i, (lamStar i - lamS i) * (a i - ∑ j, Xk i j)| := neg_le_abs _
        _ ≤ Real.sqrt (∑ i, (lamStar i - lamS i) ^ 2) *
              Real.sqrt (∑ i, (∑ j, Xk i j - a i) ^ 2) := by
            refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
            rw [sq_abs, mul_pow,
              Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
              Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
            exact hsq
    have hcs2 : -(∑ j, (b j - ∑ i, Xk i j) * (muStar j - muS j)) ≤
        Real.sqrt (∑ j, (muStar j - muS j) ^ 2) *
          Real.sqrt (∑ j, (∑ i, Xk i j - b j) ^ 2) := by
      have hsq := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun j ↦ muStar j - muS j) (fun j ↦ b j - ∑ i, Xk i j)
      have hsq_eq : ∑ j, (b j - ∑ i, Xk i j) ^ 2 = ∑ j, (∑ i, Xk i j - b j) ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsq_eq] at hsq
      have hcomm : ∑ j, (b j - ∑ i, Xk i j) * (muStar j - muS j) =
          ∑ j, (muStar j - muS j) * (b j - ∑ i, Xk i j) :=
        Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
      rw [hcomm]
      calc -(∑ j, (muStar j - muS j) * (b j - ∑ i, Xk i j))
          ≤ |∑ j, (muStar j - muS j) * (b j - ∑ i, Xk i j)| := neg_le_abs _
        _ ≤ Real.sqrt (∑ j, (muStar j - muS j) ^ 2) *
              Real.sqrt (∑ j, (∑ i, Xk i j - b j) ^ 2) := by
            refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
            rw [sq_abs, mul_pow,
              Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
              Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
            exact hsq
    have hn1 : Real.sqrt (∑ i, (lamStar i - lamS i) ^ 2) ≤ ‖h‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg h)
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), norm_sq_pairToVec]
      linarith [Finset.sum_nonneg (s := Finset.univ) (f := fun j : κ ↦ (muStar j - muS j) ^ 2)
        (fun _ _ ↦ sq_nonneg _)]
    have hn2 : Real.sqrt (∑ j, (muStar j - muS j) ^ 2) ≤ ‖h‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg h)
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), norm_sq_pairToVec]
      linarith [Finset.sum_nonneg (s := Finset.univ) (f := fun i : ι ↦ (lamStar i - lamS i) ^ 2)
        (fun _ _ ↦ sq_nonneg _)]
    have hmul1 := mul_le_mul_of_nonneg_right hn1
      (Real.sqrt_nonneg (∑ i, (∑ j, Xk i j - a i) ^ 2))
    have hmul2 := mul_le_mul_of_nonneg_right hn2
      (Real.sqrt_nonneg (∑ j, (∑ i, Xk i j - b j) ^ 2))
    linarith [show ‖h‖ * Real.sqrt (∑ i, (∑ j, Xk i j - a i) ^ 2) +
        ‖h‖ * Real.sqrt (∑ j, (∑ i, Xk i j - b j) ^ 2) =
        ‖h‖ * (Real.sqrt (∑ i, (∑ j, Xk i j - a i) ^ 2) +
          Real.sqrt (∑ j, (∑ i, Xk i j - b j) ^ 2)) by ring]
  have hprod :
      ‖h‖ * (Real.sqrt (∑ i, (∑ j, Xk i j - a i) ^ 2) +
        Real.sqrt (∑ j, (∑ i, Xk i j - b j) ^ 2)) ≤
      4 * R * Real.sqrt ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) *
        (Real.sqrt (∑ i, (∑ j, Xk i j - a i) ^ 2) +
          Real.sqrt (∑ j, (∑ i, Xk i j - b j) ^ 2)) :=
    mul_le_mul_of_nonneg_right hnorm_h (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hsub1 : dualObj C γ a b lamStar muStar - dualObj C γ a b pk.1 pk.2 ≤
      -(∑ i, (a i - ∑ j, Xk i j) * (lamStar i - lamS i) +
          ∑ j, (b j - ∑ i, Xk i j) * (muStar j - muS j)) := by
    have hneg_eq : -dualObj C γ a b lamStar muStar - -dualObj C γ a b pk.1 pk.2 =
        dualObj C γ a b pk.1 pk.2 - dualObj C γ a b lamStar muStar := by ring
    rw [hneg_eq] at hs
    dsimp only [pk, Xk] at hs ⊢
    linarith [hs]
  exact hsub1.trans (hcs.trans hprod)

end Lemma2

private lemma two_phase_descent_bounded {c1 c2 : ℝ} (hc1 : 0 < c1) (hc2 : 0 < c2)
    {Δ : ℕ → ℝ} (K : ℕ) (hK1 : 1 ≤ K)
    (hpos : ∀ k, 1 ≤ k → k ≤ K → 0 < Δ k)
    (hstep : ∀ k, 1 ≤ k → k ≤ K →
      c1 * (Δ k) ^ 2 ≤ Δ k - Δ (k + 1) ∧ c2 ≤ Δ k - Δ (k + 1)) :
    (K : ℝ) < 2 + 2 / Real.sqrt (c1 * c2) := by
  set D : ℝ := Real.sqrt (c2 / c1)
  have hD : 0 < D := Real.sqrt_pos.2 (div_pos hc2 hc1)
  have hprod_D : c1 * D = Real.sqrt (c1 * c2) := by
    have heq : c1 * D = Real.sqrt (c1 ^ 2 * (c2 / c1)) := by
      rw [Real.sqrt_mul (sq_nonneg c1), Real.sqrt_sq hc1.le]
    rw [heq]; congr 1; field_simp [hc1.ne']
  have hdiv_D : D / c2 = 1 / Real.sqrt (c1 * c2) := by
    have h1 : D / c2 = (c1 * D) / (c1 * c2) := by field_simp [hc1.ne']
    rw [h1, hprod_D]
    have hsq : Real.sqrt (c1 * c2) ^ 2 = c1 * c2 := Real.sq_sqrt (mul_pos hc1 hc2).le
    calc Real.sqrt (c1 * c2) / (c1 * c2)
        = Real.sqrt (c1 * c2) / Real.sqrt (c1 * c2) ^ 2 := by rw [hsq]
      _ = 1 / Real.sqrt (c1 * c2) := by
          have hpos_s : 0 < Real.sqrt (c1 * c2) := Real.sqrt_pos.2 (mul_pos hc1 hc2)
          field_simp [hpos_s.ne']
  have h2div : 2 / Real.sqrt (c1 * c2) = 2 * (1 / Real.sqrt (c1 * c2)) := by ring
  have hphase1 : ∀ t : ℕ, 1 ≤ t → t < K → D < Δ t →
      ((t - 1 : ℕ) : ℝ) * c1 ≤ 1 / Δ t := by
    intro t ht1 htK hDt
    induction t with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le ht1 with h1 | hm1
      · have hm0 : m = 0 := by omega
        subst hm0
        simp only [Nat.sub_self, CharP.cast_eq_zero, zero_mul]
        exact (one_div_pos.2 (hpos 1 le_rfl hK1)).le
      · have hm_ge1 : 1 ≤ m := by omega
        have hm_ltK : m < K := by omega
        have hstep_m := (hstep m hm_ge1 (by omega)).1
        have hDm_pos : 0 < Δ m := hpos m hm_ge1 (by omega)
        have hDm1_pos : 0 < Δ (m + 1) := hpos (m + 1) (by omega) (by omega)
        have hmono : Δ (m + 1) ≤ Δ m := by
          have : 0 ≤ c1 * (Δ m) ^ 2 := by positivity
          linarith
        have hDm_gt : D < Δ m := lt_of_lt_of_le hDt hmono
        have ih_m := ih hm_ge1 hm_ltK hDm_gt
        have hrecip : c1 ≤ 1 / Δ (m + 1) - 1 / Δ m := by
          have hdiff : 1 / Δ (m + 1) - 1 / Δ m = (Δ m - Δ (m + 1)) / (Δ m * Δ (m + 1)) := by
            field_simp [hDm_pos.ne', hDm1_pos.ne']
          rw [hdiff, le_div_iff₀ (mul_pos hDm_pos hDm1_pos)]
          have hmul : c1 * (Δ m * Δ (m + 1)) ≤ c1 * (Δ m) ^ 2 :=
            mul_le_mul_of_nonneg_left (by nlinarith) hc1.le
          linarith
        have hcast : ((m + 1 - 1 : ℕ) : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by
          have : m + 1 - 1 = (m - 1) + 1 := by omega
          rw [this, Nat.cast_add, Nat.cast_one]
        rw [hcast]
        linarith
  have hphase2 : ∀ m s : ℕ, 1 ≤ m → m + s ≤ K → Δ m ≤ D → (s : ℝ) * c2 < D := by
    intro m s hm1 hmsK hDm
    have hlin : ∀ r : ℕ, m + r ≤ K → Δ (m + r) ≤ Δ m - (r : ℝ) * c2 := by
      intro r hrK
      induction r with
      | zero => simp
      | succ r ihr =>
        have hst := (hstep (m + r) (by omega) (by omega)).2
        have hihr := ihr (by omega)
        rw [Nat.add_succ, Nat.cast_add, Nat.cast_one]
        linarith
    have hpos_ms := hpos (m + s) (by omega) hmsK
    have hms := hlin s hmsK
    linarith
  by_cases hD1 : Δ 1 ≤ D
  · obtain ⟨s, rfl⟩ : ∃ s, K = 1 + s := ⟨K - 1, by omega⟩
    have hs := hphase2 1 s le_rfl le_rfl hD1
    have hs_lt : (s : ℝ) < D / c2 := (lt_div_iff₀ hc2).2 hs
    rw [Nat.cast_add, Nat.cast_one, hdiv_D] at *
    have hpos_sq : 0 < 1 / Real.sqrt (c1 * c2) :=
      one_div_pos.2 (Real.sqrt_pos.2 (mul_pos hc1 hc2))
    linarith
  · push Not at hD1
    rcases eq_or_lt_of_le hK1 with rfl | hK2
    · have hpos_sq : 0 < 1 / Real.sqrt (c1 * c2) :=
        one_div_pos.2 (Real.sqrt_pos.2 (mul_pos hc1 hc2))
      norm_num; linarith
    · by_cases hDK1 : D < Δ (K - 1)
      · have hp1 := hphase1 (K - 1) (by omega) (by omega) hDK1
        have h1_lt : 1 / Δ (K - 1) < 1 / D := one_div_lt_one_div_of_lt hD hDK1
        have hK_sub : ((K - 1 - 1 : ℕ) : ℝ) = (K : ℝ) - 2 := by
          have hcast : (K : ℝ) = ((K - 1 - 1 : ℕ) : ℝ) + 2 := by
            exact_mod_cast (by omega : K = (K - 1 - 1) + 2)
          linarith
        rw [hK_sub] at hp1
        have hK_lt : (K : ℝ) - 2 < 1 / (c1 * D) := by
          have : ((K : ℝ) - 2) * c1 < 1 / D := lt_of_le_of_lt hp1 h1_lt
          rw [lt_div_iff₀' (mul_pos hc1 hD)]
          have h1 : (1 / D) * D = 1 := one_div_mul_cancel hD.ne'
          have hmul := mul_lt_mul_of_pos_right this hD
          linarith
        rw [hprod_D] at hK_lt
        have hpos_sq : 0 < 1 / Real.sqrt (c1 * c2) :=
          one_div_pos.2 (Real.sqrt_pos.2 (mul_pos hc1 hc2))
        linarith
      · push Not at hDK1
        have hmono : ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ K → Δ b ≤ Δ a := by
          intro a b ha1 hab hbK
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
          induction d with
          | zero => simp
          | succ d ihd =>
            have hst := (hstep (a + d) (by omega) (by omega)).2
            have hihd := ihd (by omega) (by omega)
            rw [← Nat.add_assoc]
            linarith [hst, hihd, hc2]
        have hex : ∀ r : ℕ, 1 ≤ r → r ≤ K - 1 → Δ r ≤ D →
            ∃ m, 1 ≤ m ∧ m ≤ r ∧ Δ m ≤ D ∧ ∀ j, 1 ≤ j → j < m → D < Δ j := by
          intro r
          induction r with
          | zero => intro h0; omega
          | succ m ih =>
            intro _ hmK hDm1
            rcases eq_or_lt_of_le (by omega : 1 ≤ m + 1) with h1 | hm1
            · have hm0 : m = 0 := by omega
              subst hm0
              exfalso; linarith
            · by_cases hDm : Δ m ≤ D
              · obtain ⟨m₀, hm₀1, hm₀m, hm₀D, hm₀min⟩ := ih (by omega) (by omega) hDm
                exact ⟨m₀, hm₀1, by omega, hm₀D, hm₀min⟩
              · push Not at hDm
                refine ⟨m + 1, by omega, le_rfl, hDm1, fun j hj1 hjm ↦ ?_⟩
                rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hjm) with rfl | hjlt
                · exact hDm
                · exact lt_of_lt_of_le hDm (hmono j m hj1 (by omega) (by omega))
        obtain ⟨m, hm1, hmK1, hDm, hm_min⟩ := hex (K - 1) (by omega) le_rfl hDK1
        have hm2 : 2 ≤ m := by
          by_contra hlt2
          have : m = 1 := by omega
          subst this; linarith
        have hp1 := hphase1 (m - 1) (by omega) (by omega) (hm_min (m - 1) (by omega) (by omega))
        have h1_lt : 1 / Δ (m - 1) < 1 / D :=
          one_div_lt_one_div_of_lt hD (hm_min (m - 1) (by omega) (by omega))
        have hm_sub : ((m - 1 - 1 : ℕ) : ℝ) = (m : ℝ) - 2 := by
          have hcast : (m : ℝ) = ((m - 1 - 1 : ℕ) : ℝ) + 2 := by
            exact_mod_cast (by omega : m = (m - 1 - 1) + 2)
          linarith
        rw [hm_sub] at hp1
        have hm_lt : (m : ℝ) - 2 < 1 / Real.sqrt (c1 * c2) := by
          have : ((m : ℝ) - 2) * c1 < 1 / D := lt_of_le_of_lt hp1 h1_lt
          rw [← hprod_D, lt_div_iff₀' (mul_pos hc1 hD)]
          have h1 : (1 / D) * D = 1 := one_div_mul_cancel hD.ne'
          have hmul := mul_lt_mul_of_pos_right this hD
          linarith
        obtain ⟨s, rfl⟩ : ∃ s, K = m + s := ⟨K - m, by omega⟩
        have hs := hphase2 m s hm1 le_rfl hDm
        have hs_lt : (s : ℝ) < 1 / Real.sqrt (c1 * c2) := by
          rw [← hdiv_D]
          exact (lt_div_iff₀ hc2).2 hs
        rw [Nat.cast_add]
        linarith

section Theorem1

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **One-step dual ascent**: for every `k ≥ 1`,
`φ(λ_{k+1}, μ_{k+1}) - φ(λ_k, μ_k) ≥ (γ / (2 * N)) * (‖X_k 1_m - a‖_2^2 + ‖X_k^T 1_n - b‖_2^2)`,
where `N = card ι + card κ` and `X_k = sinkhornPlan C γ a b k`. -/
theorem sinkhornIter_dual_progress [Nonempty ι] [Nonempty κ] (C : Matrix ι κ ℝ) {γ : ℝ}
    (hγ : 0 < γ) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) {b : κ → ℝ} (hb : ∀ j, 0 ≤ b j)
    {k : ℕ} (hk : 1 ≤ k) :
    let pk := sinkhornIter C γ a b k
    let pk1 := sinkhornIter C γ a b (k + 1)
    let Xk := sinkhornPlan C γ a b k
    let N : ℝ := ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ)
    (γ / (2 * N)) * ((∑ i, (∑ j, Xk i j - a i) ^ 2) + ∑ j, (∑ i, Xk i j - b j) ^ 2) ≤
      dualObj C γ a b pk1.1 pk1.2 - dualObj C γ a b pk.1 pk.2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  set pk := sinkhornIter C γ a b (m + 1)
  set Xk := sinkhornPlan C γ a b (m + 1)
  set N : ℝ := ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ)
  have hN : 0 < N := by positivity
  set L : ℝ := N / γ
  have hL : 0 < L := div_pos hN hγ
  have hsmooth := hasLipschitzGrad_negDualFun (C := C) hγ a b
  set x := pairToVec pk.1 pk.2
  set g := negDualGrad C γ a b x
  by_cases hk_even : Even (m + 1)
  · have hm_odd : ¬ Even m := (Nat.even_add_one).1 hk_even
    have hcol_exact : ∀ j, ∑ i, Xk i j = b j := fun j ↦ by
      have hp_eq : pk = ((sinkhornIter C γ a b m).1,
          sinkhornUpdateMu C γ b (sinkhornIter C γ a b m).1) := by
        dsimp [pk]
        rw [sinkhornIter_succ, sinkhornStep_def]
        simp only [hm_odd, ↓reduceIte]
      have hX_eq : Xk = primalFromDual C γ (sinkhornIter C γ a b m).1
          (sinkhornUpdateMu C γ b (sinkhornIter C γ a b m).1) := by
        dsimp only [Xk]
        dsimp only [pk] at hp_eq
        rw [sinkhornPlan_def, hp_eq]
      rw [hX_eq]
      exact sum_primalFromDual_col_sinkhornUpdateMu C hγ hb _ j
    have hcol_zero : ∑ j, (∑ i, Xk i j - b j) ^ 2 = 0 := by
      simp [hcol_exact]
    have hnext : sinkhornIter C γ a b (m + 1 + 1) =
        (sinkhornUpdateLam C γ a pk.2, pk.2) := by
      dsimp only [pk]
      rw [sinkhornIter_succ, sinkhornStep_def]
      simp only [hk_even, ↓reduceIte]
    set y := pairToVec (pk.1 - (1 / L) • vecLam g) pk.2
    have hmax : dualObj C γ a b (pk.1 - (1 / L) • vecLam g) pk.2 ≤
        dualObj C γ a b (sinkhornUpdateLam C γ a pk.2) pk.2 :=
      isMaxOn_dualObj_lam_sinkhornUpdateLam C hγ ha b pk.2 (pk.1 - (1 / L) • vecLam g)
    have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq x y
    rw [negDualFun_def, negDualFun_def] at hdesc
    have hlam_x : vecLam x = pk.1 := funext fun i ↦ vecLam_pairToVec pk.1 pk.2 i
    have hmu_x : vecMu x = pk.2 := funext fun j ↦ vecMu_pairToVec pk.1 pk.2 j
    have hlam_y : vecLam y = pk.1 - (1 / L) • vecLam g :=
      funext fun i ↦ vecLam_pairToVec _ _ i
    have hmu_y : vecMu y = pk.2 := funext fun j ↦ vecMu_pairToVec _ _ j
    rw [hlam_x, hmu_x, hlam_y, hmu_y] at hdesc
    have hy_sub_x : y - x = pairToVec (-(1 / L) • vecLam g) 0 := by
      rw [pairToVec_sub]
      congr 1 <;> ext _ <;> simp
    have hinner : ⟪g, y - x⟫ = -(1 / L) * ∑ i : ι, (vecLam g i) ^ 2 := by
      rw [hy_sub_x]
      conv_lhs => rw [← pairToVec_vecLam_vecMu g]
      rw [inner_pairToVec]
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, Pi.smul_apply,
        smul_eq_mul]
      calc ∑ i : ι, vecLam g i * (-(1 / L) * vecLam (pairToVec (vecLam g) (vecMu g)) i)
          = ∑ i : ι, (-(1 / L)) * (vecLam g i) ^ 2 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [vecLam_pairToVec]; ring
        _ = -(1 / L) * ∑ i : ι, (vecLam g i) ^ 2 := (Finset.mul_sum _ _ _).symm
    have hnorm_yx : ‖y - x‖ ^ 2 = (1 / L ^ 2) * ∑ i : ι, (vecLam g i) ^ 2 := by
      rw [hy_sub_x, norm_sq_pairToVec]
      simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero, add_zero, Pi.smul_apply, smul_eq_mul]
      calc ∑ i : ι, (-(1 / L) * vecLam g i) ^ 2
          = ∑ i : ι, (1 / L ^ 2) * (vecLam g i) ^ 2 :=
              Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (1 / L ^ 2) * ∑ i : ι, (vecLam g i) ^ 2 := (Finset.mul_sum _ _ _).symm
    have hglam : ∑ i : ι, (vecLam g i) ^ 2 = ∑ i, (∑ j, Xk i j - a i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : vecLam g i = a i - ∑ j, Xk i j := by
        dsimp [g, Xk]
        rw [negDualGrad_def, vecLam_pairToVec, hlam_x, hmu_x, sinkhornPlan_def]
      rw [hi]; ring
    have hcoef : (1 / L) - (L / 2) * (1 / L ^ 2) = γ / (2 * N) := by
      dsimp [L]; field_simp [hγ.ne', hN.ne']; ring
    dsimp only
    rw [hnext, hcol_zero, add_zero]
    dsimp only
    rw [hinner, hnorm_yx, hglam] at hdesc
    have hL_eq : ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) / γ = L := rfl
    rw [hL_eq] at hdesc
    have hquad_rew : -(1 / L) * ∑ i, (∑ j, Xk i j - a i) ^ 2 +
        (L / 2) * ((1 / L ^ 2) * ∑ i, (∑ j, Xk i j - a i) ^ 2) =
        -(γ / (2 * N)) * ∑ i, (∑ j, Xk i j - a i) ^ 2 := by
      calc -(1 / L) * ∑ i, (∑ j, Xk i j - a i) ^ 2 +
            (L / 2) * ((1 / L ^ 2) * ∑ i, (∑ j, Xk i j - a i) ^ 2)
          = -((1 / L) - (L / 2) * (1 / L ^ 2)) * ∑ i, (∑ j, Xk i j - a i) ^ 2 := by ring
        _ = -(γ / (2 * N)) * ∑ i, (∑ j, Xk i j - a i) ^ 2 := by rw [hcoef]
    have hneg_eq : -dualObj C γ a b (pk.1 - (1 / L) • vecLam g) pk.2 - -dualObj C γ a b pk.1 pk.2 =
        dualObj C γ a b pk.1 pk.2 - dualObj C γ a b (pk.1 - (1 / L) • vecLam g) pk.2 := by ring
    rw [add_assoc, hquad_rew] at hdesc
    linarith [hdesc, hmax, hneg_eq]
  · have hm_even : Even m := not_not.1 ((mt (Nat.even_add_one).2) hk_even)
    have hrow_exact : ∀ i, ∑ j, Xk i j = a i := fun i ↦ by
      have hp_eq : pk = (sinkhornUpdateLam C γ a (sinkhornIter C γ a b m).2,
          (sinkhornIter C γ a b m).2) := by
        dsimp [pk]
        rw [sinkhornIter_succ, sinkhornStep_def]
        simp only [hm_even, ↓reduceIte]
      have hX_eq : Xk = primalFromDual C γ (sinkhornUpdateLam C γ a (sinkhornIter C γ a b m).2)
          (sinkhornIter C γ a b m).2 := by
        dsimp only [Xk]
        dsimp only [pk] at hp_eq
        rw [sinkhornPlan_def, hp_eq]
      rw [hX_eq]
      exact sum_primalFromDual_row_sinkhornUpdateLam C hγ ha _ i
    have hrow_zero : ∑ i, (∑ j, Xk i j - a i) ^ 2 = 0 := by
      simp [hrow_exact]
    have hnext : sinkhornIter C γ a b (m + 1 + 1) =
        (pk.1, sinkhornUpdateMu C γ b pk.1) := by
      dsimp only [pk]
      rw [sinkhornIter_succ, sinkhornStep_def]
      simp only [hk_even, ↓reduceIte]
    set y := pairToVec pk.1 (pk.2 - (1 / L) • vecMu g)
    have hmax : dualObj C γ a b pk.1 (pk.2 - (1 / L) • vecMu g) ≤
        dualObj C γ a b pk.1 (sinkhornUpdateMu C γ b pk.1) :=
      isMaxOn_dualObj_mu_sinkhornUpdateMu C hγ a hb pk.1 (pk.2 - (1 / L) • vecMu g)
    have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq x y
    rw [negDualFun_def, negDualFun_def] at hdesc
    have hlam_x : vecLam x = pk.1 := funext fun i ↦ vecLam_pairToVec pk.1 pk.2 i
    have hmu_x : vecMu x = pk.2 := funext fun j ↦ vecMu_pairToVec pk.1 pk.2 j
    have hlam_y : vecLam y = pk.1 := funext fun i ↦ vecLam_pairToVec _ _ i
    have hmu_y : vecMu y = pk.2 - (1 / L) • vecMu g :=
      funext fun j ↦ vecMu_pairToVec _ _ j
    rw [hlam_x, hmu_x, hlam_y, hmu_y] at hdesc
    have hy_sub_x : y - x = pairToVec 0 (-(1 / L) • vecMu g) := by
      rw [pairToVec_sub]
      congr 1 <;> ext _ <;> simp
    have hinner : ⟪g, y - x⟫ = -(1 / L) * ∑ j : κ, (vecMu g j) ^ 2 := by
      rw [hy_sub_x]
      conv_lhs => rw [← pairToVec_vecLam_vecMu g]
      rw [inner_pairToVec]
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, Pi.smul_apply,
        smul_eq_mul]
      calc ∑ j : κ, vecMu g j * (-(1 / L) * vecMu (pairToVec (vecLam g) (vecMu g)) j)
          = ∑ j : κ, (-(1 / L)) * (vecMu g j) ^ 2 := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [vecMu_pairToVec]; ring
        _ = -(1 / L) * ∑ j : κ, (vecMu g j) ^ 2 := (Finset.mul_sum _ _ _).symm
    have hnorm_yx : ‖y - x‖ ^ 2 = (1 / L ^ 2) * ∑ j : κ, (vecMu g j) ^ 2 := by
      rw [hy_sub_x, norm_sq_pairToVec]
      simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero, zero_add, Pi.smul_apply, smul_eq_mul]
      calc ∑ j : κ, (-(1 / L) * vecMu g j) ^ 2
          = ∑ j : κ, (1 / L ^ 2) * (vecMu g j) ^ 2 :=
              Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (1 / L ^ 2) * ∑ j : κ, (vecMu g j) ^ 2 := (Finset.mul_sum _ _ _).symm
    have hgmu : ∑ j : κ, (vecMu g j) ^ 2 = ∑ j, (∑ i, Xk i j - b j) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj : vecMu g j = b j - ∑ i, Xk i j := by
        dsimp [g, Xk]
        rw [negDualGrad_def, vecMu_pairToVec, hlam_x, hmu_x, sinkhornPlan_def]
      rw [hj]; ring
    have hcoef : (1 / L) - (L / 2) * (1 / L ^ 2) = γ / (2 * N) := by
      dsimp [L]; field_simp [hγ.ne', hN.ne']; ring
    dsimp only
    rw [hnext, hrow_zero, zero_add]
    dsimp only
    rw [hinner, hnorm_yx, hgmu] at hdesc
    have hL_eq : ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) / γ = L := rfl
    rw [hL_eq] at hdesc
    have hquad_rew : -(1 / L) * ∑ j, (∑ i, Xk i j - b j) ^ 2 +
        (L / 2) * ((1 / L ^ 2) * ∑ j, (∑ i, Xk i j - b j) ^ 2) =
        -(γ / (2 * N)) * ∑ j, (∑ i, Xk i j - b j) ^ 2 := by
      calc -(1 / L) * ∑ j, (∑ i, Xk i j - b j) ^ 2 +
            (L / 2) * ((1 / L ^ 2) * ∑ j, (∑ i, Xk i j - b j) ^ 2)
          = -((1 / L) - (L / 2) * (1 / L ^ 2)) * ∑ j, (∑ i, Xk i j - b j) ^ 2 := by ring
        _ = -(γ / (2 * N)) * ∑ j, (∑ i, Xk i j - b j) ^ 2 := by rw [hcoef]
    have hneg_eq : -dualObj C γ a b pk.1 (pk.2 - (1 / L) • vecMu g) - -dualObj C γ a b pk.1 pk.2 =
        dualObj C γ a b pk.1 pk.2 - dualObj C γ a b pk.1 (pk.2 - (1 / L) • vecMu g) := by ring
    rw [add_assoc, hquad_rew] at hdesc
    linarith [hdesc, hmax, hneg_eq]

/-- **Theorem 3.1 (`main.tex:261-262`)**: for `0 ≤ C`, `0 < γ`, `0 < ε`, simplex marginals
`(a, b)`, and `R = infNorm C + γ`, if `2 + 24 * (card ι + card κ)^2 * R / (γ * ε) ≤ K`, then
there exists `1 ≤ k ≤ K` such that `marginalL1Err (sinkhornPlan C γ a b k) a b ≤ ε`. -/
theorem sinkhorn_iteration_complexity {C : Matrix ι κ ℝ} (hC : ∀ i j, 0 ≤ C i j)
    {γ eps : ℝ} (hγ : 0 < γ) (heps : 0 < eps) {a : ι → ℝ} {b : κ → ℝ}
    (ha : isSimplexVec a) (hb : isSimplexVec b) {K : ℕ}
    (hK : 2 + 24 * ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) ^ 2 *
      (infNorm C + γ) / (γ * eps) ≤ (K : ℝ)) :
    ∃ k, 1 ≤ k ∧ k ≤ K ∧ marginalL1Err (sinkhornPlan C γ a b k) a b ≤ eps := by
  have : Nonempty ι := ha.nonempty
  have : Nonempty κ := hb.nonempty
  set N : ℝ := ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ)
  have hN2 : (2 : ℝ) ≤ N := by
    dsimp [N]
    have h1 : 1 ≤ Fintype.card ι := Fintype.card_pos
    have h2 : 1 ≤ Fintype.card κ := Fintype.card_pos
    exact_mod_cast (by omega : 2 ≤ Fintype.card ι + Fintype.card κ)
  have hN : 0 < N := by linarith
  set R : ℝ := infNorm C + γ
  have hR : 0 < R := add_pos_of_nonneg_of_pos (infNorm_nonneg C) hγ
  have hK1 : 1 ≤ K := by
    have : (2 : ℝ) ≤ (K : ℝ) := by
      have : 0 ≤ 24 * N ^ 2 * R / (γ * eps) := by positivity
      linarith
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (K : ℝ))
  by_contra hno
  push Not at hno
  obtain ⟨lamStar, muStar, _, hdeq, hlamStar, hmuStar, hmaxStar⟩ :=
    exists_optimal_dual_bounded hC hγ ha hb
  let Δ : ℕ → ℝ := fun k ↦
    dualObj C γ a b lamStar muStar -
      dualObj C γ a b (sinkhornIter C γ a b k).1 (sinkhornIter C γ a b k).2
  set c1 : ℝ := γ / (64 * N ^ 2 * R ^ 2)
  set c2 : ℝ := γ * eps ^ 2 / (2 * N ^ 2)
  have hc1 : 0 < c1 := by positivity
  have hc2 : 0 < c2 := by positivity
  have hΔ_pos : ∀ k, 1 ≤ k → k ≤ K → 0 < Δ k := by
    intro k hk1 hkK
    have herr : eps < marginalL1Err (sinkhornPlan C γ a b k) a b := hno k hk1 hkK
    have hΔ_nn : 0 ≤ Δ k := sub_nonneg.2 (hmaxStar _ _)
    rcases hΔ_nn.eq_or_lt with h0 | hpos_k
    · have heq_dual : dualObj C γ a b (sinkhornIter C γ a b k).1 (sinkhornIter C γ a b k).2 =
          regObj C γ (regOptPlan C γ a b) := by
        dsimp [Δ] at h0; linarith
      have hsd := dualObj_add_half_mul_norm_sq_le_lagrangian C hγ a b
        (Matrix.mem_transportPolytope.1 (regOptPlan_mem_transportPolytope C hγ ha hb)).1
        (sinkhornIter C γ a b k).1 (sinkhornIter C γ a b k).2
      rw [lagrangian_eq_regObj_of_hasMarginals C γ
        (Matrix.mem_transportPolytope.1 (regOptPlan_mem_transportPolytope C hγ ha hb)).2,
        heq_dual, ← sinkhornPlan_def] at hsd
      have hXeq : sinkhornPlan C γ a b k = regOptPlan C γ a b := by
        ext i j
        have hterm : (regOptPlan C γ a b i j - sinkhornPlan C γ a b k i j) ^ 2 ≤ 0 := by
          have hsum_le : ∑ i', ∑ j',
              (regOptPlan C γ a b i' j' - sinkhornPlan C γ a b k i' j') ^ 2 ≤ 0 := by
            nlinarith [hsd, half_pos hγ]
          exact (Finset.single_le_sum (fun j' _ ↦
              sq_nonneg (regOptPlan C γ a b i j' - sinkhornPlan C γ a b k i j'))
              (Finset.mem_univ j)).trans
            ((Finset.single_le_sum (fun i' _ ↦
              Finset.sum_nonneg fun j' _ ↦
                sq_nonneg (regOptPlan C γ a b i' j' - sinkhornPlan C γ a b k i' j'))
              (Finset.mem_univ i)).trans hsum_le)
        nlinarith [sq_nonneg (regOptPlan C γ a b i j - sinkhornPlan C γ a b k i j)]
      have hmarg0 : marginalL1Err (sinkhornPlan C γ a b k) a b = 0 := by
        rw [hXeq]
        have hm := (Matrix.hasMarginals_def (regOptPlan C γ a b) a b).1
          (Matrix.mem_transportPolytope.1 (regOptPlan_mem_transportPolytope C hγ ha hb)).2
        simp [marginalL1Err_def, hm.1, hm.2]
      linarith
    · exact hpos_k
  have hΔ_step : ∀ k, 1 ≤ k → k ≤ K →
      c1 * (Δ k) ^ 2 ≤ Δ k - Δ (k + 1) ∧ c2 ≤ Δ k - Δ (k + 1) := by
    intro k hk1 hkK
    have herr : eps < marginalL1Err (sinkhornPlan C γ a b k) a b := hno k hk1 hkK
    have hprog := sinkhornIter_dual_progress C hγ ha.nonneg hb.nonneg hk1
    set S : ℝ :=
      (∑ i, (∑ j, sinkhornPlan C γ a b k i j - a i) ^ 2) +
        ∑ j, (∑ i, sinkhornPlan C γ a b k i j - b j) ^ 2
    have hS_nn : 0 ≤ S := add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hdiff_ge : (γ / (2 * N)) * S ≤ Δ k - Δ (k + 1) := by
      dsimp [Δ]; linarith
    refine ⟨?_, ?_⟩
    · have hlem2 := sinkhorn_dual_subopt_le hC hγ ha hb hlamStar hmuStar k
      set E1 : ℝ := Real.sqrt (∑ i, (∑ j, sinkhornPlan C γ a b k i j - a i) ^ 2)
      set E2 : ℝ := Real.sqrt (∑ j, (∑ i, sinkhornPlan C γ a b k i j - b j) ^ 2)
      have hΔ_nn : 0 ≤ Δ k := (hΔ_pos k hk1 hkK).le
      have hΔ_sq : (Δ k) ^ 2 ≤ (4 * R * Real.sqrt N * (E1 + E2)) ^ 2 :=
        pow_le_pow_left₀ hΔ_nn hlem2 2
      have hE_sq : (E1 + E2) ^ 2 ≤ 2 * S := by
        have h1 : E1 ^ 2 = ∑ i, (∑ j, sinkhornPlan C γ a b k i j - a i) ^ 2 :=
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        have h2 : E2 ^ 2 = ∑ j, (∑ i, sinkhornPlan C γ a b k i j - b j) ^ 2 :=
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        nlinarith [sq_nonneg (E1 - E2)]
      have hrhs_sq : (4 * R * Real.sqrt N * (E1 + E2)) ^ 2 ≤ 32 * R ^ 2 * N * S := by
        calc (4 * R * Real.sqrt N * (E1 + E2)) ^ 2
            = 16 * R ^ 2 * (Real.sqrt N) ^ 2 * (E1 + E2) ^ 2 := by ring
          _ = 16 * R ^ 2 * N * (E1 + E2) ^ 2 := by rw [Real.sq_sqrt hN.le]
          _ ≤ 16 * R ^ 2 * N * (2 * S) := by gcongr
          _ = 32 * R ^ 2 * N * S := by ring
      have hc1_bd : c1 * (Δ k) ^ 2 ≤ (γ / (2 * N)) * S := by
        calc c1 * (Δ k) ^ 2
            ≤ c1 * (32 * R ^ 2 * N * S) := mul_le_mul_of_nonneg_left (hΔ_sq.trans hrhs_sq) hc1.le
          _ = (γ / (2 * N)) * S := by
              dsimp [c1]; field_simp [hN.ne', hR.ne']; ring
      exact hc1_bd.trans hdiff_ge
    · have hl1 := l1_marginal_err_le_sqrt_mul_norm (sinkhornPlan C γ a b k) a b
      have hnorm_sq : ‖margOp (sinkhornPlan C γ a b k) - pairToVec a b‖ ^ 2 = S := by
        rw [margOp_eq_pairToVec, pairToVec_sub, norm_sq_pairToVec]
      have heps_sq : eps ^ 2 ≤ N * S := by
        rw [marginalL1Err_def] at herr
        have hlt : eps < Real.sqrt N * ‖margOp (sinkhornPlan C γ a b k) - pairToVec a b‖ :=
          lt_of_lt_of_le herr hl1
        have hsq := pow_lt_pow_left₀ hlt heps.le (by norm_num : 2 ≠ 0)
        rw [mul_pow, Real.sq_sqrt hN.le, hnorm_sq] at hsq
        exact hsq.le
      have hc2_bd : c2 ≤ (γ / (2 * N)) * S := by
        calc c2 = (γ / (2 * N ^ 2)) * eps ^ 2 := by dsimp [c2]; ring
          _ ≤ (γ / (2 * N ^ 2)) * (N * S) := by gcongr
          _ = (γ / (2 * N)) * S := by field_simp [hN.ne']
      exact hc2_bd.trans hdiff_ge
  have hlt := two_phase_descent_bounded hc1 hc2 K hK1 hΔ_pos hΔ_step
  have hsqrt_prod : 2 / Real.sqrt (c1 * c2) ≤ 24 * N ^ 2 * R / (γ * eps) := by
    have hprod_eq : c1 * c2 = (γ * eps / (8 * Real.sqrt 2 * N ^ 2 * R)) ^ 2 := by
      have hsq2 : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
      dsimp [c1, c2]
      rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow, hsq2]
      field_simp [hN.ne', hR.ne']; ring
    have hbase_pos : 0 < γ * eps / (8 * Real.sqrt 2 * N ^ 2 * R) := by positivity
    rw [hprod_eq, Real.sqrt_sq hbase_pos.le]
    have hdiv : 2 / (γ * eps / (8 * Real.sqrt 2 * N ^ 2 * R)) =
        16 * Real.sqrt 2 * N ^ 2 * R / (γ * eps) := by
      field_simp [hγ.ne', heps.ne']; ring
    rw [hdiv]
    have h16 : 16 * Real.sqrt 2 ≤ 24 := by
      have hsq : (16 * Real.sqrt 2) ^ 2 ≤ (24 : ℝ) ^ 2 := by
        have h2 : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
        nlinarith [sq_nonneg (Real.sqrt 2)]
      nlinarith [Real.sqrt_nonneg 2]
    have hnum : 16 * Real.sqrt 2 * N ^ 2 * R ≤ 24 * N ^ 2 * R := by
      have : 0 ≤ N ^ 2 * R := by positivity
      nlinarith
    exact div_le_div_of_nonneg_right hnum (mul_pos hγ heps).le
  linarith

/-- Corollary for `sinkhornRun` (Algorithm 1): running Algorithm 1 for horizon
`K ≥ 2 + 24 * (card ι + card κ)^2 * (infNorm C + γ) / (γ * eps)` returns a dual pair whose
primal plan `primalFromDual C γ p.1 p.2` satisfies `marginalL1Err ≤ eps`. -/
theorem sinkhornRun_stopCond_of_ge {C : Matrix ι κ ℝ} (hC : ∀ i j, 0 ≤ C i j)
    {γ eps : ℝ} (hγ : 0 < γ) (heps : 0 < eps) {a : ι → ℝ} {b : κ → ℝ}
    (ha : isSimplexVec a) (hb : isSimplexVec b) {K : ℕ}
    (hK : 2 + 24 * ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) ^ 2 *
      (infNorm C + γ) / (γ * eps) ≤ (K : ℝ)) :
    sinkhornStopCond C γ a b eps (sinkhornRun C γ a b eps K) := by
  obtain ⟨k, hk1, hkK, hk_err⟩ := sinkhorn_iteration_complexity hC hγ heps ha hb hK
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [sinkhornPlan_def] at hk_err
  exact (sinkhornRun_spec C γ a b eps K).2
    ⟨j, by omega, (sinkhornStopCond_iff C γ a b eps (sinkhornIter C γ a b (j + 1))).2 hk_err⟩

end Theorem1

/-! ### Algorithm 2 and Theorem 3.2: `ε`-optimal feasible transport via Sinkhorn--Knopp -/

section Algorithm2AndTheorem2

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Algorithm 2 (`main.tex:309-323`)**: runs Algorithm 1 with regularisation
parameter `γ = eps / 2` and target `ℓ_1` marginal tolerance `eps / (16 * (infNorm C + eps / 2))`
for `K` iterations, then rounds the resulting primal matrix onto `Matrix.transportPolytope a b`
via `roundPlan`. -/
def approxOTSinkhorn (C : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (eps : ℝ) (K : ℕ) : Matrix ι κ ℝ :=
  let γ := eps / 2
  let eps' := eps / (16 * (infNorm C + γ))
  let p := sinkhornRun C γ a b eps' K
  roundPlan (primalFromDual C γ p.1 p.2) a b

theorem approxOT_sinkhorn_def (C : Matrix ι κ ℝ) (a : ι → ℝ) (b : κ → ℝ)
    (eps : ℝ) (K : ℕ) :
    approxOTSinkhorn C a b eps K =
      let γ := eps / 2
      let eps' := eps / (16 * (infNorm C + γ))
      let p := sinkhornRun C γ a b eps' K
      roundPlan (primalFromDual C γ p.1 p.2) a b := (rfl)

/-- Feasibility of Algorithm 2 (`approxOTSinkhorn C a b eps K ∈ Matrix.transportPolytope a b`)
whenever `0 < eps` and `(a, b)` are probability simplex vectors. -/
theorem approxOT_sinkhorn_mem_transportPolytope (C : Matrix ι κ ℝ) {eps : ℝ}
    (heps : 0 < eps) {a : ι → ℝ} {b : κ → ℝ}
    (ha : isSimplexVec a) (hb : isSimplexVec b) (K : ℕ) :
    approxOTSinkhorn C a b eps K ∈ Matrix.transportPolytope a b := by
  rw [approxOT_sinkhorn_def]
  exact roundPlan_mem_transportPolytope
    (fun i j ↦ primalFromDual_nonneg (half_pos heps) _ _ i j) ha hb

/-- Primal cost gap bound at any dual pair `(lam, mu)` with bounded oscillation `R`:
`otCost C (primalFromDual C γ lam mu) ≤ otCost C XStar + γ / 2 + 2 * R * marginalL1Err X a b`. -/
theorem otCost_primalFromDual_sub_le_of_span {C : Matrix ι κ ℝ} {γ R : ℝ}
    (hγ : 0 < γ) (hR : 0 ≤ R) {a : ι → ℝ} {b : κ → ℝ}
    (ha : isSimplexVec a) (hb : isSimplexVec b)
    {lam : ι → ℝ} {mu : κ → ℝ}
    (hspan_lam : ∀ i₁ i₂, lam i₁ - lam i₂ ≤ R)
    (hspan_sum : ∀ i j, |lam i + mu j| ≤ 2 * R)
    {XStar : Matrix ι κ ℝ} (hXStar : XStar ∈ Matrix.transportPolytope a b) :
    let X := primalFromDual C γ lam mu
    otCost C X - otCost C XStar ≤ γ / 2 + 2 * R * marginalL1Err X a b := by
  intro X
  obtain ⟨i₀⟩ := ha.nonempty
  have hlag := lagrangian_primalFromDual C hγ a b lam mu
  have hweak := weak_duality C hγ a b hXStar lam mu
  have hreg_ub : regObj C γ XStar ≤ otCost C XStar + γ / 2 := by
    rw [regObj_def]
    have hsq := sum_sq_le_one_of_mem_transportPolytope ha hXStar
    nlinarith [half_pos hγ]
  have hX_lb : otCost C X ≤ regObj C γ X := by
    rw [regObj_def]
    have hnn : 0 ≤ (γ / 2) * ∑ i, ∑ j, (X i j) ^ 2 :=
      mul_nonneg (half_pos hγ).le
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith
  have hsum_bal : (∑ i, (∑ j, X i j - a i)) = ∑ j, (∑ i, X i j - b j) := by
    simp_rw [Finset.sum_sub_distrib, ha.sum_eq_one, hb.sum_eq_one]
    rw [Finset.sum_comm]
  have hlin_shift :
      (∑ i, lam i * (∑ j, X i j - a i)) + ∑ j, mu j * (∑ i, X i j - b j) =
      (∑ i, (lam i - lam i₀) * (∑ j, X i j - a i)) +
        ∑ j, (mu j + lam i₀) * (∑ i, X i j - b j) := by
    have h1 : ∑ i, lam i * (∑ j, X i j - a i) =
        (∑ i, (lam i - lam i₀) * (∑ j, X i j - a i)) +
          lam i₀ * ∑ i, (∑ j, X i j - a i) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have h2 : ∑ j, mu j * (∑ i, X i j - b j) =
        (∑ j, (mu j + lam i₀) * (∑ i, X i j - b j)) -
          lam i₀ * ∑ j, (∑ i, X i j - b j) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, h2, hsum_bal]
    ring
  have hlin_bd :
      -(2 * R * marginalL1Err X a b) ≤
        (∑ i, lam i * (∑ j, X i j - a i)) + ∑ j, mu j * (∑ i, X i j - b j) := by
    rw [hlin_shift]
    have hb1 : -(2 * R * ∑ i, |∑ j, X i j - a i|) ≤
        ∑ i, (lam i - lam i₀) * (∑ j, X i j - a i) := by
      have hterm : ∀ i, -(2 * R * |∑ j, X i j - a i|) ≤
          (lam i - lam i₀) * (∑ j, X i j - a i) := fun i ↦ by
        have habs : |lam i - lam i₀| ≤ 2 * R :=
          abs_le.2 ⟨by linarith [hspan_lam i₀ i], by linarith [hspan_lam i i₀]⟩
        have hprod : |(lam i - lam i₀) * (∑ j, X i j - a i)| ≤ 2 * R * |∑ j, X i j - a i| := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right habs (abs_nonneg _)
        linarith [(abs_le.1 hprod).1]
      calc -(2 * R * ∑ i, |∑ j, X i j - a i|)
          = ∑ i, -(2 * R * |∑ j, X i j - a i|) := by rw [Finset.mul_sum, Finset.sum_neg_distrib]
        _ ≤ ∑ i, (lam i - lam i₀) * (∑ j, X i j - a i) := Finset.sum_le_sum fun i _ ↦ hterm i
    have hb2 : -(2 * R * ∑ j, |∑ i, X i j - b j|) ≤
        ∑ j, (mu j + lam i₀) * (∑ i, X i j - b j) := by
      have hterm : ∀ j, -(2 * R * |∑ i, X i j - b j|) ≤
          (mu j + lam i₀) * (∑ i, X i j - b j) := fun j ↦ by
        have habs : |mu j + lam i₀| ≤ 2 * R := by
          simpa [add_comm] using hspan_sum i₀ j
        have hprod : |(mu j + lam i₀) * (∑ i, X i j - b j)| ≤ 2 * R * |∑ i, X i j - b j| := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right habs (abs_nonneg _)
        linarith [(abs_le.1 hprod).1]
      calc -(2 * R * ∑ j, |∑ i, X i j - b j|)
          = ∑ j, -(2 * R * |∑ i, X i j - b j|) := by rw [Finset.mul_sum, Finset.sum_neg_distrib]
        _ ≤ ∑ j, (mu j + lam i₀) * (∑ i, X i j - b j) := Finset.sum_le_sum fun j _ ↦ hterm j
    rw [marginalL1Err_def]
    linarith
  rw [lagrangian_def] at hlag
  linarith

private lemma isEpsOTOptimal_approxOT_sinkhorn_of_R_bound {C : Matrix ι κ ℝ}
    (hC : ∀ i j, 0 ≤ C i j) {eps : ℝ} (heps : 0 < eps) {a : ι → ℝ} {b : κ → ℝ}
    (ha : isSimplexVec a) (hb : isSimplexVec b) {K : ℕ}
    (hK : 2 + 768 * ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) ^ 2 *
      (infNorm C + eps / 2) ^ 2 / eps ^ 2 ≤ (K : ℝ)) :
    IsEpsOTOptimal C a b eps (approxOTSinkhorn C a b eps K) := by
  set N : ℝ := ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ)
  set γ : ℝ := eps / 2
  have hγ : 0 < γ := half_pos heps
  set R : ℝ := infNorm C + γ
  have hR : 0 < R := add_pos_of_nonneg_of_pos (infNorm_nonneg C) hγ
  set eps' : ℝ := eps / (16 * R)
  have heps' : 0 < eps' := div_pos heps (by positivity)
  have hK_alg1 : 2 + 24 * N ^ 2 * R / (γ * eps') ≤ (K : ℝ) := by
    have hrew : 24 * N ^ 2 * R / (γ * eps') = 768 * N ^ 2 * R ^ 2 / eps ^ 2 := by
      dsimp [γ, eps']; field_simp [heps.ne', hR.ne']; ring
    linarith
  have hstop : sinkhornStopCond C γ a b eps' (sinkhornRun C γ a b eps' K) :=
    sinkhornRun_stopCond_of_ge hC hγ heps' ha hb hK_alg1
  obtain ⟨j, _, hrun_eq⟩ := (sinkhornRun_spec C γ a b eps' K).1
  set p := sinkhornRun C γ a b eps' K
  set X' := primalFromDual C γ p.1 p.2
  have hspan : (∀ i₁ i₂, p.1 i₁ - p.1 i₂ ≤ R) ∧ (∀ j₁ j₂, p.2 j₁ - p.2 j₂ ≤ R) ∧
      (∀ i j, |p.1 i + p.2 j| ≤ 2 * R) := by
    rw [hrun_eq]
    exact sinkhornIter_span_le hC hγ ha hb (j + 1)
  have herr_le : marginalL1Err X' a b ≤ eps' := (sinkhornStopCond_iff C γ a b eps' p).1 hstop
  refine isEpsOTOptimal_iff.2 ⟨approxOT_sinkhorn_mem_transportPolytope C heps ha hb K, ?_⟩
  intro XStar hXStar
  have hgap1 :=
    otCost_primalFromDual_sub_le_of_span (C := C) hγ hR.le ha hb hspan.1 hspan.2.2 hXStar
  have h2R_err : 2 * R * marginalL1Err X' a b ≤ eps / 8 := by
    calc 2 * R * marginalL1Err X' a b
        ≤ 2 * R * eps' := mul_le_mul_of_nonneg_left herr_le (by positivity)
      _ = eps / 8 := by dsimp [eps']; field_simp [hR.ne']; ring
  have hround :=
    otCost_roundPlan_sub_le C (F := X') (fun i j ↦ primalFromDual_nonneg hγ p.1 p.2 i j) ha hb
  rw [← marginalL1Err_def] at hround
  have hC_le_R : infNorm C ≤ R := by dsimp [R]; linarith
  have hround_bd : otCost C (roundPlan X' a b) - otCost C X' ≤ eps / 8 := by
    have herr_nn : 0 ≤ marginalL1Err X' a b := by
      rw [marginalL1Err_def]
      exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    calc otCost C (roundPlan X' a b) - otCost C X'
        ≤ 2 * infNorm C * marginalL1Err X' a b := hround
      _ ≤ 2 * R * marginalL1Err X' a b := by gcongr
      _ ≤ eps / 8 := h2R_err
  have hγ2 : γ / 2 = eps / 4 := by dsimp [γ]; ring
  have htot : otCost C (roundPlan X' a b) - otCost C XStar ≤ eps := by
    linarith [hgap1, h2R_err, hround_bd, hγ2]
  rw [approxOT_sinkhorn_def]
  change otCost C (roundPlan X' a b) - eps ≤ otCost C XStar
  linarith [htot]

/-- **Theorem 3.2 (`main.tex:302-306`)**: for `0 ≤ C`, `0 < eps`, simplex marginals `(a, b)`,
and `K ≥ 2 + 768 * (card ι + card κ)^2 * (infNorm C + eps)^2 / eps^2`
(`O((n + m)^2 (‖C‖_∞ + ε)^2 / ε^2)`), Algorithm 2 returns an `eps`-optimal feasible transport plan
`IsEpsOTOptimal C a b eps (approxOTSinkhorn C a b eps K)`. -/
theorem isEpsOTOptimal_approxOT_sinkhorn {C : Matrix ι κ ℝ} (hC : ∀ i j, 0 ≤ C i j)
    {eps : ℝ} (heps : 0 < eps) {a : ι → ℝ} {b : κ → ℝ}
    (ha : isSimplexVec a) (hb : isSimplexVec b) {K : ℕ}
    (hK : 2 + 768 * ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) ^ 2 *
      (infNorm C + eps) ^ 2 / eps ^ 2 ≤ (K : ℝ)) :
    IsEpsOTOptimal C a b eps (approxOTSinkhorn C a b eps K) := by
  have hR_le : infNorm C + eps / 2 ≤ infNorm C + eps := by linarith
  have hR_nn : 0 ≤ infNorm C + eps / 2 := add_nonneg (infNorm_nonneg C) (half_pos heps).le
  have hR_sq : (infNorm C + eps / 2) ^ 2 ≤ (infNorm C + eps) ^ 2 :=
    pow_le_pow_left₀ hR_nn hR_le 2
  have hnum : 768 * ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) ^ 2 * (infNorm C + eps / 2) ^ 2 ≤
      768 * ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) ^ 2 * (infNorm C + eps) ^ 2 := by
    gcongr
  have hdiv :
      768 * ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) ^ 2 * (infNorm C + eps / 2) ^ 2 / eps ^ 2 ≤
      768 * ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) ^ 2 * (infNorm C + eps) ^ 2 / eps ^ 2 :=
    div_le_div_of_nonneg_right hnum (sq_nonneg eps)
  exact isEpsOTOptimal_approxOT_sinkhorn_of_R_bound hC heps ha hb (by linarith)

/-- **Theorem 3.2 (pure `‖C‖_∞` form matching `main.tex:302-306`)**: for `0 ≤ C`, `0 < eps`,
simplex marginals `(a, b)`, and `K ≥ 1729 * (card ι + card κ)^2 * (infNorm C)^2 / eps^2`
(`O((n + m)^2 ‖C‖_∞^2 / ε^2)`), Algorithm 2 returns an `eps`-optimal feasible transport plan
`IsEpsOTOptimal C a b eps (approxOTSinkhorn C a b eps K)`. -/
theorem isEpsOTOptimal_approxOT_sinkhorn_infNorm {C : Matrix ι κ ℝ} (hC : ∀ i j, 0 ≤ C i j)
    {eps : ℝ} (heps : 0 < eps) {a : ι → ℝ} {b : κ → ℝ}
    (ha : isSimplexVec a) (hb : isSimplexVec b) {K : ℕ}
    (hK : 1729 * ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ) ^ 2 *
      (infNorm C) ^ 2 / eps ^ 2 ≤ (K : ℝ)) :
    IsEpsOTOptimal C a b eps (approxOTSinkhorn C a b eps K) := by
  by_cases hC_le : infNorm C ≤ eps
  · refine isEpsOTOptimal_iff.2 ⟨approxOT_sinkhorn_mem_transportPolytope C heps ha hb K, ?_⟩
    intro XStar hXStar
    have hcost := otCost_sub_le_infNorm hC ha
      (approxOT_sinkhorn_mem_transportPolytope C heps ha hb K) hXStar
    linarith
  · push Not at hC_le
    have : Nonempty ι := ha.nonempty
    have : Nonempty κ := hb.nonempty
    set N : ℝ := ((Fintype.card ι + Fintype.card κ : ℕ) : ℝ)
    have hN2 : (2 : ℝ) ≤ N := by
      dsimp [N]
      have h1 : 1 ≤ Fintype.card ι := Fintype.card_pos
      have h2 : 1 ≤ Fintype.card κ := Fintype.card_pos
      exact_mod_cast (by omega : 2 ≤ Fintype.card ι + Fintype.card κ)
    have hNsq : (4 : ℝ) ≤ N ^ 2 := by nlinarith
    have heps_sq : 0 < eps ^ 2 := sq_pos_of_pos heps
    have hC_gt : 1 < infNorm C / eps := (one_lt_div heps).2 hC_le
    have hratio : (1 : ℝ) ≤ (infNorm C / eps) ^ 2 := by nlinarith
    have htwo_le : (2 : ℝ) ≤ N ^ 2 * (infNorm C) ^ 2 / eps ^ 2 := by
      have h4 : (4 : ℝ) ≤ N ^ 2 * (infNorm C / eps) ^ 2 := by nlinarith
      have heq : N ^ 2 * (infNorm C / eps) ^ 2 = N ^ 2 * (infNorm C) ^ 2 / eps ^ 2 := by
        field_simp [heps.ne']
      linarith
    have hR_le : infNorm C + eps / 2 ≤ (3 / 2) * infNorm C := by linarith
    have hR_nn : 0 ≤ infNorm C + eps / 2 := add_nonneg (infNorm_nonneg C) (half_pos heps).le
    have hR_sq : (infNorm C + eps / 2) ^ 2 ≤ ((3 / 2 : ℝ) * infNorm C) ^ 2 :=
      pow_le_pow_left₀ hR_nn hR_le 2
    have h768 : 768 * N ^ 2 * (infNorm C + eps / 2) ^ 2 / eps ^ 2 ≤
        1728 * N ^ 2 * (infNorm C) ^ 2 / eps ^ 2 := by
      have hnum : 768 * N ^ 2 * (infNorm C + eps / 2) ^ 2 ≤ 1728 * N ^ 2 * (infNorm C) ^ 2 := by
        have h94 : ((3 / 2 : ℝ) * infNorm C) ^ 2 = (9 / 4 : ℝ) * (infNorm C) ^ 2 := by ring
        have hNsq_nn : 0 ≤ N ^ 2 := sq_nonneg N
        calc 768 * N ^ 2 * (infNorm C + eps / 2) ^ 2
            ≤ 768 * N ^ 2 * ((3 / 2 : ℝ) * infNorm C) ^ 2 := by gcongr
          _ = 1728 * N ^ 2 * (infNorm C) ^ 2 := by rw [h94]; ring
      exact div_le_div_of_nonneg_right hnum heps_sq.le
    have hK' : 2 + 768 * N ^ 2 * (infNorm C + eps / 2) ^ 2 / eps ^ 2 ≤ (K : ℝ) := by
      have h1729 : 2 + 768 * N ^ 2 * (infNorm C + eps / 2) ^ 2 / eps ^ 2 ≤
          1729 * N ^ 2 * (infNorm C) ^ 2 / eps ^ 2 := by
        have hadd :
            N ^ 2 * (infNorm C) ^ 2 / eps ^ 2 + 1728 * N ^ 2 * (infNorm C) ^ 2 / eps ^ 2 =
            1729 * N ^ 2 * (infNorm C) ^ 2 / eps ^ 2 := by
          rw [← add_div]; ring_nf
        linarith
      exact h1729.trans hK
    exact isEpsOTOptimal_approxOT_sinkhorn_of_R_bound hC heps ha hb hK'

end Algorithm2AndTheorem2

/-! ### Explicit `Fin 2` counterexamples for source discrepancies in Section 3.2 -/

section SourceDiscrepancyCounterexamples

/-- Zero `2 × 2` cost matrix used in the Section 3.2 source-discrepancy counterexamples. -/
def cxCostZero : Matrix (Fin 2) (Fin 2) ℝ := 0

/-- Marginal vector `(1, 0)` on `Fin 2` for the Lemma 1 radius counterexample. -/
def cxMargA1 : Fin 2 → ℝ
  | 0 => 1
  | 1 => 0

/-- Uniform marginal vector `(1/2, 1/2)` on `Fin 2` for the Lemma 1 radius counterexample. -/
def cxMargB1 : Fin 2 → ℝ
  | 0 => 1 / 2
  | 1 => 1 / 2

private lemma cxMargA1_simplex : isSimplexVec cxMargA1 := by
  refine isSimplexVec_iff.2 ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> norm_num [cxMargA1]
  · simp [Fin.sum_univ_two, cxMargA1]

private lemma cxMargB1_simplex : isSimplexVec cxMargB1 := by
  refine isSimplexVec_iff.2 ⟨fun j ↦ ?_, ?_⟩
  · fin_cases j <;> norm_num [cxMargB1]
  · simp [Fin.sum_univ_two, cxMargB1]; norm_num

private lemma infNorm_cxCostZero : infNorm cxCostZero = 0 := by
  refine le_antisymm (infNorm_le le_rfl fun i j ↦ by simp [cxCostZero]) (infNorm_nonneg _)

/-- **Counterexample to Lemma 1 radius formula in `main.tex`**:
for `n = m = 2`, `C = 0`, `γ = 1`, `a = (1, 0)`, `b = (1/2, 1/2)`, `main.tex` defines
`R_paper = ‖C‖_∞ + (γ / min{n, m}) (1 - max_{i,j} {a_i, b_j}) = 0`, whereas after 1 step of
Algorithm 1 (`sinkhornIter`), `λ_1(1) - λ_1(0) = 1/2 > 0`. -/
theorem lem_radius_paper_counterexample :
    let R_paper : ℝ :=
      infNorm cxCostZero + (1 / (min 2 2 : ℝ)) * (1 - 1)
    R_paper = 0 ∧
      (sinkhornIter cxCostZero 1 cxMargA1 cxMargB1 1).1 1 -
        (sinkhornIter cxCostZero 1 cxMargA1 cxMargB1 1).1 0 = 1 / 2 := by
  refine ⟨by simp [infNorm_cxCostZero], ?_⟩
  have hrow0 : max 0 (-sinkhornUpdateLam cxCostZero 1 cxMargA1 (0 : Fin 2 → ℝ) 0) +
      max 0 (-sinkhornUpdateLam cxCostZero 1 cxMargA1 (0 : Fin 2 → ℝ) 0) = 1 := by
    have h := rowPosSum_sinkhornUpdateLam cxCostZero zero_lt_one cxMargA1_simplex.nonneg
      (0 : Fin 2 → ℝ) 0
    rw [rowPosSum_def, Fin.sum_univ_two] at h
    simpa [cxCostZero, cxMargA1] using h
  have hrow1 : max 0 (-sinkhornUpdateLam cxCostZero 1 cxMargA1 (0 : Fin 2 → ℝ) 1) +
      max 0 (-sinkhornUpdateLam cxCostZero 1 cxMargA1 (0 : Fin 2 → ℝ) 1) = 0 := by
    have h := rowPosSum_sinkhornUpdateLam cxCostZero zero_lt_one cxMargA1_simplex.nonneg
      (0 : Fin 2 → ℝ) 1
    rw [rowPosSum_def, Fin.sum_univ_two] at h
    simpa [cxCostZero, cxMargA1] using h
  set l0 := sinkhornUpdateLam cxCostZero 1 cxMargA1 (0 : Fin 2 → ℝ) 0
  set l1 := sinkhornUpdateLam cxCostZero 1 cxMargA1 (0 : Fin 2 → ℝ) 1
  have hl0 : l0 = -1 / 2 := by
    rcases le_total 0 (-l0) with h | h
    · rw [max_eq_right h] at hrow0; linarith
    · rw [max_eq_left h] at hrow0; linarith
  have hl1 : l1 = 0 := by
    rcases le_total 0 (-l1) with h | h
    · rw [max_eq_right h] at hrow1; linarith
    · rw [max_eq_left h] at hrow1
      have hub : l1 ≤ -Finset.univ.inf' Finset.univ_nonempty (0 : Fin 2 → ℝ) :=
        (sinkhornUpdateLam_between (fun _ _ ↦ le_rfl) zero_lt_one cxMargA1_simplex
          (0 : Fin 2 → ℝ) 1).2
      have hmin0 : Finset.univ.inf' Finset.univ_nonempty (0 : Fin 2 → ℝ) = 0 := by
        refine le_antisymm (Finset.inf'_le _ (Finset.mem_univ 0))
          ((Finset.le_inf'_iff Finset.univ_nonempty (0 : Fin 2 → ℝ)).2 fun _ _ ↦ le_rfl)
      rw [hmin0, neg_zero] at hub
      linarith
  have hstep : sinkhornIter cxCostZero 1 cxMargA1 cxMargB1 1 =
      (sinkhornUpdateLam cxCostZero 1 cxMargA1 (0 : Fin 2 → ℝ), 0) := by
    rw [sinkhornIter_succ, sinkhornIter_zero, sinkhornStep_def]
    simp
  rw [hstep]
  change l1 - l0 = 1 / 2
  rw [hl0, hl1]
  ring

/-- Uniform marginal vector `(1/2, 1/2)` on `Fin 2` for the Theorem 3.1 step counterexample. -/
def cxMargA2 : Fin 2 → ℝ
  | 0 => 1 / 2
  | 1 => 1 / 2

/-- Marginal vector `(1, 0)` on `Fin 2` for the Theorem 3.1 step counterexample. -/
def cxMargB2 : Fin 2 → ℝ
  | 0 => 1
  | 1 => 0

private lemma cxMargA2_simplex : isSimplexVec cxMargA2 := by
  refine isSimplexVec_iff.2 ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> norm_num [cxMargA2]
  · simp [Fin.sum_univ_two, cxMargA2]; norm_num

/-- **Counterexample to Theorem 3.1 intermediate step in `main.tex:270-275`**:
for `n = m = 2`, `C = 0`, `γ = 1`, `a = (1/2, 1/2)`, `b = (1, 0)`, at `(λ_0, μ_0) = (0, 0)`,
`main.tex` claims `φ(λ_1, μ_1) - φ(0, 0) ≥ (γ / n) ‖X_0 1_m - a‖_2^2 = 1/4`, whereas the true
dual ascent is `φ(λ_1, 0) - φ(0, 0) = 1/8 < 1/4`. -/
theorem thm_sinkhorn_it_step_counterexample :
    let p1 := sinkhornIter cxCostZero 1 cxMargA2 cxMargB2 1
    let X0 := primalFromDual cxCostZero 1 0 0
    dualObj cxCostZero 1 cxMargA2 cxMargB2 p1.1 p1.2 -
        dualObj cxCostZero 1 cxMargA2 cxMargB2 0 0 = 1 / 8 ∧
      (1 / (2 : ℝ)) * ∑ i : Fin 2, (∑ j : Fin 2, X0 i j - cxMargA2 i) ^ 2 = 1 / 4 := by
  have hrow0 : max 0 (-sinkhornUpdateLam cxCostZero 1 cxMargA2 (0 : Fin 2 → ℝ) 0) +
      max 0 (-sinkhornUpdateLam cxCostZero 1 cxMargA2 (0 : Fin 2 → ℝ) 0) = 1 / 2 := by
    have h := rowPosSum_sinkhornUpdateLam cxCostZero zero_lt_one cxMargA2_simplex.nonneg
      (0 : Fin 2 → ℝ) 0
    rw [rowPosSum_def, Fin.sum_univ_two] at h
    simpa [cxCostZero, cxMargA2] using h
  have hrow1 : max 0 (-sinkhornUpdateLam cxCostZero 1 cxMargA2 (0 : Fin 2 → ℝ) 1) +
      max 0 (-sinkhornUpdateLam cxCostZero 1 cxMargA2 (0 : Fin 2 → ℝ) 1) = 1 / 2 := by
    have h := rowPosSum_sinkhornUpdateLam cxCostZero zero_lt_one cxMargA2_simplex.nonneg
      (0 : Fin 2 → ℝ) 1
    rw [rowPosSum_def, Fin.sum_univ_two] at h
    simpa [cxCostZero, cxMargA2] using h
  set l0 := sinkhornUpdateLam cxCostZero 1 cxMargA2 (0 : Fin 2 → ℝ) 0
  set l1 := sinkhornUpdateLam cxCostZero 1 cxMargA2 (0 : Fin 2 → ℝ) 1
  have hl0 : l0 = -1 / 4 := by
    rcases le_total 0 (-l0) with h | h
    · rw [max_eq_right h] at hrow0; linarith
    · rw [max_eq_left h] at hrow0; linarith
  have hl1 : l1 = -1 / 4 := by
    rcases le_total 0 (-l1) with h | h
    · rw [max_eq_right h] at hrow1; linarith
    · rw [max_eq_left h] at hrow1; linarith
  have hstep : sinkhornIter cxCostZero 1 cxMargA2 cxMargB2 1 =
      (sinkhornUpdateLam cxCostZero 1 cxMargA2 (0 : Fin 2 → ℝ), 0) := by
    rw [sinkhornIter_succ, sinkhornIter_zero, sinkhornStep_def]
    simp
  refine ⟨?_, ?_⟩
  · rw [hstep]
    change dualObj cxCostZero 1 cxMargA2 cxMargB2 (sinkhornUpdateLam cxCostZero 1 cxMargA2 0) 0 -
      dualObj cxCostZero 1 cxMargA2 cxMargB2 0 0 = 1 / 8
    simp only [dualObj_def, Fin.sum_univ_two, cxCostZero, cxMargA2, cxMargB2, Matrix.zero_apply,
      Pi.zero_apply, zero_sub, sub_zero, neg_zero, max_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero, mul_zero]
    change -(1 / (2 * 1)) * ((max 0 (-l0) ^ 2 + max 0 (-l1) ^ 2) +
        (max 0 (-l0) ^ 2 + max 0 (-l1) ^ 2)) -
      (l0 * (1 / 2) + l1 * (1 / 2)) - 0 * 1 -
      (-(0 * (1 / 2) + 0 * (1 / 2)) - 0 * 1) = 1 / 8
    rw [hl0, hl1]
    norm_num
  · rw [Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, primalFromDual_apply zero_lt_one, cxCostZero, cxMargA2,
      Matrix.zero_apply, Pi.zero_apply, sub_zero, neg_zero, max_self, zero_div]
    norm_num

end SourceDiscrepancyCounterexamples

end Papers.arxiv_2307_00321

end


