module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xueyan Niu, Deniz Gündüz, Bo Bai, Wei Han,
   "Conditional Rate-Distortion-Perception Trade-Off", arXiv:2305.09318 (v2),
   https://arxiv.org/abs/2305.09318. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_09318.EmpiricalConcentrate
public import Papers.arxiv_2305_09318.LikelihoodEncoder

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Section IV Direct Coding Theorem (Achievability, Theorem 2.1)

Codebook variance concentration for $\mathbb{E}_{\mathbf{Q}_{X^n Y^n}}[F]$, expected distortion
and empirical/strong perception bounds for `likelihoodCode`, simultaneous derandomization over
$\mathcal{C}^{(n)}$, and Theorem 2.1 for $\mathcal{R}_\gamma^{(e)}$,
$\mathcal{R}_\gamma^{(s),\mathrm{full}}$, $\mathcal{R}_\gamma^{(s)-}$, and
$\mathcal{R}_\gamma^{(s)+}$ ($1 \le \Pi$) from Niu–Gündüz–Bai–Han (`arXiv:2305.09318v2`,
Section IV, lines 371–535).

## Main declarations

- `Papers.arxiv_2305_09318.expect_abs_auxiliary_expect_sub_prod_le`:
  $O(B / \sqrt{M M_0})$ codebook concentration of $\mathbb{E}_{\mathbf{Q}_{X^n Y^n}}[F]$ around
  $\mathbb{E}_{\bar{P}_{XY}^{\otimes n}}[F]$.
- `Papers.arxiv_2305_09318.expect_codeExpectedDistortion_likelihoodCode_le`:
  codebook-averaged expected distortion bound for `likelihoodCode`.
- `Papers.arxiv_2305_09318.expect_codeEmpiricalPerception_likelihoodCode_le`:
  codebook-averaged empirical perception bound for `likelihoodCode`.
- `Papers.arxiv_2305_09318.IsBoundedDistortion.isAchievableEmpirical_of_mem_empiricalRegionGamma`:
  Theorem 2.1 for empirical perception $\mathcal{R}_\gamma^{(e)}$.
- `Papers.arxiv_2305_09318.IsBoundedDistortion.isAchievableStrong_of_mem_strongFullRegionGamma`:
  Theorem 2.1 for unsplit strong perception
  $\mathcal{R}_\gamma^{(s),\mathrm{full}}$.
- `Papers.arxiv_2305_09318.IsBoundedDistortion.isAchievableStrong_of_mem_strongMinusRegionGamma`:
  Theorem 2.1 for active strong perception $\mathcal{R}_\gamma^{(s)-}$.
- `Papers.arxiv_2305_09318.IsBoundedDistortion`
  `.isAchievableStrong_of_mem_strongPlusRegionGamma_of_one_le`:
  Theorem 2.1 for relaxed strong perception
  $\mathcal{R}_\gamma^{(s)+}$ when $1 \le \Pi$.

## Source correspondence

In `main.tex` (Section IV,
lines 371–535):
- Expected distortion & perception bounds (lines 494–534):
  `expect_abs_auxiliary_expect_sub_prod_le`,
  `expect_codeExpectedDistortion_likelihoodCode_le`,
  `expect_codeEmpiricalPerception_likelihoodCode_le`.
- Theorem 2.1 (lines 290–292 & 371–535):
  `IsBoundedDistortion.isAchievableEmpirical_of_mem_empiricalRegionGamma`,
  `IsBoundedDistortion.isAchievableStrong_of_mem_strongFullRegionGamma`,
  `IsBoundedDistortion.isAchievableStrong_of_mem_strongMinusRegionGamma`,
  `IsBoundedDistortion.isAchievableStrong_of_mem_strongPlusRegionGamma_of_one_le`.

## Formalization Notes

- For $\mathcal{R}_\gamma^{(s)+}$ (Definition 5, lines 263–266, and Theorem 2.1, lines 290–292), the
  paper's side condition $\Pi \ge f(\Delta)$ assumes that strong perception is inactive whenever
  $\Pi \ge f(\Delta)$ (lines 303–305), which is valid when $1 \le \Pi$
  (`isAchievableStrong_of_mem_strongPlusRegionGamma_of_one_le`) but can fail when $f(\Delta) = 0$
  and $0 \le \Pi < 1$ with $R_0 = 0$.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2305_09318

/-! ### Codebook variance concentration for $\mathbf{Q}_{X^n Y^n}$ -/

section VarianceConcentration
variable {X Z U Y : Type*}

private lemma piSplit_toReal_dep {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    (μ : ∀ j, PMF (α j)) (i : ι) (a : α i) (rest : ∀ k : {k // k ≠ i}, α k.1) :
    (PMF.pi μ ((Equiv.piSplitAt i α).symm (a, rest))).toReal =
      (μ i a).toReal * (PMF.pi (fun k : {k // k ≠ i} ↦ μ k.1) rest).toReal := by
  let eqv := (Equiv.piSplitAt i α).symm
  rw [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hi : eqv (a, rest) i = a := by simp [eqv]
  rw [hi]; congr 1; rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
  let esub : ↥(Finset.univ.erase i) ≃ {k : ι // k ≠ i} :=
    ⟨fun k ↦ ⟨k.1, (Finset.mem_erase.mp k.2).1⟩,
      fun k ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← esub.symm.prod_comp]; refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hk : eqv (a, rest) k.1 = rest k := by simp [eqv, k.2]
  change (μ k.1 (eqv (a, rest) k.1)).toReal = (μ k.1 (rest k)).toReal; rw [hk]

private lemma sum_pi_eval_mul_dep {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ j, Fintype (α j)] (μ : ∀ j, PMF (α j)) (i : ι) (g : α i → ℝ) :
    (∑ x : ∀ j, α j, (PMF.pi μ x).toReal * g (x i)) = ∑ a : α i, (μ i a).toReal * g a := by
  let eqv := (Equiv.piSplitAt i α).symm
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (a : α i) (rest : ∀ k : {k // k ≠ i}, α k.1),
      (PMF.pi μ (eqv (a, rest))).toReal * g (eqv (a, rest) i) =
        ((μ i a).toReal * g a) * (PMF.pi (fun k : {k // k ≠ i} ↦ μ k.1) rest).toReal :=
    fun a rest ↦ by
      have hi : eqv (a, rest) i = a := by simp [eqv]
      rw [hi, piSplit_toReal_dep μ i a rest]; ring
  simp_rw [hterm, ← Finset.mul_sum,
    (PMF.pi (fun k : {k // k ≠ i} ↦ μ k.1)).sum_toReal_eq_one, mul_one]

private lemma sum_pi_pair_mul_dep {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ j, Fintype (α j)] (μ : ∀ j, PMF (α j)) {i j : ι} (hne : j ≠ i)
    (g₁ : α i → ℝ) (g₂ : α j → ℝ) :
    (∑ x : ∀ k, α k, (PMF.pi μ x).toReal * (g₁ (x i) * g₂ (x j))) =
      (∑ a : α i, (μ i a).toReal * g₁ a) * (∑ b : α j, (μ j b).toReal * g₂ b) := by
  let eqv := (Equiv.piSplitAt i α).symm
  let j₀ : {k : ι // k ≠ i} := ⟨j, hne⟩
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  have hs1 : ∀ (a : α i) (rest : ∀ k : {k // k ≠ i}, α k.1),
      (PMF.pi μ (eqv (a, rest))).toReal * (g₁ (eqv (a, rest) i) * g₂ (eqv (a, rest) j)) =
        ((μ i a).toReal * g₁ a) *
          ((PMF.pi (fun k : {k // k ≠ i} ↦ μ k.1) rest).toReal * g₂ (rest j₀)) :=
    fun a rest ↦ by
      have h1 : eqv (a, rest) i = a := by simp [eqv]
      have h2 : eqv (a, rest) j = rest j₀ := by simp [eqv, j₀, hne]
      rw [h1, h2, piSplit_toReal_dep μ i a rest]; ring
  simp_rw [hs1, ← Finset.mul_sum, sum_pi_eval_mul_dep (fun k : {k // k ≠ i} ↦ μ k.1) j₀ g₂,
    ← Finset.sum_mul]
  rfl

private lemma expectCodebookEnsemble_coord_mul [Fintype Z] [Fintype U] {n M M₀ : ℕ}
    (P_U : Z → PMF U) (z : Fin n → Z) (k : Fin M₀) (m : Fin M) (g : (Fin n → U) → ℝ) :
    expectCodebookEnsemble (n := n) (M := M) (M₀ := M₀) P_U (fun cb ↦ g (cb z k m)) =
      ∑ u : Fin n → U, (localBlockInputPMF P_U z u).toReal * g u := by
  classical
  rw [expectCodebookEnsemble_def, codebookEnsemble_def,
    sum_pi_eval_mul_dep (fun z' ↦ biLocalCodebookEnsemble (M := M) (M₀ := M₀) P_U z') z
      (fun c ↦ g (c k m)),
    biLocalCodebookEnsemble_def,
    sum_pi_eval_mul_dep (fun _ : Fin M₀ ↦ localCodebookEnsemble (M := M) P_U z) k
      (fun c₀ ↦ g (c₀ m)),
    localCodebookEnsemble_def,
    sum_pi_eval_mul_dep (fun _ : Fin M ↦ localBlockInputPMF P_U z) m g]

private lemma expectCodebookEnsemble_coord_pair_mul [Fintype Z] [Fintype U] {n M M₀ : ℕ}
    (P_U : Z → PMF U) {i j : (Fin n → Z) × Fin M₀ × Fin M} (hne : j ≠ i)
    (g₁ g₂ : (Fin n → U) → ℝ) :
    expectCodebookEnsemble (n := n) (M := M) (M₀ := M₀) P_U
      (fun cb ↦ g₁ (cb i.1 i.2.1 i.2.2) * g₂ (cb j.1 j.2.1 j.2.2)) =
    (∑ u : Fin n → U, (localBlockInputPMF P_U i.1 u).toReal * g₁ u) *
      (∑ u : Fin n → U, (localBlockInputPMF P_U j.1 u).toReal * g₂ u) := by
  classical
  rcases i with ⟨z₁, k₁, m₁⟩
  rcases j with ⟨z₂, k₂, m₂⟩
  rw [expectCodebookEnsemble_def, codebookEnsemble_def]
  by_cases hz : z₂ = z₁
  · subst z₂
    rw [sum_pi_eval_mul_dep (fun z' ↦ biLocalCodebookEnsemble (M := M) (M₀ := M₀) P_U z') z₁
      (fun c ↦ g₁ (c k₁ m₁) * g₂ (c k₂ m₂)), biLocalCodebookEnsemble_def]
    by_cases hk : k₂ = k₁
    · subst k₂
      have hm : m₂ ≠ m₁ := fun h ↦ hne (by rw [h])
      rw [sum_pi_eval_mul_dep (fun _ : Fin M₀ ↦ localCodebookEnsemble (M := M) P_U z₁) k₁
        (fun c₀ ↦ g₁ (c₀ m₁) * g₂ (c₀ m₂)), localCodebookEnsemble_def,
        sum_pi_pair_mul_dep (fun _ : Fin M ↦ localBlockInputPMF P_U z₁) hm g₁ g₂]
    · rw [sum_pi_pair_mul_dep (fun _ : Fin M₀ ↦ localCodebookEnsemble (M := M) P_U z₁) hk
        (fun c₀ ↦ g₁ (c₀ m₁)) (fun c₀ ↦ g₂ (c₀ m₂)), localCodebookEnsemble_def,
        sum_pi_eval_mul_dep (fun _ : Fin M ↦ localBlockInputPMF P_U z₁) m₁ g₁,
        sum_pi_eval_mul_dep (fun _ : Fin M ↦ localBlockInputPMF P_U z₁) m₂ g₂]
  · rw [sum_pi_pair_mul_dep (fun z' ↦ biLocalCodebookEnsemble (M := M) (M₀ := M₀) P_U z') hz
      (fun c ↦ g₁ (c k₁ m₁)) (fun c ↦ g₂ (c k₂ m₂)),
      biLocalCodebookEnsemble_def, biLocalCodebookEnsemble_def,
      sum_pi_eval_mul_dep (fun _ : Fin M₀ ↦ localCodebookEnsemble (M := M) P_U z₁) k₁
        (fun c₀ ↦ g₁ (c₀ m₁)),
      sum_pi_eval_mul_dep (fun _ : Fin M₀ ↦ localCodebookEnsemble (M := M) P_U z₂) k₂
        (fun c₀ ↦ g₂ (c₀ m₂)),
      localCodebookEnsemble_def, localCodebookEnsemble_def,
      sum_pi_eval_mul_dep (fun _ : Fin M ↦ localBlockInputPMF P_U z₁) m₁ g₁,
      sum_pi_eval_mul_dep (fun _ : Fin M ↦ localBlockInputPMF P_U z₂) m₂ g₂]

private lemma sum_toReal_mul_abs_le_of_sq_le' {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hsq : ∑ a : α, (μ a).toReal * (f a) ^ 2 ≤ B ^ 2) :
    ∑ a : α, (μ a).toReal * |f a| ≤ B := by
  set S : ℝ := ∑ a : α, (μ a).toReal * |f a|
  have hS_nn : 0 ≤ S :=
    Finset.sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg (abs_nonneg (f a))
  have hvar_nn : 0 ≤ ∑ a : α, (μ a).toReal * (|f a| - S) ^ 2 :=
    Finset.sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hvar_eq : (∑ a : α, (μ a).toReal * (|f a| - S) ^ 2) =
      (∑ a : α, (μ a).toReal * (f a) ^ 2) - S ^ 2 := by
    have hpt : ∀ a : α, (μ a).toReal * (|f a| - S) ^ 2 =
        (μ a).toReal * (f a) ^ 2 - 2 * S * ((μ a).toReal * |f a|) +
          S ^ 2 * (μ a).toReal := fun a ↦ by
      calc (μ a).toReal * (|f a| - S) ^ 2
          = (μ a).toReal * |f a| ^ 2 - 2 * S * ((μ a).toReal * |f a|) +
              S ^ 2 * (μ a).toReal := by ring
        _ = (μ a).toReal * (f a) ^ 2 - 2 * S * ((μ a).toReal * |f a|) +
              S ^ 2 * (μ a).toReal := by rw [sq_abs]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      μ.sum_toReal_eq_one, mul_one]
    change (∑ a : α, (μ a).toReal * (f a) ^ 2) - 2 * S * S + S ^ 2 =
      (∑ a : α, (μ a).toReal * (f a) ^ 2) - S ^ 2
    ring
  nlinarith

private def auxBlockFunctional [Fintype X] [Fintype U] [Nonempty X] [Nonempty U]
    {n : ℕ} (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U) (W_Y : U × Z → PMF X)
    (F : (Fin n → X) × (Fin n → X) → ℝ) (z : Fin n → Z) (u : Fin n → U) : ℝ :=
  ∑ x : Fin n → X, ∑ y : Fin n → X,
    (localBlockChannel (backwardSourceChannel P_XZ W_U) z u x).toReal *
      (localBlockChannel (forwardOutputChannel W_Y) z u y).toReal * F (x, y)

private lemma auxBlockFunctional_nonneg [Fintype X] [Fintype U] [Nonempty X]
    [Nonempty U] {n : ℕ} (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U) (W_Y : U × Z → PMF X)
    {F : (Fin n → X) × (Fin n → X) → ℝ} (hF0 : ∀ xy, 0 ≤ F xy)
    (z : Fin n → Z) (u : Fin n → U) : 0 ≤ auxBlockFunctional P_XZ W_U W_Y F z u :=
  Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
    mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (hF0 (x, y))

private lemma auxBlockFunctional_le [Fintype X] [Fintype U] [Nonempty X] [Nonempty U]
    {n : ℕ} (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U) (W_Y : U × Z → PMF X)
    {F : (Fin n → X) × (Fin n → X) → ℝ} {B : ℝ} (hFB : ∀ xy, F xy ≤ B)
    (z : Fin n → Z) (u : Fin n → U) : auxBlockFunctional P_XZ W_U W_Y F z u ≤ B := by
  calc auxBlockFunctional P_XZ W_U W_Y F z u
      ≤ ∑ x : Fin n → X, ∑ y : Fin n → X,
          (localBlockChannel (backwardSourceChannel P_XZ W_U) z u x).toReal *
            (localBlockChannel (forwardOutputChannel W_Y) z u y).toReal * B :=
        Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
          mul_le_mul_of_nonneg_left (hFB (x, y))
            (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    _ = B := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum,
          (localBlockChannel (forwardOutputChannel W_Y) z u).sum_toReal_eq_one, mul_one,
          (localBlockChannel (backwardSourceChannel P_XZ W_U) z u).sum_toReal_eq_one, one_mul]

/-- **Codebook variance concentration of $\mathbb{E}_{\mathbf{Q}_{X^n Y^n}}[F]$**:
for any bounded functional $F : X^n \times X^n \to [0, B]$,
$\mathbb{E}_{\mathcal{C}^{(n)}}[|\mathbb{E}_{\mathbf{Q}_{X^n Y^n}}[F] -
  \mathbb{E}_{\bar{P}_{XY}^{\otimes n}}[F]|] \le B / \sqrt{M M_0}$. -/
theorem expect_abs_auxiliary_expect_sub_prod_le
    [Fintype X] [Fintype Z] [Fintype U] [Nonempty X] [Nonempty U]
    {n M M₀ : ℕ} [NeZero M] [NeZero M₀] (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U)
    (W_Y : U × Z → PMF X) (F : (Fin n → X) × (Fin n → X) → ℝ) {B : ℝ}
    (hF0 : ∀ xy, 0 ≤ F xy) (hFB : ∀ xy, F xy ≤ B) :
    expectCodebookEnsemble (n := n) (M := M) (M₀ := M₀) (condAuxPrior P_XZ W_U)
      (fun cb ↦
        |(∑ xy : (Fin n → X) × (Fin n → X),
            (auxiliarySourceOutputPMF P_XZ W_U W_Y cb xy).toReal * F xy) -
          (∑ xy : (Fin n → X) × (Fin n → X),
            (((PMF.pi fun _ : Fin n ↦
              singleLetterSourceOutputPMF P_XZ (auxInducedChannel W_U W_Y)).map
              (fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2))) xy).toReal * F xy)|) ≤
      B / Real.sqrt ((M * M₀ : ℕ) : ℝ) := by
  classical
  let xy₀ : (Fin n → X) × (Fin n → X) :=
    (fun _ ↦ Classical.arbitrary X, fun _ ↦ Classical.arbitrary X)
  have hB0 : 0 ≤ B := (hF0 xy₀).trans (hFB xy₀)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have hM₀_pos : (0 : ℝ) < M₀ := Nat.cast_pos.mpr (NeZero.pos M₀)
  let PZ : PMF (Fin n → Z) := PMF.pi fun _ : Fin n ↦ P_XZ.map Prod.snd
  let PU : (Fin n → Z) → PMF (Fin n → U) := localBlockInputPMF (condAuxPrior P_XZ W_U)
  let Φ : (Fin n → Z) → (Fin n → U) → ℝ := auxBlockFunctional P_XZ W_U W_Y F
  let μ : (Fin n → Z) → ℝ := fun z ↦ ∑ u : Fin n → U, (PU z u).toReal * Φ z u
  let g : (Fin n → Z) → (Fin n → U) → ℝ := fun z u ↦ Φ z u - μ z
  have hg_mean : ∀ z, ∑ u : Fin n → U, (PU z u).toReal * g z u = 0 := fun z ↦ by
    dsimp [g, μ]
    simp [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (PU z).sum_toReal_eq_one]
  have haux_eq : ∀ cb : CondCodebook Z U n M M₀,
      (∑ xy : (Fin n → X) × (Fin n → X),
        (auxiliarySourceOutputPMF P_XZ W_U W_Y cb xy).toReal * F xy) =
      ∑ z : Fin n → Z, (PZ z).toReal *
        ((M₀ : ℝ)⁻¹ * (M : ℝ)⁻¹ * ∑ k : Fin M₀, ∑ m : Fin M, Φ z (cb z k m)) := fun cb ↦ by
    rw [Fintype.sum_prod_type]
    simp_rw [toReal_auxiliarySourceOutputPMF_apply]
    have hpt : ∀ (x y : Fin n → X),
        (∑ z : Fin n → Z, (PZ z).toReal *
          ((M₀ : ℝ)⁻¹ * (M : ℝ)⁻¹ * ∑ k : Fin M₀, ∑ m : Fin M,
            (localBlockChannel (backwardSourceChannel P_XZ W_U) z (cb z k m) x).toReal *
              (localBlockChannel (forwardOutputChannel W_Y) z (cb z k m) y).toReal)) * F (x, y) =
        ∑ z : Fin n → Z, (PZ z).toReal * ((M₀ : ℝ)⁻¹ * (M : ℝ)⁻¹ *
          ∑ k : Fin M₀, ∑ m : Fin M,
            (localBlockChannel (backwardSourceChannel P_XZ W_U) z (cb z k m) x).toReal *
              (localBlockChannel (forwardOutputChannel W_Y) z (cb z k m) y).toReal *
              F (x, y)) := fun x y ↦ by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [mul_assoc, mul_assoc, Finset.sum_mul]
      congr 2
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_mul _ _ _
    refine Eq.trans (b := ∑ x : Fin n → X, ∑ y : Fin n → X, ∑ z : Fin n → Z,
        (PZ z).toReal * ((M₀ : ℝ)⁻¹ * (M : ℝ)⁻¹ * ∑ k : Fin M₀, ∑ m : Fin M,
          (localBlockChannel (backwardSourceChannel P_XZ W_U) z (cb z k m) x).toReal *
            (localBlockChannel (forwardOutputChannel W_Y) z (cb z k m) y).toReal * F (x, y)))
      (Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ hpt x y) ?_
    conv_lhs => arg 2; ext x; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.sum_comm]
    have hinner :
        (∑ y : Fin n → X, ∑ x : Fin n → X,
          (PZ z).toReal * ((M₀ : ℝ)⁻¹ * (M : ℝ)⁻¹ *
            ∑ k : Fin M₀, ∑ m : Fin M,
              (localBlockChannel (backwardSourceChannel P_XZ W_U) z (cb z k m) x).toReal *
                (localBlockChannel (forwardOutputChannel W_Y) z (cb z k m) y).toReal *
                F (x, y))) =
        (PZ z).toReal * ((M₀ : ℝ)⁻¹ * (M : ℝ)⁻¹ *
          ∑ k : Fin M₀, ∑ m : Fin M, Φ z (cb z k m)) := by
      simp_rw [← Finset.mul_sum]; congr 2
      conv_lhs => arg 2; ext y; rw [Finset.sum_comm]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      conv_lhs => arg 2; ext y; rw [Finset.sum_comm]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp [Φ, auxBlockFunctional]; rw [Finset.sum_comm]
    exact hinner
  have hprod_eq :
      (∑ xy : (Fin n → X) × (Fin n → X),
        (((PMF.pi fun _ : Fin n ↦
          singleLetterSourceOutputPMF P_XZ (auxInducedChannel W_U W_Y)).map
          (fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2))) xy).toReal * F xy) =
      ∑ z : Fin n → Z, (PZ z).toReal * μ z := by
    rw [← codebookEnsemble_bind_auxiliarySourceOutputPMF (n := n) (M := M) (M₀ := M₀) P_XZ W_U W_Y]
    have hbind : ∀ xy : (Fin n → X) × (Fin n → X),
        (((codebookEnsemble (n := n) (M := M) (M₀ := M₀) (condAuxPrior P_XZ W_U)).bind
          (fun cb ↦ auxiliarySourceOutputPMF P_XZ W_U W_Y cb)) xy).toReal =
        expectCodebookEnsemble (n := n) (M := M) (M₀ := M₀) (condAuxPrior P_XZ W_U)
          (fun cb ↦ (auxiliarySourceOutputPMF P_XZ W_U W_Y cb xy).toReal) := fun xy ↦ by
      rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun cb _ ↦
        ENNReal.mul_ne_top ((codebookEnsemble (n := n) _).apply_ne_top cb)
          ((auxiliarySourceOutputPMF _ _ _ _).apply_ne_top _), expectCodebookEnsemble_def]
      exact Finset.sum_congr rfl fun cb _ ↦ ENNReal.toReal_mul
    simp_rw [hbind, expectCodebookEnsemble_def, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hcb_row : ∀ cb : CondCodebook Z U n M M₀,
        (∑ xy : (Fin n → X) × (Fin n → X),
          (codebookEnsemble (n := n) (M := M) (M₀ := M₀) (condAuxPrior P_XZ W_U) cb).toReal *
            (auxiliarySourceOutputPMF P_XZ W_U W_Y cb xy).toReal * F xy) =
        (codebookEnsemble (n := n) (M := M) (M₀ := M₀) (condAuxPrior P_XZ W_U) cb).toReal *
          ∑ z : Fin n → Z, (PZ z).toReal *
            ((M₀ : ℝ)⁻¹ * (M : ℝ)⁻¹ * ∑ k : Fin M₀, ∑ m : Fin M, Φ z (cb z k m)) := fun cb ↦ by
      rw [← haux_eq cb, Finset.mul_sum]
      exact Finset.sum_congr rfl fun xy _ ↦ by ring
    simp_rw [hcb_row]
    have hswap1 : (∑ cb : CondCodebook Z U n M M₀,
        (codebookEnsemble (n := n) (M := M) (M₀ := M₀) (condAuxPrior P_XZ W_U) cb).toReal *
          ∑ z : Fin n → Z, (PZ z).toReal *
            ((M₀ : ℝ)⁻¹ * (M : ℝ)⁻¹ * ∑ k : Fin M₀, ∑ m : Fin M, Φ z (cb z k m))) =
        ∑ z : Fin n → Z, (PZ z).toReal * ((M₀ : ℝ)⁻¹ * (M : ℝ)⁻¹ *
          ∑ k : Fin M₀, ∑ m : Fin M,
            expectCodebookEnsemble (n := n) (M := M) (M₀ := M₀) (condAuxPrior P_XZ W_U)
              (fun cb ↦ Φ z (cb z k m))) := by
      calc _
          = ∑ cb : CondCodebook Z U n M M₀, ∑ z : Fin n → Z,
              (codebookEnsemble (n := n) (M := M) (M₀ := M₀) (condAuxPrior P_XZ W_U) cb).toReal *
                ((PZ z).toReal *
                  ((M₀ : ℝ)⁻¹ * (M : ℝ)⁻¹ * ∑ k : Fin M₀, ∑ m : Fin M, Φ z (cb z k m))) :=
            Finset.sum_congr rfl fun cb _ ↦ Finset.mul_sum _ _ _
        _ = ∑ z : Fin n → Z, ∑ cb : CondCodebook Z U n M M₀,
              (codebookEnsemble (n := n) (M := M) (M₀ := M₀) (condAuxPrior P_XZ W_U) cb).toReal *
                ((PZ z).toReal *
                  ((M₀ : ℝ)⁻¹ * (M : ℝ)⁻¹ * ∑ k : Fin M₀, ∑ m : Fin M, Φ z (cb z k m))) :=
            Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun z _ ↦ by
            have hcb_in : ∀ cb : CondCodebook Z U n M M₀,
                (codebookEnsemble (n := n) (M := M) (M₀ := M₀) (condAuxPrior P_XZ W_U) cb).toReal *
                  ((PZ z).toReal *
                    ((M₀ : ℝ)⁻¹ * (M : ℝ)⁻¹ * ∑ k : Fin M₀, ∑ m : Fin M, Φ z (cb z k m))) =
                ∑ k : Fin M₀, ∑ m : Fin M,
                  (PZ z).toReal * ((M₀ : ℝ)⁻¹ * (M : ℝ)⁻¹ *
                    ((codebookEnsemble (n := n) (M := M) (M₀ := M₀)
                      (condAuxPrior P_XZ W_U) cb).toReal * Φ z (cb z k m))) := fun cb ↦ by
              rw [← mul_assoc, ← mul_assoc, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun m _ ↦ by ring
            refine (Finset.sum_congr rfl fun cb _ ↦ hcb_in cb).trans ?_
            rw [Finset.sum_comm]
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [expectCodebookEnsemble_def, Finset.mul_sum, Finset.mul_sum]
    rw [hswap1]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have hkm : ∀ (k : Fin M₀) (m : Fin M),
        expectCodebookEnsemble (n := n) (M := M) (M₀ := M₀) (condAuxPrior P_XZ W_U)
          (fun cb ↦ Φ z (cb z k m)) = μ z := fun k m ↦
      expectCodebookEnsemble_coord_mul (condAuxPrior P_XZ W_U) z k m (Φ z)
    simp_rw [hkm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hM_pos.ne', hM₀_pos.ne']
  have hdiff : ∀ cb : CondCodebook Z U n M M₀,
      (∑ xy : (Fin n → X) × (Fin n → X),
        (auxiliarySourceOutputPMF P_XZ W_U W_Y cb xy).toReal * F xy) -
      (∑ xy : (Fin n → X) × (Fin n → X),
        (((PMF.pi fun _ : Fin n ↦
          singleLetterSourceOutputPMF P_XZ (auxInducedChannel W_U W_Y)).map
          (fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2))) xy).toReal * F xy) =
      ∑ idx : (Fin n → Z) × Fin M₀ × Fin M,
        ((PZ idx.1).toReal * (M₀ : ℝ)⁻¹ * (M : ℝ)⁻¹) * g idx.1 (cb idx.1 idx.2.1 idx.2.2) :=
    fun cb ↦ by
      rw [haux_eq cb, hprod_eq, Fintype.sum_prod_type]
      have hterm : ∀ z : Fin n → Z,
          (PZ z).toReal * ((M₀ : ℝ)⁻¹ * (M : ℝ)⁻¹ * ∑ k : Fin M₀, ∑ m : Fin M, Φ z (cb z k m)) -
            (PZ z).toReal * μ z =
          ∑ km : Fin M₀ × Fin M,
            ((PZ z).toReal * (M₀ : ℝ)⁻¹ * (M : ℝ)⁻¹) * g z (cb z km.1 km.2) := fun z ↦ by
        rw [Fintype.sum_prod_type]
        have hsum_g : (∑ k : Fin M₀, ∑ m : Fin M, g z (cb z k m)) =
            (∑ k : Fin M₀, ∑ m : Fin M, Φ z (cb z k m)) - (M₀ : ℝ) * ((M : ℝ) * μ z) := by
          dsimp [g]
          simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
        simp_rw [← Finset.mul_sum]; rw [hsum_g]; field_simp [hM_pos.ne', hM₀_pos.ne']
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun z _ ↦ hterm z
  have hsq_le :
      expectCodebookEnsemble (n := n) (M := M) (M₀ := M₀) (condAuxPrior P_XZ W_U)
        (fun cb ↦
          ((∑ xy : (Fin n → X) × (Fin n → X),
              (auxiliarySourceOutputPMF P_XZ W_U W_Y cb xy).toReal * F xy) -
            (∑ xy : (Fin n → X) × (Fin n → X),
              (((PMF.pi fun _ : Fin n ↦
                singleLetterSourceOutputPMF P_XZ (auxInducedChannel W_U W_Y)).map
                (fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2))) xy).toReal * F xy)) ^ 2) ≤
        (B / Real.sqrt ((M * M₀ : ℕ) : ℝ)) ^ 2 := by
    rw [expectCodebookEnsemble_def]
    refine (Finset.sum_congr rfl fun cb _ ↦ by rw [hdiff cb, sq, Finset.sum_mul_sum]).trans_le ?_
    have hswap2 : (∑ cb : CondCodebook Z U n M M₀,
        (codebookEnsemble (n := n) (M := M) (M₀ := M₀) (condAuxPrior P_XZ W_U) cb).toReal *
          ∑ i : (Fin n → Z) × Fin M₀ × Fin M, ∑ j : (Fin n → Z) × Fin M₀ × Fin M,
            ((PZ i.1).toReal * (M₀ : ℝ)⁻¹ * (M : ℝ)⁻¹ * g i.1 (cb i.1 i.2.1 i.2.2)) *
              ((PZ j.1).toReal * (M₀ : ℝ)⁻¹ * (M : ℝ)⁻¹ * g j.1 (cb j.1 j.2.1 j.2.2))) =
        ∑ i : (Fin n → Z) × Fin M₀ × Fin M, ∑ j : (Fin n → Z) × Fin M₀ × Fin M,
          (((PZ i.1).toReal * (M₀ : ℝ)⁻¹ * (M : ℝ)⁻¹) *
            ((PZ j.1).toReal * (M₀ : ℝ)⁻¹ * (M : ℝ)⁻¹)) *
            expectCodebookEnsemble (n := n) (M := M) (M₀ := M₀) (condAuxPrior P_XZ W_U)
              (fun cb ↦ g i.1 (cb i.1 i.2.1 i.2.2) * g j.1 (cb j.1 j.2.1 j.2.2)) := by
      calc _
          = ∑ cb : CondCodebook Z U n M M₀, ∑ i : (Fin n → Z) × Fin M₀ × Fin M,
              (codebookEnsemble (n := n) (M := M) (M₀ := M₀) (condAuxPrior P_XZ W_U) cb).toReal *
                ∑ j : (Fin n → Z) × Fin M₀ × Fin M,
                  ((PZ i.1).toReal * (M₀ : ℝ)⁻¹ * (M : ℝ)⁻¹ * g i.1 (cb i.1 i.2.1 i.2.2)) *
                    ((PZ j.1).toReal * (M₀ : ℝ)⁻¹ * (M : ℝ)⁻¹ * g j.1 (cb j.1 j.2.1 j.2.2)) :=
            Finset.sum_congr rfl fun cb _ ↦ Finset.mul_sum _ _ _
        _ = ∑ i : (Fin n → Z) × Fin M₀ × Fin M, ∑ cb : CondCodebook Z U n M M₀,
              (codebookEnsemble (n := n) (M := M) (M₀ := M₀) (condAuxPrior P_XZ W_U) cb).toReal *
                ∑ j : (Fin n → Z) × Fin M₀ × Fin M,
                  ((PZ i.1).toReal * (M₀ : ℝ)⁻¹ * (M : ℝ)⁻¹ * g i.1 (cb i.1 i.2.1 i.2.2)) *
                    ((PZ j.1).toReal * (M₀ : ℝ)⁻¹ * (M : ℝ)⁻¹ * g j.1 (cb j.1 j.2.1 j.2.2)) :=
            Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun i _ ↦ by
            refine (Finset.sum_congr rfl fun cb _ ↦ Finset.mul_sum _ _ _).trans ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [expectCodebookEnsemble_def, Finset.mul_sum]
            exact Finset.sum_congr rfl fun cb _ ↦ by ring
    rw [hswap2]
    have hdiag : ∀ i : (Fin n → Z) × Fin M₀ × Fin M,
        (∑ j : (Fin n → Z) × Fin M₀ × Fin M,
          (((PZ i.1).toReal * (M₀ : ℝ)⁻¹ * (M : ℝ)⁻¹) *
            ((PZ j.1).toReal * (M₀ : ℝ)⁻¹ * (M : ℝ)⁻¹)) *
            expectCodebookEnsemble (n := n) (M := M) (M₀ := M₀) (condAuxPrior P_XZ W_U)
              (fun cb ↦ g i.1 (cb i.1 i.2.1 i.2.2) * g j.1 (cb j.1 j.2.1 j.2.2))) =
        ((PZ i.1).toReal * (M₀ : ℝ)⁻¹ * (M : ℝ)⁻¹) ^ 2 *
          ∑ u : Fin n → U, (PU i.1 u).toReal * (g i.1 u) ^ 2 := fun i ↦ by
      have hpair : ∀ j : (Fin n → Z) × Fin M₀ × Fin M,
          (((PZ i.1).toReal * (M₀ : ℝ)⁻¹ * (M : ℝ)⁻¹) *
            ((PZ j.1).toReal * (M₀ : ℝ)⁻¹ * (M : ℝ)⁻¹)) *
            expectCodebookEnsemble (n := n) (M := M) (M₀ := M₀) (condAuxPrior P_XZ W_U)
              (fun cb ↦ g i.1 (cb i.1 i.2.1 i.2.2) * g j.1 (cb j.1 j.2.1 j.2.2)) =
          if j = i then
            ((PZ i.1).toReal * (M₀ : ℝ)⁻¹ * (M : ℝ)⁻¹) ^ 2 *
              ∑ u : Fin n → U, (PU i.1 u).toReal * (g i.1 u) ^ 2
          else 0 := fun j ↦ by
        by_cases hji : j = i
        · subst j; simp only [↓reduceIte, ← sq]
          congr 1
          exact expectCodebookEnsemble_coord_mul (condAuxPrior P_XZ W_U) i.1 i.2.1 i.2.2
            (fun u ↦ (g i.1 u) ^ 2)
        · simp only [hji, ↓reduceIte]
          rw [expectCodebookEnsemble_coord_pair_mul (condAuxPrior P_XZ W_U) hji, hg_mean i.1,
            zero_mul, mul_zero]
      simp_rw [hpair]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [hdiag, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    have hvar_le : ∀ z : Fin n → Z,
        (∑ u : Fin n → U, (PU z u).toReal * (g z u) ^ 2) ≤ B ^ 2 := fun z ↦ by
      have hvar_eq : (∑ u : Fin n → U, (PU z u).toReal * (g z u) ^ 2) =
          (∑ u : Fin n → U, (PU z u).toReal * (Φ z u) ^ 2) - (μ z) ^ 2 := by
        have hpt : ∀ u : Fin n → U, (PU z u).toReal * (g z u) ^ 2 =
            (PU z u).toReal * (Φ z u) ^ 2 - 2 * μ z * ((PU z u).toReal * Φ z u) +
              (μ z) ^ 2 * (PU z u).toReal := fun u ↦ by dsimp [g]; ring
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          (PU z).sum_toReal_eq_one, mul_one]
        change (∑ u : Fin n → U, (PU z u).toReal * (Φ z u) ^ 2) - 2 * μ z * μ z + (μ z) ^ 2 =
          (∑ u : Fin n → U, (PU z u).toReal * (Φ z u) ^ 2) - (μ z) ^ 2
        ring
      have hΦ_sq : ∀ u : Fin n → U, (Φ z u) ^ 2 ≤ B ^ 2 := fun u ↦
        pow_le_pow_left₀ (auxBlockFunctional_nonneg P_XZ W_U W_Y hF0 z u)
          (auxBlockFunctional_le P_XZ W_U W_Y hFB z u) 2
      have hsum_sq : (∑ u : Fin n → U, (PU z u).toReal * (Φ z u) ^ 2) ≤ B ^ 2 := by
        calc ∑ u : Fin n → U, (PU z u).toReal * (Φ z u) ^ 2
            ≤ ∑ u : Fin n → U, (PU z u).toReal * B ^ 2 :=
              Finset.sum_le_sum fun u _ ↦
                mul_le_mul_of_nonneg_left (hΦ_sq u) ENNReal.toReal_nonneg
          _ = B ^ 2 := by rw [← Finset.sum_mul, (PU z).sum_toReal_eq_one, one_mul]
      linarith [sq_nonneg (μ z)]
    have hpz_sq : ∑ z : Fin n → Z, (PZ z).toReal ^ 2 ≤ 1 := by
      calc ∑ z : Fin n → Z, (PZ z).toReal ^ 2
          ≤ ∑ z : Fin n → Z, (PZ z).toReal * 1 :=
            Finset.sum_le_sum fun z _ ↦ by
              rw [sq]
              exact mul_le_mul_of_nonneg_left
                (ENNReal.toReal_mono ENNReal.one_ne_top (PZ.coe_le_one z)) ENNReal.toReal_nonneg
        _ = 1 := by simp [PZ.sum_toReal_eq_one]
    have hcoeff : ∀ z : Fin n → Z,
        (M₀ : ℝ) * ((M : ℝ) *
          (((PZ z).toReal * (M₀ : ℝ)⁻¹ * (M : ℝ)⁻¹) ^ 2 *
            ∑ u : Fin n → U, (PU z u).toReal * (g z u) ^ 2)) ≤
        ((M * M₀ : ℕ) : ℝ)⁻¹ * B ^ 2 * (PZ z).toReal ^ 2 := fun z ↦ by
      have heq : (M₀ : ℝ) * ((M : ℝ) *
          (((PZ z).toReal * (M₀ : ℝ)⁻¹ * (M : ℝ)⁻¹) ^ 2 *
            ∑ u : Fin n → U, (PU z u).toReal * (g z u) ^ 2)) =
          ((M * M₀ : ℕ) : ℝ)⁻¹ *
            (∑ u : Fin n → U, (PU z u).toReal * (g z u) ^ 2) * (PZ z).toReal ^ 2 := by
        rw [Nat.cast_mul]; field_simp [hM_pos.ne', hM₀_pos.ne']
      rw [heq]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hvar_le z) (inv_nonneg.mpr (Nat.cast_nonneg _)))
        (sq_nonneg _)
    calc ∑ z : Fin n → Z, (M₀ : ℝ) * ((M : ℝ) *
          (((PZ z).toReal * (M₀ : ℝ)⁻¹ * (M : ℝ)⁻¹) ^ 2 *
            ∑ u : Fin n → U, (PU z u).toReal * (g z u) ^ 2))
        ≤ ∑ z : Fin n → Z, ((M * M₀ : ℕ) : ℝ)⁻¹ * B ^ 2 * (PZ z).toReal ^ 2 :=
          Finset.sum_le_sum fun z _ ↦ hcoeff z
      _ = ((M * M₀ : ℕ) : ℝ)⁻¹ * B ^ 2 * ∑ z : Fin n → Z, (PZ z).toReal ^ 2 := by
          rw [← Finset.mul_sum]
      _ ≤ ((M * M₀ : ℕ) : ℝ)⁻¹ * B ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hpz_sq
            (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sq_nonneg B))
      _ = (B / Real.sqrt ((M * M₀ : ℕ) : ℝ)) ^ 2 := by
          rw [mul_one, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
  rw [expectCodebookEnsemble_def] at hsq_le ⊢
  exact sum_toReal_mul_abs_le_of_sq_le'
    (codebookEnsemble (n := n) (M := M) (M₀ := M₀) (condAuxPrior P_XZ W_U))
    _ (div_nonneg hB0 (Real.sqrt_nonneg _)) hsq_le

end VarianceConcentration

/-! ### Expected distortion, empirical perception, and Theorem 2.1 -/

section AchievabilityTheorem1
variable {X Z U : Type*}

private lemma sum_pi_eval_mul_const' {n : ℕ} {α : Type*} [Fintype α] (P : PMF α) (i : Fin n)
    (g : α → ℝ) :
    (∑ w : Fin n → α, (PMF.pi (fun _ : Fin n ↦ P) w).toReal * g (w i)) =
      ∑ a : α, (P a).toReal * g a :=
  sum_pi_eval_mul_dep (fun _ : Fin n ↦ P) i g

/-- Expected block distortion of the target product source-output law equals the single-letter
distortion. -/
theorem prod_target_expected_distortion [Fintype X] [Fintype Z]
    {n : ℕ} [NeZero n] (P_XZ : PMF (X × Z)) (D : X → X → ℝ)
    (W_U : X × Z → PMF U) (W_Y : U × Z → PMF X) :
    (∑ xy : (Fin n → X) × (Fin n → X),
      (((PMF.pi fun _ : Fin n ↦
        singleLetterSourceOutputPMF P_XZ (auxInducedChannel W_U W_Y)).map
        (fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2))) xy).toReal *
        blockDistortion D xy.1 xy.2) =
    singleLetterDistortion P_XZ D (auxInducedChannel W_U W_Y) := by
  classical
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  let P_XY := singleLetterSourceOutputPMF P_XZ (auxInducedChannel W_U W_Y)
  let e : (Fin n → X × X) ≃ ((Fin n → X) × (Fin n → X)) :=
    { toFun := fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2)
      invFun := fun xy i ↦ (xy.1 i, xy.2 i)
      left_inv := fun _ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [← e.sum_comp]
  have hpt : ∀ w : Fin n → X × X,
      (((PMF.pi fun _ : Fin n ↦ P_XY).map
        (fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2))) (e w)).toReal *
          blockDistortion D (e w).1 (e w).2 =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (PMF.pi (fun _ : Fin n ↦ P_XY) w).toReal * D (w i).1 (w i).2 :=
    fun w ↦ by
      have hmap : ((PMF.pi fun _ : Fin n ↦ P_XY).map
          (fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2))) (e w) =
          PMF.pi (fun _ : Fin n ↦ P_XY) w := by
        change (PMF.pi fun _ : Fin n ↦ P_XY).map e (e w) = _
        rw [PMF.map_apply, tsum_eq_single w]
        · simp
        · intro w' hw'; simp [e.injective.ne hw'.symm]
      rw [hmap, blockDistortion_def, ← mul_left_comm, Finset.mul_sum]
      rfl
  refine Eq.trans (Finset.sum_congr rfl fun w _ ↦ hpt w) ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [sum_pi_eval_mul_const' P_XY _ (fun ab : X × X ↦ D ab.1 ab.2),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hn]
  rw [singleLetterDistortion_def, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  symm; rw [Finset.sum_comm]; symm
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  dsimp only [P_XY]
  rw [singleLetterSourceOutputPMF_def, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type,
    Fintype.sum_prod_type, Finset.sum_eq_single x]
  · refine Eq.trans (congrArg (fun t : ℝ≥0∞ ↦ t.toReal * D x y)
      (Finset.sum_congr (g := fun z : Z ↦
          channelJointPMF P_XZ (auxInducedChannel W_U W_Y) ((x, z), y)) rfl fun z _ ↦ by
        rw [Finset.sum_eq_single y]
        · simp
        · intro y' _ hy'; simp [hy'.symm]
        · intro hy; exact False.elim (hy (Finset.mem_univ _)))) ?_
    rw [ENNReal.toReal_sum fun z _ ↦ (channelJointPMF _ _).apply_ne_top _, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp [channelJointPMF_apply, ENNReal.toReal_mul]
  · intro x' _ hx'
    simp [hx'.symm]
  · intro hx; exact False.elim (hx (Finset.mem_univ x))

/-- **Codebook-averaged expected distortion bound (Section IV, lines 515–529)**:
for any bounded distortion measure `IsBoundedDistortion D dMax`, the ensemble average of
`codeExpectedDistortion P_XZ D (likelihoodCode P_XZ W_U W_Y cb)` is bounded by
`singleLetterDistortion P_XZ D (auxInducedChannel W_U W_Y) + dMax / √(M M₀) +
  dMax * 𝔼[d_TV(𝐏_{X^n Y^n}, 𝐐_{X^n Y^n})]`. -/
theorem expect_codeExpectedDistortion_likelihoodCode_le
    [Fintype X] [Fintype Z] [Fintype U] [Nonempty X] [Nonempty U]
    {n M M₀ : ℕ} [NeZero n] [NeZero M] [NeZero M₀]
    (P_XZ : PMF (X × Z)) {D : X → X → ℝ} {dMax : ℝ} (hD : IsBoundedDistortion D dMax)
    (W_U : X × Z → PMF U) (W_Y : U × Z → PMF X) :
    expectCodebookEnsemble (n := n) (M := M) (M₀ := M₀) (condAuxPrior P_XZ W_U)
      (fun cb ↦ codeExpectedDistortion P_XZ D (likelihoodCode P_XZ W_U W_Y cb)) ≤
      singleLetterDistortion P_XZ D (auxInducedChannel W_U W_Y) +
        dMax / Real.sqrt ((M * M₀ : ℕ) : ℝ) +
        dMax * expectCodebookEnsemble (n := n) (M := M) (M₀ := M₀) (condAuxPrior P_XZ W_U)
          (fun cb ↦ pmfTVDist (codeSourceOutputPMF P_XZ (likelihoodCode P_XZ W_U W_Y cb))
            (auxiliarySourceOutputPMF P_XZ W_U W_Y cb)) := by
  have hdMax0 : 0 ≤ dMax :=
    (hD.nonneg (Classical.arbitrary X) (Classical.arbitrary X)).trans (hD.le _ _)
  let P_prod :=
    (PMF.pi fun _ : Fin n ↦
      singleLetterSourceOutputPMF P_XZ (auxInducedChannel W_U W_Y)).map
      (fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2))
  have hcb : ∀ cb : CondCodebook Z U n M M₀,
      codeExpectedDistortion P_XZ D (likelihoodCode P_XZ W_U W_Y cb) ≤
        singleLetterDistortion P_XZ D (auxInducedChannel W_U W_Y) +
        |(∑ xy : (Fin n → X) × (Fin n → X),
            (auxiliarySourceOutputPMF P_XZ W_U W_Y cb xy).toReal * blockDistortion D xy.1 xy.2) -
          (∑ xy : (Fin n → X) × (Fin n → X),
            (P_prod xy).toReal * blockDistortion D xy.1 xy.2)| +
        dMax * pmfTVDist (codeSourceOutputPMF P_XZ (likelihoodCode P_XZ W_U W_Y cb))
          (auxiliarySourceOutputPMF P_XZ W_U W_Y cb) := fun cb ↦ by
    have hy := abs_expect_sub_le_mul_pmfTVDist
      (codeSourceOutputPMF P_XZ (likelihoodCode P_XZ W_U W_Y cb))
      (auxiliarySourceOutputPMF P_XZ W_U W_Y cb)
      (fun xy ↦ blockDistortion D xy.1 xy.2)
      (fun xy ↦ blockDistortion_nonneg hD.nonneg xy.1 xy.2)
      (fun xy ↦ blockDistortion_le_of_le hD.le xy.1 xy.2)
    have h1 : codeExpectedDistortion P_XZ D (likelihoodCode P_XZ W_U W_Y cb) -
        (∑ xy, (auxiliarySourceOutputPMF P_XZ W_U W_Y cb xy).toReal *
          blockDistortion D xy.1 xy.2) ≤
        dMax * pmfTVDist (codeSourceOutputPMF P_XZ (likelihoodCode P_XZ W_U W_Y cb))
          (auxiliarySourceOutputPMF P_XZ W_U W_Y cb) := by
      rw [codeExpectedDistortion_def]
      exact (le_abs_self _).trans hy
    have h2 : (∑ xy, (auxiliarySourceOutputPMF P_XZ W_U W_Y cb xy).toReal *
        blockDistortion D xy.1 xy.2) -
        (∑ xy, (P_prod xy).toReal * blockDistortion D xy.1 xy.2) ≤
        |(∑ xy, (auxiliarySourceOutputPMF P_XZ W_U W_Y cb xy).toReal *
          blockDistortion D xy.1 xy.2) -
          (∑ xy, (P_prod xy).toReal * blockDistortion D xy.1 xy.2)| :=
      le_abs_self _
    have h3 := prod_target_expected_distortion (n := n) P_XZ D W_U W_Y
    change ∑ xy, (P_prod xy).toReal * blockDistortion D xy.1 xy.2 = _ at h3
    linarith
  calc expectCodebookEnsemble (n := n) (M := M) (M₀ := M₀) (condAuxPrior P_XZ W_U)
        (fun cb ↦ codeExpectedDistortion P_XZ D (likelihoodCode P_XZ W_U W_Y cb))
      ≤ expectCodebookEnsemble (n := n) (M := M) (M₀ := M₀) (condAuxPrior P_XZ W_U)
          (fun cb ↦ singleLetterDistortion P_XZ D (auxInducedChannel W_U W_Y) +
            |(∑ xy, (auxiliarySourceOutputPMF P_XZ W_U W_Y cb xy).toReal *
              blockDistortion D xy.1 xy.2) -
              (∑ xy, (P_prod xy).toReal * blockDistortion D xy.1 xy.2)| +
            dMax * pmfTVDist (codeSourceOutputPMF P_XZ (likelihoodCode P_XZ W_U W_Y cb))
              (auxiliarySourceOutputPMF P_XZ W_U W_Y cb)) :=
        expectCodebookEnsemble_mono _ hcb
    _ = singleLetterDistortion P_XZ D (auxInducedChannel W_U W_Y) +
          expectCodebookEnsemble (n := n) (M := M) (M₀ := M₀) (condAuxPrior P_XZ W_U)
            (fun cb ↦ |(∑ xy, (auxiliarySourceOutputPMF P_XZ W_U W_Y cb xy).toReal *
              blockDistortion D xy.1 xy.2) -
              (∑ xy, (P_prod xy).toReal * blockDistortion D xy.1 xy.2)|) +
          dMax * expectCodebookEnsemble (n := n) (M := M) (M₀ := M₀) (condAuxPrior P_XZ W_U)
            (fun cb ↦ pmfTVDist (codeSourceOutputPMF P_XZ (likelihoodCode P_XZ W_U W_Y cb))
              (auxiliarySourceOutputPMF P_XZ W_U W_Y cb)) := by
        classical
        simp only [expectCodebookEnsemble_def, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
          (codebookEnsemble (n := n) _).sum_toReal_eq_one, one_mul, ← mul_left_comm dMax,
          ← Finset.mul_sum]
    _ ≤ singleLetterDistortion P_XZ D (auxInducedChannel W_U W_Y) +
          dMax / Real.sqrt ((M * M₀ : ℕ) : ℝ) +
          dMax * expectCodebookEnsemble (n := n) (M := M) (M₀ := M₀) (condAuxPrior P_XZ W_U)
            (fun cb ↦ pmfTVDist (codeSourceOutputPMF P_XZ (likelihoodCode P_XZ W_U W_Y cb))
              (auxiliarySourceOutputPMF P_XZ W_U W_Y cb)) := by
        have hvar := expect_abs_auxiliary_expect_sub_prod_le (n := n) (M := M) (M₀ := M₀)
          P_XZ W_U W_Y (fun xy ↦ blockDistortion D xy.1 xy.2)
          (fun xy ↦ blockDistortion_nonneg hD.nonneg xy.1 xy.2)
          (fun xy ↦ blockDistortion_le_of_le hD.le xy.1 xy.2)
        linarith

private lemma prod_target_expected_empiricalPerception [Fintype X] [Finite Z] [Finite U]
    {n : ℕ} [NeZero n] (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U) (W_Y : U × Z → PMF X) :
    (∑ xy : (Fin n → X) × (Fin n → X),
      (((PMF.pi fun _ : Fin n ↦
        singleLetterSourceOutputPMF P_XZ (auxInducedChannel W_U W_Y)).map
        (fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2))) xy).toReal *
        pmfTVDist (empiricalPMF xy.1) (empiricalPMF xy.2)) ≤
    pmfTVDist (P_XZ.map Prod.fst) (singleLetterOutputPMF P_XZ (auxInducedChannel W_U W_Y)) +
      (Fintype.card X : ℝ) / Real.sqrt (n : ℝ) := by
  classical
  let _ : Fintype Z := Fintype.ofFinite Z
  let _ : Fintype U := Fintype.ofFinite U
  let P_XY := singleLetterSourceOutputPMF P_XZ (auxInducedChannel W_U W_Y)
  let P_prod := (PMF.pi fun _ : Fin n ↦ P_XY).map (fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2))
  let PX := P_XZ.map Prod.fst
  let PY := singleLetterOutputPMF P_XZ (auxInducedChannel W_U W_Y)
  have hfst : P_prod.map Prod.fst = PMF.pi fun _ : Fin n ↦ PX := by
    ext x
    rw [PMF.map_fst_apply_fintype, PMF.pi_apply]
    simp_rw [P_prod, PMF.map_apply, tsum_fintype]
    rw [Finset.sum_comm]
    refine Eq.trans (Finset.sum_congr (g := fun w : Fin n → X × X ↦
        if x = fun i ↦ (w i).1 then PMF.pi (fun _ : Fin n ↦ P_XY) w else 0) rfl fun w _ ↦ by
      rw [Finset.sum_eq_single (fun i ↦ (w i).2)]
      · by_cases hx : x = fun i ↦ (w i).1 <;> simp [hx]
      · intro y _ hy; simp [hy]
      · intro hy; exact False.elim (hy (Finset.mem_univ _))) ?_
    let e : (Fin n → X × X) ≃ ((Fin n → X) × (Fin n → X)) :=
      { toFun := fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2)
        invFun := fun xy i ↦ (xy.1 i, xy.2 i)
        left_inv := fun _ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    refine Eq.trans (Finset.sum_congr (g := fun x' : Fin n → X ↦
        if x = x' then ∏ i : Fin n, PX (x' i) else 0) rfl fun x' _ ↦ by
      dsimp [e]
      by_cases hx : x = x'
      · simp only [hx, ↓reduceIte]
        rw [← Fintype.prod_sum (fun (i : Fin n) (b : X) ↦ P_XY (x' i, b))]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have h1 : P_XY.map Prod.fst = PX := map_fst_singleLetterSourceOutputPMF P_XZ _
        rw [← h1, PMF.map_fst_apply_fintype]
      · simp [hx]) ?_
    rw [Finset.sum_eq_single x]
    · simp
    · intro x' _ hx'; simp [hx'.symm]
    · intro hx; exact False.elim (hx (Finset.mem_univ x))
  have hsnd : P_prod.map Prod.snd = PMF.pi fun _ : Fin n ↦ PY := by
    ext y
    rw [PMF.map_snd_apply_fintype, PMF.pi_apply]
    simp_rw [P_prod, PMF.map_apply, tsum_fintype]
    rw [Finset.sum_comm]
    refine Eq.trans (Finset.sum_congr (g := fun w : Fin n → X × X ↦
        if y = fun i ↦ (w i).2 then PMF.pi (fun _ : Fin n ↦ P_XY) w else 0) rfl fun w _ ↦ by
      rw [Finset.sum_eq_single (fun i ↦ (w i).1)]
      · by_cases hy : y = fun i ↦ (w i).2 <;> simp [hy]
      · intro x _ hx; simp [hx]
      · intro hx; exact False.elim (hx (Finset.mem_univ _))) ?_
    let e : (Fin n → X × X) ≃ ((Fin n → X) × (Fin n → X)) :=
      { toFun := fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2)
        invFun := fun xy i ↦ (xy.1 i, xy.2 i)
        left_inv := fun _ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [← e.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Eq.trans (Finset.sum_congr (g := fun y' : Fin n → X ↦
        if y = y' then ∏ i : Fin n, PY (y' i) else 0) rfl fun y' _ ↦ by
      dsimp [e]
      by_cases hy : y = y'
      · simp only [hy, ↓reduceIte]
        rw [← Fintype.prod_sum (fun (i : Fin n) (a : X) ↦ P_XY (a, y' i))]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have h2 : P_XY.map Prod.snd = PY := map_snd_singleLetterSourceOutputPMF P_XZ _
        rw [← h2, PMF.map_snd_apply_fintype]
      · simp [hy]) ?_
    rw [Finset.sum_eq_single y]
    · simp
    · intro y' _ hy'; simp [hy'.symm]
    · intro hy; exact False.elim (hy (Finset.mem_univ y))
  have htri : ∀ xy : (Fin n → X) × (Fin n → X),
      pmfTVDist (empiricalPMF xy.1) (empiricalPMF xy.2) ≤
        pmfTVDist (empiricalPMF xy.1) PX + pmfTVDist PX PY +
          pmfTVDist (empiricalPMF xy.2) PY := fun xy ↦ by
    have h1 := pmfTVDist_triangle (empiricalPMF xy.1) PX (empiricalPMF xy.2)
    have h2 := pmfTVDist_triangle PX PY (empiricalPMF xy.2)
    rw [pmfTVDist_comm PY (empiricalPMF xy.2)] at h2
    linarith
  have hsum_fst : (∑ xy : (Fin n → X) × (Fin n → X),
      (P_prod xy).toReal * pmfTVDist (empiricalPMF xy.1) PX) =
      ∑ x : Fin n → X, (PMF.pi (fun _ : Fin n ↦ PX) x).toReal * pmfTVDist (empiricalPMF x) PX := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.sum_mul, ← ENNReal.toReal_sum fun y _ ↦ P_prod.apply_ne_top _,
      ← PMF.map_fst_apply_fintype, hfst]
  have hsum_snd : (∑ xy : (Fin n → X) × (Fin n → X),
      (P_prod xy).toReal * pmfTVDist (empiricalPMF xy.2) PY) =
      ∑ y : Fin n → X, (PMF.pi (fun _ : Fin n ↦ PY) y).toReal * pmfTVDist (empiricalPMF y) PY := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← ENNReal.toReal_sum fun x _ ↦ P_prod.apply_ne_top _,
      ← PMF.map_snd_apply_fintype, hsnd]
  calc ∑ xy : (Fin n → X) × (Fin n → X),
        (P_prod xy).toReal * pmfTVDist (empiricalPMF xy.1) (empiricalPMF xy.2)
      ≤ ∑ xy : (Fin n → X) × (Fin n → X),
          (P_prod xy).toReal *
            (pmfTVDist (empiricalPMF xy.1) PX + pmfTVDist PX PY +
              pmfTVDist (empiricalPMF xy.2) PY) :=
        Finset.sum_le_sum fun xy _ ↦ mul_le_mul_of_nonneg_left (htri xy) ENNReal.toReal_nonneg
    _ = (∑ xy, (P_prod xy).toReal * pmfTVDist (empiricalPMF xy.1) PX) +
          pmfTVDist PX PY +
          (∑ xy, (P_prod xy).toReal * pmfTVDist (empiricalPMF xy.2) PY) := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, P_prod.sum_toReal_eq_one,
          one_mul]
    _ ≤ (Fintype.card X : ℝ) / (2 * Real.sqrt (n : ℝ)) + pmfTVDist PX PY +
          (Fintype.card X : ℝ) / (2 * Real.sqrt (n : ℝ)) := by
        rw [hsum_fst, hsum_snd]
        linarith [expect_pmfTVDist_empiricalPMF_pi_le (n := n) PX,
          expect_pmfTVDist_empiricalPMF_pi_le (n := n) PY]
    _ = pmfTVDist PX PY + (Fintype.card X : ℝ) / Real.sqrt (n : ℝ) := by ring

/-- **Codebook-averaged empirical perception bound (Section IV, line 534)**:
the ensemble average of `codeEmpiricalPerception P_XZ (likelihoodCode P_XZ W_U W_Y cb)` is
bounded by `d_TV(P_X, \bar{P}_Y) + |X|/√n + 1/√(M M₀) + 𝔼[d_TV(𝐏_{X^n Y^n}, 𝐐_{X^n Y^n})]`. -/
theorem expect_codeEmpiricalPerception_likelihoodCode_le
    [Fintype X] [Fintype Z] [Fintype U] [Nonempty X] [Nonempty U]
    {n M M₀ : ℕ} [NeZero n] [NeZero M] [NeZero M₀]
    (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U) (W_Y : U × Z → PMF X) :
    expectCodebookEnsemble (n := n) (M := M) (M₀ := M₀) (condAuxPrior P_XZ W_U)
      (fun cb ↦ codeEmpiricalPerception P_XZ (likelihoodCode P_XZ W_U W_Y cb)) ≤
      pmfTVDist (P_XZ.map Prod.fst) (singleLetterOutputPMF P_XZ (auxInducedChannel W_U W_Y)) +
        (Fintype.card X : ℝ) / Real.sqrt (n : ℝ) +
        1 / Real.sqrt ((M * M₀ : ℕ) : ℝ) +
        expectCodebookEnsemble (n := n) (M := M) (M₀ := M₀) (condAuxPrior P_XZ W_U)
          (fun cb ↦ pmfTVDist (codeSourceOutputPMF P_XZ (likelihoodCode P_XZ W_U W_Y cb))
            (auxiliarySourceOutputPMF P_XZ W_U W_Y cb)) := by
  let P_prod :=
    (PMF.pi fun _ : Fin n ↦
      singleLetterSourceOutputPMF P_XZ (auxInducedChannel W_U W_Y)).map
      (fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2))
  have hcb : ∀ cb : CondCodebook Z U n M M₀,
      codeEmpiricalPerception P_XZ (likelihoodCode P_XZ W_U W_Y cb) ≤
        (pmfTVDist (P_XZ.map Prod.fst) (singleLetterOutputPMF P_XZ (auxInducedChannel W_U W_Y)) +
          (Fintype.card X : ℝ) / Real.sqrt (n : ℝ)) +
        |(∑ xy, (auxiliarySourceOutputPMF P_XZ W_U W_Y cb xy).toReal *
            pmfTVDist (empiricalPMF xy.1) (empiricalPMF xy.2)) -
          (∑ xy, (P_prod xy).toReal * pmfTVDist (empiricalPMF xy.1) (empiricalPMF xy.2))| +
        1 * pmfTVDist (codeSourceOutputPMF P_XZ (likelihoodCode P_XZ W_U W_Y cb))
          (auxiliarySourceOutputPMF P_XZ W_U W_Y cb) := fun cb ↦ by
    have hy := abs_expect_sub_le_mul_pmfTVDist
      (codeSourceOutputPMF P_XZ (likelihoodCode P_XZ W_U W_Y cb))
      (auxiliarySourceOutputPMF P_XZ W_U W_Y cb)
      (fun xy ↦ pmfTVDist (empiricalPMF xy.1) (empiricalPMF xy.2))
      (fun _ ↦ pmfTVDist_nonneg _ _) (fun _ ↦ pmfTVDist_le_one _ _)
    have h1 := (le_abs_self _).trans hy
    have h2 : (∑ xy, (auxiliarySourceOutputPMF P_XZ W_U W_Y cb xy).toReal *
        pmfTVDist (empiricalPMF xy.1) (empiricalPMF xy.2)) -
        (∑ xy, (P_prod xy).toReal * pmfTVDist (empiricalPMF xy.1) (empiricalPMF xy.2)) ≤
        |(∑ xy, (auxiliarySourceOutputPMF P_XZ W_U W_Y cb xy).toReal *
          pmfTVDist (empiricalPMF xy.1) (empiricalPMF xy.2)) -
          (∑ xy, (P_prod xy).toReal * pmfTVDist (empiricalPMF xy.1) (empiricalPMF xy.2))| :=
      le_abs_self _
    have h3 := prod_target_expected_empiricalPerception (n := n) P_XZ W_U W_Y
    change ∑ xy, (P_prod xy).toReal * pmfTVDist (empiricalPMF xy.1) (empiricalPMF xy.2) ≤ _ at h3
    rw [codeEmpiricalPerception_def]
    linarith
  calc expectCodebookEnsemble (n := n) (M := M) (M₀ := M₀) (condAuxPrior P_XZ W_U)
        (fun cb ↦ codeEmpiricalPerception P_XZ (likelihoodCode P_XZ W_U W_Y cb))
      ≤ expectCodebookEnsemble (n := n) (M := M) (M₀ := M₀) (condAuxPrior P_XZ W_U)
          (fun cb ↦
            (pmfTVDist (P_XZ.map Prod.fst)
                (singleLetterOutputPMF P_XZ (auxInducedChannel W_U W_Y)) +
              (Fintype.card X : ℝ) / Real.sqrt (n : ℝ)) +
            |(∑ xy, (auxiliarySourceOutputPMF P_XZ W_U W_Y cb xy).toReal *
              pmfTVDist (empiricalPMF xy.1) (empiricalPMF xy.2)) -
              (∑ xy, (P_prod xy).toReal * pmfTVDist (empiricalPMF xy.1) (empiricalPMF xy.2))| +
            1 * pmfTVDist (codeSourceOutputPMF P_XZ (likelihoodCode P_XZ W_U W_Y cb))
              (auxiliarySourceOutputPMF P_XZ W_U W_Y cb)) :=
        expectCodebookEnsemble_mono _ hcb
    _ ≤ pmfTVDist (P_XZ.map Prod.fst) (singleLetterOutputPMF P_XZ (auxInducedChannel W_U W_Y)) +
          (Fintype.card X : ℝ) / Real.sqrt (n : ℝ) +
          1 / Real.sqrt ((M * M₀ : ℕ) : ℝ) +
          expectCodebookEnsemble (n := n) (M := M) (M₀ := M₀) (condAuxPrior P_XZ W_U)
            (fun cb ↦ pmfTVDist (codeSourceOutputPMF P_XZ (likelihoodCode P_XZ W_U W_Y cb))
              (auxiliarySourceOutputPMF P_XZ W_U W_Y cb)) := by
        classical
        simp only [expectCodebookEnsemble_def, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
          (codebookEnsemble (n := n) _).sum_toReal_eq_one, one_mul]
        have hvar := expect_abs_auxiliary_expect_sub_prod_le (n := n) (M := M) (M₀ := M₀)
          P_XZ W_U W_Y (fun xy ↦ pmfTVDist (empiricalPMF xy.1) (empiricalPMF xy.2))
          (fun _ ↦ pmfTVDist_nonneg _ _) (fun _ ↦ pmfTVDist_le_one _ _)
        rw [expectCodebookEnsemble_def] at hvar
        linarith

private lemma tendsto_rpow_two_rate {R : ℝ} (hR : 0 < R) :
    Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * R)) atTop atTop := by
  have h1 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * R) atTop atTop :=
    Tendsto.atTop_mul_const hR (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have h2 : Tendsto (fun n : ℕ ↦ Real.log 2 * (((n + 1 : ℕ) : ℝ) * R)) atTop atTop :=
    Tendsto.const_mul_atTop (Real.log_pos (by norm_num)) h1
  exact (Real.tendsto_exp_atTop.comp h2).congr fun n ↦ by
    dsimp; rw [← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]

private lemma floor_rpow_two_props {R : ℝ} (hR : 0 < R) :
    let M : ℕ → ℕ := fun n ↦ Nat.floor ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * R))
    (∀ n, NeZero (M n)) ∧
    (∀ n, (M n : ℝ) ≤ (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * R)) ∧
    (∀ᶠ n in atTop, (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * R) / 2 ≤ (M n : ℝ)) ∧
    Tendsto (fun n : ℕ ↦ (M n : ℝ)) atTop atTop := by
  intro M
  have hge1 : ∀ n : ℕ, (1 : ℝ) ≤ (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * R) := fun n ↦
    Real.one_le_rpow (by norm_num) (by positivity)
  have hM_ne : ∀ n, NeZero (M n) := fun n ↦ ⟨Nat.ne_of_gt (Nat.floor_pos.mpr (hge1 n))⟩
  have hM_le : ∀ n, (M n : ℝ) ≤ (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * R) := fun n ↦
    Nat.floor_le (by positivity)
  have hgt2 : ∀ᶠ n in atTop, (2 : ℝ) ≤ (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * R) :=
    (tendsto_rpow_two_rate hR).eventually_ge_atTop 2
  have hM_half : ∀ᶠ n in atTop, (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * R) / 2 ≤ (M n : ℝ) :=
    hgt2.mono fun n hn ↦ by
      have hsub := Nat.sub_one_lt_floor ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * R))
      linarith
  have hM_top : Tendsto (fun n : ℕ ↦ (M n : ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop hM_half ((tendsto_rpow_two_rate hR).atTop_div_const (by norm_num))
  exact ⟨hM_ne, hM_le, hM_half, hM_top⟩

private lemma tendsto_div_sqrt_zero {c : ℝ} {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun n : ℕ ↦ c / Real.sqrt (f n)) atTop (nhds 0) := by
  have hinv : Tendsto (fun n : ℕ ↦ 1 / f n) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hf
  have hsqrt : Tendsto (fun n : ℕ ↦ Real.sqrt (1 / f n)) atTop (nhds 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hinv; rwa [Real.sqrt_zero] at h
  have hm := (tendsto_const_nhds (x := c)).mul hsqrt
  rw [mul_zero] at hm
  refine hm.congr fun n ↦ ?_
  rw [Real.sqrt_div zero_le_one, Real.sqrt_one, mul_one_div]

private lemma eventually_of_eventually_succ {P : ℕ → Prop} (h : ∀ᶠ n in atTop, P (n + 1)) :
    ∀ᶠ n in atTop, P n := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
  refine Filter.eventually_atTop.mpr ⟨N + 1, fun m hm ↦ ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  exact hN n (by omega)

/-- **Theorem 2.1 (lines 290–292, unsplit strong-perception region)**:
every tuple $(R, R_0, \Delta, \Pi) \in \mathcal{R}_\gamma^{(s),\mathrm{full}}(P_{XZ}, D)$ with
$0 < \gamma$ is operationally achievable under strong perception. -/
theorem IsBoundedDistortion.isAchievableStrong_of_mem_strongFullRegionGamma
    [Fintype X] [Fintype Z] {P_XZ : PMF (X × Z)} {D : X → X → ℝ} {dMax γ R R₀ Δ «Π» : ℝ}
    (hD : IsBoundedDistortion D dMax) (hγ : 0 < γ)
    (ht : (R, R₀, Δ, «Π») ∈ strongFullRegionGamma P_XZ D γ) :
    IsAchievableStrong P_XZ D R R₀ Δ «Π» := by
  rcases P_XZ.support_nonempty with ⟨⟨x₀, z₀⟩, _⟩
  have _ : Nonempty X := ⟨x₀⟩
  have _ : Nonempty Z := ⟨z₀⟩
  rw [strongFullRegionGamma_def] at ht
  rcases ht with ⟨k, W_U, W_Y, hR₀_nn, hR, hRR₀, hΔ, hPi⟩
  have hR_nn : 0 ≤ R := by linarith [singleLetterCondMutualInfo_nonneg P_XZ W_U]
  have hdMax0 : 0 ≤ dMax := (hD.nonneg x₀ x₀).trans (hD.le x₀ x₀)
  rw [isAchievableStrong_def]
  refine ⟨hR_nn, hR₀_nn, fun ε hε ↦ eventually_of_eventually_succ ?_⟩
  let M : ℕ → ℕ := fun n ↦ Nat.floor ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * (R + ε)))
  let M₀ : ℕ → ℕ := fun n ↦ Nat.floor ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * (R₀ + ε)))
  obtain ⟨hM_ne, hM_le, hM_half, hM_top⟩ := floor_rpow_two_props (by linarith : 0 < R + ε)
  obtain ⟨hM₀_ne, hM₀_le, hM₀_half, hM₀_top⟩ := floor_rpow_two_props (by linarith : 0 < R₀ + ε)
  have hM_half_R : ∀ᶠ n in atTop, (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * R) / 2 ≤ (M n : ℝ) :=
    hM_half.mono fun n hn ↦ le_trans
      (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)))
        (by norm_num)) hn
  have hMM₀_half : ∀ᶠ n in atTop,
      (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * (R + R₀)) / 2 ≤ ((M n * M₀ n : ℕ) : ℝ) := by
    have h2eps : ∀ᶠ n in atTop, (2 : ℝ) ≤ (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * (2 * ε)) :=
      (tendsto_rpow_two_rate (by linarith : 0 < 2 * ε)).eventually_ge_atTop 2
    refine (hM_half.and (hM₀_half.and h2eps)).mono fun n ⟨hm, hm₀, h2e⟩ ↦ ?_
    rw [Nat.cast_mul]
    have hmul := mul_le_mul hm hm₀ (by positivity) (by positivity)
    have hpow : (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * (R + R₀)) *
        (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * (2 * ε)) =
        (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * (R + ε)) *
          (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * (R₀ + ε)) := by
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1; ring
    have h2 : (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * (R + R₀)) * 2 ≤
        (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * (R + ε)) *
          (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * (R₀ + ε)) := by
      rw [← hpow]
      exact mul_le_mul_of_nonneg_left h2e (by positivity)
    linarith
  have hMM₀_prod_top : Tendsto (fun n : ℕ ↦ ((M n * M₀ n : ℕ) : ℝ)) atTop atTop := by
    simp_rw [Nat.cast_mul]; exact hM_top.atTop_mul_atTop₀ hM₀_top
  let P_prod : ∀ n : ℕ, PMF ((Fin (n + 1) → X) × (Fin (n + 1) → X)) := fun n ↦
    (PMF.pi fun _ : Fin (n + 1) ↦
      singleLetterSourceOutputPMF P_XZ (auxInducedChannel W_U W_Y)).map
      (fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2))
  let err : ∀ n : ℕ, CondCodebook Z (Fin (k + 1)) (n + 1) (M n) (M₀ n) → ℝ := fun n cb ↦
    let _ : NeZero (M n) := hM_ne n
    let _ : NeZero (M₀ n) := hM₀_ne n
    let C := likelihoodCode P_XZ W_U W_Y cb
    (dMax + 1) * pmfTVDist (codeSourceOutputPMF P_XZ C) (auxiliarySourceOutputPMF P_XZ W_U W_Y cb) +
      pmfTVDist (targetOutputSideInfoPMF P_XZ W_U W_Y)
        (auxiliaryOutputSideInfoPMF P_XZ W_U W_Y cb) +
      |(∑ xy, (auxiliarySourceOutputPMF P_XZ W_U W_Y cb xy).toReal *
          blockDistortion D xy.1 xy.2) -
        (∑ xy, (P_prod n xy).toReal * blockDistortion D xy.1 xy.2)|
  have herr_tendsto : Tendsto (fun n : ℕ ↦
      expectCodebookEnsemble (n := n + 1) (M := M n) (M₀ := M₀ n) (condAuxPrior P_XZ W_U)
        (err n)) atTop (nhds 0) := by
    have ht1 := (tendsto_const_nhds (x := dMax + 1)).mul
      (tendsto_expect_pmfTVDist_codeSourceOutputPMF_auxiliary_zero P_XZ W_U W_Y hγ hR M M₀
        hM_ne hM₀_ne hM_half_R)
    have ht2 := tendsto_expect_pmfTVDist_targetOutputSideInfoPMF_auxiliary_zero P_XZ W_U W_Y
      hγ hRR₀ M M₀ hM_ne hM₀_ne hMM₀_half
    have ht3 : Tendsto (fun n : ℕ ↦
        let _ : NeZero (M n) := hM_ne n
        let _ : NeZero (M₀ n) := hM₀_ne n
        expectCodebookEnsemble (n := n + 1) (M := M n) (M₀ := M₀ n) (condAuxPrior P_XZ W_U)
          (fun cb ↦ |(∑ xy, (auxiliarySourceOutputPMF P_XZ W_U W_Y cb xy).toReal *
              blockDistortion D xy.1 xy.2) -
            (∑ xy, (P_prod n xy).toReal * blockDistortion D xy.1 xy.2)|)) atTop (nhds 0) :=
      squeeze_zero
        (fun n ↦ by
          let _ : NeZero (M n) := hM_ne n; let _ : NeZero (M₀ n) := hM₀_ne n
          exact expectCodebookEnsemble_nonneg _ fun _ ↦ abs_nonneg _)
        (fun n ↦ by
          let _ : NeZero (M n) := hM_ne n; let _ : NeZero (M₀ n) := hM₀_ne n
          exact expect_abs_auxiliary_expect_sub_prod_le P_XZ W_U W_Y
            (fun xy ↦ blockDistortion D xy.1 xy.2)
            (fun xy ↦ blockDistortion_nonneg hD.nonneg xy.1 xy.2)
            (fun xy ↦ blockDistortion_le_of_le hD.le xy.1 xy.2))
        (tendsto_div_sqrt_zero (c := dMax) hMM₀_prod_top)
    have hsum := (ht1.add ht2).add ht3
    rw [mul_zero, zero_add, zero_add] at hsum
    refine hsum.congr fun n ↦ ?_
    classical
    let _ : NeZero (M n) := hM_ne n; let _ : NeZero (M₀ n) := hM₀_ne n
    simp only [err, expectCodebookEnsemble_def, mul_add, Finset.sum_add_distrib,
      ← mul_left_comm (dMax + 1), ← Finset.mul_sum]
  have hev_err : ∀ᶠ n in atTop,
      expectCodebookEnsemble (n := n + 1) (M := M n) (M₀ := M₀ n) (condAuxPrior P_XZ W_U)
        (err n) ≤ ε :=
    (tendsto_order.mp herr_tendsto).2 ε hε |>.mono fun _ h ↦ h.le
  refine hev_err.mono fun n hn_err ↦ ?_
  let _ : NeZero (M n) := hM_ne n
  let _ : NeZero (M₀ n) := hM₀_ne n
  obtain ⟨cb, hcb_err⟩ := exists_le_expectCodebookEnsemble (condAuxPrior P_XZ W_U) (err n)
  have hcb_le : err n cb ≤ ε := hcb_err.trans hn_err
  let C := likelihoodCode P_XZ W_U W_Y cb
  have htv_pq : pmfTVDist (codeSourceOutputPMF P_XZ C)
      (auxiliarySourceOutputPMF P_XZ W_U W_Y cb) ≥ 0 := pmfTVDist_nonneg _ _
  have htv_barpq : pmfTVDist (targetOutputSideInfoPMF P_XZ W_U W_Y)
      (auxiliaryOutputSideInfoPMF P_XZ W_U W_Y cb) ≥ 0 := pmfTVDist_nonneg _ _
  have habs_nn : 0 ≤ |(∑ xy, (auxiliarySourceOutputPMF P_XZ W_U W_Y cb xy).toReal *
      blockDistortion D xy.1 xy.2) -
    (∑ xy, (P_prod n xy).toReal * blockDistortion D xy.1 xy.2)| := abs_nonneg _
  have herr_def : err n cb =
      (dMax + 1) * pmfTVDist (codeSourceOutputPMF P_XZ C)
        (auxiliarySourceOutputPMF P_XZ W_U W_Y cb) +
      pmfTVDist (targetOutputSideInfoPMF P_XZ W_U W_Y)
        (auxiliaryOutputSideInfoPMF P_XZ W_U W_Y cb) +
      |(∑ xy, (auxiliarySourceOutputPMF P_XZ W_U W_Y cb xy).toReal *
          blockDistortion D xy.1 xy.2) -
        (∑ xy, (P_prod n xy).toReal * blockDistortion D xy.1 xy.2)| := rfl
  refine ⟨inferInstance, M n, M₀ n, hM₀_ne n, C, hM_le n, hM₀_le n, ?_, ?_⟩
  · have hy := abs_expect_sub_le_mul_pmfTVDist
      (codeSourceOutputPMF P_XZ C) (auxiliarySourceOutputPMF P_XZ W_U W_Y cb)
      (fun xy ↦ blockDistortion D xy.1 xy.2)
      (fun xy ↦ blockDistortion_nonneg hD.nonneg xy.1 xy.2)
      (fun xy ↦ blockDistortion_le_of_le hD.le xy.1 xy.2)
    have h1 := (le_abs_self _).trans hy
    have h2 := le_abs_self ((∑ xy, (auxiliarySourceOutputPMF P_XZ W_U W_Y cb xy).toReal *
        blockDistortion D xy.1 xy.2) -
      (∑ xy, (P_prod n xy).toReal * blockDistortion D xy.1 xy.2))
    have h3 := prod_target_expected_distortion (n := n + 1) P_XZ D W_U W_Y
    change ∑ xy, (P_prod n xy).toReal * blockDistortion D xy.1 xy.2 = _ at h3
    have hdmax_le : dMax * pmfTVDist (codeSourceOutputPMF P_XZ C)
        (auxiliarySourceOutputPMF P_XZ W_U W_Y cb) ≤
        (dMax + 1) * pmfTVDist (codeSourceOutputPMF P_XZ C)
          (auxiliarySourceOutputPMF P_XZ W_U W_Y cb) :=
      mul_le_mul_of_nonneg_right (by linarith) htv_pq
    rw [codeExpectedDistortion_def]
    linarith
  · have hstr := codeStrongPerception_likelihoodCode_le P_XZ W_U W_Y cb
    have hprod_tv : pmfTVDist (PMF.pi fun _ : Fin (n + 1) ↦ P_XZ.map Prod.fst)
        (PMF.pi fun _ : Fin (n + 1) ↦ singleLetterOutputPMF P_XZ (auxInducedChannel W_U W_Y)) ≤
        «Π» := (pmfTVDist_pi_le_asympProductTV _ _).trans hPi
    have h1_le : pmfTVDist (codeSourceOutputPMF P_XZ C)
        (auxiliarySourceOutputPMF P_XZ W_U W_Y cb) ≤
        (dMax + 1) * pmfTVDist (codeSourceOutputPMF P_XZ C)
          (auxiliarySourceOutputPMF P_XZ W_U W_Y cb) := by
      nlinarith
    linarith

/-- **Theorem 2.1 (lines 290–292, active strong-perception region)**:
every tuple $(R, R_0, \Delta, \Pi) \in \mathcal{R}_\gamma^{(s)-}(P_{XZ}, D)$ with
$0 < \gamma$ is operationally achievable under strong perception. -/
theorem IsBoundedDistortion.isAchievableStrong_of_mem_strongMinusRegionGamma
    [Fintype X] [Fintype Z] {P_XZ : PMF (X × Z)} {D : X → X → ℝ} {dMax γ R R₀ Δ «Π» : ℝ}
    (hD : IsBoundedDistortion D dMax) (hγ : 0 < γ)
    (ht : (R, R₀, Δ, «Π») ∈ strongMinusRegionGamma P_XZ D γ) :
    IsAchievableStrong P_XZ D R R₀ Δ «Π» :=
  hD.isAchievableStrong_of_mem_strongFullRegionGamma hγ
    (strongMinusRegionGamma_subset_strongFullRegionGamma P_XZ D γ ht)

/-- **Theorem 2.1 (lines 290–292, empirical-perception region, Section IV line 534)**:
every tuple $(R, R_0, \Delta, \Pi) \in \mathcal{R}_\gamma^{(e)}(P_{XZ}, D)$ with
$0 < \gamma$ is operationally achievable under empirical perception (and without
common randomness, $M_0 = 1$). -/
theorem IsBoundedDistortion.isAchievableEmpirical_of_mem_empiricalRegionGamma
    [Fintype X] [Fintype Z] {P_XZ : PMF (X × Z)} {D : X → X → ℝ} {dMax γ R R₀ Δ «Π» : ℝ}
    (hD : IsBoundedDistortion D dMax) (hγ : 0 < γ)
    (ht : (R, R₀, Δ, «Π») ∈ empiricalRegionGamma P_XZ D γ) :
    IsAchievableEmpirical P_XZ D R R₀ Δ «Π» := by
  rcases P_XZ.support_nonempty with ⟨⟨x₀, z₀⟩, _⟩
  have _ : Nonempty X := ⟨x₀⟩
  have _ : Nonempty Z := ⟨z₀⟩
  rw [empiricalRegionGamma_def] at ht
  rcases ht with ⟨W_Y, hR₀_nn, hR, hΔ, hPi⟩
  have hR_nn : 0 ≤ R := by linarith [singleLetterCondMutualInfo_nonneg P_XZ W_Y]
  have hdMax0 : 0 ≤ dMax := (hD.nonneg x₀ x₀).trans (hD.le x₀ x₀)
  let W_id : X × Z → PMF X := fun uz ↦ PMF.pure uz.1
  have hind : auxInducedChannel W_Y W_id = W_Y := by
    funext xz; rw [auxInducedChannel_def]; simp [W_id]
  rw [isAchievableEmpirical_def]
  refine ⟨hR_nn, hR₀_nn, fun ε hε ↦ eventually_of_eventually_succ ?_⟩
  let M : ℕ → ℕ := fun n ↦ Nat.floor ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * (R + ε)))
  let M₀ : ℕ → ℕ := fun _ ↦ 1
  obtain ⟨hM_ne, hM_le, hM_half, hM_top⟩ := floor_rpow_two_props (by linarith : 0 < R + ε)
  have hM_half_R : ∀ᶠ n in atTop, (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * R) / 2 ≤ (M n : ℝ) :=
    hM_half.mono fun n hn ↦ le_trans
      (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)))
        (by norm_num)) hn
  have hM₀_le : ∀ n : ℕ, ((M₀ n : ℕ) : ℝ) ≤ (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * (R₀ + ε)) := fun n ↦ by
    dsimp [M₀]; rw [Nat.cast_one]
    exact Real.one_le_rpow (by norm_num) (by positivity)
  have hMM₀_prod_top : Tendsto (fun n : ℕ ↦ ((M n * M₀ n : ℕ) : ℝ)) atTop atTop := by
    dsimp only [M₀]; simpa only [mul_one] using hM_top
  let P_prod : ∀ n : ℕ, PMF ((Fin (n + 1) → X) × (Fin (n + 1) → X)) := fun n ↦
    (PMF.pi fun _ : Fin (n + 1) ↦
      singleLetterSourceOutputPMF P_XZ (auxInducedChannel W_Y W_id)).map
      (fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2))
  let err : ∀ n : ℕ, CondCodebook Z X (n + 1) (M n) (M₀ n) → ℝ := fun n cb ↦
    let _ : NeZero (M n) := hM_ne n
    let C := likelihoodCode P_XZ W_Y W_id cb
    (dMax + 1) * pmfTVDist (codeSourceOutputPMF P_XZ C)
        (auxiliarySourceOutputPMF P_XZ W_Y W_id cb) +
      |(∑ xy, (auxiliarySourceOutputPMF P_XZ W_Y W_id cb xy).toReal *
          blockDistortion D xy.1 xy.2) -
        (∑ xy, (P_prod n xy).toReal * blockDistortion D xy.1 xy.2)| +
      |(∑ xy, (auxiliarySourceOutputPMF P_XZ W_Y W_id cb xy).toReal *
          pmfTVDist (empiricalPMF xy.1) (empiricalPMF xy.2)) -
        (∑ xy, (P_prod n xy).toReal * pmfTVDist (empiricalPMF xy.1) (empiricalPMF xy.2))|
  have herr_tendsto : Tendsto (fun n : ℕ ↦
      expectCodebookEnsemble (n := n + 1) (M := M n) (M₀ := M₀ n) (condAuxPrior P_XZ W_Y)
        (err n)) atTop (nhds 0) := by
    have ht1 := (tendsto_const_nhds (x := dMax + 1)).mul
      (tendsto_expect_pmfTVDist_codeSourceOutputPMF_auxiliary_zero P_XZ W_Y W_id hγ hR M M₀
        hM_ne (fun _ ↦ inferInstance) hM_half_R)
    have ht2 : Tendsto (fun n : ℕ ↦
        let _ : NeZero (M n) := hM_ne n
        expectCodebookEnsemble (n := n + 1) (M := M n) (M₀ := M₀ n) (condAuxPrior P_XZ W_Y)
          (fun cb ↦ |(∑ xy, (auxiliarySourceOutputPMF P_XZ W_Y W_id cb xy).toReal *
              blockDistortion D xy.1 xy.2) -
            (∑ xy, (P_prod n xy).toReal * blockDistortion D xy.1 xy.2)|)) atTop (nhds 0) :=
      squeeze_zero
        (fun n ↦ by
          let _ : NeZero (M n) := hM_ne n
          exact expectCodebookEnsemble_nonneg _ fun _ ↦ abs_nonneg _)
        (fun n ↦ by
          let _ : NeZero (M n) := hM_ne n
          exact expect_abs_auxiliary_expect_sub_prod_le P_XZ W_Y W_id
            (fun xy ↦ blockDistortion D xy.1 xy.2)
            (fun xy ↦ blockDistortion_nonneg hD.nonneg xy.1 xy.2)
            (fun xy ↦ blockDistortion_le_of_le hD.le xy.1 xy.2))
        (tendsto_div_sqrt_zero (c := dMax) hMM₀_prod_top)
    have ht3 : Tendsto (fun n : ℕ ↦
        let _ : NeZero (M n) := hM_ne n
        expectCodebookEnsemble (n := n + 1) (M := M n) (M₀ := M₀ n) (condAuxPrior P_XZ W_Y)
          (fun cb ↦ |(∑ xy, (auxiliarySourceOutputPMF P_XZ W_Y W_id cb xy).toReal *
              pmfTVDist (empiricalPMF xy.1) (empiricalPMF xy.2)) -
            (∑ xy, (P_prod n xy).toReal *
              pmfTVDist (empiricalPMF xy.1) (empiricalPMF xy.2))|)) atTop (nhds 0) :=
      squeeze_zero
        (fun n ↦ by
          let _ : NeZero (M n) := hM_ne n
          exact expectCodebookEnsemble_nonneg _ fun _ ↦ abs_nonneg _)
        (fun n ↦ by
          let _ : NeZero (M n) := hM_ne n
          exact expect_abs_auxiliary_expect_sub_prod_le P_XZ W_Y W_id
            (fun xy ↦ pmfTVDist (empiricalPMF xy.1) (empiricalPMF xy.2))
            (fun _ ↦ pmfTVDist_nonneg _ _) (fun _ ↦ pmfTVDist_le_one _ _))
        (tendsto_div_sqrt_zero (c := 1) hMM₀_prod_top)
    have hsum := (ht1.add ht2).add ht3
    rw [mul_zero, zero_add, zero_add] at hsum
    refine hsum.congr fun n ↦ ?_
    classical
    let _ : NeZero (M n) := hM_ne n
    simp only [err, expectCodebookEnsemble_def, mul_add, Finset.sum_add_distrib,
      ← mul_left_comm (dMax + 1), ← Finset.mul_sum]
  have hcard_tendsto : Tendsto (fun n : ℕ ↦
      (Fintype.card X : ℝ) / Real.sqrt (((n + 1 : ℕ) : ℝ))) atTop (nhds 0) :=
    tendsto_div_sqrt_zero (c := Fintype.card X)
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hev_err : ∀ᶠ n in atTop,
      expectCodebookEnsemble (n := n + 1) (M := M n) (M₀ := M₀ n) (condAuxPrior P_XZ W_Y)
        (err n) ≤ ε / 2 :=
    (tendsto_order.mp herr_tendsto).2 (ε / 2) (half_pos hε) |>.mono fun _ h ↦ h.le
  have hev_card : ∀ᶠ n in atTop,
      (Fintype.card X : ℝ) / Real.sqrt (((n + 1 : ℕ) : ℝ)) ≤ ε / 2 :=
    (tendsto_order.mp hcard_tendsto).2 (ε / 2) (half_pos hε) |>.mono fun _ h ↦ h.le
  refine (hev_err.and hev_card).mono fun n ⟨hn_err, hn_card⟩ ↦ ?_
  let _ : NeZero (M n) := hM_ne n
  obtain ⟨cb, hcb_err⟩ := exists_le_expectCodebookEnsemble (condAuxPrior P_XZ W_Y) (err n)
  have hcb_le : err n cb ≤ ε / 2 := hcb_err.trans hn_err
  let C := likelihoodCode P_XZ W_Y W_id cb
  have htv_pq : 0 ≤ pmfTVDist (codeSourceOutputPMF P_XZ C)
      (auxiliarySourceOutputPMF P_XZ W_Y W_id cb) := pmfTVDist_nonneg _ _
  have habs1_nn : 0 ≤ |(∑ xy, (auxiliarySourceOutputPMF P_XZ W_Y W_id cb xy).toReal *
      blockDistortion D xy.1 xy.2) -
    (∑ xy, (P_prod n xy).toReal * blockDistortion D xy.1 xy.2)| := abs_nonneg _
  have habs2_nn : 0 ≤ |(∑ xy, (auxiliarySourceOutputPMF P_XZ W_Y W_id cb xy).toReal *
      pmfTVDist (empiricalPMF xy.1) (empiricalPMF xy.2)) -
    (∑ xy, (P_prod n xy).toReal *
      pmfTVDist (empiricalPMF xy.1) (empiricalPMF xy.2))| := abs_nonneg _
  have herr_def : err n cb =
      (dMax + 1) * pmfTVDist (codeSourceOutputPMF P_XZ C)
        (auxiliarySourceOutputPMF P_XZ W_Y W_id cb) +
      |(∑ xy, (auxiliarySourceOutputPMF P_XZ W_Y W_id cb xy).toReal *
          blockDistortion D xy.1 xy.2) -
        (∑ xy, (P_prod n xy).toReal * blockDistortion D xy.1 xy.2)| +
      |(∑ xy, (auxiliarySourceOutputPMF P_XZ W_Y W_id cb xy).toReal *
          pmfTVDist (empiricalPMF xy.1) (empiricalPMF xy.2)) -
        (∑ xy, (P_prod n xy).toReal *
          pmfTVDist (empiricalPMF xy.1) (empiricalPMF xy.2))| := rfl
  refine ⟨inferInstance, M n, M₀ n, inferInstance, C, hM_le n, hM₀_le n, ?_, ?_⟩
  · have hy := abs_expect_sub_le_mul_pmfTVDist
      (codeSourceOutputPMF P_XZ C) (auxiliarySourceOutputPMF P_XZ W_Y W_id cb)
      (fun xy ↦ blockDistortion D xy.1 xy.2)
      (fun xy ↦ blockDistortion_nonneg hD.nonneg xy.1 xy.2)
      (fun xy ↦ blockDistortion_le_of_le hD.le xy.1 xy.2)
    have h1 := (le_abs_self _).trans hy
    have h2 := le_abs_self ((∑ xy, (auxiliarySourceOutputPMF P_XZ W_Y W_id cb xy).toReal *
        blockDistortion D xy.1 xy.2) -
      (∑ xy, (P_prod n xy).toReal * blockDistortion D xy.1 xy.2))
    have h3 := prod_target_expected_distortion (n := n + 1) P_XZ D W_Y W_id
    change ∑ xy, (P_prod n xy).toReal * blockDistortion D xy.1 xy.2 =
      singleLetterDistortion P_XZ D (auxInducedChannel W_Y W_id) at h3
    rw [hind] at h3
    have hdmax_le : dMax * pmfTVDist (codeSourceOutputPMF P_XZ C)
        (auxiliarySourceOutputPMF P_XZ W_Y W_id cb) ≤
        (dMax + 1) * pmfTVDist (codeSourceOutputPMF P_XZ C)
          (auxiliarySourceOutputPMF P_XZ W_Y W_id cb) :=
      mul_le_mul_of_nonneg_right (by linarith) htv_pq
    rw [codeExpectedDistortion_def]
    linarith
  · have hy := abs_expect_sub_le_mul_pmfTVDist
      (codeSourceOutputPMF P_XZ C) (auxiliarySourceOutputPMF P_XZ W_Y W_id cb)
      (fun xy ↦ pmfTVDist (empiricalPMF xy.1) (empiricalPMF xy.2))
      (fun _ ↦ pmfTVDist_nonneg _ _) (fun _ ↦ pmfTVDist_le_one _ _)
    have h1 := (le_abs_self _).trans hy
    have h2 := le_abs_self ((∑ xy, (auxiliarySourceOutputPMF P_XZ W_Y W_id cb xy).toReal *
        pmfTVDist (empiricalPMF xy.1) (empiricalPMF xy.2)) -
      (∑ xy, (P_prod n xy).toReal *
        pmfTVDist (empiricalPMF xy.1) (empiricalPMF xy.2)))
    have h3 := prod_target_expected_empiricalPerception (n := n + 1) P_XZ W_Y W_id
    change ∑ xy, (P_prod n xy).toReal * pmfTVDist (empiricalPMF xy.1) (empiricalPMF xy.2) ≤
      pmfTVDist (P_XZ.map Prod.fst) (singleLetterOutputPMF P_XZ (auxInducedChannel W_Y W_id)) +
        (Fintype.card X : ℝ) / Real.sqrt (((n + 1 : ℕ) : ℝ)) at h3
    rw [hind] at h3
    have h1_le : 1 * pmfTVDist (codeSourceOutputPMF P_XZ C)
        (auxiliarySourceOutputPMF P_XZ W_Y W_id cb) ≤
        (dMax + 1) * pmfTVDist (codeSourceOutputPMF P_XZ C)
          (auxiliarySourceOutputPMF P_XZ W_Y W_id cb) := by
      nlinarith
    rw [codeEmpiricalPerception_def]
    linarith

/-- **Theorem 2.1 (lines 290–292, relaxed strong-perception region for `1 ≤ Π`)**:
every tuple $(R, R_0, \Delta, \Pi) \in \mathcal{R}_\gamma^{(s)+}(P_{XZ}, D)$ with
$0 < \gamma$ and $1 \le \Pi$ is operationally achievable under strong perception. -/
theorem IsBoundedDistortion.isAchievableStrong_of_mem_strongPlusRegionGamma_of_one_le
    [Fintype X] [Fintype Z] {P_XZ : PMF (X × Z)} {D : X → X → ℝ} {dMax γ R R₀ Δ «Π» : ℝ}
    (hD : IsBoundedDistortion D dMax) (hγ : 0 < γ) (hPi1 : 1 ≤ «Π»)
    (ht : (R, R₀, Δ, «Π») ∈ strongPlusRegionGamma P_XZ D γ) :
    IsAchievableStrong P_XZ D R R₀ Δ «Π» := by
  have hach := hD.isAchievableEmpirical_of_mem_empiricalRegionGamma hγ
    (strongPlusRegionGamma_subset_empiricalRegionGamma P_XZ D γ ht)
  rw [isAchievableEmpirical_def] at hach
  obtain ⟨hR0, hR₀0, hcode⟩ := hach
  rw [isAchievableStrong_def]
  refine ⟨hR0, hR₀0, fun ε hε ↦ (hcode ε hε).mono fun n ⟨hn, M, M₀, hM₀, C, hM, hM₀_le, hΔ, _⟩ ↦
    ⟨hn, M, M₀, hM₀, C, hM, hM₀_le, hΔ, ?_⟩⟩
  rw [codeStrongPerception_def]
  linarith [pmfTVDist_le_one (codeSourcePMF n P_XZ) (codeOutputPMF P_XZ C)]

end AchievabilityTheorem1

end Papers.arxiv_2305_09318
end
