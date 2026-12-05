module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Walden Huang, Stephen Roberts,
   Jan-Peter Calliess, "Lipschitz Interpolation: Non-parametric Convergence under Bounded
   Stochastic Noise", arXiv:2310.07039, https://arxiv.org/abs/2310.07039. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Julien Walden Huang, Stephen Roberts, and Jan-Peter Calliess, "Lipschitz Interpolation:
Non-parametric Convergence under Bounded Stochastic Noise", arXiv:2310.07039 (v1),
https://arxiv.org/abs/2310.07039. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2310_07039/README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2310_07039.Defs
public import Papers.arxiv_2310_07039.OnlineLearning
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Basic

/-!
# Multi-Dimensional Recursive Dynamics and Online Learning (`Corollary \ref{lem:mult online}`)

Multi-dimensional Lipschitz interpolation range bounds, noiseless (`multiNarOutput`,
`multiNarState`) and noisy (`multiNarxOutput`, `multiNarxState`) vector-valued autoregressive
exogenous plants, canonical `PiLp` state-space equivalence `multiNarPiLpEquiv`, and causal
multi-dimensional online $L^1$/$\ell^q$ convergence (`Corollary \ref{lem:mult online}`).

## Main declarations

- `Papers.arxiv_2310_07039.abs_lipschitzInterp_le_of_abs_le`,
  `Papers.arxiv_2310_07039.abs_multiLipschitzInterp_apply_le`: deterministic range preservation
  bounds for scalar and multi-dimensional Lipschitz interpolation.
- `Papers.arxiv_2310_07039.multiNarOutput`, `Papers.arxiv_2310_07039.multiNarState`:
  noiseless recursive plant $y_n = f(x_n)$ with vector outputs in $\mathbb{R}^l$ and controls in
  $\mathbb{R}^s$.
- `Papers.arxiv_2310_07039.multiNarxOutput`, `Papers.arxiv_2310_07039.multiNarxState`:
  noisy recursive plant $y_n = f(x_n) + e_n$ (`autosam.tex:745`, footnote 7).
- `Papers.arxiv_2310_07039.multiNarPiLpEquiv`: canonical equivalence identifying the
  multi-dimensional plant state space with `PiLp p (Fin (d_y * l + (d_u + 1) * s) → ℝ)`.
- `Papers.arxiv_2310_07039.multi_online_l1_convergence`: causal online expected $\ell^1$
  prediction-error convergence on general pseudometric input spaces under `IsMultiNoise`.
- `Papers.arxiv_2310_07039.lem_mult_online`, `Papers.arxiv_2310_07039.lem_mult_online_piLp`,
  `Papers.arxiv_2310_07039.lem_mult_online_noisy`: multi-dimensional recursive-plant online
  convergence in $\ell^1$ and $\ell^q$ (`1 ≤ q`) output norms (`Corollary \ref{lem:mult online}`).

## Source correspondence

- `\label{sec: online control}` (`autosam.tex:695-698`): `multiNarOutput`, `multiNarState`.
- `\label{def:KILmulti}`,
  `\label{lem:mult online}` (`autosam.tex:715-762`, incl. Remark at `741-743` and footnote 7 at
  `745`): `lem_mult_online`, `lem_mult_online_piLp`, `lem_mult_online_noisy`,
  `multi_online_l1_convergence`.

## Formalization Notes

In `Corollary \ref{lem:mult online}` (`autosam.tex:747`), placing $\sup_{f \in \overline{Lip}}$
inside $\lim_{n \to \infty}$ fails even for $l = 1$ (`Errata.lean`,
`multi_online_uniform_sup_counterexample`); convergence holds pointwise for each fixed
$f \in \overline{\mathrm{Lip}}(L^*, \mathfrak{d}, M^*)$ (`lem_mult_online`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2310_07039

/-! ### Range Preservation of Lipschitz Interpolation -/

section RangeBounds

variable {X ι : Type*} [PseudoMetricSpace X]

/-- If all observed values satisfy `|y i| ≤ B` on a nonempty sample index set `I`, then the
midpoint predictor `lipschitzInterp I hI s y L x` also satisfies `|lipschitzInterp ... x| ≤ B`
for every hyperparameter `L : ℝ` and query point `x : X`. -/
theorem abs_lipschitzInterp_le_of_abs_le (I : Finset ι) (hI : I.Nonempty) (s : ι → X)
    {y : ι → ℝ} {B : ℝ} (hy : ∀ i ∈ I, |y i| ≤ B) (L : ℝ) (x : X) :
    |lipschitzInterp I hI s y L x| ≤ B := by
  rw [lipschitzInterp_def, abs_le]
  obtain ⟨i₀, hi₀, hce⟩ := Finset.exists_mem_eq_inf' hI fun i ↦ y i + L * dist x (s i)
  obtain ⟨i₁, hi₁, hfl⟩ := Finset.exists_mem_eq_sup' hI fun i ↦ y i - L * dist x (s i)
  have hfl_ge : y i₀ - L * dist x (s i₀) ≤ lipschitzFloor I hI s y L x := by
    rw [lipschitzFloor_def]
    exact Finset.le_sup' (fun i ↦ y i - L * dist x (s i)) hi₀
  have hce_le : lipschitzCeiling I hI s y L x ≤ y i₁ + L * dist x (s i₁) := by
    rw [lipschitzCeiling_def]
    exact Finset.inf'_le (fun i ↦ y i + L * dist x (s i)) hi₁
  have hce_eq : lipschitzCeiling I hI s y L x = y i₀ + L * dist x (s i₀) := by
    rw [lipschitzCeiling_def, hce]
  have hfl_eq : lipschitzFloor I hI s y L x = y i₁ - L * dist x (s i₁) := by
    rw [lipschitzFloor_def, hfl]
  have hy₀ := abs_le.mp (hy i₀ hi₀)
  have hy₁ := abs_le.mp (hy i₁ hi₁)
  constructor <;> linarith

/-- Coordinatewise range bound for `multiLipschitzInterp`: if `|y i j| ≤ B` for all `i ∈ I`,
then `|multiLipschitzInterp I hI s y L x j| ≤ B`. -/
theorem abs_multiLipschitzInterp_apply_le {l : ℕ} (I : Finset ι) (hI : I.Nonempty) (s : ι → X)
    {y : ι → Fin l → ℝ} {B : ℝ} {j : Fin l} (hy : ∀ i ∈ I, |y i j| ≤ B) (L : ℝ) (x : X) :
    |multiLipschitzInterp I hI s y L x j| ≤ B := by
  rw [multiLipschitzInterp_apply]
  exact abs_lipschitzInterp_le_of_abs_le I hI s hy L x

end RangeBounds

/-! ### Multi-Dimensional Recursive Plant Carriers and `PiLp` Equivalence -/

section PlantCarriers

/-- Noiseless multi-dimensional recursive plant output sequence `y_n = f(x_n)` in `Fin l → ℝ`
with output lag `d_y`, control lag `d_u`, and control dimension `s`. -/
noncomputable def multiNarOutput {Ω : Type*} {d_y d_u l s : ℕ}
    (f : ((Fin d_y → Fin l → ℝ) × (Fin (d_u + 1) → Fin s → ℝ)) → Fin l → ℝ)
    (y_init : ℤ → Ω → Fin l → ℝ) (u : ℤ → Ω → Fin s → ℝ) : ℕ → Ω → Fin l → ℝ
  | k, ω =>
    let y_hist : ℤ → Fin l → ℝ := fun i ↦
      if _ : 0 ≤ i then
        if _ : i.toNat < k then multiNarOutput f y_init u i.toNat ω else 0
      else y_init i ω
    let x_k : (Fin d_y → Fin l → ℝ) × (Fin (d_u + 1) → Fin s → ℝ) :=
      (fun j : Fin d_y ↦ y_hist ((k : ℤ) - d_y + j),
        fun j : Fin (d_u + 1) ↦ u ((k : ℤ) - d_u + j) ω)
    f x_k

/-- State trajectory `x_n = (y_{n - d_y}, ..., y_{n - 1}, u_{n - d_u}, ..., u_n)` associated with
the noiseless multi-dimensional plant `multiNarOutput`. -/
noncomputable def multiNarState {Ω : Type*} {d_y d_u l s : ℕ}
    (f : ((Fin d_y → Fin l → ℝ) × (Fin (d_u + 1) → Fin s → ℝ)) → Fin l → ℝ)
    (y_init : ℤ → Ω → Fin l → ℝ) (u : ℤ → Ω → Fin s → ℝ)
    (k : ℕ) (ω : Ω) : (Fin d_y → Fin l → ℝ) × (Fin (d_u + 1) → Fin s → ℝ) :=
  (fun j : Fin d_y ↦
      let i : ℤ := (k : ℤ) - d_y + j
      if 0 ≤ i then multiNarOutput f y_init u i.toNat ω else y_init i ω,
    fun j : Fin (d_u + 1) ↦ u ((k : ℤ) - d_u + j) ω)

/-- Definitional unfolding of `multiNarState`. -/
theorem multiNarState_def {Ω : Type*} {d_y d_u l s : ℕ}
    (f : ((Fin d_y → Fin l → ℝ) × (Fin (d_u + 1) → Fin s → ℝ)) → Fin l → ℝ)
    (y_init : ℤ → Ω → Fin l → ℝ) (u : ℤ → Ω → Fin s → ℝ) (k : ℕ) (ω : Ω) :
    multiNarState f y_init u k ω =
      (fun j : Fin d_y ↦
          let i : ℤ := (k : ℤ) - d_y + j
          if 0 ≤ i then multiNarOutput f y_init u i.toNat ω else y_init i ω,
        fun j : Fin (d_u + 1) ↦ u ((k : ℤ) - d_u + j) ω) := by
  rfl

/-- Recurrence identity `multiNarOutput f y_init u k ω = f (multiNarState f y_init u k ω)`. -/
@[simp, grind =]
theorem multiNarOutput_eq {Ω : Type*} {d_y d_u l s : ℕ}
    (f : ((Fin d_y → Fin l → ℝ) × (Fin (d_u + 1) → Fin s → ℝ)) → Fin l → ℝ)
    (y_init : ℤ → Ω → Fin l → ℝ) (u : ℤ → Ω → Fin s → ℝ) (k : ℕ) (ω : Ω) :
    multiNarOutput f y_init u k ω = f (multiNarState f y_init u k ω) := by
  rw [multiNarOutput]
  congr 1
  refine Prod.ext (funext fun j ↦ ?_) rfl
  dsimp only [multiNarState]
  have hj : (j : ℕ) < d_y := j.isLt
  split_ifs with h0 hlt
  · rfl
  · exfalso; omega
  · rfl

/-- Noisy multi-dimensional NARX output sequence `y_n = f(x_n) + e_n` in `Fin l → ℝ`. -/
noncomputable def multiNarxOutput {Ω : Type*} {d_y d_u l s : ℕ}
    (f : ((Fin d_y → Fin l → ℝ) × (Fin (d_u + 1) → Fin s → ℝ)) → Fin l → ℝ)
    (y_init : ℤ → Ω → Fin l → ℝ) (u : ℤ → Ω → Fin s → ℝ) (e : ℕ → Ω → Fin l → ℝ) :
    ℕ → Ω → Fin l → ℝ
  | k, ω =>
    let y_hist : ℤ → Fin l → ℝ := fun i ↦
      if _ : 0 ≤ i then
        if _ : i.toNat < k then multiNarxOutput f y_init u e i.toNat ω else 0
      else y_init i ω
    let x_k : (Fin d_y → Fin l → ℝ) × (Fin (d_u + 1) → Fin s → ℝ) :=
      (fun j : Fin d_y ↦ y_hist ((k : ℤ) - d_y + j),
        fun j : Fin (d_u + 1) ↦ u ((k : ℤ) - d_u + j) ω)
    f x_k + e k ω

/-- State trajectory `x_n = (y_{n - d_y}, ..., y_{n - 1}, u_{n - d_u}, ..., u_n)` associated with
the noisy multi-dimensional plant `multiNarxOutput`. -/
noncomputable def multiNarxState {Ω : Type*} {d_y d_u l s : ℕ}
    (f : ((Fin d_y → Fin l → ℝ) × (Fin (d_u + 1) → Fin s → ℝ)) → Fin l → ℝ)
    (y_init : ℤ → Ω → Fin l → ℝ) (u : ℤ → Ω → Fin s → ℝ) (e : ℕ → Ω → Fin l → ℝ)
    (k : ℕ) (ω : Ω) : (Fin d_y → Fin l → ℝ) × (Fin (d_u + 1) → Fin s → ℝ) :=
  (fun j : Fin d_y ↦
      let i : ℤ := (k : ℤ) - d_y + j
      if 0 ≤ i then multiNarxOutput f y_init u e i.toNat ω else y_init i ω,
    fun j : Fin (d_u + 1) ↦ u ((k : ℤ) - d_u + j) ω)

/-- Definitional unfolding of `multiNarxState`. -/
theorem multiNarxState_def {Ω : Type*} {d_y d_u l s : ℕ}
    (f : ((Fin d_y → Fin l → ℝ) × (Fin (d_u + 1) → Fin s → ℝ)) → Fin l → ℝ)
    (y_init : ℤ → Ω → Fin l → ℝ) (u : ℤ → Ω → Fin s → ℝ) (e : ℕ → Ω → Fin l → ℝ)
    (k : ℕ) (ω : Ω) :
    multiNarxState f y_init u e k ω =
      (fun j : Fin d_y ↦
          let i : ℤ := (k : ℤ) - d_y + j
          if 0 ≤ i then multiNarxOutput f y_init u e i.toNat ω else y_init i ω,
        fun j : Fin (d_u + 1) ↦ u ((k : ℤ) - d_u + j) ω) := by
  rfl

/-- Recurrence identity
`multiNarxOutput f y_init u e k ω = f (multiNarxState f y_init u e k ω) + e k ω`. -/
@[simp, grind =]
theorem multiNarxOutput_eq {Ω : Type*} {d_y d_u l s : ℕ}
    (f : ((Fin d_y → Fin l → ℝ) × (Fin (d_u + 1) → Fin s → ℝ)) → Fin l → ℝ)
    (y_init : ℤ → Ω → Fin l → ℝ) (u : ℤ → Ω → Fin s → ℝ) (e : ℕ → Ω → Fin l → ℝ)
    (k : ℕ) (ω : Ω) :
    multiNarxOutput f y_init u e k ω = f (multiNarxState f y_init u e k ω) + e k ω := by
  rw [multiNarxOutput]
  congr 1
  congr 1
  refine Prod.ext (funext fun j ↦ ?_) rfl
  dsimp only [multiNarxState]
  have hj : (j : ℕ) < d_y := j.isLt
  split_ifs with h0 hlt
  · rfl
  · exfalso; omega
  · rfl

/-- Canonical equivalence identifying the multi-dimensional plant state space
`(Fin d_y → Fin l → ℝ) × (Fin (d_u + 1) → Fin s → ℝ)` with
`PiLp p (Fin (d_y * l + (d_u + 1) * s) → ℝ)`. -/
noncomputable def multiNarPiLpEquiv (d_y d_u l s : ℕ) (p : ℝ≥0∞) :
    ((Fin d_y → Fin l → ℝ) × (Fin (d_u + 1) → Fin s → ℝ)) ≃
      PiLp p (fun _ : Fin (d_y * l + (d_u + 1) * s) ↦ ℝ) where
  toFun z := WithLp.toLp p fun k ↦
    match finSumFinEquiv.symm k with
    | Sum.inl i => let q := finProdFinEquiv.symm i; z.1 q.1 q.2
    | Sum.inr j => let q := finProdFinEquiv.symm j; z.2 q.1 q.2
  invFun v :=
    (fun a b ↦ v (finSumFinEquiv (Sum.inl (finProdFinEquiv (a, b)))),
      fun a b ↦ v (finSumFinEquiv (Sum.inr (finProdFinEquiv (a, b)))))
  left_inv z := by
    ext i j
    · simp
    · simp
  right_inv v := by
    ext k
    dsimp only [WithLp.ofLp_toLp]
    cases hk : finSumFinEquiv.symm k with
    | inl i =>
      dsimp only
      have hk' : finSumFinEquiv (Sum.inl i) = k := by
        simpa [hk] using finSumFinEquiv.apply_symm_apply k
      rw [finProdFinEquiv.apply_symm_apply, hk']
    | inr j =>
      dsimp only
      have hk' : finSumFinEquiv (Sum.inr j) = k := by
        simpa [hk] using finSumFinEquiv.apply_symm_apply k
      rw [finProdFinEquiv.apply_symm_apply, hk']

/-- Coordinate-level evaluation of `multiNarPiLpEquiv`. -/
@[simp, grind =]
theorem multiNarPiLpEquiv_apply (d_y d_u l s : ℕ) (p : ℝ≥0∞)
    (z : (Fin d_y → Fin l → ℝ) × (Fin (d_u + 1) → Fin s → ℝ))
    (k : Fin (d_y * l + (d_u + 1) * s)) :
    multiNarPiLpEquiv d_y d_u l s p z k =
      match finSumFinEquiv.symm k with
      | Sum.inl i => let q := finProdFinEquiv.symm i; z.1 q.1 q.2
      | Sum.inr j => let q := finProdFinEquiv.symm j; z.2 q.1 q.2 := by
  rfl

/-- Coordinate-level evaluation of `(multiNarPiLpEquiv d_y d_u l s p).symm`. -/
@[simp, grind =]
theorem multiNarPiLpEquiv_symm_apply (d_y d_u l s : ℕ) (p : ℝ≥0∞)
    (v : PiLp p (fun _ : Fin (d_y * l + (d_u + 1) * s) ↦ ℝ)) :
    (multiNarPiLpEquiv d_y d_u l s p).symm v =
      (fun a b ↦ v (finSumFinEquiv (Sum.inl (finProdFinEquiv (a, b)))),
        fun a b ↦ v (finSumFinEquiv (Sum.inr (finProdFinEquiv (a, b))))) := by
  rfl

/-- `multiNarPiLpEquiv` is continuous. -/
theorem continuous_multiNarPiLpEquiv (d_y d_u l s : ℕ) (p : ℝ≥0∞) :
    Continuous (multiNarPiLpEquiv d_y d_u l s p) := by
  refine (PiLp.continuous_toLp p _).comp (continuous_pi fun k ↦ ?_)
  cases hk : finSumFinEquiv.symm k with
  | inl i =>
    dsimp only
    exact (continuous_apply _).comp ((continuous_apply _).comp continuous_fst)
  | inr j =>
    dsimp only
    exact (continuous_apply _).comp ((continuous_apply _).comp continuous_snd)

/-- `(multiNarPiLpEquiv d_y d_u l s p).symm` is continuous. -/
theorem continuous_multiNarPiLpEquiv_symm (d_y d_u l s : ℕ) (p : ℝ≥0∞) :
    Continuous (multiNarPiLpEquiv d_y d_u l s p).symm := by
  refine Continuous.prodMk ?_ ?_
  · exact continuous_pi fun a ↦ continuous_pi fun b ↦ PiLp.continuous_apply p _ _
  · exact continuous_pi fun a ↦ continuous_pi fun b ↦ PiLp.continuous_apply p _ _

/-- Adaptedness of `multiNarState` and `multiNarOutput` with respect to a filtration `ℱ`. -/
theorem measurable_multiNarState_and_output {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) {d_y d_u l s : ℕ}
    {f : ((Fin d_y → Fin l → ℝ) × (Fin (d_u + 1) → Fin s → ℝ)) → Fin l → ℝ}
    (hf : Measurable f)
    {y_init : ℤ → Ω → Fin l → ℝ} (hy_meas : ∀ i : ℤ, Measurable[ℱ 0] (y_init i))
    {u : ℤ → Ω → Fin s → ℝ} (hu_meas : ∀ i : ℤ, Measurable[ℱ i.toNat] (u i)) :
    ∀ k : ℕ, Measurable[ℱ k] (multiNarState f y_init u k) ∧
      Measurable[ℱ k] (multiNarOutput f y_init u k) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have hx_meas : Measurable[ℱ k] (multiNarState f y_init u k) := by
      refine Measurable.prodMk ?_ ?_
      · refine @Measurable.of_eval _ _ _ (ℱ k) _ _ fun j ↦ ?_
        have hj : (j : ℕ) < d_y := j.isLt
        set i : ℤ := (k : ℤ) - d_y + j
        by_cases hi : 0 ≤ i
        · have hm : i.toNat < k := by dsimp [i]; omega
          have heq : (fun ω ↦ if 0 ≤ i then multiNarOutput f y_init u i.toNat ω else y_init i ω) =
              multiNarOutput f y_init u i.toNat := by
            ext ω; simp [hi]
          rw [heq]
          exact (ih i.toNat hm).2.mono (ℱ.mono (by omega)) le_rfl
        · have heq : (fun ω ↦ if 0 ≤ i then multiNarOutput f y_init u i.toNat ω else y_init i ω) =
              y_init i := by
            ext ω; simp [hi]
          rw [heq]
          exact (hy_meas i).mono (ℱ.mono (Nat.zero_le k)) le_rfl
      · refine @Measurable.of_eval _ _ _ (ℱ k) _ _ fun j ↦ ?_
        have hj : (j : ℕ) < d_u + 1 := j.isLt
        set i : ℤ := (k : ℤ) - d_u + j
        have hi_le : i.toNat ≤ k := by dsimp [i]; omega
        exact (hu_meas i).mono (ℱ.mono hi_le) le_rfl
    have hy_k : Measurable[ℱ k] (multiNarOutput f y_init u k) := by
      have heq : multiNarOutput f y_init u k = fun ω ↦ f (multiNarState f y_init u k ω) :=
        funext (multiNarOutput_eq f y_init u k)
      rw [heq]
      exact hf.comp hx_meas
    exact ⟨hx_meas, hy_k⟩

/-- Adaptedness of `multiNarxState` and `multiNarxOutput` with respect to a filtration `ℱ`. -/
theorem measurable_multiNarxState_and_output {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) {d_y d_u l s : ℕ}
    {f : ((Fin d_y → Fin l → ℝ) × (Fin (d_u + 1) → Fin s → ℝ)) → Fin l → ℝ}
    (hf : Measurable f)
    {y_init : ℤ → Ω → Fin l → ℝ} (hy_meas : ∀ i : ℤ, Measurable[ℱ 0] (y_init i))
    {u : ℤ → Ω → Fin s → ℝ} (hu_meas : ∀ i : ℤ, Measurable[ℱ i.toNat] (u i))
    {e : ℕ → Ω → Fin l → ℝ} (he_meas : ∀ k, Measurable[ℱ (k + 1)] (e k)) :
    ∀ k : ℕ, Measurable[ℱ k] (multiNarxState f y_init u e k) ∧
      Measurable[ℱ (k + 1)] (multiNarxOutput f y_init u e k) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have hx_meas : Measurable[ℱ k] (multiNarxState f y_init u e k) := by
      refine Measurable.prodMk ?_ ?_
      · refine @Measurable.of_eval _ _ _ (ℱ k) _ _ fun j ↦ ?_
        have hj : (j : ℕ) < d_y := j.isLt
        set i : ℤ := (k : ℤ) - d_y + j
        by_cases hi : 0 ≤ i
        · have hm : i.toNat < k := by dsimp [i]; omega
          have heq :
              (fun ω ↦ if 0 ≤ i then multiNarxOutput f y_init u e i.toNat ω else y_init i ω) =
                multiNarxOutput f y_init u e i.toNat := by
            ext ω; simp [hi]
          rw [heq]
          exact (ih i.toNat hm).2.mono (ℱ.mono (by omega)) le_rfl
        · have heq :
              (fun ω ↦ if 0 ≤ i then multiNarxOutput f y_init u e i.toNat ω else y_init i ω) =
                y_init i := by
            ext ω; simp [hi]
          rw [heq]
          exact (hy_meas i).mono (ℱ.mono (Nat.zero_le k)) le_rfl
      · refine @Measurable.of_eval _ _ _ (ℱ k) _ _ fun j ↦ ?_
        have hj : (j : ℕ) < d_u + 1 := j.isLt
        set i : ℤ := (k : ℤ) - d_u + j
        have hi_le : i.toNat ≤ k := by dsimp [i]; omega
        exact (hu_meas i).mono (ℱ.mono hi_le) le_rfl
    have hy_k : Measurable[ℱ (k + 1)] (multiNarxOutput f y_init u e k) := by
      have heq : multiNarxOutput f y_init u e k =
          fun ω ↦ f (multiNarxState f y_init u e k ω) + e k ω :=
        funext (multiNarxOutput_eq f y_init u e k)
      rw [heq]
      exact (hf.comp (hx_meas.mono (ℱ.mono (Nat.le_succ k)) le_rfl)).add (he_meas k)
    exact ⟨hx_meas, hy_k⟩

/-- Almost-sure confinement of `multiNarState` inside a totally bounded compact box when `f`,
`y_init`, and the control set `𝒰` are bounded. -/
theorem multiNar_exists_totallyBounded_stateSet {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {d_y d_u l s : ℕ}
    {f : ((Fin d_y → Fin l → ℝ) × (Fin (d_u + 1) → Fin s → ℝ)) → Fin l → ℝ} {Mstar M_init : ℝ}
    (hf_bdd : ∀ z, ∑ r : Fin l, |f z r| ≤ Mstar)
    {y_init : ℤ → Ω → Fin l → ℝ}
    (hy_bdd : ∀ i : ℤ, ∀ᵐ ω ∂P, ∑ r : Fin l, |y_init i ω r| ≤ M_init)
    {𝒰 : Set (Fin s → ℝ)} (h𝒰 : Bornology.IsBounded 𝒰)
    {u : ℤ → Ω → Fin s → ℝ} (hu_ae : ∀ i : ℤ, ∀ᵐ ω ∂P, u i ω ∈ 𝒰) :
    ∃ 𝓧_bnd : Set ((Fin d_y → Fin l → ℝ) × (Fin (d_u + 1) → Fin s → ℝ)),
      Bornology.IsBounded 𝓧_bnd ∧ TotallyBounded 𝓧_bnd ∧
      ∀ k, ∀ᵐ ω ∂P, multiNarState f y_init u k ω ∈ 𝓧_bnd := by
  obtain ⟨R_u, hR_u⟩ := h𝒰.subset_closedBall (0 : Fin s → ℝ)
  let B_y : ℝ := max (max M_init Mstar) 0
  let 𝓧_bnd : Set ((Fin d_y → Fin l → ℝ) × (Fin (d_u + 1) → Fin s → ℝ)) :=
    (Set.pi Set.univ fun _ : Fin d_y ↦ Set.pi Set.univ fun _ : Fin l ↦ Set.Icc (-B_y) B_y) ×ˢ
      (Set.pi Set.univ fun _ : Fin (d_u + 1) ↦ Metric.closedBall (0 : Fin s → ℝ) R_u)
  have hcomp : IsCompact 𝓧_bnd :=
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _)
  refine ⟨𝓧_bnd, hcomp.isBounded, hcomp.totallyBounded, fun k ↦ ?_⟩
  have hy_init_fin :
      ∀ᵐ ω ∂P, ∀ j : Fin d_y, ∑ r : Fin l, |y_init ((k : ℤ) - d_y + j) ω r| ≤ M_init :=
    ((Filter.eventually_all_finset (Finset.univ : Finset (Fin d_y))).mpr fun j _ ↦
      hy_bdd ((k : ℤ) - d_y + j)).mono fun _ h j ↦ h j (Finset.mem_univ j)
  have hu_fin : ∀ᵐ ω ∂P, ∀ j : Fin (d_u + 1), u ((k : ℤ) - d_u + j) ω ∈ 𝒰 :=
    ((Filter.eventually_all_finset (Finset.univ : Finset (Fin (d_u + 1)))).mpr fun j _ ↦
      hu_ae ((k : ℤ) - d_u + j)).mono fun _ h j ↦ h j (Finset.mem_univ j)
  filter_upwards [hy_init_fin, hu_fin] with ω hyiω huω
  refine ⟨fun j _ r _ ↦ ?_, fun j _ ↦ hR_u (huω j)⟩
  rw [multiNarState_def]
  dsimp only
  set i : ℤ := (k : ℤ) - d_y + j
  by_cases hi : 0 ≤ i
  · simp only [hi, ↓reduceIte, multiNarOutput_eq]
    have hcoord : |f (multiNarState f y_init u i.toNat ω) r| ≤ Mstar :=
      (Finset.single_le_sum (fun m _ ↦ abs_nonneg _) (Finset.mem_univ r)).trans (hf_bdd _)
    exact abs_le.mp (hcoord.trans ((le_max_right M_init Mstar).trans (le_max_left _ 0)))
  · simp only [hi, ↓reduceIte]
    have hcoord : |y_init i ω r| ≤ M_init :=
      (Finset.single_le_sum (fun m _ ↦ abs_nonneg _) (Finset.mem_univ r)).trans (hyiω j)
    exact abs_le.mp (hcoord.trans ((le_max_left M_init Mstar).trans (le_max_left _ 0)))

end PlantCarriers

/-! ### Multi-Dimensional Online Learning Convergence (`Corollary \ref{lem:mult online}`) -/

section MultiOnlineLearning

private lemma exists_diam_bound_multi {X : Type*} [PseudoMetricSpace X]
    {𝓧 : Set X} (htb : TotallyBounded 𝓧) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x ∈ 𝓧, ∀ y ∈ 𝓧, dist x y ≤ D := by
  by_cases h𝓧 : 𝓧.Nonempty
  · obtain ⟨x₀, hx₀⟩ := h𝓧
    obtain ⟨R, hR⟩ := htb.isBounded.subset_closedBall x₀
    have hR₀ : 0 ≤ R := dist_nonneg.trans (Metric.mem_closedBall.mp (hR hx₀))
    refine ⟨2 * R, by linarith, fun x hx y hy ↦ ?_⟩
    have hx' : dist x x₀ ≤ R := Metric.mem_closedBall.mp (hR hx)
    have hy' : dist y x₀ ≤ R := Metric.mem_closedBall.mp (hR hy)
    have htri := dist_triangle x x₀ y
    rw [dist_comm x₀ y] at htri
    linarith
  · exact ⟨0, le_rfl, fun x hx ↦ False.elim (h𝓧 ⟨x, hx⟩)⟩

private lemma indep_coord_of_indep {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (ℱ : Filtration ℕ mΩ) {l : ℕ} {e : ℕ → Ω → Fin l → ℝ}
    (he_indep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (e k) inferInstance) P)
    (j : Fin l) (k : ℕ) :
    Indep (ℱ k) (MeasurableSpace.comap (fun ω ↦ e k ω j) inferInstance) P := by
  refine indep_of_indep_of_le (he_indep k) le_rfl ?_
  change MeasurableSpace.comap ((fun v : Fin l → ℝ ↦ v j) ∘ e k) inferInstance ≤ _
  rw [← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_pi_apply j).comap_le

private lemma lipschitzOnWith_coord_of_l1 {X : Type*} [PseudoMetricSpace X] {l : ℕ}
    {f : X → Fin l → ℝ} {Lstar : ℝ≥0} {𝓧 : Set X}
    (hf : LipschitzOnWith Lstar (WithLp.toLp 1 ∘ f) 𝓧) (j : Fin l) :
    LipschitzOnWith Lstar (fun x ↦ f x j) 𝓧 := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  have hd := hf.dist_le_mul x hx y hy
  rw [Function.comp_apply, Function.comp_apply, dist_eq_norm, ← WithLp.toLp_sub,
    PiLp.norm_eq_of_L1] at hd
  simp only [Pi.sub_apply, Real.norm_eq_abs] at hd
  rw [Real.dist_eq]
  exact (Finset.single_le_sum (fun m _ ↦ abs_nonneg (f x m - f y m)) (Finset.mem_univ j)).trans hd

private lemma aestronglyMeasurable_coord_online_err {Ω X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} (ℱ : Filtration ℕ mΩ)
    {x : ℕ → Ω → X} (hx_meas : ∀ k, Measurable[ℱ k] (x k))
    {𝓧_bnd : Set X} (hx_ae : ∀ k, ∀ᵐ ω ∂P, x k ω ∈ 𝓧_bnd)
    {l : ℕ} {e : ℕ → Ω → Fin l → ℝ} (he_meas : ∀ k, Measurable[ℱ (k + 1)] (e k))
    {f : X → Fin l → ℝ} {Lstar : ℝ≥0}
    (hf : LipschitzOnWith Lstar (WithLp.toLp 1 ∘ f) 𝓧_bnd)
    (L : ℝ) (n : ℕ) (j : Fin l) :
    AEStronglyMeasurable (fun ω ↦ |f (x (n + 1) ω) j -
      multiLipschitzInterp (Finset.range (n + 1)) (rangeSucc_nonempty n)
        (fun i ↦ x i ω) (fun i r ↦ f (x i ω) r + e i ω r) L (x (n + 1) ω) j|) P := by
  obtain ⟨f_ext, hf_lip, hf_eq⟩ := (lipschitzOnWith_coord_of_l1 hf j).extend_real
  have hf_ext_m : Measurable f_ext := hf_lip.continuous.measurable
  have hx_m : ∀ k, Measurable (x k) := fun k ↦ (hx_meas k).mono (ℱ.le k) le_rfl
  have he_m : ∀ k, Measurable (fun ω ↦ e k ω j) := fun k ↦
    (measurable_pi_apply j).comp ((he_meas k).mono (ℱ.le (k + 1)) le_rfl)
  have hceil : AEMeasurable (fun ω ↦
      lipschitzCeiling (Finset.range (n + 1)) (rangeSucc_nonempty n)
        (fun i ↦ x i ω) (fun i ↦ f_ext (x i ω) + e i ω j) L (x (n + 1) ω)) P :=
    aemeasurable_finset_inf' (Finset.range (n + 1)) (rangeSucc_nonempty n) _ fun i _ ↦
      ((hf_ext_m.comp (hx_m i)).add (he_m i)).aemeasurable.add
        ((aemeasurable_const (b := L)).mul ((hx_m (n + 1)).aemeasurable.dist (hx_m i).aemeasurable))
  have hfloor : AEMeasurable (fun ω ↦
      lipschitzFloor (Finset.range (n + 1)) (rangeSucc_nonempty n)
        (fun i ↦ x i ω) (fun i ↦ f_ext (x i ω) + e i ω j) L (x (n + 1) ω)) P :=
    aemeasurable_finset_sup' (Finset.range (n + 1)) (rangeSucc_nonempty n) _ fun i _ ↦
      ((hf_ext_m.comp (hx_m i)).add (he_m i)).aemeasurable.sub
        ((aemeasurable_const (b := L)).mul ((hx_m (n + 1)).aemeasurable.dist (hx_m i).aemeasurable))
  have haem : AEMeasurable (fun ω ↦ |f_ext (x (n + 1) ω) -
      ((lipschitzCeiling (Finset.range (n + 1)) (rangeSucc_nonempty n)
          (fun i ↦ x i ω) (fun i ↦ f_ext (x i ω) + e i ω j) L (x (n + 1) ω) +
        lipschitzFloor (Finset.range (n + 1)) (rangeSucc_nonempty n)
          (fun i ↦ x i ω) (fun i ↦ f_ext (x i ω) + e i ω j) L (x (n + 1) ω)) / 2)|) P :=
    continuous_abs.measurable.comp_aemeasurable
      ((hf_ext_m.comp (hx_m (n + 1))).aemeasurable.sub ((hceil.add hfloor).div_const 2))
  refine haem.aestronglyMeasurable.congr ?_
  have hae_x : ∀ᵐ ω ∂P, ∀ i ∈ Finset.range (n + 2), x i ω ∈ 𝓧_bnd :=
    (Filter.eventually_all_finset (Finset.range (n + 2))).mpr fun i _ ↦ hx_ae i
  filter_upwards [hae_x] with ω hxω
  have hxn1 : f_ext (x (n + 1) ω) = f (x (n + 1) ω) j :=
    (hf_eq (hxω (n + 1) (Finset.mem_range.mpr (Nat.lt_succ_self _)))).symm
  have hxi : ∀ i ∈ Finset.range (n + 1), f_ext (x i ω) = f (x i ω) j := fun i hi ↦
    (hf_eq (hxω i
      (Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans (Nat.lt_succ_self _))))).symm
  have hce_eq : lipschitzCeiling (Finset.range (n + 1)) (rangeSucc_nonempty n)
      (fun i ↦ x i ω) (fun i ↦ f_ext (x i ω) + e i ω j) L (x (n + 1) ω) =
      lipschitzCeiling (Finset.range (n + 1)) (rangeSucc_nonempty n)
      (fun i ↦ x i ω) (fun i ↦ f (x i ω) j + e i ω j) L (x (n + 1) ω) := by
    rw [lipschitzCeiling_def, lipschitzCeiling_def]
    exact Finset.inf'_congr (rangeSucc_nonempty n) rfl fun i hi ↦ by rw [hxi i hi]
  have hfl_eq : lipschitzFloor (Finset.range (n + 1)) (rangeSucc_nonempty n)
      (fun i ↦ x i ω) (fun i ↦ f_ext (x i ω) + e i ω j) L (x (n + 1) ω) =
      lipschitzFloor (Finset.range (n + 1)) (rangeSucc_nonempty n)
      (fun i ↦ x i ω) (fun i ↦ f (x i ω) j + e i ω j) L (x (n + 1) ω) := by
    rw [lipschitzFloor_def, lipschitzFloor_def]
    exact Finset.sup'_congr (rangeSucc_nonempty n) rfl fun i hi ↦ by rw [hxi i hi]
  rw [multiLipschitzInterp_apply, lipschitzInterp_def, hxn1, hce_eq, hfl_eq]

private lemma integrable_coord_online_err {Ω X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} (ℱ : Filtration ℕ mΩ)
    {x : ℕ → Ω → X} (hx_meas : ∀ k, Measurable[ℱ k] (x k))
    {𝓧_bnd : Set X} (htb : TotallyBounded 𝓧_bnd) (hx_ae : ∀ k, ∀ᵐ ω ∂P, x k ω ∈ 𝓧_bnd)
    {l : ℕ} {e : ℕ → Ω → Fin l → ℝ} (he_meas : ∀ k, Measurable[ℱ (k + 1)] (e k))
    {ebar : Fin l → ℝ} (hnoise : IsMultiNoise e P ebar)
    {f : X → Fin l → ℝ} {Lstar : ℝ≥0} {L : ℝ}
    (hf : LipschitzOnWith Lstar (WithLp.toLp 1 ∘ f) 𝓧_bnd) (hL : (Lstar : ℝ) ≤ L)
    (n : ℕ) (j : Fin l) :
    Integrable (fun ω ↦ |f (x (n + 1) ω) j -
      multiLipschitzInterp (Finset.range (n + 1)) (rangeSucc_nonempty n)
        (fun i ↦ x i ω) (fun i r ↦ f (x i ω) r + e i ω r) L (x (n + 1) ω) j|) P := by
  have : IsProbabilityMeasure P := hnoise.2.1.isProbabilityMeasure
  obtain ⟨D, hD_nn, hD⟩ := exists_diam_bound_multi htb
  set K : ℝ := ebar j + ((Lstar : ℝ) + L) / 2 * D
  refine Integrable.mono' (integrable_const K)
    (aestronglyMeasurable_coord_online_err ℱ hx_meas hx_ae he_meas hf L n j) ?_
  have hae_x : ∀ᵐ ω ∂P, ∀ i ∈ Finset.range (n + 2), x i ω ∈ 𝓧_bnd :=
    (Filter.eventually_all_finset (Finset.range (n + 2))).mpr fun i _ ↦ hx_ae i
  have hae_e : ∀ᵐ ω ∂P, ∀ i ∈ Finset.range (n + 1), e i ω j ∈ Set.Icc (-ebar j) (ebar j) :=
    (Filter.eventually_all_finset (Finset.range (n + 1))).mpr fun i _ ↦ hnoise.2.2.2.1 i j
  filter_upwards [hae_x, hae_e] with ω hxω heω
  rw [Real.norm_of_nonneg (abs_nonneg _), multiLipschitzInterp_apply, abs_sub_comm]
  have hLip : ∀ u ∈ 𝓧_bnd, ∀ v ∈ 𝓧_bnd, |f u j - f v j| ≤ (Lstar : ℝ) * dist u v :=
    fun u hu v hv ↦ by
      simpa only [Real.dist_eq] using (lipschitzOnWith_coord_of_l1 hf j).dist_le_mul u hu v hv
  exact abs_lipschitzInterp_sub_le_const (Finset.range (n + 1)) (rangeSucc_nonempty n)
    hLip Lstar.coe_nonneg hL (fun i hi ↦ abs_le.mpr (heω i hi))
    (fun i hi ↦ hxω i
      (Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans (Nat.lt_succ_self _))))
    hD (hxω (n + 1) (Finset.mem_range.mpr (Nat.lt_succ_self _)))

private lemma tendsto_sum_finset_zero_multi {α : Type*} (s : Finset α) {g : α → ℕ → ℝ}
    (hg : ∀ a ∈ s, Tendsto (g a) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ a ∈ s, g a n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum : (fun n ↦ ∑ b ∈ insert a s, g b n) = fun n ↦ g a n + ∑ b ∈ s, g b n :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [hsum]
    simpa only [add_zero] using (hg a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

private lemma integrable_sum_finset_multi {Ω α : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (s : Finset α) {g : α → Ω → ℝ} (hg : ∀ a ∈ s, Integrable (g a) P) :
    Integrable (fun ω ↦ ∑ a ∈ s, g a ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum : (fun ω ↦ ∑ b ∈ insert a s, g b ω) = fun ω ↦ g a ω + ∑ b ∈ s, g b ω :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [hsum]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

private lemma integral_sum_finset_multi {Ω α : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (s : Finset α) {g : α → Ω → ℝ} (hg : ∀ a ∈ s, Integrable (g a) P) :
    (∫ ω, (∑ a ∈ s, g a ω) ∂P) = ∑ a ∈ s, ∫ ω, g a ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum : (fun ω ↦ ∑ b ∈ insert a s, g b ω) = fun ω ↦ g a ω + ∑ b ∈ s, g b ω :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [hsum, integral_add (hg a (Finset.mem_insert_self a s))
      (integrable_sum_finset_multi s fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)),
      Finset.sum_insert ha, ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb)]

/-- Integrability of the $\ell^1$ multi-dimensional online prediction error at step `n + 1`. -/
theorem integrable_multi_online_l1_error {Ω X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} (ℱ : Filtration ℕ mΩ)
    {x : ℕ → Ω → X} (hx_meas : ∀ k, Measurable[ℱ k] (x k))
    {𝓧_bnd : Set X} (htb : TotallyBounded 𝓧_bnd) (hx_ae : ∀ k, ∀ᵐ ω ∂P, x k ω ∈ 𝓧_bnd)
    {l : ℕ} {e : ℕ → Ω → Fin l → ℝ} (he_meas : ∀ k, Measurable[ℱ (k + 1)] (e k))
    {ebar : Fin l → ℝ} (hnoise : IsMultiNoise e P ebar)
    {f : X → Fin l → ℝ} {Lstar : ℝ≥0} {L : ℝ}
    (hf : LipschitzOnWith Lstar (WithLp.toLp 1 ∘ f) 𝓧_bnd) (hL : (Lstar : ℝ) ≤ L)
    (n : ℕ) :
    Integrable (fun ω ↦ ∑ j : Fin l, |f (x (n + 1) ω) j -
      multiLipschitzInterp (Finset.range (n + 1)) (rangeSucc_nonempty n)
        (fun i ↦ x i ω) (fun i r ↦ f (x i ω) r + e i ω r) L (x (n + 1) ω) j|) P :=
  integrable_sum_finset_multi Finset.univ fun j _ ↦
    integrable_coord_online_err ℱ hx_meas htb hx_ae he_meas hnoise hf hL n j

/-- Causal multi-dimensional online learning convergence in expected $\ell^1$ output norm: for an
adapted input process `x_k` a.s. inside a totally bounded set `𝓧_bnd`, `IsMultiNoise e P ebar`,
and `f : X → Fin l → ℝ` that is `Lstar`-Lipschitz with respect to the $\ell^1$ output norm on
`𝓧_bnd` (`Lstar ≤ L`), the expected $\ell^1$ one-step prediction error converges to `0`. -/
theorem multi_online_l1_convergence {Ω X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} (ℱ : Filtration ℕ mΩ)
    {x : ℕ → Ω → X} (hx_meas : ∀ k, Measurable[ℱ k] (x k))
    {𝓧_bnd : Set X} (htb : TotallyBounded 𝓧_bnd) (hx_ae : ∀ k, ∀ᵐ ω ∂P, x k ω ∈ 𝓧_bnd)
    {l : ℕ} {e : ℕ → Ω → Fin l → ℝ} (he_meas : ∀ k, Measurable[ℱ (k + 1)] (e k))
    (he_indep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (e k) inferInstance) P)
    {ebar : Fin l → ℝ} (hnoise : IsMultiNoise e P ebar)
    {f : X → Fin l → ℝ} {Lstar : ℝ≥0} {L : ℝ}
    (hf : LipschitzOnWith Lstar (WithLp.toLp 1 ∘ f) 𝓧_bnd) (hL : (Lstar : ℝ) ≤ L) :
    Tendsto (fun n ↦ ∫ ω, (∑ j : Fin l, |f (x (n + 1) ω) j -
      multiLipschitzInterp (Finset.range (n + 1)) (rangeSucc_nonempty n)
        (fun i ↦ x i ω) (fun i r ↦ f (x i ω) r + e i ω r) L (x (n + 1) ω) j|) ∂P)
      atTop (𝓝 0) := by
  have hsum_eq : ∀ n, (∫ ω, (∑ j : Fin l, |f (x (n + 1) ω) j -
      multiLipschitzInterp (Finset.range (n + 1)) (rangeSucc_nonempty n)
        (fun i ↦ x i ω) (fun i r ↦ f (x i ω) r + e i ω r) L (x (n + 1) ω) j|) ∂P) =
      ∑ j : Fin l, ∫ ω, |f (x (n + 1) ω) j -
        multiLipschitzInterp (Finset.range (n + 1)) (rangeSucc_nonempty n)
          (fun i ↦ x i ω) (fun i r ↦ f (x i ω) r + e i ω r) L (x (n + 1) ω) j| ∂P :=
    fun n ↦ integral_sum_finset_multi Finset.univ fun j _ ↦
      integrable_coord_online_err ℱ hx_meas htb hx_ae he_meas hnoise hf hL n j
  simp_rw [hsum_eq]
  refine tendsto_sum_finset_zero_multi Finset.univ fun j _ ↦ ?_
  have hm := online_moment_convergence ℱ hx_meas htb hx_ae
    (fun k ↦ (measurable_pi_apply j).comp (he_meas k))
    (indep_coord_of_indep ℱ he_indep j) (hnoise.coord j)
    (lipschitzOnWith_coord_of_l1 hf j) hL (le_rfl : 1 ≤ 1)
  simpa only [pow_one, multiLipschitzInterp_apply, Function.comp_apply] using hm

/-- Multi-dimensional online learning convergence in $\ell^1$ expectation for the noiseless
recursive plant `multiNarOutput` with bounded control set `𝒰`, `IsMultiNoise`, and bounded
`Lstar`-Lipschitz dynamics `f` (`Lstar ≤ L`). -/
theorem lem_mult_online {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (ℱ : Filtration ℕ mΩ) (d_y d_u l s : ℕ)
    {𝒰 : Set (Fin s → ℝ)} (h𝒰 : Bornology.IsBounded 𝒰)
    {u : ℤ → Ω → Fin s → ℝ} (hu_meas : ∀ i : ℤ, Measurable[ℱ i.toNat] (u i))
    (hu_ae : ∀ i : ℤ, ∀ᵐ ω ∂P, u i ω ∈ 𝒰)
    {y_init : ℤ → Ω → Fin l → ℝ} (hy_meas : ∀ i : ℤ, Measurable[ℱ 0] (y_init i))
    {M_init : ℝ} (hy_bdd : ∀ i : ℤ, ∀ᵐ ω ∂P, ∑ r : Fin l, |y_init i ω r| ≤ M_init)
    {e : ℕ → Ω → Fin l → ℝ} (he_meas : ∀ k, Measurable[ℱ (k + 1)] (e k))
    (he_indep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (e k) inferInstance) P)
    {ebar : Fin l → ℝ} (hnoise : IsMultiNoise e P ebar)
    {f : ((Fin d_y → Fin l → ℝ) × (Fin (d_u + 1) → Fin s → ℝ)) → Fin l → ℝ}
    {Lstar : ℝ≥0} {Mstar L : ℝ}
    (hf : LipschitzWith Lstar (WithLp.toLp 1 ∘ f))
    (hf_bdd : ∀ z, ∑ r : Fin l, |f z r| ≤ Mstar) (hL : (Lstar : ℝ) ≤ L) :
    Tendsto (fun n ↦ ∫ ω, (∑ j : Fin l,
      |f (multiNarState f y_init u (n + 1) ω) j -
        multiLipschitzInterp (Finset.range (n + 1)) (rangeSucc_nonempty n)
          (fun i ↦ multiNarState f y_init u i ω)
          (fun i r ↦ multiNarOutput f y_init u i ω r + e i ω r)
          L (multiNarState f y_init u (n + 1) ω) j|) ∂P)
      atTop (𝓝 0) := by
  have hf_meas : Measurable f :=
    ((PiLp.continuous_ofLp 1 _).comp hf.continuous).measurable
  have hx_meas : ∀ k, Measurable[ℱ k] (multiNarState f y_init u k) := fun k ↦
    (measurable_multiNarState_and_output ℱ hf_meas hy_meas hu_meas k).1
  obtain ⟨𝓧_bnd, -, htb, hx_ae⟩ :=
    multiNar_exists_totallyBounded_stateSet hf_bdd hy_bdd h𝒰 hu_ae
  simpa only [multiNarOutput_eq] using
    multi_online_l1_convergence ℱ hx_meas htb hx_ae he_meas he_indep hnoise
      (hf.lipschitzOnWith (s := 𝓧_bnd)) hL

private lemma piLp_norm_le_sum_abs (q : ℝ≥0∞) [Fact (1 ≤ q)] {l : ℕ} (v : Fin l → ℝ) :
    ‖WithLp.toLp q v‖ ≤ ∑ j : Fin l, |v j| := by
  have hv : WithLp.toLp q v =
      ∑ j : Fin l, v j • WithLp.toLp q (Pi.single (M := fun _ : Fin l ↦ ℝ) j 1) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hv]
  refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  have hsingle : ‖WithLp.toLp q (Pi.single (M := fun _ : Fin l ↦ ℝ) j 1)‖ ≤ 1 := by
    have h1 := PiLp.norm_single (p := q) (β := fun _ : Fin l ↦ ℝ) j (1 : ℝ)
    simp only [norm_one] at h1
    exact h1.le
  exact mul_le_of_le_one_right (abs_nonneg _) hsingle

/-- Norm-equivalence extension of `lem_mult_online` to any $\ell^q$ output norm
(`PiLp q (Fin l → ℝ)`, `1 ≤ q`). -/
theorem lem_mult_online_piLp {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (ℱ : Filtration ℕ mΩ) (d_y d_u l s : ℕ) (q : ℝ≥0∞) [Fact (1 ≤ q)]
    {𝒰 : Set (Fin s → ℝ)} (h𝒰 : Bornology.IsBounded 𝒰)
    {u : ℤ → Ω → Fin s → ℝ} (hu_meas : ∀ i : ℤ, Measurable[ℱ i.toNat] (u i))
    (hu_ae : ∀ i : ℤ, ∀ᵐ ω ∂P, u i ω ∈ 𝒰)
    {y_init : ℤ → Ω → Fin l → ℝ} (hy_meas : ∀ i : ℤ, Measurable[ℱ 0] (y_init i))
    {M_init : ℝ} (hy_bdd : ∀ i : ℤ, ∀ᵐ ω ∂P, ∑ r : Fin l, |y_init i ω r| ≤ M_init)
    {e : ℕ → Ω → Fin l → ℝ} (he_meas : ∀ k, Measurable[ℱ (k + 1)] (e k))
    (he_indep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (e k) inferInstance) P)
    {ebar : Fin l → ℝ} (hnoise : IsMultiNoise e P ebar)
    {f : ((Fin d_y → Fin l → ℝ) × (Fin (d_u + 1) → Fin s → ℝ)) → Fin l → ℝ}
    {Lstar : ℝ≥0} {Mstar L : ℝ}
    (hf : LipschitzWith Lstar (WithLp.toLp 1 ∘ f))
    (hf_bdd : ∀ z, ∑ r : Fin l, |f z r| ≤ Mstar) (hL : (Lstar : ℝ) ≤ L) :
    Tendsto (fun n ↦ ∫ ω, ‖WithLp.toLp q
      (f (multiNarState f y_init u (n + 1) ω) -
        multiLipschitzInterp (Finset.range (n + 1)) (rangeSucc_nonempty n)
          (fun i ↦ multiNarState f y_init u i ω)
          (fun i r ↦ multiNarOutput f y_init u i ω r + e i ω r)
          L (multiNarState f y_init u (n + 1) ω))‖ ∂P)
      atTop (𝓝 0) := by
  have hf_meas : Measurable f :=
    ((PiLp.continuous_ofLp 1 _).comp hf.continuous).measurable
  have hx_meas : ∀ k, Measurable[ℱ k] (multiNarState f y_init u k) := fun k ↦
    (measurable_multiNarState_and_output ℱ hf_meas hy_meas hu_meas k).1
  obtain ⟨𝓧_bnd, -, htb, hx_ae⟩ :=
    multiNar_exists_totallyBounded_stateSet hf_bdd hy_bdd h𝒰 hu_ae
  have hl1 := lem_mult_online ℱ d_y d_u l s h𝒰 hu_meas hu_ae hy_meas hy_bdd he_meas he_indep
    hnoise hf hf_bdd hL
  refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hl1
  have hint_l1 : Integrable (fun ω ↦ ∑ j : Fin l,
      |f (multiNarState f y_init u (n + 1) ω) j -
        multiLipschitzInterp (Finset.range (n + 1)) (rangeSucc_nonempty n)
          (fun i ↦ multiNarState f y_init u i ω)
          (fun i r ↦ multiNarOutput f y_init u i ω r + e i ω r)
          L (multiNarState f y_init u (n + 1) ω) j|) P := by
    simpa only [multiNarOutput_eq] using
      integrable_multi_online_l1_error ℱ hx_meas htb hx_ae he_meas hnoise
        (hf.lipschitzOnWith (s := 𝓧_bnd)) hL n
  exact integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hint_l1
    (ae_of_all _ fun ω ↦ piLp_norm_le_sum_abs q _)

/-- Multi-dimensional online learning convergence in $\ell^1$ expectation for the noisy
autoregressive plant `multiNarxOutput` (`y_n = f(x_n) + e_n`). -/
theorem lem_mult_online_noisy {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (ℱ : Filtration ℕ mΩ) (d_y d_u l s : ℕ)
    {𝒰 : Set (Fin s → ℝ)} (h𝒰 : Bornology.IsBounded 𝒰)
    {u : ℤ → Ω → Fin s → ℝ} (hu_meas : ∀ i : ℤ, Measurable[ℱ i.toNat] (u i))
    (hu_ae : ∀ i : ℤ, ∀ᵐ ω ∂P, u i ω ∈ 𝒰)
    {y_init : ℤ → Ω → Fin l → ℝ} (hy_meas : ∀ i : ℤ, Measurable[ℱ 0] (y_init i))
    {M_init : ℝ} (hy_bdd : ∀ i : ℤ, ∀ᵐ ω ∂P, ∑ r : Fin l, |y_init i ω r| ≤ M_init)
    {e : ℕ → Ω → Fin l → ℝ} (he_meas : ∀ k, Measurable[ℱ (k + 1)] (e k))
    (he_indep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (e k) inferInstance) P)
    {ebar : Fin l → ℝ} (hnoise : IsMultiNoise e P ebar)
    {f : ((Fin d_y → Fin l → ℝ) × (Fin (d_u + 1) → Fin s → ℝ)) → Fin l → ℝ}
    {Lstar : ℝ≥0} {Mstar L : ℝ}
    (hf : LipschitzWith Lstar (WithLp.toLp 1 ∘ f))
    (hf_bdd : ∀ z, ∑ r : Fin l, |f z r| ≤ Mstar) (hL : (Lstar : ℝ) ≤ L) :
    Tendsto (fun n ↦ ∫ ω, (∑ j : Fin l,
      |f (multiNarxState f y_init u e (n + 1) ω) j -
        multiLipschitzInterp (Finset.range (n + 1)) (rangeSucc_nonempty n)
          (fun i ↦ multiNarxState f y_init u e i ω)
          (fun i ↦ multiNarxOutput f y_init u e i ω)
          L (multiNarxState f y_init u e (n + 1) ω) j|) ∂P)
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hnoise.2.1.isProbabilityMeasure
  have hf_meas : Measurable f :=
    ((PiLp.continuous_ofLp 1 _).comp hf.continuous).measurable
  have hx_meas : ∀ k, Measurable[ℱ k] (multiNarxState f y_init u e k) := fun k ↦
    (measurable_multiNarxState_and_output ℱ hf_meas hy_meas hu_meas he_meas k).1
  obtain ⟨R_u, hR_u⟩ := h𝒰.subset_closedBall (0 : Fin s → ℝ)
  let B_y : ℝ := max (max M_init (Mstar + ∑ r : Fin l, ebar r)) 0
  let 𝓧_bnd : Set ((Fin d_y → Fin l → ℝ) × (Fin (d_u + 1) → Fin s → ℝ)) :=
    (Set.pi Set.univ fun _ : Fin d_y ↦ Set.pi Set.univ fun _ : Fin l ↦ Set.Icc (-B_y) B_y) ×ˢ
      (Set.pi Set.univ fun _ : Fin (d_u + 1) ↦ Metric.closedBall (0 : Fin s → ℝ) R_u)
  have hcomp : IsCompact 𝓧_bnd :=
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _)
  have hx_ae : ∀ k, ∀ᵐ ω ∂P, multiNarxState f y_init u e k ω ∈ 𝓧_bnd := fun k ↦ by
    have he_all : ∀ᵐ ω ∂P, ∀ m ∈ Finset.range k, ∀ r : Fin l,
        e m ω r ∈ Set.Icc (-ebar r) (ebar r) :=
      (Filter.eventually_all_finset (Finset.range k)).mpr fun m _ ↦
        ((Filter.eventually_all_finset (Finset.univ : Finset (Fin l))).mpr fun r _ ↦
          hnoise.2.2.2.1 m r).mono fun _ h r ↦ h r (Finset.mem_univ r)
    have hy_init_fin :
        ∀ᵐ ω ∂P, ∀ j : Fin d_y, ∑ r : Fin l, |y_init ((k : ℤ) - d_y + j) ω r| ≤ M_init :=
      ((Filter.eventually_all_finset (Finset.univ : Finset (Fin d_y))).mpr fun j _ ↦
        hy_bdd ((k : ℤ) - d_y + j)).mono fun _ h j ↦ h j (Finset.mem_univ j)
    have hu_fin : ∀ᵐ ω ∂P, ∀ j : Fin (d_u + 1), u ((k : ℤ) - d_u + j) ω ∈ 𝒰 :=
      ((Filter.eventually_all_finset (Finset.univ : Finset (Fin (d_u + 1)))).mpr fun j _ ↦
        hu_ae ((k : ℤ) - d_u + j)).mono fun _ h j ↦ h j (Finset.mem_univ j)
    filter_upwards [he_all, hy_init_fin, hu_fin] with ω heω hyiω huω
    refine ⟨fun j _ r _ ↦ ?_, fun j _ ↦ hR_u (huω j)⟩
    rw [multiNarxState_def]
    dsimp only
    have hj : (j : ℕ) < d_y := j.isLt
    set i : ℤ := (k : ℤ) - d_y + j
    by_cases hi : 0 ≤ i
    · simp only [hi, ↓reduceIte, multiNarxOutput_eq, Pi.add_apply]
      have hm : i.toNat < k := by dsimp [i]; omega
      have hfr : |f (multiNarxState f y_init u e i.toNat ω) r| ≤ Mstar :=
        (Finset.single_le_sum (fun m _ ↦ abs_nonneg _) (Finset.mem_univ r)).trans (hf_bdd _)
      have her : |e i.toNat ω r| ≤ ∑ m : Fin l, ebar m :=
        (abs_le.mpr (heω i.toNat (Finset.mem_range.mpr hm) r)).trans
          (Finset.single_le_sum (fun m _ ↦ (hnoise.1 m).le) (Finset.mem_univ r))
      have htot : |f (multiNarxState f y_init u e i.toNat ω) r + e i.toNat ω r| ≤ B_y :=
        ((abs_add_le _ _).trans (add_le_add hfr her)).trans
          ((le_max_right M_init _).trans (le_max_left _ 0))
      exact abs_le.mp htot
    · simp only [hi, ↓reduceIte]
      have hcoord : |y_init i ω r| ≤ M_init :=
        (Finset.single_le_sum (fun m _ ↦ abs_nonneg _) (Finset.mem_univ r)).trans (hyiω j)
      exact abs_le.mp (hcoord.trans ((le_max_left M_init _).trans (le_max_left _ 0)))
  have hadd : ∀ ω, (fun i ↦ multiNarxOutput f y_init u e i ω) =
      fun i r ↦ f (multiNarxState f y_init u e i ω) r + e i ω r := fun ω ↦ by
    ext i r
    simp [multiNarxOutput_eq]
  simp_rw [hadd]
  exact multi_online_l1_convergence ℱ hx_meas hcomp.totallyBounded hx_ae he_meas he_indep hnoise
    (hf.lipschitzOnWith (s := 𝓧_bnd)) hL

end MultiOnlineLearning

end Papers.arxiv_2310_07039
