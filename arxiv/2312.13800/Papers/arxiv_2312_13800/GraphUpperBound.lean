module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Kern, Leonard Pleschberger,
   "Parabolic Fractal Geometry of Stable L\'evy Processes with Drift", arXiv:2312.13800,
   https://arxiv.org/abs/2312.13800, DOI: https://doi.org/10.4171/jfg/152. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13800.Basic
public import PaperLib.Probability.LevyProcess.IsotropicStable.Covering

/-!
# Graph Upper Bounds via Parabolic Random Coverings (`arXiv:2312.13800`, Section 4)

This module formalizes Section 4 of Kern–Pleschberger (`arXiv:2312.13800v1`), establishing
almost-sure upper bounds on the Euclidean and $\alpha$-parabolic Hausdorff dimensions of the
perturbed graph $\mathcal{G}_T(X + f) = \{(t, X_t(\omega) + f(t)) : t \in T\}$ for any isotropic
$\alpha$-stable Lévy process $X$ in $\mathbb{R}^d$ ($\alpha \in (0, 2]$), any time set
$T \subseteq [0, \infty)$, and any function $f : \mathbb{R} \to \mathbb{R}^d$ (requiring no
measurability hypotheses on $T$ or $f$).

## Proof Architecture

For any exponent $\gamma \ge \alpha$ and any deterministic $\gamma$-parabolic cylinder
$\mathsf{P} = [t_0, t_0 + c] \times \prod_{i=1}^d [x_{0,i}, x_{0,i} + c^{1/\gamma}]$
($c \in (0, 1]$), clamping the base time to $s_0 = \max(t_0, 0) \ge 0$ covers
$T \cap [t_0, t_0 + c]$ within $[s_0, s_0 + c]$. Applying the Pruitt–Taylor uniform expected
cube-cover bound (`ProbabilityTheory.exists_stable_expected_cube_cover`) at side length
$c^{1/\alpha} \le c^{1/\gamma}$ and bisecting each shifted coordinate interval of width
$c^{1/\alpha} + c^{1/\gamma} \le 2 c^{1/\gamma}$ into two intervals of width $c^{1/\gamma}$
produces a random cover by at most $M(\omega) \cdot 2^d$ $\gamma$-parabolic cylinders of identical
Euclidean diameter $|\mathsf{P}|$.

Specializing this unified covering estimate to $\gamma = \alpha$ (valid for all $\alpha \in (0, 2]$)
and to $\gamma = 1$ (valid for $\alpha \in (0, 1]$, where
$\mathcal{P}^1\text{-}\dim = \dim_{\mathrm{H}}$) yields both regimes of Theorem 4.1
(`thm:dim_X+f_leq_dim_f`) and, combined with Lemma 2.3 (`general_upper_bound_hausdorff_one_le`),
Corollary 4.2 (`cor_Upper_bound`).

## Main declarations

- `Papers.arxiv_2312_13800.lintegral_parabolicHausdorffPreMeasure_graphOn_add_le`: expected
  $\gamma$-parabolic pre-measure comparison for $\gamma \ge \alpha$.
- `Papers.arxiv_2312_13800.ae_parabolicHausdorffMeasure_graphOn_add_eq_zero_of_le`: almost-sure
  null-set transfer for $\gamma$-parabolic Hausdorff measure ($\gamma \ge \alpha$).
- `Papers.arxiv_2312_13800.ae_parabolicHausdorffDim_graphOn_add_le_of_le`,
  `Papers.arxiv_2312_13800.ae_parabolicHausdorffDim_graphOn_add_le`: almost-sure parabolic
  dimension inequality $\mathcal{P}^\alpha\text{-}\dim \mathcal{G}_T(X + f) \le
  \mathcal{P}^\alpha\text{-}\dim \mathcal{G}_T(f)$ for all $\alpha \in (0, 2]$.
- `Papers.arxiv_2312_13800.ae_dimH_graphOn_add_le_of_le_one`,
  `Papers.arxiv_2312_13800.thm_dim_graphOn_add_le`: almost-sure Euclidean and parabolic graph
  dimension upper bounds for `X + f`.
- `Papers.arxiv_2312_13800.cor_graph_upper_bound_ennreal_of_le_one`,
  `Papers.arxiv_2312_13800.cor_graph_upper_bound_of_le_one`,
  `Papers.arxiv_2312_13800.cor_graph_upper_bound_ennreal_of_one_le`,
  `Papers.arxiv_2312_13800.cor_graph_upper_bound_of_one_le`,
  `Papers.arxiv_2312_13800.cor_graph_upper_bound`: Euclidean Hausdorff dimension upper bounds for
  perturbed graphs across `α ∈ (0, 1]` and `α ∈ [1, 2]`.

## Source correspondence

- `\label{thm:dim_X+f_leq_dim_f}`: `Papers.arxiv_2312_13800.ae_dimH_graphOn_add_le_of_le_one`,
  `Papers.arxiv_2312_13800.ae_parabolicHausdorffDim_graphOn_add_le`,
  `Papers.arxiv_2312_13800.thm_dim_graphOn_add_le`.
- `\label{cor_Upper_bound}`: `Papers.arxiv_2312_13800.cor_graph_upper_bound_ennreal_of_le_one`,
  `Papers.arxiv_2312_13800.cor_graph_upper_bound_of_le_one`,
  `Papers.arxiv_2312_13800.cor_graph_upper_bound_ennreal_of_one_le`,
  `Papers.arxiv_2312_13800.cor_graph_upper_bound_of_one_le`,
  `Papers.arxiv_2312_13800.cor_graph_upper_bound`.

## Formalization Notes

None (for `α > 1`, `[NeZero d]` ensures non-degenerate spatial scaling of `α`-parabolic cylinders).
-/

public section

namespace Papers.arxiv_2312_13800

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-! ### Coordinate Bisection and Single-Cylinder Random Parabolic Covers -/

/-- Spatial base point of one of the $2^d$ half-cubes obtained by shifting $x_0$ by a grid-cube
origin $z \cdot a$ and bisecting each coordinate along $m : \mathrm{Fin}\, d \to \mathrm{Bool}$
with step $w$. -/
private noncomputable def shiftedCylinderBase {d : ℕ} (a w : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (z : Fin d → ℤ) (m : Fin d → Bool) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ (z i : ℝ) * a + x₀ i + if m i then w else 0

@[simp]
private lemma shiftedCylinderBase_apply {d : ℕ} (a w : ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (z : Fin d → ℤ) (m : Fin d → Bool) (i : Fin d) :
    shiftedCylinderBase a w x₀ z m i = (z i : ℝ) * a + x₀ i + if m i then w else 0 :=
  rfl

/-- If $0 < \alpha \le \gamma$, $c \in (0, 1]$, $(t, u)$ lies in the $\gamma$-parabolic cylinder
$\mathsf{P} = [t_0, t_0 + c] \times \prod_i [x_{0,i}, x_{0,i} + c^{1/\gamma}]$, and $y$ lies in the
grid cube $\prod_i [z_i c^{1/\alpha}, (z_i + 1) c^{1/\alpha}]$, then since
$c^{1/\alpha} \le c^{1/\gamma}$ there is a half-cube choice $m : \mathrm{Fin}\, d \to \mathrm{Bool}$
placing $(t, y + u)$ in the shifted $\gamma$-parabolic cylinder at base `shiftedCylinderBase`. -/
private lemma mem_shifted_alphaParabolicCylinder {d : ℕ} {α γ t₀ c : ℝ}
    (hα0 : 0 < α) (hαγ : α ≤ γ) (hc : c ∈ Ioc 0 1) {x₀ : EuclideanSpace ℝ (Fin d)}
    {z : Fin d → ℤ} {t : ℝ} {y u : EuclideanSpace ℝ (Fin d)}
    (hu : WithLp.toLp 2 (t, u) ∈ alphaParabolicCylinder d γ t₀ c x₀)
    (hy : y ∈ closedGridCube d (c ^ (1 / α)) z) :
    ∃ m : Fin d → Bool,
      WithLp.toLp 2 (t, y + u) ∈ alphaParabolicCylinder d γ t₀ c
        (shiftedCylinderBase (c ^ (1 / α)) (c ^ (1 / γ)) x₀ z m) := by
  classical
  let a : ℝ := c ^ (1 / α)
  let w : ℝ := c ^ (1 / γ)
  have haw : a ≤ w :=
    Real.rpow_le_rpow_of_exponent_ge hc.1 hc.2 (one_div_le_one_div_of_le hα0 hαγ)
  rw [mem_alphaParabolicCylinder_iff] at hu
  rw [mem_closedGridCube_iff] at hy
  let m : Fin d → Bool := fun i ↦ decide ((z i : ℝ) * a + x₀ i + w ≤ y i + u i)
  refine ⟨m, ?_⟩
  rw [mem_alphaParabolicCylinder_iff]
  refine ⟨hu.1, fun i ↦ ?_⟩
  have hyi := hy i
  have hui := hu.2 i
  change shiftedCylinderBase a w x₀ z m i ≤ y i + u i ∧
    y i + u i ≤ shiftedCylinderBase a w x₀ z m i + w
  rw [shiftedCylinderBase_apply]
  dsimp only [m]
  by_cases hmi : (z i : ℝ) * a + x₀ i + w ≤ y i + u i
  · simp only [decide_eq_true_eq.mpr hmi, ↓reduceIte]
    exact ⟨hmi, by linarith [hyi.2, hui.2, haw]⟩
  · simp only [decide_eq_false_iff_not.mpr hmi, Bool.false_eq_true, ↓reduceIte, add_zero]
    exact ⟨by linarith [hyi.1, hui.1], by linarith [hmi]⟩

/-- Uniform single-cylinder random parabolic cover: for any $\gamma \ge \alpha$, there exists a
constant $C_{\mathrm{cov}} > 0$ depending only on $(d, \alpha, C)$ such that every deterministic
$\gamma$-parabolic cylinder
$\mathsf{P} = [t_0, t_0 + c] \times \prod_i [x_{0,i}, x_{0,i} + c^{1/\gamma}]$ ($c \in (0, 1]$)
has its lifted graph slice $\{(t, X_t(\omega) + f(t)) : t \in T,\ (t, f(t)) \in \mathsf{P}\}$
covered by $K(\omega) \le M(\omega) \cdot 2^d$ canonical $\gamma$-parabolic cylinders of exact
extended diameter $\mathrm{ediam}(\mathsf{P})$, with $\mathbb{E}[M] \le C_{\mathrm{cov}}$. -/
private lemma exists_cylinder_random_cover {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C γ : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) (hαγ : α ≤ γ)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) {T : Set ℝ} (hT0 : T ⊆ Ici 0) :
    ∃ C_cov : ℝ, 0 < C_cov ∧
      ∀ (t₀ c : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)), c ∈ Ioc 0 1 →
        ∃ (M : Ω → ℝ≥0∞) (K : Ω → ℕ)
          (Q : ∀ ω, Fin (K ω) → Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))),
          Measurable M ∧
          (∫⁻ ω, M ω ∂P ≤ ENNReal.ofReal C_cov) ∧
          (∀ ω, (K ω : ℝ≥0∞) ≤ M ω * (2 : ℝ≥0∞) ^ d) ∧
          (∀ ω j, IsAlphaParabolicCylinder d γ (Q ω j)) ∧
          (∀ ω j, Metric.ediam (Q ω j) =
            Metric.ediam (alphaParabolicCylinder d γ t₀ c x₀)) ∧
          ∀ ω t, t ∈ T →
            WithLp.toLp 2 (t, f t) ∈ alphaParabolicCylinder d γ t₀ c x₀ →
            ∃ j : Fin (K ω), WithLp.toLp 2 (t, X t ω + f t) ∈ Q ω j := by
  classical
  obtain ⟨C_cov, hC_cov_pos, hcov_pt⟩ := exists_stable_expected_cube_cover hX
  refine ⟨C_cov, hC_cov_pos, fun t₀ c x₀ hc ↦ ?_⟩
  let s₀ : ℝ := max t₀ 0
  have hs₀ : 0 ≤ s₀ := le_max_right t₀ 0
  obtain ⟨M, S, hM_meas, hM_int, hS_card, hS_cov⟩ := hcov_pt hs₀ hc.1
  let F : ∀ ω, Finset (Fin d → ℤ) := fun ω ↦ (hS_card ω).1.toFinset
  let κ : Ω → Type := fun ω ↦ ↥(F ω) × (Fin d → Bool)
  let K : Ω → ℕ := fun ω ↦ Fintype.card (κ ω)
  let e : ∀ ω, Fin (K ω) ≃ κ ω := fun ω ↦ (Fintype.equivFin (κ ω)).symm
  let Q : ∀ ω, Fin (K ω) → Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) :=
    fun ω j ↦ alphaParabolicCylinder d γ t₀ c
      (shiftedCylinderBase (c ^ (1 / α)) (c ^ (1 / γ)) x₀ (e ω j).1.1 (e ω j).2)
  refine ⟨M, K, Q, hM_meas, hM_int, fun ω ↦ ?_, fun ω j ↦ ?_, fun ω j ↦ ?_,
    fun ω t ht htf ↦ ?_⟩
  · have hcard : K ω = (F ω).card * 2 ^ d := by
      dsimp only [K, κ]
      rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool]
    have hF_ncard : (F ω).card = (S ω).ncard :=
      (Set.ncard_eq_toFinset_card (S ω) (hS_card ω).1).symm
    rw [hcard, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hF_ncard]
    gcongr
    exact (hS_card ω).2
  · exact isAlphaParabolicCylinder_alphaParabolicCylinder hc _
  · dsimp only [Q]
    rw [ediam_alphaParabolicCylinder d γ t₀ hc.1.le _,
      ediam_alphaParabolicCylinder d γ t₀ hc.1.le x₀]
  · have ht_Icc : t ∈ Icc s₀ (s₀ + c) := by
      have htf' := (mem_alphaParabolicCylinder_iff.mp htf).1
      exact ⟨max_le htf'.1 (hT0 ht), by dsimp only [s₀]; linarith [htf'.2, le_max_left t₀ 0]⟩
    have hhit := hS_cov ω t ht_Icc
    rw [mem_iUnion₂] at hhit
    obtain ⟨z, hzS, hz_cube⟩ := hhit
    obtain ⟨m, hm_mem⟩ :=
      mem_shifted_alphaParabolicCylinder hX.alpha_pos hαγ hc htf hz_cube
    have hzF : z ∈ F ω := (Set.Finite.mem_toFinset (hS_card ω).1).mpr hzS
    let p : κ ω := (⟨z, hzF⟩, m)
    refine ⟨(e ω).symm p, ?_⟩
    simpa only [Q, Equiv.apply_symm_apply, p] using hm_mem

/-- Countable-index `parabolicHausdorffPreMeasure` upper bound via `Encodable.decode₂`. -/
private lemma parabolicHausdorffPreMeasure_le_tsum_countable {ι : Type*} [Countable ι]
    (d : ℕ) (γ β δ : ℝ) {A : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))}
    (P : ι → Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))))
    (hcov : A ⊆ ⋃ i, P i) (hcyl : ∀ i, (P i).Nonempty → IsAlphaParabolicCylinder d γ (P i))
    (hdiam : ∀ i, Metric.ediam (P i) ≤ ENNReal.ofReal δ) :
    parabolicHausdorffPreMeasure d γ β δ A ≤
      ∑' i, ⨆ _ : (P i).Nonempty, Metric.ediam (P i) ^ β := by
  classical
  have : Encodable ι := Encodable.ofCountable ι
  let Q := fun n ↦ (Encodable.decode₂ ι n).elim ∅ P
  have hQ_cov : A ⊆ ⋃ n, Q n := hcov.trans <| iUnion_subset fun i _ hx ↦
    mem_iUnion.2 ⟨Encodable.encode i, by simpa [Q, Encodable.decode₂_encode] using hx⟩
  have hQ_cyl : ∀ n, (Q n).Nonempty → IsAlphaParabolicCylinder d γ (Q n) := fun n hn ↦ by
    cases h : Encodable.decode₂ ι n with
    | none => simp [Q, h] at hn
    | some i => simpa [Q, h] using hcyl i (by simpa [Q, h] using hn)
  have hQ_diam : ∀ n, Metric.ediam (Q n) ≤ ENNReal.ofReal δ := fun n ↦ by
    cases h : Encodable.decode₂ ι n with
    | none => simp [Q, h]
    | some i => simpa [Q, h] using hdiam i
  rw [parabolicHausdorffPreMeasure_def, ← tsum_decode₂_ediam_rpow β P]
  exact iInf_le_of_le Q <| iInf_le_of_le hQ_cov <| iInf_le_of_le hQ_cyl <|
    iInf_le_of_le hQ_diam le_rfl

/-! ### Measurable Pre-Measure Majorants and Measure-Zero Transfer -/

/-- For any deterministic countable $\gamma$-parabolic cover `(P k)` of `graphOn f T` at scale `δ`,
constructs a genuinely `Measurable` random variable `U : Ω → ℝ≥0∞` pointwise dominating
`parabolicHausdorffPreMeasure d γ β δ (graphOn (fun t ↦ X t ω + f t) T)` whose expectation is
at most `ENNReal.ofReal (C_cov * 2 ^ d)` times the cover cost of `(P k)`. Because `U` depends only
on the deterministic cylinders `(P k)` and `X`, this avoids any measurability assumption on `T`
or `f`. -/
private lemma exists_measurable_majorant_of_cover {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C γ : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) (hαγ : α ≤ γ)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) {T : Set ℝ} (hT0 : T ⊆ Ici 0) :
    ∃ C_cov : ℝ, 0 < C_cov ∧
      ∀ (β δ : ℝ) (P_cov : ℕ → Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))),
        graphOn f T ⊆ ⋃ k, P_cov k →
        (∀ k, (P_cov k).Nonempty → IsAlphaParabolicCylinder d γ (P_cov k)) →
        (∀ k, Metric.ediam (P_cov k) ≤ ENNReal.ofReal δ) →
        ∃ U : Ω → ℝ≥0∞,
          Measurable U ∧
          (∀ ω, parabolicHausdorffPreMeasure d γ β δ
            (graphOn (fun t ↦ X t ω + f t) T) ≤ U ω) ∧
          ∫⁻ ω, U ω ∂P ≤ ENNReal.ofReal (C_cov * (2 : ℝ) ^ d) *
            ∑' k, ⨆ _ : (P_cov k).Nonempty, Metric.ediam (P_cov k) ^ β := by
  classical
  obtain ⟨C_cov, hC_cov_pos, hcyl_cov⟩ := exists_cylinder_random_cover hX hαγ f hT0
  refine ⟨C_cov, hC_cov_pos, fun β δ P_cov hcov hcyl hdiam ↦ ?_⟩
  let w : ℕ → ℝ≥0∞ := fun k ↦ ⨆ _ : (P_cov k).Nonempty, Metric.ediam (P_cov k) ^ β
  have hpiece : ∀ k : ℕ, ∃ (M : Ω → ℝ≥0∞) (K : Ω → ℕ)
      (Q : ∀ ω, Fin (K ω) → Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)))),
      Measurable M ∧
      (∫⁻ ω, M ω ∂P ≤ ENNReal.ofReal C_cov) ∧
      (∀ ω, (K ω : ℝ≥0∞) ≤ M ω * (2 : ℝ≥0∞) ^ d) ∧
      (∀ ω j, IsAlphaParabolicCylinder d γ (Q ω j)) ∧
      (∀ ω j, Metric.ediam (Q ω j) ≤ ENNReal.ofReal δ) ∧
      (∀ ω, ∑ j : Fin (K ω), (⨆ _ : (Q ω j).Nonempty, Metric.ediam (Q ω j) ^ β) ≤
        M ω * ((2 : ℝ≥0∞) ^ d * w k)) ∧
      ∀ ω t, t ∈ T → WithLp.toLp 2 (t, f t) ∈ P_cov k →
        ∃ j : Fin (K ω), WithLp.toLp 2 (t, X t ω + f t) ∈ Q ω j := fun k ↦ by
    by_cases hk : (P_cov k).Nonempty
    · obtain ⟨t₀, c, x₀, hc, hPk⟩ := isAlphaParabolicCylinder_iff.mp (hcyl k hk)
      obtain ⟨M, K, Q, hM_m, hM_i, hK_le, hQ_cyl, hQ_ed, hQ_cov⟩ := hcyl_cov t₀ c x₀ hc
      refine ⟨M, K, Q, hM_m, hM_i, hK_le, hQ_cyl,
        fun ω j ↦ (hQ_ed ω j).trans_le (hPk ▸ hdiam k), fun ω ↦ ?_,
        fun ω t ht hmem ↦ hQ_cov ω t ht (hPk ▸ hmem)⟩
      have hwk : w k = Metric.ediam (alphaParabolicCylinder d γ t₀ c x₀) ^ β := by
        dsimp only [w]
        rw [iSup_pos hk, hPk]
      calc ∑ j : Fin (K ω), ⨆ _ : (Q ω j).Nonempty, Metric.ediam (Q ω j) ^ β
          ≤ ∑ j : Fin (K ω), Metric.ediam (Q ω j) ^ β :=
            Finset.sum_le_sum fun j _ ↦ iSup_le fun _ ↦ le_rfl
        _ = ∑ _j : Fin (K ω), w k :=
            Finset.sum_congr rfl fun j _ ↦ by rw [hQ_ed ω j, hwk]
        _ = (K ω : ℝ≥0∞) * w k := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        _ ≤ (M ω * (2 : ℝ≥0∞) ^ d) * w k := by gcongr; exact hK_le ω
        _ = M ω * ((2 : ℝ≥0∞) ^ d * w k) := mul_assoc _ _ _
    · refine ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ j ↦ Fin.elim0 j, measurable_const, by simp,
        fun _ ↦ by simp, fun _ j ↦ Fin.elim0 j, fun _ j ↦ Fin.elim0 j,
        fun _ ↦ by simp, fun _ t _ hmem ↦ False.elim (hk ⟨_, hmem⟩)⟩
  choose M K Q hM_meas hM_int hK_le hQ_cyl hQ_diam hQ_sum hQ_cov using hpiece
  let U : Ω → ℝ≥0∞ := fun ω ↦ ∑' k : ℕ, M k ω * ((2 : ℝ≥0∞) ^ d * w k)
  have hU_meas : Measurable U :=
    Measurable.tsum fun k ↦ (hM_meas k).mul_const _
  refine ⟨U, hU_meas, fun ω ↦ ?_, ?_⟩
  · let ι := Σ k : ℕ, Fin (K k ω)
    let R : ι → Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d))) := fun p ↦ Q p.1 ω p.2
    have hR_cov : graphOn (fun t ↦ X t ω + f t) T ⊆ ⋃ p : ι, R p := by
      intro q hq
      obtain ⟨ht, hsnd⟩ := mem_graphOn_iff.mp hq
      have htf_mem : WithLp.toLp 2 (q.fst, f q.fst) ∈ graphOn f T :=
        mem_graphOn_iff.mpr ⟨ht, rfl⟩
      obtain ⟨k, hk_mem⟩ := mem_iUnion.mp (hcov htf_mem)
      obtain ⟨j, hj_mem⟩ := hQ_cov k ω q.fst ht hk_mem
      have hq_eq : WithLp.toLp 2 (q.fst, X q.fst ω + f q.fst) = q :=
        WithLp.ofLp_injective 2 (Prod.ext rfl hsnd)
      rw [hq_eq] at hj_mem
      exact mem_iUnion.mpr ⟨⟨k, j⟩, hj_mem⟩
    have hpre := parabolicHausdorffPreMeasure_le_tsum_countable d γ β δ R hR_cov
      (fun p _ ↦ hQ_cyl p.1 ω p.2) (fun p ↦ hQ_diam p.1 ω p.2)
    refine hpre.trans ?_
    rw [tsum_sigma']
    refine tsum_le_tsum fun k ↦ ?_
    rw [tsum_fintype]
    exact hQ_sum k ω
  · dsimp only [U]
    rw [lintegral_tsum fun k ↦ ((hM_meas k).mul_const _).aemeasurable]
    have hconst_eq : ENNReal.ofReal C_cov * (2 : ℝ≥0∞) ^ d =
        ENNReal.ofReal (C_cov * (2 : ℝ) ^ d) := by
      rw [ENNReal.ofReal_mul hC_cov_pos.le, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
    calc ∑' k : ℕ, ∫⁻ ω, M k ω * ((2 : ℝ≥0∞) ^ d * w k) ∂P
        = ∑' k : ℕ, (∫⁻ ω, M k ω ∂P) * ((2 : ℝ≥0∞) ^ d * w k) :=
          tsum_congr fun k ↦ lintegral_mul_const _ (hM_meas k)
      _ ≤ ∑' k : ℕ, ENNReal.ofReal C_cov * ((2 : ℝ≥0∞) ^ d * w k) :=
          tsum_le_tsum fun k ↦ by gcongr; exact hM_int k
      _ = (ENNReal.ofReal C_cov * (2 : ℝ≥0∞) ^ d) * ∑' k : ℕ, w k := by
          simp_rw [← mul_assoc]
          exact ENNReal.tsum_mul_left
      _ = ENNReal.ofReal (C_cov * (2 : ℝ) ^ d) * ∑' k : ℕ, w k := by rw [hconst_eq]

/-- **Expected parabolic pre-measure bound**: for every isotropic $\alpha$-stable Lévy process $X$
and every $\gamma \ge \alpha$, there exists $C_{\mathrm{cov}} > 0$ depending only on
$(d, \alpha, C)$ such that for all $\beta, \delta \in \mathbb{R}$, $T \subseteq [0, \infty)$, and
$f : \mathbb{R} \to \mathbb{R}^d$,
$$\int_\Omega^* \mathcal{P}^\gamma\text{-}\mathcal{H}^\beta_\delta(\mathcal{G}_T(X(\omega) + f))\,
  \mathrm{d}\mathbb{P}(\omega) \le C_{\mathrm{cov}} 2^d \,
  \mathcal{P}^\gamma\text{-}\mathcal{H}^\beta_\delta(\mathcal{G}_T(f)).$$ -/
theorem lintegral_parabolicHausdorffPreMeasure_graphOn_add_le {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C γ : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) (hαγ : α ≤ γ)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) {T : Set ℝ} (hT0 : T ⊆ Ici 0) :
    ∃ C_cov : ℝ, 0 < C_cov ∧ ∀ β δ : ℝ,
      ∫⁻ ω, parabolicHausdorffPreMeasure d γ β δ (graphOn (fun t ↦ X t ω + f t) T) ∂P ≤
        ENNReal.ofReal (C_cov * (2 : ℝ) ^ d) *
          parabolicHausdorffPreMeasure d γ β δ (graphOn f T) := by
  obtain ⟨C_cov, hC_cov_pos, hmaj⟩ := exists_measurable_majorant_of_cover hX hαγ f hT0
  refine ⟨C_cov, hC_cov_pos, fun β δ ↦ ?_⟩
  let A := parabolicHausdorffPreMeasure d γ β δ (graphOn f T)
  let K_const : ℝ≥0∞ := ENNReal.ofReal (C_cov * (2 : ℝ) ^ d)
  have hK_pos : 0 < K_const := ENNReal.ofReal_pos.mpr (by positivity)
  by_cases htop : A = ⊤
  · change _ ≤ K_const * A
    rw [htop, ENNReal.mul_top hK_pos.ne']
    exact le_top
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    let η : ℝ≥0∞ := (ε : ℝ≥0∞) / K_const
    have hη_pos : 0 < η := ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' ENNReal.ofReal_ne_top
    have hlt : parabolicHausdorffPreMeasure d γ β δ (graphOn f T) < A + η :=
      ENNReal.lt_add_right htop hη_pos.ne'
    rw [parabolicHausdorffPreMeasure_def] at hlt
    simp only [iInf_lt_iff] at hlt
    obtain ⟨P_cov, hcov, hcyl, hdiam, hcost⟩ := hlt
    obtain ⟨U, _, hU_dom, hU_int⟩ := hmaj β δ P_cov hcov hcyl hdiam
    calc ∫⁻ ω, parabolicHausdorffPreMeasure d γ β δ (graphOn (fun t ↦ X t ω + f t) T) ∂P
        ≤ ∫⁻ ω, U ω ∂P := lintegral_mono hU_dom
      _ ≤ K_const * ∑' k, ⨆ _ : (P_cov k).Nonempty, Metric.ediam (P_cov k) ^ β := hU_int
      _ ≤ K_const * (A + η) := by gcongr
      _ = K_const * A + K_const * η := mul_add K_const A η
      _ ≤ K_const * A + ε := by gcongr; exact ENNReal.mul_div_le

/-- **Almost-sure null-set transfer** for $\gamma$-parabolic Hausdorff measure
($\gamma \ge \alpha$): if $\mathcal{P}^\gamma\text{-}\mathcal{H}^\beta(\mathcal{G}_T(f)) = 0$, then
almost surely $\mathcal{P}^\gamma\text{-}\mathcal{H}^\beta(\mathcal{G}_T(X(\omega) + f)) = 0$. -/
theorem ae_parabolicHausdorffMeasure_graphOn_add_eq_zero_of_le {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C γ β : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) (hαγ : α ≤ γ)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) {T : Set ℝ} (hT0 : T ⊆ Ici 0)
    (h0 : parabolicHausdorffMeasure d γ β (graphOn f T) = 0) :
    ∀ᵐ ω ∂P, parabolicHausdorffMeasure d γ β (graphOn (fun t ↦ X t ω + f t) T) = 0 := by
  obtain ⟨C_cov, hC_cov_pos, hmaj⟩ := exists_measurable_majorant_of_cover hX hαγ f hT0
  let δ : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
  have hδ_pos : ∀ m : ℕ, 0 < δ m := fun m ↦ by dsimp only [δ]; positivity
  have hpre_f_zero : ∀ m : ℕ, parabolicHausdorffPreMeasure d γ β (δ m) (graphOn f T) = 0 :=
    fun m ↦ le_antisymm
      ((le_iSup₂ (f := fun r (_ : 0 < r) ↦ parabolicHausdorffPreMeasure d γ β r (graphOn f T))
        (δ m) (hδ_pos m)).trans h0.le) bot_le
  have hscale_ae : ∀ m : ℕ, ∀ᵐ ω ∂P,
      parabolicHausdorffPreMeasure d γ β (δ m) (graphOn (fun t ↦ X t ω + f t) T) = 0 := by
    intro m
    let ε : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))
    have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ ENNReal.ofReal_pos.mpr (by positivity)
    have hex_U : ∀ n : ℕ, ∃ U : Ω → ℝ≥0∞, Measurable U ∧
        (∀ ω, parabolicHausdorffPreMeasure d γ β (δ m)
          (graphOn (fun t ↦ X t ω + f t) T) ≤ U ω) ∧
        ∫⁻ ω, U ω ∂P ≤ ENNReal.ofReal (C_cov * (2 : ℝ) ^ d) * ε n := fun n ↦ by
      have hlt : parabolicHausdorffPreMeasure d γ β (δ m) (graphOn f T) < ε n := by
        rw [hpre_f_zero m]; exact hε_pos n
      rw [parabolicHausdorffPreMeasure_def] at hlt
      simp only [iInf_lt_iff] at hlt
      obtain ⟨P_cov, hcov, hcyl, hdiam, hcost⟩ := hlt
      obtain ⟨U, hU_m, hU_dom, hU_int⟩ := hmaj β (δ m) P_cov hcov hcyl hdiam
      exact ⟨U, hU_m, hU_dom, hU_int.trans (by gcongr)⟩
    choose U hU_meas hU_dom hU_int using hex_U
    let V : Ω → ℝ≥0∞ := fun ω ↦ ⨅ n : ℕ, U n ω
    have hV_meas : Measurable V := Measurable.iInf hU_meas
    have hV_lintegral : ∫⁻ ω, V ω ∂P = 0 := by
      refine le_antisymm ?_ bot_le
      refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
      rw [zero_add]
      have hK_pos : 0 < C_cov * (2 : ℝ) ^ d := by positivity
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos (NNReal.coe_pos.mpr hη) hK_pos)
      calc ∫⁻ ω, V ω ∂P
          ≤ ∫⁻ ω, U n ω ∂P := lintegral_mono fun ω ↦ iInf_le (fun k ↦ U k ω) n
        _ ≤ ENNReal.ofReal (C_cov * (2 : ℝ) ^ d) * ε n := hU_int n
        _ = ENNReal.ofReal ((C_cov * (2 : ℝ) ^ d) * (1 / ((n : ℝ) + 1))) := by
            dsimp only [ε]
            rw [← ENNReal.ofReal_mul hK_pos.le]
        _ ≤ ENNReal.ofReal (η : ℝ) := ENNReal.ofReal_le_ofReal
            ((lt_div_iff₀' hK_pos).mp hn).le
        _ = (η : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
    have hV_ae : ∀ᵐ ω ∂P, V ω = 0 := (lintegral_eq_zero_iff hV_meas).mp hV_lintegral
    filter_upwards [hV_ae] with ω hV0
    exact le_antisymm ((le_iInf fun n ↦ hU_dom n ω).trans hV0.le) bot_le
  filter_upwards [ae_all_iff.mpr hscale_ae] with ω hω
  rw [parabolicHausdorffMeasure_def]
  refine le_antisymm (iSup₂_le fun r hr ↦ ?_) bot_le
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr
  exact (parabolicHausdorffPreMeasure_anti d γ β hm.le _).trans (hω m).le

/-! ### Section 4 Main Theorems: Parabolic and Euclidean Graph Dimension Upper Bounds -/

/-- **Unified parabolic Hausdorff dimension upper bound** for all $\gamma \ge \alpha$:
almost surely,
$\mathcal{P}^\gamma\text{-}\dim \mathcal{G}_T(X(\omega) + f) \le
\mathcal{P}^\gamma\text{-}\dim \mathcal{G}_T(f)$. -/
theorem ae_parabolicHausdorffDim_graphOn_add_le_of_le {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C γ : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) (hαγ : α ≤ γ)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) {T : Set ℝ} (hT0 : T ⊆ Ici 0) :
    ∀ᵐ ω ∂P, parabolicHausdorffDim d γ (graphOn (fun t ↦ X t ω + f t) T) ≤
      parabolicHausdorffDim d γ (graphOn f T) := by
  have hγ_pos : 0 < γ := hX.alpha_pos.trans_le hαγ
  have htop : parabolicHausdorffDim d γ (graphOn f T) ≠ ⊤ :=
    parabolicHausdorffDim_ne_top hγ_pos (graphOn f T)
  let φ : ℝ := (parabolicHausdorffDim d γ (graphOn f T)).toReal
  have hφ_nn : 0 ≤ φ := ENNReal.toReal_nonneg
  have hφ_eq : parabolicHausdorffDim d γ (graphOn f T) = ENNReal.ofReal φ :=
    (ENNReal.ofReal_toReal htop).symm
  let β : ℕ → ℝ := fun n ↦ φ + 1 / ((n : ℝ) + 1)
  have hβ_ae : ∀ n : ℕ, ∀ᵐ ω ∂P,
      parabolicHausdorffMeasure d γ (β n) (graphOn (fun t ↦ X t ω + f t) T) = 0 := fun n ↦ by
    have hβ_pos : 0 < β n := by dsimp only [β]; positivity
    have hdim_lt : parabolicHausdorffDim d γ (graphOn f T) < ENNReal.ofReal (β n) := by
      rw [hφ_eq, ENNReal.ofReal_lt_ofReal_iff hβ_pos]
      dsimp only [β]
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    exact ae_parabolicHausdorffMeasure_graphOn_add_eq_zero_of_le hX hαγ f hT0
      (parabolicHausdorffMeasure_of_dim_lt_ofReal hβ_pos.le hdim_lt)
  filter_upwards [ae_all_iff.mpr hβ_ae] with ω hω
  rw [hφ_eq]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (NNReal.coe_pos.mpr hε)
  have hβ_nn : 0 ≤ β n := by dsimp only [β]; positivity
  calc parabolicHausdorffDim d γ (graphOn (fun t ↦ X t ω + f t) T)
      ≤ ENNReal.ofReal (β n) :=
        parabolicHausdorffDim_le_ofReal_of_measure_eq_zero hβ_nn (hω n)
    _ = ENNReal.ofReal φ + ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
        dsimp only [β]
        exact ENNReal.ofReal_add hφ_nn (by positivity)
    _ ≤ ENNReal.ofReal φ + ENNReal.ofReal (ε : ℝ) := by gcongr
    _ = ENNReal.ofReal φ + (ε : ℝ≥0∞) := by rw [ENNReal.ofReal_coe_nnreal]

/-- Parabolic Hausdorff dimension upper bound across the full stability range $\alpha \in (0, 2]$:
for any set $T \subseteq [0, \infty)$ and any function $f : \mathbb{R} \to \mathbb{R}^d$, almost
surely
$$\mathcal{P}^\alpha\text{-}\dim \mathcal{G}_T(X(\omega) + f) \le
  \mathcal{P}^\alpha\text{-}\dim \mathcal{G}_T(f).$$ -/
theorem ae_parabolicHausdorffDim_graphOn_add_le {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) {T : Set ℝ} (hT0 : T ⊆ Ici 0) :
    ∀ᵐ ω ∂P, parabolicHausdorffDim d α (graphOn (fun t ↦ X t ω + f t) T) ≤
      parabolicHausdorffDim d α (graphOn f T) :=
  ae_parabolicHausdorffDim_graphOn_add_le_of_le hX le_rfl f hT0

/-- Euclidean graph Hausdorff dimension upper bound in the regime $\alpha \in (0, 1]$: for any set
$T \subseteq [0, \infty)$, any $\alpha \in (0, 1]$, and any function
$f : \mathbb{R} \to \mathbb{R}^d$, almost surely
$$\dim_{\mathrm{H}} \mathcal{G}_T(X(\omega) + f) \le \dim_{\mathrm{H}} \mathcal{G}_T(f).$$ -/
theorem ae_dimH_graphOn_add_le_of_le_one {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) (hα1 : α ≤ 1)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) {T : Set ℝ} (hT0 : T ⊆ Ici 0) :
    ∀ᵐ ω ∂P, dimH (graphOn (fun t ↦ X t ω + f t) T) ≤ dimH (graphOn f T) := by
  filter_upwards [ae_parabolicHausdorffDim_graphOn_add_le_of_le hX hα1 f hT0] with ω hω
  simpa only [parabolicHausdorffDim_one_eq_dimH] using hω

/-- Combined graph dimension upper bound for an isotropic $\alpha$-stable Lévy process $X$ in
$\mathbb{R}^d$ ($\alpha \in (0, 2]$), any time set $T \subseteq [0, \infty)$, and any drift
function $f : \mathbb{R} \to \mathbb{R}^d$:
- if $\alpha \in (0, 1]$, then $\mathbb{P}$-almost surely
  $\dim_{\mathrm{H}} \mathcal{G}_T(X + f) \le \dim_{\mathrm{H}} \mathcal{G}_T(f) =
  \mathcal{P}^1\text{-}\dim \mathcal{G}_T(f)$;
- if $\alpha \in [1, 2]$, then $\mathbb{P}$-almost surely
  $\mathcal{P}^\alpha\text{-}\dim \mathcal{G}_T(X + f) \le
  \mathcal{P}^\alpha\text{-}\dim \mathcal{G}_T(f)$. -/
theorem thm_dim_graphOn_add_le {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) {T : Set ℝ} (hT0 : T ⊆ Ici 0) :
    (α ≤ 1 → ∀ᵐ ω ∂P,
      dimH (graphOn (fun t ↦ X t ω + f t) T) ≤ dimH (graphOn f T) ∧
        dimH (graphOn f T) = parabolicHausdorffDim d 1 (graphOn f T)) ∧
    (1 ≤ α → ∀ᵐ ω ∂P,
      parabolicHausdorffDim d α (graphOn (fun t ↦ X t ω + f t) T) ≤
        parabolicHausdorffDim d α (graphOn f T)) :=
  ⟨fun hα1 ↦ (ae_dimH_graphOn_add_le_of_le_one hX hα1 f hT0).mono fun _ hω ↦
      ⟨hω, (parabolicHausdorffDim_one_eq_dimH d (graphOn f T)).symm⟩,
    fun _ ↦ ae_parabolicHausdorffDim_graphOn_add_le hX f hT0⟩

/-! ### Euclidean Hausdorff Dimension Upper Bounds for Perturbed Graphs -/

/-- Extended-real Euclidean graph dimension upper bound in the regime $\alpha \in (0, 1]$: for any
$T \subseteq [0, \infty)$ and $f : \mathbb{R} \to \mathbb{R}^d$, almost surely
$\dim_{\mathrm{H}} \mathcal{G}_T(X + f) \le \mathcal{P}^1\text{-}\dim \mathcal{G}_T(f)$. -/
theorem cor_graph_upper_bound_ennreal_of_le_one {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) (hα1 : α ≤ 1)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) {T : Set ℝ} (hT0 : T ⊆ Ici 0) :
    ∀ᵐ ω ∂P, dimH (graphOn (fun t ↦ X t ω + f t) T) ≤ parabolicHausdorffDim d 1 (graphOn f T) :=
  ae_parabolicHausdorffDim_graphOn_add_le_of_le hX hα1 f hT0 |>.mono fun _ hω ↦ by
    rwa [parabolicHausdorffDim_one_eq_dimH] at hω

/-- Real-valued Euclidean graph dimension upper bound in the regime $\alpha \in (0, 1]$: for any
$T \subseteq [0, \infty)$ and $f : \mathbb{R} \to \mathbb{R}^d$, almost surely
$(\dim_{\mathrm{H}} \mathcal{G}_T(X + f)).\mathrm{toReal} \le
(\mathcal{P}^1\text{-}\dim \mathcal{G}_T(f)).\mathrm{toReal}$. -/
theorem cor_graph_upper_bound_of_le_one {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) (hα1 : α ≤ 1)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) {T : Set ℝ} (hT0 : T ⊆ Ici 0) :
    ∀ᵐ ω ∂P, (dimH (graphOn (fun t ↦ X t ω + f t) T)).toReal ≤
      (parabolicHausdorffDim d 1 (graphOn f T)).toReal := by
  have htop := parabolicHausdorffDim_ne_top zero_lt_one (graphOn f T)
  filter_upwards [cor_graph_upper_bound_ennreal_of_le_one hX hα1 f hT0] with ω hω
  exact ENNReal.toReal_mono htop hω

/-- Extended-real Euclidean graph dimension upper bound in the regime $\alpha \in [1, 2]$ for
$d \ge 1$ (`[NeZero d]`): for any $T \subseteq [0, \infty)$ and $f : \mathbb{R} \to \mathbb{R}^d$,
almost surely
$$\dim_{\mathrm{H}} \mathcal{G}_T(X + f) \le \min\!\Big(\varphi_\alpha,\
  \tfrac{1}{\alpha}\varphi_\alpha + \big(1 - \tfrac{1}{\alpha}\big) d\Big)$$
where $\varphi_\alpha = \mathcal{P}^\alpha\text{-}\dim \mathcal{G}_T(f)$. -/
theorem cor_graph_upper_bound_ennreal_of_one_le {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} [NeZero d] {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) (hα1 : 1 ≤ α)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) {T : Set ℝ} (hT0 : T ⊆ Ici 0) :
    ∀ᵐ ω ∂P, dimH (graphOn (fun t ↦ X t ω + f t) T) ≤
      min (parabolicHausdorffDim d α (graphOn f T))
        (ENNReal.ofReal (1 / α) * parabolicHausdorffDim d α (graphOn f T) +
          ENNReal.ofReal ((1 - 1 / α) * d)) := by
  filter_upwards [ae_parabolicHausdorffDim_graphOn_add_le hX f hT0] with ω hω
  refine le_min ((dimH_le_parabolicHausdorffDim d α _).trans hω) ?_
  refine (dimH_le_of_one_le hα1 _).trans ?_
  gcongr

/-- Real-valued Euclidean graph dimension upper bound in the regime $\alpha \in [1, 2]$ for
$d \ge 1$ (`[NeZero d]`): for any $T \subseteq [0, \infty)$ and $f : \mathbb{R} \to \mathbb{R}^d$,
almost surely
$$(\dim_{\mathrm{H}} \mathcal{G}_T(X + f)).\mathrm{toReal} \le \min\!\Big(\varphi_\alpha,\
  \tfrac{1}{\alpha}\varphi_\alpha + \big(1 - \tfrac{1}{\alpha}\big) d\Big)$$
where $\varphi_\alpha = (\mathcal{P}^\alpha\text{-}\dim \mathcal{G}_T(f)).\mathrm{toReal}$. -/
theorem cor_graph_upper_bound_of_one_le {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} [NeZero d] {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C) (hα1 : 1 ≤ α)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) {T : Set ℝ} (hT0 : T ⊆ Ici 0) :
    ∀ᵐ ω ∂P, (dimH (graphOn (fun t ↦ X t ω + f t) T)).toReal ≤
      min (parabolicHausdorffDim d α (graphOn f T)).toReal
        ((1 / α) * (parabolicHausdorffDim d α (graphOn f T)).toReal + (1 - 1 / α) * d) := by
  have htop := parabolicHausdorffDim_ne_top hX.alpha_pos (graphOn f T)
  have h1α : 0 ≤ 1 / α := one_div_nonneg.mpr hX.alpha_pos.le
  filter_upwards [ae_parabolicHausdorffDim_graphOn_add_le hX f hT0] with ω hω
  have hle_toReal : (parabolicHausdorffDim d α (graphOn (fun t ↦ X t ω + f t) T)).toReal ≤
      (parabolicHausdorffDim d α (graphOn f T)).toReal :=
    ENNReal.toReal_mono htop hω
  exact ((general_upper_bound_hausdorff_one_le hα1 _).1).trans (min_le_min hle_toReal (by gcongr))

/-- Combined real-valued Euclidean Hausdorff dimension upper bound for the perturbed graph
$\mathcal{G}_T(X + f)$ ($d \ge 1$, $\alpha \in (0, 2]$, $T \subseteq [0, \infty)$,
$f : \mathbb{R} \to \mathbb{R}^d$,
$\varphi_\alpha = (\mathcal{P}^\alpha\text{-}\dim \mathcal{G}_T(f)).\mathrm{toReal}$):
- for $\alpha \in (0, 1]$, $(\dim_{\mathrm{H}} \mathcal{G}_T(X + f)).\mathrm{toReal} \le \varphi_1$;
- for $\alpha \in [1, 2]$, $(\dim_{\mathrm{H}} \mathcal{G}_T(X + f)).\mathrm{toReal} \le
  \min\!\big(\varphi_\alpha,\ \frac{1}{\alpha}\varphi_\alpha + (1 - \frac{1}{\alpha}) d\big)$. -/
theorem cor_graph_upper_bound {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} [NeZero d] {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {α C : ℝ}
    (hX : IsIsotropicStableLevyProcess P X α C)
    (f : ℝ → EuclideanSpace ℝ (Fin d)) {T : Set ℝ} (hT0 : T ⊆ Ici 0) :
    (α ≤ 1 → ∀ᵐ ω ∂P,
      (dimH (graphOn (fun t ↦ X t ω + f t) T)).toReal ≤
        (parabolicHausdorffDim d 1 (graphOn f T)).toReal) ∧
    (1 ≤ α → ∀ᵐ ω ∂P,
      (dimH (graphOn (fun t ↦ X t ω + f t) T)).toReal ≤
        min (parabolicHausdorffDim d α (graphOn f T)).toReal
          ((1 / α) * (parabolicHausdorffDim d α (graphOn f T)).toReal + (1 - 1 / α) * d)) :=
  ⟨fun hα1 ↦ cor_graph_upper_bound_of_le_one hX hα1 f hT0,
    fun hα1 ↦ cor_graph_upper_bound_of_one_le hX hα1 f hT0⟩

/-! ### Intended-Domain Non-Vacuity Witness -/

/-- Non-vacuity check on the canonical multidimensional isotropic $\alpha$-stable Lévy process
`canonicalStableProcess d α` ($d \ge 1$, $\alpha \in (0, 2]$) over $T = [0, 1]$, confirming that
all hypotheses of `thm_dim_graphOn_add_le` and `cor_graph_upper_bound` are jointly inhabited on a
nontrivial probability space. -/
theorem canonicalStableProcess_graphOn_upper_bound_witness (d : ℕ) [NeZero d] {α : ℝ}
    (hα0 : 0 < α) (hα2 : α ≤ 2) (f : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsProbabilityMeasure (stablePathMeasure d α 0) ∧
    (∀ᵐ ω ∂(stablePathMeasure d α 0),
      parabolicHausdorffDim d α
          (graphOn (fun t ↦ canonicalStableProcess d α t ω + f t) (Icc 0 1)) ≤
        parabolicHausdorffDim d α (graphOn f (Icc 0 1))) ∧
    ((α ≤ 1 → ∀ᵐ ω ∂(stablePathMeasure d α 0),
        (dimH (graphOn (fun t ↦ canonicalStableProcess d α t ω + f t) (Icc 0 1))).toReal ≤
          (parabolicHausdorffDim d 1 (graphOn f (Icc 0 1))).toReal) ∧
      (1 ≤ α → ∀ᵐ ω ∂(stablePathMeasure d α 0),
        (dimH (graphOn (fun t ↦ canonicalStableProcess d α t ω + f t) (Icc 0 1))).toReal ≤
          min (parabolicHausdorffDim d α (graphOn f (Icc 0 1))).toReal
            ((1 / α) * (parabolicHausdorffDim d α (graphOn f (Icc 0 1))).toReal +
              (1 - 1 / α) * d))) := by
  have hX := isIsotropicStableLevyProcess_canonicalStableProcess (d := d) hα0 hα2
  have hT0 : Icc (0 : ℝ) 1 ⊆ Ici 0 := fun _ ht ↦ ht.1
  exact ⟨hX.isLevyProcess.isProbabilityMeasure,
    ae_parabolicHausdorffDim_graphOn_add_le hX f hT0,
    cor_graph_upper_bound hX f hT0⟩

end Papers.arxiv_2312_13800
