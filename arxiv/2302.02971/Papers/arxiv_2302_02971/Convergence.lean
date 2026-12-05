module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bryn Elesedy, Marcus Hutter, "U-Clip:
   On-Average Unbiased Stochastic Gradient Clipping", arXiv:2302.02971 (v1),
   https://arxiv.org/abs/2302.02971. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_02971.CarryBounds
public import Papers.arxiv_2302_02971.GradientTransformation

/-!
# Expected Average Regret Convergence Bounds for U-Clip (`arXiv:2302.02971v1`)

Multi-dimensional expected carry bounds and `O(T⁻¹/²)` expected average regret bounds for
component-wise and adaptive variance-proxy U-Clip SGD, together with a concrete 2D intended-domain
joint non-vacuity witness for *U-Clip: On-Average Unbiased Stochastic Gradient Clipping* by Bryn
Elesedy and Marcus Hutter (`arXiv:2302.02971v1`).

## Main declarations

- **Adaptedness, integrability & multi-dimensional carry bounds**:
  `Papers.«arxiv-2302.02971».stronglyMeasurable_uClipCarry`,
  `Papers.«arxiv-2302.02971».stronglyMeasurable_uClipSGD_iterate`,
  `Papers.«arxiv-2302.02971».integrable_norm_uClipCarry`,
  `Papers.«arxiv-2302.02971».uClipCarry_bounded_expectation_le`,
  `Papers.«arxiv-2302.02971».uClipCarry_adaptive_expectation_le`.
- **Main regret convergence theorems**:
  `Papers.«arxiv-2302.02971».thm_uclip_convergence` (Theorem B.1, `thm:uclip-convergence`),
  `Papers.«arxiv-2302.02971».thm_uclip_convergence_simple` (Theorem 2.1,
  `thm:uclip-convergence-simple`),
  `Papers.«arxiv-2302.02971».thm_adaptive_clipping` (Theorem 2.2, `thm:adaptive-clipping`).
- **Joint non-vacuity witness**:
  `Papers.«arxiv-2302.02971».exists_uClip_convergence_witness`.

## Source correspondence

- Theorem B.1 `\label{thm:uclip-convergence}` (`main.tex:1175-1231`):
  `uClipCarry_bounded_expectation_le`, `thm_uclip_convergence`.
- Theorem 2.1 `\label{thm:uclip-convergence-simple}` (`main.tex:453-474`):
  `thm_uclip_convergence_simple`.
- Theorem 2.2 `\label{thm:adaptive-clipping}` (`main.tex:504-534`):
  `uClipCarry_adaptive_expectation_le`, `thm_adaptive_clipping`.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_02971

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace NNReal ENNReal Topology

/-! ### 1. Euclidean norm, measurability, coordinate conditional expectation, and integrability -/

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) : ∑ i ∈ s, a i ^ 2 ≤ (∑ i ∈ s, a i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have hx0 : 0 ≤ a x := ha x (Finset.mem_insert_self x s)
    have hs0 : 0 ≤ ∑ i ∈ s, a i :=
      Finset.sum_nonneg fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hx, Finset.sum_insert hx, add_sq]
    have hih := ih fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma norm_euclidean_le_sum_abs {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ≤ ∑ i : Fin d, |v i| := by
  have hsum_nn : 0 ≤ ∑ i : Fin d, |v i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [← sq_le_sq₀ (norm_nonneg _) hsum_nn, EuclideanSpace.real_norm_sq_eq]
  simpa only [sq_abs] using
    sum_sq_le_sq_sum_of_nonneg Finset.univ (a := fun i : Fin d ↦ |v i|) fun _ _ ↦ abs_nonneg _

private lemma ae_ball_finset_conv {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (s : Finset ι)
    {p : ι → Ω → Prop} (h : ∀ i ∈ s, ∀ᵐ ω ∂μ, p i ω) : ∀ᵐ ω ∂μ, ∀ i ∈ s, p i ω := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Eventually.of_forall fun _ _ hi ↦ (Finset.notMem_empty _ hi).elim
  | insert a s _ ih =>
    filter_upwards [h a (Finset.mem_insert_self a s),
      ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)] with ω haω hsω i hi
    exact (Finset.mem_insert.mp hi).elim (fun hia ↦ hia ▸ haω) (hsω i)

private lemma integrable_and_integral_sum_conv {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ ∧
      (∫ ω, ∑ i ∈ s, f i ω ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int := hf a (Finset.mem_insert_self a s)
    obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    exact ⟨ha_int.add hs_int, by rw [integral_add ha_int hs_int, hs_eq]⟩

private lemma stronglyMeasurable_coord_eval {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    {x : Ω → EuclideanSpace ℝ (Fin d)} (hx : StronglyMeasurable[m] x) (i : Fin d) :
    StronglyMeasurable[m] (fun ω ↦ x ω i) := by
  let : MeasurableSpace Ω := m
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single i 1)
  have hL : ∀ v : EuclideanSpace ℝ (Fin d), L v = v i := fun v ↦ by
    dsimp [L]; rw [EuclideanSpace.inner_single_left]; simp
  simpa only [Function.comp_apply, hL] using L.continuous.comp_stronglyMeasurable hx

private lemma stronglyMeasurable_toLp_of_coord {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    {f : Fin d → Ω → ℝ} (hf : ∀ i : Fin d, StronglyMeasurable[m] (f i)) :
    StronglyMeasurable[m] (fun ω ↦ WithLp.toLp 2 fun i : Fin d ↦ f i ω) := by
  have hpi : @StronglyMeasurable Ω (Fin d → ℝ) _ m (fun ω i ↦ f i ω) :=
    (@measurable_pi_iff Ω (Fin d) (fun _ ↦ ℝ) m _ (fun ω i ↦ f i ω)).mpr
      (fun i ↦ (hf i).measurable) |>.stronglyMeasurable
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp_stronglyMeasurable hpi

private lemma stronglyMeasurable_coordClip_conv {Ω : Type*} {m : MeasurableSpace Ω} {x γ : Ω → ℝ}
    (hx : StronglyMeasurable[m] x) (hγ : StronglyMeasurable[m] γ) :
    StronglyMeasurable[m] (fun ω ↦ coordClip (x ω) (γ ω)) := by
  let : MeasurableSpace Ω := m
  have h1 : StronglyMeasurable fun ω ↦ min (x ω) (γ ω) := hx.inf hγ
  have h2 : StronglyMeasurable fun ω ↦ max (min (x ω) (γ ω)) (-γ ω) := h1.sup hγ.neg
  simpa only [coordClip_def] using h2

private lemma stronglyMeasurable_vecCoordClip {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    {x γ : Ω → EuclideanSpace ℝ (Fin d)} (hx : StronglyMeasurable[m] x)
    (hγ : StronglyMeasurable[m] γ) :
    StronglyMeasurable[m] (fun ω ↦ vecCoordClip (x ω) (γ ω)) := by
  have heq : (fun ω ↦ vecCoordClip (x ω) (γ ω)) =
      fun ω ↦ WithLp.toLp 2 fun i : Fin d ↦ coordClip (x ω i) (γ ω i) := by
    ext ω i; exact vecCoordClip_apply (x ω) (γ ω) i
  rw [heq]
  exact stronglyMeasurable_toLp_of_coord fun i ↦
    stronglyMeasurable_coordClip_conv (stronglyMeasurable_coord_eval hx i)
      (stronglyMeasurable_coord_eval hγ i)

/-- Adaptedness of the vector U-Clip carry buffer `Δ_t` to the filtration `ℱ_t`. -/
theorem stronglyMeasurable_uClipCarry {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℕ mΩ} {d : ℕ} {g γ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ s, StronglyMeasurable[ℱ (s + 1)] (g s))
    (hγ : ∀ s, 1 ≤ s → StronglyMeasurable[ℱ s] (γ s)) :
    ∀ t, StronglyMeasurable[ℱ t] (fun ω ↦ uClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) t)
  | 0 => by simpa using (@stronglyMeasurable_const Ω (EuclideanSpace ℝ (Fin d)) (ℱ 0) _ 0)
  | 1 => by simpa using (@stronglyMeasurable_const Ω (EuclideanSpace ℝ (Fin d)) (ℱ 1) _ 0)
  | t + 2 => by
    have ih := (stronglyMeasurable_uClipCarry hg hγ (t + 1)).mono (ℱ.mono (Nat.le_succ _))
    have hγ1 := (hγ (t + 1) (by omega)).mono (ℱ.mono (Nat.le_succ _))
    let : MeasurableSpace Ω := ℱ (t + 2)
    have hsum : StronglyMeasurable fun ω ↦
        g (t + 1) ω + uClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) (t + 1) := (hg (t + 1)).add ih
    have hstep : (fun ω ↦ uClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) (t + 2)) =
        fun ω ↦ (g (t + 1) ω + uClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) (t + 1)) -
          vecCoordClip (g (t + 1) ω + uClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) (t + 1))
            (γ (t + 1) ω) := by
      ext ω; rw [uClipCarry_succ _ _ (t := t + 1) (by omega), uClipUpdate_def]
    rw [hstep]; exact hsum.sub (stronglyMeasurable_vecCoordClip hsum hγ1)

private lemma stronglyMeasurable_uClipUpdate {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℕ mΩ} {d : ℕ} {g γ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hg : ∀ s, StronglyMeasurable[ℱ (s + 1)] (g s))
    (hγ : ∀ s, 1 ≤ s → StronglyMeasurable[ℱ s] (γ s)) {t : ℕ} (ht : 1 ≤ t) :
    StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ uClipUpdate (fun s ↦ g s ω) (fun s ↦ γ s ω) t) := by
  have hΔ := (stronglyMeasurable_uClipCarry hg hγ t).mono (ℱ.mono (Nat.le_succ _))
  have hγt := (hγ t ht).mono (ℱ.mono (Nat.le_succ _))
  let : MeasurableSpace Ω := ℱ (t + 1)
  have hsum : StronglyMeasurable fun ω ↦
      g t ω + uClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) t := (hg t).add hΔ
  simpa only [uClipUpdate_def] using stronglyMeasurable_vecCoordClip hsum hγt

/-- Adaptedness of U-Clip SGD iterates `x_t` (`1 ≤ t ≤ T + 1`) when `x_1 = x₁` and
`x_{t+1} = x_t - η • u_t`. -/
theorem stronglyMeasurable_uClipSGD_iterate {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℕ mΩ} {d : ℕ} {x g γ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x₁ : EuclideanSpace ℝ (Fin d)} {η : ℝ} {T : ℕ}
    (hx₁ : ∀ ω, x 1 ω = x₁)
    (hx_step : ∀ ω, ∀ t ∈ Finset.Icc 1 T,
      x (t + 1) ω = x t ω - η • uClipUpdate (fun s ↦ g s ω) (fun s ↦ γ s ω) t)
    (hg : ∀ s, StronglyMeasurable[ℱ (s + 1)] (g s))
    (hγ : ∀ s, 1 ≤ s → StronglyMeasurable[ℱ s] (γ s)) :
    ∀ t ∈ Finset.Icc 1 (T + 1), StronglyMeasurable[ℱ t] (x t) := by
  intro t ht
  obtain ⟨ht1, htT⟩ := Finset.mem_Icc.mp ht
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht1
  induction k with
  | zero =>
    have hx1' : x 1 = fun _ ↦ x₁ := funext hx₁
    rw [hx1']; exact @stronglyMeasurable_const Ω _ (ℱ 1) _ x₁
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := by omega
    have hkT : k + 1 ≤ T := by omega
    have ih' : StronglyMeasurable[ℱ (k + 1 + 1)] (x (k + 1)) :=
      (ih (Finset.mem_Icc.mpr ⟨hk1, by omega⟩) hk1 (by omega)).mono (ℱ.mono (Nat.le_succ _))
    have hu : StronglyMeasurable[ℱ (k + 1 + 1)]
        (fun ω ↦ η • uClipUpdate (fun s ↦ g s ω) (fun s ↦ γ s ω) (k + 1)) :=
      (stronglyMeasurable_uClipUpdate hg hγ hk1).const_smul η
    have hstep_fn : x (k + 1 + 1) =
        fun ω ↦ x (k + 1) ω - η • uClipUpdate (fun s ↦ g s ω) (fun s ↦ γ s ω) (k + 1) := by
      ext ω; rw [hx_step ω (k + 1) (Finset.mem_Icc.mpr ⟨hk1, hkT⟩)]
    rw [hstep_fn]; exact ih'.sub hu

private lemma abs_sub_coordClip_le_conv {x d γ : ℝ} (hγ : 0 ≤ γ) :
    |x + d - coordClip (x + d) γ| ≤ |x| + |d| := by
  rcases le_or_gt |x + d| γ with hle | hgt
  · rw [coordClip_eq_self_of_abs_le hle, sub_self, abs_zero]; positivity
  · rcases le_or_gt 0 (x + d) with hnn | hneg
    · rw [coordClip_of_ge hγ (by rwa [abs_of_nonneg hnn] at hgt : γ < x + d).le,
        abs_of_nonneg (by rw [abs_of_nonneg hnn] at hgt; linarith)]
      linarith [le_abs_self x, le_abs_self d]
    · have hle' : x + d ≤ -γ := by rw [abs_of_neg hneg] at hgt; linarith
      rw [coordClip_of_le_neg hγ hle', abs_of_nonpos (by linarith)]
      linarith [neg_le_abs x, neg_le_abs d]

private lemma abs_scalarUClipCarry_le_conv {g γ : ℕ → ℝ} {G : ℝ} {t : ℕ} (ht : 1 ≤ t)
    (hg : ∀ s ∈ Finset.Ico 1 t, |g s| ≤ G) (hγ : ∀ s ∈ Finset.Ico 1 t, 0 ≤ γ s) :
    |scalarUClipCarry g γ t| ≤ ((t - 1 : ℕ) : ℝ) * G := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  induction k with
  | zero => simp
  | succ k ih =>
    have hk1 : 1 ≤ k + 1 := by omega
    have hsub : ∀ {s}, s ∈ Finset.Ico 1 (k + 1) → s ∈ Finset.Ico 1 (k + 1 + 1) := fun hs ↦
      Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hs).1, (Finset.mem_Ico.mp hs).2.trans (by omega)⟩
    have hmem : k + 1 ∈ Finset.Ico 1 (k + 1 + 1) := Finset.mem_Ico.mpr ⟨hk1, by omega⟩
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, scalarUClipCarry_succ g γ hk1, scalarUClipUpdate_def]
    refine (abs_sub_coordClip_le_conv (hγ (k + 1) hmem)).trans ((add_le_add (hg (k + 1) hmem)
      (ih hk1 (fun s hs ↦ hg s (hsub hs)) (fun s hs ↦ hγ s (hsub hs)))).trans_eq ?_)
    rw [show (k + 1 - 1 : ℕ) = k from by omega, show (k + 1 + 1 - 1 : ℕ) = k + 1 from by omega]
    push_cast; ring

/-- Integrability of the Euclidean norm `‖Δ_t‖` of the vector U-Clip carry buffer. -/
theorem integrable_norm_uClipCarry {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {d : ℕ}
    {g γ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {G : ℝ}
    (hg_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (g s))
    (hγ_meas : ∀ s, 1 ≤ s → StronglyMeasurable[ℱ s] (γ s))
    (hg_bdd : ∀ s, 1 ≤ s → ∀ i : Fin d, ∀ᵐ ω ∂μ, |g s ω i| ≤ G)
    (hγ_nn : ∀ s, 1 ≤ s → ∀ i : Fin d, ∀ᵐ ω ∂μ, 0 ≤ γ s ω i) {t : ℕ} (ht : 1 ≤ t) :
    Integrable (fun ω ↦ ‖uClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) t‖) μ := by
  have hsm := ((stronglyMeasurable_uClipCarry hg_meas hγ_meas t).mono (ℱ.le t)).norm
  refine Integrable.of_bound hsm.aestronglyMeasurable ((d : ℝ) * (((t - 1 : ℕ) : ℝ) * G)) ?_
  have hall_g : ∀ᵐ ω ∂μ, ∀ s ∈ Finset.Ico 1 t, ∀ i : Fin d, |g s ω i| ≤ G := by
    filter_upwards [ae_ball_finset_conv (Finset.Ico 1 t) fun s hs ↦
      ae_ball_finset_conv Finset.univ fun i _ ↦ hg_bdd s (Finset.mem_Ico.mp hs).1 i] with ω hω
    exact fun s hs i ↦ hω s hs i (Finset.mem_univ i)
  have hall_γ : ∀ᵐ ω ∂μ, ∀ s ∈ Finset.Ico 1 t, ∀ i : Fin d, 0 ≤ γ s ω i := by
    filter_upwards [ae_ball_finset_conv (Finset.Ico 1 t) fun s hs ↦
      ae_ball_finset_conv Finset.univ fun i _ ↦ hγ_nn s (Finset.mem_Ico.mp hs).1 i] with ω hω
    exact fun s hs i ↦ hω s hs i (Finset.mem_univ i)
  filter_upwards [hall_g, hall_γ] with ω hgω hγω
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  refine (norm_euclidean_le_sum_abs _).trans ?_
  calc
    ∑ i : Fin d, |uClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) t i|
        = ∑ i : Fin d, |scalarUClipCarry (fun s ↦ g s ω i) (fun s ↦ γ s ω i) t| := by
          simp [uClipCarry_apply]
    _ ≤ ∑ _i : Fin d, ((t - 1 : ℕ) : ℝ) * G :=
          Finset.sum_le_sum fun i _ ↦
            abs_scalarUClipCarry_le_conv ht (fun s hs ↦ hgω s hs i) (fun s hs ↦ hγω s hs i)
    _ = (d : ℝ) * (((t - 1 : ℕ) : ℝ) * G) := by simp

private lemma integrable_vecGrad_of_coord_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {d : ℕ}
    {g : Ω → EuclideanSpace ℝ (Fin d)} {k : ℕ} {G : ℝ}
    (hg_meas : StronglyMeasurable[ℱ k] g)
    (hg_bdd : ∀ i : Fin d, ∀ᵐ ω ∂μ, |g ω i| ≤ G) :
    Integrable g μ := by
  refine Integrable.of_bound ((hg_meas.mono (ℱ.le k)).aestronglyMeasurable) ((d : ℝ) * G) ?_
  filter_upwards [ae_ball_finset_conv Finset.univ fun i _ ↦ hg_bdd i] with ω hω
  refine (norm_euclidean_le_sum_abs (g ω)).trans ?_
  calc
    ∑ i : Fin d, |g ω i| ≤ ∑ _i : Fin d, G := Finset.sum_le_sum fun i _ ↦ hω i (Finset.mem_univ i)
    _ = (d : ℝ) * G := by simp

private lemma coord_condExp_ae_eq {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {d : ℕ} {g : Ω → EuclideanSpace ℝ (Fin d)} (hg : Integrable g μ) (i : Fin d) :
    (fun ω ↦ (μ[g | m]) ω i) =ᵐ[μ] μ[fun ω ↦ g ω i | m] := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ (EuclideanSpace.single i 1)
  have hL : ∀ v : EuclideanSpace ℝ (Fin d), L v = v i := fun v ↦ by
    dsimp [L]; rw [EuclideanSpace.inner_single_left]; simp
  have hcomp : (⇑L ∘ g) = fun ω ↦ g ω i := funext fun ω ↦ hL (g ω)
  filter_upwards [L.comp_condExp_comm (m := m) hg] with ω hω
  rw [← hcomp]
  simpa only [Function.comp_apply, hL] using hω

/-! ### 2. Multi-dimensional expected carry bounds -/

/-- Expected Euclidean norm bound on the vector U-Clip carry buffer under bounded gradients
`|g_{s,i}| ≤ G` and positive scalar margin `γ_s - |(𝔼[g_s | ℱ_s])_i| ≥ α > 0`:
`𝔼[‖Δ_t‖] ≤ 4 d G⁴ / α³ + G + γMax` for all `t ≥ 1`. -/
theorem uClipCarry_bounded_expectation_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {d : ℕ} (hd : 1 ≤ d)
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {γ : ℕ → Ω → ℝ} {G α γMax : ℝ}
    (hG : 0 < G) (hα : 0 < α)
    (hg_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (g s))
    (hγ_meas : ∀ s, 1 ≤ s → StronglyMeasurable[ℱ s] (γ s))
    (hg_bdd : ∀ s, 1 ≤ s → ∀ i : Fin d, ∀ᵐ ω ∂μ, |g s ω i| ≤ G)
    (hγ_bdd : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, γ s ω ≤ γMax)
    (hmargin : ∀ s, 1 ≤ s → ∀ i : Fin d, ∀ᵐ ω ∂μ, α ≤ γ s ω - |(μ[g s | ℱ s]) ω i|)
    {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, ‖uClipCarry (fun s ↦ g s ω)
      (fun s ↦ WithLp.toLp 2 fun _ : Fin d ↦ γ s ω) t‖ ∂μ ≤
      4 * (d : ℝ) * G ^ 4 / α ^ 3 + G + γMax := by
  let i₀ : Fin d := ⟨0, hd⟩
  obtain ⟨ω₀, h1, h2⟩ := ((hmargin 1 le_rfl i₀).and (hγ_bdd 1 le_rfl)).exists
  have hγMax_nn : 0 ≤ γMax := by linarith [abs_nonneg ((μ[g 1 | ℱ 1]) ω₀ i₀)]
  let γVec : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun s ω ↦ WithLp.toLp 2 fun _ ↦ γ s ω
  have hγVec_meas : ∀ s, 1 ≤ s → StronglyMeasurable[ℱ s] (γVec s) := fun s hs ↦
    stronglyMeasurable_toLp_of_coord fun _ ↦ hγ_meas s hs
  have hγ_nn : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, 0 ≤ γ s ω := fun s hs ↦
    (hmargin s hs i₀).mono fun ω hω ↦ by linarith [abs_nonneg ((μ[g s | ℱ s]) ω i₀)]
  have hint_norm := integrable_norm_uClipCarry hg_meas hγVec_meas hg_bdd
    (fun s hs _ ↦ hγ_nn s hs) ht
  have hint_coord : ∀ i : Fin d,
      Integrable (fun ω ↦ |scalarUClipCarry (fun s ↦ g s ω i) (fun s ↦ γ s ω) t|) μ := by
    intro i
    have hsm := (stronglyMeasurable_uClipCarry hg_meas hγVec_meas t).mono (ℱ.le t)
    have hsm_i : StronglyMeasurable fun ω ↦
        |scalarUClipCarry (fun s ↦ g s ω i) (fun s ↦ γ s ω) t| := by
      have : (fun ω ↦ |scalarUClipCarry (fun s ↦ g s ω i) (fun s ↦ γ s ω) t|) =
          fun ω ↦ |uClipCarry (fun s ↦ g s ω) (fun s ↦ γVec s ω) t i| := by
        ext ω; simp [γVec, uClipCarry_apply]
      rw [this]; exact (stronglyMeasurable_coord_eval hsm i).norm
    refine Integrable.of_bound hsm_i.aestronglyMeasurable (((t - 1 : ℕ) : ℝ) * G) ?_
    filter_upwards [ae_ball_finset_conv (Finset.Ico 1 t) fun s hs ↦
      hg_bdd s (Finset.mem_Ico.mp hs).1 i,
      ae_ball_finset_conv (Finset.Ico 1 t) fun s hs ↦
      hγ_nn s (Finset.mem_Ico.mp hs).1] with ω hgω hγω
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact abs_scalarUClipCarry_le_conv ht hgω hγω
  obtain ⟨hsum_int, hsum_eq⟩ := integrable_and_integral_sum_conv Finset.univ (μ := μ)
    fun i _ ↦ hint_coord i
  have hle_pt : ∀ ω, ‖uClipCarry (fun s ↦ g s ω) (fun s ↦ γVec s ω) t‖ ≤
      ∑ i : Fin d, |scalarUClipCarry (fun s ↦ g s ω i) (fun s ↦ γ s ω) t| := fun ω ↦
    (norm_euclidean_le_sum_abs _).trans_eq (by simp [γVec, uClipCarry_apply])
  have hcoord_bound : ∀ i : Fin d,
      ∫ ω, |scalarUClipCarry (fun s ↦ g s ω i) (fun s ↦ γ s ω) t| ∂μ ≤
        4 * G ^ 4 / α ^ 3 := by
    intro i
    have hgi_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (fun ω ↦ g s ω i) := fun s ↦
      stronglyMeasurable_coord_eval (hg_meas s) i
    have hmarg_i : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, α ≤ γ s ω - |(μ[fun ω' ↦ g s ω' i | ℱ s]) ω| := by
      intro s hs
      have hgs_int := integrable_vecGrad_of_coord_le (hg_meas s) (hg_bdd s hs)
      filter_upwards [hmargin s hs i, coord_condExp_ae_eq (m := ℱ s) hgs_int i] with ω h1 h2
      rw [← h2]; exact h1
    refine (carry_zeroOffset_expectation_le hG hα hgi_meas hγ_meas
      (fun s hs ↦ hg_bdd s hs i) hmarg_i ht).trans ?_
    have hc := carryConst_le hα hG
    calc
      2 * carryConst α G * G ^ 2 / α ≤ 2 * (2 * G ^ 2 / α ^ 2) * G ^ 2 / α := by gcongr
      _ = 4 * G ^ 4 / α ^ 3 := by field_simp [hα.ne']; ring
  calc
    ∫ ω, ‖uClipCarry (fun s ↦ g s ω) (fun s ↦ γVec s ω) t‖ ∂μ
        ≤ ∫ ω, ∑ i : Fin d, |scalarUClipCarry (fun s ↦ g s ω i) (fun s ↦ γ s ω) t| ∂μ :=
          integral_mono hint_norm hsum_int hle_pt
    _ = ∑ i : Fin d, ∫ ω, |scalarUClipCarry (fun s ↦ g s ω i) (fun s ↦ γ s ω) t| ∂μ := hsum_eq
    _ ≤ ∑ _i : Fin d, (4 * G ^ 4 / α ^ 3) :=
          Finset.sum_le_sum fun i _ ↦ hcoord_bound i
    _ = 4 * (d : ℝ) * G ^ 4 / α ^ 3 := by simp; ring
    _ ≤ 4 * (d : ℝ) * G ^ 4 / α ^ 3 + G + γMax := by linarith

/-- Expected Euclidean norm bound on the vector U-Clip carry buffer under adaptive variance-proxy
thresholds `γ_{s,i} = |(𝔼[g_s | ℱ_s])_i| + β σ_{s,i}² ≤ G` with `σ_{s,i} ≥ σMin > 0`:
`𝔼[‖Δ_t‖] ≤ 8 d β⁻³ σMin⁻² + (2 + β) G` for all `t ≥ 1`. -/
theorem uClipCarry_adaptive_expectation_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {d : ℕ}
    {g σ γ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {G β σMin : ℝ}
    (hG : 0 < G) (hβ : 0 < β) (hσMin : 0 < σMin)
    (hg_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (g s))
    (hγ_meas : ∀ s, 1 ≤ s → StronglyMeasurable[ℱ s] (γ s))
    (hg_bdd : ∀ s, 1 ≤ s → ∀ i : Fin d, ∀ᵐ ω ∂μ, |g s ω i| ≤ G)
    (hsub : ∀ s, 1 ≤ s → ∀ i : Fin d,
      IsCondSubgaussian (ℱ s) μ (fun ω ↦ g s ω i - (μ[g s | ℱ s]) ω i) (fun ω ↦ σ s ω i))
    (hσ_lo : ∀ s, 1 ≤ s → ∀ i : Fin d, ∀ᵐ ω ∂μ, σMin ≤ σ s ω i)
    (hγ : ∀ s, 1 ≤ s → ∀ i : Fin d, ∀ ω,
      γ s ω i = |(μ[g s | ℱ s]) ω i| + β * (σ s ω i) ^ 2) {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, ‖uClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) t‖ ∂μ ≤
      8 * (d : ℝ) * β⁻¹ ^ 3 * σMin⁻¹ ^ 2 + (2 + β) * G := by
  have hγ_nn : ∀ s, 1 ≤ s → ∀ i : Fin d, ∀ᵐ ω ∂μ, 0 ≤ γ s ω i := fun s hs i ↦
    Eventually.of_forall fun ω ↦ by
      rw [hγ s hs i ω]; nlinarith [abs_nonneg ((μ[g s | ℱ s]) ω i), sq_nonneg (σ s ω i)]
  have hint_norm := integrable_norm_uClipCarry hg_meas hγ_meas hg_bdd hγ_nn ht
  have hint_coord : ∀ i : Fin d,
      Integrable (fun ω ↦ |scalarUClipCarry (fun s ↦ g s ω i) (fun s ↦ γ s ω i) t|) μ := by
    intro i
    have hsm := (stronglyMeasurable_uClipCarry hg_meas hγ_meas t).mono (ℱ.le t)
    have hsm_i : StronglyMeasurable fun ω ↦
        |scalarUClipCarry (fun s ↦ g s ω i) (fun s ↦ γ s ω i) t| := by
      have : (fun ω ↦ |scalarUClipCarry (fun s ↦ g s ω i) (fun s ↦ γ s ω i) t|) =
          fun ω ↦ |uClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) t i| := by
        ext ω; simp [uClipCarry_apply]
      rw [this]; exact (stronglyMeasurable_coord_eval hsm i).norm
    refine Integrable.of_bound hsm_i.aestronglyMeasurable (((t - 1 : ℕ) : ℝ) * G) ?_
    filter_upwards [ae_ball_finset_conv (Finset.Ico 1 t) fun s hs ↦
      hg_bdd s (Finset.mem_Ico.mp hs).1 i,
      ae_ball_finset_conv (Finset.Ico 1 t) fun s hs ↦
      hγ_nn s (Finset.mem_Ico.mp hs).1 i] with ω hgω hγω
    rw [Real.norm_of_nonneg (abs_nonneg _)]
    exact abs_scalarUClipCarry_le_conv ht hgω hγω
  obtain ⟨hsum_int, hsum_eq⟩ := integrable_and_integral_sum_conv Finset.univ (μ := μ)
    fun i _ ↦ hint_coord i
  have hle_pt : ∀ ω, ‖uClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) t‖ ≤
      ∑ i : Fin d, |scalarUClipCarry (fun s ↦ g s ω i) (fun s ↦ γ s ω i) t| := fun ω ↦
    (norm_euclidean_le_sum_abs _).trans_eq (by simp [uClipCarry_apply])
  have hcoord_bound : ∀ i : Fin d,
      ∫ ω, |scalarUClipCarry (fun s ↦ g s ω i) (fun s ↦ γ s ω i) t| ∂μ ≤
        8 * β⁻¹ ^ 3 * σMin⁻¹ ^ 2 := by
    intro i
    have hgi_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (fun ω ↦ g s ω i) := fun s ↦
      stronglyMeasurable_coord_eval (hg_meas s) i
    have hce_eq : ∀ s, 1 ≤ s →
        (fun ω ↦ (μ[g s | ℱ s]) ω i) =ᵐ[μ] μ[fun ω ↦ g s ω i | ℱ s] := fun s hs ↦
      coord_condExp_ae_eq (m := ℱ s)
        (integrable_vecGrad_of_coord_le (hg_meas s) (hg_bdd s hs)) i
    have hsub_i : ∀ s, 1 ≤ s →
        IsCondSubgaussian (ℱ s) μ
          (fun ω ↦ g s ω i - (μ[fun ω' ↦ g s ω' i | ℱ s]) ω) (fun ω ↦ σ s ω i) := by
      intro s hs
      have hsub_s := isCondSubgaussian_iff.mp (hsub s hs i)
      obtain ⟨hσ_sm, hexp_int, hcond_le⟩ := hsub_s
      have hcongr : ∀ lam : ℝ, (fun ω ↦ Real.exp (lam * (g s ω i - (μ[g s | ℱ s]) ω i))) =ᵐ[μ]
          fun ω ↦ Real.exp (lam * (g s ω i - (μ[fun ω' ↦ g s ω' i | ℱ s]) ω)) := fun lam ↦ by
        filter_upwards [hce_eq s hs] with ω hω; rw [hω]
      rw [isCondSubgaussian_iff]
      refine ⟨hσ_sm, fun lam ↦ (hexp_int lam).congr (hcongr lam), fun lam ↦ ?_⟩
      filter_upwards [condExp_congr_ae (hcongr lam), hcond_le lam] with ω h1 h2
      rw [← h1]; exact h2
    have hγ_i' : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ,
        γ s ω i = |(μ[fun ω' ↦ g s ω' i | ℱ s]) ω| + β * (σ s ω i) ^ 2 := fun s hs ↦ by
      filter_upwards [hce_eq s hs] with ω hω; rw [hγ s hs i ω, hω]
    let γTilde : ℕ → Ω → ℝ := fun s ω ↦
      |(μ[fun ω' ↦ g s ω' i | ℱ s]) ω| + β * (σ s ω i) ^ 2
    have hae_carry :
        (fun ω ↦ |scalarUClipCarry (fun s ↦ g s ω i) (fun s ↦ γ s ω i) t|) =ᵐ[μ]
          fun ω ↦ |scalarUClipCarry (fun s ↦ g s ω i) (fun s ↦ γTilde s ω) t| := by
      filter_upwards [ae_ball_finset_conv (Finset.Ico 1 t) fun s hs ↦
        hγ_i' s (Finset.mem_Ico.mp hs).1] with ω hω
      have hcongr_carry : ∀ m ≤ t,
          scalarUClipCarry (fun s ↦ g s ω i) (fun s ↦ γ s ω i) m =
            scalarUClipCarry (fun s ↦ g s ω i) (fun s ↦ γTilde s ω) m := by
        intro m hm; induction m with
        | zero => simp
        | succ m ihm =>
          rcases eq_or_ne m 0 with rfl | hm0
          · simp
          · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
            rw [scalarUClipCarry_succ _ _ hm1, scalarUClipCarry_succ _ _ hm1,
              scalarUClipUpdate_def, scalarUClipUpdate_def, ihm (by omega),
              hω m (Finset.mem_Ico.mpr ⟨hm1, hm⟩)]
      rw [hcongr_carry t le_rfl]
    rw [integral_congr_ae hae_carry]
    refine (adaptive_carry_zeroOffset_expectation_le hβ hσMin hgi_meas
      (fun s hs ↦ hg_bdd s hs i) hsub_i (fun s hs ↦ hσ_lo s hs i)
      (fun _ _ _ ↦ rfl) ht).trans ?_
    have heq : 4 / (β ^ 3 * σMin ^ 2) = 4 * β⁻¹ ^ 3 * σMin⁻¹ ^ 2 := by
      field_simp [hβ.ne', hσMin.ne']
    rw [heq]; gcongr; norm_num
  calc
    ∫ ω, ‖uClipCarry (fun s ↦ g s ω) (fun s ↦ γ s ω) t‖ ∂μ
        ≤ ∫ ω, ∑ i : Fin d, |scalarUClipCarry (fun s ↦ g s ω i) (fun s ↦ γ s ω i) t| ∂μ :=
          integral_mono hint_norm hsum_int hle_pt
    _ = ∑ i : Fin d, ∫ ω, |scalarUClipCarry (fun s ↦ g s ω i) (fun s ↦ γ s ω i) t| ∂μ := hsum_eq
    _ ≤ ∑ _i : Fin d, (8 * β⁻¹ ^ 3 * σMin⁻¹ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ hcoord_bound i
    _ = 8 * (d : ℝ) * β⁻¹ ^ 3 * σMin⁻¹ ^ 2 := by simp; ring
    _ ≤ 8 * (d : ℝ) * β⁻¹ ^ 3 * σMin⁻¹ ^ 2 + (2 + β) * G := by nlinarith

/-! ### 3. Main convergence theorems (`thm:uclip-convergence`, `thm:uclip-convergence-simple`,
`thm:adaptive-clipping`) -/

private lemma uclip_convergence_algebra (dR TR sT sd G α γMax γBar γSqBar dist ΔPlus : ℝ)
    (hT : TR ≠ 0) (hst_T : sT * TR⁻¹ = sT⁻¹)
    (hΔ : ΔPlus = (4 * dR * G ^ 4) / α ^ 3 + G + γMax) :
    (2 * sT⁻¹ * ΔPlus / TR) * (sd * (TR * γBar)) +
        (sT⁻¹ / (2 * TR)) * (dR * (TR * γSqBar)) + dist ^ 2 / (2 * sT⁻¹ * TR) +
        (ΔPlus / TR) * dist =
      (8 * G ^ 4 * (dR * sd) * γBar) / (α ^ 3 * sT) +
        (4 * (G + γMax) * sd * γBar + dR * γSqBar + dist ^ 2) / (2 * sT) +
        ΔPlus * (dist / TR) := by
  have ht1 : (2 * sT⁻¹ * ΔPlus / TR) * (sd * (TR * γBar)) =
      2 * sT⁻¹ * ΔPlus * sd * γBar := by
    simp only [div_eq_mul_inv]
    linear_combination (2 * sT⁻¹ * ΔPlus * sd * γBar) * inv_mul_cancel₀ hT
  have ht2 : (sT⁻¹ / (2 * TR)) * (dR * (TR * γSqBar)) =
      sT⁻¹ * 2⁻¹ * dR * γSqBar := by
    simp only [div_eq_mul_inv, mul_inv]
    linear_combination (sT⁻¹ * 2⁻¹ * dR * γSqBar) * inv_mul_cancel₀ hT
  have ht3 : dist ^ 2 / (2 * sT⁻¹ * TR) = dist ^ 2 * 2⁻¹ * sT⁻¹ := by
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    linear_combination (dist ^ 2 * 2⁻¹) * hst_T
  rw [ht1, ht2, ht3, hΔ]
  simp only [div_eq_mul_inv, mul_inv]
  ring

private lemma adaptive_clipping_algebra (dR TR sT sd G β σMin dist ΔPlus : ℝ)
    (hT : TR ≠ 0) (hst_T : sT * TR⁻¹ = sT⁻¹)
    (hΔ : ΔPlus = 8 * dR * β⁻¹ ^ 3 * σMin⁻¹ ^ 2 + (2 + β) * G) :
    (2 * sT⁻¹ * ΔPlus / TR) * (TR * (sd * G)) +
        (sT⁻¹ / (2 * TR)) * (TR * (dR * G ^ 2)) + dist ^ 2 / (2 * sT⁻¹ * TR) +
        (ΔPlus / TR) * dist =
      (16 * (dR * sd) * G) / (β ^ 3 * σMin ^ 2 * sT) +
        (4 * (2 + β) * sd * G ^ 2 + dR * G ^ 2 + dist ^ 2) / (2 * sT) +
        ΔPlus * (dist / TR) := by
  have ht1 : (2 * sT⁻¹ * ΔPlus / TR) * (TR * (sd * G)) =
      2 * sT⁻¹ * ΔPlus * (sd * G) := by
    simp only [div_eq_mul_inv]
    linear_combination (2 * sT⁻¹ * ΔPlus * (sd * G)) * inv_mul_cancel₀ hT
  have ht2 : (sT⁻¹ / (2 * TR)) * (TR * (dR * G ^ 2)) =
      sT⁻¹ * 2⁻¹ * (dR * G ^ 2) := by
    simp only [div_eq_mul_inv, mul_inv]
    linear_combination (sT⁻¹ * 2⁻¹ * (dR * G ^ 2)) * inv_mul_cancel₀ hT
  have ht3 : dist ^ 2 / (2 * sT⁻¹ * TR) = dist ^ 2 * 2⁻¹ * sT⁻¹ := by
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    linear_combination (dist ^ 2 * 2⁻¹) * hst_T
  rw [ht1, ht2, ht3, hΔ]
  simp only [div_eq_mul_inv, mul_inv, inv_pow]
  ring

private lemma uclip_expected_regret_of_bounds {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {x g γVec : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x₁ xStar : EuclideanSpace ℝ (Fin d)} {G ΔPlus : ℝ} {Γ : ℕ → ℝ} {T : ℕ}
    (hT : 1 ≤ T) (hxStar : xStar ∈ X) (hx₁ : ∀ ω, x 1 ω = x₁)
    (hx_step : ∀ ω, ∀ t ∈ Finset.Icc 1 T,
      x (t + 1) ω = x t ω - (Real.sqrt (T : ℝ))⁻¹ •
        uClipUpdate (fun s ↦ g s ω) (fun s ↦ γVec s ω) t)
    (hg_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (g s))
    (hγ_meas : ∀ s, 1 ≤ s → StronglyMeasurable[ℱ s] (γVec s))
    (hg_bdd : ∀ s, 1 ≤ s → ∀ i : Fin d, ∀ᵐ ω ∂μ, |g s ω i| ≤ G)
    (hγ_nn : ∀ s, 1 ≤ s → ∀ i : Fin d, ∀ᵐ ω ∂μ, 0 ≤ γVec s ω i)
    (hgbar : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ,
      (μ[g t | ℱ t]) ω ∈ Optimization.subdiffOn X (f t) (x t ω))
    (hu_bdd : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ,
      ‖uClipUpdate (fun s ↦ g s ω) (fun s ↦ γVec s ω) t‖ ≤ Γ t)
    (hΔ_le : ∀ t ∈ Finset.Icc 1 (T + 1),
      ∫ ω, ‖uClipCarry (fun s ↦ g s ω) (fun s ↦ γVec s ω) t‖ ∂μ ≤ ΔPlus)
    (hreg_int : Integrable (fun ω ↦ avgRegret f (fun s ↦ x s ω) xStar T) μ) :
    ∫ ω, avgRegret f (fun s ↦ x s ω) xStar T ∂μ ≤
      (2 * (Real.sqrt (T : ℝ))⁻¹ * ΔPlus / (T : ℝ)) * (∑ t ∈ Finset.Icc 1 T, Γ t) +
        ((Real.sqrt (T : ℝ))⁻¹ / (2 * (T : ℝ))) * (∑ t ∈ Finset.Icc 1 T, Γ t ^ 2) +
        ‖x₁ - xStar‖ ^ 2 / (2 * (Real.sqrt (T : ℝ))⁻¹ * (T : ℝ)) +
        (ΔPlus / (T : ℝ)) * ‖x₁ - xStar‖ := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hη : 0 < (Real.sqrt (T : ℝ))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hT_pos)
  have htraj : ∀ᵐ ω ∂μ, IsGradTransformTraj (Real.sqrt (T : ℝ))⁻¹ T (fun s ↦ x s ω)
      (fun s ↦ g s ω) (fun s ↦ uClipUpdate (fun r ↦ g r ω) (fun r ↦ γVec r ω) s)
      (fun s ↦ uClipCarry (fun r ↦ g r ω) (fun r ↦ γVec r ω) s) :=
    Eventually.of_forall fun ω ↦
      (isGradTransformTraj_iff).mpr ⟨uClipCarry_one _ _, fun t ht ↦ hx_step ω t ht,
        fun t ht ↦ by
          rw [uClipCarry_succ _ _ (Finset.mem_Icc.mp ht).1, add_comm (g t ω)]⟩
  have hx_meas : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (x t) := fun t ht ↦
    stronglyMeasurable_uClipSGD_iterate hx₁ hx_step hg_meas hγ_meas t
      (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp ht).1, by have := (Finset.mem_Icc.mp ht).2; omega⟩)
  have hg_int : ∀ t ∈ Finset.Icc 1 T, Integrable (g t) μ := fun t ht ↦
    integrable_vecGrad_of_coord_le (hg_meas t) (hg_bdd t (Finset.mem_Icc.mp ht).1)
  have hΔ_int : ∀ t ∈ Finset.Icc 1 (T + 1),
      Integrable (fun ω ↦ ‖uClipCarry (fun s ↦ g s ω) (fun s ↦ γVec s ω) t‖) μ := fun t ht ↦
    integrable_norm_uClipCarry hg_meas hγ_meas hg_bdd hγ_nn (Finset.mem_Icc.mp ht).1
  exact gradTransform_expected_regret_le hη hT hxStar hx₁ htraj hx_meas hg_int hgbar
    hu_bdd (monotoneOn_const) hΔ_int hΔ_le hreg_int

private lemma uclip_convergence_post {L : ℝ} {γDet : ℕ → ℝ} {T d : ℕ}
    (hT : 1 ≤ T) (hd : 1 ≤ d) (G α γMax dist : ℝ)
    (hmain : L ≤
      (2 * (Real.sqrt (T : ℝ))⁻¹ * ((4 * (d : ℝ) * G ^ 4) / α ^ 3 + G + γMax) / (T : ℝ)) *
        (∑ t ∈ Finset.Icc 1 T, Real.sqrt (d : ℝ) * γDet t) +
      ((Real.sqrt (T : ℝ))⁻¹ / (2 * (T : ℝ))) *
        (∑ t ∈ Finset.Icc 1 T, (Real.sqrt (d : ℝ) * γDet t) ^ 2) +
      dist ^ 2 / (2 * (Real.sqrt (T : ℝ))⁻¹ * (T : ℝ)) +
      (((4 * (d : ℝ) * G ^ 4) / α ^ 3 + G + γMax) / (T : ℝ)) * dist) :
    let γBar : ℝ := (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, γDet t
    let γSqBar : ℝ := (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, γDet t ^ 2
    L ≤
      (8 * G ^ 4 * ((d : ℝ) * Real.sqrt (d : ℝ)) * γBar) / (α ^ 3 * Real.sqrt (T : ℝ)) +
        (4 * (G + γMax) * Real.sqrt (d : ℝ) * γBar + (d : ℝ) * γSqBar + dist ^ 2) /
          (2 * Real.sqrt (T : ℝ)) +
        ((4 * (d : ℝ) * G ^ 4) / α ^ 3 + G + γMax) * (dist / (T : ℝ)) := by
  intro γBar γSqBar
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
  generalize hsT_def : Real.sqrt (T : ℝ) = sT
  generalize hsd_def : Real.sqrt (d : ℝ) = sd
  generalize hΔPlus_def : (4 * (d : ℝ) * G ^ 4) / α ^ 3 + G + γMax = ΔPlus
  have hsT_pos : 0 < sT := hsT_def ▸ Real.sqrt_pos.mpr hT_pos
  have hsd_sq : sd ^ 2 = (d : ℝ) := by rw [← hsd_def, Real.sq_sqrt hd_pos.le]
  have hsum_Γ : ∑ t ∈ Finset.Icc 1 T, sd * γDet t = sd * ((T : ℝ) * γBar) := by
    dsimp only [γBar]; rw [← Finset.mul_sum, mul_inv_cancel_left₀ hT_ne]
  have hsum_Γ2 : ∑ t ∈ Finset.Icc 1 T, (sd * γDet t) ^ 2 = (d : ℝ) * ((T : ℝ) * γSqBar) := by
    have hsq : ∀ t, (sd * γDet t) ^ 2 = (d : ℝ) * γDet t ^ 2 := fun t ↦ by
      rw [mul_pow, hsd_sq]
    simp_rw [hsq]; dsimp only [γSqBar]; rw [← Finset.mul_sum, mul_inv_cancel_left₀ hT_ne]
  have hst_T : sT * (T : ℝ)⁻¹ = sT⁻¹ := by
    have hsq : sT * sT = (T : ℝ) := hsT_def ▸ Real.mul_self_sqrt hT_pos.le
    calc sT * (T : ℝ)⁻¹ = sT * (sT * sT)⁻¹ := by rw [hsq]
      _ = sT⁻¹ := by rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hsT_pos.ne', one_mul]
  rw [hsT_def, hsd_def, hΔPlus_def, hsum_Γ, hsum_Γ2] at hmain
  exact hmain.trans_eq
    (uclip_convergence_algebra (d : ℝ) (T : ℝ) sT sd G α γMax γBar γSqBar dist ΔPlus
      hT_ne hst_T hΔPlus_def.symm)

private lemma uclip_convergence_core {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {d : ℕ} (hd : 1 ≤ d)
    {X : Set (EuclideanSpace ℝ (Fin d))} {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {x g γVec : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {γDet : ℕ → ℝ}
    {x₁ xStar : EuclideanSpace ℝ (Fin d)} {G α γMax : ℝ} {T : ℕ}
    (hT : 1 ≤ T) (hxStar : xStar ∈ X) (hx₁ : ∀ ω, x 1 ω = x₁)
    (hx_step : ∀ ω, ∀ t ∈ Finset.Icc 1 T,
      x (t + 1) ω = x t ω - (Real.sqrt (T : ℝ))⁻¹ •
        uClipUpdate (fun s ↦ g s ω) (fun s ↦ γVec s ω) t)
    (hg_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (g s))
    (hγVec_meas : ∀ s, 1 ≤ s → StronglyMeasurable[ℱ s] (γVec s))
    (hg_bdd : ∀ s, 1 ≤ s → ∀ i : Fin d, ∀ᵐ ω ∂μ, |g s ω i| ≤ G)
    (hγVec_nn : ∀ s, 1 ≤ s → ∀ i : Fin d, ∀ᵐ ω ∂μ, 0 ≤ γVec s ω i)
    (hgbar : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ,
      (μ[g t | ℱ t]) ω ∈ Optimization.subdiffOn X (f t) (x t ω))
    (hu_bdd : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ,
      ‖uClipUpdate (fun s ↦ g s ω) (fun s ↦ γVec s ω) t‖ ≤ Real.sqrt (d : ℝ) * γDet t)
    (hΔ_le : ∀ t ∈ Finset.Icc 1 (T + 1),
      ∫ ω, ‖uClipCarry (fun s ↦ g s ω) (fun s ↦ γVec s ω) t‖ ∂μ ≤
        (4 * (d : ℝ) * G ^ 4) / α ^ 3 + G + γMax)
    (hreg_int : Integrable (fun ω ↦ avgRegret f (fun s ↦ x s ω) xStar T) μ) :
    let γBar : ℝ := (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, γDet t
    let γSqBar : ℝ := (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, γDet t ^ 2
    ∫ ω, avgRegret f (fun s ↦ x s ω) xStar T ∂μ ≤
      (8 * G ^ 4 * ((d : ℝ) * Real.sqrt (d : ℝ)) * γBar) / (α ^ 3 * Real.sqrt (T : ℝ)) +
        (4 * (G + γMax) * Real.sqrt (d : ℝ) * γBar + (d : ℝ) * γSqBar + ‖x₁ - xStar‖ ^ 2) /
          (2 * Real.sqrt (T : ℝ)) +
        ((4 * (d : ℝ) * G ^ 4) / α ^ 3 + G + γMax) * (‖x₁ - xStar‖ / (T : ℝ)) :=
  uclip_convergence_post hT hd G α γMax ‖x₁ - xStar‖
    (uclip_expected_regret_of_bounds
      (γVec := γVec) (Γ := fun t ↦ Real.sqrt (d : ℝ) * γDet t)
      (ΔPlus := (4 * (d : ℝ) * G ^ 4) / α ^ 3 + G + γMax)
      hT hxStar hx₁ hx_step hg_meas hγVec_meas hg_bdd hγVec_nn hgbar hu_bdd hΔ_le hreg_int)

/-- **Theorem B.1 (`thm:uclip-convergence`, `main.tex:1175-1231`)**: expected average regret bound
for component-wise U-Clip SGD with learning rate `η = 1 / √T`, scalar clipping thresholds
`γ_t ≤ γDet_t ≤ γMax ≤ G`, and positive margin `γ_t - |(𝔼[g_t | ℱ_t])_i| ≥ α > 0`. -/
theorem thm_uclip_convergence {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {d : ℕ} (hd : 1 ≤ d)
    {X : Set (EuclideanSpace ℝ (Fin d))} {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {γ : ℕ → Ω → ℝ} {γDet : ℕ → ℝ}
    {x₁ xStar : EuclideanSpace ℝ (Fin d)} {G α γMax : ℝ} {T : ℕ}
    (hT : 1 ≤ T) (hG : 0 < G) (hα : 0 < α) (hxStar : xStar ∈ X)
    (hx₁ : ∀ ω, x 1 ω = x₁)
    (hx_step : ∀ ω, ∀ t ∈ Finset.Icc 1 T,
      x (t + 1) ω = x t ω - (Real.sqrt (T : ℝ))⁻¹ •
        uClipUpdate (fun s ↦ g s ω) (fun s ↦ WithLp.toLp 2 fun _ : Fin d ↦ γ s ω) t)
    (hg_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (g s))
    (hγ_meas : ∀ s, 1 ≤ s → StronglyMeasurable[ℱ s] (γ s))
    (hg_bdd : ∀ s, 1 ≤ s → ∀ i : Fin d, ∀ᵐ ω ∂μ, |g s ω i| ≤ G)
    (hγ_det : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ, γ t ω ≤ γDet t)
    (hγ_hi : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, γ s ω ≤ γMax)
    (hmargin : ∀ s, 1 ≤ s → ∀ i : Fin d, ∀ᵐ ω ∂μ, α ≤ γ s ω - |(μ[g s | ℱ s]) ω i|)
    (hgbar : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ,
      (μ[g t | ℱ t]) ω ∈ Optimization.subdiffOn X (f t) (x t ω))
    (hreg_int : Integrable (fun ω ↦ avgRegret f (fun s ↦ x s ω) xStar T) μ) :
    let γBar : ℝ := (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, γDet t
    let γSqBar : ℝ := (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T, γDet t ^ 2
    ∫ ω, avgRegret f (fun s ↦ x s ω) xStar T ∂μ ≤
      (8 * G ^ 4 * ((d : ℝ) * Real.sqrt (d : ℝ)) * γBar) / (α ^ 3 * Real.sqrt (T : ℝ)) +
        (4 * (G + γMax) * Real.sqrt (d : ℝ) * γBar + (d : ℝ) * γSqBar + ‖x₁ - xStar‖ ^ 2) /
          (2 * Real.sqrt (T : ℝ)) +
        ((4 * (d : ℝ) * G ^ 4) / α ^ 3 + G + γMax) * (‖x₁ - xStar‖ / (T : ℝ)) := by
  have hγ_nn : ∀ s, 1 ≤ s → ∀ᵐ ω ∂μ, 0 ≤ γ s ω := fun s hs ↦
    (hmargin s hs ⟨0, hd⟩).mono fun ω hω ↦ by linarith [abs_nonneg ((μ[g s | ℱ s]) ω ⟨0, hd⟩)]
  exact uclip_convergence_core
    (γVec := fun s ω ↦ WithLp.toLp 2 fun _ : Fin d ↦ γ s ω)
    hd hT hxStar hx₁ hx_step hg_meas
    (fun s hs ↦ stronglyMeasurable_toLp_of_coord fun _ ↦ hγ_meas s hs)
    hg_bdd (fun s hs _ ↦ hγ_nn s hs) hgbar
    (fun t ht ↦ by
      filter_upwards [hγ_nn t (Finset.mem_Icc.mp ht).1, hγ_det t ht] with ω hnn hdet
      rw [uClipUpdate_def, ← vecCoordClipConst_def]
      exact (norm_vecCoordClipConst_le _ hnn).trans
        (mul_le_mul_of_nonneg_left hdet (Real.sqrt_nonneg _)))
    (fun t ht ↦ uClipCarry_bounded_expectation_le hd hG hα hg_meas hγ_meas hg_bdd
      hγ_hi hmargin (Finset.mem_Icc.mp ht).1)
    hreg_int

/-- **Theorem 2.1 (`thm:uclip-convergence-simple`, `main.tex:453-474`)**: special case of
`thm_uclip_convergence` with constant scalar clipping threshold `γ₀ ≤ G` and positive margin
`γ₀ - |(𝔼[g_t | ℱ_t])_i| ≥ α > 0`. -/
theorem thm_uclip_convergence_simple {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {d : ℕ} (hd : 1 ≤ d)
    {X : Set (EuclideanSpace ℝ (Fin d))} {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x₁ xStar : EuclideanSpace ℝ (Fin d)} {G α γ₀ : ℝ} {T : ℕ}
    (hT : 1 ≤ T) (hG : 0 < G) (hα : 0 < α) (hxStar : xStar ∈ X)
    (hx₁ : ∀ ω, x 1 ω = x₁)
    (hx_step : ∀ ω, ∀ t ∈ Finset.Icc 1 T,
      x (t + 1) ω = x t ω - (Real.sqrt (T : ℝ))⁻¹ •
        uClipUpdate (fun s ↦ g s ω) (fun _ ↦ WithLp.toLp 2 fun _ : Fin d ↦ γ₀) t)
    (hg_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (g s))
    (hg_bdd : ∀ s, 1 ≤ s → ∀ i : Fin d, ∀ᵐ ω ∂μ, |g s ω i| ≤ G)
    (hmargin : ∀ s, 1 ≤ s → ∀ i : Fin d, ∀ᵐ ω ∂μ, α ≤ γ₀ - |(μ[g s | ℱ s]) ω i|)
    (hgbar : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ,
      (μ[g t | ℱ t]) ω ∈ Optimization.subdiffOn X (f t) (x t ω))
    (hreg_int : Integrable (fun ω ↦ avgRegret f (fun s ↦ x s ω) xStar T) μ) :
    ∫ ω, avgRegret f (fun s ↦ x s ω) xStar T ∂μ ≤
      (8 * G ^ 4 * ((d : ℝ) * Real.sqrt (d : ℝ)) * γ₀) / (α ^ 3 * Real.sqrt (T : ℝ)) +
        (4 * G * Real.sqrt (d : ℝ) * γ₀ + (4 * Real.sqrt (d : ℝ) + (d : ℝ)) * γ₀ ^ 2 +
          ‖x₁ - xStar‖ ^ 2) / (2 * Real.sqrt (T : ℝ)) +
        ((4 * (d : ℝ) * G ^ 4) / α ^ 3 + G + γ₀) * (‖x₁ - xStar‖ / (T : ℝ)) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
  have hcard : (Finset.Icc 1 T).card = T := by simp
  have hγBar : (T : ℝ)⁻¹ * ∑ _t ∈ Finset.Icc 1 T, γ₀ = γ₀ := by
    simp [hcard, nsmul_eq_mul, inv_mul_cancel_left₀ hT_ne]
  have hγSqBar : (T : ℝ)⁻¹ * ∑ _t ∈ Finset.Icc 1 T, γ₀ ^ 2 = γ₀ ^ 2 := by
    simp [hcard, nsmul_eq_mul, inv_mul_cancel_left₀ hT_ne]
  have hconv := thm_uclip_convergence hd hT hG hα hxStar hx₁ hx_step hg_meas
    (fun s _ ↦ @stronglyMeasurable_const Ω ℝ (ℱ s) _ γ₀) hg_bdd
    (fun _ _ ↦ Eventually.of_forall fun _ ↦ le_rfl)
    (fun _ _ ↦ Eventually.of_forall fun _ ↦ le_rfl) hmargin hgbar hreg_int
  dsimp only at hconv
  rw [hγBar, hγSqBar] at hconv
  refine hconv.trans_eq ?_
  ring

/-- **Theorem 2.2 (`thm:adaptive-clipping`, `main.tex:504-534`)**: expected average regret bound for
adaptive component-wise U-Clip SGD with `γ_{t,i} = |(𝔼[g_t | ℱ_t])_i| + β σ_{t,i}² ≤ G`,
`σ_{t,i} ≥ σMin > 0`, and learning rate `η = 1 / √T`. -/
theorem thm_adaptive_clipping {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {d : ℕ} (hd : 1 ≤ d)
    {X : Set (EuclideanSpace ℝ (Fin d))} {f : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {x g σ γ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {x₁ xStar : EuclideanSpace ℝ (Fin d)} {G β σMin : ℝ} {T : ℕ}
    (hT : 1 ≤ T) (hG : 0 < G) (hβ : 0 < β) (hσMin : 0 < σMin) (hxStar : xStar ∈ X)
    (hx₁ : ∀ ω, x 1 ω = x₁)
    (hx_step : ∀ ω, ∀ t ∈ Finset.Icc 1 T,
      x (t + 1) ω = x t ω - (Real.sqrt (T : ℝ))⁻¹ •
        uClipUpdate (fun s ↦ g s ω) (fun s ↦ γ s ω) t)
    (hg_meas : ∀ s, StronglyMeasurable[ℱ (s + 1)] (g s))
    (hγ_meas : ∀ s, 1 ≤ s → StronglyMeasurable[ℱ s] (γ s))
    (hg_bdd : ∀ s, 1 ≤ s → ∀ i : Fin d, ∀ᵐ ω ∂μ, |g s ω i| ≤ G)
    (hsub : ∀ s, 1 ≤ s → ∀ i : Fin d,
      IsCondSubgaussian (ℱ s) μ (fun ω ↦ g s ω i - (μ[g s | ℱ s]) ω i) (fun ω ↦ σ s ω i))
    (hσ_lo : ∀ s, 1 ≤ s → ∀ i : Fin d, ∀ᵐ ω ∂μ, σMin ≤ σ s ω i)
    (hγ : ∀ s, 1 ≤ s → ∀ i : Fin d, ∀ ω,
      γ s ω i = |(μ[g s | ℱ s]) ω i| + β * (σ s ω i) ^ 2)
    (hγ_bdd : ∀ s, 1 ≤ s → ∀ i : Fin d, ∀ᵐ ω ∂μ, γ s ω i ≤ G)
    (hgbar : ∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ,
      (μ[g t | ℱ t]) ω ∈ Optimization.subdiffOn X (f t) (x t ω))
    (hreg_int : Integrable (fun ω ↦ avgRegret f (fun s ↦ x s ω) xStar T) μ) :
    ∫ ω, avgRegret f (fun s ↦ x s ω) xStar T ∂μ ≤
      (16 * ((d : ℝ) * Real.sqrt (d : ℝ)) * G) / (β ^ 3 * σMin ^ 2 * Real.sqrt (T : ℝ)) +
        (4 * (2 + β) * Real.sqrt (d : ℝ) * G ^ 2 + (d : ℝ) * G ^ 2 + ‖x₁ - xStar‖ ^ 2) /
          (2 * Real.sqrt (T : ℝ)) +
        (8 * (d : ℝ) * β⁻¹ ^ 3 * σMin⁻¹ ^ 2 + (2 + β) * G) * (‖x₁ - xStar‖ / (T : ℝ)) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hT_ne : (T : ℝ) ≠ 0 := hT_pos.ne'
  have hγ_nn : ∀ s, 1 ≤ s → ∀ i : Fin d, ∀ᵐ ω ∂μ, 0 ≤ γ s ω i := fun s hs i ↦
    Eventually.of_forall fun ω ↦ by
      rw [hγ s hs i ω]; nlinarith [abs_nonneg ((μ[g s | ℱ s]) ω i), sq_nonneg (σ s ω i)]
  have hmain := uclip_expected_regret_of_bounds
    (γVec := γ) (Γ := fun _ ↦ Real.sqrt (d : ℝ) * G)
    (ΔPlus := 8 * (d : ℝ) * β⁻¹ ^ 3 * σMin⁻¹ ^ 2 + (2 + β) * G)
    hT hxStar hx₁ hx_step hg_meas hγ_meas hg_bdd hγ_nn hgbar
    (fun t ht ↦ by
      have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      filter_upwards [ae_ball_finset_conv Finset.univ fun i _ ↦ hγ_nn t ht1 i,
        ae_ball_finset_conv Finset.univ fun i _ ↦ hγ_bdd t ht1 i] with ω hnn hbdd
      rw [uClipUpdate_def]
      refine (norm_vecCoordClip_le fun i ↦ hnn i (Finset.mem_univ i)).trans ?_
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hG.le),
        EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt hd_pos.le]
      calc
        ∑ i : Fin d, (γ t ω i) ^ 2 ≤ ∑ _i : Fin d, G ^ 2 :=
          Finset.sum_le_sum fun i _ ↦
            pow_le_pow_left₀ (hnn i (Finset.mem_univ i)) (hbdd i (Finset.mem_univ i)) 2
        _ = (d : ℝ) * G ^ 2 := by simp)
    (fun t ht ↦ uClipCarry_adaptive_expectation_le hG hβ hσMin hg_meas hγ_meas hg_bdd hsub hσ_lo hγ
      (Finset.mem_Icc.mp ht).1)
    hreg_int
  generalize hsT_def : Real.sqrt (T : ℝ) = sT
  generalize hsd_def : Real.sqrt (d : ℝ) = sd
  generalize hΔPlus_def : 8 * (d : ℝ) * β⁻¹ ^ 3 * σMin⁻¹ ^ 2 + (2 + β) * G = ΔPlus
  generalize hdist_def : ‖x₁ - xStar‖ = dist
  have hsT_pos : 0 < sT := hsT_def ▸ Real.sqrt_pos.mpr hT_pos
  have hsd_sq : sd ^ 2 = (d : ℝ) := by rw [← hsd_def, Real.sq_sqrt hd_pos.le]
  have hcard : (Finset.Icc 1 T).card = T := by simp
  have hsum_Γ : ∑ _t ∈ Finset.Icc 1 T, sd * G = (T : ℝ) * (sd * G) := by
    simp [hcard, nsmul_eq_mul]
  have hsum_Γ2 : ∑ _t ∈ Finset.Icc 1 T, (sd * G) ^ 2 = (T : ℝ) * ((d : ℝ) * G ^ 2) := by
    have hsq : (sd * G) ^ 2 = (d : ℝ) * G ^ 2 := by rw [mul_pow, hsd_sq]
    simp [hsq, hcard, nsmul_eq_mul]
  have hst_T : sT * (T : ℝ)⁻¹ = sT⁻¹ := by
    have hsq : sT * sT = (T : ℝ) := hsT_def ▸ Real.mul_self_sqrt hT_pos.le
    calc sT * (T : ℝ)⁻¹ = sT * (sT * sT)⁻¹ := by rw [hsq]
      _ = sT⁻¹ := by rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hsT_pos.ne', one_mul]
  rw [hsT_def, hsd_def, hΔPlus_def, hdist_def, hsum_Γ, hsum_Γ2] at hmain
  exact hmain.trans_eq
    (adaptive_clipping_algebra (d : ℝ) (T : ℝ) sT sd G β σMin dist ΔPlus
      hT_ne hst_T hΔPlus_def.symm)

/-! ### 4. Concrete intended-domain joint non-vacuity witness -/

/-- Non-degenerate 2D (`d = 2`) stochastic convex optimization witness jointly satisfying every
hypothesis of `thm_uclip_convergence_simple` (and `thm_uclip_convergence`) with active gradient
clipping (`G = 2`, `γ₀ = 1`, `α = 1 / 2`) and nonzero carry buffer `‖Δ_2(true)‖ = 1`. -/
theorem exists_uClip_convergence_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (ℱ : Filtration ℕ mΩ) (X : Set (EuclideanSpace ℝ (Fin 2)))
      (f : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ)
      (x g : ℕ → Ω → EuclideanSpace ℝ (Fin 2))
      (x₁ xStar : EuclideanSpace ℝ (Fin 2)) (G α γ₀ : ℝ) (T : ℕ),
      1 ≤ T ∧ 0 < G ∧ 0 < α ∧ γ₀ ≤ G ∧ xStar ∈ X ∧
      (∀ ω, x 1 ω = x₁) ∧
      (∀ ω, ∀ t ∈ Finset.Icc 1 T,
        x (t + 1) ω = x t ω - (Real.sqrt (T : ℝ))⁻¹ •
          uClipUpdate (fun s ↦ g s ω) (fun _ ↦ WithLp.toLp 2 fun _ : Fin 2 ↦ γ₀) t) ∧
      (∀ s, StronglyMeasurable[ℱ (s + 1)] (g s)) ∧
      (∀ s, 1 ≤ s → ∀ i : Fin 2, ∀ᵐ ω ∂μ, |g s ω i| ≤ G) ∧
      (∀ s, 1 ≤ s → ∀ i : Fin 2, ∀ᵐ ω ∂μ, α ≤ γ₀ - |(μ[g s | ℱ s]) ω i|) ∧
      (∀ t ∈ Finset.Icc 1 T, ∀ᵐ ω ∂μ,
        (μ[g t | ℱ t]) ω ∈ Optimization.subdiffOn X (f t) (x t ω)) ∧
      Integrable (fun ω ↦ avgRegret f (fun s ↦ x s ω) xStar T) μ ∧
      (∃ ω, 0 < ‖uClipCarry (fun s ↦ g s ω)
        (fun _ ↦ WithLp.toLp 2 fun _ : Fin 2 ↦ γ₀) 2‖) := by
  let μ : Measure Bool := (2 : ℝ≥0∞)⁻¹ • Measure.count
  have hprob : IsProbabilityMeasure μ := ⟨by
    rw [smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card, Fintype.card_bool,
      smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
    { seq n := if n ≤ 1 then ⊥ else ⊤
      mono' := fun n m hnm ↦ by
        dsimp only; split_ifs with h1 h2 h3
        · exact le_rfl
        · exact bot_le
        · omega
        · exact le_rfl
      le' := fun n ↦ by split_ifs <;> [exact bot_le; exact le_rfl] }
  let X : Set (EuclideanSpace ℝ (Fin 2)) := {y | ∀ i : Fin 2, y i ∈ Set.Icc (-2 : ℝ) 2}
  let f : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ y ↦ y 0
  let x₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (-2)
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let g : ℕ → Bool → EuclideanSpace ℝ (Fin 2) := fun s b ↦
    if s = 1 then (if b then (2 : ℝ) • e0 else (-1 : ℝ) • e0) else 0
  let x : ℕ → Bool → EuclideanSpace ℝ (Fin 2) := fun t b ↦
    if t ≤ 1 then x₁ else x₁ - (1 : ℝ) • uClipUpdate (fun s ↦ g s b)
      (fun _ ↦ WithLp.toLp 2 fun _ : Fin 2 ↦ (1 : ℝ)) 1
  have hX_conv : Convex ℝ X := by
    intro a ha b hb u v hu hv huv i
    have hai := ha i; have hbi := hb i
    simp only [Set.mem_Icc] at hai hbi
    simp only [Set.mem_Icc, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    constructor <;> nlinarith
  have hμ_atom : ∀ b : Bool, μ.real {b} = 1 / 2 := fun _ ↦ by simp [Measure.real, μ, smul_apply]
  have hce1 : μ[g 1 | ℱ 1] = fun _ ↦ (1 / 2 : ℝ) • e0 := by
    rw [show ℱ 1 = ⊥ by simp [ℱ], condExp_bot]
    ext _ i; fin_cases i
    · rw [integral_fintype Integrable.of_finite]
      simp [hμ_atom, g, e0]; norm_num
    · rw [integral_fintype Integrable.of_finite]
      simp [hμ_atom, g, e0]
  refine ⟨Bool, inferInstance, μ, hprob, ℱ, X, f, x, g, x₁, 0, 2, 1 / 2, 1, 1,
    le_rfl, by norm_num, by norm_num, by norm_num, by simp [X], fun _ ↦ by simp [x],
    fun b t ht ↦ ?_, fun s ↦ ?_, fun s _ i ↦ Eventually.of_forall fun b ↦ ?_,
    fun s hs i ↦ ?_, fun t ht ↦ Eventually.of_forall fun b ↦ ?_,
    Integrable.of_finite, ⟨true, ?_⟩⟩
  · obtain rfl : t = 1 := by simp only [Finset.mem_Icc] at ht; omega
    simp [x]
  · by_cases hs1 : s = 1
    · subst hs1; rw [show ℱ 2 = ⊤ by simp [ℱ]]
      exact Measurable.stronglyMeasurable fun _ _ ↦ trivial
    · rw [show g s = fun _ ↦ 0 by ext b; simp [g, hs1]]
      exact @stronglyMeasurable_const Bool _ (ℱ (s + 1)) _ 0
  · by_cases hs1 : s = 1
    · subst hs1; cases b <;> fin_cases i <;> simp [g, e0]
    · simp [g, hs1]
  · by_cases hs1 : s = 1
    · subst hs1; rw [hce1]; refine Eventually.of_forall fun _ ↦ ?_
      fin_cases i <;> simp [e0] <;> norm_num
    · have hgs0 : g s = fun _ ↦ 0 := by ext b; simp [g, hs1]
      have hce0 : μ[g s | ℱ s] =ᵐ[μ] 0 := by
        rw [hgs0]; exact Eventually.of_forall fun _ ↦ by simp
      filter_upwards [hce0] with b hb
      rw [hb]; simp; norm_num
  · obtain rfl : t = 1 := by simp only [Finset.mem_Icc] at ht; omega
    rw [hce1]; simp only [x, le_rfl, ↓reduceIte]
    have hx1X : x₁ ∈ X := fun i ↦ by fin_cases i <;> simp [x₁]
    rw [Optimization.mem_subdiffOn_iff hx1X]
    intro y hyX
    have hinner : ⟪(1 / 2 : ℝ) • e0, y - x₁⟫_ℝ = (1 / 2 : ℝ) * (y 0 - (-2)) := by
      rw [real_inner_smul_left, show e0 = EuclideanSpace.single 0 1 from rfl,
        EuclideanSpace.inner_single_left]
      simp [x₁]
    have hy0 : -2 ≤ y 0 := (hyX 0).1
    change f 1 x₁ + ⟪(1 / 2 : ℝ) • e0, y - x₁⟫_ℝ ≤ f 1 y
    have hfy : f 1 y = y 0 := rfl
    have hfx1 : f 1 x₁ = -2 := by simp [f, x₁]
    linarith
  · have hcarry : uClipCarry (fun s ↦ g s true)
        (fun _ ↦ WithLp.toLp 2 fun _ : Fin 2 ↦ (1 : ℝ)) 2 = e0 := by
      ext i; fin_cases i
      · change uClipCarry (fun s ↦ g s true)
            (fun _ ↦ WithLp.toLp 2 fun _ : Fin 2 ↦ (1 : ℝ)) 2 0 = e0 0
        simp only [uClipCarry_apply, scalarUClipCarry_succ _ _ le_rfl, scalarUClipUpdate_def,
          scalarUClipCarry_one, add_zero]
        have hg1 : g 1 true 0 = 2 := by simp [g, e0]
        rw [hg1, coordClip_of_ge zero_le_one (by norm_num)]
        simp [e0]; norm_num
      · change uClipCarry (fun s ↦ g s true)
            (fun _ ↦ WithLp.toLp 2 fun _ : Fin 2 ↦ (1 : ℝ)) 2 1 = e0 1
        simp only [uClipCarry_apply, scalarUClipCarry_succ _ _ le_rfl, scalarUClipUpdate_def,
          scalarUClipCarry_one, add_zero]
        have hg1 : g 1 true 1 = 0 := by simp [g, e0]
        rw [hg1, coordClip_zero_left zero_le_one]
        simp [e0]
    rw [hcarry, show ‖e0‖ = 1 by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq]; simp [e0]]
    exact zero_lt_one

end Papers.arxiv_2302_02971
