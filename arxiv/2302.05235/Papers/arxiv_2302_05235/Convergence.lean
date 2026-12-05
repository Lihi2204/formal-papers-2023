module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhijit Biswas, David I. Ketcheson,
   "Multiple-Relaxation Runge Kutta Methods for Conservative Dynamical Systems",
   arXiv:2302.05235, https://arxiv.org/abs/2302.05235, DOI:
   https://doi.org/10.1007/s10915-023-02312-4. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05235.Accuracy
public import Papers.arxiv_2302_05235.Existence
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta

/-!
# Combined Existence, Accuracy, and Global Convergence of MRRK Methods

Formalizes the combined existence–conservation–accuracy theorems and global discrete Grönwall
convergence estimates for Sections 2, 4, and 5 of Biswas and Ketcheson (`arXiv:2302.05235`):
- Simultaneous local existence, conservation, and order-`(p - 1)` / order-`p` accuracy under
  invertible gradient–direction matrix `B` (`IsUnit B.det`) and for single-invariant RRK
  (`body.tex:115, 169-264`).
- Fixed-step order-`(p - 1)` and adapted-grid order-`p` discrete Grönwall global error bounds.

## Main declarations

- `mrrk_existence_conservation_accuracy`, `rrk_existence_conservation_accuracy`.
- `norm_rrkFixed_iterate_sub_le_gronwallEnvelope`, `norm_mrrkSeq_sub_le_gronwallEnvelope`,
  `norm_mrrkAdapted_sub_le_gronwallEnvelope`.

## Source correspondence

- `body.tex` (`arXiv:2302.05235`):
  - Section 2 (`body.tex:115`): `rrk_existence_conservation_accuracy`,
    `norm_rrkFixed_iterate_sub_le_gronwallEnvelope`.
  - Section 4–5 (`body.tex:169-264, 360`): `mrrk_existence_conservation_accuracy`,
    `norm_mrrkSeq_sub_le_gronwallEnvelope`, `norm_mrrkAdapted_sub_le_gronwallEnvelope`.

## Formalization Notes

See `Papers/arxiv_2302_05235/Obstructions.lean` and `README.md#formalization-notes` for the `ℓ ≥ 2`
embedded-RK
rank-1 collapse (`body.tex:152, 172`); `mrrk_existence_conservation_accuracy` states the
combined existence–conservation–accuracy theorem for general increment directions
`d : ℝ → Fin ℓ → Euc m`.
-/

public section

namespace Papers.arxiv_2302_05235

section Convergence

open scoped Asymptotics Topology
open Filter Metric
open NumericalAnalysis (EmbeddedButcherSet)
open ButcherTableau (HasLocalOrderAt hasLocalOrderAt_iff HasOrder
  contDiffAt_solution_of_hasDerivAt stageOutNonauto_apply)
open NumericalAnalysis.EmbeddedButcherSet (mrrkDirection mrrkDirection_apply mrrkDirOp
  mrrkDirOp_apply mrrkGradDirMatrix mrrkGradDirMatrix_apply mrrkStepUpdate mrrkStepUpdate_apply
  mrrkTotalGamma mrrkTotalTime mrrkUpdate_apply norm_mrrkDirOp_le)

local notation "Euc" n:arg => EuclideanSpace ℝ (Fin n)

private lemma euc1_norm_eq (v : Euc 1) : ‖v‖ = |v 0| := by
  have hv := congrArg (‖·‖) (show v = v 0 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) by
    ext i; fin_cases i; simp)
  simpa [norm_smul, PiLp.norm_single] using hv

section CombinedExistenceAndAccuracy

/-- Combined Section 4 existence, conservation, and order-`p` accuracy theorem
(`body.tex:169-264`) for general base updates `uNext : ℝ → Euc m` (`HasLocalOrderAt uNext u t₀ p`,
`p ≥ 2`) and search directions `d : ℝ → Fin ℓ → Euc m` satisfying
`Δt • d Δt i = Δt • u'(t₀ + Δt) + O(Δt²)` and invertible gradient–direction matrix `B`
(`IsUnit B.det`). There exist `r ∈ (0, 1)`, `δ > 0`, and locally unique `γ(Δt)` achieving exact
conservation `G(u^{n+1}_γ) = G(u^n)`, size `γ_i = O(Δt^{p-1})`, order `p - 1` at `t₀ + Δt`, and
order `p` at `t₀ + (1 + Γ) Δt`. -/
theorem mrrk_existence_conservation_accuracy {m ℓ : ℕ}
    {G : Euc m → Euc ℓ} {f : ℝ → Euc m → Euc m} {D : Set (ℝ × Euc m)}
    {u uNext : ℝ → Euc m} {t₀ : ℝ} {d : ℝ → Fin ℓ → Euc m} {p : ℕ} (hp : 2 ≤ p)
    (hord : HasLocalOrderAt uNext u t₀ p) (hu2 : ContDiffAt ℝ 2 u t₀)
    (hG : ContDiffAt ℝ 2 G (u t₀)) (hinv : IsConservedInvariantOn G f D)
    (hD : ∀ᶠ t in 𝓝 t₀, (t, u t) ∈ D) (hu : ∀ᶠ t in 𝓝 t₀, HasDerivAt u (f t (u t)) t)
    (hi : ∀ i : Fin ℓ,
      (fun Δt : ℝ ↦ Δt • d Δt i - Δt • deriv u (t₀ + Δt)) =O[𝓝[≥] 0] fun Δt : ℝ ↦ Δt ^ 2)
    (B : Matrix (Fin ℓ) (Fin ℓ) ℝ) (hB_unit : IsUnit B.det)
    (hB : ∀ r j : Fin ℓ,
      (fun Δt : ℝ ↦ mrrkGradDirMatrix (fderiv ℝ G (uNext Δt)) (d Δt) r j - Δt * B r j)
        =O[𝓝[≥] 0] fun Δt : ℝ ↦ Δt ^ 2) :
    ∃ r > 0, ∃ δ > 0, ∃ γ : ℝ → Euc ℓ, r < 1 ∧ γ 0 = 0 ∧
      (∀ Δt ∈ Set.Ioo 0 δ, γ Δt ∈ closedBall (0 : Euc ℓ) r ∧
        HasMRRKConservation G (uNext Δt) Δt (d Δt) (u t₀) (WithLp.ofLp (γ Δt)) ∧
        (∀ γ' ∈ closedBall (0 : Euc ℓ) r,
          HasMRRKConservation G (uNext Δt) Δt (d Δt) (u t₀) (WithLp.ofLp γ') →
            γ' = γ Δt)) ∧
      (∀ i : Fin ℓ, (fun Δt : ℝ ↦ γ Δt i) =O[𝓝[≥] 0] fun Δt : ℝ ↦ Δt ^ (p - 1)) ∧
      HasLocalOrderAt
        (fun Δt ↦ mrrkStepUpdate (uNext Δt) Δt (d Δt) (WithLp.ofLp (γ Δt)))
        u t₀ (p - 1) ∧
      (fun Δt : ℝ ↦ mrrkStepUpdate (uNext Δt) Δt (d Δt) (WithLp.ofLp (γ Δt)) -
        u (mrrkTotalTime t₀ Δt (mrrkTotalGamma (WithLp.ofLp (γ Δt))))) =O[𝓝[≥] 0]
        fun Δt : ℝ ↦ Δt ^ (p + 1) := by
  have hinv_bo : (fun Δt : ℝ ↦ G (uNext Δt) - G (u t₀)) =O[𝓝[≥] 0]
      fun Δt : ℝ ↦ Δt ^ (p + 1) :=
    invariant_defect_bigO_of_hasLocalOrderAt (hG.of_le (by norm_num)) hinv hD hu hord
  rcases hinv_bo.bound with ⟨C_inv₀, hC_inv₀⟩
  let C_inv := max C_inv₀ 0
  have hu_cont : ContinuousAt u t₀ := hu.self_of_nhds.continuousAt
  have hu_t : Tendsto (fun Δt : ℝ ↦ u (t₀ + Δt)) (𝓝[≥] 0) (𝓝 (u t₀)) :=
    hu_cont.tendsto.comp (by
      simpa using ((by fun_prop : Continuous fun Δt : ℝ ↦ t₀ + Δt).tendsto 0).mono_left
        nhdsWithin_le_nhds)
  have huNext_t : Tendsto uNext (𝓝[≥] 0) (𝓝 (u t₀)) := by
    have h0 : Tendsto (fun Δt : ℝ ↦ uNext Δt - u (t₀ + Δt)) (𝓝[≥] 0) (𝓝 0) :=
      ((hasLocalOrderAt_iff _ _ _ _).mp hord).trans_tendsto <| by
        simpa [zero_pow (Nat.succ_ne_zero p)] using
          ((continuous_pow (p + 1)).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    simpa [sub_add_cancel] using h0.add hu_t
  have hdu_bd : ∀ᶠ Δt in 𝓝[≥] 0, ‖deriv u (t₀ + Δt)‖ ≤ ‖deriv u t₀‖ + 1 := by
    have hu1 : ContDiffAt ℝ 1 (deriv u) t₀ := hu2.derivWithin (by norm_num)
    have hcont : ContinuousAt (fun Δt : ℝ ↦ deriv u (t₀ + Δt)) 0 :=
      hu1.continuousAt.comp_of_eq (by fun_prop) (add_zero t₀)
    filter_upwards [(Metric.tendsto_nhds.mp hcont.tendsto 1 zero_lt_one).filter_mono
      nhdsWithin_le_nhds] with Δt hΔt
    rw [add_zero, dist_eq_norm] at hΔt
    linarith [norm_sub_norm_le (deriv u (t₀ + Δt)) (deriv u t₀)]
  have hmono : (𝓝[>] (0 : ℝ)) ≤ 𝓝[≥] 0 := nhdsWithin_mono 0 Set.Ioi_subset_Ici_self
  have hdi_ev : ∀ i : Fin ℓ,
      ∃ C ≥ 0, ∀ᶠ Δt in 𝓝[>] 0, ‖d Δt i‖ ≤ ‖deriv u t₀‖ + 1 + C := fun i ↦ by
    rcases (hi i).bound with ⟨C, hC⟩
    refine ⟨max C 0, le_max_right _ _, ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (zero_lt_one' ℝ)),
      hmono hdu_bd, hmono hC] with Δt (hpos : (0 : ℝ) < Δt) (hlt1 : Δt < 1) hdu hle
    rw [Real.norm_eq_abs, abs_pow, abs_of_pos hpos] at hle
    have hle' : ‖Δt • (d Δt i - deriv u (t₀ + Δt))‖ ≤ max C 0 * Δt ^ 2 := by
      simpa [smul_sub] using
        hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    have hdiff : ‖d Δt i - deriv u (t₀ + Δt)‖ ≤ max C 0 := calc
      ‖d Δt i - deriv u (t₀ + Δt)‖
          = Δt⁻¹ * ‖Δt • (d Δt i - deriv u (t₀ + Δt))‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, ← mul_assoc,
              inv_mul_cancel₀ hpos.ne', one_mul]
      _ ≤ Δt⁻¹ * (max C 0 * Δt ^ 2) := mul_le_mul_of_nonneg_left hle' (by positivity)
      _ = max C 0 * Δt := by field_simp
      _ ≤ max C 0 * 1 := mul_le_mul_of_nonneg_left hlt1.le (le_max_right _ _)
      _ = max C 0 := mul_one _
    have htri : ‖d Δt i‖ ≤ ‖deriv u (t₀ + Δt)‖ + ‖d Δt i - deriv u (t₀ + Δt)‖ := by
      simpa [add_sub_cancel] using norm_add_le (deriv u (t₀ + Δt)) (d Δt i - deriv u (t₀ + Δt))
    linarith
  let M_D : ℝ := ∑ i : Fin ℓ, (‖deriv u t₀‖ + 1 + Classical.choose (hdi_ev i))
  have hMD0 : 0 ≤ M_D := Finset.sum_nonneg fun i _ ↦ by
    have := (Classical.choose_spec (hdi_ev i)).1; positivity
  have hdir_bd : ∀ᶠ Δt in 𝓝[>] 0, ‖mrrkDirOp (d Δt)‖ ≤ M_D := by
    have hall_i : ∀ᶠ Δt in 𝓝[>] 0,
        ∀ i : Fin ℓ, ‖d Δt i‖ ≤ ‖deriv u t₀‖ + 1 + Classical.choose (hdi_ev i) :=
      Filter.eventually_all.mpr fun i ↦ (Classical.choose_spec (hdi_ev i)).2
    filter_upwards [hall_i] with Δt hΔt
    exact (norm_mrrkDirOp_le (d Δt)).trans (Finset.sum_le_sum fun i _ ↦ hΔt i)
  have hB_ex : ∃ C_B ≥ 0, ∀ᶠ Δt in 𝓝[≥] 0, ∀ r j : Fin ℓ,
      |mrrkGradDirMatrix (fderiv ℝ G (uNext Δt)) (d Δt) r j - Δt * B r j| ≤ C_B * Δt ^ 2 := by
    have hch : ∀ p : Fin ℓ × Fin ℓ, ∃ C ≥ 0, ∀ᶠ Δt in 𝓝[≥] 0,
        |mrrkGradDirMatrix (fderiv ℝ G (uNext Δt)) (d Δt) p.1 p.2 - Δt * B p.1 p.2| ≤
          C * Δt ^ 2 := fun p ↦ by
      rcases (hB p.1 p.2).bound with ⟨C, hC⟩
      refine ⟨max C 0, le_max_right _ _, ?_⟩
      filter_upwards [hC] with Δt hΔt
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, sq_abs] at hΔt
      exact hΔt.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    let C_B : ℝ := ∑ p : Fin ℓ × Fin ℓ, Classical.choose (hch p)
    refine ⟨C_B, Finset.sum_nonneg fun p _ ↦ (Classical.choose_spec (hch p)).1, ?_⟩
    rw [Filter.eventually_all]
    intro r
    rw [Filter.eventually_all]
    intro j
    filter_upwards [(Classical.choose_spec (hch (r, j))).2] with Δt hΔt
    refine hΔt.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    exact Finset.single_le_sum (fun p _ ↦ (Classical.choose_spec (hch p)).1)
      (Finset.mem_univ (r, j))
  rcases hB_ex with ⟨C_B, hCB0, hB_ev⟩
  have hinv_ev : ∀ᶠ Δt in 𝓝[≥] 0, ‖G (uNext Δt) - G (u t₀)‖ ≤ C_inv * Δt ^ (p + 1) := by
    filter_upwards [self_mem_nhdsWithin, hC_inv₀] with Δt h0 hle
    rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg h0] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg h0 _))
  have hall : ∀ᶠ Δt in 𝓝[>] 0,
      ‖G (uNext Δt) - G (u t₀)‖ ≤ C_inv * Δt ^ (p + 1) ∧
      ‖mrrkDirOp (d Δt)‖ ≤ M_D ∧
      ∀ r j : Fin ℓ,
        |mrrkGradDirMatrix (fderiv ℝ G (uNext Δt)) (d Δt) r j - Δt * B r j| ≤ C_B * Δt ^ 2 :=
    (hinv_ev.filter_mono hmono).and (hdir_bd.and (hB_ev.filter_mono hmono))
  rcases Metric.mem_nhdsWithin_iff.mp hall with ⟨δ₀, hδ₀, hsub⟩
  let uNext' (Δt : ℝ) : Euc m := if Δt = 0 then u t₀ else uNext |Δt|
  let d' (Δt : ℝ) : Fin ℓ → Euc m := if 0 < Δt then d Δt else if Δt < 0 then -d (-Δt) else 0
  have huNext'_t : Tendsto uNext' (𝓝 0) (𝓝 (u t₀)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    rcases Metric.mem_nhdsWithin_iff.mp (huNext_t (ball_mem_nhds (u t₀) hε)) with
      ⟨δ₁, hδ₁, hsub₁⟩
    filter_upwards [ball_mem_nhds (0 : ℝ) hδ₁] with Δt hΔt
    by_cases h0 : Δt = 0
    · simpa [uNext', h0] using hε
    · have hmem : |Δt| ∈ ball (0 : ℝ) δ₁ ∩ Set.Ici 0 :=
        ⟨by simpa [Real.dist_eq] using hΔt, abs_nonneg Δt⟩
      simpa [uNext', h0] using hsub₁ hmem
  have hm_d' : ∀ Δt, mrrkDirOp (d' Δt) =
      if 0 < Δt then mrrkDirOp (d Δt)
      else if Δt < 0 then -mrrkDirOp (d (-Δt)) else 0 := fun Δt ↦ by
    dsimp only [d']
    split_ifs
    · rfl
    · ext1 γ; simp [mrrkDirOp_apply]
    · ext1 γ; simp [mrrkDirOp_apply]
  have hpos_mem : ∀ {Δt : ℝ}, Δt ≠ 0 → |Δt| < δ₀ → |Δt| ∈ ball (0 : ℝ) δ₀ ∩ Set.Ioi 0 :=
    fun {Δt} h0 hlt ↦ ⟨by simpa [Real.dist_eq] using hlt, abs_pos.mpr h0⟩
  rcases existsUnique_mrrk_conservation_of_isUnit_det (G := G) (uNext := uNext') (d := d')
      (u₀ := u t₀) (p := p) (δ₀ := δ₀) (C_inv := C_inv) (M_D := M_D) (C_B := C_B)
      hp hδ₀ hG
      (fun Δt hΔt ↦ by
        by_cases h0 : Δt = 0
        · simp [uNext', h0]
        · have hmem := (hsub (hpos_mem h0 hΔt)).1
          simpa [uNext', h0, sq_abs] using hmem)
      (fun Δt hΔt ↦ by
        rw [hm_d']
        split_ifs with h1 h2
        · have hmem := (hsub (hpos_mem h1.ne' hΔt)).2.1
          rwa [abs_of_pos h1] at hmem
        · have hmem := (hsub (hpos_mem h2.ne hΔt)).2.1
          rw [abs_of_neg h2] at hmem
          simpa [norm_neg] using hmem
        · simpa using hMD0)
      huNext'_t B hB_unit
      (fun Δt hΔt r j ↦ by
        by_cases h1 : 0 < Δt
        · have hmem := (hsub (hpos_mem h1.ne' hΔt)).2.2 r j
          rw [abs_of_pos h1] at hmem
          simpa only [uNext', d', h1.ne', ↓reduceIte, h1, abs_of_pos h1, sq_abs] using hmem
        · by_cases h2 : Δt < 0
          · have hmem := (hsub (hpos_mem h2.ne hΔt)).2.2 r j
            have habs : |Δt| = -Δt := abs_of_neg h2
            rw [habs] at hmem
            have hsign : mrrkGradDirMatrix (fderiv ℝ G (uNext (-Δt))) (-d (-Δt)) r j -
                Δt * B r j =
                -(mrrkGradDirMatrix (fderiv ℝ G (uNext (-Δt))) (d (-Δt)) r j -
                  (-Δt) * B r j) := by
              simp only [mrrkGradDirMatrix_apply, Pi.neg_apply, map_neg, WithLp.ofLp_neg]; ring
            simpa only [uNext', d', h2.ne, ↓reduceIte, h1, h2, habs, hsign, abs_neg,
              sq_abs] using hmem
          · have h0 : Δt = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
            subst h0
            simp [uNext', d']) with
      ⟨r, hr, δ, hδ, γ, hr1, hγ0, hbr⟩
  have hγ_bigO : ∀ i : Fin ℓ,
      (fun Δt : ℝ ↦ γ Δt i) =O[𝓝[≥] 0] fun Δt : ℝ ↦ Δt ^ (p - 1) := fun i ↦ by
    refine Asymptotics.isBigO_iff.mpr
      ⟨2 * ‖B⁻¹.toEuclideanLin.toContinuousLinearMap‖ * C_inv, ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with Δt h0 hδ'
    rcases eq_or_lt_of_le h0 with rfl | hpos
    · simp [hγ0, zero_pow (by omega : p - 1 ≠ 0)]
    · have hm : Δt ∈ Set.Ioo (-δ) δ \ {0} := ⟨⟨by linarith, hδ'⟩, hpos.ne'⟩
      have hnb := (hbr Δt hm).2.2.2.2
      have hi_le : |γ Δt i| ≤ ‖γ Δt‖ := PiLp.norm_apply_le (γ Δt) i
      exact hi_le.trans (by simpa [Real.norm_eq_abs, abs_pow, abs_of_pos hpos] using hnb)
  have hacc := mrrkStepUpdate_accuracy_of_local hp hu2 hord hi hγ_bigO
  refine ⟨r, hr, δ, hδ, γ, hr1, hγ0, fun Δt hΔt ↦ ?_, hγ_bigO, hacc.1, hacc.2⟩
  have hm : Δt ∈ Set.Ioo (-δ) δ \ {0} := ⟨⟨by linarith [hΔt.1], hΔt.2⟩, hΔt.1.ne'⟩
  have ⟨hmB, _, hcons, huniq, _⟩ := hbr Δt hm
  have habs : |Δt| = Δt := abs_of_pos hΔt.1
  have hu_eq : uNext' Δt = uNext Δt := by simp [uNext', hΔt.1.ne', habs]
  have hd_eq : d' Δt = d Δt := by simp [d', hΔt.1]
  refine ⟨hmB, by rwa [hu_eq, hd_eq] at hcons, fun γ' hγ' hc' ↦
    huniq γ' hγ' (Or.inr (by rwa [hu_eq, hd_eq]))⟩

/-- Combined Section 2 (`body.tex:115`) existence, conservation, and order-`p` accuracy theorem
for single-invariant RRK methods. -/
theorem rrk_existence_conservation_accuracy {s m : ℕ} (T : ButcherTableau s) {G : Euc m → ℝ}
    {f : ℝ → Euc m → Euc m} {D : Set (ℝ × Euc m)} {u : ℝ → Euc m} {t₀ : ℝ} {Y : ℝ → Fin s → Euc m}
    {p : ℕ} (hp : 2 ≤ p) (hord : T.HasOrder.{0} p)
    (hf : ContDiffAt ℝ p (Function.uncurry f) (t₀, u t₀)) (hG : ContDiffAt ℝ 2 G (u t₀))
    (hinv : IsConservedInvariantOn G f D) (hD : ∀ᶠ t in 𝓝 t₀, (t, u t) ∈ D)
    (hu : ∀ᶠ t in 𝓝 t₀, HasDerivAt u (f t (u t)) t)
    (hY : ∀ᶠ Δt in 𝓝[≥] 0, T.IsStageSolutionNonauto f t₀ Δt (u t₀) (Y Δt))
    (hYt : Tendsto Y (𝓝[≥] 0) (𝓝 (fun _ : Fin s ↦ u t₀)))
    (hhess : fderiv ℝ (fderiv ℝ G) (u t₀) (f t₀ (u t₀)) (f t₀ (u t₀)) ≠ 0)
    (hB : (fun Δt : ℝ ↦
        fderiv ℝ G (T.stageOutNonauto f t₀ Δt (u t₀) (Y Δt))
          (∑ j : Fin s, T.weights j • f (t₀ + Δt * T.nodes j) (Y Δt j)) -
        Δt * ((1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ G) (u t₀) (f t₀ (u t₀)) (f t₀ (u t₀)))) =O[𝓝[≥] 0]
      fun Δt : ℝ ↦ Δt ^ 2) :
    ∃ r > 0, ∃ δ > 0, ∃ γ_RRK : ℝ → ℝ, r < 1 ∧ γ_RRK 0 = 1 ∧
      (∀ Δt ∈ Set.Ioo 0 δ, |γ_RRK Δt - 1| ≤ r ∧
        G (rrkUpdate T f t₀ Δt (u t₀) (Y Δt) (γ_RRK Δt)) = G (u t₀) ∧
        (∀ γ' : ℝ, |γ' - 1| ≤ r →
          G (rrkUpdate T f t₀ Δt (u t₀) (Y Δt) γ') = G (u t₀) → γ' = γ_RRK Δt)) ∧
      ((fun Δt : ℝ ↦ γ_RRK Δt - 1) =O[𝓝[≥] 0] fun Δt : ℝ ↦ Δt ^ (p - 1)) ∧
      HasLocalOrderAt (fun Δt ↦ rrkUpdate T f t₀ Δt (u t₀) (Y Δt) (γ_RRK Δt)) u t₀ (p - 1) ∧
      (fun Δt : ℝ ↦ rrkUpdate T f t₀ Δt (u t₀) (Y Δt) (γ_RRK Δt) -
        u (rrkTime t₀ Δt (γ_RRK Δt))) =O[𝓝[≥] 0] fun Δt : ℝ ↦ Δt ^ (p + 1) := by
  let TE : EmbeddedButcherSet s 1 := ⟨T.matrix, fun _ ↦ T.weights, T.nodes⟩
  have hTE : TE.toButcherTableau 0 = T := by ext <;> rfl
  let ΦE : ℝ →L[ℝ] Euc 1 :=
    ((EuclideanSpace.equiv (Fin 1) ℝ).symm : (Fin 1 → ℝ) →L[ℝ] Euc 1).comp
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ)
  let G₁ : Euc m → Euc 1 := ΦE ∘ G
  have hG₁_cd : ContDiffAt ℝ 2 G₁ (u t₀) := (ΦE.contDiff.contDiffAt).comp (u t₀) hG
  have hG₁_inv : IsConservedInvariantOn G₁ f D := fun p hp ↦ by
    rcases hinv p hp with ⟨hd, hz⟩
    have hfd : HasFDerivAt G₁ (ΦE.comp (fderiv ℝ G p.2)) p.2 :=
      ΦE.hasFDerivAt.comp p.2 hd.hasFDerivAt
    exact ⟨hfd.differentiableAt, by rw [hfd.fderiv]; simp [hz]⟩
  let B₁ : Matrix (Fin 1) (Fin 1) ℝ :=
    !![(1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ G) (u t₀) (f t₀ (u t₀)) (f t₀ (u t₀))]
  have hB₁_u : IsUnit B₁.det := by
    rw [Matrix.det_fin_one]; exact (mul_ne_zero (by norm_num) hhess).isUnit
  let uNext : ℝ → Euc m := fun Δt ↦ T.stageOutNonauto f t₀ Δt (u t₀) (Y Δt)
  let d : ℝ → Fin 1 → Euc m := fun Δt ↦ TE.mrrkDirection f t₀ Δt (Y Δt)
  have hord0 : HasLocalOrderAt uNext u t₀ p :=
    hord (by simpa [max_eq_left (by omega : 1 ≤ p)] using hf) hu hY hYt
  have hu2 : ContDiffAt ℝ 2 u t₀ :=
    (contDiffAt_solution_of_hasDerivAt p hf hu).of_le
      (by exact_mod_cast (by omega : 2 ≤ p + 1))
  have hi : ∀ i : Fin 1,
      (fun Δt : ℝ ↦ Δt • d Δt i - Δt • deriv u (t₀ + Δt)) =O[𝓝[≥] 0] fun Δt : ℝ ↦ Δt ^ 2 :=
    fun i ↦ by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact mrrkDirection_smul_sub_deriv_eq_bigO TE 0 hu2 (hord0.mono (by omega : 1 ≤ p))
  have hB₁ : ∀ r j : Fin 1,
      (fun Δt : ℝ ↦ mrrkGradDirMatrix (fderiv ℝ G₁ (uNext Δt)) (d Δt) r j - Δt * B₁ r j)
        =O[𝓝[≥] 0] fun Δt : ℝ ↦ Δt ^ 2 := fun r j ↦ by
    obtain rfl : r = 0 := Subsingleton.elim _ _; obtain rfl : j = 0 := Subsingleton.elim _ _
    have hfd_pt : ∀ x : Euc m, DifferentiableAt ℝ G x →
        fderiv ℝ G₁ x = ΦE.comp (fderiv ℝ G x) := fun x hx ↦
      (ΦE.hasFDerivAt.comp x hx.hasFDerivAt).fderiv
    have huNext_d : ∀ᶠ Δt in 𝓝[≥] 0, DifferentiableAt ℝ G (uNext Δt) := by
      have hu_t : Tendsto (fun Δt : ℝ ↦ u (t₀ + Δt)) (𝓝[≥] 0) (𝓝 (u t₀)) :=
        hu.self_of_nhds.continuousAt.tendsto.comp (by
          simpa using ((by fun_prop : Continuous fun Δt : ℝ ↦ t₀ + Δt).tendsto 0).mono_left
            nhdsWithin_le_nhds)
      have huNext_t : Tendsto uNext (𝓝[≥] 0) (𝓝 (u t₀)) := by
        have h0 : Tendsto (fun Δt : ℝ ↦ uNext Δt - u (t₀ + Δt)) (𝓝[≥] 0) (𝓝 0) :=
          ((hasLocalOrderAt_iff _ _ _ _).mp hord0).trans_tendsto <| by
            simpa [zero_pow (Nat.succ_ne_zero p)] using
              ((continuous_pow (p + 1)).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
        simpa [sub_add_cancel] using h0.add hu_t
      exact huNext_t ((hG.eventually (by simp)).mono fun x hx ↦ hx.differentiableAt (by simp))
    refine hB.congr' ?_ Filter.EventuallyEq.rfl
    filter_upwards [huNext_d] with Δt hdx
    rw [mrrkGradDirMatrix_apply, hfd_pt _ hdx]
    simp [ΦE, TE, B₁, uNext, d, mrrkDirection_apply]
  rcases mrrk_existence_conservation_accuracy hp hord0 hu2 hG₁_cd hG₁_inv hD hu hi
      B₁ hB₁_u hB₁ with
    ⟨r, hr, δ, hδ, γ, hr1, hγ0, hstep, hγO, hacc1, hacc2⟩
  let γ_RRK : ℝ → ℝ := fun Δt ↦ 1 + γ Δt 0
  have huPt : ∀ Δt, mrrkStepUpdate (uNext Δt) Δt (d Δt) (WithLp.ofLp (γ Δt)) =
      rrkUpdate T f t₀ Δt (u t₀) (Y Δt) (γ_RRK Δt) := fun Δt ↦ by
    have heq := mrrkUpdate_finOne_eq_rrkUpdate TE f t₀ Δt (u t₀) (Y Δt) (WithLp.ofLp (γ Δt))
    rw [hTE] at heq
    simpa [mrrkUpdate_apply, hTE, uNext, d, γ_RRK] using heq
  have htPt : ∀ Δt, mrrkTotalTime t₀ Δt (mrrkTotalGamma (WithLp.ofLp (γ Δt))) =
      rrkTime t₀ Δt (γ_RRK Δt) := fun Δt ↦ by
    rw [mrrkTotalTime_finOne_eq_rrkTime]
  refine ⟨r, hr, δ, hδ, γ_RRK, hr1, by simp [γ_RRK, hγ0], fun Δt hΔt ↦ ?_,
    by simpa [γ_RRK] using hγO 0, by simpa only [huPt] using hacc1,
    by simpa only [huPt, htPt] using hacc2⟩
  rcases hstep Δt hΔt with ⟨hm, hcons, huniq⟩
  have hm_abs : |γ_RRK Δt - 1| ≤ r := by
    have hrB : ‖γ Δt‖ ≤ r := by simpa [mem_closedBall, dist_eq_norm] using hm
    rw [euc1_norm_eq] at hrB; simpa [γ_RRK] using hrB
  have hcons' : G (rrkUpdate T f t₀ Δt (u t₀) (Y Δt) (γ_RRK Δt)) = G (u t₀) := by
    have hcons0 : G₁ (mrrkStepUpdate (uNext Δt) Δt (d Δt) (WithLp.ofLp (γ Δt))) =
        G₁ (u t₀) := by
      simpa [hasMRRKConservation_iff] using hcons
    have h1 := congrArg (· (0 : Fin 1)) hcons0
    rw [huPt] at h1
    simpa [G₁, ΦE] using h1
  refine ⟨hm_abs, hcons', fun γ' hγ' hc' ↦ ?_⟩
  let γ'E : Euc 1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ γ' - 1)
  have hm' : γ'E ∈ closedBall (0 : Euc 1) r := by
    rw [mem_closedBall, dist_zero_right, euc1_norm_eq]; simpa [γ'E] using hγ'
  have hc'' : HasMRRKConservation G₁ (uNext Δt) Δt (d Δt) (u t₀) (WithLp.ofLp γ'E) := by
    have hu1 : mrrkStepUpdate (uNext Δt) Δt (d Δt) (WithLp.ofLp γ'E) =
        rrkUpdate T f t₀ Δt (u t₀) (Y Δt) γ' := by
      have heq := mrrkUpdate_finOne_eq_rrkUpdate TE f t₀ Δt (u t₀) (Y Δt) (WithLp.ofLp γ'E)
      rw [hTE] at heq
      simpa [mrrkUpdate_apply, hTE, uNext, d, γ'E] using heq
    rw [hasMRRKConservation_iff, hu1]
    exact congrArg ΦE hc'
  have heqE := congrArg (· (0 : Fin 1)) (huniq γ'E hm' hc'')
  dsimp [γ'E, γ_RRK] at heqE ⊢; linarith

end CombinedExistenceAndAccuracy

section GlobalConvergence

private lemma mul_geom_sum_le_gronwall {h Λ : ℝ} (hh : 0 ≤ h) (hΛ : 0 ≤ Λ) (n : ℕ) :
    h * ∑ j ∈ Finset.range n, (1 + h * Λ) ^ j ≤ gronwallEnvelope Λ (n * h) := by
  rcases hΛ.eq_or_lt with rfl | hΛ_pos
  · simp [mul_comm]
  · rcases hh.eq_or_lt with rfl | hh_pos
    · simp
    · rw [geom_sum_eq (by linarith [mul_pos hh_pos hΛ_pos]),
        gronwallEnvelope_of_ne_zero hΛ_pos.ne']
      have hpow : (1 + h * Λ) ^ n ≤ Real.exp (Λ * (n * h)) := calc
        (1 + h * Λ) ^ n ≤ (Real.exp (h * Λ)) ^ n :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (h * Λ)]) n
        _ = Real.exp (Λ * (n * h)) := by rw [← Real.exp_nat_mul]; ring_nf
      have hident : h * (((1 + h * Λ) ^ n - 1) / (1 + h * Λ - 1)) =
          ((1 + h * Λ) ^ n - 1) / Λ := by
        have := hh_pos.ne'; have := hΛ_pos.ne'; field_simp; ring
      rw [hident]; exact div_le_div_of_nonneg_right (by linarith) hΛ_pos.le

private lemma discrete_gronwall_seq {e : ℕ → ℝ} {h Λ C_loc : ℝ} {q n : ℕ}
    (hh : 0 ≤ h) (hΛ : 0 ≤ Λ) (hC : 0 ≤ C_loc) (he0 : 0 ≤ e 0)
    (he : ∀ m < n, e (m + 1) ≤ (1 + h * Λ) * e m + C_loc * h ^ (q + 1)) :
    e n ≤ Real.exp (Λ * (n * h)) * e 0 + C_loc * h ^ q * gronwallEnvelope Λ (n * h) := by
  have hgeom : ∀ k ≤ n, e k ≤ (1 + h * Λ) ^ k * e 0 +
      C_loc * h ^ (q + 1) * ∑ j ∈ Finset.range k, (1 + h * Λ) ^ j := by
    intro k hk
    induction k with
    | zero => simp
    | succ m ih =>
      have hm_ih := ih (Nat.le_of_succ_le hk)
      have hstep := he m hk
      calc e (m + 1) ≤ (1 + h * Λ) * e m + C_loc * h ^ (q + 1) := hstep
        _ ≤ (1 + h * Λ) * ((1 + h * Λ) ^ m * e 0 +
              C_loc * h ^ (q + 1) * ∑ j ∈ Finset.range m, (1 + h * Λ) ^ j) +
            C_loc * h ^ (q + 1) :=
          add_le_add (mul_le_mul_of_nonneg_left hm_ih (by positivity)) le_rfl
        _ = (1 + h * Λ) ^ (m + 1) * e 0 +
              C_loc * h ^ (q + 1) * ∑ j ∈ Finset.range (m + 1), (1 + h * Λ) ^ j := by
          rw [Finset.sum_range_succ']; simp_rw [pow_succ', ← Finset.mul_sum, pow_zero]; ring
  have hpow : (1 + h * Λ) ^ n ≤ Real.exp (Λ * (n * h)) := calc
    (1 + h * Λ) ^ n ≤ (Real.exp (h * Λ)) ^ n :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (h * Λ)]) n
    _ = Real.exp (Λ * (n * h)) := by rw [← Real.exp_nat_mul]; ring_nf
  calc e n ≤ (1 + h * Λ) ^ n * e 0 +
        C_loc * h ^ q * (h * ∑ j ∈ Finset.range n, (1 + h * Λ) ^ j) :=
      (hgeom n le_rfl).trans_eq (by rw [pow_succ]; ring)
    _ ≤ Real.exp (Λ * (n * h)) * e 0 + C_loc * h ^ q * gronwallEnvelope Λ (n * h) :=
      add_le_add (mul_le_mul_of_nonneg_right hpow he0)
        (mul_le_mul_of_nonneg_left (mul_geom_sum_le_gronwall hh hΛ n)
          (mul_nonneg hC (pow_nonneg hh q)))

/-- Fixed-step global error bound of order `p - 1` (`body.tex:115, 233`) obtained via
`RungeKutta.norm_iterate_sub_le_gronwallEnvelope` when iterating an autonomous relaxation map `Φ h`
whose fixed-time local truncation defect is `O(h^p)` (`1 ≤ p`). -/
theorem norm_rrkFixed_iterate_sub_le_gronwallEnvelope {E : Type*} [NormedAddCommGroup E]
    {Φ φ : ℝ → E → E} {u : ℝ → E} {h Λ C_loc : ℝ} {p n : ℕ} (y₀ : E) (hp : 1 ≤ p) (hh : 0 ≤ h)
    (hΛ : 0 ≤ Λ) (hC : 0 ≤ C_loc)
    (hstab : ∀ v w : E, ‖Φ h v - Φ h w‖ ≤ (1 + h * Λ) * ‖v - w‖)
    (href : ∀ m < n, u (((m : ℝ) + 1) * h) = φ h (u (m * h)))
    (hloc : ∀ m < n, ‖localTruncationDefect Φ φ h (u (m * h))‖ ≤ C_loc * h ^ p) :
    ‖(Φ h)^[n] y₀ - u (n * h)‖ ≤
      Real.exp (Λ * (n * h)) * ‖y₀ - u 0‖ + C_loc * h ^ (p - 1) * gronwallEnvelope Λ (n * h) := by
  have hloc' : ∀ m < n, ‖localTruncationDefect Φ φ h (u (m * h))‖ ≤ C_loc * h ^ ((p - 1) + 1) := by
    rwa [Nat.sub_add_cancel hp]
  exact norm_iterate_sub_le_gronwallEnvelope y₀ hh hΛ hC hstab href hloc'

/-- Non-autonomous fixed-step discrete Grönwall global error bound of order `p - 1` (`1 ≤ p`,
`y_{m+1} = Φ h (t₀ + m * h) y_m`). -/
theorem norm_mrrkSeq_sub_le_gronwallEnvelope {E : Type*} [NormedAddCommGroup E]
    {Φ : ℝ → ℝ → E → E} {u : ℝ → E} {ySeq : ℕ → E} {t₀ h Λ C_loc : ℝ} {p n : ℕ}
    (hp : 1 ≤ p) (hh : 0 ≤ h) (hΛ : 0 ≤ Λ) (hC : 0 ≤ C_loc)
    (hstep : ∀ m < n, ySeq (m + 1) = Φ h (t₀ + m * h) (ySeq m))
    (hstab : ∀ m < n, ∀ v w : E,
      ‖Φ h (t₀ + m * h) v - Φ h (t₀ + m * h) w‖ ≤ (1 + h * Λ) * ‖v - w‖)
    (hloc : ∀ m < n, ‖Φ h (t₀ + m * h) (u (t₀ + m * h)) - u (t₀ + (m + 1 : ℕ) * h)‖ ≤
      C_loc * h ^ p) :
    ‖ySeq n - u (t₀ + n * h)‖ ≤
      Real.exp (Λ * (n * h)) * ‖ySeq 0 - u t₀‖ +
        C_loc * h ^ (p - 1) * gronwallEnvelope Λ (n * h) := by
  let e (k : ℕ) : ℝ := ‖ySeq k - u (t₀ + k * h)‖
  have he : ∀ m < n, e (m + 1) ≤ (1 + h * Λ) * e m + C_loc * h ^ ((p - 1) + 1) := fun m hm ↦ by
    dsimp only [e]
    rw [hstep m hm]
    have hsplit : Φ h (t₀ + m * h) (ySeq m) - u (t₀ + ((m + 1 : ℕ) : ℝ) * h) =
        (Φ h (t₀ + m * h) (ySeq m) - Φ h (t₀ + m * h) (u (t₀ + m * h))) +
        (Φ h (t₀ + m * h) (u (t₀ + m * h)) - u (t₀ + ((m + 1 : ℕ) : ℝ) * h)) := by abel
    rw [hsplit]
    have hl := hloc m hm
    rw [← Nat.sub_add_cancel hp] at hl
    exact (norm_add_le _ _).trans (add_le_add (hstab m hm _ _) hl)
  have hgr := discrete_gronwall_seq hh hΛ hC (show 0 ≤ e 0 from norm_nonneg _) he
  simpa [e, Nat.cast_zero, zero_mul, add_zero] using hgr

/-- Adapted-grid discrete Grönwall global error bound of full order `p` (`body.tex:234, 360`):
along the relaxation time grid `tSeq (m + 1) = tSeq m + (1 + Γ h (tSeq m) (ySeq m)) * h` and
`ySeq (m + 1) = Φ h (tSeq m) (ySeq m)`, combining `(1 + h * Λ₁)`-Lipschitz step stability,
`L_Γ`-Lipschitz relaxation parameter `Γ`, `L_u`-Lipschitz exact curve `u`, and order-`p`
shifted-time local defect yields global error `O(h^p)` against `u (tSeq n)`. -/
theorem norm_mrrkAdapted_sub_le_gronwallEnvelope {E : Type*} [NormedAddCommGroup E]
    {Φ : ℝ → ℝ → E → E} {Γ : ℝ → ℝ → E → ℝ} {u : ℝ → E} {ySeq : ℕ → E} {tSeq : ℕ → ℝ}
    {h Λ₁ L_Γ L_u C_loc : ℝ} {p n : ℕ}
    (hh : 0 ≤ h) (hΛ₁ : 0 ≤ Λ₁) (hLΓ : 0 ≤ L_Γ) (hLu : 0 ≤ L_u) (hC : 0 ≤ C_loc)
    (hy : ∀ m < n, ySeq (m + 1) = Φ h (tSeq m) (ySeq m))
    (ht : ∀ m < n, tSeq (m + 1) = tSeq m + (1 + Γ h (tSeq m) (ySeq m)) * h)
    (hstab : ∀ m < n, ∀ v w : E,
      ‖Φ h (tSeq m) v - Φ h (tSeq m) w‖ ≤ (1 + h * Λ₁) * ‖v - w‖)
    (hΓlip : ∀ m < n, ∀ v w : E,
      |Γ h (tSeq m) v - Γ h (tSeq m) w| ≤ L_Γ * ‖v - w‖)
    (hulip : ∀ s₁ s₂ : ℝ, ‖u s₁ - u s₂‖ ≤ L_u * |s₁ - s₂|)
    (hloc : ∀ m < n,
      ‖Φ h (tSeq m) (u (tSeq m)) - u (tSeq m + (1 + Γ h (tSeq m) (u (tSeq m))) * h)‖ ≤
        C_loc * h ^ (p + 1)) :
    let Λ := Λ₁ + L_u * L_Γ
    ‖ySeq n - u (tSeq n)‖ ≤
      Real.exp (Λ * (n * h)) * ‖ySeq 0 - u (tSeq 0)‖ +
        C_loc * h ^ p * gronwallEnvelope Λ (n * h) := by
  intro Λ
  let e (k : ℕ) : ℝ := ‖ySeq k - u (tSeq k)‖
  have hΛ : 0 ≤ Λ := add_nonneg hΛ₁ (mul_nonneg hLu hLΓ)
  have he : ∀ m < n, e (m + 1) ≤ (1 + h * Λ) * e m + C_loc * h ^ (p + 1) := fun m hm ↦ by
    dsimp only [e]
    rw [hy m hm, ht m hm]
    let t_u := tSeq m + (1 + Γ h (tSeq m) (u (tSeq m))) * h
    let t_y := tSeq m + (1 + Γ h (tSeq m) (ySeq m)) * h
    have hsplit : Φ h (tSeq m) (ySeq m) - u t_y =
        ((Φ h (tSeq m) (ySeq m) - Φ h (tSeq m) (u (tSeq m))) +
         (u t_u - u t_y)) +
        (Φ h (tSeq m) (u (tSeq m)) - u t_u) := by abel
    have h1 := hstab m hm (ySeq m) (u (tSeq m))
    have h2 : ‖u t_u - u t_y‖ ≤ L_u * L_Γ * h * ‖ySeq m - u (tSeq m)‖ := by
      have hdt : t_u - t_y = (Γ h (tSeq m) (u (tSeq m)) - Γ h (tSeq m) (ySeq m)) * h := by
        dsimp only [t_u, t_y]; ring
      calc ‖u t_u - u t_y‖ ≤ L_u * |t_u - t_y| := hulip t_u t_y
        _ = L_u * (|Γ h (tSeq m) (u (tSeq m)) - Γ h (tSeq m) (ySeq m)| * h) := by
            rw [hdt, abs_mul, abs_of_nonneg hh]
        _ ≤ L_u * (L_Γ * ‖u (tSeq m) - ySeq m‖ * h) := by
            gcongr; exact hΓlip m hm _ _
        _ = L_u * L_Γ * h * ‖ySeq m - u (tSeq m)‖ := by rw [norm_sub_rev]; ring
    rw [hsplit]
    calc ‖((Φ h (tSeq m) (ySeq m) - Φ h (tSeq m) (u (tSeq m))) + (u t_u - u t_y)) +
            (Φ h (tSeq m) (u (tSeq m)) - u t_u)‖
        ≤ (‖Φ h (tSeq m) (ySeq m) - Φ h (tSeq m) (u (tSeq m))‖ + ‖u t_u - u t_y‖) +
            ‖Φ h (tSeq m) (u (tSeq m)) - u t_u‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ ((1 + h * Λ₁) * ‖ySeq m - u (tSeq m)‖ + L_u * L_Γ * h * ‖ySeq m - u (tSeq m)‖) +
            C_loc * h ^ (p + 1) :=
          add_le_add (add_le_add h1 h2) (hloc m hm)
      _ = (1 + h * Λ) * ‖ySeq m - u (tSeq m)‖ + C_loc * h ^ (p + 1) := by dsimp [Λ]; ring
  exact discrete_gronwall_seq hh hΛ hC (show 0 ≤ e 0 from norm_nonneg _) he

end GlobalConvergence

end Convergence

end Papers.arxiv_2302_05235
