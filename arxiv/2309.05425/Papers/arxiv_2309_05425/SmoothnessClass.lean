module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2309_05425.LegendreBasis
public import Papers.arxiv_2309_05425.HyperbolicCross

/-!
# Anisotropic Smoothness Classes and Perturbed Fourier-Legendre Coefficient Sequences

This module formalizes the bivariate sequence space `\ell_p(\mathbb{N}_0^2)`, the `\delta`-level
perturbation relation on Fourier-Legendre coefficients, the anisotropic smoothness space
`L^{\overline{\mu}}_{s,2}(Q)` with its norm and unit ball, coordinate-swap symmetries, finite
Legendre expansion formulas, slice norms, and the master `k`-tail Hölder inequality shared by the
`L_2(Q)` and `C(Q)` truncation analyses.

## Main declarations

- **Sequence spaces and `\delta`-perturbations**:
  `SeqLp`, `seqLp_def`, `flCoeffSeq`, `flCoeffSeq_def`, `flCoeffSeq_apply`,
  `flCoeffSeq_swapL2Square`, `IsPerturbedCoeff`, `isPerturbedCoeff_def`, `isPerturbedCoeff_iff`,
  `nonneg_of_isPerturbedCoeff`, `isPerturbedCoeff_flCoeffSeq`, `isPerturbedCoeff_mono_delta`,
  `isPerturbedCoeff_swap`, `isPerturbedCoeff_swap_iff`, `isPerturbedCoeff_swapL2Square_iff`,
  `lp_slice_bound_of_isPerturbedCoeff`, `sum_Icc_sub_flCoeff_mul_rpow_le`,
  `memℓp_indicator_finset`, `norm_indicator_finset_seqLp`,
  `isPerturbedCoeff_of_indicator_finset`.
- **Anisotropic smoothness spaces and unit balls**:
  `MemSmoothnessClass`, `memSmoothnessClass_def`, `memSmoothnessClass_iff`,
  `memSmoothnessClass_zero`, `MemSmoothnessClass.smul`, `smoothnessNorm`, `smoothnessNorm_def`,
  `smoothnessNorm_nonneg`, `smoothnessNorm_zero`, `smoothnessNorm_rpow`, `smoothnessNorm_smul`,
  `InSmoothnessUnitBall`, `inSmoothnessUnitBall_def`, `inSmoothnessUnitBall_iff`,
  `zero_mem_smoothnessUnitBall`, `memSmoothnessClass_swapL2Square_iff`,
  `smoothnessNorm_swapL2Square`, `inSmoothnessUnitBall_swapL2Square_iff`,
  `memSmoothnessClass_sum_legendreBasis`, `smoothnessNorm_sum_legendreBasis_rpow`,
  `smoothnessNorm_sum_legendreBasis`.
- **Slice norms and master `k`-tail Hölder bound**:
  `smoothnessSlice`, `smoothnessSlice_def`, `smoothnessSlice_nonneg`, `smoothnessSlice_zero`,
  `smoothnessSlice_smul`, `summable_fst_of_memSmoothnessClass`, `smoothnessSlice_rpow`,
  `summable_smoothnessSlice_rpow`, `tsum_smoothnessSlice_rpow`,
  `rpow_tsum_smoothnessSlice_rpow`, `tsum_smoothnessSlice_one`,
  `smoothnessSlice_le_smoothnessNorm`, `tailHolderConst`, `tailHolderConst_def`,
  `tailHolderConst_pos`, `tailHolderConst_le_two`, `tsum_tail_flCoeff_mul_rpow_le`,
  `sum_Icc_flCoeff_mul_rpow_le`.

## Source correspondence

- `Leg_r,0__Ver6.tex` (`arXiv:2309.05425v1`):
  - Section 2 (L246–301): sequence space `\ell_p(\mathbb{N}_0^2)`,
    anisotropic smoothness space and unit ball `L^{\overline{\mu}}_{s,2}(Q)`, and `\ell_p`
    perturbation condition on Fourier-Legendre coefficients.
  - Sections 3–4 (L483–615, L689–713, L802–870, L899–920): `j`-slice decompositions and `k`-tail
    Hölder and `\ell_p` estimates.
  - Section 5 (L979–1063): finite Legendre combinations in the smoothness unit ball and
    constant-indicator `\ell_p` perturbations.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped ENNReal

namespace Papers.arxiv_2309_05425

/-! ### 1. Sequence space `\ell_p(\mathbb{N}_0^2)` and `\delta`-perturbation relation -/

/-- Real sequence space `\ell_p(\mathbb{N}_0^2)` indexed by `ℕ × ℕ`. -/
abbrev SeqLp (p : ℝ≥0∞) : Type := lp (fun _ : ℕ × ℕ ↦ ℝ) p

/-- Definitional unfolding of `SeqLp`. -/
theorem seqLp_def (p : ℝ≥0∞) : SeqLp p = lp (fun _ : ℕ × ℕ ↦ ℝ) p := rfl

/-- Bivariate Fourier-Legendre coefficient sequence `(k, j) ↦ flCoeff f k j` on `ℕ × ℕ`. -/
def flCoeffSeq (f : L2Square) : ℕ × ℕ → ℝ := fun q ↦ flCoeff f q.1 q.2

/-- Definitional unfolding of `flCoeffSeq`. -/
theorem flCoeffSeq_def (f : L2Square) : flCoeffSeq f = fun q ↦ flCoeff f q.1 q.2 := rfl

/-- Pointwise evaluation of `flCoeffSeq`. -/
@[simp]
theorem flCoeffSeq_apply (f : L2Square) (q : ℕ × ℕ) : flCoeffSeq f q = flCoeff f q.1 q.2 := rfl

/-- Coordinate swap `swapL2Square` precomposes `flCoeffSeq` with `Prod.swap`. -/
theorem flCoeffSeq_swapL2Square (f : L2Square) :
    flCoeffSeq (swapL2Square f) = flCoeffSeq f ∘ Prod.swap := by
  ext ⟨k, j⟩; simp [flCoeff_swapL2Square]

private theorem swapL2Square_involutive (f : L2Square) : swapL2Square (swapL2Square f) = f := by
  apply legendreSquareBasis.repr.injective
  ext ⟨k, j⟩; simp only [← flCoeff_def, flCoeff_swapL2Square]

/-- Relation `\|\overline{\xi}\|_{\ell_p} \le \delta` asserting that `fδ : ℕ × ℕ → ℝ` is an
`\ell_p`-perturbation of the Fourier-Legendre coefficients of `f` with error level `δ`. -/
def IsPerturbedCoeff (p : ℝ≥0∞) (δ : ℝ) (f : L2Square) (fδ : ℕ × ℕ → ℝ) : Prop :=
  ∃ ξ : SeqLp p, (∀ k j, (ξ : ℕ × ℕ → ℝ) (k, j) = flCoeff f k j - fδ (k, j)) ∧ ‖ξ‖ ≤ δ

/-- Definitional unfolding of `IsPerturbedCoeff`. -/
theorem isPerturbedCoeff_def (p : ℝ≥0∞) (δ : ℝ) (f : L2Square) (fδ : ℕ × ℕ → ℝ) :
    IsPerturbedCoeff p δ f fδ =
      ∃ ξ : SeqLp p, (∀ k j, (ξ : ℕ × ℕ → ℝ) (k, j) = flCoeff f k j - fδ (k, j)) ∧ ‖ξ‖ ≤ δ :=
  rfl

/-- Unfolding characterization of `IsPerturbedCoeff`. -/
theorem isPerturbedCoeff_iff (p : ℝ≥0∞) (δ : ℝ) (f : L2Square) (fδ : ℕ × ℕ → ℝ) :
    IsPerturbedCoeff p δ f fδ ↔
      ∃ ξ : SeqLp p, (∀ k j, (ξ : ℕ × ℕ → ℝ) (k, j) = flCoeff f k j - fδ (k, j)) ∧ ‖ξ‖ ≤ δ :=
  Iff.rfl

/-- Any perturbation bound `IsPerturbedCoeff p δ f fδ` implies `0 ≤ δ`. -/
theorem nonneg_of_isPerturbedCoeff {p : ℝ≥0∞} {δ : ℝ} {f : L2Square} {fδ : ℕ × ℕ → ℝ}
    (hpert : IsPerturbedCoeff p δ f fδ) : 0 ≤ δ := by
  rcases hpert with ⟨ξ, _, hξ⟩; exact (lp.norm_nonneg' ξ).trans hξ

/-- Exact Fourier-Legendre coefficients `flCoeffSeq f` form a `δ`-perturbation of `f` whenever
`0 ≤ δ`. -/
theorem isPerturbedCoeff_flCoeffSeq {p : ℝ≥0∞} {δ : ℝ} {f : L2Square} (hδ : 0 ≤ δ) :
    IsPerturbedCoeff p δ f (flCoeffSeq f) :=
  ⟨0, fun k j ↦ by simp, by simpa using hδ⟩

/-- Monotonicity of `IsPerturbedCoeff` in the error level `δ`. -/
theorem isPerturbedCoeff_mono_delta {p : ℝ≥0∞} {δ δ' : ℝ} {f : L2Square} {fδ : ℕ × ℕ → ℝ}
    (hδ : δ ≤ δ') (hpert : IsPerturbedCoeff p δ f fδ) :
    IsPerturbedCoeff p δ' f fδ := by
  rcases hpert with ⟨ξ, hξ, hnorm⟩; exact ⟨ξ, hξ, hnorm.trans hδ⟩

private theorem memℓp_comp_swap {p : ℝ≥0∞} {g : ℕ × ℕ → ℝ} (hg : Memℓp g p) :
    Memℓp (g ∘ Prod.swap) p := by
  rcases p.trichotomy with rfl | rfl | hp
  · refine memℓp_zero ((hg.finite_dsupport.image Prod.swap).subset fun q hq ↦
      ⟨q.swap, by simpa [Function.comp_apply] using hq, Prod.swap_swap q⟩)
  · rcases hg.bddAbove with ⟨C, hC⟩
    exact memℓp_infty ⟨C, by rintro _ ⟨q, rfl⟩; exact hC ⟨q.swap, rfl⟩⟩
  · exact memℓp_gen ((Equiv.prodComm ℕ ℕ).summable_iff.mpr (hg.summable hp))

private theorem norm_seqLp_comp_swap {p : ℝ≥0∞} (ξ : SeqLp p) :
    ‖(⟨(ξ : ℕ × ℕ → ℝ) ∘ Prod.swap, memℓp_comp_swap (lp.memℓp ξ)⟩ : SeqLp p)‖ = ‖ξ‖ := by
  let ξ' : SeqLp p := ⟨(ξ : ℕ × ℕ → ℝ) ∘ Prod.swap, memℓp_comp_swap (lp.memℓp ξ)⟩
  change ‖ξ'‖ = ‖ξ‖
  rcases p.trichotomy with rfl | rfl | hp
  · rw [lp.norm_eq_card_dsupport ξ', lp.norm_eq_card_dsupport ξ]
    exact congrArg Nat.cast (Finset.card_bij (fun q _ ↦ q.swap)
      (fun q hq ↦ by rw [Set.Finite.mem_toFinset] at hq ⊢; simpa [ξ'] using hq)
      (fun _ _ _ _ h ↦ (Equiv.prodComm ℕ ℕ).injective h)
      (fun q hq ↦ ⟨q.swap,
        by rw [Set.Finite.mem_toFinset] at hq ⊢; simpa [ξ'] using hq, Prod.swap_swap q⟩))
  · refine (lp.isLUB_norm ξ').unique ?_
    have hrange : (Set.range fun q : ℕ × ℕ ↦ ‖ξ' q‖) = Set.range fun q : ℕ × ℕ ↦ ‖ξ q‖ := by
      ext x; exact ⟨fun ⟨q, hq⟩ ↦ ⟨q.swap, hq⟩, fun ⟨q, hq⟩ ↦ ⟨q.swap, by simpa [ξ'] using hq⟩⟩
    rw [hrange]; exact lp.isLUB_norm ξ
  · rw [lp.norm_eq_tsum_rpow hp ξ', lp.norm_eq_tsum_rpow hp ξ]
    exact congrArg (· ^ (1 / p.toReal)) ((Equiv.prodComm ℕ ℕ).tsum_eq fun q ↦ ‖ξ q‖ ^ p.toReal)

/-- Coordinate swap preserves `\delta`-perturbed Fourier-Legendre coefficients. -/
theorem isPerturbedCoeff_swap {p : ℝ≥0∞} {δ : ℝ} {f : L2Square} {fδ : ℕ × ℕ → ℝ}
    (hpert : IsPerturbedCoeff p δ f fδ) :
    IsPerturbedCoeff p δ (swapL2Square f) (fδ ∘ Prod.swap) := by
  rcases hpert with ⟨ξ, hξ, hnorm⟩
  refine ⟨⟨(ξ : ℕ × ℕ → ℝ) ∘ Prod.swap, memℓp_comp_swap (lp.memℓp ξ)⟩, fun k j ↦ ?_,
    (norm_seqLp_comp_swap ξ).le.trans hnorm⟩
  change (ξ : ℕ × ℕ → ℝ) (j, k) = flCoeff (swapL2Square f) k j - fδ (j, k)
  rw [flCoeff_swapL2Square, hξ j k]

/-- Coordinate swap equivalence for `IsPerturbedCoeff`. -/
@[simp]
theorem isPerturbedCoeff_swap_iff (p : ℝ≥0∞) (δ : ℝ) (f : L2Square) (fδ : ℕ × ℕ → ℝ) :
    IsPerturbedCoeff p δ (swapL2Square f) (fδ ∘ Prod.swap) ↔ IsPerturbedCoeff p δ f fδ := by
  refine ⟨fun h ↦ ?_, isPerturbedCoeff_swap⟩
  have h' := isPerturbedCoeff_swap h
  have hcomp : (fδ ∘ Prod.swap) ∘ Prod.swap = fδ := by ext ⟨k, j⟩; rfl
  rwa [swapL2Square_involutive, hcomp] at h'

/-- Coordinate swap characterization of `IsPerturbedCoeff` moving `Prod.swap` to the sequence. -/
theorem isPerturbedCoeff_swapL2Square_iff (p : ℝ≥0∞) (δ : ℝ) (f : L2Square) (fδ : ℕ × ℕ → ℝ) :
    IsPerturbedCoeff p δ (swapL2Square f) fδ ↔ IsPerturbedCoeff p δ f (fδ ∘ Prod.swap) := by
  have hcomp : (fδ ∘ Prod.swap) ∘ Prod.swap = fδ := by ext ⟨k, j⟩; rfl
  rw [← isPerturbedCoeff_swap_iff p δ f (fδ ∘ Prod.swap), hcomp]

/-- Finite `k`-slice `\ell_p` bound at fixed `j` extracted from `IsPerturbedCoeff p δ f fδ`. -/
theorem lp_slice_bound_of_isPerturbedCoeff {p : ℝ≥0∞} (hp : 1 ≤ p) {δ : ℝ} (hδ : 0 ≤ δ)
    {f : L2Square} {fδ : ℕ × ℕ → ℝ} (hpert : IsPerturbedCoeff p δ f fδ) (S : Finset ℕ)
    (j : ℕ) :
    (p = ⊤ → ∀ k ∈ S, |flCoeff f k j - fδ (k, j)| ≤ δ) ∧
      (p ≠ ⊤ → (∑ k ∈ S, |flCoeff f k j - fδ (k, j)| ^ p.toReal) ^ invExponent p ≤ δ) := by
  rcases hpert with ⟨ξ, hξ, hnorm⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  refine ⟨fun htop k _ ↦ ?_, fun htop ↦ ?_⟩
  · subst htop
    have hle : ‖ξ (k, j)‖ ≤ ‖ξ‖ := (lp.isLUB_norm ξ).1 ⟨(k, j), rfl⟩
    rw [Real.norm_eq_abs, hξ k j] at hle
    exact hle.trans hnorm
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 htop
    let emb : ℕ ↪ ℕ × ℕ := ⟨fun k ↦ (k, j), fun _ _ h ↦ (Prod.mk.inj h).1⟩
    have hemb : ∀ k, emb k = (k, j) := fun _ ↦ rfl
    have hsum : ∑ k ∈ S, |flCoeff f k j - fδ (k, j)| ^ p.toReal ≤ δ ^ p.toReal := by
      calc ∑ k ∈ S, |flCoeff f k j - fδ (k, j)| ^ p.toReal
          = ∑ q ∈ S.map emb, ‖ξ q‖ ^ p.toReal := by
            rw [Finset.sum_map]
            exact Finset.sum_congr rfl fun k _ ↦ by rw [hemb k, Real.norm_eq_abs, hξ k j]
        _ ≤ ‖ξ‖ ^ p.toReal := lp.sum_rpow_le_norm_rpow hp_pos ξ (S.map emb)
        _ ≤ δ ^ p.toReal := Real.rpow_le_rpow (lp.norm_nonneg' ξ) hnorm hp_pos.le
    have hbase : 0 ≤ ∑ k ∈ S, |flCoeff f k j - fδ (k, j)| ^ p.toReal :=
      Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    rwa [invExponent_of_ne_top htop,
      ← Real.rpow_le_rpow_iff (Real.rpow_nonneg hbase _) hδ hp_pos,
      ← Real.rpow_mul hbase, inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]

/-- Weighted `Icc` pairing bound for `\delta`-perturbed Fourier-Legendre coefficients against
`k ^ α` when `1 ≤ p`, `1 ≤ c`, and `0 ≤ α`. -/
theorem sum_Icc_sub_flCoeff_mul_rpow_le {p : ℝ≥0∞} (hp : 1 ≤ p) {δ : ℝ} {f : L2Square}
    {fδ : ℕ × ℕ → ℝ} (hpert : IsPerturbedCoeff p δ f fδ) {c d : ℕ} (hc : 1 ≤ c) (j : ℕ)
    {α : ℝ} (hα : 0 ≤ α) :
    ∑ k ∈ Finset.Icc c d, |flCoeff f k j - fδ (k, j)| * (k : ℝ) ^ α ≤
      2 ^ (α + 1) * δ * (d : ℝ) ^ (α + 1 - invExponent p) := by
  have hδ : 0 ≤ δ := nonneg_of_isPerturbedCoeff hpert
  exact sum_Icc_mul_rpow_le_of_lp hp hc (fun k _ ↦ abs_nonneg _) hδ
    (lp_slice_bound_of_isPerturbedCoeff hp hδ hpert (Finset.Icc c d) j) hα

/-- Any constant sequence supported on a finite subset `T : Finset (ℕ × ℕ)` belongs to
`\ell_p(\mathbb{N}_0^2)`. -/
theorem memℓp_indicator_finset (p : ℝ≥0∞) (T : Finset (ℕ × ℕ)) (a : ℝ) :
    Memℓp (fun q : ℕ × ℕ ↦ if q ∈ T then a else 0) p :=
  (memℓp_zero (T.finite_toSet.subset fun _ hq ↦
    by by_contra hnot; exact hq (ite_eq_right hnot))).of_exponent_ge zero_le

/-- Exact `\ell_p` norm `a * (T.card : ℝ) ^ invExponent p` of the constant indicator sequence
of value `a ≥ 0` on a nonempty finite set `T` for `1 ≤ p`. -/
theorem norm_indicator_finset_seqLp {p : ℝ≥0∞} (hp : 1 ≤ p) {T : Finset (ℕ × ℕ)}
    (hT : T.Nonempty) {a : ℝ} (ha : 0 ≤ a) :
    ‖(⟨fun q ↦ if q ∈ T then a else 0, memℓp_indicator_finset p T a⟩ : SeqLp p)‖ =
      a * (T.card : ℝ) ^ invExponent p := by
  let ξ : SeqLp p := ⟨fun q ↦ if q ∈ T then a else 0, memℓp_indicator_finset p T a⟩
  change ‖ξ‖ = a * (T.card : ℝ) ^ invExponent p
  by_cases htop : p = ⊤
  · subst htop
    rw [invExponent_top, Real.rpow_zero, mul_one]
    refine le_antisymm (lp.norm_le_of_forall_le ha fun q ↦ ?_) ?_
    · change |if q ∈ T then a else 0| ≤ a; split_ifs <;> simp [abs_of_nonneg ha, ha]
    · rcases hT with ⟨q₀, hq₀⟩
      simpa [ξ, hq₀, abs_of_nonneg ha] using lp.norm_apply_le_norm ENNReal.top_ne_zero ξ q₀
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' htop
    rw [lp.norm_eq_tsum_rpow hp_pos ξ, invExponent_of_ne_top htop]
    have htsum : ∑' q : ℕ × ℕ, ‖ξ q‖ ^ p.toReal = (T.card : ℝ) * a ^ p.toReal := by
      rw [tsum_eq_sum (s := T) fun q hq ↦ by simp [ξ, hq, Real.zero_rpow hp_pos.ne']]
      have hcongr : ∑ q ∈ T, ‖ξ q‖ ^ p.toReal = ∑ _q ∈ T, a ^ p.toReal :=
        Finset.sum_congr rfl fun q hq ↦ by simp [ξ, hq, abs_of_nonneg ha]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    rw [htsum, one_div, Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg ha _),
      ← Real.rpow_mul ha, mul_inv_cancel₀ hp_pos.ne', Real.rpow_one, mul_comm]

/-- Criterion for `IsPerturbedCoeff p δ f fδ` when `flCoeff f k j - fδ (k, j)` is a nonnegative
constant `a` on a nonempty finite index set `T` and vanishes outside `T`. -/
theorem isPerturbedCoeff_of_indicator_finset {p : ℝ≥0∞} (hp : 1 ≤ p) {T : Finset (ℕ × ℕ)}
    (hT : T.Nonempty) {a δ : ℝ} (ha : 0 ≤ a) {f : L2Square} {fδ : ℕ × ℕ → ℝ}
    (hdiff : ∀ k j, flCoeff f k j - fδ (k, j) = if (k, j) ∈ T then a else 0)
    (hbound : a * (T.card : ℝ) ^ invExponent p ≤ δ) :
    IsPerturbedCoeff p δ f fδ :=
  ⟨⟨fun q ↦ if q ∈ T then a else 0, memℓp_indicator_finset p T a⟩,
    fun k j ↦ (hdiff k j).symm, (norm_indicator_finset_seqLp hp hT ha).le.trans hbound⟩

/-! ### 2. Anisotropic smoothness space `L^{\overline{\mu}}_{s,2}(Q)` and unit ball -/

/-- Membership in the anisotropic bivariate smoothness space `L^{\overline{\mu}}_{s,2}(Q)` with
parameters `s` and `\overline{\mu} = (\mu_1, \mu_2)`. -/
def MemSmoothnessClass (s μ₁ μ₂ : ℝ) (f : L2Square) : Prop :=
  Summable fun q : ℕ × ℕ ↦
    underlineNat q.1 ^ (s * μ₁) * underlineNat q.2 ^ (s * μ₂) * |flCoeff f q.1 q.2| ^ s

/-- Definitional unfolding of `MemSmoothnessClass`. -/
theorem memSmoothnessClass_def (s μ₁ μ₂ : ℝ) (f : L2Square) :
    MemSmoothnessClass s μ₁ μ₂ f =
      Summable fun q : ℕ × ℕ ↦
        underlineNat q.1 ^ (s * μ₁) * underlineNat q.2 ^ (s * μ₂) * |flCoeff f q.1 q.2| ^ s :=
  rfl

/-- Unfolding characterization of `MemSmoothnessClass`. -/
theorem memSmoothnessClass_iff (s μ₁ μ₂ : ℝ) (f : L2Square) :
    MemSmoothnessClass s μ₁ μ₂ f ↔
      Summable fun q : ℕ × ℕ ↦
        underlineNat q.1 ^ (s * μ₁) * underlineNat q.2 ^ (s * μ₂) * |flCoeff f q.1 q.2| ^ s :=
  Iff.rfl

/-- The zero function belongs to `MemSmoothnessClass s μ₁ μ₂` for `0 < s`. -/
theorem memSmoothnessClass_zero {s μ₁ μ₂ : ℝ} (hs : 0 < s) :
    MemSmoothnessClass s μ₁ μ₂ 0 := by
  rw [memSmoothnessClass_iff]; convert summable_zero with q; simp [Real.zero_rpow hs.ne']

/-- Scalar multiplication preserves `MemSmoothnessClass s μ₁ μ₂`. -/
theorem MemSmoothnessClass.smul {s μ₁ μ₂ : ℝ} (c : ℝ) {f : L2Square}
    (hf : MemSmoothnessClass s μ₁ μ₂ f) :
    MemSmoothnessClass s μ₁ μ₂ (c • f) := by
  rw [memSmoothnessClass_iff] at hf ⊢
  refine (hf.mul_left (|c| ^ s)).congr fun q ↦ ?_
  rw [flCoeff_smul, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg _)]; ring

private theorem tsum_smoothnessTerm_nonneg (s μ₁ μ₂ : ℝ) (f : L2Square) :
    0 ≤ ∑' q : ℕ × ℕ,
      underlineNat q.1 ^ (s * μ₁) * underlineNat q.2 ^ (s * μ₂) * |flCoeff f q.1 q.2| ^ s :=
  tsum_nonneg fun q ↦ mul_nonneg
    (mul_nonneg (underlineNat_rpow_nonneg q.1 _) (underlineNat_rpow_nonneg q.2 _))
    (Real.rpow_nonneg (abs_nonneg _) s)

/-- Anisotropic smoothness functional `\|f\|_{s,\overline{\mu}}` on `L2Square`. -/
def smoothnessNorm (s μ₁ μ₂ : ℝ) (f : L2Square) : ℝ :=
  (∑' q : ℕ × ℕ,
    underlineNat q.1 ^ (s * μ₁) * underlineNat q.2 ^ (s * μ₂) * |flCoeff f q.1 q.2| ^ s) ^ (1 / s)

/-- Definitional unfolding of `smoothnessNorm`. -/
theorem smoothnessNorm_def (s μ₁ μ₂ : ℝ) (f : L2Square) :
    smoothnessNorm s μ₁ μ₂ f =
      (∑' q : ℕ × ℕ,
        underlineNat q.1 ^ (s * μ₁) * underlineNat q.2 ^ (s * μ₂) *
          |flCoeff f q.1 q.2| ^ s) ^ (1 / s) :=
  rfl

/-- Nonnegativity of `smoothnessNorm`. -/
theorem smoothnessNorm_nonneg (s μ₁ μ₂ : ℝ) (f : L2Square) : 0 ≤ smoothnessNorm s μ₁ μ₂ f :=
  Real.rpow_nonneg (tsum_smoothnessTerm_nonneg s μ₁ μ₂ f) (1 / s)

/-- `smoothnessNorm` of `0` vanishes when `0 < s`. -/
theorem smoothnessNorm_zero {s μ₁ μ₂ : ℝ} (hs : 0 < s) : smoothnessNorm s μ₁ μ₂ 0 = 0 := by
  rw [smoothnessNorm_def]
  simp only [flCoeff_zero, abs_zero, Real.zero_rpow hs.ne', mul_zero, tsum_zero,
    Real.zero_rpow (one_div_ne_zero hs.ne')]

/-- `s`-th power identity for `smoothnessNorm` when `0 < s`. -/
theorem smoothnessNorm_rpow {s μ₁ μ₂ : ℝ} (hs : 0 < s) (f : L2Square) :
    smoothnessNorm s μ₁ μ₂ f ^ s =
      ∑' q : ℕ × ℕ,
        underlineNat q.1 ^ (s * μ₁) * underlineNat q.2 ^ (s * μ₂) * |flCoeff f q.1 q.2| ^ s := by
  rw [smoothnessNorm_def, ← Real.rpow_mul (tsum_smoothnessTerm_nonneg s μ₁ μ₂ f),
    one_div_mul_cancel hs.ne', Real.rpow_one]

/-- Positive homogeneity of `smoothnessNorm` for `0 < s`. -/
theorem smoothnessNorm_smul {s μ₁ μ₂ : ℝ} (hs : 0 < s) (c : ℝ) (f : L2Square) :
    smoothnessNorm s μ₁ μ₂ (c • f) = |c| * smoothnessNorm s μ₁ μ₂ f := by
  rw [smoothnessNorm_def, smoothnessNorm_def]
  have hterm : ∀ q : ℕ × ℕ,
      underlineNat q.1 ^ (s * μ₁) * underlineNat q.2 ^ (s * μ₂) * |flCoeff (c • f) q.1 q.2| ^ s =
        |c| ^ s * (underlineNat q.1 ^ (s * μ₁) * underlineNat q.2 ^ (s * μ₂) *
          |flCoeff f q.1 q.2| ^ s) := fun q ↦ by
    rw [flCoeff_smul, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg _)]; ring
  simp_rw [hterm, tsum_mul_left,
    Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) s) (tsum_smoothnessTerm_nonneg s μ₁ μ₂ f),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hs.ne', Real.rpow_one]

/-- Membership in the unit ball `\|f\|_{s,\overline{\mu}} \le 1` of the anisotropic smoothness
space `L^{\overline{\mu}}_{s,2}(Q)`. -/
def InSmoothnessUnitBall (s μ₁ μ₂ : ℝ) (f : L2Square) : Prop :=
  MemSmoothnessClass s μ₁ μ₂ f ∧ smoothnessNorm s μ₁ μ₂ f ≤ 1

/-- Definitional unfolding of `InSmoothnessUnitBall`. -/
theorem inSmoothnessUnitBall_def (s μ₁ μ₂ : ℝ) (f : L2Square) :
    InSmoothnessUnitBall s μ₁ μ₂ f =
      (MemSmoothnessClass s μ₁ μ₂ f ∧ smoothnessNorm s μ₁ μ₂ f ≤ 1) :=
  rfl

/-- Unfolding characterization of `InSmoothnessUnitBall`. -/
theorem inSmoothnessUnitBall_iff (s μ₁ μ₂ : ℝ) (f : L2Square) :
    InSmoothnessUnitBall s μ₁ μ₂ f ↔
      MemSmoothnessClass s μ₁ μ₂ f ∧ smoothnessNorm s μ₁ μ₂ f ≤ 1 :=
  Iff.rfl

/-- The zero function belongs to `InSmoothnessUnitBall s μ₁ μ₂` when `0 < s`. -/
theorem zero_mem_smoothnessUnitBall {s μ₁ μ₂ : ℝ} (hs : 0 < s) :
    InSmoothnessUnitBall s μ₁ μ₂ 0 :=
  ⟨memSmoothnessClass_zero hs, (smoothnessNorm_zero hs).le.trans zero_le_one⟩

/-- Coordinate swap exchanges smoothness parameters `(μ₁, μ₂)` in `MemSmoothnessClass`. -/
@[simp]
theorem memSmoothnessClass_swapL2Square_iff (s μ₁ μ₂ : ℝ) (f : L2Square) :
    MemSmoothnessClass s μ₁ μ₂ (swapL2Square f) ↔ MemSmoothnessClass s μ₂ μ₁ f := by
  rw [memSmoothnessClass_iff, memSmoothnessClass_iff, ← (Equiv.prodComm ℕ ℕ).summable_iff]
  refine summable_congr fun ⟨k, j⟩ ↦ ?_
  dsimp only [Function.comp_apply, Equiv.prodComm_apply, Prod.swap_prod_mk]
  rw [flCoeff_swapL2Square]; ring

/-- Coordinate swap exchanges smoothness parameters `(μ₁, μ₂)` in `smoothnessNorm`. -/
@[simp]
theorem smoothnessNorm_swapL2Square (s μ₁ μ₂ : ℝ) (f : L2Square) :
    smoothnessNorm s μ₁ μ₂ (swapL2Square f) = smoothnessNorm s μ₂ μ₁ f := by
  rw [smoothnessNorm_def, smoothnessNorm_def]
  congr 1
  rw [← (Equiv.prodComm ℕ ℕ).tsum_eq]
  refine tsum_congr fun ⟨k, j⟩ ↦ ?_
  dsimp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
  rw [flCoeff_swapL2Square]; ring

/-- Coordinate swap exchanges smoothness parameters `(μ₁, μ₂)` in `InSmoothnessUnitBall`. -/
@[simp]
theorem inSmoothnessUnitBall_swapL2Square_iff (s μ₁ μ₂ : ℝ) (f : L2Square) :
    InSmoothnessUnitBall s μ₁ μ₂ (swapL2Square f) ↔ InSmoothnessUnitBall s μ₂ μ₁ f := by
  simp [inSmoothnessUnitBall_iff]

/-- Every finite linear combination of `legendreSquareBasis` belongs to
`MemSmoothnessClass s μ₁ μ₂` when `0 < s`. -/
theorem memSmoothnessClass_sum_legendreBasis {s μ₁ μ₂ : ℝ} (hs : 0 < s) (S : Finset (ℕ × ℕ))
    (c : ℕ × ℕ → ℝ) :
    MemSmoothnessClass s μ₁ μ₂ (∑ p ∈ S, c p • legendreSquareBasis p) := by
  rw [memSmoothnessClass_iff]
  refine summable_of_ne_finset_zero (s := S) fun q hq ↦ ?_
  rw [flCoeff_sum_legendreBasis, Prod.mk.eta, ite_eq_right hq, abs_zero,
    Real.zero_rpow hs.ne', mul_zero]

/-- Exact `s`-th power formula for `smoothnessNorm` of a finite linear combination of
`legendreSquareBasis` when `0 < s`. -/
theorem smoothnessNorm_sum_legendreBasis_rpow {s μ₁ μ₂ : ℝ} (hs : 0 < s) (S : Finset (ℕ × ℕ))
    (c : ℕ × ℕ → ℝ) :
    smoothnessNorm s μ₁ μ₂ (∑ p ∈ S, c p • legendreSquareBasis p) ^ s =
      ∑ p ∈ S, underlineNat p.1 ^ (s * μ₁) * underlineNat p.2 ^ (s * μ₂) * |c p| ^ s := by
  rw [smoothnessNorm_rpow hs, tsum_eq_sum (s := S) fun q hq ↦ by
    rw [flCoeff_sum_legendreBasis, Prod.mk.eta, ite_eq_right hq, abs_zero,
      Real.zero_rpow hs.ne', mul_zero]]
  exact Finset.sum_congr rfl fun p hp ↦ by
    rw [flCoeff_sum_legendreBasis, Prod.mk.eta, ite_eq_left hp]

/-- Closed formula for `smoothnessNorm` of a finite linear combination of `legendreSquareBasis`
when `0 < s`. -/
theorem smoothnessNorm_sum_legendreBasis {s μ₁ μ₂ : ℝ} (hs : 0 < s) (S : Finset (ℕ × ℕ))
    (c : ℕ × ℕ → ℝ) :
    smoothnessNorm s μ₁ μ₂ (∑ p ∈ S, c p • legendreSquareBasis p) =
      (∑ p ∈ S,
        underlineNat p.1 ^ (s * μ₁) * underlineNat p.2 ^ (s * μ₂) * |c p| ^ s) ^ (1 / s) := by
  rw [← smoothnessNorm_sum_legendreBasis_rpow hs S c,
    ← Real.rpow_mul (smoothnessNorm_nonneg _ _ _ _), mul_one_div_cancel hs.ne', Real.rpow_one]

/-! ### 3. Slice norms and master `k`-tail Hölder bound -/

private theorem tsum_smoothnessSliceTerm_nonneg (s μ₁ μ₂ : ℝ) (f : L2Square) (j : ℕ) :
    0 ≤ ∑' k : ℕ,
      underlineNat k ^ (s * μ₁) * underlineNat j ^ (s * μ₂) * |flCoeff f k j| ^ s :=
  tsum_nonneg fun k ↦ mul_nonneg
    (mul_nonneg (underlineNat_rpow_nonneg k _) (underlineNat_rpow_nonneg j _))
    (Real.rpow_nonneg (abs_nonneg _) s)

private theorem summable_swap_smoothnessTerm {s μ₁ μ₂ : ℝ} {f : L2Square}
    (hf : MemSmoothnessClass s μ₁ μ₂ f) :
    Summable fun p : ℕ × ℕ ↦
      underlineNat p.2 ^ (s * μ₁) * underlineNat p.1 ^ (s * μ₂) * |flCoeff f p.2 p.1| ^ s :=
  (Equiv.prodComm ℕ ℕ).summable_iff.mpr ((memSmoothnessClass_iff s μ₁ μ₂ f).1 hf)

/-- `j`-slice smoothness functional with `1 / s`-th power of the weighted `k`-series at fixed
second index `j`. -/
def smoothnessSlice (s μ₁ μ₂ : ℝ) (f : L2Square) (j : ℕ) : ℝ :=
  (∑' k : ℕ, underlineNat k ^ (s * μ₁) * underlineNat j ^ (s * μ₂) * |flCoeff f k j| ^ s) ^ (1 / s)

/-- Definitional unfolding of `smoothnessSlice`. -/
theorem smoothnessSlice_def (s μ₁ μ₂ : ℝ) (f : L2Square) (j : ℕ) :
    smoothnessSlice s μ₁ μ₂ f j =
      (∑' k : ℕ,
        underlineNat k ^ (s * μ₁) * underlineNat j ^ (s * μ₂) * |flCoeff f k j| ^ s) ^ (1 / s) :=
  rfl

/-- Nonnegativity of `smoothnessSlice`. -/
theorem smoothnessSlice_nonneg (s μ₁ μ₂ : ℝ) (f : L2Square) (j : ℕ) :
    0 ≤ smoothnessSlice s μ₁ μ₂ f j :=
  Real.rpow_nonneg (tsum_smoothnessSliceTerm_nonneg s μ₁ μ₂ f j) (1 / s)

/-- `smoothnessSlice` of `0` vanishes when `0 < s`. -/
theorem smoothnessSlice_zero {s μ₁ μ₂ : ℝ} (hs : 0 < s) (j : ℕ) :
    smoothnessSlice s μ₁ μ₂ 0 j = 0 := by
  rw [smoothnessSlice_def]
  simp only [flCoeff_zero, abs_zero, Real.zero_rpow hs.ne', mul_zero, tsum_zero,
    Real.zero_rpow (one_div_ne_zero hs.ne')]

/-- Positive homogeneity of `smoothnessSlice` for `0 < s`. -/
theorem smoothnessSlice_smul {s μ₁ μ₂ : ℝ} (hs : 0 < s) (c : ℝ) (f : L2Square) (j : ℕ) :
    smoothnessSlice s μ₁ μ₂ (c • f) j = |c| * smoothnessSlice s μ₁ μ₂ f j := by
  rw [smoothnessSlice_def, smoothnessSlice_def]
  have hterm : ∀ k : ℕ,
      underlineNat k ^ (s * μ₁) * underlineNat j ^ (s * μ₂) * |flCoeff (c • f) k j| ^ s =
        |c| ^ s * (underlineNat k ^ (s * μ₁) * underlineNat j ^ (s * μ₂) *
          |flCoeff f k j| ^ s) := fun k ↦ by
    rw [flCoeff_smul, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg _)]; ring
  simp_rw [hterm, tsum_mul_left,
    Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) s)
      (tsum_smoothnessSliceTerm_nonneg s μ₁ μ₂ f j),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hs.ne', Real.rpow_one]

/-- Summability in `k` at fixed `j` for any `f` satisfying `MemSmoothnessClass s μ₁ μ₂ f`. -/
theorem summable_fst_of_memSmoothnessClass {s μ₁ μ₂ : ℝ} {f : L2Square}
    (hf : MemSmoothnessClass s μ₁ μ₂ f) (j : ℕ) :
    Summable fun k : ℕ ↦
      underlineNat k ^ (s * μ₁) * underlineNat j ^ (s * μ₂) * |flCoeff f k j| ^ s :=
  (summable_swap_smoothnessTerm hf).prod_factor j

/-- `s`-th power identity for `smoothnessSlice` when `0 < s`. -/
theorem smoothnessSlice_rpow {s μ₁ μ₂ : ℝ} (hs : 0 < s) (f : L2Square) (j : ℕ) :
    smoothnessSlice s μ₁ μ₂ f j ^ s =
      ∑' k : ℕ, underlineNat k ^ (s * μ₁) * underlineNat j ^ (s * μ₂) * |flCoeff f k j| ^ s := by
  rw [smoothnessSlice_def, ← Real.rpow_mul (tsum_smoothnessSliceTerm_nonneg s μ₁ μ₂ f j),
    one_div_mul_cancel hs.ne', Real.rpow_one]

/-- Summability of `j ↦ smoothnessSlice s μ₁ μ₂ f j ^ s` when `0 < s` and
`MemSmoothnessClass s μ₁ μ₂ f`. -/
theorem summable_smoothnessSlice_rpow {s μ₁ μ₂ : ℝ} (hs : 0 < s) {f : L2Square}
    (hf : MemSmoothnessClass s μ₁ μ₂ f) :
    Summable fun j : ℕ ↦ smoothnessSlice s μ₁ μ₂ f j ^ s :=
  (summable_swap_smoothnessTerm hf).prod.congr fun j ↦ (smoothnessSlice_rpow hs f j).symm

/-- Iterated `j`-sum identity `∑' j, smoothnessSlice s μ₁ μ₂ f j ^ s = smoothnessNorm s μ₁ μ₂ f ^ s`
for `0 < s` and `MemSmoothnessClass s μ₁ μ₂ f`. -/
theorem tsum_smoothnessSlice_rpow {s μ₁ μ₂ : ℝ} (hs : 0 < s) {f : L2Square}
    (hf : MemSmoothnessClass s μ₁ μ₂ f) :
    ∑' j : ℕ, smoothnessSlice s μ₁ μ₂ f j ^ s = smoothnessNorm s μ₁ μ₂ f ^ s := by
  have hswap := summable_swap_smoothnessTerm hf
  rw [smoothnessNorm_rpow hs, ← (Equiv.prodComm ℕ ℕ).tsum_eq]
  change ∑' j : ℕ, smoothnessSlice s μ₁ μ₂ f j ^ s =
    ∑' p : ℕ × ℕ,
      underlineNat p.2 ^ (s * μ₁) * underlineNat p.1 ^ (s * μ₂) * |flCoeff f p.2 p.1| ^ s
  rw [hswap.tsum_prod' hswap.prod_factor]
  exact tsum_congr fun j ↦ smoothnessSlice_rpow hs f j

/-- `ℓ^s` norm of `j ↦ smoothnessSlice s μ₁ μ₂ f j` equals `smoothnessNorm s μ₁ μ₂ f` for `0 < s`
and `MemSmoothnessClass s μ₁ μ₂ f`. -/
theorem rpow_tsum_smoothnessSlice_rpow {s μ₁ μ₂ : ℝ} (hs : 0 < s) {f : L2Square}
    (hf : MemSmoothnessClass s μ₁ μ₂ f) :
    (∑' j : ℕ, smoothnessSlice s μ₁ μ₂ f j ^ s) ^ (1 / s) = smoothnessNorm s μ₁ μ₂ f := by
  rw [tsum_smoothnessSlice_rpow hs hf, ← Real.rpow_mul (smoothnessNorm_nonneg _ _ _ _),
    mul_one_div_cancel hs.ne', Real.rpow_one]

/-- When `s = 1`, summing `smoothnessSlice 1 μ₁ μ₂ f j` over `j` recovers
`smoothnessNorm 1 μ₁ μ₂ f`. -/
theorem tsum_smoothnessSlice_one {μ₁ μ₂ : ℝ} {f : L2Square}
    (hf : MemSmoothnessClass 1 μ₁ μ₂ f) :
    ∑' j : ℕ, smoothnessSlice 1 μ₁ μ₂ f j = smoothnessNorm 1 μ₁ μ₂ f := by
  simpa using tsum_smoothnessSlice_rpow zero_lt_one hf

/-- Each slice norm `smoothnessSlice s μ₁ μ₂ f j` is bounded by `smoothnessNorm s μ₁ μ₂ f` when
`0 < s` and `MemSmoothnessClass s μ₁ μ₂ f`. -/
theorem smoothnessSlice_le_smoothnessNorm {s μ₁ μ₂ : ℝ} (hs : 0 < s) {f : L2Square}
    (hf : MemSmoothnessClass s μ₁ μ₂ f) (j : ℕ) :
    smoothnessSlice s μ₁ μ₂ f j ≤ smoothnessNorm s μ₁ μ₂ f := by
  rw [← Real.rpow_le_rpow_iff (smoothnessSlice_nonneg _ _ _ _ _) (smoothnessNorm_nonneg _ _ _ _) hs,
    ← tsum_smoothnessSlice_rpow hs hf]
  exact (summable_smoothnessSlice_rpow hs hf).le_tsum j fun j' _ ↦
    Real.rpow_nonneg (smoothnessSlice_nonneg _ _ _ _ j') s

/-- Explicit closed-form Hölder tail constant
`((μ₁ - 2 * r + 3 / 2) / (μ₁ - 2 * r + 1 / s + 1 / 2)) ^ ((s - 1) / s)`. -/
def tailHolderConst (r : ℕ) (s μ₁ : ℝ) : ℝ :=
  ((μ₁ - 2 * (r : ℝ) + 3 / 2) / (μ₁ - 2 * (r : ℝ) + 1 / s + 1 / 2)) ^ ((s - 1) / s)

/-- Definitional unfolding of `tailHolderConst`. -/
theorem tailHolderConst_def (r : ℕ) (s μ₁ : ℝ) :
    tailHolderConst r s μ₁ =
      ((μ₁ - 2 * (r : ℝ) + 3 / 2) / (μ₁ - 2 * (r : ℝ) + 1 / s + 1 / 2)) ^ ((s - 1) / s) :=
  rfl

/-- Positivity of `tailHolderConst r s μ₁` when `1 ≤ s` and `2 * r - 1 / s + 1 / 2 < μ₁`. -/
theorem tailHolderConst_pos {r : ℕ} {s μ₁ : ℝ} (hs : 1 ≤ s)
    (hμ₁ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ₁) :
    0 < tailHolderConst r s μ₁ := by
  rw [tailHolderConst_def]
  have hinv_le : 1 / s ≤ 1 := div_le_self zero_le_one hs
  exact Real.rpow_pos_of_pos (div_pos (by linarith) (by linarith)) _

/-- Uniform upper bound `tailHolderConst r s μ₁ ≤ 2` when `1 ≤ s` and
`2 * r - 1 / s + 1 / 2 < μ₁`. -/
theorem tailHolderConst_le_two {r : ℕ} {s μ₁ : ℝ} (hs : 1 ≤ s)
    (hμ₁ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ₁) :
    tailHolderConst r s μ₁ ≤ 2 := by
  rw [tailHolderConst_def]
  have hs_pos : 0 < s := zero_lt_one.trans_le hs
  have hinv_pos : 0 < 1 / s := one_div_pos.mpr hs_pos
  have hinv_le : 1 / s ≤ 1 := div_le_self zero_le_one hs
  have hden_pos : 0 < μ₁ - 2 * (r : ℝ) + 1 / s + 1 / 2 := by linarith
  calc ((μ₁ - 2 * (r : ℝ) + 3 / 2) / (μ₁ - 2 * (r : ℝ) + 1 / s + 1 / 2)) ^ ((s - 1) / s)
      ≤ ((μ₁ - 2 * (r : ℝ) + 3 / 2) / (μ₁ - 2 * (r : ℝ) + 1 / s + 1 / 2)) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le ((one_le_div hden_pos).mpr (by linarith))
          ((div_le_iff₀ hs_pos).mpr (by linarith))
    _ ≤ 2 := by rw [Real.rpow_one]; exact (div_le_iff₀ hden_pos).mpr (by linarith)

private theorem tsum_tail_holder_core {r : ℕ} {s μ₁ : ℝ} (hs : 1 < s)
    (hμ₁ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ₁) {a : ℕ → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hsa : Summable fun k ↦ a k ^ s) {A : ℝ} (hA_nonneg : 0 ≤ A)
    (ha_tsum : (∑' k, a k ^ s) ^ (1 / s) ≤ A) {M : ℕ} (hM : 1 ≤ M) :
    let b : ℕ → ℝ := fun k ↦ if M ≤ k then (k : ℝ) ^ (-(μ₁ - 2 * (r : ℝ) + 3 / 2)) else 0
    Summable (fun k ↦ a k * b k) ∧
      ∑' k, a k * b k ≤
        tailHolderConst r s μ₁ * A * (M : ℝ) ^ (-(μ₁ - 2 * (r : ℝ) + 1 / s + 1 / 2)) := by
  intro b
  have hs_pos : 0 < s := zero_lt_one.trans hs
  have hs1_pos : 0 < s - 1 := sub_pos.mpr hs
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hs1_ne : s - 1 ≠ 0 := hs1_pos.ne'
  let q := s / (s - 1)
  let α := (μ₁ - 2 * (r : ℝ) + 3 / 2) * q
  have hq_pos : 0 < q := div_pos hs_pos hs1_pos
  have hb_nonneg : ∀ k, 0 ≤ b k := fun k ↦ by dsimp only [b]; split_ifs <;> positivity
  have hden : 1 < μ₁ - 2 * (r : ℝ) + 1 / s + 1 / 2 := by linarith
  have hα_sub : α - 1 = s * (μ₁ - 2 * (r : ℝ) + 1 / s + 1 / 2) / (s - 1) := by
    dsimp only [α, q]; field_simp; ring
  have hα : 1 < α := by
    have : 0 < α - 1 := by rw [hα_sub]; positivity
    linarith
  have hbq_eq : ∀ k, b k ^ q = if M ≤ k then (k : ℝ) ^ (-α) else 0 := fun k ↦ by
    dsimp only [b, α]
    split_ifs with hk
    · rw [← Real.rpow_mul (Nat.cast_nonneg k), neg_mul]
    · exact Real.zero_rpow hq_pos.ne'
  have hsb : Summable (fun k ↦ b k ^ q) := by
    simp_rw [hbq_eq]
    exact (summable_nat_rpow_neg hα).of_nonneg_of_le
      (fun k ↦ by split_ifs <;> [exact Real.rpow_nonneg (Nat.cast_nonneg k) _; exact le_rfl])
      (fun k ↦ by split_ifs <;> [exact le_rfl; exact Real.rpow_nonneg (Nat.cast_nonneg k) _])
  have hqb_nn : 0 ≤ ∑' k, b k ^ q := tsum_nonneg fun k ↦ Real.rpow_nonneg (hb_nonneg k) q
  have hb_tsum : (∑' k, b k ^ q) ^ ((s - 1) / s) ≤
      tailHolderConst r s μ₁ * (M : ℝ) ^ (-(μ₁ - 2 * (r : ℝ) + 1 / s + 1 / 2)) := by
    have htail : ∑' k, b k ^ q ≤ (α / (α - 1)) * (M : ℝ) ^ (1 - α) := by
      simp_rw [hbq_eq]; exact tsum_from_rpow_neg_le hα hM
    have hα_quot : α / (α - 1) =
        (μ₁ - 2 * (r : ℝ) + 3 / 2) / (μ₁ - 2 * (r : ℝ) + 1 / s + 1 / 2) := by
      have hden_ne : μ₁ - 2 * (r : ℝ) + 1 / s + 1 / 2 ≠ 0 := (zero_lt_one.trans hden).ne'
      rw [hα_sub]; dsimp only [α, q]; field_simp
    have hexp_mul : (1 - α) * ((s - 1) / s) = -(μ₁ - 2 * (r : ℝ) + 1 / s + 1 / 2) := by
      rw [show 1 - α = -(α - 1) by ring, hα_sub]; field_simp
    calc (∑' k, b k ^ q) ^ ((s - 1) / s)
        ≤ ((α / (α - 1)) * (M : ℝ) ^ (1 - α)) ^ ((s - 1) / s) :=
          Real.rpow_le_rpow hqb_nn htail (div_nonneg hs1_pos.le hs_pos.le)
      _ = (α / (α - 1)) ^ ((s - 1) / s) * ((M : ℝ) ^ (1 - α)) ^ ((s - 1) / s) :=
          Real.mul_rpow (div_nonneg (zero_lt_one.trans hα).le (sub_pos.mpr hα).le)
            (Real.rpow_nonneg (Nat.cast_nonneg M) _)
      _ = tailHolderConst r s μ₁ * (M : ℝ) ^ (-(μ₁ - 2 * (r : ℝ) + 1 / s + 1 / 2)) := by
          rw [tailHolderConst_def, ← hα_quot, ← Real.rpow_mul (Nat.cast_nonneg M), hexp_mul]
  obtain ⟨hsum_ab, hle_ab⟩ := tsum_mul_le_tsum_rpow_mul ha hb_nonneg hs hsa hsb
  refine ⟨hsum_ab, ?_⟩
  calc ∑' k, a k * b k
      ≤ (∑' k, a k ^ s) ^ (1 / s) * (∑' k, b k ^ q) ^ ((s - 1) / s) := hle_ab
    _ ≤ A * (tailHolderConst r s μ₁ * (M : ℝ) ^ (-(μ₁ - 2 * (r : ℝ) + 1 / s + 1 / 2))) :=
        mul_le_mul ha_tsum hb_tsum (Real.rpow_nonneg hqb_nn _) hA_nonneg
    _ = tailHolderConst r s μ₁ * A * (M : ℝ) ^ (-(μ₁ - 2 * (r : ℝ) + 1 / s + 1 / 2)) := by ring

/-- Master `k`-tail Hölder inequality for Fourier-Legendre slices: for `1 ≤ s`,
`2 * r - 1 / s + 1 / 2 < μ₁`, `f` in `MemSmoothnessClass s μ₁ μ₂`, and `1 ≤ M`, the tail series
`∑_{k ≥ M} |flCoeff f k j| * k ^ (2 * r - 3 / 2)` is summable and bounded by
`tailHolderConst r s μ₁ * underlineNat j ^ (-μ₂) * smoothnessSlice s μ₁ μ₂ f j *
M ^ (-(μ₁ - 2 * r + 1 / s + 1 / 2))`. -/
theorem tsum_tail_flCoeff_mul_rpow_le {r : ℕ} {s μ₁ μ₂ : ℝ} (hs : 1 ≤ s)
    (hμ₁ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ₁) {f : L2Square}
    (hf : MemSmoothnessClass s μ₁ μ₂ f) (j : ℕ) {M : ℕ} (hM : 1 ≤ M) :
    Summable (fun k : ℕ ↦
      if M ≤ k then |flCoeff f k j| * (k : ℝ) ^ (2 * (r : ℝ) - 3 / 2) else 0) ∧
      ∑' k : ℕ, (if M ≤ k then |flCoeff f k j| * (k : ℝ) ^ (2 * (r : ℝ) - 3 / 2) else 0) ≤
        tailHolderConst r s μ₁ * underlineNat j ^ (-μ₂) * smoothnessSlice s μ₁ μ₂ f j *
          (M : ℝ) ^ (-(μ₁ - 2 * (r : ℝ) + 1 / s + 1 / 2)) := by
  have hs_pos : 0 < s := zero_lt_one.trans_le hs
  have hslice_sum := summable_fst_of_memSmoothnessClass hf j
  let a : ℕ → ℝ := fun k ↦
    if M ≤ k then (k : ℝ) ^ μ₁ * underlineNat j ^ μ₂ * |flCoeff f k j| else 0
  let b : ℕ → ℝ := fun k ↦ if M ≤ k then (k : ℝ) ^ (-(μ₁ - 2 * (r : ℝ) + 3 / 2)) else 0
  have ha_nonneg : ∀ k, 0 ≤ a k := fun k ↦ by
    dsimp only [a]; split_ifs <;> positivity [underlineNat_rpow_nonneg j μ₂]
  have hb_nonneg : ∀ k, 0 ≤ b k := fun k ↦ by dsimp only [b]; split_ifs <;> positivity
  have ha_rpow_le : ∀ k, a k ^ s ≤
      underlineNat k ^ (s * μ₁) * underlineNat j ^ (s * μ₂) * |flCoeff f k j| ^ s := fun k ↦ by
    dsimp only [a]
    split_ifs with hk
    · rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _)
        (underlineNat_rpow_nonneg j μ₂)) (abs_nonneg _),
        Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg k) _) (underlineNat_rpow_nonneg j μ₂),
        ← Real.rpow_mul (Nat.cast_nonneg k), ← Real.rpow_mul (underlineNat_pos j).le,
        underlineNat_eq_of_one_le (hM.trans hk), mul_comm μ₁ s, mul_comm μ₂ s]
    · rw [Real.zero_rpow hs_pos.ne']
      exact mul_nonneg (mul_nonneg (underlineNat_rpow_nonneg k _) (underlineNat_rpow_nonneg j _))
        (Real.rpow_nonneg (abs_nonneg _) s)
  have hsa : Summable (fun k ↦ a k ^ s) :=
    hslice_sum.of_nonneg_of_le (fun k ↦ Real.rpow_nonneg (ha_nonneg k) s) ha_rpow_le
  have ha_nn : 0 ≤ ∑' k, a k ^ s := tsum_nonneg fun k ↦ Real.rpow_nonneg (ha_nonneg k) s
  have ha_tsum : (∑' k, a k ^ s) ^ (1 / s) ≤ smoothnessSlice s μ₁ μ₂ f j := by
    have hle : ∑' k, a k ^ s ≤ smoothnessSlice s μ₁ μ₂ f j ^ s := by
      rw [smoothnessSlice_rpow hs_pos f j]; exact hsa.tsum_le_tsum ha_rpow_le hslice_sum
    calc (∑' k, a k ^ s) ^ (1 / s)
        ≤ (smoothnessSlice s μ₁ μ₂ f j ^ s) ^ (1 / s) :=
          Real.rpow_le_rpow ha_nn hle (one_div_nonneg.mpr hs_pos.le)
      _ = smoothnessSlice s μ₁ μ₂ f j := by
          rw [← Real.rpow_mul (smoothnessSlice_nonneg _ _ _ _ _),
            mul_one_div_cancel hs_pos.ne', Real.rpow_one]
  have hterm : (fun k : ℕ ↦
      if M ≤ k then |flCoeff f k j| * (k : ℝ) ^ (2 * (r : ℝ) - 3 / 2) else 0) =
      fun k : ℕ ↦ underlineNat j ^ (-μ₂) * (a k * b k) := by
    ext k; dsimp only [a, b]
    split_ifs with hk
    · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hM.trans hk
      have hj1 : underlineNat j ^ (-μ₂) * underlineNat j ^ μ₂ = 1 := by
        rw [← Real.rpow_add (underlineNat_pos j), neg_add_cancel, Real.rpow_zero]
      have hk_exp : (k : ℝ) ^ μ₁ * (k : ℝ) ^ (-(μ₁ - 2 * (r : ℝ) + 3 / 2)) =
          (k : ℝ) ^ (2 * (r : ℝ) - 3 / 2) := by
        rw [← Real.rpow_add hk_pos]; congr 1; ring
      calc |flCoeff f k j| * (k : ℝ) ^ (2 * (r : ℝ) - 3 / 2)
          = (underlineNat j ^ (-μ₂) * underlineNat j ^ μ₂) * |flCoeff f k j| *
              ((k : ℝ) ^ μ₁ * (k : ℝ) ^ (-(μ₁ - 2 * (r : ℝ) + 3 / 2))) := by
            rw [hj1, one_mul, hk_exp]
        _ = underlineNat j ^ (-μ₂) *
              (((k : ℝ) ^ μ₁ * underlineNat j ^ μ₂ * |flCoeff f k j|) *
                (k : ℝ) ^ (-(μ₁ - 2 * (r : ℝ) + 3 / 2))) := by ring
    · ring
  have hab : Summable (fun k ↦ a k * b k) ∧
      ∑' k, a k * b k ≤
        tailHolderConst r s μ₁ * smoothnessSlice s μ₁ μ₂ f j *
          (M : ℝ) ^ (-(μ₁ - 2 * (r : ℝ) + 1 / s + 1 / 2)) := by
    rcases hs.eq_or_lt with rfl | hs_gt
    · have ha1 : Summable a := by simpa using hsa
      have ha1_tsum : ∑' k, a k ≤ smoothnessSlice 1 μ₁ μ₂ f j := by simpa using ha_tsum
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
      have hb_le : ∀ k, b k ≤ (M : ℝ) ^ (-(μ₁ - 2 * (r : ℝ) + 3 / 2)) := fun k ↦ by
        dsimp only [b]
        split_ifs with hk
        · exact Real.rpow_le_rpow_of_nonpos hM_pos (by exact_mod_cast hk) (by linarith)
        · exact Real.rpow_nonneg hM_pos.le _
      obtain ⟨hsum_ab, hle_ab⟩ := tsum_mul_le_tsum_mul_const ha_nonneg hb_nonneg hb_le ha1
      refine ⟨hsum_ab, ?_⟩
      rw [show tailHolderConst r 1 μ₁ = 1 by simp [tailHolderConst_def], one_mul,
        show -(μ₁ - 2 * (r : ℝ) + 1 / (1 : ℝ) + 1 / 2) = -(μ₁ - 2 * (r : ℝ) + 3 / 2) by ring]
      exact hle_ab.trans (mul_le_mul_of_nonneg_right ha1_tsum (Real.rpow_nonneg hM_pos.le _))
    · exact tsum_tail_holder_core hs_gt hμ₁ ha_nonneg hsa (smoothnessSlice_nonneg _ _ _ _ _)
        ha_tsum hM
  rw [hterm]
  refine ⟨hab.1.mul_left _, ?_⟩
  rw [tsum_mul_left]
  calc underlineNat j ^ (-μ₂) * ∑' k, a k * b k
      ≤ underlineNat j ^ (-μ₂) *
          (tailHolderConst r s μ₁ * smoothnessSlice s μ₁ μ₂ f j *
            (M : ℝ) ^ (-(μ₁ - 2 * (r : ℝ) + 1 / s + 1 / 2))) :=
        mul_le_mul_of_nonneg_left hab.2 (underlineNat_rpow_nonneg j (-μ₂))
    _ = tailHolderConst r s μ₁ * underlineNat j ^ (-μ₂) * smoothnessSlice s μ₁ μ₂ f j *
          (M : ℝ) ^ (-(μ₁ - 2 * (r : ℝ) + 1 / s + 1 / 2)) := by ring

/-- Finite `Icc` version of the master `k`-tail Hölder inequality on Fourier-Legendre slices. -/
theorem sum_Icc_flCoeff_mul_rpow_le {r : ℕ} {s μ₁ μ₂ : ℝ} (hs : 1 ≤ s)
    (hμ₁ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ₁) {f : L2Square}
    (hf : MemSmoothnessClass s μ₁ μ₂ f) (j : ℕ) {M : ℕ} (hM : 1 ≤ M) (N : ℕ) :
    ∑ k ∈ Finset.Icc M N, |flCoeff f k j| * (k : ℝ) ^ (2 * (r : ℝ) - 3 / 2) ≤
      tailHolderConst r s μ₁ * underlineNat j ^ (-μ₂) * smoothnessSlice s μ₁ μ₂ f j *
        (M : ℝ) ^ (-(μ₁ - 2 * (r : ℝ) + 1 / s + 1 / 2)) := by
  obtain ⟨hsum, htsum⟩ := tsum_tail_flCoeff_mul_rpow_le hs hμ₁ hf j hM
  calc ∑ k ∈ Finset.Icc M N, |flCoeff f k j| * (k : ℝ) ^ (2 * (r : ℝ) - 3 / 2)
      = ∑ k ∈ Finset.Icc M N,
          (if M ≤ k then |flCoeff f k j| * (k : ℝ) ^ (2 * (r : ℝ) - 3 / 2) else 0) :=
        Finset.sum_congr rfl fun k hk ↦ (ite_eq_left (Finset.mem_Icc.1 hk).1).symm
    _ ≤ ∑' k : ℕ,
          (if M ≤ k then |flCoeff f k j| * (k : ℝ) ^ (2 * (r : ℝ) - 3 / 2) else 0) :=
        hsum.sum_le_tsum _ fun k _ ↦ by
          split_ifs <;> [exact mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg k) _);
            exact le_rfl]
    _ ≤ tailHolderConst r s μ₁ * underlineNat j ^ (-μ₂) * smoothnessSlice s μ₁ μ₂ f j *
          (M : ℝ) ^ (-(μ₁ - 2 * (r : ℝ) + 1 / s + 1 / 2)) := htsum

end Papers.arxiv_2309_05425
