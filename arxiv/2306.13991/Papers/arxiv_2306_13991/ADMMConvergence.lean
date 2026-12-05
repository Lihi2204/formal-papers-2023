module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rongrong Lin, Yingjia Yao, Yulan Liu,
   "Kernel Support Vector Machine Classifiers with the $\ell_0$-Norm Hinge Loss",
   arXiv:2306.13991 (v1), https://arxiv.org/abs/2306.13991. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_13991.ADMM

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# ADMM Convergence Analysis for $\ell_0$-KSVM

Formalization of Section 4.3 of Rongrong Lin, Yingjia Yao, and Yulan Liu,
"Kernel Support Vector Machine Classifiers with the $\ell_0$-Norm Hinge Loss"
(`arXiv:2306.13991v1`, `L01KSVM_IEEE.tex`).

## Main declarations

* `Papers.arxiv_2306_13991.tendsto_subseq_isProximalStationaryPoint_of_isAdmmTrajectory`,
  `Papers.arxiv_2306_13991.tendsto_subseq_isProximalStationaryPoint_of_isAdmmTrajectoryEq`,
  `Papers.arxiv_2306_13991.tendsto_isProximalStationaryPoint_of_isAdmmTrajectory`, and
  `Papers.arxiv_2306_13991.tendsto_isProximalStationaryPoint_of_isAdmmTrajectoryEq`:
  subsequential and full-sequence convergence of ADMM limit points to proximal stationary
  points, KKT points, and local minimizers.
* `Papers.arxiv_2306_13991.exists_admm_subseq_limit_not_kkt`,
  `Papers.arxiv_2306_13991.exists_admm_trajectory_limit_boundary_tie`, and
  `Papers.arxiv_2306_13991.admm_convergence_witness_finTwo`: subsequential 2-cycle necessity
  counterexample, convergent trajectory tie-boundary counterexample, and non-vacuity witness.

## Source correspondence

* `L01KSVM_IEEE.tex`:
  - Section 4.3:
    `tendsto_subseq_isProximalStationaryPoint_of_isAdmmTrajectory`,
    `tendsto_subseq_isProximalStationaryPoint_of_isAdmmTrajectoryEq`,
    `tendsto_isProximalStationaryPoint_of_isAdmmTrajectory`,
    `tendsto_isProximalStationaryPoint_of_isAdmmTrajectoryEq`,
    `exists_admm_subseq_limit_not_kkt`,
    `exists_admm_trajectory_limit_boundary_tie`.

## Formalization Notes

* In `arXiv:2306.13991v1`, Section 4.3, Theorem 4.2 states that any limit
  point $(\bc^*, b^*, \bu^*, \boldsymbol{\lambda}^*)$ of Algorithm 4.1 is a proximal stationary
  point with exact step size $\gamma = 1/\sigma$. Two aspects require explicit sharpening:
  (1) Because the active threshold interval $(0, \sqrt{2C/\sigma}]$ is half-open on the right while
  `\eqref{Prox}` breaks ties at $\sqrt{2C/\sigma}$ to $0$, an inactive coordinate approaching
  $\sqrt{2C/\sigma}$ from above yields $u^*_i = \eta^*_i = \sqrt{2C/\sigma} > 0$, where
  `\eqref{Prox}` at $\gamma = 1/\sigma$ evaluates to $0 \ne u^*_i$
  (`exists_admm_trajectory_limit_boundary_tie`); and (2) for subsequential limits along `φ j`,
  the proof takes limits of consecutive iterates `φ j` and `φ j + 1` to the same point `sStar`
  (`hlim1`), and an explicit 2-cycle trajectory (`exists_admm_subseq_limit_not_kkt`) shows that
  convergence along `φ j` alone can produce an infeasible non-KKT limit point. Under `hlim1`,
  every limit point unconditionally satisfies the set-valued proximal equation `\eqref{Prox0}` at
  $\gamma = 1/\sigma$, KKT conditions, `IsProximalStationaryPoint` (for $\gamma < 1/\sigma$, and
  at $\gamma = 1/\sigma$ when $\forall i,\, u^*_i \ne \sqrt{2C/\sigma}$), and local optimality.
-/

public section

noncomputable section

open Filter Finset InnerProductSpace Matrix Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2306_13991

/-! ### Convergence analysis of the ADMM algorithm -/

section ConvergenceAnalysis

/-- Core subsequential convergence proof parameterized by a limit sequence `lamB` for the
multiplier appearing in the `b`-update (covering both `IsAdmmTrajectory` and
`IsAdmmTrajectoryEq`). -/
private theorem tendsto_subseq_admm_core {m : ℕ} (hm : 0 < m)
    {K : Matrix (Fin m) (Fin m) ℝ} (hK : K.PosSemidef)
    {y : Fin m → ℝ} (hy : ∀ i : Fin m, (y i) ^ 2 = 1)
    {C σ ι : ℝ} (hC : 0 < C) (hσ : 0 < σ) (hι : 0 < ι)
    {s : ℕ → EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)}
    {φ : ℕ → ℕ}
    {sStar : EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)}
    (hlim0 : Tendsto (fun j ↦ s (φ j)) atTop (𝓝 sStar))
    (hlim1 : Tendsto (fun j ↦ s (φ j + 1)) atTop (𝓝 sStar))
    (lamB : ℕ → EuclideanSpace ℝ (Fin m))
    (hlamB_lim : Tendsto lamB atTop (𝓝 sStar.2.2.2))
    (hu_step : ∀ j, (s (φ j + 1)).2.2.1 =
      admmUpdateU C σ (admmEta K y σ (s (φ j)).1 (s (φ j)).2.1 (s (φ j)).2.2.2))
    (hc_step : ∀ j,
      IsAdmmCEq K y σ (s (φ j + 1)).2.2.1 (s (φ j)).2.1 (s (φ j)).2.2.2 (s (φ j + 1)).1)
    (hb_step : ∀ j, (s (φ j + 1)).2.1 =
      admmUpdateB y σ (s (φ j + 1)).2.2.1 K (s (φ j + 1)).1 (lamB j))
    (hlam_step : ∀ j, (s (φ j + 1)).2.2.2 =
      admmUpdateLam K y C σ ι (s (φ j)) (s (φ j + 1)).2.2.1 (s (φ j + 1)).1 (s (φ j + 1)).2.1) :
    IsSetProximalStationaryPointWith K y C sStar.1 sStar.2.1 sStar.2.2.1 sStar.2.2.2 (1 / σ) ∧
      IsKKTPointWith K y C sStar.1 sStar.2.1 sStar.2.2.1 sStar.2.2.2 ∧
      IsProximalStationaryPoint K y C sStar.1 sStar.2.1 sStar.2.2.1 ∧
      (L0KsvmSplitFeasible K y sStar.1 sStar.2.1 sStar.2.2.1 ∧
        IsLocalMinOn
          (fun q : EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m) ↦
            l0KsvmSplitObj K C q.1 q.2.2)
          {q | L0KsvmSplitFeasible K y q.1 q.2.1 q.2.2}
          (sStar.1, sStar.2.1, sStar.2.2.1)) ∧
      ((∀ i : Fin m, sStar.2.2.1 i ≠ Real.sqrt (2 * C / σ)) →
        IsProximalStationaryPointWith K y C sStar.1 sStar.2.1 sStar.2.2.1 sStar.2.2.2 (1 / σ)) := by
  let Γseq : ℕ → Finset (Fin m) := fun j ↦
    admmActiveSet C σ (admmEta K y σ (s (φ j)).1 (s (φ j)).2.1 (s (φ j)).2.2.2)
  obtain ⟨Γ, hinf⟩ := Finite.exists_infinite_fiber Γseq
  have hinf_set : (Γseq ⁻¹' {Γ}).Infinite := Set.infinite_coe_iff.mp hinf
  have hstep : ∀ N : ℕ, ∃ j : ℕ, N < j ∧ Γseq j = Γ := fun N ↦
    let ⟨j, hj_mem, hj_gt⟩ := hinf_set.exists_gt N
    ⟨j, hj_gt, hj_mem⟩
  let ψ : ℕ → ℕ := Nat.rec (Classical.choose (hstep 0))
    fun _ prev ↦ Classical.choose (hstep prev)
  have hψ_lt : ∀ n : ℕ, ψ n < ψ (n + 1) := fun n ↦
    (Classical.choose_spec (hstep (ψ n))).1
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ hψ_lt
  have hΓ_eq : ∀ n : ℕ, Γseq (ψ n) = Γ := fun n ↦ by
    cases n with
    | zero => exact (Classical.choose_spec (hstep 0)).2
    | succ k => exact (Classical.choose_spec (hstep (ψ k))).2
  have hc0 : Tendsto (fun n ↦ (s (φ (ψ n))).1) atTop (𝓝 sStar.1) :=
    (continuous_fst.tendsto sStar).comp (hlim0.comp hψ_mono.tendsto_atTop)
  have hb0 : Tendsto (fun n ↦ (s (φ (ψ n))).2.1) atTop (𝓝 sStar.2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto sStar).comp (hlim0.comp hψ_mono.tendsto_atTop)
  have hlam0 : Tendsto (fun n ↦ (s (φ (ψ n))).2.2.2) atTop (𝓝 sStar.2.2.2) :=
    ((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto sStar).comp
      (hlim0.comp hψ_mono.tendsto_atTop)
  have hc1 : Tendsto (fun n ↦ (s (φ (ψ n) + 1)).1) atTop (𝓝 sStar.1) :=
    (continuous_fst.tendsto sStar).comp (hlim1.comp hψ_mono.tendsto_atTop)
  have hb1 : Tendsto (fun n ↦ (s (φ (ψ n) + 1)).2.1) atTop (𝓝 sStar.2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto sStar).comp (hlim1.comp hψ_mono.tendsto_atTop)
  have hu1 : Tendsto (fun n ↦ (s (φ (ψ n) + 1)).2.2.1) atTop (𝓝 sStar.2.2.1) :=
    ((continuous_fst.comp (continuous_snd.comp continuous_snd)).tendsto sStar).comp
      (hlim1.comp hψ_mono.tendsto_atTop)
  have hlam1 : Tendsto (fun n ↦ (s (φ (ψ n) + 1)).2.2.2) atTop (𝓝 sStar.2.2.2) :=
    ((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto sStar).comp
      (hlim1.comp hψ_mono.tendsto_atTop)
  have hlamB_sub : Tendsto (fun n ↦ lamB (ψ n)) atTop (𝓝 sStar.2.2.2) :=
    hlamB_lim.comp hψ_mono.tendsto_atTop
  have hcoord : ∀ {f : ℕ → EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin m)},
      Tendsto f atTop (𝓝 x) → ∀ i : Fin m, Tendsto (fun n ↦ f n i) atTop (𝓝 (x i)) :=
    fun hf i ↦ (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).continuousAt.tendsto.comp hf
  have hsum_lim : ∀ {f : Fin m → ℕ → ℝ} {a : Fin m → ℝ},
      (∀ j : Fin m, Tendsto (f j) atTop (𝓝 (a j))) →
      Tendsto (fun n ↦ ∑ j : Fin m, f j n) atTop (𝓝 (∑ j : Fin m, a j)) := by
    intro f a hf
    have hgen : ∀ s : Finset (Fin m),
        Tendsto (fun n ↦ ∑ j ∈ s, f j n) atTop (𝓝 (∑ j ∈ s, a j)) := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | @insert j t hj ih =>
        simp only [Finset.sum_insert hj]
        exact (hf j).add ih
    exact hgen Finset.univ
  have hc0_i := hcoord hc0
  have hlam0_i := hcoord hlam0
  have hc1_i := hcoord hc1
  have hu1_i := hcoord hu1
  have hlam1_i := hcoord hlam1
  have hlamB_i := hcoord hlamB_sub
  have hmulVec_lim : ∀ {f : ℕ → EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin m)},
      Tendsto f atTop (𝓝 x) → ∀ i : Fin m,
      Tendsto (fun n ↦ (K *ᵥ (f n).ofLp) i) atTop (𝓝 ((K *ᵥ x.ofLp) i)) := by
    intro f x hf i
    simp only [Matrix.mulVec, dotProduct]
    exact hsum_lim fun j ↦ tendsto_const_nhds.mul (hcoord hf j)
  have hKc0_i := hmulVec_lim hc0
  have hKc1_i := hmulVec_lim hc1
  let η : ℕ → EuclideanSpace ℝ (Fin m) := fun n ↦
    admmEta K y σ (s (φ (ψ n))).1 (s (φ (ψ n))).2.1 (s (φ (ψ n))).2.2.2
  let ηStar : EuclideanSpace ℝ (Fin m) := admmEta K y σ sStar.1 sStar.2.1 sStar.2.2.2
  have hη_lim : ∀ i : Fin m, Tendsto (fun n ↦ η n i) atTop (𝓝 (ηStar i)) := by
    intro i
    simp only [η, ηStar, admmEta_apply]
    exact (((tendsto_const_nhds.sub (tendsto_const_nhds.mul (hKc0_i i))).sub
      (hb0.mul tendsto_const_nhds)).sub ((hlam0_i i).div_const σ))
  let ωStar : Fin m → ℝ := fun i ↦
    sStar.2.2.1 i + y i * (K *ᵥ sStar.1.ofLp) i + sStar.2.1 * y i - 1
  have hlam_eq : ∀ i : Fin m,
      (i ∈ Γ → ωStar i = 0) ∧ (i ∉ Γ → sStar.2.2.2 i = 0) := by
    intro i
    refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
    · have hseq : (fun n ↦ (s (φ (ψ n) + 1)).2.2.2 i) =
          fun n ↦ (s (φ (ψ n))).2.2.2 i +
            ι * σ * ((s (φ (ψ n) + 1)).2.2.1 i + y i * (K *ᵥ (s (φ (ψ n) + 1)).1.ofLp) i +
              (s (φ (ψ n) + 1)).2.1 * y i - 1) := by
        ext n
        have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin m) ↦ w i) (hlam_step (ψ n))
        have hmem : i ∈ Γseq (ψ n) := (hΓ_eq n).symm ▸ hi
        simpa [Γseq, hmem] using h1
      have hlim_rhs : Tendsto (fun n ↦ (s (φ (ψ n))).2.2.2 i +
          ι * σ * ((s (φ (ψ n) + 1)).2.2.1 i + y i * (K *ᵥ (s (φ (ψ n) + 1)).1.ofLp) i +
            (s (φ (ψ n) + 1)).2.1 * y i - 1))
          atTop (𝓝 (sStar.2.2.2 i + ι * σ * ωStar i)) := by
        refine (hlam0_i i).add (tendsto_const_nhds.mul ?_)
        exact (((hu1_i i).add (tendsto_const_nhds.mul (hKc1_i i))).add
          (hb1.mul tendsto_const_nhds)).sub tendsto_const_nhds
      have hlam1_ii := hlam1_i i
      rw [hseq] at hlam1_ii
      have heq := tendsto_nhds_unique hlam1_ii hlim_rhs
      have hmul0 : ι * σ * ωStar i = 0 := by linarith
      exact (mul_eq_zero.mp hmul0).resolve_left (mul_ne_zero hι.ne' hσ.ne')
    · have hseq : (fun n ↦ (s (φ (ψ n) + 1)).2.2.2 i) = fun _ ↦ (0 : ℝ) := by
        ext n
        have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin m) ↦ w i) (hlam_step (ψ n))
        have hnmem : i ∉ Γseq (ψ n) := (hΓ_eq n).symm ▸ hi
        simpa [Γseq, hnmem] using h1
      have hlam1_ii := hlam1_i i
      rw [hseq] at hlam1_ii
      exact tendsto_nhds_unique hlam1_ii tendsto_const_nhds
  have hu_eq : ∀ i : Fin m,
      (i ∈ Γ → sStar.2.2.1 i = 0) ∧ (i ∉ Γ → sStar.2.2.1 i = ηStar i) := by
    intro i
    refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
    · have hseq : (fun n ↦ (s (φ (ψ n) + 1)).2.2.1 i) = fun _ ↦ (0 : ℝ) := by
        ext n
        have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin m) ↦ w i) (hu_step (ψ n))
        have hmem : i ∈ Γseq (ψ n) := (hΓ_eq n).symm ▸ hi
        rw [h1]
        exact (admmUpdateU_eq_piecewise C σ (η n) i).1 hmem
      have hu1_ii := hu1_i i
      rw [hseq] at hu1_ii
      exact tendsto_nhds_unique hu1_ii tendsto_const_nhds
    · have hseq : (fun n ↦ (s (φ (ψ n) + 1)).2.2.1 i) = fun n ↦ η n i := by
        ext n
        have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin m) ↦ w i) (hu_step (ψ n))
        have hnmem : i ∉ Γseq (ψ n) := (hΓ_eq n).symm ▸ hi
        rw [h1]
        exact (admmUpdateU_eq_piecewise C σ (η n) i).2 hnmem
      have hu1_ii := hu1_i i
      rw [hseq] at hu1_ii
      exact tendsto_nhds_unique hu1_ii (hη_lim i)
  have hω0 : ∀ i : Fin m, ωStar i = 0 := by
    intro i
    by_cases hi : i ∈ Γ
    · exact (hlam_eq i).1 hi
    · have hui := (hu_eq i).2 hi
      have hlami := (hlam_eq i).2 hi
      dsimp [ηStar, admmEta_apply] at hui
      rw [hlami, zero_div, sub_zero] at hui
      dsimp [ωStar]
      linarith
  have hfeas : L0KsvmSplitFeasible K y sStar.1 sStar.2.1 sStar.2.2.1 := by
    rw [L0KsvmSplitFeasible_iff]
    intro i
    have h := hω0 i
    dsimp [ωStar] at h
    linarith
  have hηStar_eq : ∀ i : Fin m, ηStar i = sStar.2.2.1 i - (1 / σ) * sStar.2.2.2 i := fun i ↦ by
    have h := hω0 i
    dsimp [ηStar, admmEta_apply, ωStar] at h ⊢
    rw [div_eq_mul_inv, one_div]
    linarith
  have hγ_pos : 0 < (1 / σ : ℝ) := one_div_pos.mpr hσ
  have h2Cσ : 2 * (1 / σ) * C = 2 * C / σ := by ring
  have hprox_set : sStar.2.2.1 ∈ l01ProxSet (1 / σ) C (sStar.2.2.1 - (1 / σ) • sStar.2.2.2) := by
    rw [mem_l01ProxSet_iff_coords hγ_pos hC]
    intro i
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ← hηStar_eq i, h2Cσ]
    by_cases hi : i ∈ Γ
    · have hu0 : sStar.2.2.1 i = 0 := (hu_eq i).1 hi
      have hpos_seq : ∀ n, 0 < η n i := fun n ↦
        have hmem : i ∈ Γseq (ψ n) := (hΓ_eq n).symm ▸ hi
        (mem_admmActiveSet_iff.mp hmem).1
      have hle_seq : ∀ n, η n i ≤ Real.sqrt (2 * C / σ) := fun n ↦
        have hmem : i ∈ Γseq (ψ n) := (hΓ_eq n).symm ▸ hi
        (mem_admmActiveSet_iff.mp hmem).2
      have hnonneg : 0 ≤ ηStar i :=
        ge_of_tendsto (hη_lim i) (Eventually.of_forall fun n ↦ (hpos_seq n).le)
      have hle : ηStar i ≤ Real.sqrt (2 * C / σ) :=
        le_of_tendsto (hη_lim i) (Eventually.of_forall hle_seq)
      refine ⟨fun _ ↦ hu0, fun _ ↦ Or.inl hu0, fun hnot ↦ ?_⟩
      by_contra hne
      have hpos : 0 < ηStar i := lt_of_le_of_ne hnonneg fun h ↦ hne (hu0.trans h)
      exact hnot ⟨hpos, hle⟩
    · have hui : sStar.2.2.1 i = ηStar i := (hu_eq i).2 hi
      have hnot_seq : ∀ n, ¬ (0 < η n i ∧ η n i ≤ Real.sqrt (2 * C / σ)) := fun n ↦
        fun h ↦ hi ((hΓ_eq n) ▸ mem_admmActiveSet_iff.mpr h)
      have hnot_lt : ¬ (0 < ηStar i ∧ ηStar i < Real.sqrt (2 * C / σ)) := by
        rintro ⟨hpos, hlt⟩
        have hev1 : ∀ᶠ n in atTop, 0 < η n i :=
          (hη_lim i).eventually (isOpen_Ioi.mem_nhds hpos)
        have hev2 : ∀ᶠ n in atTop, η n i < Real.sqrt (2 * C / σ) :=
          (hη_lim i).eventually (isOpen_Iio.mem_nhds hlt)
        obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
        exact hnot_seq n ⟨hn1, hn2.le⟩
      exact ⟨fun h ↦ absurd h hnot_lt, fun _ ↦ Or.inr hui, fun _ ↦ hui⟩
  have hb_eq : ⟪WithLp.toLp 2 y, sStar.2.2.2⟫_ℝ = 0 := by
    have hseq : (fun n ↦ (s (φ (ψ n) + 1)).2.1) =
        fun n ↦ admmUpdateB y σ (s (φ (ψ n) + 1)).2.2.1 K (s (φ (ψ n) + 1)).1 (lamB (ψ n)) :=
      funext fun n ↦ hb_step (ψ n)
    have hlim_rhs : Tendsto
        (fun n ↦ admmUpdateB y σ (s (φ (ψ n) + 1)).2.2.1 K (s (φ (ψ n) + 1)).1 (lamB (ψ n)))
        atTop (𝓝 (admmUpdateB y σ sStar.2.2.1 K sStar.1 sStar.2.2.2)) := by
      simp only [admmUpdateB_apply]
      refine tendsto_const_nhds.mul (hsum_lim fun i ↦ ?_)
      exact tendsto_const_nhds.mul ((((tendsto_const_nhds.sub (hu1_i i)).sub
        (tendsto_const_nhds.mul (hKc1_i i))).sub ((hlamB_i i).div_const σ)))
    rw [hseq] at hb1
    have hbe := tendsto_nhds_unique hb1 hlim_rhs
    rw [admmUpdateB_apply] at hbe
    have hrew : (∑ i : Fin m,
        y i * (1 - sStar.2.2.1 i - y i * (K *ᵥ sStar.1.ofLp) i - sStar.2.2.2 i / σ)) =
        (m : ℝ) * sStar.2.1 - (∑ i : Fin m, y i * sStar.2.2.2 i) / σ := by
      have hterm : ∀ i : Fin m,
          y i * (1 - sStar.2.2.1 i - y i * (K *ᵥ sStar.1.ofLp) i - sStar.2.2.2 i / σ) =
          sStar.2.1 - (y i * sStar.2.2.2 i) / σ := by
        intro i
        have hfi : 1 - sStar.2.2.1 i - y i * (K *ᵥ sStar.1.ofLp) i = sStar.2.1 * y i := by
          linarith [L0KsvmSplitFeasible_iff.mp hfeas i]
        rw [hfi]
        have h1 : y i * (sStar.2.1 * y i - sStar.2.2.2 i / σ) =
            sStar.2.1 * (y i) ^ 2 - (y i * sStar.2.2.2 i) / σ := by ring
        rw [h1, hy i, mul_one]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul]
    rw [hrew] at hbe
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hsum0 : (∑ i : Fin m, y i * sStar.2.2.2 i) = 0 := by
      rw [one_div, inv_mul_eq_div, eq_div_iff hm_pos.ne'] at hbe
      have hdiv0 : (∑ i : Fin m, y i * sStar.2.2.2 i) / σ = 0 := by linarith
      exact (div_eq_zero_iff.mp hdiv0).resolve_right hσ.ne'
    simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm] using hsum0
  have hc_eq : K *ᵥ sStar.1.ofLp + K *ᵥ (fun i ↦ y i * sStar.2.2.2 i) = 0 := by
    have hlim_lhs : ∀ i : Fin m,
        Tendsto (fun n ↦ ((K + σ • (K * K)) *ᵥ (s (φ (ψ n) + 1)).1.ofLp) i) atTop
          (𝓝 (((K + σ • (K * K)) *ᵥ sStar.1.ofLp) i)) := by
      intro i
      simp only [Matrix.mulVec, dotProduct]
      exact hsum_lim fun j ↦ tendsto_const_nhds.mul (hc1_i j)
    have hlim_rhs : ∀ i : Fin m,
        Tendsto (fun n ↦ (σ • (K *ᵥ fun j ↦ y j *
          admmXi y σ (s (φ (ψ n) + 1)).2.2.1 (s (φ (ψ n))).2.1 (s (φ (ψ n))).2.2.2 j)) i) atTop
          (𝓝 ((σ • (K *ᵥ fun j ↦ y j * admmXi y σ sStar.2.2.1 sStar.2.1 sStar.2.2.2 j)) i)) := by
      intro i
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
      refine tendsto_const_nhds.mul (hsum_lim fun j ↦ ?_)
      refine tendsto_const_nhds.mul (tendsto_const_nhds.mul ?_)
      simp only [admmXi_apply]
      exact (((tendsto_const_nhds.sub (hu1_i j)).sub (hb0.mul tendsto_const_nhds)).sub
        ((hlam0_i j).div_const σ))
    have hceq_star : (K + σ • (K * K)) *ᵥ sStar.1.ofLp =
        σ • (K *ᵥ fun j ↦ y j * admmXi y σ sStar.2.2.1 sStar.2.1 sStar.2.2.2 j) := by
      ext i
      have hseq_i :
          (fun n ↦ ((K + σ • (K * K)) *ᵥ (s (φ (ψ n) + 1)).1.ofLp) i) =
          fun n ↦ (σ • (K *ᵥ fun j ↦ y j *
            admmXi y σ (s (φ (ψ n) + 1)).2.2.1 (s (φ (ψ n))).2.1 (s (φ (ψ n))).2.2.2 j)) i :=
        funext fun n ↦ congrFun (hc_step (ψ n)) i
      have h1 := hlim_lhs i
      rw [hseq_i] at h1
      exact tendsto_nhds_unique h1 (hlim_rhs i)
    have hxi_eq : (fun j ↦ y j * admmXi y σ sStar.2.2.1 sStar.2.1 sStar.2.2.2 j) =
        fun j ↦ (K *ᵥ sStar.1.ofLp) j - y j * sStar.2.2.2 j / σ := by
      ext j
      rw [admmXi_apply]
      have hfj : 1 - sStar.2.2.1 j - sStar.2.1 * y j = y j * (K *ᵥ sStar.1.ofLp) j := by
        linarith [L0KsvmSplitFeasible_iff.mp hfeas j]
      rw [hfj]
      have h1 : y j * (y j * (K *ᵥ sStar.1.ofLp) j - sStar.2.2.2 j / σ) =
          (y j) ^ 2 * (K *ᵥ sStar.1.ofLp) j - y j * sStar.2.2.2 j / σ := by ring
      rw [h1, hy j, one_mul]
    rw [hxi_eq] at hceq_star
    ext i
    have hi := congrFun hceq_star i
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] at hi
    have hmul_sub : (K *ᵥ fun j ↦ (K *ᵥ sStar.1.ofLp) j - y j * sStar.2.2.2 j / σ) i =
        (K *ᵥ (K *ᵥ sStar.1.ofLp)) i - (1 / σ) * (K *ᵥ fun j ↦ y j * sStar.2.2.2 j) i := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib, mul_sub]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [div_eq_mul_inv, one_div]
      ring
    rw [hmul_sub] at hi
    have hcancel : σ * ((K *ᵥ (K *ᵥ sStar.1.ofLp)) i -
        (1 / σ) * (K *ᵥ fun j ↦ y j * sStar.2.2.2 j) i) =
        σ * (K *ᵥ (K *ᵥ sStar.1.ofLp)) i - (K *ᵥ fun j ↦ y j * sStar.2.2.2 j) i := by
      field_simp [hσ.ne']
    rw [hcancel] at hi
    simp only [Pi.add_apply, Pi.zero_apply]
    linarith
  have hset_prox : IsSetProximalStationaryPointWith K y C sStar.1 sStar.2.1 sStar.2.2.1 sStar.2.2.2
      (1 / σ) :=
    ⟨hγ_pos, hc_eq, hb_eq, hfeas, hprox_set⟩
  have hkkt : IsKKTPointWith K y C sStar.1 sStar.2.1 sStar.2.2.1 sStar.2.2.2 :=
    hset_prox.to_kkt hC
  have hprox : IsProximalStationaryPoint K y C sStar.1 sStar.2.1 sStar.2.2.1 :=
    (isProximalStationaryPoint_iff_isKKTPoint hC).mpr ⟨sStar.2.2.2, hkkt⟩
  have hloc : L0KsvmSplitFeasible K y sStar.1 sStar.2.1 sStar.2.2.1 ∧
      IsLocalMinOn
        (fun q : EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m) ↦
          l0KsvmSplitObj K C q.1 q.2.2)
        {q | L0KsvmSplitFeasible K y q.1 q.2.1 q.2.2}
        (sStar.1, sStar.2.1, sStar.2.2.1) :=
    (isProximalStationaryPoint_iff_isLocalMinOn hK y hC sStar.1 sStar.2.1 sStar.2.2.1).mp hprox
  refine ⟨hset_prox, hkkt, hprox, hloc, fun hno_tie ↦ ?_⟩
  refine ⟨hγ_pos, hc_eq, hb_eq, hfeas, ?_⟩
  have hcoords := (mem_l01ProxSet_iff_coords hγ_pos hC).mp hprox_set
  ext i
  change l01Prox (1 / σ) C (sStar.2.2.1 - (1 / σ) • sStar.2.2.2) i = sStar.2.2.1 i
  rw [l01Prox_apply]
  rcases hcoords i with ⟨h1', h2', h3'⟩
  split_ifs with hcond
  · rcases lt_or_eq_of_le hcond.2 with hlt | heq
    · exact (h1' ⟨hcond.1, hlt⟩).symm
    · rcases h2' heq with hu0 | hueq
      · exact hu0.symm
      · exfalso
        exact hno_tie i (hueq.trans (heq.trans (by rw [h2Cσ])))
  · exact (h3' hcond).symm

/-- Subsequential convergence of ADMM in algorithmic update order: along any convergent pair of
consecutive ADMM iterates `s (φ j) → sStar` and `s (φ j + 1) → sStar`, `sStar` is a set-valued
proximal stationary point at `γ = 1 / σ`, a KKT point, a proximal stationary point, and a local
minimizer (and satisfies single-valued proximal stationarity at `γ = 1 / σ` itself whenever
`∀ i, sStar.2.2.1 i ≠ Real.sqrt (2 * C / σ)`). -/
theorem tendsto_subseq_isProximalStationaryPoint_of_isAdmmTrajectory {m : ℕ} (hm : 0 < m)
    {K : Matrix (Fin m) (Fin m) ℝ} (hK : K.PosSemidef)
    {y : Fin m → ℝ} (hy : ∀ i : Fin m, (y i) ^ 2 = 1)
    {C σ ι : ℝ} (hC : 0 < C) (hσ : 0 < σ) (hι : 0 < ι)
    {s : ℕ → EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)}
    (htraj : IsAdmmTrajectory K y C σ ι s)
    {φ : ℕ → ℕ}
    {sStar : EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)}
    (hlim0 : Tendsto (fun j ↦ s (φ j)) atTop (𝓝 sStar))
    (hlim1 : Tendsto (fun j ↦ s (φ j + 1)) atTop (𝓝 sStar)) :
    IsSetProximalStationaryPointWith K y C sStar.1 sStar.2.1 sStar.2.2.1 sStar.2.2.2 (1 / σ) ∧
      IsKKTPointWith K y C sStar.1 sStar.2.1 sStar.2.2.1 sStar.2.2.2 ∧
      IsProximalStationaryPoint K y C sStar.1 sStar.2.1 sStar.2.2.1 ∧
      (L0KsvmSplitFeasible K y sStar.1 sStar.2.1 sStar.2.2.1 ∧
        IsLocalMinOn
          (fun q : EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m) ↦
            l0KsvmSplitObj K C q.1 q.2.2)
          {q | L0KsvmSplitFeasible K y q.1 q.2.1 q.2.2}
          (sStar.1, sStar.2.1, sStar.2.2.1)) ∧
      ((∀ i : Fin m, sStar.2.2.1 i ≠ Real.sqrt (2 * C / σ)) →
        IsProximalStationaryPointWith K y C sStar.1 sStar.2.1 sStar.2.2.1 sStar.2.2.2 (1 / σ)) :=
  tendsto_subseq_admm_core hm hK hy hC hσ hι hlim0 hlim1
    (fun j ↦ (s (φ j)).2.2.2)
    (((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto sStar).comp hlim0)
    (fun j ↦ (htraj (φ j)).1)
    (fun j ↦ (htraj (φ j)).2.1)
    (fun j ↦ (htraj (φ j)).2.2.1)
    (fun j ↦ (htraj (φ j)).2.2.2)

/-- Subsequential convergence of ADMM for trajectories satisfying `IsAdmmTrajectoryEq` (using the
updated multiplier in the `b`-update). -/
theorem tendsto_subseq_isProximalStationaryPoint_of_isAdmmTrajectoryEq {m : ℕ} (hm : 0 < m)
    {K : Matrix (Fin m) (Fin m) ℝ} (hK : K.PosSemidef)
    {y : Fin m → ℝ} (hy : ∀ i : Fin m, (y i) ^ 2 = 1)
    {C σ ι : ℝ} (hC : 0 < C) (hσ : 0 < σ) (hι : 0 < ι)
    {s : ℕ → EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)}
    (htraj : IsAdmmTrajectoryEq K y C σ ι s)
    {φ : ℕ → ℕ}
    {sStar : EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)}
    (hlim0 : Tendsto (fun j ↦ s (φ j)) atTop (𝓝 sStar))
    (hlim1 : Tendsto (fun j ↦ s (φ j + 1)) atTop (𝓝 sStar)) :
    IsSetProximalStationaryPointWith K y C sStar.1 sStar.2.1 sStar.2.2.1 sStar.2.2.2 (1 / σ) ∧
      IsKKTPointWith K y C sStar.1 sStar.2.1 sStar.2.2.1 sStar.2.2.2 ∧
      IsProximalStationaryPoint K y C sStar.1 sStar.2.1 sStar.2.2.1 ∧
      (L0KsvmSplitFeasible K y sStar.1 sStar.2.1 sStar.2.2.1 ∧
        IsLocalMinOn
          (fun q : EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m) ↦
            l0KsvmSplitObj K C q.1 q.2.2)
          {q | L0KsvmSplitFeasible K y q.1 q.2.1 q.2.2}
          (sStar.1, sStar.2.1, sStar.2.2.1)) ∧
      ((∀ i : Fin m, sStar.2.2.1 i ≠ Real.sqrt (2 * C / σ)) →
        IsProximalStationaryPointWith K y C sStar.1 sStar.2.1 sStar.2.2.1 sStar.2.2.2 (1 / σ)) :=
  tendsto_subseq_admm_core hm hK hy hC hσ hι hlim0 hlim1
    (fun j ↦ (s (φ j + 1)).2.2.2)
    (((continuous_snd.comp (continuous_snd.comp continuous_snd)).tendsto sStar).comp hlim1)
    (fun j ↦ (htraj (φ j)).1)
    (fun j ↦ (htraj (φ j)).2.1)
    (fun j ↦ (htraj (φ j)).2.2.1)
    (fun j ↦ (htraj (φ j)).2.2.2)

/-- Full-sequence convergence corollary for `IsAdmmTrajectory`. -/
theorem tendsto_isProximalStationaryPoint_of_isAdmmTrajectory {m : ℕ} (hm : 0 < m)
    {K : Matrix (Fin m) (Fin m) ℝ} (hK : K.PosSemidef)
    {y : Fin m → ℝ} (hy : ∀ i : Fin m, (y i) ^ 2 = 1)
    {C σ ι : ℝ} (hC : 0 < C) (hσ : 0 < σ) (hι : 0 < ι)
    {s : ℕ → EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)}
    (htraj : IsAdmmTrajectory K y C σ ι s)
    {sStar : EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)}
    (hlim : Tendsto s atTop (𝓝 sStar)) :
    IsSetProximalStationaryPointWith K y C sStar.1 sStar.2.1 sStar.2.2.1 sStar.2.2.2 (1 / σ) ∧
      IsKKTPointWith K y C sStar.1 sStar.2.1 sStar.2.2.1 sStar.2.2.2 ∧
      IsProximalStationaryPoint K y C sStar.1 sStar.2.1 sStar.2.2.1 ∧
      (L0KsvmSplitFeasible K y sStar.1 sStar.2.1 sStar.2.2.1 ∧
        IsLocalMinOn
          (fun q : EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m) ↦
            l0KsvmSplitObj K C q.1 q.2.2)
          {q | L0KsvmSplitFeasible K y q.1 q.2.1 q.2.2}
          (sStar.1, sStar.2.1, sStar.2.2.1)) ∧
      ((∀ i : Fin m, sStar.2.2.1 i ≠ Real.sqrt (2 * C / σ)) →
        IsProximalStationaryPointWith K y C sStar.1 sStar.2.1 sStar.2.2.1 sStar.2.2.2 (1 / σ)) :=
  tendsto_subseq_isProximalStationaryPoint_of_isAdmmTrajectory hm hK hy hC hσ hι htraj
    hlim (hlim.comp (tendsto_add_atTop_nat 1))

/-- Full-sequence convergence corollary for `IsAdmmTrajectoryEq`. -/
theorem tendsto_isProximalStationaryPoint_of_isAdmmTrajectoryEq {m : ℕ} (hm : 0 < m)
    {K : Matrix (Fin m) (Fin m) ℝ} (hK : K.PosSemidef)
    {y : Fin m → ℝ} (hy : ∀ i : Fin m, (y i) ^ 2 = 1)
    {C σ ι : ℝ} (hC : 0 < C) (hσ : 0 < σ) (hι : 0 < ι)
    {s : ℕ → EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)}
    (htraj : IsAdmmTrajectoryEq K y C σ ι s)
    {sStar : EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)}
    (hlim : Tendsto s atTop (𝓝 sStar)) :
    IsSetProximalStationaryPointWith K y C sStar.1 sStar.2.1 sStar.2.2.1 sStar.2.2.2 (1 / σ) ∧
      IsKKTPointWith K y C sStar.1 sStar.2.1 sStar.2.2.1 sStar.2.2.2 ∧
      IsProximalStationaryPoint K y C sStar.1 sStar.2.1 sStar.2.2.1 ∧
      (L0KsvmSplitFeasible K y sStar.1 sStar.2.1 sStar.2.2.1 ∧
        IsLocalMinOn
          (fun q : EuclideanSpace ℝ (Fin m) × ℝ × EuclideanSpace ℝ (Fin m) ↦
            l0KsvmSplitObj K C q.1 q.2.2)
          {q | L0KsvmSplitFeasible K y q.1 q.2.1 q.2.2}
          (sStar.1, sStar.2.1, sStar.2.2.1)) ∧
      ((∀ i : Fin m, sStar.2.2.1 i ≠ Real.sqrt (2 * C / σ)) →
        IsProximalStationaryPointWith K y C sStar.1 sStar.2.1 sStar.2.2.1 sStar.2.2.2 (1 / σ)) :=
  tendsto_subseq_isProximalStationaryPoint_of_isAdmmTrajectoryEq hm hK hy hC hσ hι htraj
    hlim (hlim.comp (tendsto_add_atTop_nat 1))

end ConvergenceAnalysis

/-! ### Benchmark witnesses and tie-boundary sharpness -/

section Witnesses

/-- Counterexample showing that subsequential convergence `s (φ j) → sStar` along a single
subsequence without consecutive-iterate alignment `s (φ j + 1) → sStar` does not guarantee
feasibility or stationarity: an alternating 2-cycle ADMM trajectory on `Fin 2` with `K = 1`
(`K.PosDef`) and `y = ![1, -1]` converges along `φ j = 2 * j` to an infeasible point `s₀`
that is neither KKT, proximal stationary, nor set-valued proximal stationary. -/
theorem exists_admm_subseq_limit_not_kkt :
    ∃ (K : Matrix (Fin 2) (Fin 2) ℝ) (y : Fin 2 → ℝ) (C σ ι : ℝ)
      (s : ℕ → EuclideanSpace ℝ (Fin 2) × ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
      (sStar : EuclideanSpace ℝ (Fin 2) × ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
      (φ : ℕ → ℕ),
      K.PosDef ∧ (∀ i : Fin 2, (y i) ^ 2 = 1) ∧ 0 < C ∧ 0 < σ ∧ 0 < ι ∧
      IsAdmmTrajectory K y C σ ι s ∧ IsAdmmTrajectoryEq K y C σ ι s ∧
      StrictMono φ ∧ Tendsto (fun j ↦ s (φ j)) atTop (𝓝 sStar) ∧
      ¬ L0KsvmSplitFeasible K y sStar.1 sStar.2.1 sStar.2.2.1 ∧
      ¬ IsKKTPoint K y C sStar.1 sStar.2.1 sStar.2.2.1 ∧
      ¬ IsProximalStationaryPoint K y C sStar.1 sStar.2.1 sStar.2.2.1 ∧
      ∀ γ, ¬ IsSetProximalStationaryPointWith K y C
        sStar.1 sStar.2.1 sStar.2.2.1 sStar.2.2.2 γ := by
  let K : Matrix (Fin 2) (Fin 2) ℝ := 1
  let y : Fin 2 → ℝ := ![1, -1]
  let s₀ : EuclideanSpace ℝ (Fin 2) × ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
    (WithLp.toLp 2 ![5 / 4, -5 / 4], 0, 0, WithLp.toLp 2 ![-1 / 2, -1 / 2])
  let s₁ : EuclideanSpace ℝ (Fin 2) × ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
    (WithLp.toLp 2 ![3 / 4, -3 / 4], 0, 0, WithLp.toLp 2 ![-3 / 2, -3 / 2])
  let s : ℕ → EuclideanSpace ℝ (Fin 2) × ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ if Even k then s₀ else s₁
  let φ : ℕ → ℕ := fun j ↦ 2 * j
  have hs01 : IsAdmmStep K y 2 1 4 s₀ s₁ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i
      rw [admmUpdateU_apply, l01Prox_apply]
      fin_cases i <;> simp [s₀, s₁, K, y, admmEta_apply] <;> norm_num
    · rw [isAdmmCEq_iff, one_smul]
      ext i
      fin_cases i <;> simp [s₀, s₁, K, y, admmXi_apply, Matrix.add_mulVec, Matrix.one_mulVec] <;>
        norm_num
    · simp only [s₀, s₁, admmUpdateB_apply, K, y, Matrix.one_mulVec, Fin.sum_univ_two]
      norm_num
    · ext i
      fin_cases i <;>
        simp [s₀, s₁, K, y, admmUpdateLam_apply, mem_admmActiveSet_iff, admmEta_apply] <;>
        norm_num
  have hs10 : IsAdmmStep K y 2 1 4 s₁ s₀ := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i
      rw [admmUpdateU_apply, l01Prox_apply]
      fin_cases i <;> simp [s₀, s₁, K, y, admmEta_apply] <;> norm_num
    · rw [isAdmmCEq_iff, one_smul]
      ext i
      fin_cases i <;> simp [s₀, s₁, K, y, admmXi_apply, Matrix.add_mulVec, Matrix.one_mulVec] <;>
        norm_num
    · simp only [s₀, s₁, admmUpdateB_apply, K, y, Matrix.one_mulVec, Fin.sum_univ_two]
      norm_num
    · ext i
      fin_cases i <;>
        simp [s₀, s₁, K, y, admmUpdateLam_apply, mem_admmActiveSet_iff, admmEta_apply] <;>
        norm_num
  have hs01_eq : IsAdmmStepEq K y 2 1 4 s₀ s₁ := by
    refine ⟨hs01.1, hs01.2.1, ?_, hs01.2.2.2⟩
    simp only [s₁, admmUpdateB_apply, K, y, Matrix.one_mulVec, Fin.sum_univ_two]
    norm_num
  have hs10_eq : IsAdmmStepEq K y 2 1 4 s₁ s₀ := by
    refine ⟨hs10.1, hs10.2.1, ?_, hs10.2.2.2⟩
    simp only [s₀, admmUpdateB_apply, K, y, Matrix.one_mulVec, Fin.sum_univ_two]
    norm_num
  have htraj : IsAdmmTrajectory K y 2 1 4 s := fun k ↦ by
    by_cases hk : Even k
    · have hk1 : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
      simpa [s, hk, hk1] using hs01
    · have hk1 : Even (k + 1) := by simpa [Nat.even_add_one] using hk
      simpa [s, hk, hk1] using hs10
  have htrajEq : IsAdmmTrajectoryEq K y 2 1 4 s := fun k ↦ by
    by_cases hk : Even k
    · have hk1 : ¬ Even (k + 1) := by simpa [Nat.even_add_one] using hk
      simpa [s, hk, hk1] using hs01_eq
    · have hk1 : Even (k + 1) := by simpa [Nat.even_add_one] using hk
      simpa [s, hk, hk1] using hs10_eq
  have hnfeas : ¬ L0KsvmSplitFeasible K y s₀.1 s₀.2.1 s₀.2.2.1 := by
    intro hfeas
    have h0 := L0KsvmSplitFeasible_iff.mp hfeas 0
    simp only [s₀, K, y, Matrix.one_mulVec, PiLp.zero_apply, Matrix.cons_val_zero, zero_add,
      one_mul, zero_mul, add_zero] at h0
    norm_num at h0
  refine ⟨K, y, 2, 1, 4, s, s₀, φ, Matrix.PosDef.one,
    fun i ↦ by fin_cases i <;> norm_num [y],
    by norm_num, zero_lt_one, by norm_num, htraj, htrajEq,
    fun _ _ h ↦ by dsimp [φ]; omega, ?_, hnfeas, fun ⟨_, hkkt⟩ ↦ hnfeas hkkt.2.2.1,
    fun ⟨_, _, hstat⟩ ↦ hnfeas hstat.2.2.2.1, fun _ hset ↦ hnfeas hset.2.2.2.1⟩
  have hsub : (fun j ↦ s (φ j)) = fun _ ↦ s₀ := funext fun j ↦ by simp [s, φ]
  rw [hsub]
  exact tendsto_const_nhds

/-- Tie-boundary sharpness counterexample for ADMM convergence: an explicit strictly positive
definite kernel `K = 1` on `Fin 3` (`K.PosDef`) with binary labels `(∀ i, (y i) ^ 2 = 1)` and
a non-constant geometric infinite ADMM trajectory `s` satisfying both `IsAdmmTrajectory` and
`IsAdmmTrajectoryEq` that converges to `sStar` with `sStar.2.2.1 i = Real.sqrt (2 * C / σ) = 1`.
At `sStar`, set-valued proximal stationarity at `γ = 1 / σ`, KKT stationarity, and
`IsProximalStationaryPoint` (for `γ < 1 / σ`) all hold, whereas single-valued
`IsProximalStationaryPointWith` fails at `γ = 1 / σ` because `l01Prox` breaks ties at
`Real.sqrt (2 * C / σ)` to `0`. -/
theorem exists_admm_trajectory_limit_boundary_tie :
    ∃ (K : Matrix (Fin 3) (Fin 3) ℝ) (y : Fin 3 → ℝ) (C σ ι : ℝ)
      (s : ℕ → EuclideanSpace ℝ (Fin 3) × ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
      (sStar : EuclideanSpace ℝ (Fin 3) × ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)),
      K.PosDef ∧ (∀ i : Fin 3, (y i) ^ 2 = 1) ∧ 0 < C ∧ 0 < σ ∧ 0 < ι ∧
      IsAdmmTrajectory K y C σ ι s ∧ IsAdmmTrajectoryEq K y C σ ι s ∧
      Tendsto s atTop (𝓝 sStar) ∧
      IsSetProximalStationaryPointWith K y C sStar.1 sStar.2.1 sStar.2.2.1 sStar.2.2.2 (1 / σ) ∧
      IsKKTPointWith K y C sStar.1 sStar.2.1 sStar.2.2.1 sStar.2.2.2 ∧
      IsProximalStationaryPoint K y C sStar.1 sStar.2.1 sStar.2.2.1 ∧
      ¬ IsProximalStationaryPointWith K y C
        sStar.1 sStar.2.1 sStar.2.2.1 sStar.2.2.2 (1 / σ) := by
  let K : Matrix (Fin 3) (Fin 3) ℝ := 1
  let y : Fin 3 → ℝ := ![1, 1, -1]
  let C : ℝ := 1 / 2
  let σ : ℝ := 1
  let ι : ℝ := 1
  let t : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
  let s : ℕ → EuclideanSpace ℝ (Fin 3) × ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
    fun k ↦
      (WithLp.toLp 2 ![-2 * t k, -2 * t k, 10 * t k],
        -2 * t k,
        WithLp.toLp 2 ![1 + 8 * t k, 1 + 8 * t k, 1 + 16 * t k],
        0)
  let sStar : EuclideanSpace ℝ (Fin 3) × ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
    (0, 0, WithLp.toLp 2 ![1, 1, 1], 0)
  have ht_pos : ∀ k : ℕ, 0 < t k := fun k ↦ by positivity
  have ht_succ : ∀ k : ℕ, t (k + 1) = (1 / 2 : ℝ) * t k := fun k ↦ by simp [t, pow_succ]
  have hsqrt2 : Real.sqrt (2 * C / σ) = 1 := by norm_num [σ, C]
  have hη_nmem : ∀ k : ℕ, ∀ i : Fin 3,
      i ∉ admmActiveSet C σ (admmEta K y σ (s k).1 (s k).2.1 (s k).2.2.2) := by
    intro k i
    rw [mem_admmActiveSet_iff, hsqrt2, not_and_or, not_le]
    refine Or.inr ?_
    have hk := ht_pos k
    fin_cases i <;> simp [s, K, y, σ, admmEta_apply] <;> linarith
  have hu_step : ∀ k : ℕ,
      (s (k + 1)).2.2.1 = admmUpdateU C σ (admmEta K y σ (s k).1 (s k).2.1 (s k).2.2.2) := by
    intro k
    ext i
    rw [(admmUpdateU_eq_piecewise C σ _ i).2 (hη_nmem k i), admmEta_apply]
    dsimp [s, K, y, σ]
    rw [Matrix.one_mulVec, ht_succ k]
    fin_cases i <;> simp <;> ring
  have hc_step : ∀ k : ℕ,
      IsAdmmCEq K y σ (s (k + 1)).2.2.1 (s k).2.1 (s k).2.2.2 (s (k + 1)).1 := by
    intro k
    rw [isAdmmCEq_iff, one_smul]
    ext i
    dsimp [s, K, y, σ]
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, one_mul, Pi.add_apply, div_one]
    rw [ht_succ k]
    fin_cases i <;> simp <;> ring
  have hb_step0 : ∀ k : ℕ,
      (s (k + 1)).2.1 = admmUpdateB y σ (s (k + 1)).2.2.1 K (s (k + 1)).1 0 := by
    intro k
    rw [admmUpdateB_apply]
    dsimp [s, K, y, σ]
    rw [Matrix.one_mulVec, Fin.sum_univ_three, ht_succ k]
    simp; ring
  have hlam_step : ∀ k : ℕ,
      (s (k + 1)).2.2.2 =
        admmUpdateLam K y C σ ι (s k) (s (k + 1)).2.2.1 (s (k + 1)).1 (s (k + 1)).2.1 := by
    intro k
    ext i
    rw [admmUpdateLam_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (hη_nmem k i)]
    rfl
  have htraj : IsAdmmTrajectory K y C σ ι s := fun k ↦
    ⟨hu_step k, hc_step k, hb_step0 k, hlam_step k⟩
  have htrajEq : IsAdmmTrajectoryEq K y C σ ι s := fun k ↦
    ⟨hu_step k, hc_step k, hb_step0 k, hlam_step k⟩
  have hlim : Tendsto s atTop (𝓝 sStar) := by
    have ht_lim : Tendsto t atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hc_lim : Tendsto (fun k ↦ (s k).1) atTop (𝓝 sStar.1) := by
      have heq : (fun k ↦ (s k).1) =
          (EuclideanSpace.equiv (Fin 3) ℝ).symm ∘
            (fun k ↦ ![-2 * t k, -2 * t k, 10 * t k]) := rfl
      have hstar : sStar.1 = (EuclideanSpace.equiv (Fin 3) ℝ).symm (fun _ ↦ 0) := by
        ext i; simp [sStar]
      rw [heq, hstar]
      refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.tendsto _ |>.comp ?_
      rw [tendsto_pi_nhds]
      intro i
      fin_cases i
      · simpa [neg_mul] using (tendsto_const_nhds (x := (-2 : ℝ))).mul ht_lim
      · simpa [neg_mul] using (tendsto_const_nhds (x := (-2 : ℝ))).mul ht_lim
      · simpa using (tendsto_const_nhds (x := (10 : ℝ))).mul ht_lim
    have hb_lim : Tendsto (fun k ↦ (s k).2.1) atTop (𝓝 sStar.2.1) := by
      simpa [s, sStar, neg_mul] using (tendsto_const_nhds (x := (-2 : ℝ))).mul ht_lim
    have hu_lim : Tendsto (fun k ↦ (s k).2.2.1) atTop (𝓝 sStar.2.2.1) := by
      have heq : (fun k ↦ (s k).2.2.1) =
          (EuclideanSpace.equiv (Fin 3) ℝ).symm ∘
            (fun k ↦ ![1 + 8 * t k, 1 + 8 * t k, 1 + 16 * t k]) := rfl
      have hstar : sStar.2.2.1 = (EuclideanSpace.equiv (Fin 3) ℝ).symm ![1, 1, 1] := rfl
      rw [heq, hstar]
      refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.tendsto _ |>.comp ?_
      rw [tendsto_pi_nhds]
      intro i
      fin_cases i <;> simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul ht_lim)
    have hlam_lim : Tendsto (fun k ↦ (s k).2.2.2) atTop (𝓝 sStar.2.2.2) := tendsto_const_nhds
    exact hc_lim.prodMk_nhds (hb_lim.prodMk_nhds (hu_lim.prodMk_nhds hlam_lim))
  have hK_eq : K = featureGramMatrix (fun i : Fin 3 ↦ EuclideanSpace.single i (1 : ℝ)) id := by
    ext i j
    rw [featureGramMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [K, PiLp.inner_apply]
  have hK_psd : K.PosSemidef := hK_eq ▸ posSemidef_featureGramMatrix _ id
  have hy_sq : ∀ i : Fin 3, (y i) ^ 2 = 1 := fun i ↦ by fin_cases i <;> norm_num [y]
  have hconv := tendsto_isProximalStationaryPoint_of_isAdmmTrajectory (by decide : 0 < 3)
    hK_psd hy_sq (by norm_num : 0 < C) zero_lt_one zero_lt_one htraj hlim
  refine ⟨K, y, C, σ, ι, s, sStar, Matrix.PosDef.one, hy_sq, by norm_num, zero_lt_one, zero_lt_one,
    htraj, htrajEq, hlim, hconv.1, hconv.2.1, hconv.2.2.1, ?_⟩
  rintro ⟨_, _, _, _, hprox⟩
  have hi := congrArg (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0) hprox
  simp [sStar, σ, C, l01Prox_apply] at hi

/-- Non-vacuity benchmark on `EuclideanSpace ℝ (Fin 2)` verifying a stationary ADMM trajectory
and all conclusions of `tendsto_isProximalStationaryPoint_of_isAdmmTrajectory` at a non-zero
solution. -/
theorem admm_convergence_witness_finTwo :
    let K : Matrix (Fin 2) (Fin 2) ℝ := 1
    let y : Fin 2 → ℝ := ![1, -1]
    let sStar :
        EuclideanSpace ℝ (Fin 2) × ℝ × EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
      (WithLp.toLp 2 ![1, -1], 0, 0, WithLp.toLp 2 ![-1, -1])
    IsAdmmTrajectory K y 1 1 1 (fun _ ↦ sStar) ∧
      IsSetProximalStationaryPointWith K y 1 sStar.1 sStar.2.1 sStar.2.2.1 sStar.2.2.2 1 ∧
      IsKKTPointWith K y 1 sStar.1 sStar.2.1 sStar.2.2.1 sStar.2.2.2 ∧
      IsProximalStationaryPoint K y 1 sStar.1 sStar.2.1 sStar.2.2.1 := by
  intro K y sStar
  have htraj : IsAdmmTrajectory K y 1 1 1 (fun _ ↦ sStar) := by
    intro _
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [sStar, admmEta_apply, K, y, l01Prox_apply]
    · rw [isAdmmCEq_iff, one_smul]
      ext i
      fin_cases i <;>
        simp [sStar, K, y, admmXi_apply, Matrix.add_mulVec, Matrix.one_mulVec]
    · simp [sStar, admmUpdateB_apply, y, K]
    · ext i
      fin_cases i <;>
        simp [sStar, admmUpdateLam_apply, mem_admmActiveSet_iff, admmEta_apply, K, y]
  have hK_eq : K = featureGramMatrix (fun i : Fin 2 ↦ EuclideanSpace.single i (1 : ℝ)) id := by
    ext i j
    rw [featureGramMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [K, PiLp.inner_apply]
  have hK_psd : K.PosSemidef := hK_eq ▸ posSemidef_featureGramMatrix _ id
  have hy : ∀ i : Fin 2, (y i) ^ 2 = 1 := fun i ↦ by fin_cases i <;> norm_num [y]
  have hconv := tendsto_isProximalStationaryPoint_of_isAdmmTrajectory (by decide : 0 < 2)
    hK_psd hy zero_lt_one zero_lt_one zero_lt_one htraj tendsto_const_nhds
  exact ⟨htraj, by simpa using hconv.1, hconv.2.1, hconv.2.2.1⟩

end Witnesses

end Papers.arxiv_2306_13991
