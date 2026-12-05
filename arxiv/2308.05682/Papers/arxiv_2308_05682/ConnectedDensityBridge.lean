module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan V. Fyodorov, "On the density of complex
   eigenvalues of Wigner reaction matrix in a disordered or chaotic system with absorption",
   arXiv:2308.05682 (v1), https://arxiv.org/abs/2308.05682. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_05682.Defs
public import Papers.arxiv_2308_05682.ConnectedSlit
import Papers.arxiv_2308_05682.ConnectedCartanIBP
import Papers.arxiv_2308_05682.ConnectedSlitCartan
import Papers.arxiv_2308_05682.ConnectedSlitDerivative
import Papers.arxiv_2308_05682.ConnectedSlitHigherDeriv
import Papers.arxiv_2308_05682.SigmaModel
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Prod

/-!
# End-to-End Section 2.2 Connected Eigenvalue Density Bridge

Complete Section 2.2 analytic continuation, Fourier inversion, $\lambda_1$-integration by parts,
Cartan Jacobian coordinate change, two-dimensional $(u, v)$-integration by parts, and
Leibniz–binomial collapse connecting `sigmaConnectedKernel` (`Eq. \ref{corrG}`) through
`phiKernel` (`line 270`, `Eq. \ref{slitphiB}`) and `cartanSlitSlice` (`Eq. \ref{denKcontA}`) to
`connectedDensityPreSum` (`Eq. \ref{denKcontB}`) and `connectedDensity` (`Eq. \ref{denKcontFINA}`).

## Main declarations

- `connectedDensity_slit_bridge`: end-to-end Section 2.2 bridge for any channel count $M \ge 1$,
  coupling $\gamma_0 > 0$, smooth order parameter function $\mathcal{F}(\lambda, x)$, and
  compactly supported test functions $\psi, \chi$ supported in $\mathbb{R} \times (0, \infty)$
  avoiding $(0, \gamma_0)$.

## Source correspondence

- `K-eigenvalues.tex` (`arXiv:2308.05682v1`):
  Section 2.2 (lines 244–348, Eqs. `\ref{corrSUSYcon}`, `\ref{corrG}`, `\ref{corrGperf1}`,
  `\ref{corrGperf2}`, `\ref{slitphiA}`, `\ref{slitphiB}`, `\ref{corrGperf22}`,
  `\ref{denKcontA}`, `\ref{denKcontB}`, and `\ref{denKcontFINA}`).

## Formalization notes

- Incorporates the restored factor $q$ in Eqs. `\ref{corrG}`–`\ref{corrGperf2}`, the $-i$
  prefactor in Eq. `\ref{slitphiB}`, and the $(2\pi)^{-1}$ Fourier normalization from line 177.
-/

namespace Papers.arxiv_2308_05682

public section

open scoped Interval

private lemma planarLaplacian_const_mul (c : ℝ) (f : ℝ → ℝ → ℝ) (u v : ℝ) :
    planarLaplacian (fun u' v' ↦ c * f u' v') u v = c * planarLaplacian f u v := by
  rw [planarLaplacian_def, planarLaplacian_def,
    show (fun u' ↦ deriv (fun u'' ↦ c * f u'' v) u') =
      fun u' ↦ c * deriv (fun u'' ↦ f u'' v) u' from
      funext fun _ ↦ deriv_const_mul_field c,
    show (fun v' ↦ deriv (fun v'' ↦ c * f u v'') v') =
      fun v' ↦ c * deriv (fun v'' ↦ f u v'') v' from
      funext fun _ ↦ deriv_const_mul_field c,
    deriv_const_mul_field c, deriv_const_mul_field c]
  ring

private lemma connectedDensity_slit_bridge_integral {M : ℕ} (hM : 1 ≤ M) {γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    {F : ℝ → ℝ → ℝ}
    (hF_cd : ∀ lam ∈ Set.Icc (-1 : ℝ) 1,
      ContDiffOn ℝ ((M + 1 : ℕ) : WithTop ℕ∞) (F lam) (Set.Ioi 1))
    (hF_joint : ∀ k ≤ M + 1,
      ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv k (F p.1) p.2)
        (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ioi 1))
    {ψ χ : ℝ → ℝ}
    (hψ_cont : ContDiff ℝ ((max 4 (M + 1) : ℕ) : WithTop ℕ∞) ψ)
    (hψ_supp : HasCompactSupport ψ)
    (hχ_cont : ContDiff ℝ ((max 2 (M + 1) : ℕ) : WithTop ℕ∞) χ)
    (hχ_supp : HasCompactSupport χ) (hχ_pos : tsupport χ ⊆ Set.Ioi 0)
    (havoid : ¬((0 : ℝ) ∈ tsupport ψ ∧ γ₀ ∈ tsupport χ))
    (phiJumpPair : ℝ → ℂ)
    (hphi_deriv : ∀ l ∈ Finset.Icc 1 M, ∀ lam1 ∈ Set.Ioi (1 : ℝ),
      iteratedDeriv (l - 1) phiJumpPair lam1 =
        ((1 / (4 * Real.pi) : ℝ) : ℂ) *
          ((iteratedDeriv (l - 1) (cartanSlitSlice γ₀ ψ χ) lam1 : ℝ) : ℂ)) :
    (∫ lam in (-1 : ℝ)..1, ∫ lam1 in Set.Ioi (1 : ℝ),
      ∑ l ∈ Finset.Icc 1 M,
        (((F lam lam1 / (lam1 - lam) ^ 2) *
          (Nat.choose M l : ℝ) * ((lam1 - lam) ^ l / (Nat.factorial (l - 1) : ℝ)) : ℝ) : ℂ) *
          iteratedDeriv (l - 1) phiJumpPair lam1) =
      ((∫ v in Set.Ioi (0 : ℝ), ∫ u : ℝ,
        connectedDensityPreSum M F γ₀ u v * (ψ u * χ v) : ℝ) : ℂ) ∧
    (∫ lam in (-1 : ℝ)..1, ∫ lam1 in Set.Ioi (1 : ℝ),
      ∑ l ∈ Finset.Icc 1 M,
        (((F lam lam1 / (lam1 - lam) ^ 2) *
          (Nat.choose M l : ℝ) * ((lam1 - lam) ^ l / (Nat.factorial (l - 1) : ℝ)) : ℝ) : ℂ) *
          iteratedDeriv (l - 1) phiJumpPair lam1) =
      ((∫ v in Set.Ioi (0 : ℝ), ∫ u : ℝ,
        connectedDensity M F γ₀ u v * (ψ u * χ v) : ℝ) : ℂ) := by
  classical
  let S : ℝ → ℝ := cartanSlitSlice γ₀ ψ χ
  obtain ⟨a, b, ha, hab, hbounds, hSa, hSb, hSout⟩ :=
    exists_Ioo_subset_Ioi_one_cartanSlitSlice hγ₀ hψ_supp hχ_supp hχ_pos havoid
  have hψM : ContDiff ℝ ((M + 1 : ℕ) : WithTop ℕ∞) ψ :=
    hψ_cont.of_le (by exact_mod_cast le_max_right 4 (M + 1))
  have hχM : ContDiff ℝ ((M + 1 : ℕ) : WithTop ℕ∞) χ :=
    hχ_cont.of_le (by exact_mod_cast le_max_right 2 (M + 1))
  have hS_cd : ContDiffOn ℝ ((M - 1 : ℕ) : WithTop ℕ∞) S (Set.Ioi 1) := by
    have h1 : ContDiff ℝ (((M - 1 + 2 : ℕ) : WithTop ℕ∞)) ψ := by
      simpa only [show M - 1 + 2 = M + 1 by omega] using hψM
    have h2 : ContDiff ℝ (((M - 1 + 2 : ℕ) : WithTop ℕ∞)) χ := by
      simpa only [show M - 1 + 2 = M + 1 by omega] using hχM
    exact_mod_cast contDiffOn_cartanSlitSlice (m := M - 1) hγ₀ h1 h2
  have hS_zero_out : ∀ lam1 ∈ Set.Ioi (1 : ℝ), lam1 ∉ Set.Ioc a b → S =ᶠ[nhds lam1] 0 := by
    intro lam1 hlam1 hnot
    by_cases heq : lam1 = a
    · exact heq ▸ hSa
    · have hnot_icc : lam1 ∉ Set.Icc a b := fun hicc ↦
        hnot ⟨lt_of_le_of_ne hicc.1 (Ne.symm heq), hicc.2⟩
      have hopen : IsOpen (Set.Ioi (1 : ℝ) \ Set.Icc a b) := isOpen_Ioi.sdiff isClosed_Icc
      exact Filter.eventually_of_mem (hopen.mem_nhds ⟨hlam1, hnot_icc⟩) fun t ht ↦ hSout t ht.1 ht.2
  let T : ℝ → ℝ → ℝ := fun lam t ↦ F lam t / (t - lam) ^ 2
  let G_M : ℝ → ℝ → ℝ := fun lam x ↦ ∑ l ∈ Finset.Icc 1 M,
    (Nat.choose M l : ℝ) * ((-1 : ℝ) ^ (l - 1) / (Nat.factorial (l - 1) : ℝ)) *
      iteratedDeriv (l - 1) (fun t ↦ (t - lam) ^ l * T lam t) x
  let G_M_closed : ℝ → ℝ → ℝ := fun lam x ↦
    ((-1 : ℝ) ^ (M - 1) / (Nat.factorial (M - 1) : ℝ)) * (x - lam) ^ M *
      iteratedDeriv (M - 1) (T lam) x
  have hGM_eq : ∀ lam ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ Set.Ioi (1 : ℝ),
      G_M lam x = G_M_closed lam x := by
    intro lam hlam x hx
    have hden : ∀ t ∈ Set.Ioi (1 : ℝ), (t - lam) ^ 2 ≠ 0 :=
      fun t ht ↦ pow_ne_zero 2 (by linarith [hlam.2, Set.mem_Ioi.mp ht])
    have hT_cd : ContDiffOn ℝ ((M + 1 : ℕ) : WithTop ℕ∞) (T lam) (Set.Ioi 1) :=
      (hF_cd lam hlam).div (by fun_prop) hden
    have hT_at : ContDiffAt ℝ ((M - 1 : ℕ) : WithTop ℕ∞) (T lam) x :=
      (hT_cd.of_le (by exact_mod_cast (by omega : M - 1 ≤ M + 1))).contDiffAt
        (isOpen_Ioi.mem_nhds hx)
    exact binomial_leibniz_collapse hM lam x hT_at
  have hTd := continuousOn_iteratedDeriv_div_sq hF_cd hF_joint
  have hlam1_step : ∀ lam ∈ Set.Icc (-1 : ℝ) 1,
      (∫ lam1 in Set.Ioi (1 : ℝ), ∑ l ∈ Finset.Icc 1 M,
        (((F lam lam1 / (lam1 - lam) ^ 2) *
          (Nat.choose M l : ℝ) * ((lam1 - lam) ^ l / (Nat.factorial (l - 1) : ℝ)) : ℝ) : ℂ) *
          iteratedDeriv (l - 1) phiJumpPair lam1) =
      (((1 / (4 * Real.pi)) * ∫ lam1 in a..b, G_M lam lam1 * S lam1 : ℝ) : ℂ) := by
    intro lam hlam
    let f : ℝ → ℂ := fun lam1 ↦ ∑ l ∈ Finset.Icc 1 M,
      (((F lam lam1 / (lam1 - lam) ^ 2) *
        (Nat.choose M l : ℝ) * ((lam1 - lam) ^ l / (Nat.factorial (l - 1) : ℝ)) : ℝ) : ℂ) *
        iteratedDeriv (l - 1) phiJumpPair lam1
    have hf_zero : ∀ lam1 ∈ Set.Ioi (1 : ℝ), lam1 ∉ Set.Ioc a b → f lam1 = 0 := by
      intro lam1 hlam1 hnot
      dsimp only [f]
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      rw [hphi_deriv l hl lam1 hlam1, (hS_zero_out lam1 hlam1 hnot).iteratedDeriv_eq]
      simp
    have hset_eq : (Set.Ioi (1 : ℝ)).indicator f = (Set.Ioc a b).indicator f := by
      ext lam1
      by_cases h1 : lam1 ∈ Set.Ioi (1 : ℝ)
      · by_cases h2 : lam1 ∈ Set.Ioc a b
        · simp [h1, h2]
        · simp [h1, h2, hf_zero lam1 h1 h2]
      · have hnot : lam1 ∉ Set.Ioc a b := fun h ↦ h1 (ha.trans h.1)
        simp [h1, hnot]
    have hIoi_to_Icc : (∫ lam1 in Set.Ioi (1 : ℝ), f lam1) = ∫ lam1 in a..b, f lam1 := by
      rw [← MeasureTheory.integral_indicator measurableSet_Ioi, hset_eq,
        MeasureTheory.integral_indicator measurableSet_Ioc,
        ← intervalIntegral.integral_of_le hab.le]
    have hsub_uIcc : Set.uIcc a b ⊆ Set.Ioi (1 : ℝ) := by
      rw [Set.uIcc_of_le hab.le]
      exact fun t ht ↦ lt_of_lt_of_le ha ht.1
    have hden : ∀ t ∈ Set.Ioi (1 : ℝ), (t - lam) ^ 2 ≠ 0 :=
      fun t ht ↦ pow_ne_zero 2 (by linarith [hlam.2, Set.mem_Ioi.mp ht])
    have hT_cd : ContDiffOn ℝ ((M + 1 : ℕ) : WithTop ℕ∞) (T lam) (Set.Ioi 1) :=
      (hF_cd lam hlam).div (by fun_prop) hden
    have hg_cd : ∀ l ∈ Finset.Icc 1 M,
        ContDiffOn ℝ ((l - 1 : ℕ) : WithTop ℕ∞) (fun t ↦ (t - lam) ^ l * T lam t) (Set.Ioi 1) := by
      intro l hl
      have hlM : l ≤ M := (Finset.mem_Icc.mp hl).2
      have hpow_cd : ContDiffOn ℝ ((M + 1 : ℕ) : WithTop ℕ∞) (fun t : ℝ ↦ (t - lam) ^ l)
          (Set.Ioi 1) := (by fun_prop : ContDiff ℝ ((M + 1 : ℕ) : WithTop ℕ∞) _).contDiffOn
      exact (hpow_cd.mul hT_cd).of_le (by exact_mod_cast (by omega : l - 1 ≤ M + 1))
    have hf_congr : Set.EqOn f (fun lam1 ↦
        (((1 / (4 * Real.pi)) * ∑ l ∈ Finset.Icc 1 M,
          ((Nat.choose M l : ℝ) / (Nat.factorial (l - 1) : ℝ)) *
            ((lam1 - lam) ^ l * T lam lam1) * iteratedDeriv (l - 1) S lam1 : ℝ) : ℂ))
        (Set.uIcc a b) := by
      intro lam1 hlam1
      have hlam1_ioi : lam1 ∈ Set.Ioi (1 : ℝ) := hsub_uIcc hlam1
      dsimp only [f]
      rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      rw [hphi_deriv l hl lam1 hlam1_ioi]
      dsimp only [T]
      push_cast; ring
    have hint_real : ∀ l ∈ Finset.Icc 1 M,
        IntervalIntegrable (fun lam1 ↦ ((Nat.choose M l : ℝ) / (Nat.factorial (l - 1) : ℝ)) *
          ((lam1 - lam) ^ l * T lam lam1) * iteratedDeriv (l - 1) S lam1)
          MeasureTheory.volume a b := by
      intro l hl
      have hlM : l ≤ M := (Finset.mem_Icc.mp hl).2
      have hc1 := (hg_cd l hl).continuousOn
      have hc2 := (contDiffOn_iteratedDeriv_Ioi (k := l - 1) (m := 0)
        (hS_cd.of_le (by exact_mod_cast (by omega : l - 1 + 0 ≤ M - 1)))).continuousOn
      exact (((continuousOn_const.mul hc1).mul hc2).mono hsub_uIcc).intervalIntegrable
    rw [hIoi_to_Icc, intervalIntegral.integral_congr hf_congr, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum hint_real]
    have hibp_sum : (∑ l ∈ Finset.Icc 1 M, ∫ lam1 in a..b,
        ((Nat.choose M l : ℝ) / (Nat.factorial (l - 1) : ℝ)) *
          ((lam1 - lam) ^ l * T lam lam1) * iteratedDeriv (l - 1) S lam1) =
        ∫ lam1 in a..b, G_M lam lam1 * S lam1 := by
      have hterm : ∀ l ∈ Finset.Icc 1 M,
          (∫ lam1 in a..b, ((Nat.choose M l : ℝ) / (Nat.factorial (l - 1) : ℝ)) *
            ((lam1 - lam) ^ l * T lam lam1) * iteratedDeriv (l - 1) S lam1) =
          ∫ lam1 in a..b, (Nat.choose M l : ℝ) *
            ((-1 : ℝ) ^ (l - 1) / (Nat.factorial (l - 1) : ℝ)) *
            iteratedDeriv (l - 1) (fun t ↦ (t - lam) ^ l * T lam t) lam1 * S lam1 := by
        intro l hl
        have hlM : l ≤ M := (Finset.mem_Icc.mp hl).2
        have hpull : (fun lam1 ↦ ((Nat.choose M l : ℝ) / (Nat.factorial (l - 1) : ℝ)) *
            ((lam1 - lam) ^ l * T lam lam1) * iteratedDeriv (l - 1) S lam1) =
            fun lam1 ↦ ((Nat.choose M l : ℝ) / (Nat.factorial (l - 1) : ℝ)) *
              (((lam1 - lam) ^ l * T lam lam1) * iteratedDeriv (l - 1) S lam1) := by
          ext lam1; ring
        rw [hpull, intervalIntegral.integral_const_mul,
          intervalIntegral_mul_iteratedDeriv_eq_of_eq_zero_nhds ha hab.le (l - 1)
            (hg_cd l hl) (hS_cd.of_le (by exact_mod_cast (by omega : l - 1 ≤ M - 1))) hSa hSb,
          ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun lam1 _ ↦ ?_
        ring
      have hint_ibp : ∀ l ∈ Finset.Icc 1 M, IntervalIntegrable (fun lam1 ↦ (Nat.choose M l : ℝ) *
          ((-1 : ℝ) ^ (l - 1) / (Nat.factorial (l - 1) : ℝ)) *
          iteratedDeriv (l - 1) (fun t ↦ (t - lam) ^ l * T lam t) lam1 * S lam1)
          MeasureTheory.volume a b := by
        intro l hl
        have hlM : l ≤ M := (Finset.mem_Icc.mp hl).2
        have hg_tot : ContDiffOn ℝ (((l - 1 : ℕ) : WithTop ℕ∞)) (fun t ↦ (t - lam) ^ l * T lam t)
            (Set.Ioi 1) := hg_cd l hl
        have hgd : ContinuousOn (iteratedDeriv (l - 1) (fun t ↦ (t - lam) ^ l * T lam t))
            (Set.Ioi 1) :=
          (contDiffOn_iteratedDeriv_Ioi (k := l - 1) (m := 0) (by simpa using hg_tot)).continuousOn
        exact (((continuousOn_const.mul hgd).mul hS_cd.continuousOn).mono
          hsub_uIcc).intervalIntegrable
      rw [Finset.sum_congr rfl hterm, ← intervalIntegral.integral_finsetSum hint_ibp]
      refine intervalIntegral.integral_congr fun lam1 _ ↦ ?_
      dsimp only [G_M]; rw [Finset.sum_mul]
    rw [hibp_sum]
  have houter_real : (∫ lam in (-1 : ℝ)..1, ∫ lam1 in Set.Ioi (1 : ℝ),
      ∑ l ∈ Finset.Icc 1 M,
        (((F lam lam1 / (lam1 - lam) ^ 2) *
          (Nat.choose M l : ℝ) * ((lam1 - lam) ^ l / (Nat.factorial (l - 1) : ℝ)) : ℝ) : ℂ) *
          iteratedDeriv (l - 1) phiJumpPair lam1) =
      (((1 / (4 * Real.pi)) * ∫ lam in (-1 : ℝ)..1, ∫ lam1 in a..b,
        G_M lam lam1 * S lam1 : ℝ) : ℂ) := by
    have heq_uIcc : Set.EqOn
        (fun lam : ℝ ↦ ∫ lam1 in Set.Ioi (1 : ℝ), ∑ l ∈ Finset.Icc 1 M,
          (((F lam lam1 / (lam1 - lam) ^ 2) *
            (Nat.choose M l : ℝ) * ((lam1 - lam) ^ l / (Nat.factorial (l - 1) : ℝ)) : ℝ) : ℂ) *
            iteratedDeriv (l - 1) phiJumpPair lam1)
        (fun lam : ℝ ↦ (((1 / (4 * Real.pi)) * ∫ lam1 in a..b, G_M lam lam1 * S lam1 : ℝ) : ℂ))
        (Set.uIcc (-1) 1) := by
      intro lam hlam
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hlam
      exact hlam1_step lam hlam
    rw [intervalIntegral.integral_congr heq_uIcc, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_const_mul]
  have hcartan_each : ∀ lam ∈ Set.Icc (-1 : ℝ) 1,
      (∫ lam1 in a..b, G_M lam lam1 * S lam1) =
        ∫ v in Set.Ioi (0 : ℝ), ∫ u : ℝ,
          G_M lam (cartanVar γ₀ u v) * (ψ u * deriv (deriv χ) v + deriv (deriv ψ) u * χ v) := by
    intro lam hlam
    have hG_cont : ContinuousOn (G_M lam) (Set.Ioi 1) := by
      refine ContinuousOn.congr (f := G_M_closed lam) ?_ fun x hx ↦ hGM_eq lam hlam x hx
      have hden : ∀ t ∈ Set.Ioi (1 : ℝ), (t - lam) ^ 2 ≠ 0 :=
        fun t ht ↦ pow_ne_zero 2 (by linarith [hlam.2, Set.mem_Ioi.mp ht])
      have hT_cd : ContDiffOn ℝ ((M + 1 : ℕ) : WithTop ℕ∞) (T lam) (Set.Ioi 1) :=
        (hF_cd lam hlam).div (by fun_prop) hden
      have hTd_lam : ContinuousOn (iteratedDeriv (M - 1) (T lam)) (Set.Ioi 1) :=
        (contDiffOn_iteratedDeriv_Ioi (k := M - 1) (m := 0)
          (hT_cd.of_le (by exact_mod_cast (by omega : M - 1 + 0 ≤ M + 1)))).continuousOn
      exact (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow M)).mul hTd_lam
    exact integral_cartanSlitSlice_eq hγ₀ ha hab hG_cont
      (hψ_cont.of_le (by exact_mod_cast (le_trans (by omega : 2 ≤ 4) (le_max_left 4 (M + 1)))))
      hψ_supp
      (hχ_cont.of_le (by exact_mod_cast (le_trans (by omega : 2 ≤ 2) (le_max_left 2 (M + 1)))))
      hχ_supp hχ_pos fun u v hu hv ↦ ⟨(hbounds u v hu hv).1.le, (hbounds u v hu hv).2.le⟩
  let K : Set (ℝ × ℝ) := tsupport χ ×ˢ tsupport ψ
  let P_test : ℝ → ℝ → ℝ := fun v u ↦ ψ u * deriv (deriv χ) v + deriv (deriv ψ) u * χ v
  let Integrand : ℝ × (ℝ × ℝ) → ℝ := fun p ↦
    if p.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ p.2 ∈ K then
      G_M_closed p.1 (cartanVar γ₀ p.2.2 p.2.1) * P_test p.2.1 p.2.2
    else 0
  have hK_cpt : IsCompact K := hχ_supp.isCompact.prod hψ_supp.isCompact
  have hK_x : ∀ p ∈ K, 1 < cartanVar γ₀ p.2 p.1 := fun p hp ↦
    one_lt_cartanVar hγ₀ (hχ_pos hp.1) fun h0 ↦ havoid ⟨h0.1 ▸ hp.2, h0.2 ▸ hp.1⟩
  have hP_cont : Continuous (fun p : ℝ × ℝ ↦ P_test p.1 p.2) := by
    have hψ1 : ContDiff ℝ 1 (deriv ψ) :=
      ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp
        (hψ_cont.of_le (by exact_mod_cast (le_trans (by omega : 2 ≤ 4)
          (le_max_left 4 (M + 1)))))).2.2
    have hχ1 : ContDiff ℝ 1 (deriv χ) :=
      ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp
        (hχ_cont.of_le (by exact_mod_cast (le_trans (by omega : 2 ≤ 2)
          (le_max_left 2 (M + 1)))))).2.2
    exact ((hψ_cont.continuous.comp continuous_snd).mul
        ((hχ1.continuous_deriv le_rfl).comp continuous_fst)).add
      (((hψ1.continuous_deriv le_rfl).comp continuous_snd).mul
        (hχ_cont.continuous.comp continuous_fst))
  have hx_K_cont : ContinuousOn (fun p : ℝ × ℝ ↦ cartanVar γ₀ p.2 p.1) K := by
    have hfn : (fun p : ℝ × ℝ ↦ cartanVar γ₀ p.2 p.1) =
        fun p ↦ (p.2 ^ 2 + p.1 ^ 2 + γ₀ ^ 2) / (2 * γ₀ * p.1) :=
      funext fun p ↦ cartanVar_def γ₀ p.2 p.1
    rw [hfn]
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp ↦ by
      have hv_pos : 0 < p.1 := Set.mem_Ioi.mp (hχ_pos (Set.mem_prod.mp hp).1)
      positivity
  have hInt_cont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦
      G_M_closed p.1 (cartanVar γ₀ p.2.2 p.2.1) * P_test p.2.1 p.2.2)
      (Set.Icc (-1 : ℝ) 1 ×ˢ K) := by
    have hGMc_cont : ContinuousOn (fun p : ℝ × ℝ ↦ G_M_closed p.1 p.2)
        (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ioi 1) :=
      (continuousOn_const.mul ((continuousOn_snd.sub continuousOn_fst).pow M)).mul
        (hTd (M - 1) (by omega))
    have hmap : ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦ (p.1, cartanVar γ₀ p.2.2 p.2.1))
        (Set.Icc (-1 : ℝ) 1 ×ˢ K) :=
      continuousOn_fst.prodMk (hx_K_cont.comp continuousOn_snd fun _ hp ↦ hp.2)
    have hcomp := hGMc_cont.comp hmap fun p hp ↦ ⟨hp.1, hK_x p.2 hp.2⟩
    exact hcomp.mul (hP_cont.comp continuous_snd).continuousOn
  obtain ⟨Bu0, hBu0⟩ := hψ_supp.isCompact.isBounded.subset_closedBall 0
  obtain ⟨Bv0, hBv0⟩ := hχ_supp.isCompact.isBounded.subset_closedBall 0
  set Bu : ℝ := max Bu0 0 + 1
  set Bv : ℝ := max Bv0 0 + 1
  obtain ⟨C0, hC0⟩ := (isCompact_Icc.prod hK_cpt).exists_bound_of_continuousOn hInt_cont
  set C : ℝ := max C0 0
  let μ_lam : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc (-1 : ℝ) 1)
  let μ_v : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioi 0)
  have hInt_meas : Measurable Integrand := by
    have hset : Integrand = (Set.Icc (-1 : ℝ) 1 ×ˢ K).piecewise
        (fun p ↦ G_M_closed p.1 (cartanVar γ₀ p.2.2 p.2.1) * P_test p.2.1 p.2.2) 0 := by
      ext p
      change (if p ∈ Set.Icc (-1 : ℝ) 1 ×ˢ K then _ else _) = _
      by_cases hp : p ∈ Set.Icc (-1 : ℝ) 1 ×ˢ K
      · simp [Set.piecewise_eq_of_mem, hp]
      · simp [Set.piecewise_eq_of_notMem, hp]
    rw [hset]
    exact hInt_cont.measurable_piecewise continuousOn_const
      (isClosed_Icc.prod (isClosed_closure.prod isClosed_closure)).measurableSet
  have hInt_int : MeasureTheory.Integrable Integrand
      (μ_lam.prod (μ_v.prod MeasureTheory.volume)) := by
    have hbox : MeasureTheory.Integrable (fun p : ℝ × (ℝ × ℝ) ↦
        if p.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ p.2.1 ∈ Set.Icc (0 : ℝ) Bv ∧
            p.2.2 ∈ Set.Icc (-Bu) Bu then C else 0)
        (μ_lam.prod (μ_v.prod MeasureTheory.volume)) := by
      have h1 : MeasureTheory.Integrable (fun lam : ℝ ↦ if lam ∈ Set.Icc (-1 : ℝ) 1 then C else 0)
          μ_lam := by
        have hset : (fun lam : ℝ ↦ if lam ∈ Set.Icc (-1 : ℝ) 1 then C else 0) =
            (Set.Icc (-1 : ℝ) 1).indicator (fun _ ↦ C) := by
          ext lam; by_cases hl : lam ∈ Set.Icc (-1 : ℝ) 1 <;> simp [hl]
        rw [hset]
        exact ((MeasureTheory.integrableOn_const (s := Set.Icc (-1 : ℝ) 1) (C := C)
          (hs := measure_Icc_lt_top.ne)).integrable_indicator
          measurableSet_Icc).mono_measure MeasureTheory.Measure.restrict_le_self
      have h2 : MeasureTheory.Integrable (fun v : ℝ ↦ if v ∈ Set.Icc (0 : ℝ) Bv then (1 : ℝ) else 0)
          μ_v := by
        have hset : (fun v : ℝ ↦ if v ∈ Set.Icc (0 : ℝ) Bv then (1 : ℝ) else 0) =
            (Set.Icc (0 : ℝ) Bv).indicator (fun _ ↦ (1 : ℝ)) := by
          ext v; by_cases hv : v ∈ Set.Icc (0 : ℝ) Bv <;> simp [hv]
        rw [hset]
        exact ((MeasureTheory.integrableOn_const (s := Set.Icc (0 : ℝ) Bv) (C := (1 : ℝ))
          (hs := measure_Icc_lt_top.ne)).integrable_indicator
          measurableSet_Icc).mono_measure MeasureTheory.Measure.restrict_le_self
      have h3 : MeasureTheory.Integrable (fun u : ℝ ↦ if u ∈ Set.Icc (-Bu) Bu then (1 : ℝ) else 0)
          MeasureTheory.volume := by
        have hset : (fun u : ℝ ↦ if u ∈ Set.Icc (-Bu) Bu then (1 : ℝ) else 0) =
            (Set.Icc (-Bu) Bu).indicator (fun _ ↦ (1 : ℝ)) := by
          ext u; by_cases hu : u ∈ Set.Icc (-Bu) Bu <;> simp [hu]
        rw [hset]
        exact (MeasureTheory.integrableOn_const (s := Set.Icc (-Bu) Bu) (C := (1 : ℝ))
          (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
      refine (h1.mul_prod (h2.mul_prod h3)).congr (.of_forall fun p ↦ ?_)
      by_cases h1' : p.1 ∈ Set.Icc (-1 : ℝ) 1 <;>
        by_cases h2' : p.2.1 ∈ Set.Icc (0 : ℝ) Bv <;>
        by_cases h3' : p.2.2 ∈ Set.Icc (-Bu) Bu <;>
        simp [h1', h2', h3']
    refine hbox.mono hInt_meas.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    by_cases hp : p.1 ∈ Set.Icc (-1 : ℝ) 1 ∧ p.2 ∈ K
    · have hu : p.2.2 ∈ Set.Icc (-Bu) Bu := by
        have hd := Metric.mem_closedBall.mp (hBu0 hp.2.2)
        rw [Real.dist_eq, sub_zero, abs_le] at hd
        exact ⟨by linarith [le_max_left Bu0 0], by linarith [le_max_left Bu0 0]⟩
      have hv : p.2.1 ∈ Set.Icc (0 : ℝ) Bv := by
        have hd := Metric.mem_closedBall.mp (hBv0 hp.2.1)
        rw [Real.dist_eq, sub_zero, abs_le] at hd
        exact ⟨(hχ_pos hp.2.1).le, by linarith [le_max_left Bv0 0]⟩
      simp only [Integrand, hp, and_self, ↓reduceIte, hu, hv]
      rw [Real.norm_of_nonneg (le_max_right C0 0)]
      exact (hC0 p hp).trans (le_max_left _ _)
    · simp only [Integrand, hp, ↓reduceIte, norm_zero]
      split_ifs <;> simp
  have htsub_ψ : tsupport (deriv (deriv ψ)) ⊆ tsupport ψ :=
    fun _ hx ↦ tsupport_deriv_subset (tsupport_deriv_subset hx)
  have htsub_χ : tsupport (deriv (deriv χ)) ⊆ tsupport χ :=
    fun _ hx ↦ tsupport_deriv_subset (tsupport_deriv_subset hx)
  have hP_zero : ∀ v u, (v, u) ∉ K → P_test v u = 0 := fun v u h ↦ by
    rcases not_and_or.mp h with hv | hu
    · simp [P_test, image_eq_zero_of_notMem_tsupport hv,
        image_eq_zero_of_notMem_tsupport (fun hm ↦ hv (htsub_χ hm))]
    · simp [P_test, image_eq_zero_of_notMem_tsupport hu,
        image_eq_zero_of_notMem_tsupport (fun hm ↦ hu (htsub_ψ hm))]
  have hlam_swap : (∫ lam in (-1 : ℝ)..1, ∫ lam1 in a..b, G_M lam lam1 * S lam1) =
      ∫ v in Set.Ioi (0 : ℝ), ∫ u : ℝ,
        (((-1 : ℝ) ^ (M - 1) / (Nat.factorial (M - 1) : ℝ)) *
          ∫ lam in (-1 : ℝ)..1, (cartanVar γ₀ u v - lam) ^ M *
            iteratedDeriv (M - 1) (T lam) (cartanVar γ₀ u v)) * P_test v u := by
    have hl_eq : Set.EqOn (fun lam ↦ ∫ lam1 in a..b, G_M lam lam1 * S lam1)
        (fun lam ↦ ∫ z : ℝ × ℝ, Integrand (lam, z) ∂(μ_v.prod MeasureTheory.volume))
        (Set.uIcc (-1) 1) := by
      intro lam hlam
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hlam
      dsimp only
      rw [hcartan_each lam hlam,
        MeasureTheory.integral_prod (fun z : ℝ × ℝ ↦ Integrand (lam, z)) ?_]
      · refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
        refine MeasureTheory.integral_congr_ae (.of_forall fun u ↦ ?_)
        by_cases hmem : (v, u) ∈ K
        · simp only [Integrand, hlam, hmem, and_self, ↓reduceIte]
          rw [hGM_eq lam hlam _ (hK_x (v, u) hmem)]
        · simp only [Integrand, hmem, and_false, ↓reduceIte]
          exact mul_eq_zero_of_right (G_M lam (cartanVar γ₀ u v)) (hP_zero v u hmem)
      · have hprod_all : ∀ lam' ∈ Set.Icc (-1 : ℝ) 1,
            MeasureTheory.Integrable (fun z : ℝ × ℝ ↦ Integrand (lam', z))
              (μ_v.prod MeasureTheory.volume) := by
          intro lam' hlam_icc
          have hm : Measurable (fun z : ℝ × ℝ ↦ Integrand (lam', z)) :=
            hInt_meas.comp (measurable_const.prodMk measurable_id)
          have hbox2 : MeasureTheory.Integrable (fun z : ℝ × ℝ ↦
              if z.1 ∈ Set.Icc (0 : ℝ) Bv ∧ z.2 ∈ Set.Icc (-Bu) Bu then C else 0)
              (μ_v.prod MeasureTheory.volume) := by
            have h2 : MeasureTheory.Integrable
                (fun v : ℝ ↦ if v ∈ Set.Icc (0 : ℝ) Bv then C else 0) μ_v := by
              have hset : (fun v : ℝ ↦ if v ∈ Set.Icc (0 : ℝ) Bv then C else 0) =
                  (Set.Icc (0 : ℝ) Bv).indicator (fun _ ↦ C) := by
                ext v; by_cases hv : v ∈ Set.Icc (0 : ℝ) Bv <;> simp [hv]
              rw [hset]
              exact ((MeasureTheory.integrableOn_const (s := Set.Icc (0 : ℝ) Bv) (C := C)
                (hs := measure_Icc_lt_top.ne)).integrable_indicator
                measurableSet_Icc).mono_measure MeasureTheory.Measure.restrict_le_self
            have h3 : MeasureTheory.Integrable
                (fun u : ℝ ↦ if u ∈ Set.Icc (-Bu) Bu then (1 : ℝ) else 0) MeasureTheory.volume := by
              have hset : (fun u : ℝ ↦ if u ∈ Set.Icc (-Bu) Bu then (1 : ℝ) else 0) =
                  (Set.Icc (-Bu) Bu).indicator (fun _ ↦ (1 : ℝ)) := by
                ext u; by_cases hu : u ∈ Set.Icc (-Bu) Bu <;> simp [hu]
              rw [hset]
              exact (MeasureTheory.integrableOn_const (s := Set.Icc (-Bu) Bu) (C := (1 : ℝ))
                (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
            refine (h2.mul_prod h3).congr (.of_forall fun z ↦ ?_)
            by_cases h2' : z.1 ∈ Set.Icc (0 : ℝ) Bv <;>
              by_cases h3' : z.2 ∈ Set.Icc (-Bu) Bu <;> simp [h2', h3']
          refine hbox2.mono hm.aestronglyMeasurable (.of_forall fun z ↦ ?_)
          by_cases hz : z ∈ K
          · have hu : z.2 ∈ Set.Icc (-Bu) Bu := by
              have hd := Metric.mem_closedBall.mp (hBu0 hz.2)
              rw [Real.dist_eq, sub_zero, abs_le] at hd
              exact ⟨by linarith [le_max_left Bu0 0], by linarith [le_max_left Bu0 0]⟩
            have hv : z.1 ∈ Set.Icc (0 : ℝ) Bv := by
              have hd := Metric.mem_closedBall.mp (hBv0 hz.1)
              rw [Real.dist_eq, sub_zero, abs_le] at hd
              exact ⟨(hχ_pos hz.1).le, by linarith [le_max_left Bv0 0]⟩
            simp only [Integrand, hlam_icc, hz, and_self, ↓reduceIte, hu, hv]
            rw [Real.norm_of_nonneg (le_max_right C0 0)]
            exact (hC0 (lam', z) ⟨hlam_icc, hz⟩).trans (le_max_left _ _)
          · simp only [Integrand, hz, and_false, ↓reduceIte, norm_zero]
            split_ifs <;> simp
        exact hprod_all lam hlam
    rw [intervalIntegral.integral_congr hl_eq,
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    change (∫ lam : ℝ, ∫ z : ℝ × ℝ, Integrand (lam, z) ∂(μ_v.prod MeasureTheory.volume) ∂μ_lam) = _
    rw [MeasureTheory.integral_integral_swap hInt_int,
      MeasureTheory.integral_prod _ hInt_int.integral_prod_right]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
    refine MeasureTheory.integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only
    by_cases hmem : (v, u) ∈ K
    · have hinner_lam : (∫ lam : ℝ, Integrand (lam, (v, u)) ∂μ_lam) =
          ∫ lam in (-1 : ℝ)..1, G_M_closed lam (cartanVar γ₀ u v) * P_test v u := by
        rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun lam hlam ↦ ?_
        have hlam_icc : lam ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioc_subset_Icc_self hlam
        simp [Integrand, hlam_icc.1, hlam_icc.2, hmem]
      rw [hinner_lam, intervalIntegral.integral_mul_const]
      dsimp only [G_M_closed]
      simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
      rw [mul_assoc]
    · have hzero : (fun lam : ℝ ↦ Integrand (lam, (v, u))) = fun _ ↦ 0 := by
        ext lam; simp [Integrand, hmem]
      rw [hzero, MeasureTheory.integral_zero, hP_zero v u hmem, mul_zero]
  let Φ : ℝ → ℝ := fun x ↦ ((-1 : ℝ) ^ (M - 1) / (Nat.factorial (M - 1) : ℝ)) *
    ∫ lam in (-1 : ℝ)..1, (x - lam) ^ M * iteratedDeriv (M - 1) (T lam) x
  have hΦ_cd : ContDiffOn ℝ 2 Φ (Set.Ioi 1) :=
    contDiffOn_const.mul (contDiffOn_connected_radial_Ioi hM hF_cd hF_joint)
  have hibp_2d := integral_planarLaplacian_cartanVar_ibp hγ₀ hΦ_cd
    (hψ_cont.of_le (by exact_mod_cast (le_trans (by omega : 2 ≤ 4) (le_max_left 4 (M + 1)))))
    hψ_supp
    (hχ_cont.of_le (by exact_mod_cast (le_trans (by omega : 2 ≤ 2) (le_max_left 2 (M + 1)))))
    hχ_supp hχ_pos havoid
  have hfinal_R : (1 / (4 * Real.pi)) *
      (∫ v in Set.Ioi (0 : ℝ), ∫ u : ℝ,
        planarLaplacian (fun u' v' ↦ Φ (cartanVar γ₀ u' v')) u v * (ψ u * χ v)) =
      ∫ v in Set.Ioi (0 : ℝ), ∫ u : ℝ, connectedDensity M F γ₀ u v * (ψ u * χ v) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only [Φ]
    rw [planarLaplacian_const_mul, connectedDensity_def]
    ring
  have hpre_eq : (∫ v in Set.Ioi (0 : ℝ), ∫ u : ℝ,
      connectedDensityPreSum M F γ₀ u v * (ψ u * χ v)) =
      ∫ v in Set.Ioi (0 : ℝ), ∫ u : ℝ, connectedDensity M F γ₀ u v * (ψ u * χ v) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
    refine MeasureTheory.integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only
    by_cases hmem : (v, u) ∈ K
    · have huv : ¬(u = 0 ∧ v = γ₀) := fun h0 ↦ havoid ⟨h0.1 ▸ hmem.2, h0.2 ▸ hmem.1⟩
      rw [connectedDensityPreSum_eq_connectedDensity hM hγ₀ hv huv
        fun lam hlam ↦ (hF_cd lam hlam).of_le (by exact_mod_cast (by omega : M - 1 ≤ M + 1))]
    · rcases not_and_or.mp hmem with hv' | hu'
      · simp [image_eq_zero_of_notMem_tsupport hv']
      · simp [image_eq_zero_of_notMem_tsupport hu']
  rw [houter_real, hlam_swap]
  have hibp_match : (∫ v in Set.Ioi (0 : ℝ), ∫ u : ℝ,
      (((-1 : ℝ) ^ (M - 1) / (Nat.factorial (M - 1) : ℝ)) *
        ∫ lam in (-1 : ℝ)..1, (cartanVar γ₀ u v - lam) ^ M *
          iteratedDeriv (M - 1) (T lam) (cartanVar γ₀ u v)) * P_test v u) =
      ∫ v in Set.Ioi (0 : ℝ), ∫ u : ℝ,
        Φ (cartanVar γ₀ u v) * (ψ u * deriv (deriv χ) v + deriv (deriv ψ) u * χ v) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
    refine MeasureTheory.integral_congr_ae (.of_forall fun u ↦ ?_)
    rfl
  rw [hibp_match, hibp_2d, hfinal_R, hpre_eq]
  exact ⟨rfl, rfl⟩

/-- End-to-end Section 2.2 connected eigenvalue density bridge (`arXiv:2308.05682v1`,
lines 258–348): for $M \ge 1$ equivalent channels ($\gamma_c = \gamma_0 > 0$), smooth order
parameter function $\mathcal{F}(\lambda, x)$, and compactly supported test functions
$\psi \in C_c^{\max(4, M+1)}(\mathbb{R})$, $\chi \in C_c^{\max(2, M+1)}((0, \infty))$ whose
support avoids $(0, \gamma_0)$:
1. For $q > 0$, the $(2\pi)^{-1}$-normalized $p$-Fourier transform of `sigmaConnectedKernel`
   equals the binomial sum of $\lambda_1$-derivatives of `phiKernel`
   (`fourierIntegral_sigmaConnectedKernel_eq`).
2. Integrating the slit-jump Fourier-inverted $\lambda_1$-derivatives paired with
   $\mathcal{F}(\lambda, \lambda_1)/(\lambda_1 - \lambda)^2$ over $\lambda \in [-1, 1]$ and
   $\lambda_1 \in (1, \infty)$ recovers both `connectedDensityPreSum M F γ₀`
   (Eq. `\ref{denKcontB}`) and `connectedDensity M F γ₀` (Eq. `\ref{denKcontFINA}`) tested
   against $\psi(u)\chi(v)$. -/
theorem connectedDensity_slit_bridge {M : ℕ} (hM : 1 ≤ M) {γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    {F : ℝ → ℝ → ℝ}
    (hF_cd : ∀ lam ∈ Set.Icc (-1 : ℝ) 1,
      ContDiffOn ℝ ((M + 1 : ℕ) : WithTop ℕ∞) (F lam) (Set.Ioi 1))
    (hF_joint : ∀ k ≤ M + 1,
      ContinuousOn (fun p : ℝ × ℝ ↦ iteratedDeriv k (F p.1) p.2)
        (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ioi 1))
    {ψ χ : ℝ → ℝ}
    (hψ_cont : ContDiff ℝ ((max 4 (M + 1) : ℕ) : WithTop ℕ∞) ψ)
    (hψ_supp : HasCompactSupport ψ)
    (hχ_cont : ContDiff ℝ ((max 2 (M + 1) : ℕ) : WithTop ℕ∞) χ)
    (hχ_supp : HasCompactSupport χ) (hχ_pos : tsupport χ ⊆ Set.Ioi 0)
    (havoid : ¬((0 : ℝ) ∈ tsupport ψ ∧ γ₀ ∈ tsupport χ)) :
    (∀ (lam : ℝ) {lam1 : ℝ}, 1 < lam1 → ∀ (k : ℝ) {q : ℝ}, 0 < q →
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ p : ℝ, Complex.exp (((p * k : ℝ) : ℂ) * Complex.I) *
          (sigmaConnectedKernel (fun _ : Fin M ↦ γ₀) 0 (1 / Real.pi) lam lam1 p q : ℂ)) =
        -((1 / (2 * Real.pi) : ℝ) : ℂ) * ∑ l ∈ Finset.Icc 1 M,
          ((Nat.choose M l : ℝ) : ℂ) *
            (((lam1 - lam) ^ l / (Nat.factorial (l - 1) : ℝ) : ℝ) : ℂ) *
            iteratedDeriv (l - 1) (fun t ↦ phiKernel γ₀ t k (q : ℂ)) lam1) ∧
    let phiJumpPair : ℝ → ℂ := fun t ↦
      ((1 / (2 * Real.pi ^ 2 * Complex.I) : ℂ) * ((1 / (2 * Real.pi) : ℝ) : ℂ)) *
        ∫ k : ℝ, (-(Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0)) fun ε : ℝ ↦
          ∫ v in Set.Ioi (0 : ℝ),
            (phiKernel γ₀ t k ((-v : ℂ) - (ε : ℂ) * Complex.I) -
              phiKernel γ₀ t k ((-v : ℂ) + (ε : ℂ) * Complex.I)) * (χ v : ℂ))) *
          ∫ r : ℝ, Complex.exp (-((k * r : ℝ) : ℂ) * Complex.I) * (ψ r : ℂ)
    (∫ lam in (-1 : ℝ)..1, ∫ lam1 in Set.Ioi (1 : ℝ),
      ∑ l ∈ Finset.Icc 1 M,
        (((F lam lam1 / (lam1 - lam) ^ 2) *
          (Nat.choose M l : ℝ) * ((lam1 - lam) ^ l / (Nat.factorial (l - 1) : ℝ)) : ℝ) : ℂ) *
          iteratedDeriv (l - 1) phiJumpPair lam1) =
      ((∫ v in Set.Ioi (0 : ℝ), ∫ u : ℝ,
        connectedDensityPreSum M F γ₀ u v * (ψ u * χ v) : ℝ) : ℂ) ∧
    (∫ lam in (-1 : ℝ)..1, ∫ lam1 in Set.Ioi (1 : ℝ),
      ∑ l ∈ Finset.Icc 1 M,
        (((F lam lam1 / (lam1 - lam) ^ 2) *
          (Nat.choose M l : ℝ) * ((lam1 - lam) ^ l / (Nat.factorial (l - 1) : ℝ)) : ℝ) : ℂ) *
          iteratedDeriv (l - 1) phiJumpPair lam1) =
      ((∫ v in Set.Ioi (0 : ℝ), ∫ u : ℝ,
        connectedDensity M F γ₀ u v * (ψ u * χ v) : ℝ) : ℂ) := by
  refine ⟨fun lam _ hlam1 k _ hq ↦ fourierIntegral_sigmaConnectedKernel_eq hM hγ₀ hlam1 k hq, ?_⟩
  dsimp only
  refine connectedDensity_slit_bridge_integral hM hγ₀ hF_cd hF_joint hψ_cont hψ_supp hχ_cont
    hχ_supp hχ_pos havoid _ fun l hl lam1 hlam1 ↦ ?_
  have hlM : l ≤ M := (Finset.mem_Icc.mp hl).2
  have hψl : ContDiff ℝ ((max 4 (l - 1 + 2) : ℕ) : WithTop ℕ∞) ψ :=
    hψ_cont.of_le (by exact_mod_cast max_le_max_left 4 (by omega : l - 1 + 2 ≤ M + 1))
  have hχl : ContDiff ℝ ((max 2 (l - 1 + 2) : ℕ) : WithTop ℕ∞) χ :=
    hχ_cont.of_le (by exact_mod_cast max_le_max_left 2 (by omega : l - 1 + 2 ≤ M + 1))
  exact iteratedDeriv_fourier_inversion_phiKernel_slit_jump γ₀ lam1 hγ₀ hlam1 (l - 1)
    hψl hψ_supp hχl hχ_supp hχ_pos

end

end Papers.arxiv_2308_05682
