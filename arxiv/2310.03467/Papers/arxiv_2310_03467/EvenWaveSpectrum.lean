module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Natali, Gabriel E. Bittencourt
   Moraes, "Transverse instability of periodic standing waves for the generalized nonlinear
   Schrodinger equation", arXiv:2310.03467, https://arxiv.org/abs/2310.03467. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_03467.Defs
public import Papers.arxiv_2310_03467.HillCodimInertia
public import Papers.arxiv_2310_03467.HillSpectrum
public import Papers.arxiv_2310_03467.JacobiSturmPicone
public import Papers.arxiv_2310_03467.PeriodMonotonicity
public import Papers.arxiv_2310_03467.Regularity
public import Papers.arxiv_2310_03467.SobolevEmbedding

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Spectral Analysis of Even Periodic Standing Waves (arXiv:2310.03467, Proposition 3.1)

This module proves the sharp Proposition 3.1 (`proposition_3_1_spectral_even`) for positive even
$C^2$ $L$-periodic waves of minimal period $L$, together with the spectral part of the
small-$\omega$ constant-wave counterexample (`constant_wave_spectral_small_omega`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology UnitAddTorus
open PeriodicSobolev (toL2 toLower val_add val_smul val_toLower val_zero toL2_apply toL2_toLower)
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2310_03467

/-- **Proposition 3.1 (sharp version for positive even waves of minimal period `L`).**
Let `φ` be a positive even $C^2$ $L$-periodic solution of $-\varphi'' + \omega \varphi -
|\varphi|^\alpha \varphi = 0$ with minimal period `L` satisfying the codimension-1 second-variation
bound on even functions. Then `hillOp1` has one simple negative eigenvalue, a 1-dimensional kernel
spanned by `φ'`, and positive discrete remaining spectrum; `hillOp2` is nonnegative with
1-dimensional kernel spanned by `φ`; and `diagOpL` has one simple negative eigenvalue, a double
zero eigenvalue spanned by `(φ', 0)` and `(0, φ)`, and positive discrete remaining spectrum. -/
theorem proposition_3_1_spectral_even {L α ω : ℝ} [hL : Fact (0 < L)]
    (hα : 0 < α) (hω : 0 < ω) {φ : ℝ → ℝ} (hφ_sol : IsPeriodicWaveSol L α ω φ)
    (hφ_even : ∀ x : ℝ, φ (-x) = φ x) (hφ_pos : ∀ x : ℝ, 0 < φ x)
    (hφ_min : HasMinimalPeriod φ L)
    (hcodim : ∀ v : H1Per L, IsEvenL2 v.val →
      (∫ x in (0 : ℝ)..L, |φ x| ^ α * φ x * eval1D v x) = 0 →
      0 ≤ hillForm1 L α ω hα φ ((isPeriodicWaveSol_iff L α ω φ).1 hφ_sol).1.continuous
        ((isPeriodicWaveSol_iff L α ω φ).1 hφ_sol).2.1 v v) :
    ∃ (basis₁ : HilbertBasis ℕ ℝ (L2Per L)) (eigval₁ : ℕ → ℝ) (eigvec₁ : ℕ → H2Per L)
      (basis₂ : HilbertBasis ℕ ℝ (L2Per L)) (eigval₂ : ℕ → ℝ) (eigvec₂ : ℕ → H2Per L),
      let hφ_c2 := ((isPeriodicWaveSol_iff L α ω φ).1 hφ_sol).1
      let hφ_per : Function.Periodic φ L := ((isPeriodicWaveSol_iff L α ω φ).1 hφ_sol).2.1
      let φH2 := ofContDiffPeriodicH2 φ hφ_c2 hφ_per
      let φ'H2 := ofContDiffPeriodicH2 (deriv φ)
        (contDiff_two_deriv_of_waveSol hα hφ_sol).1 (Function.Periodic.deriv (f := φ) hφ_per)
      Monotone eigval₁ ∧ Tendsto eigval₁ atTop atTop ∧
      (∀ n, toL2 (eigvec₁ n) = basis₁ n) ∧
      (∀ n, hillOp1 L α ω hα φ hφ_c2.continuous hφ_per (eigvec₁ n) =
        eigval₁ n • toL2 (eigvec₁ n)) ∧
      eigval₁ 0 < 0 ∧ eigval₁ 1 = 0 ∧ (∀ n ≥ 2, 0 < eigval₁ n) ∧
      (∀ u : H2Per L, hillOp1 L α ω hα φ hφ_c2.continuous hφ_per u = 0 ↔ ∃ c : ℝ, u = c • φ'H2) ∧
      Monotone eigval₂ ∧ Tendsto eigval₂ atTop atTop ∧
      (∀ n, toL2 (eigvec₂ n) = basis₂ n) ∧
      (∀ n, hillOp2 L α ω hα φ hφ_c2.continuous hφ_per (eigvec₂ n) =
        eigval₂ n • toL2 (eigvec₂ n)) ∧
      eigval₂ 0 = 0 ∧ (∀ n ≥ 1, 0 < eigval₂ n) ∧
      (∀ u : H2Per L, hillOp2 L α ω hα φ hφ_c2.continuous hφ_per u = 0 ↔ ∃ c : ℝ, u = c • φH2) ∧
      diagOpL L α ω hα φ hφ_c2.continuous hφ_per (WithLp.toLp 2 (eigvec₁ 0, 0)) =
        eigval₁ 0 • prodH2ToL2 L (WithLp.toLp 2 (eigvec₁ 0, 0)) ∧
      (∀ uv : ProdH2Per L, diagOpL L α ω hα φ hφ_c2.continuous hφ_per uv = 0 ↔
        ∃ c₁ c₂ : ℝ, uv = c₁ • WithLp.toLp 2 (φ'H2, 0) + c₂ • WithLp.toLp 2 (0, φH2)) ∧
      (∀ c₁ c₂ : ℝ, c₁ • WithLp.toLp 2 (φ'H2, (0 : H2Per L)) +
        c₂ • WithLp.toLp 2 ((0 : H2Per L), φH2) = 0 → c₁ = 0 ∧ c₂ = 0) := by
  obtain ⟨hφ_c2, hφ_per, hφ_ode⟩ := (isPeriodicWaveSol_iff L α ω φ).1 hφ_sol
  obtain ⟨hφ'_c2, hφ'_ode⟩ := contDiff_two_deriv_of_waveSol hα hφ_sol
  have hq1_c := continuous_potential1 (ω := ω) hα hφ_c2.continuous
  have hq1_p := periodic_potential1 (α := α) (ω := ω) hφ_per
  have hq2_c := continuous_potential2 (ω := ω) hα hφ_c2.continuous
  have hq2_p := periodic_potential2 (α := α) (ω := ω) hφ_per
  have hq1_sym (x : ℝ) : potential1 α ω φ (0 - x) = potential1 α ω φ x := by
    simp only [zero_sub, potential1_apply, hφ_even x]
  let φH2 := ofContDiffPeriodicH2 φ hφ_c2 hφ_per
  let φ'H2 := ofContDiffPeriodicH2 (deriv φ) hφ'_c2 hφ_per.deriv
  obtain ⟨hodd_nn, hodd_ker⟩ := hillOp1_odd_nonneg_and_ker_of_even_min_period hα hφ_sol hφ_even
    hφ_min
  obtain ⟨hL2_nn, hL2_ker⟩ := hillOp2_nonneg_and_ker_of_pos hα hφ_sol hφ_pos
  have hφ_ne : φH2 ≠ 0 := ofContDiffPeriodicH2_ne_zero_of_ne hφ_c2 hφ_per (hφ_pos 0).ne'
  have hφ'_ne : φ'H2 ≠ 0 := fun h0 ↦
    ((hasMinimalPeriod_iff φ L).1 hφ_min).2.2 (L / 2) (half_pos hL.out) (half_lt_self hL.out)
      fun x ↦ is_const_of_deriv_eq_zero (hφ_c2.differentiable (by norm_num))
        (fun t ↦ by simpa [φ'H2, h0, map_zero, eval1D_zero] using
          (congrFun (eval1D_ofContDiffPeriodicH2 (deriv φ) hφ'_c2 hφ_per.deriv) t).symm)
        (x + L / 2) x
  have hker1 (u : H2Per L) : hillOp1 L α ω hα φ hφ_c2.continuous hφ_per u = 0 ↔
      ∃ c : ℝ, u = c • φ'H2 := by
    refine ⟨fun h0 ↦ ?_, ?_⟩
    · rw [hillOp1_apply, ← hillOpGen_apply] at h0
      obtain ⟨hc2, hode⟩ := hillOpGen_eigen_c2 hq1_c hq1_p 0 u (by rw [zero_smul]; exact h0)
      obtain ⟨hue_c2, hue_per, hue_ode⟩ := reflected_comb_ode hc2 (eval1D_periodic hL.out.ne' _)
        hq1_sym hode 1
      have hue_0 := ker_hillOp1_even_eq_zero_of_nonconstant hL.out hα hω hφ_c2 hφ_per hφ_even
        hφ_pos hφ_ode ((hasMinimalPeriod_iff φ L).1 hφ_min).2.2 hue_c2 hue_per
        (fun x ↦ by simp only [zero_sub, neg_neg, one_mul, add_comm]) fun x ↦ by
          simpa only [potential1_apply, zero_mul] using hue_ode x
      refine (hodd_ker u (isOddL2_of_eval1D_odd (hc2.of_le (by norm_num)) fun x ↦ by
        have := hue_0 x; simp only [zero_sub, one_mul] at this
        linarith)).1 (by rwa [hillOp1_apply, ← hillOpGen_apply])
    · rintro ⟨c, rfl⟩; rw [hillOp1_apply]
      have h0 := hillOpGen_ofContDiffPeriodicH2_eq_smul hq1_c hq1_p _ hφ'_c2 hφ_per.deriv
        (μ := 0) (by simpa using hφ'_ode)
      rw [zero_smul, hillOpGen_apply] at h0; dsimp only [φ'H2]
      simp only [map_smul, ← smul_neg, ← smul_add, h0, smul_zero]
  obtain ⟨b₁, ev₁, e₁, hm₁, ht₁, hb₁, he₁, _⟩ := exists_hill_hilbertBasis L hq1_c hq1_p
  obtain ⟨b₂, ev₂, e₂, hm₂, ht₂, hb₂, he₂, _⟩ := exists_hill_hilbertBasis L hq2_c hq2_p
  have he₁' (n : ℕ) : hillOpGen hq1_c hq1_p (e₁ n) = ev₁ n • toL2 (e₁ n) := by
    rw [hillOpGen_apply]; exact he₁ n
  have he₂' (n : ℕ) : hillOpGen hq2_c hq2_p (e₂ n) = ev₂ n • toL2 (e₂ n) := by
    rw [hillOpGen_apply]; exact he₂ n
  have hev1_neg_ev (n : ℕ) (hlt : ev₁ n < 0) : IsEvenL2 (e₁ n).val := by
    obtain ⟨hc2, hode⟩ := hillOpGen_eigen_c2 hq1_c hq1_p (ev₁ n) (e₁ n) (he₁' n)
    obtain ⟨huo_c2, huo_per, huo_ode⟩ := reflected_comb_ode hc2 (eval1D_periodic hL.out.ne' _)
      hq1_sym hode (-1)
    let uo := fun x ↦ (eval1D (toLower (by omega) (e₁ n)) x +
      (-1) * eval1D (toLower (by omega) (e₁ n)) (0 - x)) / 2
    let uoH2 := ofContDiffPeriodicH2 uo huo_c2 huo_per
    have huo0 : uoH2 = 0 := by
      by_contra hne
      have heig_uo := hillOpGen_ofContDiffPeriodicH2_eq_smul hq1_c hq1_p uo huo_c2 huo_per huo_ode
      rw [hillOpGen_apply] at heig_uo
      linarith [hodd_nn (ev₁ n) uoH2 (isOddL2_ofContDiffPeriodicH2 huo_c2 huo_per fun x ↦ by
        simp only [zero_sub, neg_neg]; ring) hne (by rw [hillOp1_apply]; exact heig_uo)]
    refine isEvenL2_of_eval1D_even (hc2.of_le (by norm_num)) fun x ↦ ?_
    have h0 := congrFun (eval1D_ofContDiffPeriodicH2 uo huo_c2 huo_per) x
    rw [show eval1D (toLower (by omega) uoH2) x = 0 by
      simp [uoH2, huo0, map_zero, eval1D_zero]] at h0
    dsimp [uo] at h0; simp only [zero_sub] at h0; linarith
  have hev1_0 : ev₁ 0 < 0 := by
    by_contra hge; push Not at hge
    have hneg := inner_hillOp1_waveSol_neg hα hφ_sol ⟨0, left_mem_Icc.2 hL.out.le, (hφ_pos 0).ne'⟩
    rw [hillOp1_apply, ← hillOpGen_apply,
      inner_hillOpGen_eq_tsum_eigval hq1_c hq1_p LinearIsometry.id b₁ ev₁ e₁ hb₁
        he₁' φH2 (toL2 φH2) _ rfl rfl] at hneg
    have hnn : 0 ≤ ∑' n : ℕ, ev₁ n * ⟪b₁ n, toL2 φH2⟫_ℝ ^ 2 :=
      tsum_nonneg fun n ↦ mul_nonneg (hge.trans (hm₁ (Nat.zero_le n))) (sq_nonneg _)
    linarith
  have hev1_1_nn : 0 ≤ ev₁ 1 := by
    by_contra hlt; push Not at hlt
    linarith [neg_inertia_le_one_of_pair hq1_c hq1_p
      (by rw [hb₁ 0, real_inner_self_eq_norm_sq, b₁.orthonormal.1 0, one_pow])
      (by rw [hb₁ 1, real_inner_self_eq_norm_sq, b₁.orthonormal.1 1, one_pow])
      (by rw [hb₁ 0, hb₁ 1]; exact b₁.orthonormal.2 Nat.zero_ne_one) (he₁' 0) (he₁' 1) hev1_0
      ((weightFunctional1 hα hφ_c2.continuous).comp (toLower (by omega : 1 ≤ 2)).toLinearMap)
      fun a b hℓ ↦ by
        rw [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, weightFunctional1_apply] at hℓ
        rw [hillOpGen_apply, ← hillOp1_apply (hα := hα) (hφ_cont := hφ_c2.continuous)
          (hφ_per := hφ_per), ← hillForm1_toLower_eq_inner hα φ hφ_c2.continuous hφ_per]
        refine hcodim _ ?_ hℓ
        rw [val_toLower, ← mem_evenL2Submodule_iff, val_add, val_smul, val_smul]
        exact Submodule.add_mem _ (Submodule.smul_mem _ a ((mem_evenL2Submodule_iff _).2
          (hev1_neg_ev 0 hev1_0))) (Submodule.smul_mem _ b ((mem_evenL2Submodule_iff _).2
          (hev1_neg_ev 1 hlt)))]
  have hev1_1 : ev₁ 1 = 0 := by
    obtain ⟨n, hn⟩ := exists_eigval_eq_zero_of_ker hq1_c hq1_p LinearIsometry.id b₁ ev₁ e₁ hb₁ he₁'
      hφ'_ne rfl (by
        simpa only [hillOp1_apply, ← hillOpGen_apply] using
          (hker1 φ'H2).2 ⟨1, (one_smul ℝ φ'H2).symm⟩)
    exact le_antisymm ((hm₁ (Nat.one_le_iff_ne_zero.2 fun h0 ↦ by rw [h0] at hn; linarith)).trans
      hn.le) hev1_1_nn
  have hev2_0 : ev₂ 0 = 0 := by
    have hnn := hL2_nn (e₂ 0)
    rw [hillOp2_apply, he₂ 0, inner_smul_left, conj_trivial, hb₂ 0, real_inner_self_eq_norm_sq,
      b₂.orthonormal.1 0, one_pow, mul_one] at hnn
    obtain ⟨n, hn⟩ := exists_eigval_eq_zero_of_ker hq2_c hq2_p LinearIsometry.id b₂ ev₂ e₂ hb₂ he₂'
      hφ_ne rfl (by
        simpa only [hillOp2_apply, ← hillOpGen_apply] using
          (hL2_ker φH2).2 ⟨1, (one_smul ℝ φH2).symm⟩)
    exact le_antisymm ((hm₂ (Nat.zero_le n)).trans hn.le) hnn
  refine ⟨b₁, ev₁, e₁, b₂, ev₂, e₂, hm₁, ht₁, hb₁, fun n ↦ by rw [hillOp1_apply, he₁ n], hev1_0,
    hev1_1, eigval_pos_of_simple_ker hq1_c hq1_p LinearIsometry.id b₁ ev₁ e₁ hm₁ hb₁ he₁' hev1_1
      (fun n hn ↦ (hker1 _).1 (by rwa [hillOp1_apply, ← hillOpGen_apply])), hker1,
    hm₂, ht₂, hb₂, fun n ↦ by rw [hillOp2_apply, he₂ n], hev2_0,
    eigval_pos_of_simple_ker hq2_c hq2_p LinearIsometry.id b₂ ev₂ e₂ hm₂ hb₂ he₂' hev2_0
      (fun n hn ↦ (hL2_ker _).1 (by rwa [hillOp2_apply, ← hillOpGen_apply])), hL2_ker,
    diagOpL_fst_eig hα hφ_c2.continuous hφ_per (by rw [hillOp1_apply, he₁ 0]), ?_, ?_⟩
  · intro uv; refine ⟨fun h0 ↦ ?_, ?_⟩
    · obtain ⟨c₁, hc₁⟩ := (hker1 _).1 (by
        have := congrArg WithLp.fst h0; rwa [diagOpL_fst] at this)
      obtain ⟨c₂, hc₂⟩ := (hL2_ker _).1 (by
        have := congrArg WithLp.snd h0; rwa [diagOpL_snd] at this)
      refine ⟨c₁, c₂, WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)⟩
      · change WithLp.fst uv = c₁ • φ'H2 + c₂ • 0; rw [smul_zero, add_zero, hc₁]
      · change WithLp.snd uv = c₁ • 0 + c₂ • φH2; rw [smul_zero, zero_add, hc₂]
    · rintro ⟨c₁, c₂, rfl⟩; apply WithLp.ofLp_injective 2; ext : 1
      · change WithLp.fst _ = 0; rw [diagOpL_fst]
        change hillOp1 L α ω hα φ hφ_c2.continuous hφ_per (c₁ • φ'H2 + c₂ • 0) = 0
        rw [smul_zero, add_zero]; exact (hker1 _).2 ⟨c₁, rfl⟩
      · change WithLp.snd _ = 0; rw [diagOpL_snd]
        change hillOp2 L α ω hα φ hφ_c2.continuous hφ_per (c₁ • 0 + c₂ • φH2) = 0
        rw [smul_zero, zero_add]; exact (hL2_ker _).2 ⟨c₂, rfl⟩
  · intro c₁ c₂ h0
    have h1 : c₁ • φ'H2 = 0 := by
      have := congrArg WithLp.fst h0
      change c₁ • φ'H2 + c₂ • (0 : H2Per L) = 0 at this; simpa using this
    have h2 : c₂ • φH2 = 0 := by
      have := congrArg WithLp.snd h0
      change c₁ • (0 : H2Per L) + c₂ • φH2 = 0 at this; simpa using this
    exact ⟨(smul_eq_zero.1 h1).resolve_right hφ'_ne, (smul_eq_zero.1 h2).resolve_right hφ_ne⟩

/-- **Small-$\omega$ constant-wave spectral counterexample to literal Proposition 3.1.**
For $0 < \omega < 4\pi^2 / (\alpha L^2)$, the positive constant solution $\varphi \equiv
\omega^{1/\alpha}$ has simple negative eigenvalue $-\alpha \omega < 0$ for `hillOp1`, trivial
kernel $\ker(\mathcal{L}_1) = \{0\}$, nonnegative `hillOp2` with 1-dimensional kernel
$\mathrm{span}\{\varphi\}$, and a simple (1-dimensional, not double) zero eigenvalue for
`diagOpL` spanned by $(0, \varphi)$. -/
theorem constant_wave_spectral_small_omega {L α ω : ℝ} [hL : Fact (0 < L)]
    (hα : 0 < α) (hω : 0 < ω) (hω_small : ω < 4 * Real.pi ^ 2 / (α * L ^ 2)) :
    let φ : ℝ → ℝ := fun _ ↦ ω ^ (1 / α)
    ∃ (hφ_sol : IsPeriodicWaveSol L α ω φ),
      let hφ_c2 := ((isPeriodicWaveSol_iff L α ω φ).1 hφ_sol).1
      let hφ_per := ((isPeriodicWaveSol_iff L α ω φ).1 hφ_sol).2.1
      let φH2 := ofContDiffPeriodicH2 φ hφ_c2 hφ_per
      (∀ x, 0 < φ x) ∧ (∀ x, φ (-x) = φ x) ∧ φH2 ≠ 0 ∧
      hillOp1 L α ω hα φ hφ_c2.continuous hφ_per φH2 = (-α * ω) • toL2 φH2 ∧
      (∀ u : H2Per L, hillOp1 L α ω hα φ hφ_c2.continuous hφ_per u = 0 → u = 0) ∧
      (∀ u : H2Per L, 0 ≤ ⟪hillOp2 L α ω hα φ hφ_c2.continuous hφ_per u, toL2 u⟫_ℝ) ∧
      (∀ u : H2Per L, hillOp2 L α ω hα φ hφ_c2.continuous hφ_per u = 0 ↔ ∃ c : ℝ, u = c • φH2) ∧
      (∀ uv : ProdH2Per L, diagOpL L α ω hα φ hφ_c2.continuous hφ_per uv = 0 ↔
        ∃ c : ℝ, uv = c • WithLp.toLp 2 ((0 : H2Per L), φH2)) := by
  let φ : ℝ → ℝ := fun _ ↦ ω ^ (1 / α)
  have hφ_pos (x : ℝ) : 0 < φ x := Real.rpow_pos_of_pos hω _
  have hpow : |ω ^ (1 / α)| ^ α = ω := by
    rw [abs_of_pos (Real.rpow_pos_of_pos hω _), ← Real.rpow_mul hω.le,
      one_div_mul_cancel hα.ne', Real.rpow_one]
  have hφ_sol : IsPeriodicWaveSol L α ω φ := (isPeriodicWaveSol_iff L α ω φ).2
    ⟨contDiff_const, fun _ ↦ rfl, fun _ ↦ by
      simp only [φ, deriv_const', neg_zero, zero_add, hpow, sub_self]⟩
  obtain ⟨hφ_c2, hφ_per, _⟩ := (isPeriodicWaveSol_iff L α ω φ).1 hφ_sol
  let φH2 := ofContDiffPeriodicH2 φ hφ_c2 hφ_per
  have hmul_const (u : L2Per L) : mulPotentialCLM L (potential1 α ω φ)
      (continuous_potential1 hα hφ_c2.continuous) (periodic_potential1 hφ_per) u =
      (-α * ω) • u := by
    apply Lp.ext
    filter_upwards [mulPotentialCLM_coeFn (continuous_potential1 (ω := ω) hα hφ_c2.continuous)
      (periodic_potential1 (α := α) (ω := ω) hφ_per) u, Lp.coeFn_smul (-α * ω) u] with z hm hs
    obtain ⟨x, rfl⟩ := exists_toTorus1_eq hL.out.ne' z
    rw [hm, hs, Pi.smul_apply, smul_eq_mul,
      liftPeriodicToTorus_toTorus1 hL.out.ne' _ (periodic_potential1 (α := α) (ω := ω) hφ_per) x]
    simp only [potential1_apply, φ, hpow]; ring
  have hφ_eig : hillOp1 L α ω hα φ hφ_c2.continuous hφ_per φH2 = (-α * ω) • toL2 φH2 := by
    rw [hillOp1_apply, ← hillOpGen_apply]
    exact hillOpGen_ofContDiffPeriodicH2_eq_smul (continuous_potential1 hα hφ_c2.continuous)
      (periodic_potential1 hφ_per) φ hφ_c2 hφ_per fun _ ↦ by
        simp only [φ, deriv_const', neg_zero, zero_add, potential1_apply, hpow]; ring
  have hker1 (u : H2Per L) (h0 : hillOp1 L α ω hα φ hφ_c2.continuous hφ_per u = 0) : u = 0 := by
    rw [hillOp1_apply, hmul_const] at h0
    have hlap : (periodicLaplacianL 1 L 0 u).val = (-α * ω) • u.val := by
      simpa [toL2_apply] using congrArg Neg.neg (eq_neg_of_add_eq_zero_left h0)
    have hfreq_ne (k : Fin 1 → ℤ) : periodicFreqSq L k - α * ω ≠ 0 := by
      by_cases hk : k 0 = 0
      · rw [periodicFreqSq_def, Fin.sum_univ_one, hk]; simp [hα.ne', hω.ne']
      · have hk1 : (1 : ℝ) ≤ (k 0 : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ |(k 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hk
          nlinarith [sq_abs (k 0 : ℝ)]
        have hlt : α * ω < 4 * Real.pi ^ 2 / L ^ 2 := by
          have h1 := mul_lt_mul_of_pos_left hω_small hα
          rwa [show α * (4 * Real.pi ^ 2 / (α * L ^ 2)) = 4 * Real.pi ^ 2 / L ^ 2 by
            field_simp [hα.ne', hL.out.ne']] at h1
        have hge : 4 * Real.pi ^ 2 / L ^ 2 ≤ periodicFreqSq L k := by
          rw [periodicFreqSq_def, Fin.sum_univ_one,
            show (2 * Real.pi * (k 0 : ℝ) / L) ^ 2 = (4 * Real.pi ^ 2 / L ^ 2) * (k 0 : ℝ) ^ 2 by
              ring]
          nlinarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg Real.pi))
            (sq_nonneg L)]
        linarith
    have hcoeff0 (k : Fin 1 → ℤ) : torusCosCoeff u.val k = 0 ∧ torusSinCoeff u.val k = 0 := by
      have hc := torusCosCoeff_periodicLaplacianL u k
      have hs := torusSinCoeff_periodicLaplacianL u k
      rw [hlap, torusCosCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL.out).1
        (Lp.coeFn_smul (-α * ω) u.val)) k, torusCosCoeff_smul, smul_eq_mul] at hc
      rw [hlap, torusSinCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL.out).1
        (Lp.coeFn_smul (-α * ω) u.val)) k, torusSinCoeff_smul, smul_eq_mul] at hs
      exact ⟨(mul_eq_zero.1 (by linarith)).resolve_left (hfreq_ne k),
        (mul_eq_zero.1 (by linarith)).resolve_left (hfreq_ne k)⟩
    have hsum := hasSum_norm_sq_periodicBoxMeasure hL.out u.val
    have hz : (∑' k : Fin 1 → ℤ, L ^ 1 * (torusCosCoeff u.val k ^ 2 +
        torusSinCoeff u.val k ^ 2)) = 0 := by simp [hcoeff0]
    exact PeriodicSobolev.ext (by
      rw [val_zero]; exact norm_eq_zero.1 (sq_eq_zero_iff.1 (by linarith [hsum.tsum_eq])))
  obtain ⟨hL2_nn, hL2_ker⟩ := hillOp2_nonneg_and_ker_of_pos hα hφ_sol hφ_pos
  exact ⟨hφ_sol, hφ_pos, fun _ ↦ rfl,
    ofContDiffPeriodicH2_ne_zero_of_ne (x₀ := 0) hφ_c2 hφ_per (hφ_pos 0).ne',
    hφ_eig, hker1, hL2_nn, hL2_ker, fun uv ↦ diagOpL_ker_of_trivial_fst (P := fun _ ↦ True) hα
      hφ_c2.continuous hφ_per (fun _ ↦ trivial) (fun u _ ↦ hker1 u) (fun u _ ↦ hL2_ker u)
      trivial trivial⟩

end Papers.arxiv_2310_03467
