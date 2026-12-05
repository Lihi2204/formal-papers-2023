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
public import Papers.arxiv_2310_03467.EvenWaveSpectrum
public import Papers.arxiv_2310_03467.Existence
public import Papers.arxiv_2310_03467.HillCodimInertia
public import Papers.arxiv_2310_03467.HillSpectrum
public import Papers.arxiv_2310_03467.JacobiSturmPicone
public import Papers.arxiv_2310_03467.OddCutoffH1
public import Papers.arxiv_2310_03467.OddWaveSpectrum
public import Papers.arxiv_2310_03467.PeriodMonotonicity
public import Papers.arxiv_2310_03467.Regularity
public import Papers.arxiv_2310_03467.SchurInstability
public import Papers.arxiv_2310_03467.SmallOmegaConstantWave
public import Papers.arxiv_2310_03467.SobolevEmbedding
public import Papers.arxiv_2310_03467.WaveBifurcation
public import Papers.arxiv_2310_03467.WaveEvenSign
public import Papers.arxiv_2310_03467.WaveODE
public import Papers.arxiv_2310_03467.WaveOddSign

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Order.Northcott.Enumeration

/-!
# Transverse Instability of Periodic Standing Waves for the Generalized NLS (arXiv:2310.03467)

Main theorems (`main-teo-evensolution` / Theorem 1.1 and `main-teo-oddsolution` / Theorem 1.2)
and unconditional non-vacuity witnesses for:
Fabio Natali, Gabriel E. Bittencourt Moraes,
*Transverse instability of periodic standing waves for the generalized nonlinear Schrödinger
equation*, arXiv:2310.03467.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology UnitAddTorus
open PeriodicSobolev (toL2 toLower val_add val_smul val_toLower val_zero toL2_apply toL2_toLower)
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2310_03467

private theorem exists_diagOpL_hilbertBasis_sub {L α ω : ℝ} [Fact (0 < L)]
    (hα : 0 < α) (φ : ℝ → ℝ) (hφ_cont : Continuous φ) (hφ_per : Function.Periodic φ L)
    (P2 : H2Per L → Prop) (P2_zero : P2 0)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ι : H →ₗᵢ[ℝ] L2Per L)
    (b₁ : HilbertBasis ℕ ℝ H) (ev₁ : ℕ → ℝ) (e₁ : ℕ → H2Per L)
    (ht₁ : Tendsto ev₁ atTop atTop)
    (hp₁ : ∀ n, P2 (e₁ n)) (hb₁ : ∀ n, toL2 (e₁ n) = ι (b₁ n))
    (he₁ : ∀ n, hillOp1 L α ω hα φ hφ_cont hφ_per (e₁ n) = ev₁ n • toL2 (e₁ n))
    (hev1_0 : ev₁ 0 < 0) (hev1_1 : ∀ n, 1 ≤ n → 0 ≤ ev₁ n)
    (b₂ : HilbertBasis ℕ ℝ H) (ev₂ : ℕ → ℝ) (e₂ : ℕ → H2Per L)
    (ht₂ : Tendsto ev₂ atTop atTop)
    (hp₂ : ∀ n, P2 (e₂ n)) (hb₂ : ∀ n, toL2 (e₂ n) = ι (b₂ n))
    (he₂ : ∀ n, hillOp2 L α ω hα φ hφ_cont hφ_per (e₂ n) = ev₂ n • toL2 (e₂ n))
    (hev2_0 : ∀ n, 0 ≤ ev₂ n) :
    ∃ (basis : HilbertBasis ℕ ℝ (WithLp 2 (H × H)))
      (eigval : ℕ → ℝ) (eigvec : ℕ → ProdH2Per L),
      Monotone eigval ∧ Tendsto eigval atTop atTop ∧
      (∀ n, P2 (eigvec n).ofLp.1 ∧ P2 (eigvec n).ofLp.2) ∧
      (∀ n, toL2 (eigvec n).ofLp.1 = ι (basis n).ofLp.1 ∧
        toL2 (eigvec n).ofLp.2 = ι (basis n).ofLp.2) ∧
      (∀ n, transverseOpS L α ω hα φ hφ_cont hφ_per 0 (eigvec n) =
        eigval n • prodH2ToL2 L (eigvec n)) ∧
      eigval 0 < 0 ∧ (∀ n, 1 ≤ n → 0 ≤ eigval n) := by
  let raw_lam : ℕ → ℝ := fun n ↦
    match n with
    | 0 => ev₁ 0
    | n + 1 => if Even n then ev₂ (n / 2) else ev₁ (n / 2 + 1)
  let raw_vec : ℕ → ProdH2Per L := fun n ↦
    match n with
    | 0 => WithLp.toLp 2 (0, e₁ 0)
    | n + 1 =>
      if Even n then WithLp.toLp 2 (e₂ (n / 2), 0)
      else WithLp.toLp 2 (0, e₁ (n / 2 + 1))
  let raw' : ℕ → WithLp 2 (H × H) := fun n ↦
    match n with
    | 0 => WithLp.toLp 2 (0, b₁ 0)
    | n + 1 =>
      if Even n then WithLp.toLp 2 (b₂ (n / 2), 0)
      else WithLp.toLp 2 (0, b₁ (n / 2 + 1))
  have hb1_inner (i j : ℕ) : ⟪b₁ i, b₁ j⟫_ℝ = if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst hij; simp [b₁.orthonormal.1 i]
    · simp [hij, b₁.orthonormal.2 hij]
  have hb2_inner (i j : ℕ) : ⟪b₂ i, b₂ j⟫_ℝ = if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst hij; simp [b₂.orthonormal.1 i]
    · simp [hij, b₂.orthonormal.2 hij]
  have horth : Orthonormal ℝ raw' := by
    rw [orthonormal_iff_ite]; intro m n
    rcases m with _ | m <;> rcases n with _ | n
    · simp only [raw', WithLp.prod_inner_apply, inner_zero_left, zero_add, ↓reduceIte]
      exact hb1_inner 0 0
    · by_cases hn : Even n
      · simp [raw', hn, WithLp.prod_inner_apply]
      · simp only [raw', hn, ↓reduceIte, WithLp.prod_inner_apply, inner_zero_left, zero_add]
        exact hb1_inner 0 (n / 2 + 1)
    · by_cases hm : Even m
      · simp [raw', hm, WithLp.prod_inner_apply]
      · simp only [raw', hm, ↓reduceIte, WithLp.prod_inner_apply, inner_zero_left, zero_add]
        exact hb1_inner (m / 2 + 1) 0
    · by_cases hm : Even m <;> by_cases hn : Even n
      · simp only [raw', hm, hn, ↓reduceIte, WithLp.prod_inner_apply, inner_zero_right, add_zero,
          hb2_inner]
        congr 1; rcases hm with ⟨a, rfl⟩; rcases hn with ⟨c, rfl⟩
        exact propext ⟨by omega, by omega⟩
      · have hne : m ≠ n := fun h ↦ hn (h ▸ hm)
        simp [raw', hm, hn, hne, WithLp.prod_inner_apply]
      · have hne : m ≠ n := fun h ↦ hm (h ▸ hn)
        simp [raw', hm, hn, hne, WithLp.prod_inner_apply]
      · simp only [raw', hm, hn, ↓reduceIte, WithLp.prod_inner_apply, inner_zero_left, zero_add,
          hb1_inner]
        congr 1; rw [Nat.not_even_iff_odd] at hm hn
        rcases hm with ⟨a, rfl⟩; rcases hn with ⟨c, rfl⟩
        exact propext ⟨by omega, by omega⟩
  have hsp : (Submodule.span ℝ (Set.range raw'))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x hx; rw [Submodule.mem_orthogonal] at hx
    apply WithLp.ofLp_injective 2; refine Prod.ext ?_ ?_
    · rw [WithLp.ofLp_zero, Prod.fst_zero]; apply b₂.repr.injective; ext k
      rw [b₂.repr_apply_apply, map_zero, lp.coeFn_zero, Pi.zero_apply]
      have hev : Even (2 * k) := ⟨k, by omega⟩
      simpa [raw', hev, show 2 * k / 2 = k by omega, WithLp.prod_inner_apply] using
        hx _ (Submodule.subset_span ⟨2 * k + 1, rfl⟩)
    · rw [WithLp.ofLp_zero, Prod.snd_zero]; apply b₁.repr.injective; ext k
      rw [b₁.repr_apply_apply, map_zero, lp.coeFn_zero, Pi.zero_apply]
      rcases k with _ | k
      · simpa [raw', WithLp.prod_inner_apply] using hx _ (Submodule.subset_span ⟨0, rfl⟩)
      · have hodd : ¬ Even (2 * k + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨k, rfl⟩
        simpa [raw', hodd, show (2 * k + 1) / 2 + 1 = k + 1 by omega,
          WithLp.prod_inner_apply] using hx _ (Submodule.subset_span ⟨2 * k + 1 + 1, rfl⟩)
  let raw_basis := HilbertBasis.mkOfOrthogonalEqBot horth hsp
  have htend : Tendsto raw_lam atTop atTop := by
    rw [tendsto_atTop_atTop]; intro B
    obtain ⟨N1, hN1⟩ := (tendsto_atTop_atTop.1 ht₁) B
    obtain ⟨N2, hN2⟩ := (tendsto_atTop_atTop.1 ht₂) B
    refine ⟨2 * max N1 N2 + 2, fun n hn ↦ ?_⟩
    rcases n with _ | n
    · omega
    · dsimp only [raw_lam]; split_ifs
      · exact hN2 (n / 2) (by omega)
      · exact hN1 (n / 2 + 1) (by omega)
  have hfin_le : ∀ a : ℝ, {n : ℕ | raw_lam n ≤ a}.Finite := fun a ↦ by
    obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.1 htend) (a + 1)
    refine (Set.finite_lt_nat N).subset fun n hn ↦ by_contra fun hge ↦ ?_
    have hle := hN n (Nat.not_lt.1 hge); rw [Set.mem_ofPred_eq] at hn; linarith
  obtain ⟨σ, hmono⟩ := TauCeti.exists_equiv_monotone_comp_of_finite_setOf_le raw_lam hfin_le
  let basis : HilbertBasis ℕ ℝ (WithLp 2 (H × H)) :=
    HilbertBasis.mk (v := fun n ↦ raw_basis (σ n))
      (raw_basis.orthonormal.comp σ σ.injective)
      (by
        change ⊤ ≤ (Submodule.span ℝ (Set.range (raw_basis ∘ σ))).topologicalClosure
        rw [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
        exact raw_basis.dense_span.ge)
  have hσ_tend : Tendsto σ atTop atTop :=
    TauCeti.tendsto_comp_atTop_of_finite_setOf_le
      (fun a : ℕ ↦ (Set.finite_le_nat a).subset fun n hn ↦ by
        rw [Set.mem_ofPred_eq] at hn; exact hn) σ.injective (f := id)
  refine ⟨basis, raw_lam ∘ σ, raw_vec ∘ σ, hmono, htend.comp hσ_tend, fun n ↦ ?_,
    fun n ↦ ?_, fun n ↦ ?_, ?_, fun n hn ↦ ?_⟩
  · dsimp only [Function.comp_apply]
    rcases hσ : σ n with _ | k
    · exact ⟨P2_zero, hp₁ 0⟩
    · dsimp only [raw_vec]; split_ifs
      · exact ⟨hp₂ (k / 2), P2_zero⟩
      · exact ⟨P2_zero, hp₁ (k / 2 + 1)⟩
  · have hcoe : basis n = raw' (σ n) := by
      rw [HilbertBasis.coe_mk]
      exact congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot horth hsp) (σ n)
    rw [hcoe]
    dsimp only [Function.comp_apply]
    rcases hσ : σ n with _ | k
    · simp [raw_vec, raw', hb₁ 0]
    · dsimp only [raw_vec, raw']; split_ifs <;> simp [hb₁, hb₂]
  · apply WithLp.ofLp_injective 2; dsimp only [Function.comp_apply]
    rcases hσ : σ n with _ | k
    · simp only [raw_vec, raw_lam]
      refine Prod.ext ?_ ?_
      · simp [hillOp2_apply]
      · simp [he₁ 0]
    · simp only [raw_vec, raw_lam]; split_ifs <;> refine Prod.ext ?_ ?_
      · simp [he₂ (k / 2)]
      · simp [hillOp1_apply]
      · simp [hillOp2_apply]
      · simp [he₁ (k / 2 + 1)]
  · have hle : raw_lam (σ 0) ≤ raw_lam (σ (σ.symm 0)) := hmono (Nat.zero_le (σ.symm 0))
    rw [Equiv.apply_symm_apply] at hle
    exact lt_of_le_of_lt hle hev1_0
  · have hpos_raw : ∀ m ≥ 1, 0 ≤ raw_lam m := fun m hm ↦ by
      rcases m with _ | k
      · omega
      · dsimp only [raw_lam]; split_ifs
        · exact hev2_0 (k / 2)
        · exact hev1_1 (k / 2 + 1) (by omega)
    by_contra hlt; push Not at hlt
    have hlt' : raw_lam (σ n) < 0 := hlt
    have hσn0 : σ n = 0 := by_contra fun hne ↦ by
      linarith [hpos_raw (σ n) (Nat.pos_of_ne_zero hne)]
    have hlt0 : raw_lam (σ 0) < 0 := lt_of_le_of_lt (hmono (Nat.zero_le n)) hlt'
    have hσ00 : σ 0 = 0 := by_contra fun hne ↦ by
      linarith [hpos_raw (σ 0) (Nat.pos_of_ne_zero hne)]
    exact (by omega : 0 ≠ n) (σ.injective (hσ00.trans hσn0.symm))

/-- **(H0)–(H4) Verification for Even Positive Periodic Minimizers.**
For any `L > 0`, `α > 0`, and `ω > 4π² / (α L²)`, let `φ` be the positive even $C^2$ $L$-periodic
standing-wave minimizer of Proposition 2.1 (normalized level `τ_*`). Then `φ` has minimal
period `L` and satisfies all five Rousset–Tzvetkov spectral hypotheses **(H0)–(H4)** on
`ProdH2Per L`. -/
theorem even_wave_satisfies_H0_to_H4 {L α ω : ℝ} [hL : Fact (0 < L)]
    (hα : 0 < α) (hω : 0 < ω) (hcrit : 4 * Real.pi ^ 2 / (α * L ^ 2) < ω) :
    ∃ φ : ℝ → ℝ, ∃ hφ_c2 : ContDiff ℝ 2 φ, ∃ hφ_per : Function.Periodic φ L,
      IsPeriodicWaveSol L α ω φ ∧
      (∀ x : ℝ, φ (-x) = φ x) ∧
      (∀ x : ℝ, 0 < φ x) ∧
      HasMinimalPeriod φ L ∧
      SatisfiesH0 L α ω hα φ hφ_c2.continuous hφ_per ∧
      SatisfiesH1 L α ω hα φ hφ_c2.continuous hφ_per ∧
      SatisfiesH2 L α ω hα φ hφ_c2.continuous hφ_per ∧
      SatisfiesH3 L α ω hα φ hφ_c2.continuous hφ_per ∧
      SatisfiesH4 L α ω hα φ hφ_c2.continuous hφ_per := by
  let τs := (2 * infEvenEnergy L α ω 1) ^ ((α + 2) / α)
  obtain ⟨u, _, hu_mem, hu_min, _, hφ_sol, hφ_even, hφ_pos⟩ :=
    exists_real_even_minimizer_normalized (L := L) hα hω
  have hτs_pos : 0 < τs := (exists_even_minimizer_normalized (L := L) hα hω).1
  have h2_eq : 2 * infEvenEnergy L α ω τs = τs :=
    (exists_even_minimizer_normalized (L := L) hα hω).2.1
  have hnc : ∃ x y, eval1D u x ≠ eval1D u y :=
    real_even_minimizer_nonconstant_of_large_omega hα hω hτs_pos hcrit hu_mem hu_min
  have hminper : HasMinimalPeriod (eval1D u) L :=
    (real_even_minimizer_hasMinimalPeriod hα hω hτs_pos hu_mem hu_min hnc).1
  have hsec := even_minimizer_second_variation hα hω hτs_pos hu_mem hu_min h2_eq
  obtain ⟨hφ_c2, hφ_per, _⟩ := (isPeriodicWaveSol_iff L α ω (eval1D u)).1 hφ_sol
  obtain ⟨_, ev₁, e₁, b₂, ev₂, e₂, _, ht₁, hb₁, he₁, hev1_0, hev1_1, hev1_gt, _,
    _, ht₂, hb₂, he₂, hev2_0, hev2_gt, _, _, _, _⟩ :=
    proposition_3_1_spectral_even hα hω hφ_sol hφ_even hφ_pos hminper hsec.1
  obtain ⟨basis, eigval, eigvec, hm, ht, _, hL2, heig, heig0, heig1⟩ :=
    exists_diagOpL_hilbertBasis_sub hα (eval1D u) hφ_c2.continuous hφ_per
      (fun _ ↦ True) trivial (L2Per L) LinearIsometry.id
      _ ev₁ e₁ ht₁ (fun _ ↦ trivial) hb₁ he₁ hev1_0 (fun n hn ↦ by
        rcases eq_or_lt_of_le hn with rfl | hgt
        · exact hev1_1.symm.le
        · exact (hev1_gt n hgt).le)
      b₂ ev₂ e₂ ht₂ (fun _ ↦ trivial) hb₂ he₂ (fun n ↦ by
        rcases eq_or_lt_of_le (Nat.zero_le n) with h0 | hpos
        · rw [← h0, hev2_0]
        · exact (hev2_gt n hpos).le)
  refine ⟨eval1D u, hφ_c2, hφ_per, hφ_sol, hφ_even, hφ_pos, hminper,
    transverseOpS_satisfiesH0 L α ω hα _ hφ_c2.continuous hφ_per,
    lemma_4_1_coercivity_H1 L α ω hα _ hφ_c2.continuous hφ_per,
    transverseOpS_satisfiesH2 L α ω hα _ hφ_c2.continuous hφ_per,
    lemma_4_2_monotonicity_H3 L α ω hα _ hφ_c2.continuous hφ_per, ?_⟩
  rw [satisfiesH4_iff]
  refine ⟨basis, eigval, eigvec, hm, ht, fun n ↦ ?_, heig, heig0, heig1⟩
  apply WithLp.ofLp_injective 2
  refine Prod.ext ?_ ?_
  · simpa [prodH2ToL2_fst] using (hL2 n).1
  · simpa [prodH2ToL2_snd] using (hL2 n).2

/-- **Theorem 1.1 (`main-teo-evensolution`, `main.tex:303-305`): Transverse Instability of Positive
Even Periodic Standing Waves.**
Let $L > 0$ and $\alpha > 0$ be fixed, and let $\omega > 4\pi^2 / (\alpha L^2)$ so that the even
positive periodic standing-wave solution $\varphi$ of $-\varphi'' + \omega \varphi -
|\varphi|^\alpha \varphi = 0$ obtained from the constrained minimization problem \eqref{minP1}
has minimal period $L$. Then there exist $\lambda > 0$, $\kappa > 0$, and $w \in
\mathbb{H}^2_{\mathrm{per}}(\mathbb{T}_L) \setminus \{0\}$ solving the spectral problem
$\mathcal{S}(\kappa) w = \lambda J w$ of \eqref{L(k)A(k)}; in particular, $\varphi$ is
transversally unstable (`IsTransversallyUnstable`) and not transversally stable
(`¬ IsTransversallyStable`) in the sense of Definition 1.1 (`defi`). -/
theorem theorem_1_1_even_transverse_instability {L α ω : ℝ} [hL : Fact (0 < L)]
    (hα : 0 < α) (hω : 0 < ω) (hcrit : 4 * Real.pi ^ 2 / (α * L ^ 2) < ω) :
    ∃ φ : ℝ → ℝ, ∃ hφ_c2 : ContDiff ℝ 2 φ, ∃ hφ_per : Function.Periodic φ L,
      IsPeriodicWaveSol L α ω φ ∧
      (∀ x : ℝ, φ (-x) = φ x) ∧
      (∀ x : ℝ, 0 < φ x) ∧
      HasMinimalPeriod φ L ∧
      (∃ κ > 0, ∃ lam > 0, ∃ w : ProdH2Per L,
        w ≠ 0 ∧ SatisfiesRealSpectralProblem L α ω hα φ hφ_c2.continuous hφ_per κ lam w) ∧
      IsTransversallyUnstable L α ω hα φ hφ_c2.continuous hφ_per ∧
      ¬ IsTransversallyStable L α ω hα φ hφ_c2.continuous hφ_per := by
  let τs := (2 * infEvenEnergy L α ω 1) ^ ((α + 2) / α)
  obtain ⟨u, _, hu_mem, hu_min, _, hφ_sol, hφ_even, hφ_pos⟩ :=
    exists_real_even_minimizer_normalized (L := L) hα hω
  have hτs_pos : 0 < τs := (exists_even_minimizer_normalized (L := L) hα hω).1
  have h2_eq : 2 * infEvenEnergy L α ω τs = τs :=
    (exists_even_minimizer_normalized (L := L) hα hω).2.1
  have hnc : ∃ x y, eval1D u x ≠ eval1D u y :=
    real_even_minimizer_nonconstant_of_large_omega hα hω hτs_pos hcrit hu_mem hu_min
  have hminper : HasMinimalPeriod (eval1D u) L :=
    (real_even_minimizer_hasMinimalPeriod hα hω hτs_pos hu_mem hu_min hnc).1
  obtain ⟨hφ_c2, hφ_per, _⟩ := (isPeriodicWaveSol_iff L α ω (eval1D u)).1 hφ_sol
  have hL2_nn := (hillOp2_nonneg_and_ker_of_pos hα hφ_sol hφ_pos).1
  have hform2_nn : ∀ v : H1Per L,
      0 ≤ hillForm2 L α ω hα (eval1D u) hφ_c2.continuous hφ_per v v :=
    hillForm2_nonneg_of_op_nonneg hα (eval1D u) hφ_c2.continuous hφ_per hL2_nn
  have hneg_dir : ∃ ψ₀ : H1Per L,
      hillForm1 L α ω hα (eval1D u) hφ_c2.continuous hφ_per ψ₀ ψ₀ < 0 := by
    have hnorm : ∫ x in (0 : ℝ)..L, |eval1D u x| ^ (α + 2) = τs := by
      rw [← lpPowerIntegral_real_eq_integral]
      exact ((mem_evenConstraintSet_iff L α τs _).1 hu_mem).2.2
    exact ⟨_, (hillForm1_self_neg hα hτs_pos hφ_sol hnorm).2⟩
  obtain ⟨κ, hκ, lam, hlam, w, hw, hspec⟩ :=
    rousset_tzvetkov_instability_full L α ω hα (eval1D u) hφ_c2.continuous hφ_per
      hform2_nn hneg_dir
  obtain ⟨hunstab, hnstable⟩ := isTransversallyUnstable_of_real_eigenpair hκ hlam hw hspec
  exact ⟨eval1D u, hφ_c2, hφ_per, hφ_sol, hφ_even, hφ_pos, hminper,
    ⟨κ, hκ, lam, hlam, w, hw, hspec⟩, hunstab, hnstable⟩

/-- **(H0)–(H4) Verification for Odd Periodic Minimizers.**
For any `L > 0`, `α > 0`, and `ω > 0`, let `φ` be the odd $C^2$ $L$-periodic standing-wave
minimizer of Proposition 2.3 (normalized level `υ_*`), which is strictly positive on `(0, L/2)`
and has minimal period `L`. Then `φ` satisfies **(H0)–(H3)** on `ProdH2Per L` and **(H4)** on
the odd sector `ProdH2Per_odd L` (`SatisfiesH4Odd`). -/
theorem odd_wave_satisfies_H0_to_H4 {L α ω : ℝ} [hL : Fact (0 < L)]
    (hα : 0 < α) (hω : 0 < ω) :
    ∃ φ : ℝ → ℝ, ∃ hφ_c2 : ContDiff ℝ 2 φ, ∃ hφ_per : Function.Periodic φ L,
      IsPeriodicWaveSol L α ω φ ∧
      (∀ x : ℝ, φ (-x) = -φ x) ∧
      (∀ x ∈ Set.Ioo 0 (L / 2), 0 < φ x) ∧
      HasMinimalPeriod φ L ∧
      SatisfiesH0 L α ω hα φ hφ_c2.continuous hφ_per ∧
      SatisfiesH1 L α ω hα φ hφ_c2.continuous hφ_per ∧
      SatisfiesH2 L α ω hα φ hφ_c2.continuous hφ_per ∧
      SatisfiesH3 L α ω hα φ hφ_c2.continuous hφ_per ∧
      SatisfiesH4Odd L α ω hα φ hφ_c2.continuous hφ_per := by
  let υs := (2 * infOddEnergy L α ω 1) ^ ((α + 2) / α)
  obtain ⟨u, _, hu_mem, hu_min, _, hφ_sol, hφ_odd, hφ_pos, _, hminper⟩ :=
    exists_real_odd_minimizer_normalized (L := L) hα hω
  have hυs_pos : 0 < υs := (exists_odd_minimizer_normalized (L := L) hα hω).1
  have h2_eq : 2 * infOddEnergy L α ω υs = υs :=
    (exists_odd_minimizer_normalized (L := L) hα hω).2.1
  have hsec := odd_minimizer_second_variation hα hω hυs_pos hu_mem hu_min h2_eq
  obtain ⟨hφ_c2, hφ_per, _⟩ := (isPeriodicWaveSol_iff L α ω (eval1D u)).1 hφ_sol
  obtain ⟨b₁, ev₁, e₁, b₂, ev₂, e₂, _, ht₁, ho₁, hb₁, he₁, hev1_0, hev1_gt, _,
    _, ht₂, ho₂, hb₂, he₂, hev2_0, hev2_gt, _, _, _, _⟩ :=
    proposition_3_2_spectral_odd hα hφ_sol hφ_odd hφ_pos hsec.1
  obtain ⟨basis, eigval, eigvec, hm, ht, hodd, hL2, heig, heig0, heig1⟩ :=
    exists_diagOpL_hilbertBasis_sub hα (eval1D u) hφ_c2.continuous hφ_per
      (fun w ↦ w ∈ oddSubmodule L 2) (oddSubmodule L 2).zero_mem
      (oddL2Submodule L) (oddL2Submodule L).subtypeₗᵢ
      b₁ ev₁ e₁ ht₁ ho₁ hb₁ he₁ hev1_0 (fun n hn ↦ (hev1_gt n hn).le)
      b₂ ev₂ e₂ ht₂ ho₂ hb₂ he₂ (fun n ↦ by
        rcases eq_or_lt_of_le (Nat.zero_le n) with h0 | hpos
        · rw [← h0, hev2_0]
        · exact (hev2_gt n hpos).le)
  refine ⟨eval1D u, hφ_c2, hφ_per, hφ_sol, hφ_odd, hφ_pos, hminper,
    transverseOpS_satisfiesH0 L α ω hα _ hφ_c2.continuous hφ_per,
    lemma_4_1_coercivity_H1 L α ω hα _ hφ_c2.continuous hφ_per,
    transverseOpS_satisfiesH2 L α ω hα _ hφ_c2.continuous hφ_per,
    lemma_4_2_monotonicity_H3 L α ω hα _ hφ_c2.continuous hφ_per, ?_⟩
  rw [satisfiesH4Odd_iff]
  exact ⟨basis, eigval, eigvec, hm, ht, hodd, hL2, heig, heig0, heig1⟩

/-- **Theorem 1.2 (`main-teo-oddsolution`, `main.tex:307-309`, general real $\alpha > 0$):**
Let $L > 0$, $\alpha > 0$, and $\omega > 0$ be fixed, and let $\varphi$ be the odd sign-changing
periodic standing-wave solution of $-\varphi'' + \omega \varphi - |\varphi|^\alpha \varphi = 0$
obtained from the constrained minimization problem \eqref{minP2} (strictly positive on $(0, L/2)$
with minimal period $L$). Then there exist $\lambda > 0$, $\kappa > 0$, and $w \in
\mathbb{H}^2_{\mathrm{per,odd}}(\mathbb{T}_L) \setminus \{0\}$ solving
$\mathcal{S}(\kappa) w = \lambda J w$ of \eqref{L(k)A(k)}; in particular, $\varphi$ is
transversally unstable (`IsTransversallyUnstable`) and not transversally stable
(`¬ IsTransversallyStable`) in the sense of Definition 1.1 (`defi`). -/
theorem theorem_1_2_odd_transverse_instability_real {L α ω : ℝ} [hL : Fact (0 < L)]
    (hα : 0 < α) (hω : 0 < ω) :
    ∃ φ : ℝ → ℝ, ∃ hφ_c2 : ContDiff ℝ 2 φ, ∃ hφ_per : Function.Periodic φ L,
      IsPeriodicWaveSol L α ω φ ∧
      (∀ x : ℝ, φ (-x) = -φ x) ∧
      (∀ x ∈ Set.Ioo 0 (L / 2), 0 < φ x) ∧
      HasMinimalPeriod φ L ∧
      (∃ κ > 0, ∃ lam > 0, ∃ w : ProdH2Per L,
        w ≠ 0 ∧ IsOddL2 w.ofLp.1.val ∧ IsOddL2 w.ofLp.2.val ∧
        SatisfiesRealSpectralProblem L α ω hα φ hφ_c2.continuous hφ_per κ lam w) ∧
      IsTransversallyUnstable L α ω hα φ hφ_c2.continuous hφ_per ∧
      ¬ IsTransversallyStable L α ω hα φ hφ_c2.continuous hφ_per := by
  let υs := (2 * infOddEnergy L α ω 1) ^ ((α + 2) / α)
  obtain ⟨u, _, hu_mem, hu_min, _, hφ_sol, hφ_odd, hφ_pos, _, hminper⟩ :=
    exists_real_odd_minimizer_normalized (L := L) hα hω
  have hυs_pos : 0 < υs := (exists_odd_minimizer_normalized (L := L) hα hω).1
  obtain ⟨hφ_c2, hφ_per, _⟩ := (isPeriodicWaveSol_iff L α ω (eval1D u)).1 hφ_sol
  have hL2_odd_nn : ∀ v : H2Per L, IsOddL2 v.val →
      0 ≤ ⟪hillOp2 L α ω hα (eval1D u) hφ_c2.continuous hφ_per v, toL2 v⟫_ℝ := by
    have hspec2 := hillOp2_odd_nonneg_and_ker_of_pos_half hα hφ_sol hφ_odd hφ_pos
    have hq2_c := continuous_potential2 (ω := ω) hα hφ_c2.continuous
    have hq2_p := periodic_potential2 (α := α) (ω := ω) hφ_per
    have hq2_ev (x : ℝ) : potential2 α ω (eval1D u) (-x) = potential2 α ω (eval1D u) x := by
      simp only [potential2_apply, hφ_odd x, abs_neg]
    obtain ⟨b₂, ev₂, e₂, hm₂, _, ho₂, hb₂, he₂, _⟩ :=
      exists_hill_hilbertBasis_odd L hq2_c hq2_p hq2_ev
    have he₂' (n : ℕ) : hillOpGen hq2_c hq2_p (e₂ n) = ev₂ n • toL2 (e₂ n) := by
      rw [hillOpGen_apply]; exact he₂ n
    have hev2_nn (n : ℕ) : 0 ≤ ev₂ n :=
      hspec2.1 (ev₂ n) (e₂ n) ((mem_oddSubmodule_iff _).1 (ho₂ n))
        (eigvec_ne_zero_of_basis (oddL2Submodule L).subtypeₗᵢ b₂ (hb₂ n))
        (by rw [hillOp2_apply, he₂ n])
    intro v hv_odd
    let vH : oddL2Submodule L := ⟨toL2 v, (mem_oddL2Submodule_iff _).2 (by rwa [toL2_apply])⟩
    have hv_op_odd : hillOpGen hq2_c hq2_p v ∈ oddL2Submodule L := by
      rw [hillOpGen_apply]
      exact (oddL2Submodule L).add_mem ((mem_oddL2Submodule_iff _).2 (by
        rw [isOddL2_def]; intro k
        rw [torusCosCoeff_neg_periodic hL.out, toL2_apply, torusCosCoeff_periodicLaplacianL,
          (isOddL2_def v.val).1 hv_odd k]; ring)) (mulPotentialCLM_maps_odd hq2_c hq2_p hq2_ev vH.2)
    rw [hillOp2_apply, ← hillOpGen_apply,
      inner_hillOpGen_eq_tsum_eigval hq2_c hq2_p (oddL2Submodule L).subtypeₗᵢ
        b₂ ev₂ e₂ hb₂ he₂' v vH ⟨_, hv_op_odd⟩ rfl rfl]
    exact tsum_nonneg fun n ↦ mul_nonneg (hev2_nn n) (sq_nonneg _)
  have hform2_odd_nn : ∀ v : H1Per L, IsOddL2 v.val →
      0 ≤ hillForm2 L α ω hα (eval1D u) hφ_c2.continuous hφ_per v v :=
    hillForm2_odd_nonneg_of_op_nonneg hα (eval1D u) hφ_c2.continuous hφ_per hL2_odd_nn
  have hneg_dir : ∃ ψ₀ : H1Per L, IsOddL2 ψ₀.val ∧
      hillForm1 L α ω hα (eval1D u) hφ_c2.continuous hφ_per ψ₀ ψ₀ < 0 := by
    have hnorm : ∫ x in (0 : ℝ)..L, |eval1D u x| ^ (α + 2) = υs := by
      rw [← lpPowerIntegral_real_eq_integral]
      exact ((mem_oddConstraintSet_iff L α υs _).1 hu_mem).2.2
    refine ⟨_, ?_, (hillForm1_self_neg hα hυs_pos hφ_sol hnorm).2⟩
    have hlo := toLower_ofContDiffPeriodicH2 (eval1D u) hφ_c2 hφ_per
    rw [← hlo, val_toLower]
    exact isOddL2_ofContDiffPeriodicH2 hφ_c2 hφ_per hφ_odd
  obtain ⟨κ, hκ, lam, hlam, w, hw, hw1_odd, hw2_odd, hspec⟩ :=
    rousset_tzvetkov_instability_odd L α ω hα (eval1D u) hφ_c2.continuous hφ_per
      (fun x ↦ by rw [hφ_odd x, abs_neg]) hform2_odd_nn hneg_dir
  obtain ⟨hunstab, hnstable⟩ := isTransversallyUnstable_of_real_eigenpair hκ hlam hw hspec
  exact ⟨eval1D u, hφ_c2, hφ_per, hφ_sol, hφ_odd, hφ_pos, hminper,
    ⟨κ, hκ, lam, hlam, w, hw, hw1_odd, hw2_odd, hspec⟩, hunstab, hnstable⟩

/-- **Theorem 1.2 (`main-teo-oddsolution`, `main.tex:307-309`):**
Let $L > 0$ and let $\alpha = 2k > 0$ be a positive even integer. Let $\varphi$ be the odd
sign-changing periodic standing-wave solution of $-\varphi'' + \omega \varphi - \varphi^{\alpha+1}
= 0$ obtained from the constrained minimization problem \eqref{minP2}. Then there exist
$\lambda > 0$, $\kappa > 0$, and $w \in \mathbb{H}^2_{\mathrm{per,odd}}(\mathbb{T}_L) \setminus
\{0\}$ solving $\mathcal{S}(\kappa) w = \lambda J w$ of \eqref{L(k)A(k)}; in particular,
$\varphi$ is transversally unstable (`IsTransversallyUnstable`) and not transversally stable
(`¬ IsTransversallyStable`) in the sense of Definition 1.1 (`defi`). -/
theorem theorem_1_2_odd_transverse_instability {L : ℝ} [Fact (0 < L)]
    (k : ℕ) (hk : 0 < k) {ω : ℝ} (hω : 0 < ω) :
    have hα : (0 : ℝ) < (2 * k : ℝ) := by exact_mod_cast (by omega : 0 < 2 * k)
    ∃ φ : ℝ → ℝ, ∃ hφ_c2 : ContDiff ℝ 2 φ, ∃ hφ_per : Function.Periodic φ L,
      IsPeriodicWaveSol L (2 * k : ℝ) ω φ ∧
      (∀ x : ℝ, φ (-x) = -φ x) ∧
      (∀ x ∈ Set.Ioo 0 (L / 2), 0 < φ x) ∧
      HasMinimalPeriod φ L ∧
      (∃ κ > 0, ∃ lam > 0, ∃ w : ProdH2Per L,
        w ≠ 0 ∧ IsOddL2 w.ofLp.1.val ∧ IsOddL2 w.ofLp.2.val ∧
        SatisfiesRealSpectralProblem L (2 * k : ℝ) ω hα φ hφ_c2.continuous hφ_per κ lam w) ∧
      IsTransversallyUnstable L (2 * k : ℝ) ω hα φ hφ_c2.continuous hφ_per ∧
      ¬ IsTransversallyStable L (2 * k : ℝ) ω hα φ hφ_c2.continuous hφ_per := by
  have hα : (0 : ℝ) < (2 * k : ℝ) := by exact_mod_cast (by omega : 0 < 2 * k)
  exact theorem_1_2_odd_transverse_instability_real hα hω

/-- **Non-Vacuity Witness for Theorems 1.1 and 1.2.**
Instantiates all standing hypotheses (`L = 2π`, `α = 2 = 2 * 1`, `ω = 2 > 1/2`)
with zero unproved axioms or hypotheses, proving simultaneously that both
`theorem_1_1_even_transverse_instability` and `theorem_1_2_odd_transverse_instability`
are non-vacuous and inhabited by genuine non-constant periodic standing waves. -/
theorem nonvacuity_even_and_odd_transverse_instability :
    let L : ℝ := 2 * Real.pi
    have : Fact (0 < L) := ⟨by positivity⟩
    let α : ℝ := 2
    let ω : ℝ := 2
    have hα : 0 < α := by norm_num
    (∃ φ : ℝ → ℝ, ∃ hφ_c2 : ContDiff ℝ 2 φ, ∃ hφ_per : Function.Periodic φ L,
      IsPeriodicWaveSol L α ω φ ∧ (∀ x : ℝ, φ (-x) = φ x) ∧ (∀ x : ℝ, 0 < φ x) ∧
      HasMinimalPeriod φ L ∧
      IsTransversallyUnstable L α ω hα φ hφ_c2.continuous hφ_per ∧
      ¬ IsTransversallyStable L α ω hα φ hφ_c2.continuous hφ_per) ∧
    (∃ ψ : ℝ → ℝ, ∃ hψ_c2 : ContDiff ℝ 2 ψ, ∃ hψ_per : Function.Periodic ψ L,
      IsPeriodicWaveSol L α ω ψ ∧ (∀ x : ℝ, ψ (-x) = -ψ x) ∧
      (∀ x ∈ Set.Ioo 0 (L / 2), 0 < ψ x) ∧ HasMinimalPeriod ψ L ∧
      IsTransversallyUnstable L α ω hα ψ hψ_c2.continuous hψ_per ∧
      ¬ IsTransversallyStable L α ω hα ψ hψ_c2.continuous hψ_per) := by
  have hL : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hα : (0 : ℝ) < 2 := by norm_num
  have hω : (0 : ℝ) < 2 := by norm_num
  have hcrit : 4 * Real.pi ^ 2 / (2 * (2 * Real.pi) ^ 2) < 2 := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have heq : 4 * Real.pi ^ 2 / (2 * (2 * Real.pi) ^ 2) = 1 / 2 := by
      field_simp [hpi]; ring
    rw [heq]; norm_num
  obtain ⟨φ, hφ_c2, hφ_per, hφ_sol, hφ_even, hφ_pos, hφ_min, _, hφ_u, hφ_ns⟩ :=
    theorem_1_1_even_transverse_instability (L := 2 * Real.pi) hα hω hcrit
  obtain ⟨ψ, hψ_c2, hψ_per, hψ_sol, hψ_odd, hψ_pos, hψ_min, _, hψ_u, hψ_ns⟩ :=
    theorem_1_2_odd_transverse_instability (L := 2 * Real.pi) 1 one_pos hω
  have h2eq : (2 * ((1 : ℕ) : ℝ)) = 2 := by norm_num
  simp only [h2eq] at hψ_sol hψ_u hψ_ns
  exact ⟨⟨φ, hφ_c2, hφ_per, hφ_sol, hφ_even, hφ_pos, hφ_min, hφ_u, hφ_ns⟩,
    ⟨ψ, hψ_c2, hψ_per, hψ_sol, hψ_odd, hψ_pos, hψ_min, hψ_u, hψ_ns⟩⟩

end Papers.arxiv_2310_03467

end
