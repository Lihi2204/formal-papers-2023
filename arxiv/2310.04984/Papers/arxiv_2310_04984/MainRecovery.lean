module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Berk, Simone Brugiapaglia, Yaniv
   Plan, Matthew Scott, Xia Sheng, Ozgur Yilmaz, "Model-adapted Fourier sampling for generative
   compressed sensing", arXiv:2310.04984 (v2), https://arxiv.org/abs/2310.04984. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04984.SubspaceConcentration

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Main Nonuniform and Model-Adapted Fourier Recovery Theorems

Formalizes the main theorems of Berk, Brugiapaglia, Plan, Scott, Sheng, and Yilmaz
(`arXiv:2310.04984v2`):

- **Union-bound RIP concentration on $\Delta(\mathrm{range}(G) - \mathrm{range}(G))$**:
  `subsampled_precond_expansion_rip`, combining the finite subspace covering of
  $\Delta(\mathrm{range}(G) - \mathrm{range}(G))$ with the single-subspace RIP tail bound.
- **Generalized Main Result (Theorem C.1)**: `generative_nonuniform_recovery`, establishing
  high-probability signal recovery from $m \ge C \mu_{\mathcal{T}}(F, \boldsymbol{p})^2
  (k d \log(n / k) + \log(2 / \varepsilon))$ nonuniformly subsampled unitary measurements with
  explicit constant $C = 810$.
- **Main Result / Coherence-Adapted Sampling (Theorem 2.1 and second part of Theorem C.1)**:
  `generative_nonuniform_recovery_adapted` and `canonical_adapted_recovery`, showing that the
  coherence-adapted distribution $p_j^* = \alpha_j^2 / \|\boldsymbol{\alpha}\|_2^2$ reduces the
  sample complexity to
  $m \ge C \|\boldsymbol{\alpha}\|_2^2 (k d \log(n / k) + \log(2 / \varepsilon))$.
- **Uniform-Sampling Special Case (`supp.tex` Remark 3)**: `subsampledCoherenceReal_uniformProb_sq`
  and `uniform_sampling_recovery_corollary`, recovering the $n \|\boldsymbol{\alpha}\|_\infty^2$
  bound as a corollary.
- **Formalization Notes Counterexamples and Joint Non-Vacuity Witness**:
  `erratum_recovery_without_prior_membership_counterexample`,
  `erratum_subsampled_preconditioner_repeated_row_counterexample`, and `joint_nonvacuity_example`.

## Main declarations

- `Papers.arxiv_2310_04984.subsampled_precond_expansion_rip`: high-probability RIP of
  $\frac{1}{\sqrt{m}} S D F$ on $\Delta(\mathrm{range}(G) - \mathrm{range}(G))$.
- `Papers.arxiv_2310_04984.generative_nonuniform_recovery`: Theorem C.1 (generalized nonuniform
  recovery guarantee for arbitrary $\boldsymbol{p} \in \Delta^{n-1}$).
- `Papers.arxiv_2310_04984.generative_nonuniform_recovery_adapted`: Theorem 2.1 and second part
  of Theorem C.1 (model-adapted sampling probability $\boldsymbol{p}^*$).
- `Papers.arxiv_2310_04984.canonical_adapted_recovery`: specialization to the canonical product
  sampling space `samplingMeasure`.
- `Papers.arxiv_2310_04984.uniform_sampling_recovery_corollary`: Remark 3 (uniform sampling
  corollary with complexity $n \|\boldsymbol{\alpha}\|_\infty^2$).
- `Papers.arxiv_2310_04984.erratum_recovery_without_prior_membership_counterexample` and
  `Papers.arxiv_2310_04984.erratum_subsampled_preconditioner_repeated_row_counterexample`:
  compiling counterexamples documenting the two compiled source discrepancies (see
  `README.md#formalization-notes`).
- `Papers.arxiv_2310_04984.joint_nonvacuity_example`: joint inhabitation of all main-theorem
  hypotheses on `exampleGenerativeNetwork`.

## Source correspondence

- `ms.tex`: Theorem 2.1, Statement 2.1, and Remark 1.
- `supp.tex`: Theorem C.1 and Remark 3.
-/

public section

open scoped ENNReal Pointwise Matrix

namespace Papers.arxiv_2310_04984

open MeasureTheory ProbabilityTheory

/-! ### 1. Submodule coherence monotonicity, union bound, and sample-complexity arithmetic -/

section Helpers

private lemma localCoherence_submodule_le {n : ℕ}
    {T : Set (EuclideanSpace ℝ (Fin n))}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hV : (V : Set (EuclideanSpace ℝ (Fin n))) ⊆ piecewiseLinearExpansion T)
    (φ : EuclideanSpace ℂ (Fin n)) :
    localCoherence (V : Set (EuclideanSpace ℝ (Fin n))) φ ≤ localCoherence T φ := by
  rw [localCoherence_def]
  refine Real.sSup_le (fun r hr ↦ ?_) (localCoherence_nonneg T φ)
  rcases hr with ⟨x, hxV, hx1, rfl⟩
  rw [piecewiseLinearExpansion_submodule] at hxV
  exact norm_inner_le_localCoherence φ (hV hxV) hx1

private lemma subsampledCoherence_submodule_le {n : ℕ}
    {T : Set (EuclideanSpace ℝ (Fin n))}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin n))}
    (hV : (V : Set (EuclideanSpace ℝ (Fin n))) ⊆ piecewiseLinearExpansion T)
    (F : Matrix (Fin n) (Fin n) ℂ) (p : Fin n → ℝ) :
    subsampledCoherence (V : Set (EuclideanSpace ℝ (Fin n))) F p ≤
      subsampledCoherence T F p := by
  rw [subsampledCoherence_def, subsampledCoherence_def]
  refine Finset.sup_le fun j _ ↦ ?_
  have hcoh : coherenceVec (V : Set (EuclideanSpace ℝ (Fin n))) F j ≤ coherenceVec T F j := by
    rw [coherenceVec_apply, coherenceVec_apply]
    exact localCoherence_submodule_le hV (unitaryRow F j)
  exact (ENNReal.div_le_div_right (ENNReal.ofReal_le_ofReal hcoh) _).trans
    (Finset.le_sup
      (f := fun k ↦ ENNReal.ofReal (coherenceVec T F k) / ENNReal.ofReal (Real.sqrt (p k)))
      (Finset.mem_univ j))

private lemma hasRIPOn_biUnion {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (S : Finset (Submodule ℝ (EuclideanSpace ℝ (Fin n))))
    {T : Set (EuclideanSpace ℝ (Fin n))}
    (hcov : T = ⋃ V ∈ S, (V : Set (EuclideanSpace ℝ (Fin n))))
    {δ : ℝ} (hRIP : ∀ V ∈ S, HasRIPOn A (V : Set (EuclideanSpace ℝ (Fin n))) δ) :
    HasRIPOn A T δ := by
  rw [hasRIPOn_def]
  intro u hu hu1
  rw [hcov] at hu
  rcases Set.mem_iUnion₂.mp hu with ⟨V, hV, huV⟩
  exact (hasRIPOn_def A (V : Set (EuclideanSpace ℝ (Fin n))) δ).mp (hRIP V hV) u huV hu1

private lemma precondDiag_eq_diagonal {n : ℕ} (p : Fin n → ℝ) :
    precondDiag p = Matrix.diagonal fun j ↦ precondDiag p j j := by
  ext i j
  rw [precondDiag_def]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [Matrix.diagonal_apply_ne _ hij]

private lemma log_eight_mul_le {k d n : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d) (hkn : 2 * k ≤ n) :
    Real.log (8 * (k : ℝ)) ≤ 3 * (k : ℝ) * (d : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hratio_ge : (2 : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos]
    exact_mod_cast hkn
  have hk_lt_pow : k < 2 ^ k := Nat.lt_two_pow_self
  have h8k_le_nat : 8 * k ≤ 2 ^ (3 * k) := by
    have h1 : 8 * k ≤ 2 ^ (k + 3) := by
      rw [pow_add]
      have h23 : 2 ^ 3 = 8 := by norm_num
      omega
    have h2 : 2 ^ (k + 3) ≤ 2 ^ (3 * k) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    exact h1.trans h2
  have h3k_le : 3 * k ≤ 3 * k * d := Nat.le_mul_of_pos_right _ hd
  have hpow_nat : 8 * k ≤ 2 ^ (3 * k * d) :=
    h8k_le_nat.trans (Nat.pow_le_pow_right (by omega) h3k_le)
  have hpow_real : 8 * (k : ℝ) ≤ ((n : ℝ) / (k : ℝ)) ^ (3 * k * d) := by
    have hcast : (8 * (k : ℝ)) ≤ (2 : ℝ) ^ (3 * k * d) := by exact_mod_cast hpow_nat
    exact hcast.trans (pow_le_pow_left₀ (by norm_num) hratio_ge _)
  have hlog := Real.log_le_log (by positivity : 0 < 8 * (k : ℝ)) hpow_real
  rw [Real.log_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at hlog
  exact hlog

private lemma exp_union_bound_le {L m μ ε : ℝ} (hε0 : 0 < ε) (hε2 : ε ≤ 2)
    (hμ : 1 ≤ μ) (hm : 810 * μ ^ 2 * (L / 15 + Real.log (2 / ε)) ≤ m) :
    Real.exp (L - m / (54 * μ ^ 2)) ≤ ε := by
  have hμ_sq : 1 ≤ μ ^ 2 := by nlinarith
  have h54_pos : 0 < 54 * μ ^ 2 := by positivity
  have h2e_ge1 : 1 ≤ 2 / ε := (one_le_div hε0).mpr hε2
  have hlog2e_nonneg : 0 ≤ Real.log (2 / ε) := Real.log_nonneg h2e_ge1
  have hlog1e_le : Real.log (1 / ε) ≤ Real.log (2 / ε) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by norm_num) hε0.le)
  have hstep1 : 54 * μ ^ 2 * (L + Real.log (1 / ε)) ≤ m := by
    calc 54 * μ ^ 2 * (L + Real.log (1 / ε))
      _ ≤ 54 * μ ^ 2 * (L + 15 * Real.log (2 / ε)) := by
          refine mul_le_mul_of_nonneg_left ?_ h54_pos.le
          linarith
      _ = 810 * μ ^ 2 * (L / 15 + Real.log (2 / ε)) := by ring
      _ ≤ m := hm
  have hstep2 : L + Real.log (1 / ε) ≤ m / (54 * μ ^ 2) :=
    (le_div_iff₀ h54_pos).mpr (by linarith)
  have hlog_inv : Real.log (1 / ε) = -Real.log ε := by
    rw [one_div, Real.log_inv]
  have hexp_arg : L - m / (54 * μ ^ 2) ≤ Real.log ε := by linarith
  exact (Real.exp_le_exp.mpr hexp_arg).trans_eq (Real.exp_log hε0)

private lemma one_le_m_of_hm_bound {k d n m : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d)
    (hkn : 2 * k ≤ n) {μ ε : ℝ} (hμ : 1 ≤ μ) (hε0 : 0 < ε) (hε2 : ε ≤ 2)
    (hm_bound : 810 * μ ^ 2 * ((k : ℝ) * (d : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) +
      Real.log (2 / ε)) ≤ (m : ℝ)) :
    1 ≤ m := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hnk_ge2 : (2 : ℝ) ≤ (n : ℝ) / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos]
    exact_mod_cast hkn
  have hlog_nk : (1 / 2 : ℝ) ≤ Real.log ((n : ℝ) / (k : ℝ)) := by
    have h1 : Real.log 2 ≤ Real.log ((n : ℝ) / (k : ℝ)) :=
      Real.log_le_log (by norm_num) hnk_ge2
    linarith [Real.log_two_gt_d9]
  have hlog_2e : 0 ≤ Real.log (2 / ε) := Real.log_nonneg ((one_le_div hε0).mpr hε2)
  have hμ_sq : 1 ≤ μ ^ 2 := by nlinarith
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by
    have hkd : (1 : ℝ) ≤ (k : ℝ) * (d : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) := by
      have h1 : (2 : ℝ) ≤ (k : ℝ) * (d : ℝ) := by nlinarith
      nlinarith
    have hbr : (1 : ℝ) ≤ (k : ℝ) * (d : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) + Real.log (2 / ε) := by
      linarith
    have h810 : (810 : ℝ) ≤ 810 * μ ^ 2 *
        ((k : ℝ) * (d : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) + Real.log (2 / ε)) := by
      nlinarith
    linarith
  exact_mod_cast hm_real

end Helpers

/-! ### 2. High-probability RIP on `Δ(range(G) - range(G))` -/

section ExpansionRIP

/-- **High-probability RIP on the piecewise linear expansion**: for a $(k, d, n)$-generative
network $G$ with $2 k \le n$, a unitary matrix $F \in \mathbb{C}^{n \times n}$, a sampling matrix
$S \in \mathbb{R}^{m \times n}$ with probability vector $\boldsymbol{p} \in \Delta^{n-1}$ and
finite subsampled coherence $\mu = \mu_{\mathcal{T}}(F, \boldsymbol{p})$
($\mathcal{T} = \mathrm{range}(G) - \mathrm{range}(G)$), and $\varepsilon > 0$, if
$$m \ge 810\,\mu^2 \left(k d \log\!\left(\frac{n}{k}\right) + \log\!\left(\frac{2}{\varepsilon}
\right)\right),$$
then $\frac{1}{\sqrt{m}} S D F$ satisfies the RIP with constant $1/3$ on $\Delta(\mathcal{T})$
with probability at least $1 - \varepsilon$. -/
theorem subsampled_precond_expansion_rip {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k d n m : ℕ}
    (G : GenerativeNetwork k d n) (hkn : 2 * k ≤ n)
    (F : Matrix (Fin n) (Fin n) ℂ) (hF : F ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (S : Ω → Matrix (Fin m) (Fin n) ℝ) (p : Fin n → ℝ)
    (hS_meas : AEMeasurable S P) (hS : IsSamplingMatrix P S p)
    (hp_fin : subsampledCoherence G.diffCone F p ≠ ⊤)
    {ε : ℝ} (hε0 : 0 < ε)
    (hm_bound : 810 * (subsampledCoherenceReal G.diffCone F p) ^ 2 *
      ((k : ℝ) * (d : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) + Real.log (2 / ε)) ≤ (m : ℝ)) :
    P.real {s | ¬ HasRIPOn (((Real.sqrt (m : ℝ))⁻¹ : ℂ) •
      (realMatToComplex (S s) * realMatToComplex (precondDiag p) * F))
      (piecewiseLinearExpansion G.diffCone) (1 / 3)} ≤ ε := by
  by_cases hε_ge : 1 ≤ ε
  · exact measureReal_le_one.trans hε_ge
  have hε2 : ε ≤ 2 := by linarith
  by_cases hne : ∃ x ∈ piecewiseLinearExpansion G.diffCone, x ≠ 0
  · obtain ⟨hp_simplex, _, _⟩ := (isSamplingMatrix_def P S p).mp hS
    set μ := subsampledCoherenceReal G.diffCone F p
    have hμ_ge1_enn : 1 ≤ subsampledCoherence G.diffCone F p :=
      one_le_subsampledCoherence hF hp_simplex hne
    have hμ_ge1 : 1 ≤ μ := by
      have h1 := ENNReal.toReal_mono hp_fin hμ_ge1_enn
      rw [ENNReal.toReal_one, ← subsampledCoherenceReal_def] at h1
      exact h1
    have hμ_pos : 0 < μ := by linarith
    have hμ_sq_pos : 0 < μ ^ 2 := by positivity
    have hd : 1 ≤ d := by
      by_contra hd0
      have hd_zero : d = 0 := by omega
      subst hd_zero
      have hkn_eq : k = n := G.dims_zero.symm.trans G.dims_last
      have hk2 := G.two_le_k
      omega
    have hm : 1 ≤ m := one_le_m_of_hm_bound G.two_le_k hd hkn hμ_ge1 hε0 hε2 hm_bound
    obtain ⟨S_sub, hS_pos, hScov, hSdim, hSlog⟩ :=
      G.exists_subspace_cover_expansion_undersampled hkn
    let BadSub : Submodule ℝ (EuclideanSpace ℝ (Fin n)) → Set Ω := fun V ↦
      {s | ¬ HasRIPOn (((Real.sqrt (m : ℝ))⁻¹ : ℂ) •
        (realMatToComplex (S s) * realMatToComplex (precondDiag p) * F))
        (V : Set (EuclideanSpace ℝ (Fin n))) (1 / 3)}
    let BadAll : Set Ω :=
      {s | ¬ HasRIPOn (((Real.sqrt (m : ℝ))⁻¹ : ℂ) •
        (realMatToComplex (S s) * realMatToComplex (precondDiag p) * F))
        (piecewiseLinearExpansion G.diffCone) (1 / 3)}
    have hsub_union : BadAll ⊆ ⋃ V ∈ S_sub, BadSub V := by
      intro s hs
      rw [Set.mem_ofPred_eq] at hs
      by_contra hnot
      rw [Set.mem_iUnion₂] at hnot
      push Not at hnot
      exact hs (hasRIPOn_biUnion _ S_sub hScov fun V hV ↦ by
        have hv := hnot V hV
        rw [Set.mem_ofPred_eq, not_not] at hv
        exact hv)
    have hsingle : ∀ V ∈ S_sub,
        P.real (BadSub V) ≤ 8 * (k : ℝ) * Real.exp (-(m : ℝ) / (54 * μ ^ 2)) := by
      intro V hV
      by_cases hV_bot : V = ⊥
      · have hemptyV : BadSub V = ∅ := by
          ext s
          rw [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not, hasRIPOn_def]
          intro u hu hu1
          rw [hV_bot, Submodule.bot_coe, Set.mem_singleton_iff] at hu
          rw [hu, norm_zero] at hu1
          norm_num at hu1
        change P.real (BadSub V) ≤ 8 * (k : ℝ) * Real.exp (-(m : ℝ) / (54 * μ ^ 2))
        rw [hemptyV, measureReal_empty]
        positivity
      · have hV_ne :
            ∃ x ∈ piecewiseLinearExpansion (V : Set (EuclideanSpace ℝ (Fin n))), x ≠ 0 := by
          obtain ⟨x, hxV, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV_bot
          exact ⟨x, subset_piecewiseLinearExpansion (fun _ hy c _ ↦ V.smul_mem c hy) hxV, hx0⟩
        have hV_sub : (V : Set (EuclideanSpace ℝ (Fin n))) ⊆
            piecewiseLinearExpansion G.diffCone := by
          rw [hScov]
          exact Set.subset_iUnion₂_of_subset V hV (Set.Subset.refl _)
        have hV_fin : subsampledCoherence (V : Set (EuclideanSpace ℝ (Fin n))) F p ≠ ⊤ :=
          ne_top_of_le_ne_top hp_fin (subsampledCoherence_submodule_le hV_sub F p)
        have hV_ge1_enn : 1 ≤ subsampledCoherence (V : Set (EuclideanSpace ℝ (Fin n))) F p :=
          one_le_subsampledCoherence hF hp_simplex hV_ne
        have hV_pos : 0 < subsampledCoherenceReal (V : Set (EuclideanSpace ℝ (Fin n))) F p := by
          have h1 := ENNReal.toReal_mono hV_fin hV_ge1_enn
          rw [ENNReal.toReal_one, ← subsampledCoherenceReal_def] at h1
          linarith
        have hV_μ_le : subsampledCoherenceReal (V : Set (EuclideanSpace ℝ (Fin n))) F p ≤ μ := by
          dsimp only [μ]
          rw [subsampledCoherenceReal_def, subsampledCoherenceReal_def]
          exact ENNReal.toReal_mono hp_fin (subsampledCoherence_submodule_le hV_sub F p)
        have htail := subsampled_precond_subspace_rip_tail hm F hF S p hS_meas hS V hV_fin
          (by norm_num : (0 : ℝ) < 1 / 3)
        have hdim_le : 2 * (Module.finrank ℝ V : ℝ) ≤ 8 * (k : ℝ) := by
          have hdim_nat : Module.finrank ℝ V ≤ 2 * k := hSdim V hV
          have hdim_real : (Module.finrank ℝ V : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast hdim_nat
          linarith
        have hexp_le :
            Real.exp (-(m : ℝ) * (1 / 3 : ℝ) ^ 2 /
              (6 * (subsampledCoherenceReal (V : Set (EuclideanSpace ℝ (Fin n))) F p) ^ 2)) ≤
            Real.exp (-(m : ℝ) / (54 * μ ^ 2)) := by
          refine Real.exp_le_exp.mpr ?_
          have hsq_le :
              (subsampledCoherenceReal (V : Set (EuclideanSpace ℝ (Fin n))) F p) ^ 2 ≤ μ ^ 2 :=
            pow_le_pow_left₀ hV_pos.le hV_μ_le 2
          have hden_le :
              6 * (subsampledCoherenceReal (V : Set (EuclideanSpace ℝ (Fin n))) F p) ^ 2 ≤
                6 * μ ^ 2 := by linarith
          have hdiv_ge :
              (m : ℝ) / (6 * μ ^ 2) ≤
                (m : ℝ) /
                  (6 * (subsampledCoherenceReal (V : Set (EuclideanSpace ℝ (Fin n))) F p) ^ 2) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg m : (0 : ℝ) ≤ m) (by positivity) hden_le
          have h1 : -(m : ℝ) * (1 / 3 : ℝ) ^ 2 /
              (6 * (subsampledCoherenceReal (V : Set (EuclideanSpace ℝ (Fin n))) F p) ^ 2) =
              -((1 / 9 : ℝ) * ((m : ℝ) /
                (6 * (subsampledCoherenceReal (V : Set (EuclideanSpace ℝ (Fin n))) F p) ^ 2))) := by
            ring
          have h2 : -(m : ℝ) / (54 * μ ^ 2) = -((1 / 9 : ℝ) * ((m : ℝ) / (6 * μ ^ 2))) := by
            ring
          rw [h1, h2]
          linarith
        calc P.real (BadSub V)
          _ ≤ 2 * (Module.finrank ℝ V : ℝ) *
                Real.exp (-(m : ℝ) * (1 / 3 : ℝ) ^ 2 /
                  (6 * (subsampledCoherenceReal (V : Set (EuclideanSpace ℝ (Fin n))) F p) ^ 2)) :=
              htail
          _ ≤ (8 * (k : ℝ)) * Real.exp (-(m : ℝ) / (54 * μ ^ 2)) :=
              mul_le_mul hdim_le hexp_le (Real.exp_pos _).le (by positivity)
    have hunion :
        P.real BadAll ≤
          (S_sub.card : ℝ) * (8 * (k : ℝ) * Real.exp (-(m : ℝ) / (54 * μ ^ 2))) := by
      calc P.real BadAll
        _ ≤ P.real (⋃ V ∈ S_sub, BadSub V) :=
            measureReal_mono hsub_union (measure_ne_top P _)
        _ ≤ ∑ V ∈ S_sub, P.real (BadSub V) := measureReal_biUnion_finset_le S_sub BadSub
        _ ≤ ∑ _ ∈ S_sub, 8 * (k : ℝ) * Real.exp (-(m : ℝ) / (54 * μ ^ 2)) :=
            Finset.sum_le_sum hsingle
        _ = (S_sub.card : ℝ) * (8 * (k : ℝ) * Real.exp (-(m : ℝ) / (54 * μ ^ 2))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    set L : ℝ := Real.log (S_sub.card : ℝ) + Real.log (8 * (k : ℝ))
    have hS_card_pos : (0 : ℝ) < S_sub.card := Nat.cast_pos.mpr hS_pos
    have h8k_pos : (0 : ℝ) < 8 * (k : ℝ) := by
      have := G.k_pos
      positivity
    have hL_le : L ≤ 15 * (k : ℝ) * (d : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) := by
      have h8 := log_eight_mul_le G.two_le_k hd hkn
      linarith
    have hm_L : 810 * μ ^ 2 * (L / 15 + Real.log (2 / ε)) ≤ (m : ℝ) := by
      have hL15 : L / 15 ≤ (k : ℝ) * (d : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) := by linarith
      calc 810 * μ ^ 2 * (L / 15 + Real.log (2 / ε))
        _ ≤ 810 * μ ^ 2 *
              ((k : ℝ) * (d : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) + Real.log (2 / ε)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ (m : ℝ) := hm_bound
    have hprod_eq :
        (S_sub.card : ℝ) * (8 * (k : ℝ) * Real.exp (-(m : ℝ) / (54 * μ ^ 2))) =
          Real.exp (L - (m : ℝ) / (54 * μ ^ 2)) := by
      have hSc : (S_sub.card : ℝ) = Real.exp (Real.log (S_sub.card : ℝ)) :=
        (Real.exp_log hS_card_pos).symm
      have h8c : 8 * (k : ℝ) = Real.exp (Real.log (8 * (k : ℝ))) :=
        (Real.exp_log h8k_pos).symm
      conv_lhs => rw [hSc, h8c]
      rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp only [L]
      ring
    rw [hprod_eq] at hunion
    exact hunion.trans (exp_union_bound_le hε0 hε2 hμ_ge1 hm_L)
  · push Not at hne
    have hempty :
        {s | ¬ HasRIPOn (((Real.sqrt (m : ℝ))⁻¹ : ℂ) •
          (realMatToComplex (S s) * realMatToComplex (precondDiag p) * F))
          (piecewiseLinearExpansion G.diffCone) (1 / 3)} = ∅ := by
      ext s
      rw [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not, hasRIPOn_def]
      intro u hu hu1
      rw [hne u hu] at hu1
      simp at hu1
    rw [hempty, measureReal_empty]
    exact hε0.le

end ExpansionRIP

/-! ### 3. Main recovery theorems (Theorem C.1, Theorem 2.1, and Remark 3) -/

section MainTheorems

/-- **Generalized Main Result (Theorem C.1, first part)**: fix a $(k, d, n)$-generative network $G$
with $2 k \le n$, a unitary matrix $F \in \mathbb{C}^{n \times n}$, a sampling probability vector
$\boldsymbol{p} \in \Delta^{n-1}$ with finite subsampled coherence $\mu_{\mathcal{T}}(F,
\boldsymbol{p})$ ($\mathcal{T} = \mathrm{range}(G) - \mathrm{range}(G)$), and a random
sampling matrix $S : \Omega \to \mathbb{R}^{m \times n}$ with distribution $\boldsymbol{p}$.
For $\varepsilon > 0$, if
$$m \ge 810\,\mu_{\mathcal{T}}(F, \boldsymbol{p})^2 \left(k d \log\!\left(\frac{n}{k}\right) +
\log\!\left(\frac{2}{\varepsilon}\right)\right),$$
then with probability at least $1 - \varepsilon$, every signal $\boldsymbol{x}_0 \in \mathbb{R}^n$,
noise $\boldsymbol{\eta} \in \mathbb{C}^m$, metric projection $\Pi_{\mathcal{V}}\boldsymbol{x}_0
\in \mathcal{V} = \mathrm{range}(G)$, and $\hat{\varepsilon}$-approximate minimizer
$\hat{\boldsymbol{x}} \in \mathcal{V}$ over $\mathcal{V}$ satisfy
$$\|\hat{\boldsymbol{x}} - \boldsymbol{x}_0\|_2 \le \|\boldsymbol{x}^\perp\|_2 +
\frac{3}{\sqrt{m}} \|S D F \boldsymbol{x}^\perp\|_2 + 3 \|\tilde{D} \boldsymbol{\eta}\|_2 +
\frac{3}{2} \hat{\varepsilon}.$$ -/
theorem generative_nonuniform_recovery {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k d n m : ℕ}
    (G : GenerativeNetwork k d n) (hkn : 2 * k ≤ n)
    (F : Matrix (Fin n) (Fin n) ℂ) (hF : F ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (S : Ω → Matrix (Fin m) (Fin n) ℝ) (p : Fin n → ℝ)
    (hS_meas : AEMeasurable S P) (hS : IsSamplingMatrix P S p)
    (hp_fin : subsampledCoherence G.diffCone F p ≠ ⊤)
    {ε : ℝ} (hε0 : 0 < ε)
    (hm_bound : 810 * (subsampledCoherenceReal G.diffCone F p) ^ 2 *
      ((k : ℝ) * (d : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) + Real.log (2 / ε)) ≤ (m : ℝ)) :
    P.real {s | ¬ ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (η : EuclideanSpace ℂ (Fin m))
      (xProj : EuclideanSpace ℝ (Fin n)),
      xProj ∈ G.rangeCone → (∀ v ∈ G.rangeCone, ‖x₀ - xProj‖ ≤ ‖x₀ - v‖) →
      ∀ (xHat : EuclideanSpace ℝ (Fin n)), xHat ∈ G.rangeCone →
      ∀ {εHat : ℝ},
      precondResidual F (S s) (fun j ↦ precondDiag p j j) x₀ η xHat ≤
        sInf (precondResidual F (S s) (fun j ↦ precondDiag p j j) x₀ η '' G.rangeCone) + εHat →
      let D := precondDiag p
      let Dtilde := S s * D * moorePenrose (S s)
      let xPerp := x₀ - xProj
      ‖xHat - x₀‖ ≤
        ‖xPerp‖ +
          (3 / Real.sqrt (m : ℝ)) *
            ‖complexMulVec (realMatToComplex (S s) * realMatToComplex D * F)
              (ofRealVec xPerp)‖ +
          3 * ‖complexMulVec (realMatToComplex Dtilde) η‖ +
          (3 / 2) * εHat} ≤ ε := by
  by_cases hε_ge : 1 ≤ ε
  · exact measureReal_le_one.trans hε_ge
  have hε2 : ε ≤ 2 := by linarith
  by_cases hne : ∃ x ∈ piecewiseLinearExpansion G.diffCone, x ≠ 0
  · obtain ⟨hp_simplex, _, _⟩ := (isSamplingMatrix_def P S p).mp hS
    set μ := subsampledCoherenceReal G.diffCone F p
    have hμ_ge1_enn : 1 ≤ subsampledCoherence G.diffCone F p :=
      one_le_subsampledCoherence hF hp_simplex hne
    have hμ_ge1 : 1 ≤ μ := by
      have h1 := ENNReal.toReal_mono hp_fin hμ_ge1_enn
      rw [ENNReal.toReal_one, ← subsampledCoherenceReal_def] at h1
      exact h1
    have hd : 1 ≤ d := by
      by_contra hd0
      have hd_zero : d = 0 := by omega
      subst hd_zero
      have hkn_eq : k = n := G.dims_zero.symm.trans G.dims_last
      have hk2 := G.two_le_k
      omega
    have hm : 1 ≤ m := one_le_m_of_hm_bound G.two_le_k hd hkn hμ_ge1 hε0 hε2 hm_bound
    have hrip_tail :=
      subsampled_precond_expansion_rip G hkn F hF S p hS_meas hS hp_fin hε0 hm_bound
    have hae_row := ae_exists_rowSelectionMatrix S p hS_meas hS
    let BadRIP : Set Ω :=
      {s | ¬ HasRIPOn (((Real.sqrt (m : ℝ))⁻¹ : ℂ) •
        (realMatToComplex (S s) * realMatToComplex (precondDiag p) * F))
        (piecewiseLinearExpansion G.diffCone) (1 / 3)}
    let NotRow : Set Ω := {s | ¬ ∃ ω : Fin m → Fin n, S s = rowSelectionMatrix ω}
    have hsub :
        {s | ¬ ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (η : EuclideanSpace ℂ (Fin m))
          (xProj : EuclideanSpace ℝ (Fin n)),
          xProj ∈ G.rangeCone → (∀ v ∈ G.rangeCone, ‖x₀ - xProj‖ ≤ ‖x₀ - v‖) →
          ∀ (xHat : EuclideanSpace ℝ (Fin n)), xHat ∈ G.rangeCone →
          ∀ {εHat : ℝ},
          precondResidual F (S s) (fun j ↦ precondDiag p j j) x₀ η xHat ≤
            sInf (precondResidual F (S s) (fun j ↦ precondDiag p j j) x₀ η '' G.rangeCone) +
              εHat →
          let D := precondDiag p
          let Dtilde := S s * D * moorePenrose (S s)
          let xPerp := x₀ - xProj
          ‖xHat - x₀‖ ≤
            ‖xPerp‖ +
              (3 / Real.sqrt (m : ℝ)) *
                ‖complexMulVec (realMatToComplex (S s) * realMatToComplex D * F)
                  (ofRealVec xPerp)‖ +
              3 * ‖complexMulVec (realMatToComplex Dtilde) η‖ +
              (3 / 2) * εHat} ⊆ BadRIP ∪ NotRow := by
      intro s hs_not
      by_cases hrow : ∃ ω : Fin m → Fin n, S s = rowSelectionMatrix ω
      · refine Or.inl ?_
        rw [Set.mem_ofPred_eq]
        intro hRIP_exp
        rw [Set.mem_ofPred_eq] at hs_not
        apply hs_not
        obtain ⟨ω, hω⟩ := hrow
        intro x₀ η xProj hxProj _ xHat hxHat εHat hopt
        have hRIP_diff :
            HasRIPOn (((Real.sqrt (m : ℝ))⁻¹ : ℂ) •
              (realMatToComplex (rowSelectionMatrix ω) *
                realMatToComplex (Matrix.diagonal fun j ↦ precondDiag p j j) * F))
              (G.rangeCone - G.rangeCone) (1 / 3) := by
          rw [← hω, ← precondDiag_eq_diagonal p, ← GenerativeNetwork.diffCone_def]
          exact hRIP_exp.mono
            (subset_piecewiseLinearExpansion fun _ hx _ hc ↦ G.diffCone_smul hx hc)
        have hopt' :
            precondMeasurementResidual F ω (fun j ↦ precondDiag p j j) x₀ η xHat ≤
              sInf (precondMeasurementResidual F ω (fun j ↦ precondDiag p j j) x₀ η ''
                G.rangeCone) + εHat := by
          simpa [hω, precondResidual_rowSelectionMatrix] using hopt
        have hrec := rip_yields_recovery_of_sInf hm (fun _ hx _ hc ↦ G.rangeCone_smul hx hc)
          F ω (fun j ↦ precondDiag p j j) hRIP_diff x₀ η hxProj hxHat hopt'
        simpa only [hω, ← precondDiag_eq_diagonal p, ← moorePenrose_rowSelectionMatrix] using hrec
      · exact Or.inr hrow
    have hnotrow_zero : P.real NotRow = 0 := by
      have hP : P NotRow = 0 := ae_iff.mp hae_row
      simp [Measure.real, hP]
    calc P.real {s | ¬ _}
      _ ≤ P.real (BadRIP ∪ NotRow) := measureReal_mono hsub
      _ ≤ P.real BadRIP + P.real NotRow := measureReal_union_le _ _
      _ = P.real BadRIP := by rw [hnotrow_zero, add_zero]
      _ ≤ ε := hrip_tail
  · push Not at hne
    have hrange_zero : ∀ x ∈ G.rangeCone, x = 0 := fun x hx ↦
      hne x (subset_piecewiseLinearExpansion (fun _ hy _ hc ↦ G.diffCone_smul hy hc)
        (G.rangeCone_subset_diffCone hx))
    have hempty :
        {s | ¬ ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (η : EuclideanSpace ℂ (Fin m))
          (xProj : EuclideanSpace ℝ (Fin n)),
          xProj ∈ G.rangeCone → (∀ v ∈ G.rangeCone, ‖x₀ - xProj‖ ≤ ‖x₀ - v‖) →
          ∀ (xHat : EuclideanSpace ℝ (Fin n)), xHat ∈ G.rangeCone →
          ∀ {εHat : ℝ},
          precondResidual F (S s) (fun j ↦ precondDiag p j j) x₀ η xHat ≤
            sInf (precondResidual F (S s) (fun j ↦ precondDiag p j j) x₀ η '' G.rangeCone) +
              εHat →
          let D := precondDiag p
          let Dtilde := S s * D * moorePenrose (S s)
          let xPerp := x₀ - xProj
          ‖xHat - x₀‖ ≤
            ‖xPerp‖ +
              (3 / Real.sqrt (m : ℝ)) *
                ‖complexMulVec (realMatToComplex (S s) * realMatToComplex D * F)
                  (ofRealVec xPerp)‖ +
              3 * ‖complexMulVec (realMatToComplex Dtilde) η‖ +
              (3 / 2) * εHat} = ∅ := by
      ext s
      rw [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      intro x₀ η xProj hxProj _ xHat hxHat εHat hopt
      have hxProj0 : xProj = 0 := hrange_zero xProj hxProj
      have hxHat0 : xHat = 0 := hrange_zero xHat hxHat
      subst hxProj0 hxHat0
      have himg_eq :
          precondResidual F (S s) (fun j ↦ precondDiag p j j) x₀ η '' G.rangeCone =
            {precondResidual F (S s) (fun j ↦ precondDiag p j j) x₀ η 0} := by
        ext r
        constructor
        · rintro ⟨v, hv, rfl⟩
          simp [hrange_zero v hv]
        · intro hr
          rw [Set.mem_singleton_iff] at hr
          exact ⟨0, G.zero_mem_rangeCone, hr.symm⟩
      rw [himg_eq, csInf_singleton] at hopt
      have hεHat_nonneg : 0 ≤ εHat := by linarith
      have hnonneg1 : 0 ≤ (3 / Real.sqrt (m : ℝ)) *
          ‖complexMulVec (realMatToComplex (S s) * realMatToComplex (precondDiag p) * F)
            (ofRealVec (x₀ - 0))‖ := by positivity
      have hnonneg2 : 0 ≤ 3 * ‖complexMulVec
          (realMatToComplex (S s * precondDiag p * moorePenrose (S s))) η‖ := by positivity
      have hnorm_eq : ‖(0 : EuclideanSpace ℝ (Fin n)) - x₀‖ = ‖x₀ - 0‖ := by
        rw [zero_sub, sub_zero, norm_neg]
      linarith
    rw [hempty, measureReal_empty]
    exact hε0.le

/-- **Main Result / Coherence-Adapted Fourier Sampling (Theorem 2.1 and second part of
Theorem C.1)**: choosing the coherence-adapted probability distribution
$p_j^* = \alpha_j^2 / \|\boldsymbol{\alpha}\|_2^2$ (`optimalSamplingProb G.diffCone F`), recovery
holds with probability at least $1 - \varepsilon$ whenever
$$m \ge 810\,\|\boldsymbol{\alpha}\|_2^2 \left(k d \log\!\left(\frac{n}{k}\right) +
\log\!\left(\frac{2}{\varepsilon}\right)\right).$$ -/
theorem generative_nonuniform_recovery_adapted {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k d n m : ℕ}
    (G : GenerativeNetwork k d n) (hkn : 2 * k ≤ n)
    (F : Matrix (Fin n) (Fin n) ℂ) (hF : F ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (S : Ω → Matrix (Fin m) (Fin n) ℝ)
    (hS_meas : AEMeasurable S P)
    (hS : IsSamplingMatrix P S (optimalSamplingProb G.diffCone F))
    {ε : ℝ} (hε0 : 0 < ε)
    (hm_bound : 810 * ‖coherenceVec G.diffCone F‖ ^ 2 *
      ((k : ℝ) * (d : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) + Real.log (2 / ε)) ≤ (m : ℝ)) :
    P.real {s | ¬ ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (η : EuclideanSpace ℂ (Fin m))
      (xProj : EuclideanSpace ℝ (Fin n)),
      xProj ∈ G.rangeCone → (∀ v ∈ G.rangeCone, ‖x₀ - xProj‖ ≤ ‖x₀ - v‖) →
      ∀ (xHat : EuclideanSpace ℝ (Fin n)), xHat ∈ G.rangeCone →
      ∀ {εHat : ℝ},
      precondResidual F (S s)
        (fun j ↦ precondDiag (optimalSamplingProb G.diffCone F) j j) x₀ η xHat ≤
        sInf (precondResidual F (S s)
          (fun j ↦ precondDiag (optimalSamplingProb G.diffCone F) j j) x₀ η '' G.rangeCone) +
          εHat →
      let pStar := optimalSamplingProb G.diffCone F
      let D := precondDiag pStar
      let Dtilde := S s * D * moorePenrose (S s)
      let xPerp := x₀ - xProj
      ‖xHat - x₀‖ ≤
        ‖xPerp‖ +
          (3 / Real.sqrt (m : ℝ)) *
            ‖complexMulVec (realMatToComplex (S s) * realMatToComplex D * F)
              (ofRealVec xPerp)‖ +
          3 * ‖complexMulVec (realMatToComplex Dtilde) η‖ +
          (3 / 2) * εHat} ≤ ε := by
  obtain ⟨hp_simplex, _, _⟩ :=
    (isSamplingMatrix_def P S (optimalSamplingProb G.diffCone F)).mp hS
  have hα_ne : coherenceVec G.diffCone F ≠ 0 := by
    intro h0
    have hsum := ((mem_probSimplex_iff _).mp hp_simplex).2
    simp [optimalSamplingProb_apply, h0] at hsum
  have hp_fin : subsampledCoherence G.diffCone F (optimalSamplingProb G.diffCone F) ≠ ⊤ := by
    rw [subsampledCoherence_optimalSamplingProb hα_ne]
    exact ENNReal.ofReal_ne_top
  have hμ_eq :
      subsampledCoherenceReal G.diffCone F (optimalSamplingProb G.diffCone F) =
        ‖coherenceVec G.diffCone F‖ :=
    subsampledCoherenceReal_optimalSamplingProb hα_ne
  have hm_bound' :
      810 * (subsampledCoherenceReal G.diffCone F (optimalSamplingProb G.diffCone F)) ^ 2 *
        ((k : ℝ) * (d : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) + Real.log (2 / ε)) ≤ (m : ℝ) := by
    rwa [hμ_eq]
  exact generative_nonuniform_recovery G hkn F hF S
    (optimalSamplingProb G.diffCone F) hS_meas hS hp_fin hε0 hm_bound'

/-- **Canonical product-space instantiation of Theorem 2.1**: instantiates
`generative_nonuniform_recovery_adapted` on the canonical discrete product probability space
`(Fin m → Fin n, samplingMeasure pStar hp m)` whenever `coherenceVec G.diffCone F ≠ 0`. -/
theorem canonical_adapted_recovery {k d n m : ℕ}
    (G : GenerativeNetwork k d n) (hkn : 2 * k ≤ n)
    (F : Matrix (Fin n) (Fin n) ℂ) (hF : F ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hα_ne : coherenceVec G.diffCone F ≠ 0)
    {ε : ℝ} (hε0 : 0 < ε)
    (hm_bound : 810 * ‖coherenceVec G.diffCone F‖ ^ 2 *
      ((k : ℝ) * (d : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) + Real.log (2 / ε)) ≤ (m : ℝ)) :
    let pStar := optimalSamplingProb G.diffCone F
    let hpStar := optimalSamplingProb_mem_simplex hα_ne
    (samplingMeasure pStar hpStar m).real
      {ω : Fin m → Fin n | ¬ ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (η : EuclideanSpace ℂ (Fin m))
        (xProj : EuclideanSpace ℝ (Fin n)),
        xProj ∈ G.rangeCone → (∀ v ∈ G.rangeCone, ‖x₀ - xProj‖ ≤ ‖x₀ - v‖) →
        ∀ (xHat : EuclideanSpace ℝ (Fin n)), xHat ∈ G.rangeCone →
        ∀ {εHat : ℝ},
        precondMeasurementResidual F ω (fun j ↦ precondDiag pStar j j) x₀ η xHat ≤
          sInf (precondMeasurementResidual F ω (fun j ↦ precondDiag pStar j j) x₀ η ''
            G.rangeCone) + εHat →
        let S := rowSelectionMatrix ω
        let D := precondDiag pStar
        let Dtilde := S * D * moorePenroseRowSelection ω
        let xPerp := x₀ - xProj
        ‖xHat - x₀‖ ≤
          ‖xPerp‖ +
            (3 / Real.sqrt (m : ℝ)) *
              ‖complexMulVec (realMatToComplex S * realMatToComplex D * F) (ofRealVec xPerp)‖ +
            3 * ‖complexMulVec (realMatToComplex Dtilde) η‖ +
            (3 / 2) * εHat} ≤ ε := by
  intro pStar hpStar
  have hS_meas : AEMeasurable (fun ω : Fin m → Fin n ↦ rowSelectionMatrix ω)
      (samplingMeasure pStar hpStar m) :=
    Measurable.of_discrete.aemeasurable
  simpa only [precondResidual_rowSelectionMatrix, moorePenrose_rowSelectionMatrix] using
    generative_nonuniform_recovery_adapted G hkn F hF
      (fun ω : Fin m → Fin n ↦ rowSelectionMatrix ω) hS_meas
      (isSamplingMatrix_canonical pStar hpStar m) hε0 hm_bound

/-- The uniform probability vector $\boldsymbol{p}_{\mathrm{unif}} = (1/n, \dots, 1/n)$. -/
noncomputable def uniformProb (n : ℕ) : Fin n → ℝ :=
  fun _ ↦ (n : ℝ)⁻¹

/-- Definitional unfolding of `uniformProb`. -/
theorem uniformProb_def (n : ℕ) : uniformProb n = fun _ ↦ (n : ℝ)⁻¹ := by rfl

/-- Coordinate evaluation of `uniformProb`. -/
@[simp, grind =]
theorem uniformProb_apply (n : ℕ) (j : Fin n) : uniformProb n j = (n : ℝ)⁻¹ := by rfl

/-- For `1 ≤ n`, `uniformProb n` lies in the probability simplex `probSimplex n`. -/
theorem uniformProb_mem_simplex {n : ℕ} (hn : 1 ≤ n) : uniformProb n ∈ probSimplex n := by
  rw [mem_probSimplex_iff]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨fun _ ↦ inv_nonneg.mpr hn_pos.le, ?_⟩
  simp [hn_pos.ne']

/-- **Remark 3 (`supp.tex:42-45`)**: under uniform sampling $\boldsymbol{p}_{\mathrm{unif}} =
(1/n, \dots, 1/n)$, the squared subsampled coherence equals $n \|\boldsymbol{\alpha}\|_\infty^2$. -/
theorem subsampledCoherenceReal_uniformProb_sq {n : ℕ} (hn : 1 ≤ n)
    (T : Set (EuclideanSpace ℝ (Fin n))) (F : Matrix (Fin n) (Fin n) ℂ) :
    (subsampledCoherenceReal T F (uniformProb n)) ^ 2 =
      (n : ℝ) *
        (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun j ↦ coherenceVec T F j) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_inv : Real.sqrt ((n : ℝ)⁻¹) = (Real.sqrt (n : ℝ))⁻¹ := Real.sqrt_inv (n : ℝ)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hp_fin : subsampledCoherence T F (uniformProb n) ≠ ⊤ :=
    subsampledCoherence_ne_top_of_pos T F fun _ ↦ inv_pos.mpr hn_pos
  set αInf := Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun j ↦ coherenceVec T F j
  have hαInf_nonneg : 0 ≤ αInf :=
    (coherenceVec_nonneg T F ⟨0, hn⟩).trans
      (Finset.le_sup' (fun j ↦ coherenceVec T F j) (Finset.mem_univ ⟨0, hn⟩))
  have hμ_eq : subsampledCoherenceReal T F (uniformProb n) = Real.sqrt (n : ℝ) * αInf := by
    refine le_antisymm ?_ ?_
    · rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
        ennreal_ofReal_subsampledCoherenceReal hp_fin, subsampledCoherence_def]
      refine Finset.sup_le fun j _ ↦ ?_
      rw [uniformProb_apply, hsqrt_inv, ← ENNReal.ofReal_div_of_pos (inv_pos.mpr hsqrt_pos),
        div_inv_eq_mul, mul_comm]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun k ↦ coherenceVec T F k) (Finset.mem_univ j)) hsqrt_pos.le)
    · have hsup_le : αInf ≤ subsampledCoherenceReal T F (uniformProb n) / Real.sqrt (n : ℝ) := by
        refine Finset.sup'_le _ _ fun j _ ↦ ?_
        have hdiv := div_sqrt_le_subsampledCoherenceReal hp_fin j
        rw [uniformProb_apply, hsqrt_inv, div_inv_eq_mul] at hdiv
        rw [le_div_iff₀ hsqrt_pos]
        linarith
      rw [mul_comm]
      exact (le_div_iff₀ hsqrt_pos).mp hsup_le
  rw [hμ_eq, mul_pow, Real.sq_sqrt hn_pos.le]

/-- **Uniform-sampling corollary (`supp.tex` Remark 3)**: applying `generative_nonuniform_recovery`
with $\boldsymbol{p} = \boldsymbol{p}_{\mathrm{unif}}$ yields recovery from
$m \ge 810 \, n \|\boldsymbol{\alpha}\|_\infty^2 (k d \log(n / k) + \log(2 / \varepsilon))$
uniformly random measurements. -/
theorem uniform_sampling_recovery_corollary {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k d n m : ℕ}
    (G : GenerativeNetwork k d n) (hkn : 2 * k ≤ n)
    (F : Matrix (Fin n) (Fin n) ℂ) (hF : F ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (S : Ω → Matrix (Fin m) (Fin n) ℝ)
    (hS_meas : AEMeasurable S P)
    (hS : IsSamplingMatrix P S (uniformProb n))
    {ε : ℝ} (hε0 : 0 < ε)
    (hm_bound : 810 *
      ((n : ℝ) *
        (Finset.univ.sup' ⟨⟨0, G.one_le_n⟩, Finset.mem_univ _⟩
          fun j ↦ coherenceVec G.diffCone F j) ^ 2) *
      ((k : ℝ) * (d : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) + Real.log (2 / ε)) ≤ (m : ℝ)) :
    P.real {s | ¬ ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (η : EuclideanSpace ℂ (Fin m))
      (xProj : EuclideanSpace ℝ (Fin n)),
      xProj ∈ G.rangeCone → (∀ v ∈ G.rangeCone, ‖x₀ - xProj‖ ≤ ‖x₀ - v‖) →
      ∀ (xHat : EuclideanSpace ℝ (Fin n)), xHat ∈ G.rangeCone →
      ∀ {εHat : ℝ},
      precondResidual F (S s) (fun j ↦ precondDiag (uniformProb n) j j) x₀ η xHat ≤
        sInf (precondResidual F (S s)
          (fun j ↦ precondDiag (uniformProb n) j j) x₀ η '' G.rangeCone) + εHat →
      let D := precondDiag (uniformProb n)
      let Dtilde := S s * D * moorePenrose (S s)
      let xPerp := x₀ - xProj
      ‖xHat - x₀‖ ≤
        ‖xPerp‖ +
          (3 / Real.sqrt (m : ℝ)) *
            ‖complexMulVec (realMatToComplex (S s) * realMatToComplex D * F)
              (ofRealVec xPerp)‖ +
          3 * ‖complexMulVec (realMatToComplex Dtilde) η‖ +
          (3 / 2) * εHat} ≤ ε := by
  have hp_fin : subsampledCoherence G.diffCone F (uniformProb n) ≠ ⊤ :=
    subsampledCoherence_ne_top_of_pos G.diffCone F fun _ ↦
      inv_pos.mpr (Nat.cast_pos.mpr G.one_le_n)
  have hm_bound' :
      810 * (subsampledCoherenceReal G.diffCone F (uniformProb n)) ^ 2 *
        ((k : ℝ) * (d : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) + Real.log (2 / ε)) ≤ (m : ℝ) := by
    rwa [subsampledCoherenceReal_uniformProb_sq G.one_le_n]
  exact generative_nonuniform_recovery G hkn F hF S (uniformProb n) hS_meas hS hp_fin hε0
    hm_bound'

end MainTheorems

/-! ### 4. Formalization notes counterexamples and joint non-vacuity sanity check -/

section ErrataAndNonVacuity

/-- **Counterexample for `ms.tex` Statement 2.1**: if
$\hat{\boldsymbol{x}}$ is not constrained to lie in the prior set $\mathcal{V}$, the recovery
inequality fails even when $F = I_2$ is unitary, $S = [1, 0]$ is a canonical basis row, $D = I_2$,
and $\frac{1}{\sqrt{m}} S D F$ has exact RIP ($\delta = 0 \le 1/3$) on
$\mathcal{T} = \mathcal{V} - \mathcal{V}$. -/
theorem erratum_recovery_without_prior_membership_counterexample :
    let V : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 1 = 0}
    let F : Matrix (Fin 2) (Fin 2) ℂ := 1
    let ω : Fin 1 → Fin 2 := fun _ ↦ 0
    let d : Fin 2 → ℝ := fun _ ↦ 1
    let x₀ : EuclideanSpace ℝ (Fin 2) := 0
    let η : EuclideanSpace ℂ (Fin 1) := 0
    let xHat : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 100]
    F ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
    HasRIPOn (((Real.sqrt (1 : ℝ))⁻¹ : ℂ) •
      (realMatToComplex (rowSelectionMatrix ω) * realMatToComplex (Matrix.diagonal d) * F))
      (V - V) (1 / 3) ∧
    precondMeasurementResidual F ω d x₀ η xHat ≤
      sInf (precondMeasurementResidual F ω d x₀ η '' V) + 1 ∧
    ¬ (‖xHat - x₀‖ ≤
      ‖x₀ - x₀‖ +
        (3 / Real.sqrt (1 : ℝ)) *
          ‖complexMulVec (realMatToComplex (rowSelectionMatrix ω) *
            realMatToComplex (Matrix.diagonal d) * F) (ofRealVec (x₀ - x₀))‖ +
        3 * ‖complexMulVec (realMatToComplex (rowSelectionMatrix ω * Matrix.diagonal d *
          moorePenroseRowSelection ω)) η‖ +
        (3 / 2) * (1 : ℝ)) := by
  intro V F ω d x₀ η xHat
  refine ⟨one_mem (Matrix.unitaryGroup (Fin 2) ℂ), ?_, ?_, ?_⟩
  · rw [hasRIPOn_def]
    intro u hu hu1
    rcases hu with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    dsimp only at hu1
    change u₁ 1 = 0 at hu₁
    change u₂ 1 = 0 at hu₂
    have hu1_sq : (u₁ 0 - u₂ 0) ^ 2 = 1 := by
      have hsq : ‖u₁ - u₂‖ ^ 2 = 1 := by
        rw [hu1, one_pow]
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at hsq
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hu₁, hu₂, sub_self, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hsq
      exact hsq
    have hmul :
        complexMulVec (((Real.sqrt (1 : ℝ))⁻¹ : ℂ) •
          (realMatToComplex (rowSelectionMatrix ω) * realMatToComplex (Matrix.diagonal d) * F))
          (ofRealVec (u₁ - u₂)) =
        WithLp.toLp 2 fun _ : Fin 1 ↦ ((u₁ 0 - u₂ 0 : ℝ) : ℂ) := by
      ext i
      fin_cases i
      simp [F, ω, d, complexMulVec_apply, Matrix.mul_apply, Fin.sum_univ_two]
    have hnorm :
        ‖complexMulVec (((Real.sqrt (1 : ℝ))⁻¹ : ℂ) •
          (realMatToComplex (rowSelectionMatrix ω) * realMatToComplex (Matrix.diagonal d) * F))
          (ofRealVec (u₁ - u₂))‖ = 1 := by
      rw [hmul]
      have hsq :
          ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦ ((u₁ 0 - u₂ 0 : ℝ) : ℂ)) :
            EuclideanSpace ℂ (Fin 1))‖ ^ 2 = 1 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
        simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
        exact hu1_sq
      nlinarith [norm_nonneg (WithLp.toLp 2 (fun _ : Fin 1 ↦ ((u₁ 0 - u₂ 0 : ℝ) : ℂ)) :
        EuclideanSpace ℂ (Fin 1))]
    rw [hnorm, sub_self, abs_zero]
    norm_num
  · have hres_xHat : precondMeasurementResidual F ω d x₀ η xHat = 0 := by
      rw [precondMeasurementResidual_def]
      have hvec :
          ((Real.sqrt ((1 : ℕ) : ℝ))⁻¹ : ℂ) •
            complexMulVec (realMatToComplex (rowSelectionMatrix ω) *
              realMatToComplex (Matrix.diagonal d) * F) (ofRealVec xHat) -
          complexMulVec (realMatToComplex (rowSelectionMatrix ω * Matrix.diagonal d *
            moorePenroseRowSelection ω))
            (((Real.sqrt ((1 : ℕ) : ℝ))⁻¹ : ℂ) •
              complexMulVec (realMatToComplex (rowSelectionMatrix ω) * F)
                (ofRealVec x₀) + η) = 0 := by
        ext i
        fin_cases i
        simp [F, ω, d, x₀, η, xHat, complexMulVec_apply, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hvec, norm_zero]
    have hsInf_nonneg : 0 ≤ sInf (precondMeasurementResidual F ω d x₀ η '' V) := by
      refine Real.sInf_nonneg ?_
      rintro _ ⟨x, _, rfl⟩
      rw [precondMeasurementResidual_def]
      exact norm_nonneg _
    linarith
  · have hnorm_xHat : ‖xHat - x₀‖ = 100 := by
      have hsq : ‖xHat - x₀‖ ^ 2 = 100 ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        simp [xHat, x₀]
      nlinarith [norm_nonneg (xHat - x₀)]
    simp only [η, sub_self, ofRealVec_zero, complexMulVec_zero, norm_zero, mul_zero, add_zero,
      zero_add, hnorm_xHat]
    norm_num

/-- **Counterexample for `ms.tex` Remark 1 (`ms.tex:140-143`)**: when sampling with replacement
repeats row `0` twice (`ω : Fin 2 → Fin 2 := fun _ ↦ 0`) with $D = 2 I_2$,
$\tilde{D} = S D S^+$ has diagonal entry $(S D S^+)_{0,0} = 1 \neq 2 = (S\,\mathrm{Diag}(D))_0$. -/
theorem erratum_subsampled_preconditioner_repeated_row_counterexample :
    let ω : Fin 2 → Fin 2 := fun _ ↦ 0
    let d : Fin 2 → ℝ := fun _ ↦ 2
    Matrix.diag (rowSelectionMatrix ω * Matrix.diagonal d * moorePenroseRowSelection ω) 0 = 1 ∧
    (rowSelectionMatrix ω).mulVec d 0 = 2 ∧
    Matrix.diag (rowSelectionMatrix ω * Matrix.diagonal d * moorePenroseRowSelection ω) ≠
      (rowSelectionMatrix ω).mulVec d := by
  intro ω d
  have hmult : rowMultiplicity ω 0 = 2 := by
    rw [rowMultiplicity_def]
    decide
  have hdiag0 :
      Matrix.diag
        (rowSelectionMatrix ω * Matrix.diagonal d * moorePenroseRowSelection ω) 0 = 1 := by
    simp only [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two, rowSelectionMatrix_apply,
      moorePenroseRowSelection_apply, ω, d, hmult]
    norm_num
  have hmul0 : (rowSelectionMatrix ω).mulVec d 0 = 2 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, rowSelectionMatrix_apply, ω, d]
    norm_num
  refine ⟨hdiag0, hmul0, fun heq ↦ ?_⟩
  have h0 := congr_fun heq 0
  linarith

/-- **Joint non-vacuity sanity check**: instantiates all hypotheses of
`generative_nonuniform_recovery_adapted` simultaneously on the non-degenerate `(2, 2, 4)`-generative
ReLU network `exampleGenerativeNetwork`, the unitary identity matrix $F = I_4 \in \mathrm{U}(4)$,
the coherence-adapted probability vector $\boldsymbol{p}^*$, and the canonical product sampling
measure `samplingMeasure` for $\varepsilon = 1 / 2$. -/
theorem joint_nonvacuity_example :
    let G := exampleGenerativeNetwork
    let F : Matrix (Fin 4) (Fin 4) ℂ := 1
    let pStar := optimalSamplingProb G.diffCone F
    let ε : ℝ := 1 / 2
    2 * 2 ≤ 4 ∧
    F ∈ Matrix.unitaryGroup (Fin 4) ℂ ∧
    coherenceVec G.diffCone F ≠ 0 ∧
    pStar ∈ probSimplex 4 ∧
    0 < ε ∧ ε ≤ 2 ∧
    ∃ m : ℕ, 1 ≤ m ∧
      810 * ‖coherenceVec G.diffCone F‖ ^ 2 *
        ((2 : ℝ) * (2 : ℝ) * Real.log ((4 : ℝ) / (2 : ℝ)) + Real.log (2 / ε)) ≤ (m : ℝ) := by
  intro G F pStar ε
  have hF : F ∈ Matrix.unitaryGroup (Fin 4) ℂ := one_mem (Matrix.unitaryGroup (Fin 4) ℂ)
  have hne : ∃ x ∈ piecewiseLinearExpansion G.diffCone, x ≠ 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨_, z₁, z₂, hnonlin⟩ := exampleGenerativeNetwork_spec
    have hmem : ∀ z : EuclideanSpace ℝ (Fin 2),
        G.eval z ∈ piecewiseLinearExpansion G.diffCone := by
      intro z
      have hz_range : G.eval z ∈ G.rangeCone := by
        rw [GenerativeNetwork.rangeCone_def]
        exact ⟨z, rfl⟩
      exact subset_piecewiseLinearExpansion (fun _ hx _ hc ↦ G.diffCone_smul hx hc)
        (G.rangeCone_subset_diffCone hz_range)
    have h12 : G.eval (z₁ + z₂) = 0 := hall _ (hmem (z₁ + z₂))
    have h1 : G.eval z₁ = 0 := hall _ (hmem z₁)
    have h2 : G.eval z₂ = 0 := hall _ (hmem z₂)
    change G.eval (z₁ + z₂) ≠ G.eval z₁ + G.eval z₂ at hnonlin
    rw [h12, h1, h2, add_zero] at hnonlin
    exact hnonlin rfl
  have hα_norm : 1 ≤ ‖coherenceVec G.diffCone F‖ := one_le_norm_coherenceVec hF hne
  have hα_ne : coherenceVec G.diffCone F ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hα_norm
    linarith
  refine ⟨by decide, hF, hα_ne, optimalSamplingProb_mem_simplex hα_ne,
    by norm_num, by norm_num, ?_⟩
  let B : ℝ :=
    810 * ‖coherenceVec G.diffCone F‖ ^ 2 *
      ((2 : ℝ) * (2 : ℝ) * Real.log ((4 : ℝ) / (2 : ℝ)) + Real.log (2 / ε))
  refine ⟨Nat.ceil B + 1, by omega, ?_⟩
  have hceil : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
  have hcast : ((Nat.ceil B + 1 : ℕ) : ℝ) = (Nat.ceil B : ℝ) + 1 := by push_cast; ring
  dsimp only [B] at hceil hcast ⊢
  linarith

end ErrataAndNonVacuity

end Papers.arxiv_2310_04984
