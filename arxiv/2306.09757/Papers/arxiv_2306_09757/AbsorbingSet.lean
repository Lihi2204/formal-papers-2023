module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacopo Piccini, Elias August, Sigurdur
   Hafstein, Stefania Andersen, "Sufficient Stability Conditions for a Class of Switched Systems
   with Multiple Steady States", arXiv:2306.09757 (v1), https://arxiv.org/abs/2306.09757, DOI:
   https://doi.org/10.1109/LCSYS.2023.3288735. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09757.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Absorbing Sets and Sum-of-Squares Certificates for Switched Systems

Formalization of Section II (Theorems 1, 2, 3, ultimate boundedness corollaries, and the boundary
counterexample and sharp repair for Theorem 3 at $\beta = 0$) of `arXiv:2306.09757v1`
(*Sufficient Stability Conditions for a Class of Switched Systems with Multiple Steady States*):

1. **Lyapunov characterization of absorbing sets (Section II-A, Theorem 1)**:
   Defines the worst-case directional derivative `maxDirectionalDeriv`
   ($\dot{V}(x) := \max_{i=1,\ldots,N} \nabla V(x) \cdot f_i(x)$) and proves positive invariance
   (`isSwitchedPositivelyInvariant_of_lyapunov_boundary`), global uniform absorption
   (`isAbsorbingSet_of_lyapunov_boundary`), ultimate boundedness
   (`isUltimatelyBounded_of_lyapunov_boundary`), and the pointwise and local-neighborhood
   absorbing-time corollaries (`exists_absorbing_time_point`, `exists_absorbing_time_nhds`).
2. **SOS decay certificates (Section II-B, Theorem 2 and Eq. (4))**:
   Establishes the $\ell_{2\ell}$–$\ell_2$ norm comparison inequalities
   (`lpEvenNormPow_le_norm_sq_pow`, `norm_sq_pow_le_mul_lpEvenNormPow`), the literal Theorem 2
   conclusion (`exists_maxDirectionalDeriv_le_neg_of_sos`), and Eq. (4) on
   $\{x : \|x\|_2^2 \ge \beta\}$ for $\beta > 0$ (`maxDirectionalDeriv_le_neg_on_norm_sq_ge`).
3. **Sublevel-set SOS certificates, counterexample at $\beta = 0$, and sharp repair
   (Section II-B, Theorem 3 and Remark)**:
   Proves `theorem3_counterexample_beta_zero` showing that the literal statement of Theorem 3
   fails at $\beta = 0$ when $V(0) = \gamma$, establishes radial unboundedness and compactness of
   sublevel sets (`tendsto_polyEval_cocompact_of_lpEvenNormPow_le`,
   `isCompact_sublevel_of_lpEvenNormPow_le`), proves the sharp repaired Theorem 3 under the
   minimal additional hypothesis $0 < \beta \lor V(0) < \gamma$ (`isAbsorbingSet_sublevel_of_sos`)
   together with its specializations (`isAbsorbingSet_sublevel_of_sos_of_beta_pos`,
   `isAbsorbingSet_sublevel_of_sos_of_eval_zero_lt`,
   `isAbsorbingSet_sublevel_of_beta_zero_of_eval_zero_eq_zero`), and exhibits a joint non-vacuity
   witness in $\mathbb{R}^2$ with two distinct subsystems (`theorem3_nonvacuity_witness_dim2`).

All proofs rely solely on standard Lean axioms. See `README.md#formalization-notes` for details on
the boundary case $\beta = 0, V(0) = \gamma$ in Theorem 3 (`theorem3_counterexample_beta_zero` and
`isAbsorbingSet_sublevel_of_sos`).

## Main declarations

- `Papers.arxiv_2306_09757.maxDirectionalDeriv`
- `Papers.arxiv_2306_09757.isSwitchedPositivelyInvariant_of_lyapunov_boundary`
- `Papers.arxiv_2306_09757.isAbsorbingSet_of_lyapunov_boundary`
- `Papers.arxiv_2306_09757.isUltimatelyBounded_of_lyapunov_boundary`
- `Papers.arxiv_2306_09757.exists_absorbing_time_point`
- `Papers.arxiv_2306_09757.exists_absorbing_time_nhds`
- `Papers.arxiv_2306_09757.lpEvenNormPow_le_norm_sq_pow`
- `Papers.arxiv_2306_09757.norm_sq_pow_le_mul_lpEvenNormPow`
- `Papers.arxiv_2306_09757.exists_maxDirectionalDeriv_le_neg_of_sos`
- `Papers.arxiv_2306_09757.maxDirectionalDeriv_le_neg_on_norm_sq_ge`
- `Papers.arxiv_2306_09757.theorem3_counterexample_beta_zero`
- `Papers.arxiv_2306_09757.tendsto_polyEval_cocompact_of_lpEvenNormPow_le`
- `Papers.arxiv_2306_09757.isCompact_sublevel_of_lpEvenNormPow_le`
- `Papers.arxiv_2306_09757.isAbsorbingSet_sublevel_of_sos`
- `Papers.arxiv_2306_09757.isAbsorbingSet_sublevel_of_sos_of_beta_pos`
- `Papers.arxiv_2306_09757.isAbsorbingSet_sublevel_of_sos_of_eval_zero_lt`
- `Papers.arxiv_2306_09757.isAbsorbingSet_sublevel_of_beta_zero_of_eval_zero_eq_zero`
- `Papers.arxiv_2306_09757.theorem3_nonvacuity_witness_dim2`

## Source correspondence

- Theorem 1 (`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:114-145`,
  `arXiv:2306.09757v1`): `maxDirectionalDeriv`,
  `isSwitchedPositivelyInvariant_of_lyapunov_boundary`, `isAbsorbingSet_of_lyapunov_boundary`.
- Ultimate boundedness remarks
  (`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:147-150`, `arXiv:2306.09757v1`):
  `isUltimatelyBounded_of_lyapunov_boundary`, `exists_absorbing_time_point`,
  `exists_absorbing_time_nhds`.
- Theorem 2 (`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:157-180`,
  `arXiv:2306.09757v1`): `lpEvenNormPow_le_norm_sq_pow`, `norm_sq_pow_le_mul_lpEvenNormPow`,
  `exists_maxDirectionalDeriv_le_neg_of_sos`, `maxDirectionalDeriv_le_neg_on_norm_sq_ge`.
- Theorem 3 (`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:182-198`,
  `arXiv:2306.09757v1`): `theorem3_counterexample_beta_zero`,
  `tendsto_polyEval_cocompact_of_lpEvenNormPow_le`, `isCompact_sublevel_of_lpEvenNormPow_le`,
  `isAbsorbingSet_sublevel_of_sos`, `isAbsorbingSet_sublevel_of_sos_of_beta_pos`,
  `isAbsorbingSet_sublevel_of_sos_of_eval_zero_lt`, `theorem3_nonvacuity_witness_dim2`.
- Remark on $\beta = 0$ common Lyapunov functions
  (`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:206-207`, `arXiv:2306.09757v1`):
  `isAbsorbingSet_sublevel_of_beta_zero_of_eval_zero_eq_zero`.
-/

public section

namespace Papers.arxiv_2306_09757

open Filter Topology Set MvPolynomial
open scoped InnerProductSpace

/-! ### Section II-A: Worst-Case Directional Derivative and Theorem 1 -/

/-- Worst-case directional derivative
$\dot{V}(x) := \max_{i=1,\ldots,N} \nabla V(x) \cdot f_i(x)$ of a Lyapunov function $V$ across
all $N$ subsystems (`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:123`). -/
noncomputable def maxDirectionalDeriv {n N : ℕ} [NeZero N]
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ⟪gradient V x, f i x⟫_ℝ)

lemma maxDirectionalDeriv_def {n N : ℕ} [NeZero N]
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    maxDirectionalDeriv f V x =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ⟪gradient V x, f i x⟫_ℝ) := by rfl

/-- Each subsystem's directional derivative is bounded above by `maxDirectionalDeriv`. -/
theorem inner_gradient_le_maxDirectionalDeriv {n N : ℕ} [NeZero N]
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin N) :
    ⟪gradient V x, f i x⟫_ℝ ≤ maxDirectionalDeriv f V x := by
  rw [maxDirectionalDeriv_def]
  exact Finset.le_sup' (fun j ↦ ⟪gradient V x, f j x⟫_ℝ) (Finset.mem_univ i)

/-- `maxDirectionalDeriv f V x ≤ c` holds if and only if every subsystem satisfies
$\langle \nabla V(x), f_i(x) \rangle \le c$. -/
@[simp, grind =]
theorem maxDirectionalDeriv_le_iff {n N : ℕ} [NeZero N]
    (f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (V : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    maxDirectionalDeriv f V x ≤ c ↔ ∀ i : Fin N, ⟪gradient V x, f i x⟫_ℝ ≤ c := by
  rw [maxDirectionalDeriv_def, Finset.sup'_le_iff]
  simp

private lemma lyapunov_decrease_on_compl {n N : ℕ} [NeZero N]
    {f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {B : Set (EuclideanSpace ℝ (Fin n))} {ρ : ℝ}
    {σ : ℝ → Fin N} {x₀ : EuclideanSpace ℝ (Fin n)} {φ : ℝ → EuclideanSpace ℝ (Fin n)}
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hV : ContDiff ℝ 1 V) (hφ : IsSwitchedSolution f σ x₀ φ)
    (hdot : ∀ x ∈ Bᶜ, maxDirectionalDeriv f V x ≤ -ρ)
    (hcompl : ∀ s ∈ Ioo a b, φ s ∈ Bᶜ) :
    V (φ b) - V (φ a) ≤ -ρ * (b - a) := by
  rw [isSwitchedSolution_iff] at hφ
  rcases hφ with ⟨_, hcont, hderiv⟩
  rcases hderiv (b + 1) (by linarith) with ⟨S, hS⟩
  have hV_diff : Differentiable ℝ V := hV.differentiable one_ne_zero
  let g : ℝ → ℝ := fun s ↦ V (φ s) + ρ * s
  let g' : ℝ → ℝ := fun s ↦ ⟪gradient V (φ s), f (σ s) (φ s)⟫_ℝ + ρ
  have hg_cont : ContinuousOn g (Icc a b) := by
    have h1 : ContinuousOn (fun s ↦ V (φ s)) (Icc a b) :=
      hV.continuous.comp_continuousOn (hcont.mono fun s hs ↦ by
        simp only [mem_Ici]; linarith [hs.1])
    exact h1.add (continuousOn_const.mul continuousOn_id)
  have hg_deriv : ∀ s ∈ Ioo a b \ (S : Set ℝ), HasDerivAt g (g' s) s := by
    intro s hs
    have hs_mem : s ∈ Ioo 0 (b + 1) \ (S : Set ℝ) :=
      ⟨⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩, hs.2⟩
    have hφs : HasDerivAt φ (f (σ s) (φ s)) s := hS s hs_mem
    have hVs : HasFDerivAt V (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (gradient V (φ s))) (φ s) :=
      hasGradientAt_iff_hasFDerivAt.mp (hV_diff (φ s)).hasGradientAt
    have hcomp : HasDerivAt (fun u ↦ V (φ u)) ⟪gradient V (φ s), f (σ s) (φ s)⟫_ℝ s := by
      have h := hVs.comp_hasDerivAt s hφs
      rwa [InnerProductSpace.toDual_apply_apply] at h
    have hlin : HasDerivAt (fun u : ℝ ↦ ρ * u) ρ s := by
      simpa using (hasDerivAt_id' s).const_mul ρ
    exact hcomp.add hlin
  have hg_nonpos : ∀ s ∈ Ioo a b \ (S : Set ℝ), g' s ≤ 0 := by
    intro s hs
    have h1 : ⟪gradient V (φ s), f (σ s) (φ s)⟫_ℝ ≤ maxDirectionalDeriv f V (φ s) :=
      inner_gradient_le_maxDirectionalDeriv f V (φ s) (σ s)
    have h2 : maxDirectionalDeriv f V (φ s) ≤ -ρ := hdot (φ s) (hcompl s hs.1)
    change ⟪gradient V (φ s), f (σ s) (φ s)⟫_ℝ + ρ ≤ 0
    linarith
  have hanti : g b ≤ g a :=
    antitone_Icc_of_hasDerivAt_nonpos_except_finset hab hg_cont hg_deriv hg_nonpos
  change V (φ b) + ρ * b ≤ V (φ a) + ρ * a at hanti
  linarith

/-- Theorem 1 (part 1: positive invariance): if $V$ is $C^1$, $\mathcal{B}$ is
closed, $V(x) = \gamma$ on $\partial \mathcal{B}$, $V(x) > \gamma$ on
$\mathbb{R}^n \setminus \mathcal{B}$, and $\dot{V}(x) \le 0$ on
$\mathbb{R}^n \setminus \mathcal{B}$, then $\mathcal{B}$ is positively invariant for the switched
system. -/
theorem isSwitchedPositivelyInvariant_of_lyapunov_boundary {n N : ℕ} [NeZero N]
    {f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {B : Set (EuclideanSpace ℝ (Fin n))} {γ : ℝ}
    (hV : ContDiff ℝ 1 V) (hB : IsClosed B)
    (hV_frontier : ∀ x ∈ frontier B, V x = γ)
    (hV_compl : ∀ x ∈ Bᶜ, γ < V x)
    (hdot : ∀ x ∈ Bᶜ, maxDirectionalDeriv f V x ≤ 0) :
    IsSwitchedPositivelyInvariant f B := by
  rw [isSwitchedPositivelyInvariant_iff]
  intro σ _ x₀ φ hφ hx₀ t ht
  by_contra hnotB
  have hφ' := (isSwitchedSolution_iff.mp hφ)
  rcases hφ' with ⟨hφ0, hcont, _⟩
  have ht_pos : 0 < t := by
    rcases lt_or_eq_of_le ht with h | rfl
    · exact h
    · exfalso; exact hnotB (hφ0.symm ▸ hx₀)
  let E : Set ℝ := Icc 0 t ∩ φ ⁻¹' B
  have h0E : (0 : ℝ) ∈ E := ⟨⟨le_rfl, ht⟩, by simpa [hφ0] using hx₀⟩
  have hE_bdd : BddAbove E := ⟨t, fun s hs ↦ hs.1.2⟩
  have hE_closed : IsClosed E :=
    (hcont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc hB
  let s₀ : ℝ := sSup E
  have hs₀E : s₀ ∈ E := hE_closed.csSup_mem ⟨0, h0E⟩ hE_bdd
  have hs₀_lt : s₀ < t := by
    rcases lt_or_eq_of_le hs₀E.1.2 with h | heq
    · exact h
    · exfalso; exact hnotB (heq ▸ hs₀E.2)
  have hIoc_compl : ∀ s ∈ Ioc s₀ t, φ s ∈ Bᶜ := by
    intro s hs hmem
    have hsE : s ∈ E := ⟨⟨le_trans hs₀E.1.1 (le_of_lt hs.1), hs.2⟩, hmem⟩
    exact not_le_of_gt hs.1 (le_csSup hE_bdd hsE)
  have hφs₀_frontier : φ s₀ ∈ frontier B := by
    rw [frontier_eq_closure_inter_closure]
    refine ⟨subset_closure hs₀E.2, ?_⟩
    let u : ℕ → ℝ := fun k ↦ s₀ + (t - s₀) / ((k : ℝ) + 1)
    have hu_mem : ∀ k : ℕ, u k ∈ Ioc s₀ t := by
      intro k
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hdiv_pos : 0 < (t - s₀) / ((k : ℝ) + 1) := div_pos (sub_pos.mpr hs₀_lt) hk
      have hdiv_le : (t - s₀) / ((k : ℝ) + 1) ≤ t - s₀ := by
        exact div_le_self (sub_nonneg.mpr (le_of_lt hs₀_lt)) (by linarith)
      exact ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
    have hu_tendsto : Tendsto u atTop (𝓝 s₀) := by
      have h0 : Tendsto (fun k : ℕ ↦ (t - s₀) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [u] using tendsto_const_nhds.add h0
    have hu_within : Tendsto u atTop (𝓝[Ici 0] s₀) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tendsto
        (Eventually.of_forall fun k ↦ by
          simp only [mem_Ici]; linarith [hs₀E.1.1, (hu_mem k).1])
    have hφu : Tendsto (φ ∘ u) atTop (𝓝 (φ s₀)) :=
      (hcont s₀ hs₀E.1.1).tendsto.comp hu_within
    exact mem_closure_of_tendsto hφu (Eventually.of_forall fun k ↦ hIoc_compl (u k) (hu_mem k))
  have hdec : V (φ t) - V (φ s₀) ≤ -0 * (t - s₀) :=
    lyapunov_decrease_on_compl hs₀E.1.1 (le_of_lt hs₀_lt) hV hφ
      (by simpa using hdot) (fun s hs ↦ hIoc_compl s ⟨hs.1, le_of_lt hs.2⟩)
  have hVs₀ : V (φ s₀) = γ := hV_frontier (φ s₀) hφs₀_frontier
  have hVt : γ < V (φ t) := hV_compl (φ t) hnotB
  linarith

/-- Theorem 1 (`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:114-145`):
if $V : \mathbb{R}^n \to \mathbb{R}$ is $C^1$, $\mathcal{B} \subset \mathbb{R}^n$ is compact,
$\gamma \in \mathbb{R}$, $\rho > 0$, $V(x) = \gamma$ on $\partial \mathcal{B}$,
$V(x) > \gamma$ on $\mathbb{R}^n \setminus \mathcal{B}$, and $\dot{V}(x) \le -\rho$ on
$\mathbb{R}^n \setminus \mathcal{B}$, then $\mathcal{B}$ is an absorbing set for the switched
system. -/
theorem isAbsorbingSet_of_lyapunov_boundary {n N : ℕ} [NeZero N]
    {f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {B : Set (EuclideanSpace ℝ (Fin n))} {γ ρ : ℝ}
    (hV : ContDiff ℝ 1 V) (hB : IsCompact B) (hρ : 0 < ρ)
    (hV_frontier : ∀ x ∈ frontier B, V x = γ)
    (hV_compl : ∀ x ∈ Bᶜ, γ < V x)
    (hdot : ∀ x ∈ Bᶜ, maxDirectionalDeriv f V x ≤ -ρ) :
    IsAbsorbingSet f B := by
  have hinv : IsSwitchedPositivelyInvariant f B :=
    isSwitchedPositivelyInvariant_of_lyapunov_boundary hV hB.isClosed hV_frontier hV_compl
      (fun x hx ↦ le_trans (hdot x hx) (by linarith))
  rw [isAbsorbingSet_iff]
  refine ⟨hinv, fun C hC ↦ ?_⟩
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · exact ⟨0, le_rfl, fun _ _ _ _ _ hx₀ ↦ False.elim hx₀⟩
  · rcases hC.exists_isMaxOn hCne hV.continuous.continuousOn with ⟨x_max, _, hx_max⟩
    let Vbar : ℝ := max (V x_max) γ
    let tC : ℝ := (Vbar - γ) / ρ
    have htC : 0 ≤ tC := div_nonneg (sub_nonneg.mpr (le_max_right _ _)) hρ.le
    refine ⟨tC, htC, fun σ hσ x₀ φ hφ hx₀ t ht ↦ ?_⟩
    by_cases hentry : ∃ s ∈ Icc 0 tC, φ s ∈ B
    · rcases hentry with ⟨s, hs, hφs⟩
      have hσ_shift := hσ.comp_add_right hs.1
      have hφ_shift := hφ.comp_add_right hs.1
      have hts : 0 ≤ t - s := by linarith [hs.2, ht]
      have hmem := (isSwitchedPositivelyInvariant_iff.mp hinv) _ hσ_shift (φ s) _ hφ_shift
        hφs (t - s) hts
      simpa [sub_add_cancel] using hmem
    · exfalso
      have hall_compl : ∀ s ∈ Icc 0 tC, φ s ∈ Bᶜ := by
        intro s hs hBmem
        exact hentry ⟨s, hs, hBmem⟩
      have hdec : V (φ tC) - V (φ 0) ≤ -ρ * (tC - 0) :=
        lyapunov_decrease_on_compl le_rfl htC hV hφ hdot
          (fun s hs ↦ hall_compl s ⟨le_of_lt hs.1, le_of_lt hs.2⟩)
      have hφ0 : φ 0 = x₀ := (isSwitchedSolution_iff.mp hφ).1
      have hVx₀ : V (φ 0) ≤ Vbar := by
        rw [hφ0]
        exact le_trans (hx_max hx₀) (le_max_left _ _)
      have hVtC : γ < V (φ tC) := hV_compl (φ tC) (hall_compl tC ⟨htC, le_rfl⟩)
      have hmul : ρ * tC = Vbar - γ := mul_div_cancel₀ (Vbar - γ) hρ.ne'
      linarith

/-- Ultimate boundedness corollary of Theorem 1: under the hypotheses of Theorem 1, the switched
system is ultimately bounded. -/
theorem isUltimatelyBounded_of_lyapunov_boundary {n N : ℕ} [NeZero N]
    {f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {B : Set (EuclideanSpace ℝ (Fin n))} {γ ρ : ℝ}
    (hV : ContDiff ℝ 1 V) (hB : IsCompact B) (hρ : 0 < ρ)
    (hV_frontier : ∀ x ∈ frontier B, V x = γ)
    (hV_compl : ∀ x ∈ Bᶜ, γ < V x)
    (hdot : ∀ x ∈ Bᶜ, maxDirectionalDeriv f V x ≤ -ρ) :
    IsUltimatelyBounded f := by
  rw [isUltimatelyBounded_iff]
  exact ⟨B, hB, isAbsorbingSet_of_lyapunov_boundary hV hB hρ hV_frontier hV_compl hdot⟩

/-- Pointwise absorbing-time corollary
(`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:148-149`): if $\mathcal{B}$ is an
absorbing set, then for every $x_0 \in \mathbb{R}^n$ there exists $t^*(x_0) \ge 0$ such that
every switched trajectory starting at $x_0$ lies in $\mathcal{B}$ for all $t \ge t^*(x_0)$. -/
theorem exists_absorbing_time_point {n N : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB : IsAbsorbingSet f B)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ t_star : ℝ, 0 ≤ t_star ∧
      ∀ (σ : ℝ → Fin N), IsSwitchingSignal σ →
        ∀ φ : ℝ → EuclideanSpace ℝ (Fin n),
          IsSwitchedSolution f σ x₀ φ → ∀ t ≥ t_star, φ t ∈ B := by
  rcases (isAbsorbingSet_iff.mp hB).2 {x₀} isCompact_singleton with ⟨t_star, ht_star, habs⟩
  exact ⟨t_star, ht_star, fun σ hσ φ hφ t ht ↦ habs σ hσ x₀ φ hφ rfl t ht⟩

/-- Local-neighborhood absorbing-time corollary
(`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:149-150`): if $\mathcal{B}$ is an
absorbing set, then for every $x_0 \in \mathbb{R}^n$ there exist a neighborhood
$U \in \mathcal{N}(x_0)$ and a uniform time $t^*(x_0) \ge 0$ absorbing all trajectories starting
in $U$. -/
theorem exists_absorbing_time_nhds {n N : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB : IsAbsorbingSet f B)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ U ∈ 𝓝 x₀, ∃ t_star : ℝ, 0 ≤ t_star ∧
      ∀ (σ : ℝ → Fin N), IsSwitchingSignal σ →
        ∀ y ∈ U, ∀ φ : ℝ → EuclideanSpace ℝ (Fin n),
          IsSwitchedSolution f σ y φ → ∀ t ≥ t_star, φ t ∈ B := by
  rcases (isAbsorbingSet_iff.mp hB).2 (Metric.closedBall x₀ 1) (isCompact_closedBall x₀ 1) with
    ⟨t_star, ht_star, habs⟩
  exact ⟨Metric.closedBall x₀ 1, Metric.closedBall_mem_nhds x₀ zero_lt_one, t_star, ht_star,
    fun σ hσ y hy φ hφ t ht ↦ habs σ hσ y φ hφ hy t ht⟩

/-! ### Section II-B: $\ell_{2\ell}$–$\ell_2$ Norm Inequalities and Theorem 2 -/

/-- Upper norm comparison: for any positive integer $\ell$,
$\|x\|_{2\ell}^{2\ell} \le (\|x\|_2^2)^\ell$. -/
theorem lpEvenNormPow_le_norm_sq_pow {n ℓ : ℕ} (hℓ : 0 < ℓ)
    (x : EuclideanSpace ℝ (Fin n)) :
    lpEvenNormPow ℓ x ≤ (‖x‖ ^ 2) ^ ℓ := by
  rw [lpEvenNormPow_def, EuclideanSpace.norm_sq_eq]
  have hsum_eq : ∑ j : Fin n, ‖x j‖ ^ 2 = ∑ j : Fin n, (x j) ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  rw [hsum_eq]
  set S : ℝ := ∑ j : Fin n, (x j) ^ 2
  have hterm : ∀ j : Fin n, (x j) ^ (2 * ℓ) ≤ (x j) ^ 2 * S ^ (ℓ - 1) := by
    intro j
    have hj_le : (x j) ^ 2 ≤ S :=
      Finset.single_le_sum (f := fun k : Fin n ↦ (x k) ^ 2)
        (fun k _ ↦ sq_nonneg (x k)) (Finset.mem_univ j)
    have hpow : ((x j) ^ 2) ^ (ℓ - 1) ≤ S ^ (ℓ - 1) :=
      pow_le_pow_left₀ (sq_nonneg (x j)) hj_le (ℓ - 1)
    have hmul : (x j) ^ 2 * ((x j) ^ 2) ^ (ℓ - 1) ≤ (x j) ^ 2 * S ^ (ℓ - 1) :=
      mul_le_mul_of_nonneg_left hpow (sq_nonneg (x j))
    have hexp : (x j) ^ (2 * ℓ) = (x j) ^ 2 * ((x j) ^ 2) ^ (ℓ - 1) := by
      rw [pow_mul, ← pow_succ', Nat.sub_add_cancel hℓ]
    rwa [hexp]
  calc ∑ j : Fin n, (x j) ^ (2 * ℓ)
      ≤ ∑ j : Fin n, (x j) ^ 2 * S ^ (ℓ - 1) := Finset.sum_le_sum fun j _ ↦ hterm j
    _ = S * S ^ (ℓ - 1) := by rw [← Finset.sum_mul]
    _ = S ^ ℓ := by rw [← pow_succ', Nat.sub_add_cancel hℓ]

/-- Lower norm comparison (Jensen's inequality for $t \mapsto t^\ell$ on $[0, \infty)$): for
$n \ge 1$ and $\ell \ge 1$, $(\|x\|_2^2)^\ell \le n^{\ell - 1} \|x\|_{2\ell}^{2\ell}$. -/
theorem norm_sq_pow_le_mul_lpEvenNormPow {n ℓ : ℕ} [NeZero n] (hℓ : 0 < ℓ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (‖x‖ ^ 2) ^ ℓ ≤ (n : ℝ) ^ (ℓ - 1) * lpEvenNormPow ℓ x := by
  rw [lpEvenNormPow_def, EuclideanSpace.norm_sq_eq]
  have hsum_eq : ∑ j : Fin n, ‖x j‖ ^ 2 = ∑ j : Fin n, (x j) ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  rw [hsum_eq]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ ℓ) := convexOn_pow ℓ
  have hjensen := hconv.map_sum_le (t := Finset.univ)
    (w := fun _ : Fin n ↦ (n : ℝ)⁻¹) (p := fun j : Fin n ↦ (x j) ^ 2)
    (fun _ _ ↦ inv_nonneg.mpr hn_pos.le)
    (by simp [hn_ne])
    (fun j _ ↦ sq_nonneg (x j))
  simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
  have hmul := mul_le_mul_of_nonneg_left hjensen (pow_nonneg hn_pos.le ℓ)
  have hlhs : (n : ℝ) ^ ℓ * ((n : ℝ)⁻¹ * ∑ j : Fin n, (x j) ^ 2) ^ ℓ =
      (∑ j : Fin n, (x j) ^ 2) ^ ℓ := by
    rw [mul_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hn_ne, one_pow, one_mul]
  have hrhs : (n : ℝ) ^ ℓ * ((n : ℝ)⁻¹ * ∑ j : Fin n, ((x j) ^ 2) ^ ℓ) =
      (n : ℝ) ^ (ℓ - 1) * ∑ j : Fin n, (x j) ^ (2 * ℓ) := by
    have hpow_inv : (n : ℝ) ^ ℓ * (n : ℝ)⁻¹ = (n : ℝ) ^ (ℓ - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hℓ, pow_succ]
      rw [mul_assoc, mul_inv_cancel₀ hn_ne, mul_one]
    rw [← mul_assoc, hpow_inv]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ by rw [pow_mul]
  rwa [hlhs, hrhs] at hmul

private lemma inner_gradient_polyEval_le_neg_lpEven {n : ℕ}
    {f : Fin n → MvPolynomial (Fin n) ℝ} {V p : MvPolynomial (Fin n) ℝ}
    {β δ : ℝ} {ℓ : ℕ}
    (hp : IsSumSq p)
    (hsos : IsSumSq (-polyDirectionalDeriv f V - p * (normSqPoly n - C β) -
      C δ * lpEvenPoly n ℓ))
    {x : EuclideanSpace ℝ (Fin n)} (hx : β ≤ ‖x‖ ^ 2) :
    ⟪gradient (polyEval V) x, polyVecEval f x⟫_ℝ ≤ -(δ * lpEvenNormPow ℓ x) := by
  have h1 : 0 ≤ polyEval (-polyDirectionalDeriv f V - p * (normSqPoly n - C β) -
      C δ * lpEvenPoly n ℓ) x :=
    polyEval_nonneg_of_isSumSq hsos x
  have hp_nonneg : 0 ≤ polyEval p x := polyEval_nonneg_of_isSumSq hp x
  have hterm : 0 ≤ polyEval p x * (‖x‖ ^ 2 - β) := mul_nonneg hp_nonneg (sub_nonneg.mpr hx)
  simp only [polyEval_sub, polyEval_neg, polyEval_mul, polyEval_normSqPoly, polyEval_C,
    polyEval_lpEvenPoly] at h1
  rw [inner_gradient_polyEval]
  linarith

/-- Theorem 2 (`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:157-180`):
if $\beta \ge 0$, $\delta > 0$, $\ell \ge 1$, and each $p_i$ together with
$-f_i \cdot \nabla V - p_i(\|x\|_2^2 - \beta) - \delta \|x\|_{2\ell}^{2\ell}$ is SOS, then there
exists $\tilde{\beta} > 0$ such that $\dot{V}(x) \le -\delta \tilde{\beta}$ whenever
$\|x\|_{2\ell}^{2\ell} \ge \tilde{\beta}$. -/
theorem exists_maxDirectionalDeriv_le_neg_of_sos {n N ℓ : ℕ} [NeZero N]
    {f : Fin N → Fin n → MvPolynomial (Fin n) ℝ}
    {V : MvPolynomial (Fin n) ℝ} {p : Fin N → MvPolynomial (Fin n) ℝ}
    {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 < δ) (hℓ : 0 < ℓ)
    (hp : ∀ i, IsSumSq (p i))
    (hsos : ∀ i, IsSumSq (-polyDirectionalDeriv (f i) V -
      p i * (normSqPoly n - C β) - C δ * lpEvenPoly n ℓ)) :
    ∃ β' > 0, ∀ x : EuclideanSpace ℝ (Fin n),
      β' ≤ lpEvenNormPow ℓ x →
        maxDirectionalDeriv (fun i ↦ polyVecEval (f i)) (polyEval V) x ≤ -(δ * β') := by
  refine ⟨β ^ ℓ + 1, add_pos_of_nonneg_of_pos (pow_nonneg hβ ℓ) zero_lt_one, fun x hx ↦ ?_⟩
  have hβ_pow : β ^ ℓ ≤ (‖x‖ ^ 2) ^ ℓ :=
    le_trans (by linarith) (lpEvenNormPow_le_norm_sq_pow hℓ x)
  have hβ_le : β ≤ ‖x‖ ^ 2 := by
    by_contra hlt
    push Not at hlt
    exact not_lt_of_ge hβ_pow (pow_lt_pow_left₀ hlt (sq_nonneg ‖x‖) hℓ.ne')
  rw [maxDirectionalDeriv_le_iff]
  intro i
  have h1 := inner_gradient_polyEval_le_neg_lpEven (hp i) (hsos i) hβ_le
  have h2 : δ * (β ^ ℓ + 1) ≤ δ * lpEvenNormPow ℓ x :=
    mul_le_mul_of_nonneg_left hx hδ.le
  linarith

/-- Eq. (4) (`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:174`): for strictly
positive $\beta > 0$ and $n \ge 1$, the SOS certificate of Theorem 2 yields a uniform negative
upper bound $\dot{V}(x) \le -\delta \tilde{\beta} < 0$ on the entire region
$\{x \in \mathbb{R}^n : \|x\|_2^2 \ge \beta\}$. -/
theorem maxDirectionalDeriv_le_neg_on_norm_sq_ge {n N ℓ : ℕ} [NeZero n] [NeZero N]
    {f : Fin N → Fin n → MvPolynomial (Fin n) ℝ}
    {V : MvPolynomial (Fin n) ℝ} {p : Fin N → MvPolynomial (Fin n) ℝ}
    {β δ : ℝ} (hβ : 0 < β) (hδ : 0 < δ) (hℓ : 0 < ℓ)
    (hp : ∀ i, IsSumSq (p i))
    (hsos : ∀ i, IsSumSq (-polyDirectionalDeriv (f i) V -
      p i * (normSqPoly n - C β) - C δ * lpEvenPoly n ℓ)) :
    ∃ β' > 0, ∀ x : EuclideanSpace ℝ (Fin n),
      β ≤ ‖x‖ ^ 2 →
        maxDirectionalDeriv (fun i ↦ polyVecEval (f i)) (polyEval V) x ≤ -(δ * β') := by
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ (ℓ - 1) :=
    pow_pos (Nat.cast_pos.mpr (NeZero.pos n)) (ℓ - 1)
  let β' : ℝ := β ^ ℓ / (n : ℝ) ^ (ℓ - 1)
  have hβ'_pos : 0 < β' := div_pos (pow_pos hβ ℓ) hn_pos
  refine ⟨β', hβ'_pos, fun x hx ↦ ?_⟩
  have hpow : β ^ ℓ ≤ (n : ℝ) ^ (ℓ - 1) * lpEvenNormPow ℓ x :=
    le_trans (pow_le_pow_left₀ hβ.le hx ℓ) (norm_sq_pow_le_mul_lpEvenNormPow hℓ x)
  have hβ'_le : β' ≤ lpEvenNormPow ℓ x := by
    rw [div_le_iff₀ hn_pos]
    linarith
  rw [maxDirectionalDeriv_le_iff]
  intro i
  have h1 := inner_gradient_polyEval_le_neg_lpEven (hp i) (hsos i) hx
  have h2 : δ * β' ≤ δ * lpEvenNormPow ℓ x := mul_le_mul_of_nonneg_left hβ'_le hδ.le
  linarith

/-! ### Section II-B: Radial Unboundedness, Compactness, Counterexample, and Repaired Theorem 3 -/

/-- Radial unboundedness of a polynomial dominated below by $\delta \|x\|_{2\ell}^{2\ell}$:
if $\delta > 0$, $\ell \ge 1$, and $\delta \|x\|_{2\ell}^{2\ell} \le V(x)$ for all $x$, then
$V(x) \to +\infty$ along `cocompact`. -/
theorem tendsto_polyEval_cocompact_of_lpEvenNormPow_le {n ℓ : ℕ}
    {V : MvPolynomial (Fin n) ℝ} {δ : ℝ} (hδ : 0 < δ) (hℓ : 0 < ℓ)
    (hV_ge : ∀ x : EuclideanSpace ℝ (Fin n), δ * lpEvenNormPow ℓ x ≤ polyEval V x) :
    Tendsto (polyEval V) (cocompact (EuclideanSpace ℝ (Fin n))) atTop := by
  by_cases hn : n = 0
  · subst hn
    rw [cocompact_eq_bot]
    exact tendsto_bot
  · have : NeZero n := ⟨hn⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ (ℓ - 1) :=
      pow_pos (Nat.cast_pos.mpr (NeZero.pos n)) (ℓ - 1)
    have hcoeff_pos : 0 < δ / (n : ℝ) ^ (ℓ - 1) := div_pos hδ hn_pos
    have hnorm : Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖)
        (cocompact (EuclideanSpace ℝ (Fin n))) atTop := tendsto_norm_cocompact_atTop
    have hpow : Tendsto (fun x : EuclideanSpace ℝ (Fin n) ↦ (‖x‖ ^ 2) ^ ℓ)
        (cocompact (EuclideanSpace ℝ (Fin n))) atTop := by
      have h2ℓ : 0 < 2 * ℓ := by omega
      have h := (tendsto_pow_atTop h2ℓ.ne').comp hnorm
      simpa [Function.comp_def, pow_mul] using h
    have hscaled : Tendsto
        (fun x : EuclideanSpace ℝ (Fin n) ↦ (δ / (n : ℝ) ^ (ℓ - 1)) * (‖x‖ ^ 2) ^ ℓ)
        (cocompact (EuclideanSpace ℝ (Fin n))) atTop :=
      hpow.const_mul_atTop hcoeff_pos
    refine tendsto_atTop_mono (fun x ↦ ?_) hscaled
    have h1 := norm_sq_pow_le_mul_lpEvenNormPow hℓ x
    have h2 : (‖x‖ ^ 2) ^ ℓ / (n : ℝ) ^ (ℓ - 1) ≤ lpEvenNormPow ℓ x := by
      rw [div_le_iff₀ hn_pos]
      linarith
    have h3 : (δ / (n : ℝ) ^ (ℓ - 1)) * (‖x‖ ^ 2) ^ ℓ ≤ δ * lpEvenNormPow ℓ x := by
      calc (δ / (n : ℝ) ^ (ℓ - 1)) * (‖x‖ ^ 2) ^ ℓ
          = δ * ((‖x‖ ^ 2) ^ ℓ / (n : ℝ) ^ (ℓ - 1)) := by ring
        _ ≤ δ * lpEvenNormPow ℓ x := mul_le_mul_of_nonneg_left h2 hδ.le
    exact le_trans h3 (hV_ge x)

/-- Compactness of polynomial sublevel sets under $\delta \|x\|_{2\ell}^{2\ell} \le V(x)$:
whenever $\delta > 0$ and $\ell \ge 1$, $\{x \in \mathbb{R}^n : V(x) \le \gamma\}$ is compact. -/
theorem isCompact_sublevel_of_lpEvenNormPow_le {n ℓ : ℕ}
    {V : MvPolynomial (Fin n) ℝ} {δ γ : ℝ} (hδ : 0 < δ) (hℓ : 0 < ℓ)
    (hV_ge : ∀ x : EuclideanSpace ℝ (Fin n), δ * lpEvenNormPow ℓ x ≤ polyEval V x) :
    IsCompact {x : EuclideanSpace ℝ (Fin n) | polyEval V x ≤ γ} := by
  have hclosed : IsClosed {x : EuclideanSpace ℝ (Fin n) | polyEval V x ≤ γ} :=
    isClosed_le (continuous_polyEval V) continuous_const
  by_cases hn : n = 0
  · subst hn
    exact hclosed.isCompact
  · have : NeZero n := ⟨hn⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ (ℓ - 1) :=
      pow_pos (Nat.cast_pos.mpr (NeZero.pos n)) (ℓ - 1)
    refine Metric.isCompact_of_isClosed_isBounded hclosed ?_
    rw [Metric.isBounded_iff_subset_closedBall 0]
    let M : ℝ := max 1 ((n : ℝ) ^ (ℓ - 1) * (max γ 0 / δ))
    refine ⟨M, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    push Not at hgt
    have hx1 : 1 ≤ ‖x‖ := le_trans (le_max_left _ _) hgt.le
    have hnorm_le_pow : ‖x‖ ≤ (‖x‖ ^ 2) ^ ℓ := by
      rw [← pow_mul]
      exact le_self_pow₀ hx1 (by omega)
    have hlow : (‖x‖ ^ 2) ^ ℓ ≤ (n : ℝ) ^ (ℓ - 1) * lpEvenNormPow ℓ x :=
      norm_sq_pow_le_mul_lpEvenNormPow hℓ x
    have hbound : (n : ℝ) ^ (ℓ - 1) * (max γ 0 / δ) < ‖x‖ :=
      lt_of_le_of_lt (le_max_right _ _) hgt
    have hV_gt : γ < polyEval V x := by
      have h1 : (n : ℝ) ^ (ℓ - 1) * (max γ 0 / δ) < (n : ℝ) ^ (ℓ - 1) * lpEvenNormPow ℓ x :=
        lt_of_lt_of_le hbound (le_trans hnorm_le_pow hlow)
      have h2 : max γ 0 / δ < lpEvenNormPow ℓ x := lt_of_mul_lt_mul_left h1 hn_pos.le
      have h3 : max γ 0 < δ * lpEvenNormPow ℓ x := by
        have := mul_lt_mul_of_pos_left h2 hδ
        rwa [mul_div_cancel₀ _ hδ.ne'] at this
      exact lt_of_le_of_lt (le_max_left γ 0) (lt_of_lt_of_le h3 (hV_ge x))
    exact not_lt_of_ge hx hV_gt

/-- Boundary counterexample to the literal statement of Theorem 3
(`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:182-198`) at $\beta = 0$: in
$\mathbb{R}^1$ with $N = 1$, $f_0(x) = -x_0$, $\beta = 0$, $\delta = 1$, $\ell = 1$,
$V(x) = 1 + x_0^2$, $p_0 = 0$, $\gamma = 1$, and $q = 1$, every literal hypothesis of
Theorems 2 and 3 holds, yet $\mathcal{B} = \{x : V(x) \le \gamma\} = \{0\}$ is not an absorbing
set because $t \mapsto e^{-t} e_0$ never reaches $\{0\}$ in finite time. -/
theorem theorem3_counterexample_beta_zero :
    ∃ (f : Fin 1 → Fin 1 → MvPolynomial (Fin 1) ℝ)
      (V : MvPolynomial (Fin 1) ℝ) (p : Fin 1 → MvPolynomial (Fin 1) ℝ)
      (q : MvPolynomial (Fin 1) ℝ) (β δ γ : ℝ) (ℓ : ℕ),
      0 ≤ β ∧ 0 < δ ∧ 0 < ℓ ∧ 0 < γ ∧
      Tendsto (polyEval V) (cocompact (EuclideanSpace ℝ (Fin 1))) atTop ∧
      IsSumSq V ∧
      (∀ x : EuclideanSpace ℝ (Fin 1), δ * lpEvenNormPow ℓ x ≤ polyEval V x) ∧
      (∀ i, IsSumSq (p i)) ∧
      (∀ i, IsSumSq (-polyDirectionalDeriv (f i) V -
        p i * (normSqPoly 1 - C β) - C δ * lpEvenPoly 1 ℓ)) ∧
      IsSumSq q ∧
      IsSumSq (-(V - C γ) + q * (normSqPoly 1 - C β)) ∧
      ¬ IsAbsorbingSet (fun i ↦ polyVecEval (f i))
        {x : EuclideanSpace ℝ (Fin 1) | polyEval V x ≤ γ} := by
  let f : Fin 1 → Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ _ ↦ -X 0
  let V : MvPolynomial (Fin 1) ℝ := 1 + (X 0 : MvPolynomial (Fin 1) ℝ) ^ 2
  let p : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ 0
  let q : MvPolynomial (Fin 1) ℝ := 1
  have hV_ge : ∀ x : EuclideanSpace ℝ (Fin 1), (1 : ℝ) * lpEvenNormPow 1 x ≤ polyEval V x := by
    intro x
    simp [V, lpEvenNormPow_def]
  have hV_sos : IsSumSq V := by
    have h : V = 1 * 1 + (X 0 : MvPolynomial (Fin 1) ℝ) * X 0 := by
      dsimp [V]; ring
    rw [h]
    exact (IsSumSq.mul_self 1).add (IsSumSq.mul_self (X 0))
  have hsos2 : ∀ i : Fin 1, IsSumSq (-polyDirectionalDeriv (f i) V -
      p i * (normSqPoly 1 - C (0 : ℝ)) - C (1 : ℝ) * lpEvenPoly 1 1) := by
    intro i
    have hpd : polyDirectionalDeriv (f i) V = -2 * (X 0 : MvPolynomial (Fin 1) ℝ) ^ 2 := by
      rw [polyDirectionalDeriv_def, Fin.sum_univ_one]
      simp only [f, V, map_add, Derivation.map_one_eq_zero, MvPolynomial.pderiv_pow,
        MvPolynomial.pderiv_X, Pi.single_eq_same, zero_add]
      ring
    have hsimp : -polyDirectionalDeriv (f i) V -
        p i * (normSqPoly 1 - C (0 : ℝ)) - C (1 : ℝ) * lpEvenPoly 1 1 =
        (X 0 : MvPolynomial (Fin 1) ℝ) * X 0 := by
      rw [hpd, lpEvenPoly_def, Fin.sum_univ_one]
      simp only [p, map_one, zero_mul, sub_zero, one_mul]
      ring
    rw [hsimp]
    exact IsSumSq.mul_self (X 0)
  have hsos5 : IsSumSq (-(V - C (1 : ℝ)) + q * (normSqPoly 1 - C (0 : ℝ))) := by
    have hzero : -(V - C (1 : ℝ)) + q * (normSqPoly 1 - C (0 : ℝ)) = 0 := by
      rw [normSqPoly_def, Fin.sum_univ_one]
      simp only [V, q, map_one, map_zero, sub_zero, one_mul]
      ring
    rw [hzero]
    exact IsSumSq.zero
  refine ⟨f, V, p, q, 0, 1, 1, 1, le_rfl, zero_lt_one, Nat.one_pos, zero_lt_one,
    tendsto_polyEval_cocompact_of_lpEvenNormPow_le zero_lt_one Nat.one_pos hV_ge,
    hV_sos, hV_ge, fun _ ↦ IsSumSq.zero, hsos2, IsSumSq.one, hsos5, ?_⟩
  intro habs
  let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  rcases (isAbsorbingSet_iff.mp habs).2 {e₀} isCompact_singleton with ⟨tC, _, htC⟩
  let φ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ Real.exp (-t) • e₀
  have hode : IsODESolution (polyVecEval (f 0)) φ := by
    rw [isODESolution_iff]
    intro t
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      have h := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      simpa [Function.comp_def] using h
    have hsmul : HasDerivAt φ ((-Real.exp (-t)) • e₀) t := hexp.smul_const e₀
    have hvec : polyVecEval (f 0) (φ t) = (-Real.exp (-t)) • e₀ := by
      ext j
      fin_cases j
      simp [f, φ, e₀]
    rwa [hvec]
  have hsw : IsSwitchedSolution (fun i ↦ polyVecEval (f i)) (fun _ ↦ 0) e₀ φ := by
    have h0 : φ 0 = e₀ := by simp [φ]
    rw [← h0]
    exact hode.isSwitchedSolution_const 0
  have hmem : polyEval V (φ tC) ≤ 1 :=
    htC (fun _ ↦ 0) (isSwitchingSignal_const 0) e₀ φ hsw rfl tC le_rfl
  have hval : polyEval V (φ tC) = 1 + (Real.exp (-tC)) ^ 2 := by
    simp [V, φ, e₀]
  have hpos : 0 < (Real.exp (-tC)) ^ 2 := sq_pos_of_pos (Real.exp_pos (-tC))
  linarith

private lemma frontier_sublevel_polyEval {n : ℕ} (V : MvPolynomial (Fin n) ℝ) (γ : ℝ) :
    ∀ x ∈ frontier {y : EuclideanSpace ℝ (Fin n) | polyEval V y ≤ γ}, polyEval V x = γ := by
  intro x hx
  have hclosed : IsClosed {y : EuclideanSpace ℝ (Fin n) | polyEval V y ≤ γ} :=
    isClosed_le (continuous_polyEval V) continuous_const
  have hle : polyEval V x ≤ γ := by
    have := hx.1
    rwa [hclosed.closure_eq] at this
  have hopen : IsOpen {y : EuclideanSpace ℝ (Fin n) | polyEval V y < γ} :=
    isOpen_lt (continuous_polyEval V) continuous_const
  have hsub : {y : EuclideanSpace ℝ (Fin n) | polyEval V y < γ} ⊆
      interior {y : EuclideanSpace ℝ (Fin n) | polyEval V y ≤ γ} :=
    interior_maximal
      (fun _ (hy : polyEval V _ < γ) ↦ show polyEval V _ ≤ γ from le_of_lt hy) hopen
  have hnotlt : ¬ (polyEval V x < γ) := fun hlt ↦ hx.2 (hsub hlt)
  linarith

/-- Helper for the $\beta = 0$ common-Lyapunov case: when $\beta = 0$, $V(0) < \gamma$, and the
SOS certificate (2) holds, $\{x : V(x) \le \gamma\}$ is a compact absorbing set without needing
a separate multiplier $q$. -/
private theorem isAbsorbingSet_sublevel_of_beta_zero {n N ℓ : ℕ} [NeZero n] [NeZero N]
    {f : Fin N → Fin n → MvPolynomial (Fin n) ℝ}
    {V : MvPolynomial (Fin n) ℝ} {p : Fin N → MvPolynomial (Fin n) ℝ}
    {δ γ : ℝ} (hδ : 0 < δ) (hℓ : 0 < ℓ)
    (hV_ge : ∀ x : EuclideanSpace ℝ (Fin n), δ * lpEvenNormPow ℓ x ≤ polyEval V x)
    (hV0 : polyEval V 0 < γ)
    (hp : ∀ i, IsSumSq (p i))
    (hsos : ∀ i, IsSumSq (-polyDirectionalDeriv (f i) V -
      p i * (normSqPoly n - C (0 : ℝ)) - C δ * lpEvenPoly n ℓ)) :
    IsCompact {x : EuclideanSpace ℝ (Fin n) | polyEval V x ≤ γ} ∧
      IsAbsorbingSet (fun i ↦ polyVecEval (f i))
        {x : EuclideanSpace ℝ (Fin n) | polyEval V x ≤ γ} := by
  let B : Set (EuclideanSpace ℝ (Fin n)) := {x | polyEval V x ≤ γ}
  have hB_compact : IsCompact B := isCompact_sublevel_of_lpEvenNormPow_le hδ hℓ hV_ge
  have hopen : IsOpen {x : EuclideanSpace ℝ (Fin n) | polyEval V x < γ} :=
    isOpen_lt (continuous_polyEval V) continuous_const
  rcases Metric.isOpen_iff.mp hopen 0 hV0 with ⟨r, hr_pos, hr_sub⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ (ℓ - 1) :=
    pow_pos (Nat.cast_pos.mpr (NeZero.pos n)) (ℓ - 1)
  let ρ : ℝ := δ * ((r ^ 2) ^ ℓ / (n : ℝ) ^ (ℓ - 1))
  have hρ_pos : 0 < ρ := mul_pos hδ (div_pos (pow_pos (sq_pos_of_pos hr_pos) ℓ) hn_pos)
  have hdot : ∀ x ∈ Bᶜ,
      maxDirectionalDeriv (fun i ↦ polyVecEval (f i)) (polyEval V) x ≤ -ρ := by
    intro x hx
    have hVgt : γ < polyEval V x := by simpa [B] using hx
    have hr_le : r ≤ ‖x‖ := by
      by_contra hlt
      push Not at hlt
      have hmem : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r := by
        simpa [Metric.mem_ball, dist_zero_right] using hlt
      exact not_lt_of_ge (le_of_lt (hr_sub hmem)) hVgt
    have hr2_le : r ^ 2 ≤ ‖x‖ ^ 2 := by nlinarith [hr_pos, norm_nonneg x]
    have hpow : (r ^ 2) ^ ℓ ≤ (n : ℝ) ^ (ℓ - 1) * lpEvenNormPow ℓ x :=
      le_trans (pow_le_pow_left₀ (sq_nonneg r) hr2_le ℓ) (norm_sq_pow_le_mul_lpEvenNormPow hℓ x)
    have hdiv : (r ^ 2) ^ ℓ / (n : ℝ) ^ (ℓ - 1) ≤ lpEvenNormPow ℓ x := by
      rw [div_le_iff₀ hn_pos]
      linarith
    rw [maxDirectionalDeriv_le_iff]
    intro i
    have h1 := inner_gradient_polyEval_le_neg_lpEven (hp i) (hsos i) (sq_nonneg ‖x‖)
    have h2 : ρ ≤ δ * lpEvenNormPow ℓ x := mul_le_mul_of_nonneg_left hdiv hδ.le
    linarith
  refine ⟨hB_compact, isAbsorbingSet_of_lyapunov_boundary (contDiff_one_polyEval V) hB_compact
    hρ_pos (frontier_sublevel_polyEval V γ) (fun x hx ↦ by simpa [B] using hx) hdot⟩

/-- Sharp repaired Theorem 3
(`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:182-198`): under the SOS certificates
(2) and (5) with $\beta \ge 0$, $\delta > 0$, $\ell \ge 1$,
$\delta \|x\|_{2\ell}^{2\ell} \le V(x)$, and the minimal side condition
$0 < \beta \lor V(0) < \gamma$ (excluding the degenerate $\beta = 0, V(0) = \gamma$ case of
`theorem3_counterexample_beta_zero`), the sublevel set
$\mathcal{B} = \{x \in \mathbb{R}^n : V(x) \le \gamma\}$ is compact and is an absorbing set. -/
theorem isAbsorbingSet_sublevel_of_sos {n N ℓ : ℕ} [NeZero n] [NeZero N]
    {f : Fin N → Fin n → MvPolynomial (Fin n) ℝ}
    {V : MvPolynomial (Fin n) ℝ} {p : Fin N → MvPolynomial (Fin n) ℝ}
    {q : MvPolynomial (Fin n) ℝ} {β δ γ : ℝ}
    (hβ : 0 ≤ β) (hδ : 0 < δ) (hℓ : 0 < ℓ)
    (hV_ge : ∀ x : EuclideanSpace ℝ (Fin n), δ * lpEvenNormPow ℓ x ≤ polyEval V x)
    (hp : ∀ i, IsSumSq (p i))
    (hsos2 : ∀ i, IsSumSq (-polyDirectionalDeriv (f i) V -
      p i * (normSqPoly n - C β) - C δ * lpEvenPoly n ℓ))
    (hq : IsSumSq q)
    (hsos5 : IsSumSq (-(V - C γ) + q * (normSqPoly n - C β)))
    (hside : 0 < β ∨ polyEval V 0 < γ) :
    IsCompact {x : EuclideanSpace ℝ (Fin n) | polyEval V x ≤ γ} ∧
      IsAbsorbingSet (fun i ↦ polyVecEval (f i))
        {x : EuclideanSpace ℝ (Fin n) | polyEval V x ≤ γ} := by
  by_cases hβ_pos : 0 < β
  · let B : Set (EuclideanSpace ℝ (Fin n)) := {x | polyEval V x ≤ γ}
    have hB_compact : IsCompact B := isCompact_sublevel_of_lpEvenNormPow_le hδ hℓ hV_ge
    rcases maxDirectionalDeriv_le_neg_on_norm_sq_ge hβ_pos hδ hℓ hp hsos2 with
      ⟨β', hβ'_pos, hdecay⟩
    have hρ_pos : 0 < δ * β' := mul_pos hδ hβ'_pos
    have hdot : ∀ x ∈ Bᶜ,
        maxDirectionalDeriv (fun i ↦ polyVecEval (f i)) (polyEval V) x ≤ -(δ * β') := by
      intro x hx
      have hVgt : γ < polyEval V x := by simpa [B] using hx
      have h5 : 0 ≤ polyEval (-(V - C γ) + q * (normSqPoly n - C β)) x :=
        polyEval_nonneg_of_isSumSq hsos5 x
      simp only [polyEval_add, polyEval_neg, polyEval_sub, polyEval_C, polyEval_mul,
        polyEval_normSqPoly] at h5
      have hq_nonneg : 0 ≤ polyEval q x := polyEval_nonneg_of_isSumSq hq x
      have hprod_pos : 0 < polyEval q x * (‖x‖ ^ 2 - β) := by linarith
      have hnorm_gt : β < ‖x‖ ^ 2 := by
        by_contra hle
        push Not at hle
        have hnonpos : polyEval q x * (‖x‖ ^ 2 - β) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hq_nonneg (sub_nonpos.mpr hle)
        linarith
      exact hdecay x hnorm_gt.le
    refine ⟨hB_compact, isAbsorbingSet_of_lyapunov_boundary (contDiff_one_polyEval V) hB_compact
      hρ_pos (frontier_sublevel_polyEval V γ) (fun x hx ↦ by simpa [B] using hx) hdot⟩
  · have hβ_zero : β = 0 := le_antisymm (not_lt.mp hβ_pos) hβ
    have hV0 : polyEval V 0 < γ := hside.resolve_left hβ_pos
    subst hβ_zero
    exact isAbsorbingSet_sublevel_of_beta_zero hδ hℓ hV_ge hV0 hp hsos2

/-- Specialization of repaired Theorem 3 when $\beta > 0$. -/
theorem isAbsorbingSet_sublevel_of_sos_of_beta_pos {n N ℓ : ℕ} [NeZero n] [NeZero N]
    {f : Fin N → Fin n → MvPolynomial (Fin n) ℝ}
    {V : MvPolynomial (Fin n) ℝ} {p : Fin N → MvPolynomial (Fin n) ℝ}
    {q : MvPolynomial (Fin n) ℝ} {β δ γ : ℝ}
    (hβ : 0 < β) (hδ : 0 < δ) (hℓ : 0 < ℓ)
    (hV_ge : ∀ x : EuclideanSpace ℝ (Fin n), δ * lpEvenNormPow ℓ x ≤ polyEval V x)
    (hp : ∀ i, IsSumSq (p i))
    (hsos2 : ∀ i, IsSumSq (-polyDirectionalDeriv (f i) V -
      p i * (normSqPoly n - C β) - C δ * lpEvenPoly n ℓ))
    (hq : IsSumSq q)
    (hsos5 : IsSumSq (-(V - C γ) + q * (normSqPoly n - C β))) :
    IsCompact {x : EuclideanSpace ℝ (Fin n) | polyEval V x ≤ γ} ∧
      IsAbsorbingSet (fun i ↦ polyVecEval (f i))
        {x : EuclideanSpace ℝ (Fin n) | polyEval V x ≤ γ} :=
  isAbsorbingSet_sublevel_of_sos hβ.le hδ hℓ hV_ge hp hsos2 hq hsos5 (Or.inl hβ)

/-- Specialization of repaired Theorem 3 when $V(0) < \gamma$ (valid for all $\beta \ge 0$). -/
theorem isAbsorbingSet_sublevel_of_sos_of_eval_zero_lt {n N ℓ : ℕ} [NeZero n] [NeZero N]
    {f : Fin N → Fin n → MvPolynomial (Fin n) ℝ}
    {V : MvPolynomial (Fin n) ℝ} {p : Fin N → MvPolynomial (Fin n) ℝ}
    {q : MvPolynomial (Fin n) ℝ} {β δ γ : ℝ}
    (hβ : 0 ≤ β) (hδ : 0 < δ) (hℓ : 0 < ℓ)
    (hV_ge : ∀ x : EuclideanSpace ℝ (Fin n), δ * lpEvenNormPow ℓ x ≤ polyEval V x)
    (hp : ∀ i, IsSumSq (p i))
    (hsos2 : ∀ i, IsSumSq (-polyDirectionalDeriv (f i) V -
      p i * (normSqPoly n - C β) - C δ * lpEvenPoly n ℓ))
    (hq : IsSumSq q)
    (hsos5 : IsSumSq (-(V - C γ) + q * (normSqPoly n - C β)))
    (hV0 : polyEval V 0 < γ) :
    IsCompact {x : EuclideanSpace ℝ (Fin n) | polyEval V x ≤ γ} ∧
      IsAbsorbingSet (fun i ↦ polyVecEval (f i))
        {x : EuclideanSpace ℝ (Fin n) | polyEval V x ≤ γ} :=
  isAbsorbingSet_sublevel_of_sos hβ hδ hℓ hV_ge hp hsos2 hq hsos5 (Or.inr hV0)

/-- Remark on common Lyapunov functions at $\beta = 0$
(`Sufficient_Stability_for_a_Class_of_Switched_Systems.tex:206-207`): when $\beta = 0$,
$V(0) = 0$, and $\gamma > 0$, the SOS certificate (2) alone (without a separate multiplier $q$)
ensures that $\{x : V(x) \le \gamma\}$ is a compact absorbing set. -/
theorem isAbsorbingSet_sublevel_of_beta_zero_of_eval_zero_eq_zero {n N ℓ : ℕ}
    [NeZero n] [NeZero N]
    {f : Fin N → Fin n → MvPolynomial (Fin n) ℝ}
    {V : MvPolynomial (Fin n) ℝ} {p : Fin N → MvPolynomial (Fin n) ℝ}
    {δ γ : ℝ} (hδ : 0 < δ) (hℓ : 0 < ℓ) (hγ : 0 < γ)
    (hV_ge : ∀ x : EuclideanSpace ℝ (Fin n), δ * lpEvenNormPow ℓ x ≤ polyEval V x)
    (hV0 : polyEval V 0 = 0)
    (hp : ∀ i, IsSumSq (p i))
    (hsos : ∀ i, IsSumSq (-polyDirectionalDeriv (f i) V -
      p i * (normSqPoly n - C (0 : ℝ)) - C δ * lpEvenPoly n ℓ)) :
    IsCompact {x : EuclideanSpace ℝ (Fin n) | polyEval V x ≤ γ} ∧
      IsAbsorbingSet (fun i ↦ polyVecEval (f i))
        {x : EuclideanSpace ℝ (Fin n) | polyEval V x ≤ γ} :=
  isAbsorbingSet_sublevel_of_beta_zero hδ hℓ hV_ge (hV0.symm ▸ hγ) hp hsos

/-- Joint non-vacuity witness in $\mathbb{R}^2$ ($n = 2$, $N = 2$) with two distinct subsystems
$f_0(x) = (-x_0, -2x_1)$ and $f_1(x) = (-2x_0, -x_1)$, $V(x) = x_0^2 + x_1^2$,
$\beta = 1$, $\delta = 1$, $\ell = 1$, $\gamma = 2$, $p_i = 0$, $q = 1$: all hypotheses of
repaired Theorem 3 hold jointly and yield a compact absorbing set. -/
theorem theorem3_nonvacuity_witness_dim2 :
    ∃ (f : Fin 2 → Fin 2 → MvPolynomial (Fin 2) ℝ)
      (V : MvPolynomial (Fin 2) ℝ) (p : Fin 2 → MvPolynomial (Fin 2) ℝ)
      (q : MvPolynomial (Fin 2) ℝ) (β δ γ : ℝ) (ℓ : ℕ),
      polyVecEval (f 0) ≠ polyVecEval (f 1) ∧
      0 < β ∧ 0 < δ ∧ 0 < ℓ ∧ 0 < γ ∧
      IsSumSq V ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), δ * lpEvenNormPow ℓ x ≤ polyEval V x) ∧
      (∀ i, IsSumSq (p i)) ∧
      (∀ i, IsSumSq (-polyDirectionalDeriv (f i) V -
        p i * (normSqPoly 2 - C β) - C δ * lpEvenPoly 2 ℓ)) ∧
      IsSumSq q ∧
      IsSumSq (-(V - C γ) + q * (normSqPoly 2 - C β)) ∧
      IsCompact {x : EuclideanSpace ℝ (Fin 2) | polyEval V x ≤ γ} ∧
      IsAbsorbingSet (fun i ↦ polyVecEval (f i))
        {x : EuclideanSpace ℝ (Fin 2) | polyEval V x ≤ γ} := by
  let f : Fin 2 → Fin 2 → MvPolynomial (Fin 2) ℝ := fun i j ↦
    if i = 0 then (if j = 0 then -X 0 else -C (2 : ℝ) * X 1)
    else (if j = 0 then -C (2 : ℝ) * X 0 else -X 1)
  let V : MvPolynomial (Fin 2) ℝ :=
    (X 0 : MvPolynomial (Fin 2) ℝ) ^ 2 + (X 1 : MvPolynomial (Fin 2) ℝ) ^ 2
  let p : Fin 2 → MvPolynomial (Fin 2) ℝ := fun _ ↦ 0
  let q : MvPolynomial (Fin 2) ℝ := 1
  have hne : polyVecEval (f 0) ≠ polyVecEval (f 1) := by
    intro heq
    let e₀ : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun j : Fin 2 ↦ if j = 0 then (1 : ℝ) else 0)
    have h0 := congr_fun (congr_arg (fun g ↦ (g e₀ : Fin 2 → ℝ)) heq) 0
    simp [f, e₀] at h0
  have hV_sos : IsSumSq V := by
    have h : V = (X 0 : MvPolynomial (Fin 2) ℝ) * X 0 + (X 1 : MvPolynomial (Fin 2) ℝ) * X 1 := by
      dsimp [V]; ring
    rw [h]
    exact (IsSumSq.mul_self (X 0)).add (IsSumSq.mul_self (X 1))
  have hV_ge : ∀ x : EuclideanSpace ℝ (Fin 2), (1 : ℝ) * lpEvenNormPow 1 x ≤ polyEval V x := by
    intro x
    simp [V, lpEvenNormPow_def, Fin.sum_univ_two]
  have hC2 : (C (2 : ℝ) : MvPolynomial (Fin 2) ℝ) = 2 := map_ofNat C 2
  have hsos2 : ∀ i : Fin 2, IsSumSq (-polyDirectionalDeriv (f i) V -
      p i * (normSqPoly 2 - C (1 : ℝ)) - C (1 : ℝ) * lpEvenPoly 2 1) := by
    rw [Fin.forall_fin_two]
    constructor
    · have h0 : -polyDirectionalDeriv (f 0) V -
          p 0 * (normSqPoly 2 - C (1 : ℝ)) - C (1 : ℝ) * lpEvenPoly 2 1 =
          (X 0 : MvPolynomial (Fin 2) ℝ) * X 0 + (X 1 : MvPolynomial (Fin 2) ℝ) * X 1 +
            (X 1 : MvPolynomial (Fin 2) ℝ) * X 1 + (X 1 : MvPolynomial (Fin 2) ℝ) * X 1 := by
        rw [polyDirectionalDeriv_def, lpEvenPoly_def, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [f, V, p, hC2, ite_true, ite_false, Fin.isValue, Fin.one_eq_zero_iff,
          OfNat.ofNat_ne_one, map_add, map_one, zero_mul, sub_zero, one_mul,
          MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X, Pi.single_eq_same,
          Pi.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide),
          Pi.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
        ring
      rw [h0]
      exact (((IsSumSq.mul_self (X 0)).add (IsSumSq.mul_self (X 1))).add
        (IsSumSq.mul_self (X 1))).add (IsSumSq.mul_self (X 1))
    · have h1 : -polyDirectionalDeriv (f 1) V -
          p 1 * (normSqPoly 2 - C (1 : ℝ)) - C (1 : ℝ) * lpEvenPoly 2 1 =
          (X 0 : MvPolynomial (Fin 2) ℝ) * X 0 + (X 0 : MvPolynomial (Fin 2) ℝ) * X 0 +
            (X 0 : MvPolynomial (Fin 2) ℝ) * X 0 + (X 1 : MvPolynomial (Fin 2) ℝ) * X 1 := by
        rw [polyDirectionalDeriv_def, lpEvenPoly_def, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [f, V, p, hC2, ite_true, ite_false, Fin.isValue, Fin.one_eq_zero_iff,
          OfNat.ofNat_ne_one, map_add, map_one, zero_mul, sub_zero, one_mul,
          MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X, Pi.single_eq_same,
          Pi.single_eq_of_ne (show (0 : Fin 2) ≠ 1 by decide),
          Pi.single_eq_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
        ring
      rw [h1]
      exact (((IsSumSq.mul_self (X 0)).add (IsSumSq.mul_self (X 0))).add
        (IsSumSq.mul_self (X 0))).add (IsSumSq.mul_self (X 1))
  have hsos5 : IsSumSq (-(V - C (2 : ℝ)) + q * (normSqPoly 2 - C (1 : ℝ))) := by
    have hone : -(V - C (2 : ℝ)) + q * (normSqPoly 2 - C (1 : ℝ)) = 1 := by
      rw [normSqPoly_def, Fin.sum_univ_two]
      simp only [V, q, hC2, map_one, one_mul]
      ring
    rw [hone]
    exact IsSumSq.one
  have hmain := isAbsorbingSet_sublevel_of_sos_of_beta_pos
    (β := 1) (δ := 1) (γ := 2) (ℓ := 1)
    zero_lt_one zero_lt_one Nat.one_pos hV_ge (fun _ ↦ IsSumSq.zero) hsos2 IsSumSq.one hsos5
  exact ⟨f, V, p, q, 1, 1, 2, 1, hne, zero_lt_one, zero_lt_one, Nat.one_pos, by norm_num,
    hV_sos, hV_ge, fun _ ↦ IsSumSq.zero, hsos2, IsSumSq.one, hsos5, hmain.1, hmain.2⟩

end Papers.arxiv_2306_09757
