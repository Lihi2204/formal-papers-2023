module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alberto De Marchi, "Mixed-integer linearity in nonlinear optimization: a trust region approach",
arXiv:2310.17285 (v3), https://arxiv.org/abs/2310.17285. Original paper copyright (c) 2023 Alberto
De Marchi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import «Papers».arxiv_2310_17285.ProblemSetup

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Partial Taylor Expansion and Partial Lipschitz Constant (`arXiv:2310.17285v3`)

This module formalizes the partial Lipschitz constant $L$ of $\nabla f$ with respect to the
continuous variables and the partial Taylor upper bound from Section 3 of Alberto De Marchi,
*Mixed-integer linearity in nonlinear optimization: a trust region approach* (`arXiv:2310.17285v3`):

- The set of continuous-coordinate gradient difference quotients `partialLipQuotients` and its
  supremum `partialLipConst`.
- Finiteness (`BddAbove`) and nonnegativity of `partialLipConst` on compact domains under
  `IsC1LocLipGrad` and `IsLinearInIntVars`, together with the Lipschitz bound
  `l1Norm_gradient_sub_le_partialLipConst_mul`.
- The partial Taylor quadratic upper bound `sub_le_inner_add_partialLipConst_mul_sq` on compact
  convex sets, the bounded-set existential bound `exists_pos_partialLip_bound`, and its
  specialization to feasible trust-region balls `exists_pos_partialLip_bound_on_plClosedBall`.

## Main declarations

- `Papers.«arxiv-2310.17285».partialLipQuotients`,
  `Papers.«arxiv-2310.17285».partialLipConst`,
  `Papers.«arxiv-2310.17285».bddAbove_partialLipQuotients`,
  `Papers.«arxiv-2310.17285».partialLipConst_nonneg`,
  `Papers.«arxiv-2310.17285».l1Norm_gradient_sub_le_partialLipConst_mul`.
- `Papers.«arxiv-2310.17285».sub_le_inner_add_partialLipConst_mul_sq`,
  `Papers.«arxiv-2310.17285».exists_pos_partialLip_bound`,
  `Papers.«arxiv-2310.17285».exists_pos_partialLip_bound_on_plClosedBall`.

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2310.17285v3`),
Section 3, Lemma `\label{lem:partialTaylor}`.

## Formalization notes

In Lemma `\label{lem:partialTaylor}` (`manuscript.tex:605-630`), the quadratic upper bound is
stated for an arbitrary nonempty compact set $\Omega \subseteq \mathrm{dom}\, f$, while the
proof (`manuscript.tex:639`) integrates along the continuous-coordinate segment to
$\widehat{x} = (u_2, z_1)$. Without convexity of $\Omega$, the bound fails (counterexample
`counterexample_partialTaylor_nonconvex` in `ErrataCounterexamples.lean`). Here
`sub_le_inner_add_partialLipConst_mul_sq` proves the sharp amended bound for all $x_1, x_2 \in
\Omega$ on every compact convex set $\Omega \subseteq \mathrm{dom}\, f$; see
`Papers/arxiv-2310.17285/README.md` (`## Formalization Notes`).
-/

public section

open Filter Set
open scoped BigOperators InnerProductSpace NNReal Topology

namespace Papers.arxiv_2310_17285

/-! ### Partial Lipschitz constant -/

section PartialLipConst

variable {n : ℕ}

/-- The set of difference quotients
$\|\nabla f(x_1) - \nabla f(x_2)\|_1 / \|u_1 - u_2\|_\infty$ for $x_1, x_2 \in \Omega$ with
$u_1 \neq u_2$. -/
@[expose] def partialLipQuotients (f : EuclideanSpace ℝ (Fin n) → ℝ) (I : Finset (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) : Set ℝ :=
  {r | ∃ x₁ ∈ Ω, ∃ x₂ ∈ Ω, realInfNorm I (x₁ - x₂) ≠ 0 ∧
    r = l1Norm (gradient f x₁ - gradient f x₂) / realInfNorm I (x₁ - x₂)}

/-- Definitional unfolding of `partialLipQuotients`. -/
theorem partialLipQuotients_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (I : Finset (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    partialLipQuotients f I Ω =
      {r | ∃ x₁ ∈ Ω, ∃ x₂ ∈ Ω, realInfNorm I (x₁ - x₂) ≠ 0 ∧
        r = l1Norm (gradient f x₁ - gradient f x₂) / realInfNorm I (x₁ - x₂)} := rfl

@[simp, grind =]
theorem mem_partialLipQuotients_iff {f : EuclideanSpace ℝ (Fin n) → ℝ} {I : Finset (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {r : ℝ} :
    r ∈ partialLipQuotients f I Ω ↔
      ∃ x₁ ∈ Ω, ∃ x₂ ∈ Ω, realInfNorm I (x₁ - x₂) ≠ 0 ∧
        r = l1Norm (gradient f x₁ - gradient f x₂) / realInfNorm I (x₁ - x₂) := Iff.rfl

/-- The partial Lipschitz constant $L$ of $\nabla f$ on $\Omega$ with respect to the continuous
variables (`i ∉ I`), defined as the supremum of `partialLipQuotients f I Ω`. -/
@[expose] noncomputable def partialLipConst (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (I : Finset (Fin n)) (Ω : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sSup (partialLipQuotients f I Ω)

/-- Definitional unfolding of `partialLipConst`. -/
theorem partialLipConst_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (I : Finset (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    partialLipConst f I Ω = sSup (partialLipQuotients f I Ω) := rfl

private lemma exists_lipschitzOnWith_of_compact
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : LocallyLipschitz g) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompact Ω) :
    ∃ K : ℝ≥0, LipschitzOnWith K g Ω := by
  classical
  rcases Ω.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, LipschitzOnWith.of_dist_le_mul fun _ hx ↦ False.elim hx⟩
  have hloc : ∀ x ∈ Ω, ∃ (K : ℝ≥0) (r : ℝ), 0 < r ∧ LipschitzOnWith K g (Metric.ball x r) := by
    intro x _
    obtain ⟨K, t, ht, hKt⟩ := hg x
    obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_ball.mem_iff.mp ht
    exact ⟨K, r, hr, hKt.mono hsub⟩
  choose K r hr hLip using fun x (hx : x ∈ Ω) ↦ hloc x hx
  obtain ⟨S, hS_cov⟩ := hΩ.elim_finite_subcover
    (fun x : Ω ↦ Metric.ball x.1 (r x.1 x.2 / 2))
    (fun _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hr x hx))⟩)
  have hS_ne : S.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨p, hpS, _⟩ := Set.mem_iUnion₂.mp (hS_cov hx₀)
    exact ⟨p, hpS⟩
  let δ : ℝ := S.inf' hS_ne fun p ↦ r p.1 p.2 / 2
  have hδ : 0 < δ := (Finset.lt_inf'_iff hS_ne).mpr fun p _ ↦ half_pos (hr p.1 p.2)
  let M : ℝ≥0 := S.sup fun p ↦ K p.1 p.2
  obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp
    (hΩ.image hg.continuous).isBounded
  let B₀ : ℝ := max B 0
  let C : ℝ≥0 := ⟨(2 * B₀) / δ, by positivity⟩
  refine ⟨max M C, LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  by_cases hdist : dist x₁ x₂ < δ
  · obtain ⟨p, hpS, hx₁p⟩ := Set.mem_iUnion₂.mp (hS_cov hx₁)
    have hδp : δ ≤ r p.1 p.2 / 2 := Finset.inf'_le (fun q : Ω ↦ r q.1 q.2 / 2) hpS
    have hx₁_ball : x₁ ∈ Metric.ball p.1 (r p.1 p.2) :=
      Metric.ball_subset_ball (half_le_self (hr p.1 p.2).le) hx₁p
    have hx₂_ball : x₂ ∈ Metric.ball p.1 (r p.1 p.2) := by
      rw [Metric.mem_ball] at hx₁p ⊢
      calc dist x₂ p.1 ≤ dist x₂ x₁ + dist x₁ p.1 := dist_triangle x₂ x₁ p.1
        _ = dist x₁ x₂ + dist x₁ p.1 := by rw [dist_comm]
        _ < δ + r p.1 p.2 / 2 := add_lt_add hdist hx₁p
        _ ≤ r p.1 p.2 / 2 + r p.1 p.2 / 2 := by linarith
        _ = r p.1 p.2 := add_halves _
    have hKp : (K p.1 p.2 : ℝ) ≤ (max M C : ℝ) :=
      NNReal.coe_le_coe.mpr ((Finset.le_sup hpS).trans (le_max_left M C))
    calc dist (g x₁) (g x₂) ≤ (K p.1 p.2 : ℝ) * dist x₁ x₂ :=
          (hLip p.1 p.2).dist_le_mul x₁ hx₁_ball x₂ hx₂_ball
      _ ≤ (max M C : ℝ) * dist x₁ x₂ :=
          mul_le_mul_of_nonneg_right hKp dist_nonneg
  · push Not at hdist
    have hx₁B : ‖g x₁‖ ≤ B₀ := by
      have h1 : ‖g x₁‖ ≤ B := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hB ⟨x₁, hx₁, rfl⟩
      exact h1.trans (le_max_left B 0)
    have hx₂B : ‖g x₂‖ ≤ B₀ := by
      have h2 : ‖g x₂‖ ≤ B := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hB ⟨x₂, hx₂, rfl⟩
      exact h2.trans (le_max_left B 0)
    have hC : (C : ℝ) ≤ (max M C : ℝ) := NNReal.coe_le_coe.mpr (le_max_right M C)
    calc dist (g x₁) (g x₂) = ‖g x₁ - g x₂‖ := dist_eq_norm _ _
      _ ≤ ‖g x₁‖ + ‖g x₂‖ := norm_sub_le _ _
      _ ≤ 2 * B₀ := by linarith
      _ = (C : ℝ) * δ := by dsimp [C]; exact (div_mul_cancel₀ _ hδ.ne').symm
      _ ≤ (C : ℝ) * dist x₁ x₂ := mul_le_mul_of_nonneg_left hdist C.coe_nonneg
      _ ≤ (max M C : ℝ) * dist x₁ x₂ := mul_le_mul_of_nonneg_right hC dist_nonneg

/-- Under `IsC1LocLipGrad` and `IsLinearInIntVars`, the set `partialLipQuotients f I Ω` is
bounded above whenever `Ω` is compact (`L < ∞`). -/
theorem bddAbove_partialLipQuotients {f : EuclideanSpace ℝ (Fin n) → ℝ} {I : Finset (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hC1 : IsC1LocLipGrad f)
    (hlin : IsLinearInIntVars I f) (hΩ : IsCompact Ω) :
    BddAbove (partialLipQuotients f I Ω) := by
  let mix : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ realPart I p.1 + intPart I p.2
  have hmix_cont : Continuous mix :=
    ((realPart I).continuous.comp continuous_fst).add ((intPart I).continuous.comp continuous_snd)
  let Ω' : Set (EuclideanSpace ℝ (Fin n)) := Ω ∪ mix '' (Ω ×ˢ Ω)
  have hΩ' : IsCompact Ω' := hΩ.union ((hΩ.prod hΩ).image hmix_cont)
  obtain ⟨K, hLip⟩ := exists_lipschitzOnWith_of_compact hC1.2 hΩ'
  refine ⟨Real.sqrt n * (K : ℝ) * Real.sqrt n, ?_⟩
  rintro _ ⟨x₁, hx₁, x₂, hx₂, hinf_ne, rfl⟩
  have hinf_pos : 0 < realInfNorm I (x₁ - x₂) :=
    lt_of_le_of_ne (realInfNorm_nonneg I (x₁ - x₂)) (Ne.symm hinf_ne)
  let xtilde : EuclideanSpace ℝ (Fin n) := mix (x₁, x₂)
  have hxtilde_mem : xtilde ∈ Ω' := Or.inr ⟨(x₁, x₂), ⟨hx₁, hx₂⟩, rfl⟩
  have hx₂_mem : x₂ ∈ Ω' := Or.inl hx₂
  have hrp : realPart I x₁ = realPart I xtilde := by simp [xtilde, mix]
  have hgrad_eq : gradient f x₁ = gradient f xtilde :=
    hlin.gradient_eq_of_realPart_eq hC1.differentiable hrp
  have hdiff_eq : xtilde - x₂ = realPart I (x₁ - x₂) := by
    ext i; by_cases hi : i ∈ I <;> simp [xtilde, mix, hi]
  have hnorm_grad : ‖gradient f x₁ - gradient f x₂‖ ≤
      (K : ℝ) * (Real.sqrt n * realInfNorm I (x₁ - x₂)) := by
    calc ‖gradient f x₁ - gradient f x₂‖
        = dist (gradient f xtilde) (gradient f x₂) := by rw [hgrad_eq, dist_eq_norm]
      _ ≤ (K : ℝ) * dist xtilde x₂ := hLip.dist_le_mul xtilde hxtilde_mem x₂ hx₂_mem
      _ = (K : ℝ) * ‖realPart I (x₁ - x₂)‖ := by rw [dist_eq_norm, hdiff_eq]
      _ ≤ (K : ℝ) * (Real.sqrt n * realInfNorm I (x₁ - x₂)) :=
          mul_le_mul_of_nonneg_left (norm_realPart_le_sqrt_mul_realInfNorm I (x₁ - x₂))
            K.coe_nonneg
  have hl1 : l1Norm (gradient f x₁ - gradient f x₂) ≤
      (Real.sqrt n * (K : ℝ) * Real.sqrt n) * realInfNorm I (x₁ - x₂) := by
    calc l1Norm (gradient f x₁ - gradient f x₂)
        ≤ Real.sqrt n * ‖gradient f x₁ - gradient f x₂‖ := l1Norm_le_sqrt_mul_norm _
      _ ≤ Real.sqrt n * ((K : ℝ) * (Real.sqrt n * realInfNorm I (x₁ - x₂))) :=
          mul_le_mul_of_nonneg_left hnorm_grad (Real.sqrt_nonneg n)
      _ = (Real.sqrt n * (K : ℝ) * Real.sqrt n) * realInfNorm I (x₁ - x₂) := by ring
  exact (div_le_iff₀ hinf_pos).mpr hl1

/-- Nonnegativity of `partialLipConst`. -/
theorem partialLipConst_nonneg (f : EuclideanSpace ℝ (Fin n) → ℝ) (I : Finset (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    0 ≤ partialLipConst f I Ω := by
  rw [partialLipConst_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨x₁, _, x₂, _, _, rfl⟩
  exact div_nonneg (l1Norm_nonneg _) (realInfNorm_nonneg _ _)

/-- Partial Lipschitz bound for `l1Norm (gradient f x₁ - gradient f x₂)` on a compact set `Ω`. -/
theorem l1Norm_gradient_sub_le_partialLipConst_mul {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {I : Finset (Fin n)} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hC1 : IsC1LocLipGrad f)
    (hlin : IsLinearInIntVars I f) (hΩ : IsCompact Ω)
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)} (hx₁ : x₁ ∈ Ω) (hx₂ : x₂ ∈ Ω) :
    l1Norm (gradient f x₁ - gradient f x₂) ≤ partialLipConst f I Ω * realInfNorm I (x₁ - x₂) := by
  by_cases h0 : realInfNorm I (x₁ - x₂) = 0
  · have hrp0 : realPart I (x₁ - x₂) = 0 := (realInfNorm_eq_zero_iff I (x₁ - x₂)).mp h0
    have hrp : realPart I x₁ = realPart I x₂ := sub_eq_zero.mp (by simpa [map_sub] using hrp0)
    have hgrad : gradient f x₁ = gradient f x₂ :=
      hlin.gradient_eq_of_realPart_eq hC1.differentiable hrp
    simp [h0, hgrad, l1Norm_def]
  · have hpos : 0 < realInfNorm I (x₁ - x₂) :=
      lt_of_le_of_ne (realInfNorm_nonneg I (x₁ - x₂)) (Ne.symm h0)
    have hmem : l1Norm (gradient f x₁ - gradient f x₂) / realInfNorm I (x₁ - x₂) ∈
        partialLipQuotients f I Ω := ⟨x₁, hx₁, x₂, hx₂, h0, rfl⟩
    exact (div_le_iff₀ hpos).mp
      (le_csSup (bddAbove_partialLipQuotients hC1 hlin hΩ) hmem)

end PartialLipConst

/-! ### Partial Taylor upper bound -/

section PartialTaylorBound

variable {n : ℕ}

/-- Partial Taylor upper bound on a compact convex set `Ω`: for all `x₁ ∈ Ω` and `x₂ ∈ Ω`,
`f x₂ ≤ f x₁ + ⟪gradient f x₁, x₂ - x₁⟫_ℝ +
  (partialLipConst f I Ω / 2) * (realInfNorm I (x₂ - x₁)) ^ 2`. -/
theorem sub_le_inner_add_partialLipConst_mul_sq {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {I : Finset (Fin n)} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hC1 : IsC1LocLipGrad f)
    (hlin : IsLinearInIntVars I f) (hΩ_comp : IsCompact Ω) (hΩ_conv : Convex ℝ Ω)
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)} (hx₁ : x₁ ∈ Ω) (hx₂ : x₂ ∈ Ω) :
    f x₂ ≤ f x₁ + ⟪gradient f x₁, x₂ - x₁⟫_ℝ +
      (partialLipConst f I Ω / 2) * (realInfNorm I (x₂ - x₁)) ^ 2 := by
  let xhat : EuclideanSpace ℝ (Fin n) := realPart I x₂ + intPart I x₁
  let d : EuclideanSpace ℝ (Fin n) := realPart I (x₂ - x₁)
  have hxhat_eq : xhat = x₁ + d := by
    ext i; by_cases hi : i ∈ I <;> simp [xhat, d, hi]
  have hd_rp : realPart I d = d := realPart_realPart I (x₂ - x₁)
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x₁ + t • d
  let c : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ (1 - t) • x₁ + t • x₂
  have hc_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, c t ∈ Ω := fun t ht ↦
    hΩ_conv hx₁ hx₂ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hγ_rp_eq_c : ∀ t : ℝ, realPart I (γ t) = realPart I (c t) := by
    intro t
    dsimp [γ, c, d]
    rw [map_add, map_smul, realPart_realPart, map_sub, smul_sub,
      map_add, map_smul, map_smul, sub_smul, one_smul]
    abel
  have hgrad_γ_eq_c : ∀ t : ℝ, gradient f (γ t) = gradient f (c t) := fun t ↦
    hlin.gradient_eq_of_realPart_eq hC1.differentiable (hγ_rp_eq_c t)
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s ↦ f (γ s)) (⟪gradient f (γ t), d⟫_ℝ) t := by
    intro t
    have hγd : HasDerivAt γ d t := by
      simpa [γ] using ((hasDerivAt_id t).smul_const d).const_add x₁
    have hfd : HasFDerivAt f (InnerProductSpace.toDual ℝ _ (gradient f (γ t))) (γ t) :=
      (hC1.differentiable (γ t)).hasGradientAt.hasFDerivAt
    exact hfd.comp_hasDerivAt t hγd
  have hcont_deriv : Continuous (fun t : ℝ ↦ ⟪gradient f (γ t), d⟫_ℝ) := by
    have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    exact (hC1.continuous_gradient.comp hγ_cont).inner continuous_const
  have hftc : ∫ t in (0 : ℝ)..1, ⟪gradient f (γ t), d⟫_ℝ = f xhat - f x₁ := by
    have h1 : γ 1 = xhat := by simp [γ, hxhat_eq]
    have h0 : γ 0 = x₁ := by simp [γ]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
      (hcont_deriv.intervalIntegrable 0 1), h1, h0]
  have hconst_int : ∫ _t in (0 : ℝ)..1, ⟪gradient f x₁, d⟫_ℝ = ⟪gradient f x₁, d⟫_ℝ := by
    simp
  have hid_int : ∫ t in (0 : ℝ)..1, t = (1 / 2 : ℝ) := by
    have hsq : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s * s / 2) t t := fun t ↦ by
      simpa [two_mul, add_div] using ((hasDerivAt_id t).mul (hasDerivAt_id t)).div_const (2 : ℝ)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hsq t)
      (continuous_id.intervalIntegrable 0 1)]
    norm_num
  let L : ℝ := partialLipConst f I Ω
  have hbound_pt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ⟪gradient f (γ t) - gradient f x₁, d⟫_ℝ ≤ (L * (realInfNorm I (x₂ - x₁)) ^ 2) * t := by
    intro t ht
    have hc_sub : c t - x₁ = t • (x₂ - x₁) := by
      dsimp [c]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hinf_c : realInfNorm I (c t - x₁) = t * realInfNorm I (x₂ - x₁) := by
      rw [hc_sub, realInfNorm_smul, abs_of_nonneg ht.1]
    calc ⟪gradient f (γ t) - gradient f x₁, d⟫_ℝ
        = ⟪gradient f (c t) - gradient f x₁, realPart I d⟫_ℝ := by rw [hgrad_γ_eq_c t, hd_rp]
      _ ≤ |⟪gradient f (c t) - gradient f x₁, realPart I d⟫_ℝ| := le_abs_self _
      _ ≤ l1Norm (gradient f (c t) - gradient f x₁) * realInfNorm I d :=
          abs_inner_realPart_le_l1_mul_realInfNorm I _ d
      _ ≤ (L * realInfNorm I (c t - x₁)) * realInfNorm I (x₂ - x₁) := by
          rw [realInfNorm_realPart]
          exact mul_le_mul_of_nonneg_right
            (l1Norm_gradient_sub_le_partialLipConst_mul hC1 hlin hΩ_comp (hc_mem t ht) hx₁)
            (realInfNorm_nonneg I (x₂ - x₁))
      _ = (L * (realInfNorm I (x₂ - x₁)) ^ 2) * t := by
          rw [hinf_c]; ring
  have hcont_sub : Continuous (fun t : ℝ ↦ ⟪gradient f (γ t) - gradient f x₁, d⟫_ℝ) := by
    have heq : (fun t : ℝ ↦ ⟪gradient f (γ t) - gradient f x₁, d⟫_ℝ) =
        fun t : ℝ ↦ ⟪gradient f (γ t), d⟫_ℝ - ⟪gradient f x₁, d⟫_ℝ := by
      funext t; exact inner_sub_left _ _ _
    rw [heq]
    exact hcont_deriv.sub continuous_const
  have hint_diff : ∫ t in (0 : ℝ)..1, ⟪gradient f (γ t) - gradient f x₁, d⟫_ℝ =
      f xhat - f x₁ - ⟪gradient f x₁, d⟫_ℝ := by
    have heq : (fun t : ℝ ↦ ⟪gradient f (γ t) - gradient f x₁, d⟫_ℝ) =
        fun t : ℝ ↦ ⟪gradient f (γ t), d⟫_ℝ - ⟪gradient f x₁, d⟫_ℝ := by
      funext t; exact inner_sub_left _ _ _
    rw [heq, intervalIntegral.integral_sub (hcont_deriv.intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1), hftc, hconst_int]
  have hint_le : f xhat - f x₁ - ⟪gradient f x₁, d⟫_ℝ ≤
      (L / 2) * (realInfNorm I (x₂ - x₁)) ^ 2 := by
    rw [← hint_diff]
    have hcont_rhs : Continuous (fun t : ℝ ↦ (L * (realInfNorm I (x₂ - x₁)) ^ 2) * t) :=
      continuous_const.mul continuous_id
    calc ∫ t in (0 : ℝ)..1, ⟪gradient f (γ t) - gradient f x₁, d⟫_ℝ
        ≤ ∫ t in (0 : ℝ)..1, (L * (realInfNorm I (x₂ - x₁)) ^ 2) * t :=
          intervalIntegral.integral_mono_on zero_le_one (hcont_sub.intervalIntegrable 0 1)
            (hcont_rhs.intervalIntegrable 0 1) hbound_pt
      _ = (L * (realInfNorm I (x₂ - x₁)) ^ 2) * ∫ t in (0 : ℝ)..1, t :=
          intervalIntegral.integral_const_mul _ _
      _ = (L / 2) * (realInfNorm I (x₂ - x₁)) ^ 2 := by rw [hid_int]; ring
  have hsplit_f := hlin.sub_eq_realPart_add_intPart hC1.differentiable x₁ x₂
  have hsplit_inner : ⟪gradient f x₁, x₂ - x₁⟫_ℝ =
      ⟪gradient f x₁, d⟫_ℝ + ⟪gradient f x₁, intPart I (x₂ - x₁)⟫_ℝ := by
    conv_lhs => rw [← realPart_add_intPart I (x₂ - x₁)]
    exact inner_add_right _ _ _
  linarith

/-- Existence of a positive partial Lipschitz constant `L > 0` on any bounded set `S` such that
the partial Taylor upper bound holds for all `x₁, x₂ ∈ S`. -/
theorem exists_pos_partialLip_bound {f : EuclideanSpace ℝ (Fin n) → ℝ} {I : Finset (Fin n)}
    (hC1 : IsC1LocLipGrad f) (hlin : IsLinearInIntVars I f)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : Bornology.IsBounded S) :
    ∃ L > 0, ∀ x₁ ∈ S, ∀ x₂ ∈ S,
      f x₂ ≤ f x₁ + ⟪gradient f x₁, x₂ - x₁⟫_ℝ + (L / 2) * (realInfNorm I (x₂ - x₁)) ^ 2 := by
  obtain ⟨R, hS_sub⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp hS
  let Ω : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 R
  have hΩ_comp : IsCompact Ω := isCompact_closedBall 0 R
  have hΩ_conv : Convex ℝ Ω := convex_closedBall 0 R
  refine ⟨partialLipConst f I Ω + 1, by linarith [partialLipConst_nonneg f I Ω],
    fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  have hstep := sub_le_inner_add_partialLipConst_mul_sq hC1 hlin hΩ_comp hΩ_conv
    (hS_sub hx₁) (hS_sub hx₂)
  have hsq : 0 ≤ (realInfNorm I (x₂ - x₁)) ^ 2 := sq_nonneg _
  nlinarith

/-- Specialization of the partial Taylor upper bound to feasible trust-region balls
`mixedIntSet Pbar I ∩ plClosedBall p xbar Δ`. -/
theorem exists_pos_partialLip_bound_on_plClosedBall {Pbar : Set (EuclideanSpace ℝ (Fin n))}
    {I : Finset (Fin n)} (hPbar : IsClosed Pbar)
    (hbdd : HasBoundedIntVars I (mixedIntSet Pbar I))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hC1 : IsC1LocLipGrad f)
    (hlin : IsLinearInIntVars I f) (p : PLNorm n I) (xbar : EuclideanSpace ℝ (Fin n)) (Δ : ℝ) :
    ∃ L > 0, ∀ x₁ ∈ mixedIntSet Pbar I ∩ plClosedBall p xbar Δ,
      ∀ x₂ ∈ mixedIntSet Pbar I ∩ plClosedBall p xbar Δ,
        f x₂ ≤ f x₁ + ⟪gradient f x₁, x₂ - x₁⟫_ℝ + (L / 2) * (realInfNorm I (x₂ - x₁)) ^ 2 :=
  exists_pos_partialLip_bound hC1 hlin
    (isCompact_mixedIntSet_inter_plClosedBall hPbar hbdd p xbar Δ).isBounded

end PartialTaylorBound

end Papers.arxiv_2310_17285
