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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2310_03467.Defs
public import Papers.arxiv_2310_03467.HillSpectrum
public import Papers.arxiv_2310_03467.Regularity
public import Papers.arxiv_2310_03467.SobolevEmbedding

import PaperLib.Analysis.Spectral.CompactCoercive
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.InnerProductSpace.Variational.Rayleigh
import TauCeti.Analysis.InnerProductSpace.Variational.Spectrum

/-!
# Transverse Instability Machinery: (H0)--(H4) and Schur Complement IVT (arXiv:2310.03467)

This module proves the Section 4 spectral-instability machinery for the transverse operator
$\mathcal{S}(\kappa) = \mathrm{diag}(\mathcal{L}_2 + \kappa^2, \mathcal{L}_1 + \kappa^2)$:

1. Symmetry, quadratic-form reduction to $\mathcal{L}$, and discrete self-adjoint spectral
   resolution (H0).
2. Coercivity for large transverse wavenumber $|\kappa| \ge K$ (Lemma 4.1 / (H1)).
3. Empty essential spectrum via complete orthonormal eigenbasis with eigenvalues tending to
   $+\infty$ (H2).
4. Monotonicity in $\kappa \ge 0$ and positivity of the $\kappa$-derivative quadratic form
   (Lemma 4.2 / (H3)).
5. Spectral-signature predicates (H4) on the full space and on the odd sector.
6. Self-contained Schur-complement and Rayleigh-quotient intermediate-value-theorem proof of
   the Rousset--Tzvetkov transverse instability criterion on both the full space and the odd
   sector, using only standard Lean axioms.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology UnitAddTorus
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2310_03467

section Hypotheses

variable (L α ω : ℝ) [Fact (0 < L)] (hα : 0 < α) (φ : ℝ → ℝ)
  (hφ_cont : Continuous φ) (hφ_per : Function.Periodic φ L)

/-! ### 1. Symmetry, Quadratic Form, and (H0) -/

/-- Symmetry of the transverse operator $\mathcal{S}(\kappa)$ on $\mathbb{H}^2_{\mathrm{per}}$. -/
theorem inner_transverseOpS_symm (κ : ℝ) (u v : ProdH2Per L) :
    ⟪transverseOpS L α ω hα φ hφ_cont hφ_per κ u, prodH2ToL2 L v⟫_ℝ =
      ⟪prodH2ToL2 L u, transverseOpS L α ω hα φ hφ_cont hφ_per κ v⟫_ℝ := by
  simp only [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd, transverseOpS_fst,
    transverseOpS_snd, prodH2ToL2_fst, prodH2ToL2_snd, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, conj_trivial]
  rw [hillOp2_apply, hillOp2_apply, hillOp1_apply, hillOp1_apply,
    inner_hillOpGen_symm (continuous_potential2 (ω := ω) hα hφ_cont)
      (periodic_potential2 (ω := ω) hφ_per),
    inner_hillOpGen_symm (continuous_potential1 (ω := ω) hα hφ_cont)
      (periodic_potential1 (ω := ω) hφ_per)]

/-- Quadratic-form identity linking $\mathcal{S}(\kappa)$ to $\mathcal{L}$:
$\langle \mathcal{S}(\kappa)(f,g), (f,g) \rangle = \langle \mathcal{L}(g,f), (g,f) \rangle +
\kappa^2 \|(f,g)\|^2$. -/
theorem inner_transverseOpS_eq_diagOpL_add (κ : ℝ) (w : ProdH2Per L) :
    ⟪transverseOpS L α ω hα φ hφ_cont hφ_per κ w, prodH2ToL2 L w⟫_ℝ =
      ⟪diagOpL L α ω hα φ hφ_cont hφ_per (WithLp.toLp 2 (w.ofLp.2, w.ofLp.1)),
        prodH2ToL2 L (WithLp.toLp 2 (w.ofLp.2, w.ofLp.1))⟫_ℝ +
      κ ^ 2 * ‖prodH2ToL2 L w‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd, transverseOpS_fst,
    transverseOpS_snd, diagOpL_fst, diagOpL_snd, prodH2ToL2_fst, prodH2ToL2_snd,
    inner_add_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
  dsimp only [WithLp.fst, WithLp.snd]; ring

private theorem exists_transverseOpS_hilbertBasis (κ : ℝ) :
    ∃ (basis : HilbertBasis ℕ ℝ (ProdL2Per L)) (eigval : ℕ → ℝ) (eigvec : ℕ → ProdH2Per L),
      Tendsto eigval atTop atTop ∧ (∀ n, prodH2ToL2 L (eigvec n) = basis n) ∧
      (∀ n, transverseOpS L α ω hα φ hφ_cont hφ_per κ (eigvec n) =
        eigval n • prodH2ToL2 L (eigvec n)) := by
  obtain ⟨b2, ev2, u2, -, ht2, hL2_2, heig2, -, -⟩ := exists_hill_hilbertBasis L
    (continuous_potential2 (ω := ω) hα hφ_cont) (periodic_potential2 (ω := ω) hφ_per)
  obtain ⟨b1, ev1, u1, -, ht1, hL2_1, heig1, -, -⟩ := exists_hill_hilbertBasis L
    (continuous_potential1 (ω := ω) hα hφ_cont) (periodic_potential1 (ω := ω) hφ_per)
  let e : ℕ → ProdL2Per L := fun n ↦
    if Even n then WithLp.toLp 2 (b2 (n / 2), 0) else WithLp.toLp 2 (0, b1 (n / 2))
  let eigval : ℕ → ℝ := fun n ↦ if Even n then ev2 (n / 2) + κ ^ 2 else ev1 (n / 2) + κ ^ 2
  let eigvec : ℕ → ProdH2Per L := fun n ↦
    if Even n then WithLp.toLp 2 (u2 (n / 2), 0) else WithLp.toLp 2 (0, u1 (n / 2))
  have horth : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]; intro m n
    by_cases hm : Even m <;> by_cases hn : Even n
    · simp only [e, hm, hn, ↓reduceIte, WithLp.prod_inner_apply, inner_zero_left, add_zero,
        (orthonormal_iff_ite.1 b2.orthonormal)]
      congr 1; rcases hm with ⟨a, rfl⟩; rcases hn with ⟨c, rfl⟩; exact propext ⟨by omega, by omega⟩
    · simp [e, hm, hn, show m ≠ n from fun h ↦ hn (h ▸ hm), WithLp.prod_inner_apply]
    · simp [e, hm, hn, show m ≠ n from fun h ↦ hm (h ▸ hn), WithLp.prod_inner_apply]
    · simp only [e, hm, hn, ↓reduceIte, WithLp.prod_inner_apply, inner_zero_left, zero_add,
        (orthonormal_iff_ite.1 b1.orthonormal)]
      congr 1; rw [Nat.not_even_iff_odd] at hm hn
      rcases hm with ⟨a, rfl⟩; rcases hn with ⟨c, rfl⟩; exact propext ⟨by omega, by omega⟩
  have hsp : (Submodule.span ℝ (Set.range e))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x hx; rw [Submodule.mem_orthogonal] at hx
    apply WithLp.ofLp_injective 2; refine Prod.ext ?_ ?_
    · rw [WithLp.ofLp_zero, Prod.fst_zero]; apply b2.repr.injective; ext k
      rw [b2.repr_apply_apply, map_zero, lp.coeFn_zero, Pi.zero_apply]
      simpa [e, show Even (2 * k) from ⟨k, by omega⟩, Nat.mul_div_right k zero_lt_two,
        WithLp.prod_inner_apply] using hx _ (Submodule.subset_span ⟨2 * k, rfl⟩)
    · rw [WithLp.ofLp_zero, Prod.snd_zero]; apply b1.repr.injective; ext k
      rw [b1.repr_apply_apply, map_zero, lp.coeFn_zero, Pi.zero_apply]
      have hodd : ¬ Even (2 * k + 1) := by rw [Nat.not_even_iff_odd]; exact ⟨k, rfl⟩
      simpa [e, hodd, show (2 * k + 1) / 2 = k by omega, WithLp.prod_inner_apply] using
        hx _ (Submodule.subset_span ⟨2 * k + 1, rfl⟩)
  let basis : HilbertBasis ℕ ℝ (ProdL2Per L) := HilbertBasis.mkOfOrthogonalEqBot horth hsp
  refine ⟨basis, eigval, eigvec, ?_, fun n ↦ ?_, fun n ↦ ?_⟩
  · rw [tendsto_atTop_atTop]; intro B
    obtain ⟨N2, hN2⟩ := (tendsto_atTop_atTop.1 ht2) (B - κ ^ 2)
    obtain ⟨N1, hN1⟩ := (tendsto_atTop_atTop.1 ht1) (B - κ ^ 2)
    refine ⟨2 * max N2 N1, fun n hn ↦ ?_⟩
    dsimp only [eigval]; split_ifs <;> linarith [hN2 (n / 2) (by omega), hN1 (n / 2) (by omega)]
  · rw [show basis n = e n from congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot horth hsp) n]
    apply WithLp.ofLp_injective 2; dsimp only [eigvec, e]
    split_ifs <;> refine Prod.ext ?_ ?_ <;> simp [prodH2ToL2_def, hL2_1, hL2_2]
  · apply WithLp.ofLp_injective 2; dsimp only [eigvec, eigval]
    split_ifs <;> refine Prod.ext ?_ ?_
    · simp only [WithLp.ofLp_smul, Prod.smul_fst, WithLp.ofLp_fst, transverseOpS_fst,
        prodH2ToL2_fst, hillOp2_apply]; dsimp only [WithLp.fst]; rw [heig2, add_smul]
    · simp [transverseOpS_snd, prodH2ToL2_snd]
    · simp [transverseOpS_fst, prodH2ToL2_fst]
    · simp only [WithLp.ofLp_smul, Prod.smul_snd, WithLp.ofLp_snd, transverseOpS_snd,
        prodH2ToL2_snd, hillOp1_apply]; dsimp only [WithLp.snd]; rw [heig1, add_smul]

/-- Hypothesis (H0): $\mathcal{S}(\kappa)$ is symmetric on $\mathbb{H}^2_{\mathrm{per}}$ and
admits a complete orthonormal eigenbasis of $\mathbb{L}^2_{\mathrm{per}}$ for every
$\kappa \in \mathbb{R}$. -/
def SatisfiesH0 : Prop :=
  ∀ κ : ℝ,
    (∀ u v : ProdH2Per L,
      ⟪transverseOpS L α ω hα φ hφ_cont hφ_per κ u, prodH2ToL2 L v⟫_ℝ =
        ⟪prodH2ToL2 L u, transverseOpS L α ω hα φ hφ_cont hφ_per κ v⟫_ℝ) ∧
    ∃ (basis : HilbertBasis ℕ ℝ (ProdL2Per L)) (eigval : ℕ → ℝ) (eigvec : ℕ → ProdH2Per L),
      (∀ n, prodH2ToL2 L (eigvec n) = basis n) ∧
      (∀ n, transverseOpS L α ω hα φ hφ_cont hφ_per κ (eigvec n) =
        eigval n • prodH2ToL2 L (eigvec n))

/-- Characterization of `SatisfiesH0`. -/
theorem satisfiesH0_iff :
    SatisfiesH0 L α ω hα φ hφ_cont hφ_per ↔
      ∀ κ : ℝ,
        (∀ u v : ProdH2Per L,
          ⟪transverseOpS L α ω hα φ hφ_cont hφ_per κ u, prodH2ToL2 L v⟫_ℝ =
            ⟪prodH2ToL2 L u, transverseOpS L α ω hα φ hφ_cont hφ_per κ v⟫_ℝ) ∧
        ∃ (basis : HilbertBasis ℕ ℝ (ProdL2Per L)) (eigval : ℕ → ℝ) (eigvec : ℕ → ProdH2Per L),
          (∀ n, prodH2ToL2 L (eigvec n) = basis n) ∧
          (∀ n, transverseOpS L α ω hα φ hφ_cont hφ_per κ (eigvec n) =
            eigval n • prodH2ToL2 L (eigvec n)) := Iff.rfl

/-- Verification of (H0) for any continuous $L$-periodic wave profile `φ`. -/
theorem transverseOpS_satisfiesH0 : SatisfiesH0 L α ω hα φ hφ_cont hφ_per := fun κ ↦ by
  refine ⟨inner_transverseOpS_symm L α ω hα φ hφ_cont hφ_per κ, ?_⟩
  obtain ⟨basis, eigval, eigvec, -, hL2, heig⟩ :=
    exists_transverseOpS_hilbertBasis L α ω hα φ hφ_cont hφ_per κ
  exact ⟨basis, eigval, eigvec, hL2, heig⟩

/-! ### 2. Lemma 4.1 (`lema-H1`) — Coercivity (H1) -/

/-- Hypothesis (H1): there exist $K > 0$ and $\beta > 0$ such that
$\mathcal{S}(\kappa) \ge \beta\,\mathrm{Id}$ for all $|\kappa| \ge K$. -/
def SatisfiesH1 : Prop :=
  ∃ K > 0, ∃ β > 0, ∀ κ : ℝ, K ≤ |κ| → ∀ w : ProdH2Per L,
    β * ‖prodH2ToL2 L w‖ ^ 2 ≤
      ⟪transverseOpS L α ω hα φ hφ_cont hφ_per κ w, prodH2ToL2 L w⟫_ℝ

/-- Characterization of `SatisfiesH1`. -/
theorem satisfiesH1_iff :
    SatisfiesH1 L α ω hα φ hφ_cont hφ_per ↔
      ∃ K > 0, ∃ β > 0, ∀ κ : ℝ, K ≤ |κ| → ∀ w : ProdH2Per L,
        β * ‖prodH2ToL2 L w‖ ^ 2 ≤
          ⟪transverseOpS L α ω hα φ hφ_cont hφ_per κ w, prodH2ToL2 L w⟫_ℝ := Iff.rfl

/-- Explicit coercivity threshold from a min-max lower bound $-\lambda_0$ on $\mathcal{L}$:
taking $K = \sqrt{\max(\lambda_0, 0)} + 1$ and $\beta = K^2 - \max(\lambda_0, 0) > 0$ yields
$\mathcal{S}(\kappa) \ge \beta\,\mathrm{Id}$ for all $|\kappa| \ge K$. -/
theorem transverseOpS_coercive_of_lower_bound (lam0 : ℝ)
    (hlow : ∀ w : ProdH2Per L,
      -lam0 * ‖prodH2ToL2 L w‖ ^ 2 ≤
        ⟪diagOpL L α ω hα φ hφ_cont hφ_per w, prodH2ToL2 L w⟫_ℝ) :
    let K : ℝ := Real.sqrt (max lam0 0) + 1
    let β : ℝ := K ^ 2 - max lam0 0
    0 < K ∧ 0 < β ∧ ∀ κ : ℝ, K ≤ |κ| → ∀ w : ProdH2Per L,
      β * ‖prodH2ToL2 L w‖ ^ 2 ≤
        ⟪transverseOpS L α ω hα φ hφ_cont hφ_per κ w, prodH2ToL2 L w⟫_ℝ := by
  intro K β
  have hK_pos : 0 < K := by dsimp only [K]; linarith [Real.sqrt_nonneg (max lam0 0)]
  have hβ_pos : 0 < β := by
    dsimp only [β, K]
    nlinarith [Real.sq_sqrt (le_max_right lam0 0), Real.sqrt_nonneg (max lam0 0)]
  refine ⟨hK_pos, hβ_pos, fun κ hκ w ↦ ?_⟩
  let wSwap : ProdH2Per L := WithLp.toLp 2 (w.ofLp.2, w.ofLp.1)
  have hnorm_swap : ‖prodH2ToL2 L wSwap‖ ^ 2 = ‖prodH2ToL2 L w‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
    simp only [wSwap, prodH2ToL2_fst, prodH2ToL2_snd, WithLp.ofLp_fst, WithLp.ofLp_snd]
    dsimp only [WithLp.fst, WithLp.snd]; ring
  have hdiag := hlow wSwap; rw [hnorm_swap] at hdiag
  rw [inner_transverseOpS_eq_diagOpL_add]
  have hK2 : K ^ 2 ≤ κ ^ 2 := by rw [← sq_abs κ]; nlinarith
  dsimp only [β]; nlinarith [le_max_left lam0 0, sq_nonneg ‖prodH2ToL2 L w‖]

end Hypotheses

private theorem abs_inner_mulPotential_le {L : ℝ} {q : ℝ → ℝ}
    (hq_cont : Continuous q) (hq_per : Function.Periodic q L) (u : L2Per L) :
    |⟪mulPotentialCLM L q hq_cont hq_per u, u⟫_ℝ| ≤
      ‖mulPotentialCLM L q hq_cont hq_per‖ * ‖u‖ ^ 2 :=
  (abs_real_inner_le_norm _ _).trans <|
    (mul_le_mul_of_nonneg_right ((mulPotentialCLM L q hq_cont hq_per).le_opNorm u)
      (norm_nonneg u)).trans_eq (by ring)

private theorem periodicGradInner_self_eq_energy {L : ℝ} (u : H1Per L) :
    periodicGradInner 1 L u u = periodicGradEnergy 1 L u := by
  rw [periodicGradInner_def, periodicGradEnergy_def]; exact tsum_congr fun k ↦ by ring

private theorem hillOpGen_inner_lower_bound {L : ℝ} [Fact (0 < L)] {q : ℝ → ℝ}
    (hq_cont : Continuous q) (hq_per : Function.Periodic q L) (u : H2Per L) :
    -‖mulPotentialCLM L q hq_cont hq_per‖ * ‖PeriodicSobolev.toL2 u‖ ^ 2 ≤
      ⟪-PeriodicSobolev.toL2 (periodicLaplacianL 1 L 0 u) +
        mulPotentialCLM L q hq_cont hq_per (PeriodicSobolev.toL2 u),
        PeriodicSobolev.toL2 u⟫_ℝ := by
  have hform :=
    hillFormGen_eq_inner_hillOpGen hq_cont hq_per u (PeriodicSobolev.toLower (by omega) u)
  rw [PeriodicSobolev.toL2_toLower, periodicGradInner_self_eq_energy] at hform
  rw [← hform]
  linarith [periodicGradEnergy_nonneg (PeriodicSobolev.toLower (by omega) u),
    (abs_le.1 (abs_inner_mulPotential_le hq_cont hq_per (PeriodicSobolev.toL2 u))).1]

section HypothesesRest

variable (L α ω : ℝ) [Fact (0 < L)] (hα : 0 < α) (φ : ℝ → ℝ)
  (hφ_cont : Continuous φ) (hφ_per : Function.Periodic φ L)

/-- Coercivity of $\mathcal{S}(\kappa)$ for large $|\kappa|$ (hypothesis (H1)) for any
continuous $L$-periodic profile `φ`. -/
theorem lemma_4_1_coercivity_H1 : SatisfiesH1 L α ω hα φ hφ_cont hφ_per := by
  let Q₁ := mulPotentialCLM L (potential1 α ω φ) (continuous_potential1 (ω := ω) hα hφ_cont)
    (periodic_potential1 (ω := ω) hφ_per)
  let Q₂ := mulPotentialCLM L (potential2 α ω φ) (continuous_potential2 (ω := ω) hα hφ_cont)
    (periodic_potential2 (ω := ω) hφ_per)
  let lam0 : ℝ := max ‖Q₁‖ ‖Q₂‖
  have hlow (w : ProdH2Per L) : -lam0 * ‖prodH2ToL2 L w‖ ^ 2 ≤
      ⟪diagOpL L α ω hα φ hφ_cont hφ_per w, prodH2ToL2 L w⟫_ℝ := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_inner_apply]
    simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, diagOpL_fst, diagOpL_snd, prodH2ToL2_fst,
      prodH2ToL2_snd, hillOp1_apply, hillOp2_apply]
    dsimp only [WithLp.fst, WithLp.snd]
    have h1 := hillOpGen_inner_lower_bound (continuous_potential1 (ω := ω) hα hφ_cont)
      (periodic_potential1 (ω := ω) hφ_per) w.ofLp.1
    have h2 := hillOpGen_inner_lower_bound (continuous_potential2 (ω := ω) hα hφ_cont)
      (periodic_potential2 (ω := ω) hφ_per) w.ofLp.2
    nlinarith [le_max_left ‖Q₁‖ ‖Q₂‖, le_max_right ‖Q₁‖ ‖Q₂‖,
      sq_nonneg ‖PeriodicSobolev.toL2 w.ofLp.1‖, sq_nonneg ‖PeriodicSobolev.toL2 w.ofLp.2‖]
  obtain ⟨hK, hβ, hcoerc⟩ :=
    transverseOpS_coercive_of_lower_bound L α ω hα φ hφ_cont hφ_per lam0 hlow
  exact ⟨_, hK, _, hβ, hcoerc⟩

/-! ### 3. Hypothesis (H2) — Empty Essential Spectrum / Purely Discrete Spectrum -/

/-- Hypothesis (H2): for every $\kappa \in \mathbb{R}$, $\mathcal{S}(\kappa)$ has a complete
orthonormal eigenbasis of $\mathbb{L}^2_{\mathrm{per}}$ with eigenvalues tending to $+\infty$
(hence finite multiplicity and empty essential spectrum). -/
def SatisfiesH2 : Prop :=
  ∀ κ : ℝ,
    ∃ (basis : HilbertBasis ℕ ℝ (ProdL2Per L)) (eigval : ℕ → ℝ) (eigvec : ℕ → ProdH2Per L),
      Tendsto eigval atTop atTop ∧ (∀ n, prodH2ToL2 L (eigvec n) = basis n) ∧
      (∀ n, transverseOpS L α ω hα φ hφ_cont hφ_per κ (eigvec n) =
        eigval n • prodH2ToL2 L (eigvec n)) ∧ (∀ μ : ℝ, {n : ℕ | eigval n = μ}.Finite)

/-- Characterization of `SatisfiesH2`. -/
theorem satisfiesH2_iff :
    SatisfiesH2 L α ω hα φ hφ_cont hφ_per ↔
      ∀ κ : ℝ,
        ∃ (basis : HilbertBasis ℕ ℝ (ProdL2Per L)) (eigval : ℕ → ℝ) (eigvec : ℕ → ProdH2Per L),
          Tendsto eigval atTop atTop ∧ (∀ n, prodH2ToL2 L (eigvec n) = basis n) ∧
          (∀ n, transverseOpS L α ω hα φ hφ_cont hφ_per κ (eigvec n) =
            eigval n • prodH2ToL2 L (eigvec n)) ∧
          (∀ μ : ℝ, {n : ℕ | eigval n = μ}.Finite) := Iff.rfl

/-- Verification of (H2) for any continuous $L$-periodic wave profile `φ`. -/
theorem transverseOpS_satisfiesH2 : SatisfiesH2 L α ω hα φ hφ_cont hφ_per := fun κ ↦ by
  obtain ⟨basis, eigval, eigvec, htend, hL2, heig⟩ :=
    exists_transverseOpS_hilbertBasis L α ω hα φ hφ_cont hφ_per κ
  refine ⟨basis, eigval, eigvec, htend, hL2, heig, fun μ ↦ ?_⟩
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.1 htend) (μ + 1)
  refine (Set.finite_lt_nat N).subset fun n hn ↦ by_contra fun hge ↦ ?_
  have hle := hN n (Nat.not_lt.1 hge); rw [Set.mem_ofPred_eq] at hn; linarith

/-! ### 4. Lemma 4.2 (`lema-H3`) — Monotonicity and Derivative Positivity (H3) -/

/-- Hypothesis (H3): $\kappa \mapsto \mathcal{S}(\kappa)$ is monotone nondecreasing on
$[0, \infty)$ and $\langle \mathcal{S}'(\kappa) w, w \rangle > 0$ for all $\kappa > 0$ and
$w \neq 0$. -/
def SatisfiesH3 : Prop :=
  (∀ κ₁ κ₂ : ℝ, 0 ≤ κ₂ → κ₂ ≤ κ₁ → ∀ w : ProdH2Per L,
    ⟪transverseOpS L α ω hα φ hφ_cont hφ_per κ₂ w, prodH2ToL2 L w⟫_ℝ ≤
      ⟪transverseOpS L α ω hα φ hφ_cont hφ_per κ₁ w, prodH2ToL2 L w⟫_ℝ) ∧
  (∀ κ : ℝ, 0 < κ → ∀ w : ProdH2Per L, w ≠ 0 →
    0 < ⟪transverseOpSDeriv L κ w, prodH2ToL2 L w⟫_ℝ)

/-- Characterization of `SatisfiesH3`. -/
theorem satisfiesH3_iff :
    SatisfiesH3 L α ω hα φ hφ_cont hφ_per ↔
      (∀ κ₁ κ₂ : ℝ, 0 ≤ κ₂ → κ₂ ≤ κ₁ → ∀ w : ProdH2Per L,
        ⟪transverseOpS L α ω hα φ hφ_cont hφ_per κ₂ w, prodH2ToL2 L w⟫_ℝ ≤
          ⟪transverseOpS L α ω hα φ hφ_cont hφ_per κ₁ w, prodH2ToL2 L w⟫_ℝ) ∧
      (∀ κ : ℝ, 0 < κ → ∀ w : ProdH2Per L, w ≠ 0 →
        0 < ⟪transverseOpSDeriv L κ w, prodH2ToL2 L w⟫_ℝ) := Iff.rfl

/-- Derivative of the transverse quadratic form $\kappa \mapsto \langle \mathcal{S}(\kappa) w,
w \rangle$ equals $\langle \mathcal{S}'(\kappa) w, w \rangle$. -/
theorem hasDerivAt_inner_transverseOpS (w : ProdH2Per L) (κ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ⟪transverseOpS L α ω hα φ hφ_cont hφ_per t w, prodH2ToL2 L w⟫_ℝ)
      ⟪transverseOpSDeriv L κ w, prodH2ToL2 L w⟫_ℝ κ := by
  have hfun : (fun t : ℝ ↦ ⟪transverseOpS L α ω hα φ hφ_cont hφ_per t w, prodH2ToL2 L w⟫_ℝ) =
      fun t : ℝ ↦ ⟪diagOpL L α ω hα φ hφ_cont hφ_per (WithLp.toLp 2 (w.ofLp.2, w.ofLp.1)),
        prodH2ToL2 L (WithLp.toLp 2 (w.ofLp.2, w.ofLp.1))⟫_ℝ + t ^ 2 * ‖prodH2ToL2 L w‖ ^ 2 :=
    funext fun t ↦ inner_transverseOpS_eq_diagOpL_add L α ω hα φ hφ_cont hφ_per t w
  rw [hfun]
  refine (((hasDerivAt_pow 2 κ).mul_const (‖prodH2ToL2 L w‖ ^ 2)).const_add _).congr_deriv ?_
  rw [transverseOpSDeriv_apply, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]

/-- Monotonicity of $\mathcal{S}(\kappa)$ and strict positivity of
$\langle \mathcal{S}'(\kappa) w, w \rangle$ (hypothesis (H3)). -/
theorem lemma_4_2_monotonicity_H3 : SatisfiesH3 L α ω hα φ hφ_cont hφ_per := by
  refine ⟨fun κ₁ κ₂ hκ₂ hκ₁₂ w ↦ ?_, fun κ hκ w hw ↦ ?_⟩
  · rw [inner_transverseOpS_eq_diagOpL_add, inner_transverseOpS_eq_diagOpL_add]
    exact add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hκ₂ hκ₁₂ 2) (sq_nonneg _))
  · rw [transverseOpSDeriv_apply, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
    have hL2_ne : prodH2ToL2 L w ≠ 0 := fun h0 ↦ hw <| WithLp.ofLp_injective 2 <| by
      have h1 := congrArg (fun z : ProdL2Per L ↦ z.ofLp.1) h0
      have h2 := congrArg (fun z : ProdL2Per L ↦ z.ofLp.2) h0
      refine Prod.ext (PeriodicSobolev.ext ?_) (PeriodicSobolev.ext ?_)
      · simpa [prodH2ToL2_fst] using h1
      · simpa [prodH2ToL2_snd] using h2
    exact mul_pos (by linarith) (sq_pos_of_pos (norm_pos_iff.2 hL2_ne))

/-! ### 5. Hypothesis (H4) — Unique Simple Negative Eigenvalue of $\mathcal{S}(0)$ -/

/-- Hypothesis (H4) on the full space: $\mathcal{S}(0)$ admits a monotone discrete orthonormal
spectral resolution with a unique simple negative eigenvalue $\lambda_0 < 0$ and all remaining
eigenvalues $\ge 0$. -/
def SatisfiesH4 : Prop :=
  ∃ (basis : HilbertBasis ℕ ℝ (ProdL2Per L)) (eigval : ℕ → ℝ) (eigvec : ℕ → ProdH2Per L),
    Monotone eigval ∧ Tendsto eigval atTop atTop ∧ (∀ n, prodH2ToL2 L (eigvec n) = basis n) ∧
    (∀ n, transverseOpS L α ω hα φ hφ_cont hφ_per 0 (eigvec n) =
      eigval n • prodH2ToL2 L (eigvec n)) ∧
    eigval 0 < 0 ∧ (∀ n, 1 ≤ n → 0 ≤ eigval n)

/-- Characterization of `SatisfiesH4`. -/
theorem satisfiesH4_iff :
    SatisfiesH4 L α ω hα φ hφ_cont hφ_per ↔
      ∃ (basis : HilbertBasis ℕ ℝ (ProdL2Per L)) (eigval : ℕ → ℝ) (eigvec : ℕ → ProdH2Per L),
        Monotone eigval ∧ Tendsto eigval atTop atTop ∧ (∀ n, prodH2ToL2 L (eigvec n) = basis n) ∧
        (∀ n, transverseOpS L α ω hα φ hφ_cont hφ_per 0 (eigvec n) =
          eigval n • prodH2ToL2 L (eigvec n)) ∧
        eigval 0 < 0 ∧ (∀ n, 1 ≤ n → 0 ≤ eigval n) := Iff.rfl

/-- Hypothesis (H4) restricted to the odd sector $H^2_{\mathrm{per,odd}} \times
H^2_{\mathrm{per,odd}}$. -/
def SatisfiesH4Odd : Prop :=
  ∃ (basis : HilbertBasis ℕ ℝ (WithLp 2 (oddL2Submodule L × oddL2Submodule L)))
    (eigval : ℕ → ℝ) (eigvec : ℕ → ProdH2Per L),
    Monotone eigval ∧ Tendsto eigval atTop atTop ∧
    (∀ n, (eigvec n).ofLp.1 ∈ oddSubmodule L 2 ∧ (eigvec n).ofLp.2 ∈ oddSubmodule L 2) ∧
    (∀ n, PeriodicSobolev.toL2 (eigvec n).ofLp.1 = ((basis n).ofLp.1 : L2Per L) ∧
      PeriodicSobolev.toL2 (eigvec n).ofLp.2 = ((basis n).ofLp.2 : L2Per L)) ∧
    (∀ n, transverseOpS L α ω hα φ hφ_cont hφ_per 0 (eigvec n) =
      eigval n • prodH2ToL2 L (eigvec n)) ∧
    eigval 0 < 0 ∧ (∀ n, 1 ≤ n → 0 ≤ eigval n)

/-- Characterization of `SatisfiesH4Odd`. -/
theorem satisfiesH4Odd_iff :
    SatisfiesH4Odd L α ω hα φ hφ_cont hφ_per ↔
      ∃ (basis : HilbertBasis ℕ ℝ (WithLp 2 (oddL2Submodule L × oddL2Submodule L)))
        (eigval : ℕ → ℝ) (eigvec : ℕ → ProdH2Per L),
        Monotone eigval ∧ Tendsto eigval atTop atTop ∧
        (∀ n, (eigvec n).ofLp.1 ∈ oddSubmodule L 2 ∧ (eigvec n).ofLp.2 ∈ oddSubmodule L 2) ∧
        (∀ n, PeriodicSobolev.toL2 (eigvec n).ofLp.1 = ((basis n).ofLp.1 : L2Per L) ∧
          PeriodicSobolev.toL2 (eigvec n).ofLp.2 = ((basis n).ofLp.2 : L2Per L)) ∧
        (∀ n, transverseOpS L α ω hα φ hφ_cont hφ_per 0 (eigvec n) =
          eigval n • prodH2ToL2 L (eigvec n)) ∧
        eigval 0 < 0 ∧ (∀ n, 1 ≤ n → 0 ≤ eigval n) := Iff.rfl

end HypothesesRest

/-! ### 6. Self-Contained Schur-Complement / Rayleigh-IVT Transverse Instability Theorem -/

private theorem bilform_cauchy_schwarz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E →L[ℝ] ℝ) (hsymm : ∀ u v : E, A u v = A v u)
    (hnonneg : ∀ u : E, 0 ≤ A u u) (z u : E) : (A z u) ^ 2 ≤ A z z * A u u := by
  rcases (hnonneg u).eq_or_lt with hu0 | hu_pos
  · have hlin (t : ℝ) : 0 ≤ A z z + 2 * t * A z u := by
      have h := hnonneg (z + t • u)
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul] at h
      rw [hsymm u z, ← hu0] at h; linarith
    have hAzu : A z u = 0 := by
      by_contra hne
      have h := hlin (-(A z z + 1) / (2 * A z u))
      have h2 : (2 * A z u : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hne
      have hmul : 2 * (-(A z z + 1) / (2 * A z u)) * A z u = -(A z z + 1) := by field_simp [h2]
      linarith
    rw [hAzu, ← hu0]; ring_nf; exact le_rfl
  · have h := hnonneg (z + (-(A z u) / A u u) • u)
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul] at h
    rw [hsymm u z] at h
    have hmul := mul_nonneg h hu_pos.le
    have hid : (A z z + -(A z u) / A u u * A z u +
        -(A z u) / A u u * (A z u + -(A z u) / A u u * A u u)) * A u u =
        A z z * A u u - (A z u) ^ 2 := by field_simp [hu_pos.ne']; ring
    linarith

private theorem amgm_sq_helper {a b s t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hcs : s ^ 2 ≤ a * b) : t * s ≤ (1 / 2) * a + t ^ 2 * b := by
  have hsq : (t * s) ^ 2 ≤ ((1 / 2) * a + t ^ 2 * b) ^ 2 := by
    have hdiff : ((1 / 2) * a + t ^ 2 * b) ^ 2 - (t * s) ^ 2 =
        ((1 / 2) * a - t ^ 2 * b) ^ 2 + t ^ 2 * (2 * (a * b) - s ^ 2) := by ring
    have hterm : 0 ≤ t ^ 2 * (2 * (a * b) - s ^ 2) :=
      mul_nonneg (sq_nonneg t) (by nlinarith [mul_nonneg ha hb])
    nlinarith [sq_nonneg ((1 / 2) * a - t ^ 2 * b)]
  nlinarith [add_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) ha)
    (mul_nonneg (sq_nonneg t) hb)]

private def shiftedHillFormLin {L : ℝ} [Fact (0 < L)]
    {V : Submodule ℝ (H1Per L)} {H : Submodule ℝ (L2Per L)} (J : V →L[ℝ] H)
    (Q : L2Per L →L[ℝ] L2Per L) (c : ℝ) (T : H →L[ℝ] H) (a : ℝ) : V →ₗ[ℝ] V →ₗ[ℝ] ℝ :=
  { toFun := fun u ↦
      { toFun := fun v ↦
          ⟪u.val, v.val⟫_ℝ - ⟪PeriodicSobolev.toL2 u.val, PeriodicSobolev.toL2 v.val⟫_ℝ +
            ⟪Q (PeriodicSobolev.toL2 u.val), PeriodicSobolev.toL2 v.val⟫_ℝ +
            c * ⟪J u, J v⟫_ℝ + a * ⟪T (J u), J v⟫_ℝ
        map_add' := fun _ _ ↦ by simp only [Submodule.coe_add, map_add, inner_add_right]; ring
        map_smul' := fun _ _ ↦ by
          simp only [Submodule.coe_smul, map_smul, inner_smul_right, RingHom.id_apply, smul_eq_mul]
          ring }
    map_add' := fun _ _ ↦ by
      ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Submodule.coe_add,
        map_add, inner_add_left]; ring
    map_smul' := fun _ _ ↦ by
      ext v; simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Submodule.coe_smul,
        map_smul, inner_smul_left, conj_trivial, RingHom.id_apply, smul_eq_mul]; ring }

private theorem inner_clm_comp_le {E F : Type*} [SeminormedAddCommGroup E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {f : E → F} (hf : ∀ u, ‖f u‖ ≤ ‖u‖)
    (T : F →L[ℝ] F) (u v : E) : ⟪T (f u), f v⟫_ℝ ≤ ‖T‖ * (‖u‖ * ‖v‖) :=
  (real_inner_le_norm _ _).trans <|
    (mul_le_mul_of_nonneg_right (T.le_opNorm _) (norm_nonneg _)).trans <|
      (mul_le_mul (mul_le_mul_of_nonneg_left (hf u) (norm_nonneg _))
        (hf v) (norm_nonneg _) (by positivity)).trans_eq (by ring)

private theorem shiftedHillFormLin_bd {L : ℝ} [Fact (0 < L)]
    {V : Submodule ℝ (H1Per L)} {H : Submodule ℝ (L2Per L)} (J : V →L[ℝ] H)
    (hJ_norm_le : ∀ u : V, ‖J u‖ ≤ ‖u‖) (Q : L2Per L →L[ℝ] L2Per L) {c : ℝ} (hc : 0 ≤ c)
    (T : H →L[ℝ] H) {a : ℝ} (ha : 0 ≤ a) (u v : V) :
    shiftedHillFormLin J Q c T a u v ≤ (2 + ‖Q‖ + c + a * ‖T‖) * ‖u‖ * ‖v‖ := by
  change ⟪u.val, v.val⟫_ℝ - ⟪PeriodicSobolev.toL2 u.val, PeriodicSobolev.toL2 v.val⟫_ℝ +
      ⟪Q (PeriodicSobolev.toL2 u.val), PeriodicSobolev.toL2 v.val⟫_ℝ +
      c * ⟪J u, J v⟫_ℝ + a * ⟪T (J u), J v⟫_ℝ ≤ _
  have hL2_le (w : V) : ‖PeriodicSobolev.toL2 w.val‖ ≤ ‖w‖ := PeriodicSobolev.norm_toL2_le w.val
  have h1 : ⟪u.val, v.val⟫_ℝ ≤ ‖u‖ * ‖v‖ := real_inner_le_norm u.val v.val
  have h2 : -⟪PeriodicSobolev.toL2 u.val, PeriodicSobolev.toL2 v.val⟫_ℝ ≤ ‖u‖ * ‖v‖ := by
    have h := (abs_real_inner_le_norm (PeriodicSobolev.toL2 u.val)
      (PeriodicSobolev.toL2 v.val)).trans
      (mul_le_mul (hL2_le u) (hL2_le v) (norm_nonneg _) (norm_nonneg _))
    linarith [neg_le_abs ⟪PeriodicSobolev.toL2 u.val, PeriodicSobolev.toL2 v.val⟫_ℝ]
  have h3 := inner_clm_comp_le hL2_le Q u v
  have h4 := mul_le_mul_of_nonneg_left ((real_inner_le_norm (J u) (J v)).trans
    (mul_le_mul (hJ_norm_le u) (hJ_norm_le v) (norm_nonneg _) (norm_nonneg _))) hc
  have h5 := mul_le_mul_of_nonneg_left (inner_clm_comp_le hJ_norm_le T u v) ha
  linarith

private def shiftedHillFormCLM {L : ℝ} [Fact (0 < L)]
    {V : Submodule ℝ (H1Per L)} {H : Submodule ℝ (L2Per L)} (J : V →L[ℝ] H)
    (hJ_norm_le : ∀ u : V, ‖J u‖ ≤ ‖u‖) (Q : L2Per L →L[ℝ] L2Per L) {c : ℝ} (hc : 0 ≤ c)
    (T : H →L[ℝ] H) {a : ℝ} (ha : 0 ≤ a) : V →L[ℝ] V →L[ℝ] ℝ :=
  (shiftedHillFormLin J Q c T a).mkContinuousOfOneSidedBound (2 + ‖Q‖ + c + a * ‖T‖)
    (shiftedHillFormLin_bd J hJ_norm_le Q hc T ha)

private theorem shiftedHillFormCLM_apply {L : ℝ} [Fact (0 < L)]
    {V : Submodule ℝ (H1Per L)} {H : Submodule ℝ (L2Per L)} (J : V →L[ℝ] H)
    (hJ_norm_le : ∀ u : V, ‖J u‖ ≤ ‖u‖) (Q : L2Per L →L[ℝ] L2Per L) {c : ℝ} (hc : 0 ≤ c)
    (T : H →L[ℝ] H) {a : ℝ} (ha : 0 ≤ a) (u v : V) :
    shiftedHillFormCLM J hJ_norm_le Q hc T ha u v =
      periodicGradInner 1 L u.val v.val +
        ⟪Q (PeriodicSobolev.toL2 u.val), PeriodicSobolev.toL2 v.val⟫_ℝ +
        c * ⟪J u, J v⟫_ℝ + a * ⟪T (J u), J v⟫_ℝ := by
  rw [shiftedHillFormCLM, LinearMap.mkContinuousOfOneSidedBound_apply]
  change ⟪u.val, v.val⟫_ℝ - ⟪PeriodicSobolev.toL2 u.val, PeriodicSobolev.toL2 v.val⟫_ℝ +
    _ + _ + _ = _
  rw [inner_one_eq_L2_add_periodicGradInner]; ring

private theorem exists_weak_schur_eigenpair (L α ω : ℝ) [Fact (0 < L)] (hα : 0 < α)
    (φ : ℝ → ℝ) (hφ_cont : Continuous φ) (hφ_per : Function.Periodic φ L)
    (V : Submodule ℝ (H1Per L)) [CompleteSpace V]
    (H : Submodule ℝ (L2Per L)) (hH_closed : IsClosed (H : Set (L2Per L)))
    (hmaps : ∀ u : H1Per L, u ∈ V → PeriodicSobolev.toL2 u ∈ H)
    (hL2_nonneg : ∀ u : H1Per L, u ∈ V → 0 ≤ hillForm2 L α ω hα φ hφ_cont hφ_per u u)
    (hL1_neg : ∃ ψ₀ : H1Per L, ψ₀ ∈ V ∧ hillForm1 L α ω hα φ hφ_cont hφ_per ψ₀ ψ₀ < 0) :
    ∃ κ > 0, ∃ lam > 0, ∃ w₁ w₂ : H1Per L,
      w₁ ∈ V ∧ w₂ ∈ V ∧ w₂ ≠ 0 ∧
      (∀ v : H1Per L, v ∈ V →
        hillForm2 L α ω hα φ hφ_cont hφ_per w₁ v +
          κ ^ 2 * ⟪PeriodicSobolev.toL2 w₁, PeriodicSobolev.toL2 v⟫_ℝ =
          -lam * ⟪PeriodicSobolev.toL2 w₂, PeriodicSobolev.toL2 v⟫_ℝ) ∧
      (∀ v : H1Per L, v ∈ V →
        hillForm1 L α ω hα φ hφ_cont hφ_per w₂ v +
          κ ^ 2 * ⟪PeriodicSobolev.toL2 w₂, PeriodicSobolev.toL2 v⟫_ℝ =
          lam * ⟪PeriodicSobolev.toL2 w₁, PeriodicSobolev.toL2 v⟫_ℝ) := by
  let Q₁ := mulPotentialCLM L (potential1 α ω φ) (continuous_potential1 (ω := ω) hα hφ_cont)
    (periodic_potential1 (ω := ω) hφ_per)
  let Q₂ := mulPotentialCLM L (potential2 α ω φ) (continuous_potential2 (ω := ω) hα hφ_cont)
    (periodic_potential2 (ω := ω) hφ_per)
  let J : V →L[ℝ] H :=
    ((PeriodicSobolev.toL2 (d := 1) (L := L) (m := 1)).comp V.subtypeL).codRestrict H
      fun u ↦ hmaps u.val u.property
  have hJ_comp : IsCompactOperator J :=
    ((isCompactOperator_toL2_oneD L).comp_clm _).codRestrict _ hH_closed
  have hJ_inner (u v : V) : ⟪J u, J v⟫_ℝ =
      ⟪PeriodicSobolev.toL2 u.val, PeriodicSobolev.toL2 v.val⟫_ℝ := rfl
  have hJ_norm (u : V) : ‖J u‖ = ‖PeriodicSobolev.toL2 u.val‖ := rfl
  have hJ_norm_le (u : V) : ‖J u‖ ≤ ‖u‖ := PeriodicSobolev.norm_toL2_le u.val
  -- Step 1: Pick `κ > 0` keeping `L₁ + κ²` strictly negative on `ψ₀`.
  obtain ⟨ψ₀, hψ₀V, hψ₀_neg⟩ := hL1_neg
  have hψ₀_L2_ne : PeriodicSobolev.toL2 ψ₀ ≠ 0 := fun h0 ↦ by
    rw [hillForm1_apply, h0, map_zero, inner_zero_left, add_zero,
      periodicGradInner_self_eq_energy] at hψ₀_neg
    linarith [periodicGradEnergy_nonneg ψ₀]
  have hψ₀_norm_pos : 0 < ‖PeriodicSobolev.toL2 ψ₀‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.2 hψ₀_L2_ne)
  have hJ_ne : J ≠ 0 := fun h0 ↦
    hψ₀_L2_ne (congrArg (fun T : V →L[ℝ] H ↦ (T ⟨ψ₀, hψ₀V⟩ : L2Per L)) h0)
  let κ : ℝ := Real.sqrt ((-hillForm1 L α ω hα φ hφ_cont hφ_per ψ₀ ψ₀) /
    (2 * ‖PeriodicSobolev.toL2 ψ₀‖ ^ 2))
  have hκ_pos : 0 < κ := Real.sqrt_pos.2 (div_pos (by linarith) (by positivity))
  have hψ₀_shift_neg : hillForm1 L α ω hα φ hφ_cont hφ_per ψ₀ ψ₀ +
      κ ^ 2 * ‖PeriodicSobolev.toL2 ψ₀‖ ^ 2 < 0 := by
    have hκ_sq : κ ^ 2 = (-hillForm1 L α ω hα φ hφ_cont hφ_per ψ₀ ψ₀) /
        (2 * ‖PeriodicSobolev.toL2 ψ₀‖ ^ 2) :=
      Real.sq_sqrt (div_nonneg (by linarith) (by positivity))
    have hne : ‖PeriodicSobolev.toL2 ψ₀‖ ^ 2 ≠ 0 := hψ₀_norm_pos.ne'
    have hcalc : κ ^ 2 * ‖PeriodicSobolev.toL2 ψ₀‖ ^ 2 =
        (-hillForm1 L α ω hα φ hφ_cont hφ_per ψ₀ ψ₀) / 2 := by rw [hκ_sq]; field_simp [hne]
    linarith
  have hq1_abs (u : V) : |⟪Q₁ (PeriodicSobolev.toL2 u.val), PeriodicSobolev.toL2 u.val⟫_ℝ| ≤
      ‖Q₁‖ * ‖PeriodicSobolev.toL2 u.val‖ ^ 2 :=
    abs_inner_mulPotential_le (continuous_potential1 (ω := ω) hα hφ_cont)
      (periodic_potential1 (ω := ω) hφ_per) (PeriodicSobolev.toL2 u.val)
  have hq2_abs (u : V) : |⟪Q₂ (PeriodicSobolev.toL2 u.val), PeriodicSobolev.toL2 u.val⟫_ℝ| ≤
      ‖Q₂‖ * ‖PeriodicSobolev.toL2 u.val‖ ^ 2 :=
    abs_inner_mulPotential_le (continuous_potential2 (ω := ω) hα hφ_cont)
      (periodic_potential2 (ω := ω) hφ_per) (PeriodicSobolev.toL2 u.val)
  -- Step 2: Coercive symmetric form `A_κ(u, v) = hillForm2 u v + κ² ⟨J u, J v⟩` on `V`.
  let Aκ : V →L[ℝ] V →L[ℝ] ℝ :=
    shiftedHillFormCLM J hJ_norm_le Q₂ (sq_nonneg κ) (0 : H →L[ℝ] H) le_rfl
  have hAκ_apply (u v : V) :
      Aκ u v = hillForm2 L α ω hα φ hφ_cont hφ_per u.val v.val + κ ^ 2 * ⟪J u, J v⟫_ℝ := by
    rw [shiftedHillFormCLM_apply, hillForm2_apply]; dsimp only [Q₂]; simp
  let θ : ℝ := min (1 / 2) (κ ^ 2 / (2 * (‖Q₂‖ + 1)))
  have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos (sq_pos_of_pos hκ_pos) (by positivity))
  have hθ_mul : θ * ‖Q₂‖ ≤ κ ^ 2 / 2 := by
    have hne : (‖Q₂‖ + 1 : ℝ) ≠ 0 := by positivity
    have h2 : θ * (‖Q₂‖ + 1) ≤ κ ^ 2 / 2 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq (by field_simp [hne])
    linarith
  let γA : ℝ := min θ (κ ^ 2 / 2)
  have hγA_pos : 0 < γA := lt_min hθ_pos (by positivity)
  have hAκ_coerc_ineq : ∀ u : V, γA * ‖u‖ ^ 2 ≤ Aκ u u := fun u ↦ by
    rw [hAκ_apply, real_inner_self_eq_norm_sq, hJ_norm]
    have hnorm : ‖u‖ ^ 2 = ‖PeriodicSobolev.toL2 u.val‖ ^ 2 + periodicGradEnergy 1 L u.val :=
      norm_sq_one_eq_L2_add_periodicGradEnergy u.val
    have hlow2 : periodicGradEnergy 1 L u.val - ‖Q₂‖ * ‖PeriodicSobolev.toL2 u.val‖ ^ 2 ≤
        hillForm2 L α ω hα φ hφ_cont hφ_per u.val u.val := by
      rw [hillForm2_apply, periodicGradInner_self_eq_energy]; linarith [(abs_le.1 (hq2_abs u)).1]
    have h1 := (mul_le_mul_of_nonneg_left hlow2 hθ_pos.le).trans <|
      mul_le_of_le_one_left (hL2_nonneg u.val u.property) ((min_le_left _ _).trans (by norm_num))
    have h2 := mul_le_mul_of_nonneg_right hθ_mul (sq_nonneg ‖PeriodicSobolev.toL2 u.val‖)
    have h3 := mul_le_mul_of_nonneg_right (min_le_left θ (κ ^ 2 / 2))
      (periodicGradEnergy_nonneg u.val)
    have h4 := mul_le_mul_of_nonneg_right (min_le_right θ (κ ^ 2 / 2))
      (sq_nonneg ‖PeriodicSobolev.toL2 u.val‖)
    rw [hnorm]; dsimp only [γA]; linarith
  have hAκ : IsCoercive Aκ :=
    ⟨γA, hγA_pos, fun u ↦ by rw [mul_assoc, ← sq]; exact hAκ_coerc_ineq u⟩
  have hAκ_symm : ∀ u v : V, Aκ u v = Aκ v u := fun u v ↦ by
    rw [hAκ_apply, hAκ_apply, hillForm2_apply, hillForm2_apply, periodicGradInner_symm,
      inner_mulPotentialCLM_symm, real_inner_comm (PeriodicSobolev.toL2 u.val),
      real_inner_comm (J u) (J v)]
  let Rκ : H →L[ℝ] H := hAκ.formSolutionOperator J
  have hRκ_symm := hAκ.isSymmetric_formSolutionOperator J hAκ_symm
  have hRκ_nonneg (x : H) : 0 ≤ ⟪Rκ x, x⟫_ℝ := by
    rw [real_inner_comm]; exact hAκ.inner_formSolutionOperator_self_nonneg J x
  -- Step 3: Uniformly coercive shifted Schur form `Bform lam` on `V`.
  let C : ℝ := ‖Q₁‖ + 1
  have hκC_nonneg : 0 ≤ κ ^ 2 + C := by dsimp only [C]; positivity
  let Bform (lam : ℝ) : V →L[ℝ] V →L[ℝ] ℝ :=
    shiftedHillFormCLM J hJ_norm_le Q₁ hκC_nonneg Rκ (sq_nonneg lam)
  have hBform_apply (lam : ℝ) (u v : V) :
      Bform lam u v = hillForm1 L α ω hα φ hφ_cont hφ_per u.val v.val +
        (κ ^ 2 + C) * ⟪J u, J v⟫_ℝ + lam ^ 2 * ⟪Rκ (J u), J v⟫_ℝ := by
    rw [shiftedHillFormCLM_apply, hillForm1_apply]
  have hBform_coerc (lam : ℝ) : IsCoercive (Bform lam) := ⟨1, zero_lt_one, fun u ↦ by
    rw [hBform_apply, hillForm1_apply, periodicGradInner_self_eq_energy, real_inner_self_eq_norm_sq,
      hJ_norm, one_mul, ← sq]
    have hnorm : ‖u‖ ^ 2 = ‖PeriodicSobolev.toL2 u.val‖ ^ 2 + periodicGradEnergy 1 L u.val :=
      norm_sq_one_eq_L2_add_periodicGradEnergy u.val
    have hR : 0 ≤ lam ^ 2 * ⟪Rκ (J u), J u⟫_ℝ := mul_nonneg (sq_nonneg lam) (hRκ_nonneg (J u))
    have hκu : 0 ≤ κ ^ 2 * ‖PeriodicSobolev.toL2 u.val‖ ^ 2 := by positivity
    rw [hnorm]; dsimp only [C]; linarith [(abs_le.1 (hq1_abs u)).1]⟩
  have hBform_symm (lam : ℝ) : ∀ u v : V, Bform lam u v = Bform lam v u := fun u v ↦ by
    have hR : ⟪Rκ (J u), J v⟫_ℝ = ⟪Rκ (J v), J u⟫_ℝ :=
      (hRκ_symm (J u) (J v)).trans (real_inner_comm _ _)
    rw [hBform_apply, hBform_apply, hillForm1_apply, hillForm1_apply, periodicGradInner_symm,
      inner_mulPotentialCLM_symm, real_inner_comm (PeriodicSobolev.toL2 u.val),
      real_inner_comm (J u) (J v), hR]
  -- Step 4: Lowest Rayleigh quotient `μ(lam) = ‖(hB lam).formSolutionOperator J‖⁻¹ - C`.
  let μ : ℝ → ℝ := fun lam ↦ ‖(hBform_coerc lam).formSolutionOperator J‖⁻¹ - C
  have hμ_le (lam : ℝ) (v : V) :
      μ lam * ‖J v‖ ^ 2 ≤ hillForm1 L α ω hα φ hφ_cont hφ_per v.val v.val +
        κ ^ 2 * ‖J v‖ ^ 2 + lam ^ 2 * ⟪Rκ (J v), J v⟫_ℝ := by
    have h := (hBform_coerc lam).inv_norm_formSolutionOperator_mul_norm_apply_sq_le J
      (hBform_symm lam) v
    rw [hBform_apply, real_inner_self_eq_norm_sq] at h; dsimp only [μ]; linarith
  have hle_μ (lam c : ℝ)
      (hc : ∀ v : V, c * ‖J v‖ ^ 2 ≤ hillForm1 L α ω hα φ hφ_cont hφ_per v.val v.val +
        κ ^ 2 * ‖J v‖ ^ 2 + lam ^ 2 * ⟪Rκ (J v), J v⟫_ℝ) : c ≤ μ lam := by
    have hle := ((hBform_coerc lam).isGreatest_inv_norm_formSolutionOperator
      (hBform_symm lam) hJ_ne).2 (show c + C ∈ _ from fun v ↦ by
        rw [hBform_apply, real_inner_self_eq_norm_sq]; linarith [hc v])
    dsimp only [μ]; linarith
  -- Step 5a: `μ 0 < 0`.
  have hμ_zero_neg : μ 0 < 0 := by
    have h := hμ_le 0 ⟨ψ₀, hψ₀V⟩
    simp only [sq, zero_mul, add_zero, hJ_norm] at h
    rw [← sq] at h
    exact ((mul_neg_iff.1 (show μ 0 * ‖PeriodicSobolev.toL2 ψ₀‖ ^ 2 < 0 by linarith)).resolve_left
      fun ⟨_, hneg⟩ ↦ not_lt.2 hψ₀_norm_pos.le hneg).1
  -- Step 5b: `μ lamBig > 0` via Cauchy-Schwarz for `A_κ` and AM-GM.
  let C₀ : ℝ := ‖Q₁‖ + ‖Q₂‖
  let lamBig : ℝ := C₀ + 1
  have hlamBig_pos : 0 < lamBig := by dsimp only [lamBig, C₀]; positivity
  have hμ_big_pos : 0 < μ lamBig := lt_of_lt_of_le zero_lt_one <| hle_μ lamBig 1 fun u ↦ by
    let z : V := hAκ.formSolutionMap J (J u)
    have hA_nonneg (w : V) : 0 ≤ Aκ w w :=
      le_trans (mul_nonneg hγA_pos.le (sq_nonneg _)) (hAκ_coerc_ineq w)
    have hcs : (‖J u‖ ^ 2) ^ 2 ≤ Aκ u u * ⟪Rκ (J u), J u⟫_ℝ := by
      have h1 : Aκ z u = ‖J u‖ ^ 2 := by
        rw [hAκ.apply_formSolutionMap J (J u) u, real_inner_self_eq_norm_sq]
      have h2 : Aκ z z = ⟪Rκ (J u), J u⟫_ℝ := by
        rw [real_inner_comm, hAκ.inner_formSolutionOperator_self J (J u)]
      rw [← h1, ← h2, mul_comm]; exact bilform_cauchy_schwarz Aκ hAκ_symm hA_nonneg z u
    have hamgm := amgm_sq_helper (t := lamBig) (hA_nonneg u) (hRκ_nonneg (J u)) hcs
    have hcomp : -C₀ * ‖J u‖ ^ 2 ≤ hillForm1 L α ω hα φ hφ_cont hφ_per u.val u.val +
        κ ^ 2 * ‖J u‖ ^ 2 - (1 / 2) * Aκ u u := by
      rw [hAκ_apply, hillForm1_apply, hillForm2_apply, periodicGradInner_self_eq_energy,
        real_inner_self_eq_norm_sq, hJ_norm]
      have hQ2_nn : 0 ≤ ‖Q₂‖ * ‖PeriodicSobolev.toL2 u.val‖ ^ 2 := by positivity
      have hκ_nn : 0 ≤ κ ^ 2 * ‖PeriodicSobolev.toL2 u.val‖ ^ 2 := by positivity
      dsimp only [C₀]; linarith [(abs_le.1 (hq1_abs u)).1, (abs_le.1 (hq2_abs u)).2,
        periodicGradEnergy_nonneg u.val]
    dsimp only [lamBig] at hamgm ⊢; linarith
  -- Step 5c: Continuity of `μ`.
  have hμ_lip (lam₁ lam₂ : ℝ) : |μ lam₁ - μ lam₂| ≤ |lam₁ ^ 2 - lam₂ ^ 2| * ‖Rκ‖ := by
    have hone (a b : ℝ) : μ a - |a ^ 2 - b ^ 2| * ‖Rκ‖ ≤ μ b :=
      hle_μ b (μ a - |a ^ 2 - b ^ 2| * ‖Rκ‖) fun v ↦ by
        have hR_le : ⟪Rκ (J v), J v⟫_ℝ ≤ ‖Rκ‖ * ‖J v‖ ^ 2 :=
          (real_inner_le_norm _ _).trans <|
            (mul_le_mul_of_nonneg_right (Rκ.le_opNorm _) (norm_nonneg _)).trans_eq (by ring)
        have hdiff : (a ^ 2 - b ^ 2) * ⟪Rκ (J v), J v⟫_ℝ ≤ |a ^ 2 - b ^ 2| * ‖Rκ‖ * ‖J v‖ ^ 2 :=
          (mul_le_mul_of_nonneg_right (le_abs_self _) (hRκ_nonneg (J v))).trans <|
            (mul_le_mul_of_nonneg_left hR_le (abs_nonneg _)).trans_eq (by ring)
        linarith [hμ_le a v]
    rw [abs_le]; refine ⟨?_, by linarith [hone lam₁ lam₂]⟩
    have h := hone lam₂ lam₁; rw [abs_sub_comm] at h; linarith
  have hμ_cont : Continuous μ := continuous_iff_continuousAt.2 fun lam₀ ↦
    Metric.continuousAt_iff.2 fun ε hε ↦ by
      have htend : Tendsto (fun x : ℝ ↦ |x ^ 2 - lam₀ ^ 2| * ‖Rκ‖) (𝓝 lam₀) (𝓝 0) := by
        simpa using ((by fun_prop : Continuous fun x : ℝ ↦
          |x ^ 2 - lam₀ ^ 2| * ‖Rκ‖).continuousAt (x := lam₀)).tendsto
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhds_nhds.1 htend ε hε
      refine ⟨δ, hδ_pos, fun x hx ↦ (Real.dist_eq .. ▸ hμ_lip x lam₀).trans_lt ?_⟩
      simpa [Real.dist_eq, abs_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))] using hδ hx
  -- Step 6: IVT gives `lamStar ∈ (0, lamBig]` with `μ lamStar = 0`.
  obtain ⟨lamStar, hlamStar_mem, hμ_zero⟩ :=
    intermediate_value_Icc hlamBig_pos.le hμ_cont.continuousOn ⟨hμ_zero_neg.le, hμ_big_pos.le⟩
  have hlamStar_pos : 0 < lamStar :=
    hlamStar_mem.1.lt_of_ne' fun h0 ↦ by rw [h0] at hμ_zero; linarith
  -- Step 7: Ground-state eigenvector `w₂` of `Bform lamStar`.
  obtain ⟨w₂, hw₂_ne, hw₂_eig⟩ :=
    (hBform_coerc lamStar).exists_ne_zero_forall_apply_eq_inv_norm_smul_inner hJ_comp
      (hBform_symm lamStar) hJ_ne
  have hinv_eq : ‖(hBform_coerc lamStar).formSolutionOperator J‖⁻¹ = C := by
    dsimp only [μ] at hμ_zero; linarith
  have hw₂_weak (v : V) :
      hillForm1 L α ω hα φ hφ_cont hφ_per w₂.val v.val +
        κ ^ 2 * ⟪J w₂, J v⟫_ℝ + lamStar ^ 2 * ⟪Rκ (J w₂), J v⟫_ℝ = 0 := by
    have h := hw₂_eig v; rw [hBform_apply, hinv_eq] at h; linarith
  -- Step 8: Set `w₁ = -lamStar • Aκ⁻¹ (J w₂)` and verify both weak equations.
  let w₁ : V := (-lamStar) • hAκ.formSolutionMap J (J w₂)
  have hJw₁ : J w₁ = (-lamStar) • Rκ (J w₂) := by
    dsimp only [w₁, Rκ]; rw [map_smul, hAκ.formSolutionOperator_apply]
  refine ⟨κ, hκ_pos, lamStar, hlamStar_pos, w₁.val, w₂.val, w₁.property, w₂.property,
    fun h0 ↦ hw₂_ne (Subtype.ext h0), fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · have hAeq : Aκ w₁ ⟨v, hv⟩ = -lamStar * ⟪J w₂, J ⟨v, hv⟩⟫_ℝ := by
      dsimp only [w₁]; rw [map_smul, smul_apply, smul_eq_mul, hAκ.apply_formSolutionMap]
    rw [hAκ_apply] at hAeq; simpa only [hJ_inner] using hAeq
  · have h2 := hw₂_weak ⟨v, hv⟩
    have hinner1 : ⟪J w₁, J ⟨v, hv⟩⟫_ℝ = -lamStar * ⟪Rκ (J w₂), J ⟨v, hv⟩⟫_ℝ := by
      rw [hJw₁, inner_smul_left, conj_trivial]
    simp only [hJ_inner] at h2 hinner1
    have hmul : lamStar * ⟪PeriodicSobolev.toL2 w₁.val, PeriodicSobolev.toL2 v⟫_ℝ =
        -(lamStar ^ 2 * ⟪Rκ (J w₂), J ⟨v, hv⟩⟫_ℝ) := by rw [hinner1]; ring
    linarith

private theorem weak_laplacian_rearrange {L : ℝ} [Fact (0 < L)]
    (Q : L2Per L →L[ℝ] L2Per L) (c a : ℝ) (u y v : H1Per L)
    (h : periodicGradInner 1 L u v + ⟪Q (PeriodicSobolev.toL2 u), PeriodicSobolev.toL2 v⟫_ℝ +
        c * ⟪PeriodicSobolev.toL2 u, PeriodicSobolev.toL2 v⟫_ℝ =
        a * ⟪PeriodicSobolev.toL2 y, PeriodicSobolev.toL2 v⟫_ℝ) :
    periodicGradInner 1 L u v =
      ⟪a • PeriodicSobolev.toL2 y - c • PeriodicSobolev.toL2 u -
        Q (PeriodicSobolev.toL2 u), PeriodicSobolev.toL2 v⟫_ℝ := by
  rw [inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left, conj_trivial, conj_trivial]
  linarith

private theorem satisfiesRealSpectralProblem_of_H2_eq {L α ω : ℝ} [Fact (0 < L)] {hα : 0 < α}
    {φ : ℝ → ℝ} {hφ_cont : Continuous φ} {hφ_per : Function.Periodic φ L}
    {κ lam : ℝ} {w₁_H1 w₂_H1 : H1Per L} {w₁ w₂ : H2Per L} (hw₂_ne : w₂_H1 ≠ 0)
    (hw₁_lo : PeriodicSobolev.toLower (by omega : 1 ≤ 2) w₁ = w₁_H1)
    (hw₂_lo : PeriodicSobolev.toLower (by omega : 1 ≤ 2) w₂ = w₂_H1)
    (hw₁_lap : -PeriodicSobolev.toL2 (periodicLaplacianL 1 L 0 w₁) =
      (-lam) • PeriodicSobolev.toL2 w₂_H1 - κ ^ 2 • PeriodicSobolev.toL2 w₁_H1 -
        mulPotentialCLM L (potential2 α ω φ) (continuous_potential2 (ω := ω) hα hφ_cont)
          (periodic_potential2 (ω := ω) hφ_per) (PeriodicSobolev.toL2 w₁_H1))
    (hw₂_lap : -PeriodicSobolev.toL2 (periodicLaplacianL 1 L 0 w₂) =
      lam • PeriodicSobolev.toL2 w₁_H1 - κ ^ 2 • PeriodicSobolev.toL2 w₂_H1 -
        mulPotentialCLM L (potential1 α ω φ) (continuous_potential1 (ω := ω) hα hφ_cont)
          (periodic_potential1 (ω := ω) hφ_per) (PeriodicSobolev.toL2 w₂_H1)) :
    let w : ProdH2Per L := WithLp.toLp 2 (w₁, w₂)
    w ≠ 0 ∧ SatisfiesRealSpectralProblem L α ω hα φ hφ_cont hφ_per κ lam w := by
  intro w
  have hw₁_L2 : PeriodicSobolev.toL2 w₁ = PeriodicSobolev.toL2 w₁_H1 := by
    rw [← PeriodicSobolev.toL2_toLower (by omega : 1 ≤ 2) w₁, hw₁_lo]
  have hw₂_L2 : PeriodicSobolev.toL2 w₂ = PeriodicSobolev.toL2 w₂_H1 := by
    rw [← PeriodicSobolev.toL2_toLower (by omega : 1 ≤ 2) w₂, hw₂_lo]
  have hw_ne : w ≠ 0 := fun h0 ↦ hw₂_ne <| by
    have h2 : w₂ = 0 := by simpa [w] using congrArg (fun z : ProdH2Per L ↦ z.ofLp.2) h0
    rw [← hw₂_lo, h2, map_zero]
  refine ⟨hw_ne, (satisfiesRealSpectralProblem_iff ..).2 ?_⟩
  apply WithLp.ofLp_injective 2; refine Prod.ext ?_ ?_
  · simp only [WithLp.ofLp_smul, Prod.smul_fst, WithLp.ofLp_fst, transverseOpS_fst,
      symplecticJ_fst, prodH2ToL2_snd, hillOp2_apply]; dsimp only [w, WithLp.fst, WithLp.snd]
    rw [hw₁_lap, hw₁_L2, hw₂_L2, smul_neg, neg_smul]; abel
  · simp only [WithLp.ofLp_smul, Prod.smul_snd, WithLp.ofLp_snd, transverseOpS_snd,
      symplecticJ_snd, prodH2ToL2_fst, hillOp1_apply]; dsimp only [w, WithLp.fst, WithLp.snd]
    rw [hw₂_lap, hw₁_L2, hw₂_L2]; abel

section InstabilityTheorems

variable (L α ω : ℝ) [Fact (0 < L)] (hα : 0 < α) (φ : ℝ → ℝ)
  (hφ_cont : Continuous φ) (hφ_per : Function.Periodic φ L)

/-- Self-contained Rousset--Tzvetkov transverse instability theorem on the full space
$\mathbb{H}^2_{\mathrm{per}}(\mathbb{T}_L)$: if $\mathcal{L}_2 \ge 0$ on $H^1_{\mathrm{per}}$
and $\mathcal{L}_1$ has a negative quadratic-form direction, then there exist $\kappa > 0$,
$\lambda > 0$, and $w \in \mathbb{H}^2_{\mathrm{per}} \setminus \{0\}$ solving
$\mathcal{S}(\kappa) w = \lambda J w$. -/
theorem rousset_tzvetkov_instability_full
    (hL2_nonneg : ∀ u : H1Per L, 0 ≤ hillForm2 L α ω hα φ hφ_cont hφ_per u u)
    (hL1_neg : ∃ ψ₀ : H1Per L, hillForm1 L α ω hα φ hφ_cont hφ_per ψ₀ ψ₀ < 0) :
    ∃ κ > 0, ∃ lam > 0, ∃ w : ProdH2Per L,
      w ≠ 0 ∧ SatisfiesRealSpectralProblem L α ω hα φ hφ_cont hφ_per κ lam w := by
  have _ : CompleteSpace (⊤ : Submodule ℝ (H1Per L)) := isClosed_univ.completeSpace_coe
  obtain ⟨κ, hκ, lam, hlam, w₁_H1, w₂_H1, -, -, hw₂_ne, hweak1, hweak2⟩ :=
    exists_weak_schur_eigenpair L α ω hα φ hφ_cont hφ_per ⊤ ⊤ isClosed_univ
      (fun _ _ ↦ trivial) (fun u _ ↦ hL2_nonneg u) (let ⟨ψ₀, hψ₀⟩ := hL1_neg; ⟨ψ₀, trivial, hψ₀⟩)
  let Q₁ := mulPotentialCLM L (potential1 α ω φ) (continuous_potential1 (ω := ω) hα hφ_cont)
    (periodic_potential1 (ω := ω) hφ_per)
  let Q₂ := mulPotentialCLM L (potential2 α ω φ) (continuous_potential2 (ω := ω) hα hφ_cont)
    (periodic_potential2 (ω := ω) hφ_per)
  obtain ⟨w₁, hw₁_lo, hw₁_lap⟩ := exists_H2_of_weak_laplacian (u := w₁_H1)
    (f := (-lam) • PeriodicSobolev.toL2 w₂_H1 - κ ^ 2 • PeriodicSobolev.toL2 w₁_H1 -
      Q₂ (PeriodicSobolev.toL2 w₁_H1)) fun v ↦
      weak_laplacian_rearrange Q₂ (κ ^ 2) (-lam) w₁_H1 w₂_H1 v
        (by simpa only [hillForm2_apply] using hweak1 v trivial)
  obtain ⟨w₂, hw₂_lo, hw₂_lap⟩ := exists_H2_of_weak_laplacian (u := w₂_H1)
    (f := lam • PeriodicSobolev.toL2 w₁_H1 - κ ^ 2 • PeriodicSobolev.toL2 w₂_H1 -
      Q₁ (PeriodicSobolev.toL2 w₂_H1)) fun v ↦
      weak_laplacian_rearrange Q₁ (κ ^ 2) lam w₂_H1 w₁_H1 v
        (by simpa only [hillForm1_apply] using hweak2 v trivial)
  obtain ⟨hw_ne, hspec⟩ :=
    satisfiesRealSpectralProblem_of_H2_eq hw₂_ne hw₁_lo hw₂_lo hw₁_lap hw₂_lap
  exact ⟨κ, hκ, lam, hlam, WithLp.toLp 2 (w₁, w₂), hw_ne, hspec⟩

/-- Corollary: `rousset_tzvetkov_instability_full` yields transverse instability
(`IsTransversallyUnstable`) and refutes transverse stability. -/
theorem isTransversallyUnstable_of_hillForms_full
    (hL2_nonneg : ∀ u : H1Per L, 0 ≤ hillForm2 L α ω hα φ hφ_cont hφ_per u u)
    (hL1_neg : ∃ ψ₀ : H1Per L, hillForm1 L α ω hα φ hφ_cont hφ_per ψ₀ ψ₀ < 0) :
    IsTransversallyUnstable L α ω hα φ hφ_cont hφ_per ∧
      ¬ IsTransversallyStable L α ω hα φ hφ_cont hφ_per := by
  obtain ⟨κ, hκ, lam, hlam, w, hw, hspec⟩ :=
    rousset_tzvetkov_instability_full L α ω hα φ hφ_cont hφ_per hL2_nonneg hL1_neg
  exact isTransversallyUnstable_of_real_eigenpair hκ hlam hw hspec

/-- Self-contained Rousset--Tzvetkov transverse instability theorem on the odd sector
$H^2_{\mathrm{per,odd}}(\mathbb{T}_L) \times H^2_{\mathrm{per,odd}}(\mathbb{T}_L)$: if
$|\varphi|$ is even, $\mathcal{L}_{2,\mathrm{odd}} \ge 0$, and $\mathcal{L}_{1,\mathrm{odd}}$ has
a negative quadratic-form direction, then there exist $\kappa > 0$, $\lambda > 0$, and a nonzero
odd eigenfunction $w \in \mathbb{H}^2_{\mathrm{per,odd}}$ solving
$\mathcal{S}(\kappa) w = \lambda J w$. -/
theorem rousset_tzvetkov_instability_odd
    (hφ_abs_even : ∀ x : ℝ, |φ (-x)| = |φ x|)
    (hL2_nonneg : ∀ u : H1Per L, IsOddL2 u.val →
      0 ≤ hillForm2 L α ω hα φ hφ_cont hφ_per u u)
    (hL1_neg : ∃ ψ₀ : H1Per L, IsOddL2 ψ₀.val ∧
      hillForm1 L α ω hα φ hφ_cont hφ_per ψ₀ ψ₀ < 0) :
    ∃ κ > 0, ∃ lam > 0, ∃ w : ProdH2Per L,
      w ≠ 0 ∧ IsOddL2 w.ofLp.1.val ∧ IsOddL2 w.ofLp.2.val ∧
      SatisfiesRealSpectralProblem L α ω hα φ hφ_cont hφ_per κ lam w := by
  have hmaps : ∀ u : H1Per L, u ∈ oddSubmodule L 1 →
      PeriodicSobolev.toL2 u ∈ oddL2Submodule L := fun u hu ↦
    (mem_oddL2Submodule_iff _).2 (by
      rw [PeriodicSobolev.toL2_apply]; exact (mem_oddSubmodule_iff u).1 hu)
  obtain ⟨κ, hκ, lam, hlam, w₁_H1, w₂_H1, hw₁_odd, hw₂_odd, hw₂_ne, hweak1, hweak2⟩ :=
    exists_weak_schur_eigenpair L α ω hα φ hφ_cont hφ_per
      (oddSubmodule L 1) (oddL2Submodule L) (isClosed_oddL2Submodule L) hmaps
      (fun u hu ↦ hL2_nonneg u ((mem_oddSubmodule_iff u).1 hu))
      (let ⟨ψ₀, hodd, hneg⟩ := hL1_neg; ⟨ψ₀, (mem_oddSubmodule_iff ψ₀).2 hodd, hneg⟩)
  let Q₁ := mulPotentialCLM L (potential1 α ω φ) (continuous_potential1 (ω := ω) hα hφ_cont)
    (periodic_potential1 (ω := ω) hφ_per)
  let Q₂ := mulPotentialCLM L (potential2 α ω φ) (continuous_potential2 (ω := ω) hα hφ_cont)
    (periodic_potential2 (ω := ω) hφ_per)
  have hodd_rhs {q : ℝ → ℝ} (hq_c : Continuous q) (hq_p : Function.Periodic q L)
      (hq_ev : ∀ x, q (-x) = q x) {a b : ℝ} {u y : H1Per L}
      (hu : u ∈ oddSubmodule L 1) (hy : y ∈ oddSubmodule L 1) :
      IsOddL2 (a • PeriodicSobolev.toL2 y - b • PeriodicSobolev.toL2 u -
        mulPotentialCLM L q hq_c hq_p (PeriodicSobolev.toL2 u)) :=
    (mem_oddL2Submodule_iff _).1 ((oddL2Submodule L).sub_mem ((oddL2Submodule L).sub_mem
      ((oddL2Submodule L).smul_mem _ (hmaps y hy)) ((oddL2Submodule L).smul_mem _ (hmaps u hu)))
      (mulPotentialCLM_maps_odd hq_c hq_p hq_ev (hmaps u hu)))
  obtain ⟨w₁, hw₁_mem, hw₁_lo, hw₁_lap⟩ := exists_H2_odd_of_weak_laplacian_odd
    ((mem_oddSubmodule_iff w₁_H1).1 hw₁_odd)
    (hodd_rhs (continuous_potential2 (ω := ω) hα hφ_cont) (periodic_potential2 (ω := ω) hφ_per)
      (fun x ↦ by simp only [potential2_apply, hφ_abs_even]) hw₁_odd hw₂_odd) fun v hv ↦
      weak_laplacian_rearrange Q₂ (κ ^ 2) (-lam) w₁_H1 w₂_H1 v
        (by simpa only [hillForm2_apply] using hweak1 v hv)
  obtain ⟨w₂, hw₂_mem, hw₂_lo, hw₂_lap⟩ := exists_H2_odd_of_weak_laplacian_odd
    ((mem_oddSubmodule_iff w₂_H1).1 hw₂_odd)
    (hodd_rhs (continuous_potential1 (ω := ω) hα hφ_cont) (periodic_potential1 (ω := ω) hφ_per)
      (fun x ↦ by simp only [potential1_apply, hφ_abs_even]) hw₂_odd hw₁_odd) fun v hv ↦
      weak_laplacian_rearrange Q₁ (κ ^ 2) lam w₂_H1 w₁_H1 v
        (by simpa only [hillForm1_apply] using hweak2 v hv)
  obtain ⟨hw_ne, hspec⟩ :=
    satisfiesRealSpectralProblem_of_H2_eq hw₂_ne hw₁_lo hw₂_lo hw₁_lap hw₂_lap
  exact ⟨κ, hκ, lam, hlam, WithLp.toLp 2 (w₁, w₂), hw_ne,
    (mem_oddSubmodule_iff w₁).1 hw₁_mem, (mem_oddSubmodule_iff w₂).1 hw₂_mem, hspec⟩

/-- Corollary: `rousset_tzvetkov_instability_odd` yields transverse instability
(`IsTransversallyUnstable`) and refutes transverse stability. -/
theorem isTransversallyUnstable_of_hillForms_odd
    (hφ_abs_even : ∀ x : ℝ, |φ (-x)| = |φ x|)
    (hL2_nonneg : ∀ u : H1Per L, IsOddL2 u.val →
      0 ≤ hillForm2 L α ω hα φ hφ_cont hφ_per u u)
    (hL1_neg : ∃ ψ₀ : H1Per L, IsOddL2 ψ₀.val ∧
      hillForm1 L α ω hα φ hφ_cont hφ_per ψ₀ ψ₀ < 0) :
    IsTransversallyUnstable L α ω hα φ hφ_cont hφ_per ∧
      ¬ IsTransversallyStable L α ω hα φ hφ_cont hφ_per := by
  obtain ⟨κ, hκ, lam, hlam, w, hw, -, -, hspec⟩ :=
    rousset_tzvetkov_instability_odd L α ω hα φ hφ_cont hφ_per hφ_abs_even hL2_nonneg hL1_neg
  exact isTransversallyUnstable_of_real_eigenpair hκ hlam hw hspec

end InstabilityTheorems

end Papers.arxiv_2310_03467

end
