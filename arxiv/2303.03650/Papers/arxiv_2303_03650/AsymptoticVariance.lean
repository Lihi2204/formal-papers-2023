module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael C. H. Choi, Geoffrey Wolfer,
   "Systematic Approaches to Generate Reversiblizations of Markov Chains", arXiv:2303.03650
   (arXiv:2303.03650v4), https://arxiv.org/abs/2303.03650,
   DOI: https://doi.org/10.1109/tit.2023.3304685. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2303_03650.DirichletPeskunTheory

/-!
# Asymptotic Variance, Leisen--Mira Peskun Ordering, and CTMC Time-Average Variance Convergence

Asymptotic variance $\sigma^2(h, L, \pi)$ of bounded observables $h : X \to \mathbb{R}$ for
finite-state $\pi$-reversible continuous-time Markov chains, its Dirichlet/Poisson variational
characterization, Leisen--Mira Peskun monotonicity ($L_1 \succeq L_2 \implies \sigma^2(h, L_1, \pi)
\le \sigma^2(h, L_2, \pi)$), and the continuous-time ergodic variance limit connecting
$\sigma^2(h, L, \pi)$ to the rescaled path time-average variance
$t \cdot \mathrm{Var}_\pi\!\left(\frac{1}{t}\int_0^t h(X_s)\,\mathrm{d}s\right)$ as
$t \to \infty$ for Michael C. H. Choi and Geoffrey Wolfer,
*Systematic Approaches to Generate Reversiblizations of Markov Chains* (`arXiv:2303.03650v4`).

## Main declarations

* `genAsympVar`: asymptotic variance $\sigma^2(h, L, \pi) = 2\langle (-L)^{-1} \tilde{h},
  \tilde{h} \rangle_\pi = 2\langle g, \tilde{h} \rangle_\pi$ for $\tilde{h} = h - \pi(h)$ and
  $(-L) g = \tilde{h}$ on $\ell^2_0(\pi)$ (with spectral formula
  `genAsympVar_eq_two_mul_sum_sq_div_eigenvalues`).
* `genAsympVar_nonneg`, `genAsympVar_le_of_peskunDominates`,
  `genAsympVar_eq_two_mul_sSup`: nonnegativity, Leisen--Mira Peskun monotonicity
  $\sigma^2(h, L_1, \pi) \le \sigma^2(h, L_2, \pi)$, and the Dirichlet variational formula
  $\sigma^2(h, L, \pi) = 2\sup_{g} (2\langle g, \tilde{h} \rangle_\pi - \langle -L g, g
  \rangle_\pi)$.
* `ctmcTimeAvgVar`, `ctmcTimeAvgVar_eq_double_integral`,
  `ctmcTimeAvgVar_eq_two_mul_l2Inner_sub`,
  `tendsto_ctmcTimeAvgVar_eq_genAsympVar`: genuine CTMC path-law time-average
  variance $\mathrm{Var}_\pi(t^{-1}\int_0^t h(X_s)\,\mathrm{d}s)$ and its exact convergence
  $t \cdot \mathrm{Var}_\pi(t^{-1}\int_0^t h(X_s)\,\mathrm{d}s) \to \sigma^2(h, L, \pi)$ as
  $t \to \infty$.

## Source correspondence

* `paper.tex` (`arXiv:2303.03650v4`), Section 3.5
  (Eq. (3.18) at line 1092 and Theorem 3.7 at lines 1109–1142).
-/

public section

open scoped BigOperators Matrix ENNReal NNReal Topology

namespace Papers.arxiv_2303_03650

section MatrixBlock1
open Matrix ProbabilityTheory

open ProbabilityTheory Filter
open scoped RealInnerProductSpace

section AsymptoticVariance

variable {X : Type*} [Fintype X]

private lemma sum_mul_sub_mean_eq_zero {π : X → ℝ} (hπ : IsProbDist π) (h : X → ℝ) :
    ∑ x : X, π x * (h x - ∑ z, π z * h z) = 0 := by
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hπ.sum_eq_one, one_mul, sub_self]

/-- Canonical $\pi$-mean-zero Poisson solution $g = (-L)^{-1} (h - \pi(h))$ on $\ell^2_0(\pi)$
defined via `Classical.choose` on `existsUnique_meanZero_neg_poisson` when $\pi > 0$ and
$\lambda_2(L, \pi) > 0$. -/
noncomputable def genPoissonSol [Nontrivial X] {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {L : Matrix X X ℝ} (hL : IsReversibleGenerator π L)
    (hgap : 0 < genSpectralGap π L) (h : X → ℝ) : X → ℝ :=
  Classical.choose (existsUnique_meanZero_neg_poisson hπ hπ_pos hL hgap
    (h := h - fun _ ↦ ∑ z, π z * h z)
    (by simp_rw [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
          hπ.sum_eq_one, one_mul, sub_self]))

private lemma genPoissonSol_mean [Nontrivial X] {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {L : Matrix X X ℝ} (hL : IsReversibleGenerator π L)
    (hgap : 0 < genSpectralGap π L) (h : X → ℝ) :
    ∑ x, π x * genPoissonSol hπ hπ_pos hL hgap h x = 0 :=
  (Classical.choose_spec (existsUnique_meanZero_neg_poisson hπ hπ_pos hL hgap
    (h := h - fun _ ↦ ∑ z, π z * h z) (sum_mul_sub_mean_eq_zero hπ h))).1.1

private lemma neg_mulVec_genPoissonSol [Nontrivial X] {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {L : Matrix X X ℝ} (hL : IsReversibleGenerator π L)
    (hgap : 0 < genSpectralGap π L) (h : X → ℝ) :
    (-L) *ᵥ genPoissonSol hπ hπ_pos hL hgap h = h - fun _ ↦ ∑ z, π z * h z :=
  (Classical.choose_spec (existsUnique_meanZero_neg_poisson hπ hπ_pos hL hgap
    (h := h - fun _ ↦ ∑ z, π z * h z) (sum_mul_sub_mean_eq_zero hπ h))).1.2

/-- Uniqueness characterization of `genPoissonSol`: any $\pi$-mean-zero vector $g$ solving
$(-L) g = h - \pi(h)$ equals `genPoissonSol hπ hπ_pos hL hgap h`. -/
theorem eq_genPoissonSol_of [Nontrivial X] {π : X → ℝ} (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {L : Matrix X X ℝ} (hL : IsReversibleGenerator π L) (hgap : 0 < genSpectralGap π L)
    {h g : X → ℝ} (hg_mean : ∑ x, π x * g x = 0)
    (hg_eq : (-L) *ᵥ g = h - fun _ ↦ ∑ z, π z * h z) :
    g = genPoissonSol hπ hπ_pos hL hgap h :=
  ((Classical.choose_spec (existsUnique_meanZero_neg_poisson hπ hπ_pos hL hgap
    (h := h - fun _ ↦ ∑ z, π z * h z) (sum_mul_sub_mean_eq_zero hπ h))).2 g ⟨hg_mean, hg_eq⟩)

/-- Asymptotic variance $\sigma^2(h, L, \pi) = 2\langle g, h - \pi(h) \rangle_\pi =
2\langle (-L) g, g \rangle_\pi$ of an observable $h : X \to \mathbb{R}$ with respect to a
$\pi$-reversible generator $L$ with positive spectral gap $\lambda_2(L, \pi) > 0$. -/
noncomputable def genAsympVar [Nontrivial X] {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {L : Matrix X X ℝ} (hL : IsReversibleGenerator π L)
    (hgap : 0 < genSpectralGap π L) (h : X → ℝ) : ℝ :=
  2 * l2Inner π (genPoissonSol hπ hπ_pos hL hgap h) (h - fun _ ↦ ∑ z, π z * h z)

/-- Definitional expansion of `genAsympVar`. -/
theorem genAsympVar_def [Nontrivial X] {π : X → ℝ} (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {L : Matrix X X ℝ} (hL : IsReversibleGenerator π L) (hgap : 0 < genSpectralGap π L)
    (h : X → ℝ) :
    genAsympVar hπ hπ_pos hL hgap h =
      2 * l2Inner π (genPoissonSol hπ hπ_pos hL hgap h) (h - fun _ ↦ ∑ z, π z * h z) := by rfl

/-- Dirichlet-energy representation $\sigma^2(h, L, \pi) = 2\langle (-L) g, g \rangle_\pi$ where
$g = (-L)^{-1}(h - \pi(h))$. -/
theorem genAsympVar_eq_two_mul_dirichlet [Nontrivial X] {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {L : Matrix X X ℝ} (hL : IsReversibleGenerator π L)
    (hgap : 0 < genSpectralGap π L) (h : X → ℝ) :
    genAsympVar hπ hπ_pos hL hgap h =
      2 * l2Inner π ((-L) *ᵥ genPoissonSol hπ hπ_pos hL hgap h)
        (genPoissonSol hπ hπ_pos hL hgap h) := by
  rw [genAsympVar_def, neg_mulVec_genPoissonSol, l2Inner_comm]

/-- Nonnegativity of `genAsympVar`. -/
theorem genAsympVar_nonneg [Nontrivial X] {π : X → ℝ} (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {L : Matrix X X ℝ} (hL : IsReversibleGenerator π L) (hgap : 0 < genSpectralGap π L)
    (h : X → ℝ) : 0 ≤ genAsympVar hπ hπ_pos hL hgap h := by
  rw [genAsympVar_eq_two_mul_dirichlet]
  exact mul_nonneg (by norm_num) (l2Inner_neg_mulVec_nonneg hπ.nonneg hL _)

/-- Adding a constant leaves `genAsympVar` invariant. -/
theorem genAsympVar_add_const [Nontrivial X] {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {L : Matrix X X ℝ} (hL : IsReversibleGenerator π L)
    (hgap : 0 < genSpectralGap π L) (h : X → ℝ) (c : ℝ) :
    genAsympVar hπ hπ_pos hL hgap (h + fun _ ↦ c) = genAsympVar hπ hπ_pos hL hgap h := by
  have hsub : (h + fun _ ↦ c) - (fun _ ↦ ∑ z, π z * (h + fun _ : X ↦ c) z) =
      h - fun _ ↦ ∑ z, π z * h z := by
    ext x
    have hsum : ∑ z : X, π z * (h + fun _ : X ↦ c) z = ∑ z : X, π z * h z + c := by
      calc ∑ z : X, π z * (h + fun _ : X ↦ c) z
          = ∑ z : X, (π z * h z + π z * c) :=
              Finset.sum_congr rfl fun z _ ↦ by
                have hz : (h + fun _ : X ↦ c) z = h z + c := by rfl
                rw [hz, mul_add]
        _ = (∑ z : X, π z * h z) + ∑ z : X, π z * c := Finset.sum_add_distrib
        _ = ∑ z : X, π z * h z + c := by rw [← Finset.sum_mul, hπ.sum_eq_one, one_mul]
    have hx : (h + fun _ : X ↦ c) x = h x + c := by rfl
    change (h + fun _ : X ↦ c) x - ∑ z : X, π z * (h + fun _ : X ↦ c) z = h x - ∑ z : X, π z * h z
    rw [hsum, hx]; ring
  have hg : genPoissonSol hπ hπ_pos hL hgap (h + fun _ ↦ c) = genPoissonSol hπ hπ_pos hL hgap h :=
    eq_genPoissonSol_of hπ hπ_pos hL hgap (genPoissonSol_mean hπ hπ_pos hL hgap (h + fun _ ↦ c))
      ((neg_mulVec_genPoissonSol hπ hπ_pos hL hgap (h + fun _ ↦ c)).trans hsub)
  rw [genAsympVar_def, genAsympVar_def, hsub, hg]

private lemma two_mul_l2Inner_sub_dirichlet_le [Nontrivial X] {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {L : Matrix X X ℝ} (hL : IsReversibleGenerator π L)
    (hgap : 0 < genSpectralGap π L) (h f : X → ℝ) :
    2 * l2Inner π f (h - fun _ ↦ ∑ z, π z * h z) - l2Inner π ((-L) *ᵥ f) f ≤
      (1 / 2 : ℝ) * genAsympVar hπ hπ_pos hL hgap h := by
  let g := genPoissonSol hπ hπ_pos hL hgap h
  let h₀ : X → ℝ := h - fun _ ↦ ∑ z, π z * h z
  have hE_eq : l2Inner π ((-L) *ᵥ g) f = l2Inner π f h₀ := by
    rw [neg_mulVec_genPoissonSol, l2Inner_comm]
  have hexp : l2Inner π ((-L) *ᵥ (f - g)) (f - g) =
      l2Inner π ((-L) *ᵥ f) f - 2 * l2Inner π f h₀ + l2Inner π g h₀ := by
    rw [Matrix.mulVec_sub]
    have h2 : ∀ a b c d : X → ℝ,
        l2Inner π (a - b) (c - d) = l2Inner π a c - l2Inner π a d - l2Inner π b c +
          l2Inner π b d := fun a b c d ↦ by
      simp only [l2Inner_def, Pi.sub_apply]
      simp_rw [show ∀ x, π x * ((a x - b x) * (c x - d x)) =
        π x * (a x * c x) - π x * (a x * d x) - π x * (b x * c x) + π x * (b x * d x)
        from fun x ↦ by ring, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [h2, hL.l2Inner_neg_mulVec_eq f g, hE_eq, neg_mulVec_genPoissonSol, l2Inner_comm π g h₀]
    ring
  have hnn := l2Inner_neg_mulVec_nonneg hπ.nonneg hL (f - g)
  rw [genAsympVar_def]; change _ ≤ (1 / 2 : ℝ) * (2 * l2Inner π g h₀); linarith

/-- Exact variational characterization of `genAsympVar`: for every $f : X \to \mathbb{R}$,
$2\langle f, h - \pi(h) \rangle_\pi - \langle -L f, f \rangle_\pi \le \frac{1}{2}\sigma^2(h, L,
\pi)$, with equality at $f = (-L)^{-1}(h - \pi(h))$. -/
theorem genAsympVar_eq_two_mul_sSup [Nontrivial X] {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {L : Matrix X X ℝ} (hL : IsReversibleGenerator π L)
    (hgap : 0 < genSpectralGap π L) (h : X → ℝ) :
    genAsympVar hπ hπ_pos hL hgap h =
      2 * sSup {r : ℝ | ∃ f : X → ℝ, r =
        2 * l2Inner π f (h - fun _ ↦ ∑ z, π z * h z) - l2Inner π ((-L) *ᵥ f) f} := by
  let g := genPoissonSol hπ hπ_pos hL hgap h
  let h₀ : X → ℝ := h - fun _ ↦ ∑ z, π z * h z
  have hatt : 2 * l2Inner π g h₀ - l2Inner π ((-L) *ᵥ g) g =
      (1 / 2 : ℝ) * genAsympVar hπ hπ_pos hL hgap h := by
    rw [genAsympVar_def, neg_mulVec_genPoissonSol, l2Inner_comm π h₀ g]; ring
  have hsup : sSup {r : ℝ | ∃ f : X → ℝ, r = 2 * l2Inner π f h₀ - l2Inner π ((-L) *ᵥ f) f} =
      (1 / 2 : ℝ) * genAsympVar hπ hπ_pos hL hgap h :=
    IsGreatest.csSup_eq ⟨⟨g, hatt.symm⟩,
      fun _ ⟨f, rf⟩ ↦ rf ▸ two_mul_l2Inner_sub_dirichlet_le hπ hπ_pos hL hgap h f⟩
  rw [hsup]; ring

/-- **Leisen--Mira Peskun monotonicity of asymptotic variance**:
if $L_1 \succeq L_2$ in $\mathcal{L}(\pi)$ with $\pi > 0$ and $\lambda_2(L_2, \pi) > 0$, then
$\sigma^2(h, L_1, \pi) \le \sigma^2(h, L_2, \pi)$ for every observable $h : X \to \mathbb{R}$. -/
theorem genAsympVar_le_of_peskunDominates [Nontrivial X] {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {L₁ L₂ : Matrix X X ℝ} (hL₁ : IsReversibleGenerator π L₁)
    (hL₂ : IsReversibleGenerator π L₂) (hgap₂ : 0 < genSpectralGap π L₂)
    (hdom : PeskunDominates L₁ L₂) (h : X → ℝ) :
    genAsympVar hπ hπ_pos hL₁ (lt_of_lt_of_le hgap₂
      (genSpectralGap_le_of_peskunDominates hπ hπ_pos hL₁ hL₂ hdom)) h ≤
      genAsympVar hπ hπ_pos hL₂ hgap₂ h := by
  let hgap₁ := lt_of_lt_of_le hgap₂ (genSpectralGap_le_of_peskunDominates hπ hπ_pos hL₁ hL₂ hdom)
  let g₁ := genPoissonSol hπ hπ_pos hL₁ hgap₁ h
  let h₀ : X → ℝ := h - fun _ ↦ ∑ z, π z * h z
  rw [genAsympVar_eq_two_mul_dirichlet]
  have h1 : l2Inner π ((-L₁) *ᵥ g₁) g₁ = 2 * l2Inner π g₁ h₀ - l2Inner π ((-L₁) *ᵥ g₁) g₁ := by
    rw [neg_mulVec_genPoissonSol, l2Inner_comm π h₀ g₁]; ring
  have h2 : 2 * l2Inner π g₁ h₀ - l2Inner π ((-L₁) *ᵥ g₁) g₁ ≤
      2 * l2Inner π g₁ h₀ - l2Inner π ((-L₂) *ᵥ g₁) g₁ :=
    sub_le_sub_left (l2Inner_neg_mulVec_le_of_peskunDominates hπ.nonneg hL₁ hL₂ hdom g₁) _
  have h3 := two_mul_l2Inner_sub_dirichlet_le hπ hπ_pos hL₂ hgap₂ h g₁
  linarith

/-- Spectral expansion of asymptotic variance:
$\sigma^2(h, L, \pi) = 2 \sum_{j} \lambda_j^{-1} \langle \varphi_j, \sqrt{\pi} \tilde{h} \rangle^2$
in the orthonormal eigenbasis of `symmNegGeneratorRestrict` on `meanZeroSubmodule π`. -/
theorem genAsympVar_eq_two_mul_sum_sq_div_eigenvalues [Nontrivial X] [DecidableEq X]
    {π : X → ℝ} (hπ : IsProbDist π) (hπ_pos : ∀ x, 0 < π x)
    {L : Matrix X X ℝ} (hL : IsReversibleGenerator π L) (hgap : 0 < genSpectralGap π L)
    (h : X → ℝ) :
    genAsympVar hπ hπ_pos hL hgap h =
      2 * ∑ j : Fin (Module.finrank ℝ (meanZeroSubmodule π)),
        ⟪genMeanZeroEigenvectorBasis hπ_pos hL j,
          (⟨WithLp.toLp 2 (fun x ↦ √(π x) * (h x - ∑ z, π z * h z)),
            (mem_meanZeroSubmodule_mul_sqrt_iff hπ.nonneg _).mpr (by
              simp only [l2Inner_def, mul_one]
              exact sum_mul_sub_mean_eq_zero hπ h)⟩ : meanZeroSubmodule π)⟫ ^ 2 /
          genMeanZeroEigenvalues hπ_pos hL j := by
  let h₀ : X → ℝ := h - fun _ ↦ ∑ z, π z * h z
  let g := genPoissonSol hπ hπ_pos hL hgap h
  let b := genMeanZeroEigenvectorBasis hπ_pos hL
  let u : meanZeroSubmodule π :=
    ⟨WithLp.toLp 2 (fun x ↦ √(π x) * h₀ x),
      (mem_meanZeroSubmodule_mul_sqrt_iff hπ.nonneg _).mpr (by
        simp only [l2Inner_def, mul_one]; exact sum_mul_sub_mean_eq_zero hπ h)⟩
  let v : meanZeroSubmodule π :=
    ⟨WithLp.toLp 2 (fun x ↦ √(π x) * g x),
      (mem_meanZeroSubmodule_mul_sqrt_iff hπ.nonneg _).mpr (by
        simp only [l2Inner_def, mul_one]; exact genPoissonSol_mean hπ hπ_pos hL hgap h)⟩
  have hS : symmNegGeneratorRestrict hπ_pos hL v = u := by
    apply Subtype.ext; ext x; rw [coe_symmNegGeneratorRestrict_apply]
    have hm := congrFun (symmNegGenerator_mulVec_sqrt_mul hπ_pos L g) x
    rw [neg_mulVec_genPoissonSol] at hm
    simpa [Matrix.toLpLin_apply, u, v, h₀] using hm
  have hinner_b : ∀ j, ⟪b j, v⟫ = (genMeanZeroEigenvalues hπ_pos hL j)⁻¹ * ⟪b j, u⟫ := fun j ↦ by
    have h1 : genMeanZeroEigenvalues hπ_pos hL j * ⟪b j, v⟫ = ⟪b j, u⟫ := by
      calc genMeanZeroEigenvalues hπ_pos hL j * ⟪b j, v⟫
          = ⟪genMeanZeroEigenvalues hπ_pos hL j • b j, v⟫ := by rw [inner_smul_left, conj_trivial]
        _ = ⟪symmNegGeneratorRestrict hπ_pos hL (b j), v⟫ := by
              rw [apply_genMeanZeroEigenvectorBasis]
        _ = ⟪b j, symmNegGeneratorRestrict hπ_pos hL v⟫ :=
              isSymmetric_symmNegGeneratorRestrict hπ_pos hL (b j) v
        _ = ⟪b j, u⟫ := by rw [hS]
    exact (eq_inv_mul_iff_mul_eq₀ (genMeanZeroEigenvalues_pos hπ hπ_pos hL hgap j).ne').mpr h1
  have huv : l2Inner π g h₀ = ⟪u, v⟫ := by
    change _ = ⟪(u : EuclideanSpace ℝ X), (v : EuclideanSpace ℝ X)⟫
    rw [← l2Inner_eq_inner_mul_sqrt hπ.nonneg, l2Inner_comm]
  rw [genAsympVar_def, huv]
  have hparseval : ⟪u, v⟫ = ∑ j, ⟪b j, u⟫ * ⟪b j, v⟫ := by
    conv_lhs => rw [(b.sum_repr' u).symm]
    rw [sum_inner]; exact Finset.sum_congr rfl fun j _ ↦ by rw [inner_smul_left, conj_trivial]
  rw [hparseval]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hu_eq : u = ⟨WithLp.toLp 2 (fun x ↦ √(π x) * (h x - ∑ z, π z * h z)),
      (mem_meanZeroSubmodule_mul_sqrt_iff hπ.nonneg _).mpr (by
        simp only [l2Inner_def, mul_one]; exact sum_mul_sub_mean_eq_zero hπ h)⟩ := by
    apply Subtype.ext; ext x; simp [u, h₀]
  rw [hinner_b j, div_eq_mul_inv, ← hu_eq]; ring

end AsymptoticVariance

end MatrixBlock1

/-! ### 4. Continuous-Time Path Time-Average Variance and Asymptotic Convergence -/

section ProbabilityTheoryBlock2
open ProbabilityTheory

section TimeAvgVariance

variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
  [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Stationary variance of the time-averaged observable $t^{-1} \int_0^t h(X_s)\,\mathrm{d}s$
for $t > 0$ under `ctmcLaw π hπ L hL` (for $t \le 0$, equals `0`). -/
noncomputable def ctmcTimeAvgVar (π : X → ℝ) (hπ : IsProbDist π) (L : Matrix X X ℝ)
    (hL : L.IsMarkovGenerator) (h : X → ℝ) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else
    let mean_h : ℝ := ∑ z, π z * h z
    ∫ ω, ((1 / t) * ∫ s in (0 : ℝ)..t, (h (ctmcPath ω s.toNNReal) - mean_h)) ^ 2
      ∂(ctmcLaw π hπ L hL)

/-- Definitional expansion of `ctmcTimeAvgVar`. -/
theorem ctmcTimeAvgVar_def (π : X → ℝ) (hπ : IsProbDist π) (L : Matrix X X ℝ)
    (hL : L.IsMarkovGenerator) (h : X → ℝ) (t : ℝ) :
    ctmcTimeAvgVar π hπ L hL h t = if t ≤ 0 then 0 else
      ∫ ω, ((1 / t) * ∫ s in (0 : ℝ)..t, (h (ctmcPath ω s.toNNReal) - ∑ z, π z * h z)) ^ 2
        ∂(ctmcLaw π hπ L hL) := by rfl

private lemma ctmcLaw_path_expectation_pair {π : X → ℝ} (hπ : IsProbDist π)
    {L : Matrix X X ℝ} (hL : IsReversibleGenerator π L) (f : X → ℝ) {s u : ℝ} (hs : 0 ≤ s)
    (hsu : s ≤ u) :
    ∫ ω, f (ctmcPath ω s.toNNReal) * f (ctmcPath ω u.toNNReal)
        ∂(ctmcLaw π hπ L hL.isMarkovGenerator) =
      l2Inner π (NormedSpace.exp ((u - s) • L) *ᵥ f) f := by
  let P := ctmcLaw π hπ L hL.isMarkovGenerator
  let s_nn : ℝ≥0 := s.toNNReal
  let u_nn : ℝ≥0 := u.toNNReal
  have hs_coe : (s_nn : ℝ) = s := Real.coe_toNNReal s hs
  have hu_coe : (u_nn : ℝ) = u := Real.coe_toNNReal u (hs.trans hsu)
  have hsu_nn : s_nn ≤ u_nn := Real.toNNReal_le_toNNReal hsu
  have hstat : π ᵥ* NormedSpace.exp (s • L) = π :=
    Matrix.vecMul_exp_smul_eq_self_of_vecMul_eq_zero hL.vecMul_eq_zero s
  have hpart : (fun ω : CTMCSpace X ↦ f (ctmcPath ω s_nn) * f (ctmcPath ω u_nn)) =
      fun ω ↦ ∑ x : X, ∑ y : X, (f x * f y) *
        ({ω' : CTMCSpace X | ctmcPath ω' s_nn = x ∧ ctmcPath ω' u_nn = y}).indicator
          (fun _ ↦ (1 : ℝ)) ω := by
    ext ω; symm
    calc ∑ x : X, ∑ y : X, (f x * f y) *
          ({ω' | ctmcPath ω' s_nn = x ∧ ctmcPath ω' u_nn = y}).indicator (fun _ ↦ (1 : ℝ)) ω
        = ∑ x : X, ∑ y : X, if ctmcPath ω s_nn = x ∧ ctmcPath ω u_nn = y then f x * f y else 0 :=
            Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
              by_cases hxy : ctmcPath ω s_nn = x ∧ ctmcPath ω u_nn = y <;> simp [hxy]
      _ = ∑ x : X, if ctmcPath ω s_nn = x then f x * f (ctmcPath ω u_nn) else 0 :=
            Finset.sum_congr rfl fun x _ ↦ by
              have hite : ∀ y : X, (if ctmcPath ω s_nn = x ∧ ctmcPath ω u_nn = y then
                  f x * f y else 0) =
                  if y = ctmcPath ω u_nn then
                    (if ctmcPath ω s_nn = x then f x * f (ctmcPath ω u_nn) else 0) else 0 :=
                fun y ↦ by
                  by_cases hx : ctmcPath ω s_nn = x <;> by_cases hy : ctmcPath ω u_nn = y
                  · simp [hx, hy]
                  · simp [hx, hy, Ne.symm hy]
                  · simp [hx, hy]
                  · simp [hx, hy, Ne.symm hy]
              simp_rw [hite, Finset.sum_ite_eq']; simp
      _ = f (ctmcPath ω s_nn) * f (ctmcPath ω u_nn) := by
            have hite : ∀ x : X, (if ctmcPath ω s_nn = x then
                f x * f (ctmcPath ω u_nn) else 0) =
                if x = ctmcPath ω s_nn then f (ctmcPath ω s_nn) * f (ctmcPath ω u_nn) else 0 :=
              fun x ↦ by
                by_cases hx : ctmcPath ω s_nn = x
                · simp [hx]
                · simp [hx, Ne.symm hx]
            simp_rw [hite, Finset.sum_ite_eq']; simp
  have hmeas_ind : ∀ x y : X, MeasureTheory.Integrable
      (fun ω ↦ (f x * f y) *
        ({ω' : CTMCSpace X | ctmcPath ω' s_nn = x ∧ ctmcPath ω' u_nn = y}).indicator
          (fun _ ↦ (1 : ℝ)) ω) P := fun x y ↦ by
    have hms : MeasurableSet {ω' : CTMCSpace X | ctmcPath ω' s_nn = x ∧ ctmcPath ω' u_nn = y} :=
      ((measurable_ctmcPath s_nn) (measurableSet_singleton x)).inter
        ((measurable_ctmcPath u_nn) (measurableSet_singleton y))
    exact ((MeasureTheory.integrable_const (1 : ℝ)).indicator hms).const_mul (f x * f y)
  have hint_eq : ∫ ω, f (ctmcPath ω s_nn) * f (ctmcPath ω u_nn) ∂P =
      ∑ x : X, ∑ y : X, (f x * f y) *
        P.real {ω' : CTMCSpace X | ctmcPath ω' s_nn = x ∧ ctmcPath ω' u_nn = y} := by
    rw [hpart, MeasureTheory.integral_finsetSum _ fun x _ ↦
      MeasureTheory.integrable_finsetSum _ fun y _ ↦ hmeas_ind x y]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [MeasureTheory.integral_finsetSum _ fun y _ ↦ hmeas_ind x y]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hms : MeasurableSet {ω' : CTMCSpace X | ctmcPath ω' s_nn = x ∧ ctmcPath ω' u_nn = y} :=
      ((measurable_ctmcPath s_nn) (measurableSet_singleton x)).inter
        ((measurable_ctmcPath u_nn) (measurableSet_singleton y))
    rw [MeasureTheory.integral_const_mul]
    congr 1
    change ∫ (a : CTMCSpace X),
      {ω' | ctmcPath ω' s_nn = x ∧ ctmcPath ω' u_nn = y}.indicator 1 a ∂P = _
    rw [MeasureTheory.integral_indicator_one hms, MeasureTheory.measureReal_def]
  change ∫ ω, f (ctmcPath ω s_nn) * f (ctmcPath ω u_nn) ∂P = _
  rw [hint_eq]
  have hpair_apply : ∀ x y : X,
      P.real {ω' : CTMCSpace X | ctmcPath ω' s_nn = x ∧ ctmcPath ω' u_nn = y} =
        (π ᵥ* NormedSpace.exp (s • L)) x * (NormedSpace.exp ((u - s) • L)) x y := fun x y ↦ by
    have h := ctmcLaw_path_pair_eq π hπ L hL.isMarkovGenerator hsu_nn x y
    simpa only [hs_coe, hu_coe] using h
  simp_rw [hpair_apply, hstat]
  have hcomm_mat : l2Inner π (NormedSpace.exp ((u - s) • L) *ᵥ f) f =
      l2Inner π f (NormedSpace.exp ((u - s) • L) *ᵥ f) := l2Inner_comm π _ f
  rw [hcomm_mat, l2Inner_def]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by ring

/-- Semigroup double-integral representation of `ctmcTimeAvgVar`: for `0 < t`,
`ctmcTimeAvgVar π hπ L hL.isMarkovGenerator h t = (2 / t ^ 2) * ∫ s in 0..t, (t - s) *
⟪exp (s • L) h₀, h₀⟫_π`. -/
theorem ctmcTimeAvgVar_eq_double_integral {π : X → ℝ} (hπ : IsProbDist π)
    {L : Matrix X X ℝ} (hL : IsReversibleGenerator π L) (h : X → ℝ) {t : ℝ} (ht : 0 < t) :
    ctmcTimeAvgVar π hπ L hL.isMarkovGenerator h t =
      (2 / t ^ 2) * ∫ s in (0 : ℝ)..t, (t - s) *
        l2Inner π (NormedSpace.exp (s • L) *ᵥ (h - fun _ ↦ ∑ z, π z * h z))
          (h - fun _ ↦ ∑ z, π z * h z) := by
  let P := ctmcLaw π hπ L hL.isMarkovGenerator
  let f : X → ℝ := h - fun _ ↦ ∑ z, π z * h z
  obtain ⟨z_max, -, hz_max⟩ := Finset.exists_max_image Finset.univ (fun z ↦ |f z|)
    Finset.univ_nonempty
  let M : ℝ := |f z_max|
  have hf_bdd : ∀ x : X, |f x| ≤ M := fun x ↦ hz_max x (Finset.mem_univ x)
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hf_bdd z_max)
  have hmeas_path : Measurable (fun p : ℝ × CTMCSpace X ↦ f (ctmcPath p.2 p.1.toNNReal)) :=
    (Measurable.of_discrete (f := f)).comp
      (measurable_ctmcPath_uncurry.comp (measurable_snd.prodMk (measurable_fst.real_toNNReal)))
  let μI : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) t)
  have hI_fin : MeasureTheory.IsFiniteMeasure μI :=
    ⟨by rw [MeasureTheory.Measure.restrict_apply_univ, Real.volume_Ioc]
        exact ENNReal.ofReal_lt_top⟩
  have hsq_eq : ∀ ω : CTMCSpace X,
      (∫ s in (0 : ℝ)..t, f (ctmcPath ω s.toNNReal)) ^ 2 =
        ∫ p : ℝ × ℝ, f (ctmcPath ω p.1.toNNReal) * f (ctmcPath ω p.2.toNNReal)
          ∂(μI.prod μI) := fun ω ↦ by
    rw [intervalIntegral.integral_of_le ht.le, sq]
    have hint1 : MeasureTheory.Integrable (fun s : ℝ ↦ f (ctmcPath ω s.toNNReal)) μI :=
      (MeasureTheory.integrable_const M).mono'
        (hmeas_path.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (MeasureTheory.ae_of_all μI fun s ↦ (Real.norm_eq_abs _).trans_le (hf_bdd _))
    change (∫ s : ℝ, f (ctmcPath ω s.toNNReal) ∂μI) *
        (∫ s : ℝ, f (ctmcPath ω s.toNNReal) ∂μI) = _
    exact (MeasureTheory.integral_prod_mul (μ := μI) (ν := μI)
      (f := fun s : ℝ ↦ f (ctmcPath ω s.toNNReal))
      (g := fun s : ℝ ↦ f (ctmcPath ω s.toNNReal))).symm
  have hmeas_triple : Measurable
      (fun q : (ℝ × ℝ) × CTMCSpace X ↦
        f (ctmcPath q.2 q.1.1.toNNReal) * f (ctmcPath q.2 q.1.2.toNNReal)) :=
    (hmeas_path.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (hmeas_path.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hint_triple : MeasureTheory.Integrable
      (Function.uncurry fun (p : ℝ × ℝ) (ω : CTMCSpace X) ↦
        f (ctmcPath ω p.1.toNNReal) * f (ctmcPath ω p.2.toNNReal))
      ((μI.prod μI).prod P) :=
    (MeasureTheory.integrable_const (M * M)).mono' hmeas_triple.aestronglyMeasurable
      (MeasureTheory.ae_of_all _ fun ⟨p, ω⟩ ↦ by
        change |f (ctmcPath ω p.1.toNNReal) * f (ctmcPath ω p.2.toNNReal)| ≤ M * M
        rw [abs_mul]
        exact mul_le_mul (hf_bdd _) (hf_bdd _) (abs_nonneg _) hM_nn)
  have hfubini : ∫ ω, (∫ s in (0 : ℝ)..t, f (ctmcPath ω s.toNNReal)) ^ 2 ∂P =
      ∫ p : ℝ × ℝ, (∫ ω, f (ctmcPath ω p.1.toNNReal) * f (ctmcPath ω p.2.toNNReal) ∂P)
        ∂(μI.prod μI) := by
    simp_rw [hsq_eq]
    exact (MeasureTheory.integral_integral_swap (μ := μI.prod μI) (ν := P) hint_triple).symm
  have hdef : ctmcTimeAvgVar π hπ L hL.isMarkovGenerator h t =
      (1 / t ^ 2) * ∫ ω, (∫ s in (0 : ℝ)..t, f (ctmcPath ω s.toNNReal)) ^ 2 ∂P := by
    rw [ctmcTimeAvgVar_def, ite_eq_right ht.not_ge]
    have hpull : (fun ω ↦ ((1 / t) * ∫ s in (0 : ℝ)..t, f (ctmcPath ω s.toNNReal)) ^ 2) =
        fun ω ↦ (1 / t ^ 2) * (∫ s in (0 : ℝ)..t, f (ctmcPath ω s.toNNReal)) ^ 2 := by
      ext ω; ring
    change ∫ ω, ((1 / t) * ∫ s in (0 : ℝ)..t, f (ctmcPath ω s.toNNReal)) ^ 2 ∂P = _
    rw [hpull, MeasureTheory.integral_const_mul]
  let φ : ℝ → ℝ := fun r ↦ l2Inner π (NormedSpace.exp (r • L) *ᵥ f) f
  have hφ_cont : Continuous φ := by
    simp only [φ, l2Inner_def, Matrix.mulVec, dotProduct]
    refine continuous_finsetSum _ fun x _ ↦ continuous_const.mul ?_
    refine Continuous.mul ?_ continuous_const
    exact continuous_finsetSum _ fun y _ ↦
      (((continuous_apply y).comp ((continuous_apply x).comp
        (Matrix.continuous_exp_smul L))).mul continuous_const)
  have hsymm_pair : ∀ s u : ℝ, 0 ≤ s → 0 ≤ u →
      ∫ ω, f (ctmcPath ω s.toNNReal) * f (ctmcPath ω u.toNNReal) ∂P = φ |u - s| := by
    intro s u hs hu
    rcases le_total s u with hsu | hus
    · rw [abs_of_nonneg (sub_nonneg.mpr hsu)]
      exact ctmcLaw_path_expectation_pair hπ hL f hs hsu
    · rw [abs_of_nonpos (sub_nonpos.mpr hus), neg_sub]
      simp_rw [mul_comm (f (ctmcPath _ s.toNNReal))]
      exact ctmcLaw_path_expectation_pair hπ hL f hu hus
  have hae_Ioc : ∀ᵐ p : ℝ × ℝ ∂(μI.prod μI),
      p.1 ∈ Set.Ioc (0 : ℝ) t ∧ p.2 ∈ Set.Ioc (0 : ℝ) t := by
    rw [MeasureTheory.ae_iff]
    have hsub : {p : ℝ × ℝ | ¬ (p.1 ∈ Set.Ioc (0 : ℝ) t ∧ p.2 ∈ Set.Ioc (0 : ℝ) t)} =
        ((Set.Ioc (0 : ℝ) t)ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ (Set.Ioc (0 : ℝ) t)ᶜ) := by
      ext ⟨a, b⟩; simp only [Set.mem_ofPred_eq, not_and_or, Set.mem_union, Set.mem_prod,
        Set.mem_compl_iff, Set.mem_univ, and_true, true_and]
    rw [hsub]
    refine MeasureTheory.measure_union_null ?_ ?_
    · rw [MeasureTheory.Measure.prod_prod, MeasureTheory.Measure.restrict_apply
        measurableSet_Ioc.compl, Set.compl_inter_self, MeasureTheory.measure_empty, zero_mul]
    · rw [MeasureTheory.Measure.prod_prod, MeasureTheory.Measure.restrict_apply
        measurableSet_Ioc.compl, Set.compl_inter_self, MeasureTheory.measure_empty, mul_zero]
  have hpair_eq : ∫ p : ℝ × ℝ, (∫ ω, f (ctmcPath ω p.1.toNNReal) * f (ctmcPath ω p.2.toNNReal) ∂P)
      ∂(μI.prod μI) = ∫ s in (0 : ℝ)..t, ∫ u in (0 : ℝ)..t, φ |u - s| := by
    have hcongr : ∀ᵐ p : ℝ × ℝ ∂(μI.prod μI),
        ∫ ω, f (ctmcPath ω p.1.toNNReal) * f (ctmcPath ω p.2.toNNReal) ∂P = φ |p.2 - p.1| :=
      hae_Ioc.mono fun p hp ↦ hsymm_pair p.1 p.2 hp.1.1.le hp.2.1.le
    rw [MeasureTheory.integral_congr_ae hcongr]
    have hcont_prod : Continuous (fun p : ℝ × ℝ ↦ φ |p.2 - p.1|) :=
      hφ_cont.comp (continuous_abs.comp (continuous_snd.sub continuous_fst))
    obtain ⟨p_max, -, hp_max⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
      (⟨(0, 0), ⟨le_rfl, ht.le⟩, ⟨le_rfl, ht.le⟩⟩ :
        (Set.Icc (0 : ℝ) t ×ˢ Set.Icc (0 : ℝ) t).Nonempty)
      hcont_prod.continuousOn.abs
    let M_φ : ℝ := |φ (|p_max.2 - p_max.1|)|
    have hint_prod : MeasureTheory.Integrable (fun p : ℝ × ℝ ↦ φ |p.2 - p.1|) (μI.prod μI) := by
      refine (MeasureTheory.integrable_const M_φ).mono' hcont_prod.aestronglyMeasurable ?_
      filter_upwards [hae_Ioc] with p hp
      rw [Real.norm_eq_abs]
      exact hp_max ⟨Set.Ioc_subset_Icc_self hp.1, Set.Ioc_subset_Icc_self hp.2⟩
    rw [MeasureTheory.integral_prod _ hint_prod]
    simp_rw [intervalIntegral.integral_of_le ht.le]
    rfl
  have hinner_split : ∀ s ∈ Set.Icc (0 : ℝ) t,
      ∫ u in (0 : ℝ)..t, φ |u - s| =
        (∫ r in (0 : ℝ)..s, φ r) + (∫ r in (0 : ℝ)..(t - s), φ r) := fun s hs ↦ by
    have hint_abs : ∀ a b : ℝ, IntervalIntegrable (fun u ↦ φ |u - s|) MeasureTheory.volume a b :=
      fun a b ↦ (hφ_cont.comp (continuous_abs.comp
        (continuous_id.sub continuous_const))).intervalIntegrable a b
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_abs 0 s) (hint_abs s t)]
    congr 1
    · have hcongr : Set.EqOn (fun u ↦ φ |u - s|) (fun u ↦ φ (s - u)) (Set.uIcc 0 s) := fun u hu ↦ by
        rw [Set.uIcc_of_le hs.1] at hu
        change φ |u - s| = φ (s - u)
        rw [abs_of_nonpos (sub_nonpos.mpr hu.2), neg_sub]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_comp_sub_left φ s]
      simp
    · have hcongr : Set.EqOn (fun u ↦ φ |u - s|) (fun u ↦ φ (u - s)) (Set.uIcc s t) := fun u hu ↦ by
        rw [Set.uIcc_of_le hs.2] at hu
        change φ |u - s| = φ (u - s)
        rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_comp_sub_right φ s]
      simp
  let Φ : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, φ r
  have hΦ_deriv : ∀ s : ℝ, HasDerivAt Φ (φ s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hφ_cont.intervalIntegrable 0 s)
      (hφ_cont.stronglyMeasurableAtFilter _ _) hφ_cont.continuousAt
  have hΦ_cont : Continuous Φ := continuous_iff_continuousAt.mpr fun s ↦ (hΦ_deriv s).continuousAt
  have hΦ_swap : ∫ s in (0 : ℝ)..t, Φ s = ∫ s in (0 : ℝ)..t, Φ (t - s) := by
    have h := intervalIntegral.integral_comp_sub_left Φ (a := 0) (b := t) t
    rw [sub_self, sub_zero] at h
    exact h.symm
  have hibp : ∫ s in (0 : ℝ)..t, Φ (t - s) = ∫ s in (0 : ℝ)..t, (t - s) * φ s := by
    have hderiv_ts : ∀ x : ℝ, HasDerivAt (fun s : ℝ ↦ t - s) (-1) x := fun x ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ t - s) (0 - 1) x :=
        (hasDerivAt_const x t).sub (hasDerivAt_id x)
      simpa using h1
    have hibp' := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := t)
      (u := fun s ↦ t - s) (u' := fun _ ↦ -1) (v := Φ) (v' := φ)
      (fun x _ ↦ hderiv_ts x) (fun x _ ↦ hΦ_deriv x)
      continuousOn_const.intervalIntegrable hφ_cont.continuousOn.intervalIntegrable
    have hΦ0 : Φ 0 = 0 := intervalIntegral.integral_same
    have hneg : ∫ x in (0 : ℝ)..t, (-1 : ℝ) * Φ x = -∫ x in (0 : ℝ)..t, Φ x := by
      simp_rw [neg_one_mul]; exact intervalIntegral.integral_neg
    rw [sub_self, zero_mul, sub_zero, hΦ0, mul_zero, zero_sub, hneg] at hibp'
    rw [← hΦ_swap]; linarith
  have houter : ∫ s in (0 : ℝ)..t, ∫ u in (0 : ℝ)..t, φ |u - s| =
      2 * ∫ s in (0 : ℝ)..t, (t - s) * φ s := by
    rw [intervalIntegral.integral_congr fun s hs ↦ hinner_split s (Set.uIcc_of_le ht.le ▸ hs)]
    have hadd_eq : ∫ s in (0 : ℝ)..t, (Φ s + Φ (t - s)) =
        (∫ s in (0 : ℝ)..t, Φ s) + ∫ s in (0 : ℝ)..t, Φ (t - s) :=
      intervalIntegral.integral_add (hΦ_cont.intervalIntegrable 0 t)
        ((hΦ_cont.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 t)
    change ∫ s in (0 : ℝ)..t, (Φ s + Φ (t - s)) = _
    rw [hadd_eq, hΦ_swap, hibp]; ring
  rw [hdef, hfubini, hpair_eq, houter]; ring

end TimeAvgVariance

section MatrixExpDeriv

open scoped Matrix.Norms.Operator

private lemma hasDerivAt_exp_smul_mulVec {X : Type*} [Fintype X] [DecidableEq X]
    (L : Matrix X X ℝ) (v : X → ℝ) (s : ℝ) (x : X) :
    HasDerivAt (fun r : ℝ ↦ (NormedSpace.exp (r • L) *ᵥ v) x)
      (((NormedSpace.exp (s • L) * L) *ᵥ v) x) s := by
  have hexp := Matrix.hasDerivAt_exp_smul L s
  simp only [Matrix.mulVec, dotProduct]
  have hcoord : ∀ y : X, HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • L) x y)
      ((NormedSpace.exp (s • L) * L) x y) s := fun y ↦ by
    let ev : Matrix X X ℝ →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun A ↦ A x y
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
    exact ev.hasFDerivAt.comp_hasDerivAt s hexp
  simpa using HasDerivAt.fun_sum fun y _ ↦ (hcoord y).mul_const (v y)

private lemma hasDerivAt_exp_smul_left_mulVec {X : Type*} [Fintype X] [DecidableEq X]
    (L : Matrix X X ℝ) (v : X → ℝ) (s r : ℝ) (x : X) :
    HasDerivAt (fun t : ℝ ↦ (NormedSpace.exp ((s - t) • L) *ᵥ v) x)
      (-((L * NormedSpace.exp ((s - r) • L)) *ᵥ v) x) r := by
  have hfun : (fun t : ℝ ↦ (NormedSpace.exp ((s - t) • L) *ᵥ v) x) =
      fun t : ℝ ↦ (NormedSpace.exp (t • (-L)) *ᵥ (NormedSpace.exp (s • L) *ᵥ v)) x := by
    ext t
    rw [Matrix.mulVec_mulVec, smul_neg, ← neg_smul, ← Matrix.exp_add_smul, add_comm,
      ← sub_eq_add_neg]
  have hd := hasDerivAt_exp_smul_mulVec (-L) (NormedSpace.exp (s • L) *ᵥ v) r x
  have hval : ((NormedSpace.exp (r • (-L)) * (-L)) *ᵥ (NormedSpace.exp (s • L) *ᵥ v)) x =
      -((L * NormedSpace.exp ((s - r) • L)) *ᵥ v) x := by
    have hmat : NormedSpace.exp (r • (-L)) * (-L) * NormedSpace.exp (s • L) =
        -(L * NormedSpace.exp ((s - r) • L)) := by
      rw [Matrix.exp_smul_mul_self (-L) r, Matrix.mul_assoc, Matrix.neg_mul]
      congr 1
      rw [smul_neg, ← neg_smul, ← Matrix.exp_add_smul, add_comm, ← sub_eq_add_neg]
    rw [Matrix.mulVec_mulVec, hmat, Matrix.neg_mulVec, Pi.neg_apply]
  rw [hfun, ← hval]
  exact hd

private lemma l2Inner_exp_smul_mulVec {X : Type*} [Fintype X] [DecidableEq X] {π : X → ℝ}
    {L : Matrix X X ℝ} (hL : IsReversibleGenerator π L) (s : ℝ) (u v : X → ℝ) :
    l2Inner π (NormedSpace.exp (s • L) *ᵥ u) v = l2Inner π u (NormedSpace.exp (s • L) *ᵥ v) := by
  let ψ : ℝ → ℝ := fun r ↦
    l2Inner π (NormedSpace.exp (r • L) *ᵥ u) (NormedSpace.exp ((s - r) • L) *ᵥ v)
  have hderiv : ∀ r : ℝ, HasDerivAt ψ 0 r := fun r ↦ by
    have htot : HasDerivAt ψ
        (∑ x : X, π x * (((NormedSpace.exp (r • L) * L) *ᵥ u) x *
            (NormedSpace.exp ((s - r) • L) *ᵥ v) x +
          (NormedSpace.exp (r • L) *ᵥ u) x * (-((L * NormedSpace.exp ((s - r) • L)) *ᵥ v) x)))
        r := by
      simp only [ψ, l2Inner_def]
      exact HasDerivAt.fun_sum fun x _ ↦
        ((hasDerivAt_exp_smul_mulVec L u r x).mul
          (hasDerivAt_exp_smul_left_mulVec L v s r x)).const_mul (π x)
    have hzero :
        (∑ x : X, π x * (((NormedSpace.exp (r • L) * L) *ᵥ u) x *
            (NormedSpace.exp ((s - r) • L) *ᵥ v) x +
          (NormedSpace.exp (r • L) *ᵥ u) x * (-((L * NormedSpace.exp ((s - r) • L)) *ᵥ v) x))) =
        0 := by
      have hcomm : NormedSpace.exp (r • L) * L = L * NormedSpace.exp (r • L) :=
        Matrix.exp_smul_mul_self L r
      have hsplit :
          (∑ x : X, π x * (((NormedSpace.exp (r • L) * L) *ᵥ u) x *
              (NormedSpace.exp ((s - r) • L) *ᵥ v) x +
            (NormedSpace.exp (r • L) *ᵥ u) x * (-((L * NormedSpace.exp ((s - r) • L)) *ᵥ v) x))) =
          l2Inner π (L *ᵥ (NormedSpace.exp (r • L) *ᵥ u)) (NormedSpace.exp ((s - r) • L) *ᵥ v) -
          l2Inner π (NormedSpace.exp (r • L) *ᵥ u) (L *ᵥ (NormedSpace.exp ((s - r) • L) *ᵥ v)) := by
        rw [l2Inner_def, l2Inner_def, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [hcomm, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; ring
      rw [hsplit, hL.l2Inner_mulVec_eq, sub_self]
    exact hzero ▸ htot
  have hconst := is_const_of_deriv_eq_zero (fun r ↦ (hderiv r).differentiableAt)
    (fun r ↦ (hderiv r).deriv) s 0
  simpa [ψ] using hconst

end MatrixExpDeriv

section TimeAvgVariance

variable {X : Type*} [Fintype X] [DecidableEq X] [Nontrivial X]
  [MeasurableSpace X] [MeasurableSingletonClass X]

/-- Exact closed-form expression for `t * ctmcTimeAvgVar` in terms of `genPoissonSol` $g =
(-L)^{-1}(h - \pi(h))$:
$t \cdot \mathrm{Var}_\pi(t^{-1}\int_0^t h(X_s)\,\mathrm{d}s) = \sigma^2(h, L, \pi) -
\frac{2}{t}\langle (I - e^{t L}) g, g \rangle_\pi$. -/
theorem ctmcTimeAvgVar_eq_two_mul_l2Inner_sub {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {L : Matrix X X ℝ} (hL : IsReversibleGenerator π L)
    (hgap : 0 < genSpectralGap π L) (h : X → ℝ) {t : ℝ} (ht : 0 < t) :
    t * ctmcTimeAvgVar π hπ L hL.isMarkovGenerator h t =
      genAsympVar hπ hπ_pos hL hgap h -
        (2 / t) * l2Inner π
          ((1 - NormedSpace.exp (t • L)) *ᵥ genPoissonSol hπ hπ_pos hL hgap h)
          (genPoissonSol hπ hπ_pos hL hgap h) := by
  let g := genPoissonSol hπ hπ_pos hL hgap h
  let h₀ : X → ℝ := h - fun _ ↦ ∑ z, π z * h z
  have hLg : L *ᵥ g = -h₀ := by
    have := neg_mulVec_genPoissonSol hπ hπ_pos hL hgap h
    rw [Matrix.neg_mulVec] at this
    exact neg_eq_iff_eq_neg.mp this
  let ψ : ℝ → ℝ := fun s ↦ l2Inner π (NormedSpace.exp (s • L) *ᵥ g) g
  let ψ' : ℝ → ℝ := fun s ↦ -l2Inner π (NormedSpace.exp (s • L) *ᵥ h₀) g
  let φ : ℝ → ℝ := fun s ↦ l2Inner π (NormedSpace.exp (s • L) *ᵥ h₀) h₀
  have hψ_deriv : ∀ s : ℝ, HasDerivAt ψ (ψ' s) s := fun s ↦ by
    have htot : HasDerivAt ψ (l2Inner π ((NormedSpace.exp (s • L) * L) *ᵥ g) g) s := by
      simp only [ψ, l2Inner_def]
      exact HasDerivAt.fun_sum fun x _ ↦
        ((hasDerivAt_exp_smul_mulVec L g s x).mul_const (g x)).const_mul (π x)
    have hL_eq : (NormedSpace.exp (s • L) * L) *ᵥ g = -(NormedSpace.exp (s • L) *ᵥ h₀) := by
      rw [← Matrix.mulVec_mulVec, hLg, Matrix.mulVec_neg]
    have hinner_neg : l2Inner π (-(NormedSpace.exp (s • L) *ᵥ h₀)) g = ψ' s := by
      simp [ψ', l2Inner_def]
    rwa [hL_eq, hinner_neg] at htot
  have hψ'_eq : ∀ s : ℝ, ψ' s = -l2Inner π (NormedSpace.exp (s • L) *ᵥ g) h₀ := fun s ↦ by
    dsimp only [ψ']
    rw [l2Inner_exp_smul_mulVec hL s h₀ g, l2Inner_comm π h₀]
  have hψ'_deriv : ∀ s : ℝ, HasDerivAt ψ' (φ s) s := fun s ↦ by
    have htot : HasDerivAt (fun r : ℝ ↦ -l2Inner π (NormedSpace.exp (r • L) *ᵥ g) h₀)
        (-l2Inner π ((NormedSpace.exp (s • L) * L) *ᵥ g) h₀) s := by
      simp only [l2Inner_def]
      exact (HasDerivAt.fun_sum fun x _ ↦
        ((hasDerivAt_exp_smul_mulVec L g s x).mul_const (h₀ x)).const_mul (π x)).neg
    have hL_eq : (NormedSpace.exp (s • L) * L) *ᵥ g = -(NormedSpace.exp (s • L) *ᵥ h₀) := by
      rw [← Matrix.mulVec_mulVec, hLg, Matrix.mulVec_neg]
    have hinner_neg : -l2Inner π (-(NormedSpace.exp (s • L) *ᵥ h₀)) h₀ = φ s := by
      simp [φ, l2Inner_def]
    rw [hL_eq, hinner_neg] at htot
    simpa only [funext hψ'_eq] using htot
  have hφ_cont : Continuous φ := by
    simp only [φ, l2Inner_def, Matrix.mulVec, dotProduct]
    refine continuous_finsetSum _ fun x _ ↦ continuous_const.mul <| Continuous.mul
      (continuous_finsetSum _ fun y _ ↦
        (((continuous_apply y).comp ((continuous_apply x).comp
          (Matrix.continuous_exp_smul L))).mul continuous_const))
      continuous_const
  have hψ'_cont : Continuous ψ' :=
    continuous_iff_continuousAt.mpr fun s ↦ (hψ'_deriv s).continuousAt
  have hderiv_ts : ∀ x : ℝ, HasDerivAt (fun s : ℝ ↦ t - s) (-1) x := fun x ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ t - s) (0 - 1) x :=
      (hasDerivAt_const x t).sub (hasDerivAt_id x)
    simpa using h1
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := t)
    (u := fun s ↦ t - s) (u' := fun _ ↦ -1) (v := ψ') (v' := φ)
    (fun x _ ↦ hderiv_ts x) (fun x _ ↦ hψ'_deriv x)
    continuousOn_const.intervalIntegrable hφ_cont.continuousOn.intervalIntegrable
  have hftc : ∫ s in (0 : ℝ)..t, (-1 : ℝ) * ψ' s = -(ψ t - ψ 0) := by
    simp_rw [neg_one_mul]
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
      (fun x _ ↦ hψ_deriv x) (hψ'_cont.intervalIntegrable 0 t)
    rw [intervalIntegral.integral_neg, h1]
  have hψ0_deriv : ψ' 0 = -l2Inner π g h₀ := by
    simp [ψ', Matrix.one_mulVec, l2Inner_comm]
  have hdiff_ψ : ψ 0 - ψ t = l2Inner π ((1 - NormedSpace.exp (t • L)) *ᵥ g) g := by
    have hsub : (1 - NormedSpace.exp (t • L)) *ᵥ g = g - NormedSpace.exp (t • L) *ᵥ g := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [hsub]
    simp only [ψ, l2Inner_def, Pi.sub_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp; ring
  have hint_eq : ∫ s in (0 : ℝ)..t, (t - s) * φ s =
      t * l2Inner π g h₀ - l2Inner π ((1 - NormedSpace.exp (t • L)) *ᵥ g) g := by
    rw [hftc, hψ0_deriv, sub_self, zero_mul, sub_zero] at hibp
    linarith [hdiff_ψ]
  rw [ctmcTimeAvgVar_eq_double_integral hπ hL h ht]
  change t * ((2 / t ^ 2) * ∫ s in (0 : ℝ)..t, (t - s) * φ s) = _
  rw [hint_eq, genAsympVar_def]
  change t * ((2 / t ^ 2) *
      (t * l2Inner π g h₀ - l2Inner π ((1 - NormedSpace.exp (t • L)) *ᵥ g) g)) =
    2 * l2Inner π g h₀ - (2 / t) * l2Inner π ((1 - NormedSpace.exp (t • L)) *ᵥ g) g
  field_simp [ht.ne']

/-- **Ergodic variance convergence theorem**: for any $\pi$-reversible continuous-time Markov
generator $L$ with $\pi > 0$ and $\lambda_2(L, \pi) > 0$,
$$t \cdot \mathrm{Var}_\pi\!\left(\frac{1}{t}\int_0^t h(X_s)\,\mathrm{d}s\right)
\xrightarrow{t \to \infty} \sigma^2(h, L, \pi).$$ -/
theorem tendsto_ctmcTimeAvgVar_eq_genAsympVar {π : X → ℝ} (hπ : IsProbDist π)
    (hπ_pos : ∀ x, 0 < π x) {L : Matrix X X ℝ} (hL : IsReversibleGenerator π L)
    (hgap : 0 < genSpectralGap π L) (h : X → ℝ) :
    Filter.Tendsto (fun t ↦ t * ctmcTimeAvgVar π hπ L hL.isMarkovGenerator h t) Filter.atTop
      (𝓝 (genAsympVar hπ hπ_pos hL hgap h)) := by
  let g := genPoissonSol hπ hπ_pos hL hgap h
  obtain ⟨z_max, -, hz_max⟩ := Finset.exists_max_image Finset.univ (fun z ↦ |g z|)
    Finset.univ_nonempty
  let M : ℝ := |g z_max|
  have hg_bdd : ∀ x : X, |g x| ≤ M := fun x ↦ hz_max x (Finset.mem_univ x)
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hg_bdd z_max)
  have hbound : ∀ t : ℝ, 0 < t →
      |t * ctmcTimeAvgVar π hπ L hL.isMarkovGenerator h t -
          genAsympVar hπ hπ_pos hL hgap h| ≤
        (4 * M ^ 2) / t := fun t ht ↦ by
    rw [ctmcTimeAvgVar_eq_two_mul_l2Inner_sub hπ hπ_pos hL hgap h ht]
    have hstoch := Matrix.isStochasticMatrix_exp_smul hL.isMarkovGenerator ht.le
    have hmulVec_bdd : ∀ x : X, |(NormedSpace.exp (t • L) *ᵥ g) x| ≤ M := fun x ↦ by
      rw [Matrix.mulVec, dotProduct]
      calc |∑ y : X, NormedSpace.exp (t • L) x y * g y|
          ≤ ∑ y : X, |NormedSpace.exp (t • L) x y * g y| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ y : X, NormedSpace.exp (t • L) x y * |g y| :=
            Finset.sum_congr rfl fun y _ ↦ by
              rw [abs_mul, abs_of_nonneg (hstoch.nonneg x y)]
        _ ≤ ∑ y : X, NormedSpace.exp (t • L) x y * M :=
            Finset.sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hg_bdd y) (hstoch.nonneg x y)
        _ = M := by rw [← Finset.sum_mul, hstoch.row_sum x, one_mul]
    have hinner_bdd : |l2Inner π ((1 - NormedSpace.exp (t • L)) *ᵥ g) g| ≤ 2 * M ^ 2 := by
      have hsub : (1 - NormedSpace.exp (t • L)) *ᵥ g = g - NormedSpace.exp (t • L) *ᵥ g := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      rw [hsub, l2Inner_def]
      calc |∑ x : X, π x * ((g x - (NormedSpace.exp (t • L) *ᵥ g) x) * g x)|
          ≤ ∑ x : X, |π x * ((g x - (NormedSpace.exp (t • L) *ᵥ g) x) * g x)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x : X, π x * (2 * M ^ 2) := Finset.sum_le_sum fun x _ ↦ by
              rw [abs_mul, abs_of_nonneg (hπ.nonneg x), abs_mul]
              refine mul_le_mul_of_nonneg_left ?_ (hπ.nonneg x)
              have hdiff : |g x - (NormedSpace.exp (t • L) *ᵥ g) x| ≤ 2 * M :=
                (abs_sub _ _).trans (by linarith [hg_bdd x, hmulVec_bdd x])
              nlinarith [mul_le_mul hdiff (hg_bdd x) (abs_nonneg _) (by positivity)]
        _ = 2 * M ^ 2 := by rw [← Finset.sum_mul, hπ.sum_eq_one, one_mul]
    have hsub_eq : |genAsympVar hπ hπ_pos hL hgap h -
        (2 / t) * l2Inner π ((1 - NormedSpace.exp (t • L)) *ᵥ g) g -
        genAsympVar hπ hπ_pos hL hgap h| =
        (2 / t) * |l2Inner π ((1 - NormedSpace.exp (t • L)) *ᵥ g) g| := by
      rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 / t)]
    rw [hsub_eq]
    calc (2 / t) * |l2Inner π ((1 - NormedSpace.exp (t • L)) *ᵥ g) g|
        ≤ (2 / t) * (2 * M ^ 2) := mul_le_mul_of_nonneg_left hinner_bdd (by positivity)
      _ = (4 * M ^ 2) / t := by ring
  have htend0 : Filter.Tendsto (fun t : ℝ ↦ (4 * M ^ 2) / t) Filter.atTop (𝓝 0) :=
    (tendsto_const_nhds (x := 4 * M ^ 2)).div_atTop Filter.tendsto_id
  rw [Metric.tendsto_atTop] at htend0 ⊢
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := htend0 ε hε
  refine ⟨max T₀ 1, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_right T₀ 1).trans ht)
  have h1 := hbound t ht_pos
  have h2 := hT₀ t ((le_max_left T₀ 1).trans ht)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (by positivity) ht_pos.le)] at h2
  rw [Real.dist_eq]
  exact h1.trans_lt h2

end TimeAvgVariance

end ProbabilityTheoryBlock2

end Papers.arxiv_2303_03650

end

