module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kumar Harsha, Michael Gnewuch, Marcin Wnuk,
   "Infinite-Variate $L^2$-Approximation with Nested Subspace Sampling", arXiv:2301.13177,
   https://arxiv.org/abs/2301.13177, DOI: https://doi.org/10.1007/978-3-031-59762-6_16. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13177.WeightedSolOp

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

/-!
# Admissible Linear Algorithms, Nested Subspace Sampling Cost, and Complexity

This module formalizes Section 2.2 (`sec:ACME`) of Harsha, Gnewuch, and Wnuk (`arXiv:2301.13177`):

- Admissible continuous linear algorithms (`eq:lin_algo_all`, `eq:info_fnl`) using functionals
  supported on finite variable sets $\mathbf{u} \in \mathcal{U}_{\boldsymbol{\gamma}}$;
- Minimal active support `minSupport` and the nested subspace sampling (NSS) cost model
  $\mathrm{cost}(L_{\mathbf{u}}) = \$(\max \mathbf{u})$ with $\max \emptyset = 0$, together with
  comparison to unrestricted subspace sampling $\cost^*(L_{\mathbf{u}}) = \$(|\mathbf{u}|)$;
- Worst-case error $e(\mathcal{A}, \mathcal{S}, H_{\boldsymbol{\gamma}})$, $n$-th minimal error
  $e(n, H_{\boldsymbol{\gamma}})$, $\varepsilon$-complexity
  $\mathrm{comp}(\varepsilon, H_{\boldsymbol{\gamma}})$, strong tractability, tractability
  exponent $p_\infty$, convergence rate $r_\infty$, and the duality $r_\infty = 1 / p_\infty$;
- Univariate minimal errors $e(n, H(k)) = \sqrt{\lambda_{n+1}}$, two-sided bounds on
  $e(n, H(1+k))$, exact rate $r_1 = d_\lambda^{\mathrm{low}} / 2$, and the upper bound
  $r_\infty \le d_\lambda^{\mathrm{low}} / 2$ via coordinate-$1$ reduction.

## Main declarations

- `Papers.«arxiv-2301.13177».CostFn`, `CostAsympPow`, `CostGePow`, `finsetMax`.
- `Papers.«arxiv-2301.13177».minSupport`, `LinAlgo`, `nssCost`, `unrestrictedAlgoCost`.
- `Papers.«arxiv-2301.13177».worstCaseError`, `nthMinError`, `epsComplexity`,
  `convRateInf`, `tractExpInf`, `convRateInf_eq_inv_tractExpInf`.
- `Papers.«arxiv-2301.13177».univKerNthMinError_eq`, `convRateUniv_eq`, `convRateInf_le_univ`.

## Source correspondence

- `HGW_L2_Approx_MCQMC2022_rev1.tex`, Section 2.2 (admissible algorithms, cost models, minimal
  errors, complexity, and univariate reduction).
- Note on Section 2.2.3: on $H(k)$, $e(n, H(k)) = \sqrt{\lambda_{n+1}}$ holds identically for
  all $n \in \mathbb{N}$, whereas on $H(1+k)$ one has $\sqrt{\lambda_{n+1}} \le e(n, H(1+k))
  \le \sqrt{\lambda_n}$ for $n \ge 1$ and hence $r_1(H(1+k)) = d_\lambda^{\mathrm{low}} / 2$.
-/

public noncomputable section

open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace
open Filter MeasureTheory

namespace Papers.arxiv_2301_13177

/-! ### Cost Functions, Maximum Coordinate Index, and Minimal Support -/

section CostAndSupport

/-- Admissible cost function $\$ : \mathbb{N}_0 \to [1, \infty)$ which is non-decreasing. -/
def CostFn (cost : ℕ → ℝ) : Prop :=
  Monotone cost ∧ ∀ k : ℕ, 1 ≤ cost k

theorem costFn_def (cost : ℕ → ℝ) :
    CostFn cost ↔ Monotone cost ∧ ∀ k : ℕ, 1 ≤ cost k := by
  unfold CostFn; rfl

/-- Polynomial cost equivalence $\$(k) \asymp k^s$ for $k \in \mathbb{N}^+$. -/
def CostAsympPow (cost : ℕ → ℝ) (s : ℝ) : Prop :=
  AsympEq (fun k : ℕ+ ↦ cost k) (fun k : ℕ+ ↦ (k : ℝ) ^ s)

/-- Polynomial lower bound $\$(k) \gtrsim k^s$ for $k \in \mathbb{N}^+$. -/
def CostGePow (cost : ℕ → ℝ) (s : ℝ) : Prop :=
  AsympGe (fun k : ℕ+ ↦ cost k) (fun k : ℕ+ ↦ (k : ℝ) ^ s)

theorem CostAsympPow.costGePow {cost : ℕ → ℝ} {s : ℝ} (h : CostAsympPow cost s) :
    CostGePow cost s := ((asympEq_def _ _).mp h).2

/-- Maximum coordinate index $\max \mathbf{u}$ of a finite set $\mathbf{u} \subset \mathbb{N}^+$,
with the convention $\max \emptyset = 0$. -/
def finsetMax (u : Finset ℕ+) : ℕ :=
  u.sup fun j ↦ (j : ℕ)

@[simp]
theorem finsetMax_empty : finsetMax ∅ = 0 := by
  simp [finsetMax]

@[simp]
theorem finsetMax_singleton (j : ℕ+) : finsetMax {j} = (j : ℕ) := by
  simp [finsetMax]

theorem le_finsetMax {u : Finset ℕ+} {j : ℕ+} (hj : j ∈ u) : (j : ℕ) ≤ finsetMax u :=
  Finset.le_sup (f := fun i : ℕ+ ↦ (i : ℕ)) hj

theorem finsetMax_mono {u v : Finset ℕ+} (h : u ⊆ v) : finsetMax u ≤ finsetMax v :=
  Finset.sup_mono h

theorem card_le_finsetMax (u : Finset ℕ+) : u.card ≤ finsetMax u := by
  let f : u → Fin (finsetMax u) := fun j ↦
    ⟨(j.1 : ℕ) - 1, by
      have hj1 : 1 ≤ (j.1 : ℕ) := j.1.pos
      have hle : (j.1 : ℕ) ≤ finsetMax u := le_finsetMax j.2
      omega⟩
  have hinj : Function.Injective f := fun a b hab ↦ by
    have hval : (a.1 : ℕ) - 1 = (b.1 : ℕ) - 1 := congrArg Fin.val hab
    have ha1 : 1 ≤ (a.1 : ℕ) := a.1.pos
    have hb1 : 1 ≤ (b.1 : ℕ) := b.1.pos
    have heq : (a.1 : ℕ) = (b.1 : ℕ) := by omega
    exact Subtype.ext (Subtype.coe_injective heq)
  simpa using Fintype.card_le_of_injective f hinj

theorem finsetMax_lt_iff {u : Finset ℕ+} {k : ℕ} (hk : 0 < k) :
    finsetMax u < k ↔ ∀ j ∈ u, (j : ℕ) < k := by
  constructor
  · intro h j hj
    exact lt_of_le_of_lt (le_finsetMax hj) h
  · intro h
    unfold finsetMax
    exact (Finset.sup_lt_iff hk).mpr fun j hj ↦ h j hj

variable {D : Type*} {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [CompleteSpace H₁] [RKHS ℝ H₁ D ℝ]

/-- Unique minimal active coordinate set $\mathbf{u}^* \subseteq \mathbf{u}$ supporting a
representer $\eta \in \bigoplus_{\mathbf{v} \subseteq \mathbf{u}} H_{\mathbf{v}}$. -/
def minSupport (w : ProductWeights) (u : Finset ℕ+) (η : WeightedRKHS H₁ w) : Finset ℕ+ := by
  classical
  exact u.filter fun i : ℕ+ ↦ ∃ v : ActiveSubsets w, i ∈ v.1 ∧ compProj v η ≠ 0

@[simp]
theorem mem_minSupport_iff {w : ProductWeights} {u : Finset ℕ+} {η : WeightedRKHS H₁ w}
    {i : ℕ+} :
    i ∈ minSupport w u η ↔
      i ∈ u ∧ ∃ v : ActiveSubsets w, i ∈ v.1 ∧ compProj v η ≠ 0 := by
  classical
  simp [minSupport]

theorem minSupport_subset (w : ProductWeights) (u : Finset ℕ+) (η : WeightedRKHS H₁ w) :
    minSupport w u η ⊆ u := by
  intro i hi
  exact (mem_minSupport_iff.mp hi).1

theorem compProj_eq_zero_of_not_subset_minSupport {w : ProductWeights} {u : Finset ℕ+}
    {η : WeightedRKHS H₁ w} (hsup : ∀ v : ActiveSubsets w, compProj v η ≠ 0 → v.1 ⊆ u)
    {v : ActiveSubsets w} (hv : ¬ v.1 ⊆ minSupport w u η) :
    compProj v η = 0 := by
  by_contra hne
  apply hv
  intro i hi
  exact mem_minSupport_iff.mpr ⟨hsup v hne hi, v, hi, hne⟩

theorem minSupport_minimal {w : ProductWeights} {u w' : Finset ℕ+} {η : WeightedRKHS H₁ w}
    (hw' : ∀ v : ActiveSubsets w, compProj v η ≠ 0 → v.1 ⊆ w') :
    minSupport w u η ⊆ w' := by
  intro i hi
  rcases (mem_minSupport_iff.mp hi).2 with ⟨v, hiv, hvne⟩
  exact hw' v hvne hiv

theorem minSupport_eq_self {w : ProductWeights} {u : Finset ℕ+} {η : WeightedRKHS H₁ w}
    (h : ∀ i ∈ u, ∃ v : ActiveSubsets w, i ∈ v.1 ∧ compProj v η ≠ 0) :
    minSupport w u η = u := by
  apply Finset.Subset.antisymm (minSupport_subset w u η)
  intro i hi
  exact mem_minSupport_iff.mpr ⟨hi, h i hi⟩

theorem minSupport_smul_compIncl_prodEtaBasis [MeasurableSpace D] {ρ : Measure D}
    (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights} (hx₀ : Nonempty (DomainX H₁ w))
    (u : ActiveSubsets w) (j : u.1 → ℕ+) {c : ℝ} (hc : c ≠ 0) :
    minSupport w u.1 (c • compIncl hk hx₀ u (prodEtaBasis hk u.1 j)) = u.1 := by
  refine minSupport_eq_self fun i hi ↦ ⟨u, hi, ?_⟩
  rw [map_smul, compProj_compIncl_self]
  intro h0
  have hnorm : ‖c • prodEtaBasis hk u.1 j‖ = |c| := by
    rw [norm_smul, Real.norm_eq_abs, (prodEtaBasis hk u.1).orthonormal.1 j, mul_one]
  rw [h0, norm_zero] at hnorm
  exact hc (abs_eq_zero.mp hnorm.symm)

end CostAndSupport

/-! ### Admissible Linear Algorithms, Minimal Errors, and Complexity -/

section AlgorithmsAndComplexity

/-- An admissible linear algorithm (`eq:lin_algo_all`, `eq:info_fnl`)
$\mathcal{A}(f) = \sum_{j=1}^n \langle f, \eta_{\mathbf{u}_j} \rangle_{H_{\boldsymbol{\gamma}}} g_j$
with $\eta_{\mathbf{u}_j} \in \bigoplus_{\mathbf{v} \subseteq \mathbf{u}_j} H_{\mathbf{v}}$. -/
structure LinAlgo (D : Type*) [MeasurableSpace D] (ρ : Measure D)
    (H₁ : Type*) [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [RKHS ℝ H₁ D ℝ] (w : ProductWeights) where
  /-- Number of continuous linear functionals evaluated by the algorithm. -/
  n : ℕ
  /-- Active coordinate sets supporting each functional. -/
  u : Fin n → ActiveSubsets w
  /-- Riesz representers $\eta_{\mathbf{u}_j} \in H_{\boldsymbol{\gamma}}$. -/
  η : Fin n → WeightedRKHS H₁ w
  /-- Recovery elements $g_j \in L^2(D^{\mathbb{N}^+}, \rho^{\mathbb{N}})$. -/
  g : Fin n → Lp ℝ 2 (infMeasure ρ)
  /-- Support condition $\eta_{\mathbf{u}_j} \in \bigoplus_{\mathbf{v} \subseteq \mathbf{u}_j}
  H_{\mathbf{v}}$. -/
  support_mem : ∀ j : Fin n, ∀ v : ActiveSubsets w, compProj v (η j) ≠ 0 → v.1 ⊆ (u j).1

/-- Zero linear algorithm ($n = 0$). -/
def zeroLinAlgo (D : Type*) [MeasurableSpace D] (ρ : Measure D)
    (H₁ : Type*) [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [RKHS ℝ H₁ D ℝ] (w : ProductWeights) : LinAlgo D ρ H₁ w where
  n := 0
  u := Fin.elim0
  η := Fin.elim0
  g := Fin.elim0
  support_mem j := j.elim0

variable {D : Type*} [MeasurableSpace D] {ρ : Measure D}
  {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [CompleteSpace H₁] [RKHS ℝ H₁ D ℝ]

/-- Continuous linear map $H_{\boldsymbol{\gamma}} \to L^2(D^{\mathbb{N}^+}, \rho^{\mathbb{N}})$
realized by a `LinAlgo`. -/
def LinAlgo.eval {w : ProductWeights} (A : LinAlgo D ρ H₁ w) :
    WeightedRKHS H₁ w →L[ℝ] Lp ℝ 2 (infMeasure ρ) :=
  ∑ j : Fin A.n, (innerSL ℝ (A.η j)).smulRight (A.g j)

@[simp]
theorem LinAlgo.eval_apply {w : ProductWeights} (A : LinAlgo D ρ H₁ w) (f : WeightedRKHS H₁ w) :
    A.eval f = ∑ j : Fin A.n, ⟪A.η j, f⟫ • A.g j := by
  simp [LinAlgo.eval]

theorem LinAlgo.eval_apply_comm {w : ProductWeights} (A : LinAlgo D ρ H₁ w)
    (f : WeightedRKHS H₁ w) :
    A.eval f = ∑ j : Fin A.n, ⟪f, A.η j⟫ • A.g j := by
  rw [LinAlgo.eval_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_comm]

/-- Nested subspace sampling (NSS) cost $\mathrm{cost}(\mathcal{A}) =
\sum_{j=1}^n \$(\max \mathbf{u}_j^\ast)$ using the minimal support of each functional. -/
def nssCost {w : ProductWeights} (cost : ℕ → ℝ) (A : LinAlgo D ρ H₁ w) : ℝ :=
  ∑ j : Fin A.n, cost (finsetMax (minSupport w (A.u j).1 (A.η j)))

/-- Unrestricted subspace sampling cost $\mathrm{cost}^\ast(\mathcal{A}) =
\sum_{j=1}^n \$(|\mathbf{u}_j^\ast|)$. -/
def unrestrictedAlgoCost {w : ProductWeights} (cost : ℕ → ℝ) (A : LinAlgo D ρ H₁ w) : ℝ :=
  ∑ j : Fin A.n, cost (minSupport w (A.u j).1 (A.η j)).card

theorem nssCost_nonneg {w : ProductWeights} {cost : ℕ → ℝ} (hcost : CostFn cost)
    (A : LinAlgo D ρ H₁ w) : 0 ≤ nssCost cost A :=
  Finset.sum_nonneg fun _ _ ↦ zero_le_one.trans (hcost.2 _)

theorem unrestrictedAlgoCost_le_nssCost {w : ProductWeights} {cost : ℕ → ℝ} (hcost : CostFn cost)
    (A : LinAlgo D ρ H₁ w) : unrestrictedAlgoCost cost A ≤ nssCost cost A :=
  Finset.sum_le_sum fun _j _ ↦ hcost.1 (card_le_finsetMax _)

theorem n_le_nssCost {w : ProductWeights} {cost : ℕ → ℝ} (hcost : CostFn cost)
    (A : LinAlgo D ρ H₁ w) : (A.n : ℝ) ≤ nssCost cost A := by
  calc
    (A.n : ℝ) = ∑ _j : Fin A.n, (1 : ℝ) := by simp
    _ ≤ nssCost cost A := Finset.sum_le_sum fun _j _ ↦ hcost.2 _

@[simp]
theorem zeroLinAlgo_eval {w : ProductWeights} :
    (zeroLinAlgo D ρ H₁ w).eval = 0 := by
  ext f; simp [zeroLinAlgo]

@[simp]
theorem nssCost_zeroLinAlgo {w : ProductWeights} (cost : ℕ → ℝ) :
    nssCost cost (zeroLinAlgo D ρ H₁ w) = 0 := by
  simp only [nssCost, zeroLinAlgo]
  exact Fin.sum_univ_zero _

/-- Worst-case error $e(\mathcal{A}, \mathcal{S}) = \sup_{\|f\| \le 1} \|\mathcal{S}(f) -
\mathcal{A}(f)\|$ of a continuous linear algorithm, equal to the operator norm $\|S - A\|$. -/
def worstCaseError {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (S A : E →L[ℝ] F) : ℝ :=
  ‖S - A‖

theorem worstCaseError_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (S A : E →L[ℝ] F) :
    worstCaseError S A = ‖S - A‖ := by
  unfold worstCaseError; rfl

theorem worstCaseError_nonneg {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (S A : E →L[ℝ] F) :
    0 ≤ worstCaseError S A :=
  norm_nonneg _

theorem norm_sub_le_worstCaseError {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (S A : E →L[ℝ] F) (f : E) :
    ‖S f - A f‖ ≤ worstCaseError S A * ‖f‖ :=
  (S - A).le_opNorm f

theorem worstCaseError_le_of_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (S A : E →L[ℝ] F) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ f : E, ‖S f - A f‖ ≤ C * ‖f‖) : worstCaseError S A ≤ C :=
  ContinuousLinearMap.opNorm_le_bound (S - A) hC hb

theorem worstCaseError_eq_sSup {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (S A : E →L[ℝ] F) :
    worstCaseError S A = sSup { r : ℝ | ∃ f : E, ‖f‖ ≤ 1 ∧ r = ‖S f - A f‖ } := by
  have hne : { r : ℝ | ∃ f : E, ‖f‖ ≤ 1 ∧ r = ‖S f - A f‖ }.Nonempty :=
    ⟨0, 0, by simp, by simp⟩
  have hbdd : BddAbove { r : ℝ | ∃ f : E, ‖f‖ ≤ 1 ∧ r = ‖S f - A f‖ } := by
    refine ⟨worstCaseError S A, ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    calc
      ‖S f - A f‖ ≤ worstCaseError S A * ‖f‖ := norm_sub_le_worstCaseError S A f
      _ ≤ worstCaseError S A * 1 := mul_le_mul_of_nonneg_left hf (worstCaseError_nonneg S A)
      _ = worstCaseError S A := mul_one _
  refine le_antisymm ?_ (csSup_le hne ?_)
  · refine worstCaseError_le_of_bound S A (le_csSup hbdd ⟨0, by simp, by simp⟩) fun f ↦ ?_
    by_cases hf : f = 0
    · subst hf; simp
    · have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
      have hunit : ‖‖f‖⁻¹ • f‖ ≤ 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hf_pos.ne']
      have hle : ‖S (‖f‖⁻¹ • f) - A (‖f‖⁻¹ • f)‖ ≤
          sSup { r : ℝ | ∃ f : E, ‖f‖ ≤ 1 ∧ r = ‖S f - A f‖ } :=
        le_csSup hbdd ⟨‖f‖⁻¹ • f, hunit, rfl⟩
      rw [map_smul, map_smul, ← smul_sub, norm_smul, norm_inv, norm_norm] at hle
      exact ((inv_mul_le_iff₀ hf_pos).mp hle).trans_eq (mul_comm _ _)
  · rintro _ ⟨f, hf, rfl⟩
    exact (norm_sub_le_worstCaseError S A f).trans
      ((mul_le_mul_of_nonneg_left hf (worstCaseError_nonneg S A)).trans_eq (mul_one _))

/-- The $n$-th minimal worst-case error $e(n, H_{\boldsymbol{\gamma}})$ in the NSS cost model. -/
def nthMinError {w : ProductWeights} (S : WeightedRKHS H₁ w →L[ℝ] Lp ℝ 2 (infMeasure ρ))
    (cost : ℕ → ℝ) (n : ℕ) : ℝ :=
  sInf { e : ℝ | ∃ A : LinAlgo D ρ H₁ w, nssCost cost A ≤ (n : ℝ) ∧ e = worstCaseError S A.eval }

private lemma bddBelow_nthMinError_set {w : ProductWeights}
    (S : WeightedRKHS H₁ w →L[ℝ] Lp ℝ 2 (infMeasure ρ)) (cost : ℕ → ℝ) (n : ℕ) :
    BddBelow { e : ℝ | ∃ A : LinAlgo D ρ H₁ w,
      nssCost cost A ≤ (n : ℝ) ∧ e = worstCaseError S A.eval } := by
  refine ⟨0, ?_⟩
  rintro _ ⟨A, _, rfl⟩
  exact worstCaseError_nonneg S A.eval

private lemma nonempty_nthMinError_set {w : ProductWeights}
    (S : WeightedRKHS H₁ w →L[ℝ] Lp ℝ 2 (infMeasure ρ)) (cost : ℕ → ℝ) (n : ℕ) :
    { e : ℝ | ∃ A : LinAlgo D ρ H₁ w,
      nssCost cost A ≤ (n : ℝ) ∧ e = worstCaseError S A.eval }.Nonempty :=
  ⟨‖S‖, zeroLinAlgo D ρ H₁ w, by simp, by simp [worstCaseError]⟩

theorem nthMinError_nonneg {w : ProductWeights}
    (S : WeightedRKHS H₁ w →L[ℝ] Lp ℝ 2 (infMeasure ρ)) (cost : ℕ → ℝ) (n : ℕ) :
    0 ≤ nthMinError S cost n := by
  refine le_csInf (nonempty_nthMinError_set S cost n) ?_
  rintro _ ⟨A, _, rfl⟩
  exact worstCaseError_nonneg S A.eval

theorem nthMinError_le_of_cost_le {w : ProductWeights}
    (S : WeightedRKHS H₁ w →L[ℝ] Lp ℝ 2 (infMeasure ρ)) (cost : ℕ → ℝ) {n : ℕ}
    (A : LinAlgo D ρ H₁ w) (hcost : nssCost cost A ≤ (n : ℝ)) :
    nthMinError S cost n ≤ worstCaseError S A.eval :=
  csInf_le (bddBelow_nthMinError_set S cost n) ⟨A, hcost, rfl⟩

theorem nthMinError_antitone {w : ProductWeights}
    (S : WeightedRKHS H₁ w →L[ℝ] Lp ℝ 2 (infMeasure ρ)) (cost : ℕ → ℝ) :
    Antitone (nthMinError S cost) := by
  intro m n hmn
  refine csInf_le_csInf (bddBelow_nthMinError_set S cost n) (nonempty_nthMinError_set S cost m) ?_
  rintro e ⟨A, hcost, rfl⟩
  exact ⟨A, hcost.trans (Nat.cast_le.mpr hmn), rfl⟩

/-- Worst-case $\varepsilon$-complexity $\mathrm{comp}(\varepsilon, H_{\boldsymbol{\gamma}})$
in the NSS cost model. -/
def epsComplexity {w : ProductWeights} (S : WeightedRKHS H₁ w →L[ℝ] Lp ℝ 2 (infMeasure ρ))
    (cost : ℕ → ℝ) (ε : ℝ) : ℝ :=
  sInf { c : ℝ | ∃ A : LinAlgo D ρ H₁ w, worstCaseError S A.eval ≤ ε ∧ c = nssCost cost A }

theorem epsComplexity_nonneg {w : ProductWeights}
    (S : WeightedRKHS H₁ w →L[ℝ] Lp ℝ 2 (infMeasure ρ)) {cost : ℕ → ℝ} (hcost : CostFn cost)
    (ε : ℝ) : 0 ≤ epsComplexity S cost ε := by
  unfold epsComplexity
  by_cases hne : { c : ℝ | ∃ A : LinAlgo D ρ H₁ w,
      worstCaseError S A.eval ≤ ε ∧ c = nssCost cost A }.Nonempty
  · refine le_csInf hne ?_
    rintro _ ⟨A, _, rfl⟩
    exact nssCost_nonneg hcost A
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

theorem epsComplexity_le_of_error_le {w : ProductWeights}
    (S : WeightedRKHS H₁ w →L[ℝ] Lp ℝ 2 (infMeasure ρ)) {cost : ℕ → ℝ} (hcost : CostFn cost)
    {ε : ℝ} (A : LinAlgo D ρ H₁ w) (herr : worstCaseError S A.eval ≤ ε) :
    epsComplexity S cost ε ≤ nssCost cost A := by
  refine csInf_le ⟨0, ?_⟩ ⟨A, herr, rfl⟩
  rintro _ ⟨B, _, rfl⟩
  exact nssCost_nonneg hcost B

theorem epsComplexity_antitone_on {w : ProductWeights}
    (S : WeightedRKHS H₁ w →L[ℝ] Lp ℝ 2 (infMeasure ρ)) {cost : ℕ → ℝ} (hcost : CostFn cost)
    {ε₁ ε₂ : ℝ} (h12 : ε₁ ≤ ε₂)
    (hne₁ : { c : ℝ | ∃ A : LinAlgo D ρ H₁ w,
      worstCaseError S A.eval ≤ ε₁ ∧ c = nssCost cost A }.Nonempty) :
    epsComplexity S cost ε₂ ≤ epsComplexity S cost ε₁ := by
  refine csInf_le_csInf ⟨0, ?_⟩ hne₁ ?_
  · rintro _ ⟨B, _, rfl⟩
    exact nssCost_nonneg hcost B
  · rintro c ⟨A, herr, rfl⟩
    exact ⟨A, herr.trans h12, rfl⟩

/-- Polynomial convergence rate $r_\infty = \mathrm{decay}(\{e(n, H_{\boldsymbol{\gamma}})\})$. -/
def convRateInf {w : ProductWeights} (S : WeightedRKHS H₁ w →L[ℝ] Lp ℝ 2 (infMeasure ρ))
    (cost : ℕ → ℝ) : ℝ≥0∞ :=
  lowerDecayRate (fun n : ℕ+ ↦ nthMinError S cost n)

/-- Exponent of tractability $p_\infty$ (`def:exp_tract`). -/
def tractExpInf {w : ProductWeights} (S : WeightedRKHS H₁ w →L[ℝ] Lp ℝ 2 (infMeasure ρ))
    (cost : ℕ → ℝ) : ℝ≥0∞ :=
  sInf { a : ℝ≥0∞ | ∃ α C : ℝ, 0 ≤ α ∧ 0 < C ∧ a = ENNReal.ofReal α ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 → epsComplexity S cost ε ≤ C * ε ^ (-α) }

/-- Strong tractability of the $L^2$-approximation problem in the NSS cost model. -/
def IsStronglyTractable {w : ProductWeights}
    (S : WeightedRKHS H₁ w →L[ℝ] Lp ℝ 2 (infMeasure ρ)) (cost : ℕ → ℝ) : Prop :=
  ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∀ n : ℕ+, nthMinError S cost n ≤ C * (n : ℝ) ^ (-α)

private lemma epsComplexity_le_pow_of_nthMinError_le {w : ProductWeights}
    (S : WeightedRKHS H₁ w →L[ℝ] Lp ℝ 2 (infMeasure ρ)) {cost : ℕ → ℝ} (hcost : CostFn cost)
    {C α : ℝ} (hC : 0 < C) (hα : 0 < α)
    (hle : ∀ n : ℕ+, nthMinError S cost n ≤ C * (n : ℝ) ^ (-α)) :
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      epsComplexity S cost ε ≤ ((2 * C) ^ (1 / α) + 2) * ε ^ (-(1 / α)) := by
  intro ε hε _
  let M : ℕ := Nat.ceil ((2 * C / ε) ^ (1 / α)) + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  let n : ℕ+ := ⟨M, hM_pos⟩
  have hn_ge : (2 * C / ε) ^ (1 / α) ≤ (n : ℝ) := by
    have h1 : (2 * C / ε) ^ (1 / α) ≤ (Nat.ceil ((2 * C / ε) ^ (1 / α)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil ((2 * C / ε) ^ (1 / α)) : ℝ) ≤ (n : ℝ) := by
      change (Nat.ceil _ : ℝ) ≤ (Nat.ceil _ + 1 : ℕ); exact_mod_cast Nat.le_succ _
    exact h1.trans h2
  have hn_rpow : (n : ℝ) ^ (-α) ≤ ε / (2 * C) := by
    have hbase : 0 < (2 * C / ε) ^ (1 / α) := Real.rpow_pos_of_pos (by positivity) _
    have hle_neg := Real.rpow_le_rpow_of_nonpos hbase hn_ge (neg_nonpos.mpr hα.le)
    have hexp : (1 / α) * (-α) = -1 := by field_simp
    rw [← Real.rpow_mul (by positivity), hexp, Real.rpow_neg_one, inv_div] at hle_neg
    exact hle_neg
  have herr_lt : nthMinError S cost n < ε := by
    calc
      nthMinError S cost n ≤ C * (n : ℝ) ^ (-α) := hle n
      _ ≤ C * (ε / (2 * C)) := mul_le_mul_of_nonneg_left hn_rpow hC.le
      _ = ε / 2 := by field_simp
      _ < ε := half_lt_self hε
  have hex_A : ∃ A : LinAlgo D ρ H₁ w, nssCost cost A ≤ (n : ℝ) ∧ worstCaseError S A.eval < ε := by
    by_contra! hnot
    have hge : ε ≤ nthMinError S cost n := by
      refine le_csInf (nonempty_nthMinError_set S cost n) ?_
      rintro _ ⟨A, hc, rfl⟩
      exact hnot A hc
    linarith
  rcases hex_A with ⟨A, hA_cost, hA_err⟩
  have hcomp_le : epsComplexity S cost ε ≤ (n : ℝ) :=
    (epsComplexity_le_of_error_le S hcost A hA_err.le).trans hA_cost
  have hn_le : (n : ℝ) ≤ ((2 * C) ^ (1 / α) + 2) * ε ^ (-(1 / α)) := by
    have hceil : (Nat.ceil ((2 * C / ε) ^ (1 / α)) : ℝ) < (2 * C / ε) ^ (1 / α) + 1 :=
      Nat.ceil_lt_add_one (Real.rpow_nonneg (by positivity) _)
    have hn_lt : (n : ℝ) < (2 * C / ε) ^ (1 / α) + 2 := by
      have hn_eq : (n : ℝ) = (Nat.ceil ((2 * C / ε) ^ (1 / α)) : ℝ) + 1 := by
        simp [n, M]
      linarith
    have hdiv : (2 * C / ε) ^ (1 / α) = (2 * C) ^ (1 / α) * ε ^ (-(1 / α)) := by
      rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_neg_one, ← Real.rpow_mul hε.le, neg_one_mul]
    have hone_le : 1 ≤ ε ^ (-(1 / α)) := by
      rw [Real.rpow_neg hε.le]
      have hlt1 : ε ^ (1 / α) ≤ 1 := Real.rpow_le_one hε.le (by linarith) (by positivity)
      exact (one_le_inv₀ (Real.rpow_pos_of_pos hε _)).mpr hlt1
    rw [hdiv] at hn_lt
    nlinarith
  exact hcomp_le.trans hn_le

private lemma nthMinError_le_pow_of_epsComplexity_le {w : ProductWeights}
    (S : WeightedRKHS H₁ w →L[ℝ] Lp ℝ 2 (infMeasure ρ)) {cost : ℕ → ℝ}
    (hex : ∀ ε : ℝ, 0 < ε → ∃ A : LinAlgo D ρ H₁ w, worstCaseError S A.eval ≤ ε)
    {C α : ℝ} (hC : 0 < C) (hα : 0 < α)
    (hcomp : ∀ ε : ℝ, 0 < ε → ε < 1 → epsComplexity S cost ε ≤ C * ε ^ (-α)) :
    ∀ n : ℕ+, nthMinError S cost n ≤
      max (‖S‖ * (2 * C + 1) ^ (1 / α)) ((2 * C) ^ (1 / α)) * (n : ℝ) ^ (-(1 / α)) := by
  intro n
  by_cases hn_small : (n : ℝ) ≤ 2 * C
  · have h1 : (n : ℝ) ≤ (2 * C + 1) := by linarith
    have hpow : 1 ≤ (2 * C + 1) ^ (1 / α) * (n : ℝ) ^ (-(1 / α)) := by
      rw [Real.rpow_neg (Nat.cast_nonneg _)]
      have hle1 : (n : ℝ) ^ (1 / α) ≤ (2 * C + 1) ^ (1 / α) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (by positivity)
      have hpos_n : 0 < (n : ℝ) ^ (1 / α) := Real.rpow_pos_of_pos (by exact_mod_cast n.pos) _
      calc
        (1 : ℝ) = (n : ℝ) ^ (1 / α) * ((n : ℝ) ^ (1 / α))⁻¹ := (mul_inv_cancel₀ hpos_n.ne').symm
        _ ≤ (2 * C + 1) ^ (1 / α) * ((n : ℝ) ^ (1 / α))⁻¹ :=
            mul_le_mul_of_nonneg_right hle1 (inv_nonneg.mpr hpos_n.le)
    have herr0 : nthMinError S cost n ≤ ‖S‖ := by
      simpa [worstCaseError] using nthMinError_le_of_cost_le S cost (zeroLinAlgo D ρ H₁ w) (by simp)
    calc
      nthMinError S cost n ≤ ‖S‖ * 1 := by linarith
      _ ≤ ‖S‖ * ((2 * C + 1) ^ (1 / α) * (n : ℝ) ^ (-(1 / α))) :=
          mul_le_mul_of_nonneg_left hpow (norm_nonneg S)
      _ = (‖S‖ * (2 * C + 1) ^ (1 / α)) * (n : ℝ) ^ (-(1 / α)) := by ring
      _ ≤ max (‖S‖ * (2 * C + 1) ^ (1 / α)) ((2 * C) ^ (1 / α)) * (n : ℝ) ^ (-(1 / α)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · push Not at hn_small
    let ε : ℝ := ((n : ℝ) / (2 * C)) ^ (-1 / α)
    have hbase_gt : 1 < (n : ℝ) / (2 * C) := (one_lt_div (by positivity)).mpr hn_small
    have hε_pos : 0 < ε := Real.rpow_pos_of_pos (by positivity) _
    have hε_lt : ε < 1 := by
      dsimp only [ε]
      rw [neg_div, Real.rpow_neg (by positivity)]
      have hpow_gt : 1 < ((n : ℝ) / (2 * C)) ^ (1 / α) :=
        Real.one_lt_rpow hbase_gt (by positivity)
      exact inv_lt_one_of_one_lt₀ hpow_gt
    have hcomp_le : epsComplexity S cost ε < (n : ℝ) := by
      have hle := hcomp ε hε_pos hε_lt
      have hpow_eq : ε ^ (-α) = (n : ℝ) / (2 * C) := by
        dsimp only [ε]
        rw [← Real.rpow_mul (by positivity), neg_div, neg_mul_neg, one_div_mul_cancel hα.ne',
          Real.rpow_one]
      rw [hpow_eq] at hle
      have hhalf : C * ((n : ℝ) / (2 * C)) = (n : ℝ) / 2 := by field_simp
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos
      linarith
    rcases hex ε hε_pos with ⟨A₀, hA₀⟩
    have hne_c : { c : ℝ | ∃ A : LinAlgo D ρ H₁ w,
        worstCaseError S A.eval ≤ ε ∧ c = nssCost cost A }.Nonempty := ⟨_, A₀, hA₀, rfl⟩
    have hex_A : ∃ A : LinAlgo D ρ H₁ w,
        worstCaseError S A.eval ≤ ε ∧ nssCost cost A < (n : ℝ) := by
      by_contra! hnot
      have hle : (n : ℝ) ≤ epsComplexity S cost ε := by
        refine le_csInf hne_c ?_
        rintro _ ⟨A, hA_err, rfl⟩
        exact hnot A hA_err
      linarith
    rcases hex_A with ⟨A, hA_err, hA_cost⟩
    have herr_le : nthMinError S cost n ≤ ε :=
      (nthMinError_le_of_cost_le S cost A hA_cost.le).trans hA_err
    have hε_eq : ε = (2 * C) ^ (1 / α) * (n : ℝ) ^ (-(1 / α)) := by
      dsimp only [ε]
      have hexp : (-1 : ℝ) * (-1 / α) = 1 / α := by ring
      have hexp2 : (-1 / α : ℝ) = -(1 / α) := by ring
      rw [div_eq_mul_inv, Real.mul_rpow (Nat.cast_nonneg _) (by positivity),
        ← Real.rpow_neg_one, ← Real.rpow_mul (by positivity), hexp, hexp2, mul_comm]
    rw [hε_eq] at herr_le
    exact herr_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))

theorem isStronglyTractable_iff_epsComplexity {w : ProductWeights}
    (S : WeightedRKHS H₁ w →L[ℝ] Lp ℝ 2 (infMeasure ρ)) {cost : ℕ → ℝ} (hcost : CostFn cost)
    (hex : ∀ ε : ℝ, 0 < ε → ∃ A : LinAlgo D ρ H₁ w, worstCaseError S A.eval ≤ ε) :
    IsStronglyTractable S cost ↔
      ∃ C α : ℝ, 0 < C ∧ 0 < α ∧
        ∀ ε : ℝ, 0 < ε → ε < 1 → epsComplexity S cost ε ≤ C * ε ^ (-α) := by
  constructor
  · rintro ⟨C, α, hC, hα, hle⟩
    exact ⟨(2 * C) ^ (1 / α) + 2, 1 / α, by positivity, by positivity,
      epsComplexity_le_pow_of_nthMinError_le S hcost hC hα hle⟩
  · rintro ⟨C, α, hC, hα, hcomp⟩
    exact ⟨max (‖S‖ * (2 * C + 1) ^ (1 / α)) ((2 * C) ^ (1 / α)), 1 / α,
      by positivity, by positivity, nthMinError_le_pow_of_epsComplexity_le S hex hC hα hcomp⟩

theorem convRateInf_eq_inv_tractExpInf {w : ProductWeights}
    (S : WeightedRKHS H₁ w →L[ℝ] Lp ℝ 2 (infMeasure ρ)) {cost : ℕ → ℝ} (hcost : CostFn cost)
    (hpos : ∀ n : ℕ+, 0 < nthMinError S cost n)
    (hex : ∀ ε : ℝ, 0 < ε → ∃ A : LinAlgo D ρ H₁ w, worstCaseError S A.eval ≤ ε) :
    convRateInf S cost = (tractExpInf S cost)⁻¹ := by
  have htend_e : Tendsto (fun n : ℕ+ ↦ nthMinError S cost n) atTop (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    rcases hex (ε / 2) (half_pos hε) with ⟨A, hA⟩
    let N : ℕ+ := ⟨Nat.ceil (nssCost cost A) + 1, Nat.succ_pos _⟩
    refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hle_cost : nssCost cost A ≤ (n : ℝ) := by
      have h1 : nssCost cost A ≤ (Nat.ceil (nssCost cost A) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (nssCost cost A) : ℝ) ≤ (N : ℝ) := by
        change (Nat.ceil _ : ℝ) ≤ (Nat.ceil _ + 1 : ℕ); exact_mod_cast Nat.le_succ _
      have h3 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact h1.trans (h2.trans h3)
    have hle : nthMinError S cost n ≤ ε / 2 :=
      (nthMinError_le_of_cost_le S cost A hle_cost).trans hA
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (nthMinError_nonneg S cost n)]
    linarith
  have hmono : IsMonotonePosNullSeq (fun n : ℕ+ ↦ nthMinError S cost n) :=
    (isMonotonePosNullSeq_def _).mpr
      ⟨(isPosNullSeq_def _).mpr ⟨hpos, htend_e⟩, fun _ _ hmn ↦ nthMinError_antitone S cost hmn⟩
  have htract_eq : tractExpInf S cost = (convRateInf S cost)⁻¹ := by
    apply le_antisymm
    · have hle_of_lt : ∀ s : ℝ, 0 < s → ENNReal.ofReal s < convRateInf S cost →
          tractExpInf S cost ≤ ENNReal.ofReal (1 / s) := by
        intro s hs hlt
        obtain ⟨C, hC, hle⟩ := (asympLe_def _ _).mp (asympLe_of_lt_lowerDecayRate hmono hlt)
        exact sInf_le ⟨1 / s, (2 * C) ^ (1 / s) + 2, by positivity, by positivity, rfl,
          epsComplexity_le_pow_of_nthMinError_le S hcost hC hs hle⟩
      by_cases h0 : convRateInf S cost = 0
      · rw [h0, ENNReal.inv_zero]
        exact le_top
      · by_cases htop : convRateInf S cost = ⊤
        · rw [htop, ENNReal.inv_top, le_zero_iff]
          by_contra hne
          obtain ⟨a, ha0, ha_lt⟩ := exists_between (pos_iff_ne_zero.mpr hne)
          let b : ℝ≥0∞ := min 1 a
          have hb0 : 0 < b := lt_min zero_lt_one ha0
          have hb_ne_top : b ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)
          let r : ℝ := b.toReal
          have hr0 : 0 < r := ENNReal.toReal_pos hb0.ne' hb_ne_top
          have hr_eq : ENNReal.ofReal r = b := ENNReal.ofReal_toReal hb_ne_top
          have hle_b := hle_of_lt (1 / r) (by positivity) (htop ▸ ENNReal.ofReal_lt_top)
          rw [one_div_one_div, hr_eq] at hle_b
          exact (lt_of_le_of_lt (min_le_right 1 a) ha_lt).not_ge hle_b
        · let d : ℝ := (convRateInf S cost).toReal
          have hd0 : 0 < d := ENNReal.toReal_pos h0 htop
          have hd_eq : ENNReal.ofReal d = convRateInf S cost := ENNReal.ofReal_toReal htop
          have hinv_eq : (convRateInf S cost)⁻¹ = ENNReal.ofReal (1 / d) := by
            rw [← hd_eq, one_div, ENNReal.ofReal_inv_of_pos hd0]
          refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
          by_cases hb_top : b = ⊤
          · subst hb_top; exact le_top
          · have hb_pos : 0 < b := lt_of_le_of_lt zero_le hb
            have hlt_real : 1 / d < b.toReal := by
              rw [hinv_eq, ← ENNReal.ofReal_toReal hb_top] at hb
              exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hb_pos.ne' hb_top)).mp hb
            let u : ℝ := (1 / d + b.toReal) / 2
            have hu_gt : 1 / d < u := by dsimp only [u]; linarith
            have hu_lt : u < b.toReal := by dsimp only [u]; linarith
            have hu_pos : 0 < u := lt_trans (by positivity) hu_gt
            let s : ℝ := 1 / u
            have hs_pos : 0 < s := by positivity
            have hs_lt_d : s < d := (one_div_lt hd0 hu_pos).mp hu_gt
            have hs_lt : ENNReal.ofReal s < convRateInf S cost := by
              rw [← hd_eq]
              exact (ENNReal.ofReal_lt_ofReal_iff hd0).mpr hs_lt_d
            have hle_u := hle_of_lt s hs_pos hs_lt
            rw [one_div_one_div] at hle_u
            exact hle_u.trans ((ENNReal.ofReal_le_ofReal hu_lt.le).trans_eq
              (ENNReal.ofReal_toReal hb_top))
    · refine le_sInf ?_
      rintro a ⟨α, C, hα_nn, hC, rfl, hcomp⟩
      have hα_pos : 0 < α := by
        by_contra hle0
        have hα0 : α = 0 := le_antisymm (not_lt.mp hle0) hα_nn
        let N : ℕ+ := ⟨Nat.ceil C + 1, Nat.succ_pos _⟩
        let ε : ℝ := min (1 / 2) (nthMinError S cost N / 2)
        have hε_pos : 0 < ε := lt_min (by norm_num) (half_pos (hpos N))
        have hε_lt1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
        have hcomp_lt : epsComplexity S cost ε < (N : ℝ) := by
          have hle := hcomp ε hε_pos hε_lt1
          rw [hα0, neg_zero, Real.rpow_zero, mul_one] at hle
          have h1 : C ≤ (Nat.ceil C : ℝ) := Nat.le_ceil C
          have h2 : (Nat.ceil C : ℝ) < (N : ℝ) := by
            change (Nat.ceil C : ℝ) < (Nat.ceil C + 1 : ℕ)
            exact_mod_cast Nat.lt_succ_self _
          linarith
        rcases hex ε hε_pos with ⟨A₀, hA₀⟩
        have hne_c : { c : ℝ | ∃ A : LinAlgo D ρ H₁ w,
            worstCaseError S A.eval ≤ ε ∧ c = nssCost cost A }.Nonempty := ⟨_, A₀, hA₀, rfl⟩
        have hex_A : ∃ A : LinAlgo D ρ H₁ w,
            worstCaseError S A.eval ≤ ε ∧ nssCost cost A < (N : ℝ) := by
          by_contra! hnot
          have hge : (N : ℝ) ≤ epsComplexity S cost ε := by
            refine le_csInf hne_c ?_
            rintro _ ⟨A, hA_err, rfl⟩
            exact hnot A hA_err
          linarith
        rcases hex_A with ⟨A, hA_err, hA_cost⟩
        have herr_le : nthMinError S cost N ≤ ε :=
          (nthMinError_le_of_cost_le S cost A hA_cost.le).trans hA_err
        have herr_half : ε ≤ nthMinError S cost N / 2 := min_le_right _ _
        linarith [hpos N]
      have hpow := nthMinError_le_pow_of_epsComplexity_le S hex hC hα_pos hcomp
      let C' : ℝ := max (‖S‖ * (2 * C + 1) ^ (1 / α)) ((2 * C) ^ (1 / α))
      have hbdd : BddAbove (Set.range fun n : ℕ+ ↦ nthMinError S cost n * (n : ℝ) ^ (1 / α)) := by
        refine ⟨C', ?_⟩
        rintro _ ⟨n, rfl⟩
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos
        calc
          nthMinError S cost n * (n : ℝ) ^ (1 / α)
            ≤ (C' * (n : ℝ) ^ (-(1 / α))) * (n : ℝ) ^ (1 / α) :=
              mul_le_mul_of_nonneg_right (hpow n) (Real.rpow_nonneg hn_pos.le _)
          _ = C' * ((n : ℝ) ^ (-(1 / α)) * (n : ℝ) ^ (1 / α)) := by ring
          _ = C' := by rw [← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero, mul_one]
      have hle_rate : ENNReal.ofReal (1 / α) ≤ convRateInf S cost := by
        change ENNReal.ofReal (1 / α) ≤ lowerDecayRate (fun n : ℕ+ ↦ nthMinError S cost n)
        rw [lowerDecayRate_eq_three hmono]
        exact le_lowerDecayRateThree_of_bddAbove (by positivity) hbdd
      have hinv := ENNReal.inv_le_inv.mpr hle_rate
      rwa [one_div, ENNReal.ofReal_inv_of_pos hα_pos, inv_inv] at hinv
  rw [htract_eq, inv_inv]

end AlgorithmsAndComplexity

/-! ### Univariate Minimal Errors and Coordinate-1 Reduction -/

section UnivariateReduction

private def succP (k : ℕ) : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩

@[simp]
private lemma succP_val (k : ℕ) : (succP k : ℕ) = k + 1 := rfl

private lemma succP_inj : Function.Injective succP := fun a b h ↦ by
  have := congrArg (fun x : ℕ+ ↦ (x : ℕ)) h
  simp only [succP_val] at this
  omega

variable {D : Type*} [MeasurableSpace D] {ρ : Measure D}
  {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]

/-- Univariate linear algorithm of rank `n` on $H(k)$. -/
structure UnivKerLinAlgo (ρ : Measure D) (H₁ : Type*) where
  /-- Number of continuous linear functionals evaluated. -/
  n : ℕ
  /-- Riesz representers in $H(k)$. -/
  η : Fin n → H₁
  /-- Recovery functions in $L^2(D, \rho)$. -/
  g : Fin n → Lp ℝ 2 ρ

/-- Realization of `UnivKerLinAlgo` as a continuous linear map $H(k) \to L^2(D, \rho)$. -/
def UnivKerLinAlgo.eval (A : UnivKerLinAlgo ρ H₁) : H₁ →L[ℝ] Lp ℝ 2 ρ :=
  ∑ j : Fin A.n, (innerSL ℝ (A.η j)).smulRight (A.g j)

@[simp]
theorem UnivKerLinAlgo.eval_apply (A : UnivKerLinAlgo ρ H₁) (f : H₁) :
    A.eval f = ∑ j : Fin A.n, ⟪A.η j, f⟫ • A.g j := by
  simp [UnivKerLinAlgo.eval]

private def zeroUnivKerLinAlgo (ρ : Measure D) (H₁ : Type*) : UnivKerLinAlgo ρ H₁ where
  n := 0
  η := Fin.elim0
  g := Fin.elim0

@[simp]
private lemma zeroUnivKerLinAlgo_eval :
    (zeroUnivKerLinAlgo ρ H₁).eval = 0 := by
  ext f
  simp [UnivKerLinAlgo.eval_apply, zeroUnivKerLinAlgo]

/-- Univariate linear algorithm of rank `n` on $H(1+k)$. -/
structure UnivLinAlgo (ρ : Measure D) (H₁ : Type*) where
  /-- Number of continuous linear functionals evaluated. -/
  n : ℕ
  /-- Riesz representers in $H(1+k)$. -/
  η : Fin n → H₁Plus H₁
  /-- Recovery functions in $L^2(D, \rho)$. -/
  g : Fin n → Lp ℝ 2 ρ

/-- Realization of `UnivLinAlgo` as a continuous linear map $H(1+k) \to L^2(D, \rho)$. -/
def UnivLinAlgo.eval (A : UnivLinAlgo ρ H₁) : H₁Plus H₁ →L[ℝ] Lp ℝ 2 ρ :=
  ∑ j : Fin A.n, (innerSL ℝ (A.η j)).smulRight (A.g j)

@[simp]
theorem UnivLinAlgo.eval_apply (A : UnivLinAlgo ρ H₁) (p : H₁Plus H₁) :
    A.eval p = ∑ j : Fin A.n, ⟪A.η j, p⟫ • A.g j := by
  simp [UnivLinAlgo.eval]

private def zeroUnivLinAlgo (ρ : Measure D) (H₁ : Type*) : UnivLinAlgo ρ H₁ where
  n := 0
  η := Fin.elim0
  g := Fin.elim0

@[simp]
private lemma zeroUnivLinAlgo_eval :
    (zeroUnivLinAlgo ρ H₁).eval = 0 := by
  ext p
  simp [UnivLinAlgo.eval_apply, zeroUnivLinAlgo]

variable [CompleteSpace H₁] [RKHS ℝ H₁ D ℝ]

/-- $n$-th minimal error $e(n, H(k))$ on the kernel space $H(k)$. -/
def univKerNthMinError (hk : IsUnivariateKernel ρ H₁) (n : ℕ) : ℝ :=
  sInf { e : ℝ | ∃ A : UnivKerLinAlgo ρ H₁, A.n ≤ n ∧ e = worstCaseError (univKerSolOp hk) A.eval }

private lemma bddBelow_univKerNthMinError_set (hk : IsUnivariateKernel ρ H₁) (n : ℕ) :
    BddBelow { e : ℝ | ∃ A : UnivKerLinAlgo ρ H₁,
      A.n ≤ n ∧ e = worstCaseError (univKerSolOp hk) A.eval } := by
  refine ⟨0, ?_⟩
  rintro _ ⟨A, _, rfl⟩
  exact worstCaseError_nonneg _ _

private lemma nonempty_univKerNthMinError_set (hk : IsUnivariateKernel ρ H₁) (n : ℕ) :
    { e : ℝ | ∃ A : UnivKerLinAlgo ρ H₁,
      A.n ≤ n ∧ e = worstCaseError (univKerSolOp hk) A.eval }.Nonempty :=
  ⟨‖univKerSolOp hk‖, zeroUnivKerLinAlgo ρ H₁, Nat.zero_le n, by
    rw [worstCaseError, zeroUnivKerLinAlgo_eval, sub_zero]⟩

private lemma univKerNthMinError_nonneg (hk : IsUnivariateKernel ρ H₁) (n : ℕ) :
    0 ≤ univKerNthMinError hk n := by
  refine le_csInf (nonempty_univKerNthMinError_set hk n) ?_
  rintro _ ⟨A, _, rfl⟩
  exact worstCaseError_nonneg _ _

private lemma univKerNthMinError_le_of_rank_le (hk : IsUnivariateKernel ρ H₁) {n : ℕ}
    (A : UnivKerLinAlgo ρ H₁) (hn : A.n ≤ n) :
    univKerNthMinError hk n ≤ worstCaseError (univKerSolOp hk) A.eval :=
  csInf_le (bddBelow_univKerNthMinError_set hk n) ⟨A, hn, rfl⟩

private lemma univKerSolOp_sub_trunc_bound (hk : IsUnivariateKernel ρ H₁) (n : ℕ) (f : H₁) :
    ‖univKerSolOp hk f -
        ∑ i : Fin n, ⟪univEigfun hk (succP i.1), f⟫ •
          univKerSolOp hk (univEigfun hk (succP i.1))‖ ^ 2 ≤
      univEigval hk (succP n) * ‖f‖ ^ 2 := by
  classical
  let S₀ : Finset ℕ+ := Finset.univ.image fun i : Fin n ↦ succP i.1
  have hS₀_inj : Function.Injective (fun i : Fin n ↦ succP i.1) :=
    fun _ _ h ↦ Fin.ext (by have := succP_inj h; exact this)
  let term : ℕ+ → Lp ℝ 2 ρ := fun j ↦
    ⟪univEigfun hk j, f⟫ • univKerSolOp hk (univEigfun hk j)
  have hhas : HasSum term (univKerSolOp hk f) := by
    convert ((univEigfun hk).hasSum_repr f).map (univKerSolOp hk).toLinearMap
      (univKerSolOp hk).continuous using 1
    ext j
    simp [term, HilbertBasis.repr_apply_apply, real_inner_comm]
  have hsum_S₀ : ∑ i : Fin n, ⟪univEigfun hk (succP i.1), f⟫ •
        univKerSolOp hk (univEigfun hk (succP i.1)) =
      ∑ j ∈ S₀, term j := by
    change ∑ i : Fin n, term (succP i.1) = ∑ j ∈ S₀, term j
    rw [Finset.sum_image (fun i₁ _ i₂ _ h ↦ hS₀_inj h)]
  rw [hsum_S₀]
  have hdiff_has : HasSum (fun j : ℕ+ ↦ if j ∈ S₀ then 0 else term j)
      (univKerSolOp hk f - ∑ j ∈ S₀, term j) := by
    have hfin : HasSum (fun j : ℕ+ ↦ ∑ k ∈ S₀, if j = k then term k else 0)
        (∑ k ∈ S₀, term k) :=
      hasSum_sum fun j _ ↦ hasSum_ite_eq j (term j)
    have hsplit := hhas.sub hfin
    convert hsplit using 1
    ext j
    have hfin_ite : (∑ k ∈ S₀, if j = k then term k else 0) = if j ∈ S₀ then term j else 0 := by
      by_cases hj : j ∈ S₀
      · simp only [hj, ↓reduceIte]
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; simp [hkj.symm]
        · intro hnot; exact (hnot hj).elim
      · simp only [hj, ↓reduceIte]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hne : j ≠ k := fun hjk ↦ hj (hjk ▸ hk)
        simp [hne]
    rw [hfin_ite]
    split_ifs <;> simp
  refine le_of_tendsto (hdiff_has.norm.pow 2) ?_
  filter_upwards with s
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  have horth : ∀ i ∈ s,
      ⟪(if i ∈ S₀ then 0 else term i), ∑ j ∈ s, (if j ∈ S₀ then 0 else term j)⟫ =
      if i ∈ S₀ then 0 else univEigval hk i * ⟪univEigfun hk i, f⟫ ^ 2 := fun i hi ↦ by
    rw [inner_sum, Finset.sum_eq_single i]
    · split_ifs with hiS
      · simp
      · simp only [term, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
          inner_univKerSolOp_univEigfun hk i i, ite_true]
        ring
    · intro j _ hji
      by_cases hiS : i ∈ S₀
      · simp [hiS]
      · by_cases hjS : j ∈ S₀
        · simp [hjS]
        · have hij : i ≠ j := hji.symm
          simp [hiS, hjS, term, inner_smul_left, inner_smul_right,
            inner_univKerSolOp_univEigfun hk i j, hij]
    · intro hnot; exact (hnot hi).elim
  rw [Finset.sum_congr rfl horth]
  have hle_terms : ∀ i ∈ s,
      (if i ∈ S₀ then (0 : ℝ) else univEigval hk i * ⟪univEigfun hk i, f⟫ ^ 2) ≤
      univEigval hk (succP n) * ⟪univEigfun hk i, f⟫ ^ 2 := fun i _ ↦ by
    split_ifs with hiS
    · exact mul_nonneg (univEigval_pos hk _).le (sq_nonneg _)
    · have hge : succP n ≤ i := by
        by_contra hlt
        rw [not_le] at hlt
        have hlt_nat : (i : ℕ) < n + 1 := Subtype.coe_lt_coe.mpr hlt
        have hi_pos : 1 ≤ (i : ℕ) := i.pos
        have hmem : i ∈ S₀ := Finset.mem_image.mpr
          ⟨⟨(i : ℕ) - 1, by omega⟩, Finset.mem_univ _,
            Subtype.ext (Nat.sub_add_cancel hi_pos)⟩
        exact hiS hmem
      exact mul_le_mul_of_nonneg_right (univEigval_antitone hk hge) (sq_nonneg _)
  have hparseval : HasSum (fun i : ℕ+ ↦ ⟪univEigfun hk i, f⟫ ^ 2) (‖f‖ ^ 2) := by
    simpa [real_inner_comm, sq, real_inner_self_eq_norm_sq] using
      (univEigfun hk).hasSum_inner_mul_inner f f
  calc
    ∑ i ∈ s, (if i ∈ S₀ then (0 : ℝ) else univEigval hk i * ⟪univEigfun hk i, f⟫ ^ 2)
      ≤ ∑ i ∈ s, univEigval hk (succP n) * ⟪univEigfun hk i, f⟫ ^ 2 :=
        Finset.sum_le_sum hle_terms
    _ = univEigval hk (succP n) * ∑ i ∈ s, ⟪univEigfun hk i, f⟫ ^ 2 := by
        rw [Finset.mul_sum]
    _ ≤ univEigval hk (succP n) * ‖f‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_le_hasSum s (fun _ _ ↦ sq_nonneg _) hparseval)
          (univEigval_pos hk _).le

/-- Exact formula $e(n, H(k)) = \sqrt{\lambda_{n+1}}$ for all $n \in \mathbb{N}$. -/
theorem univKerNthMinError_eq (hk : IsUnivariateKernel ρ H₁) (n : ℕ) :
    univKerNthMinError hk n = Real.sqrt (univEigval hk ⟨n + 1, Nat.succ_pos n⟩) := by
  change univKerNthMinError hk n = Real.sqrt (univEigval hk (succP n))
  apply le_antisymm
  · let A : UnivKerLinAlgo ρ H₁ :=
      { n := n
        η := fun i ↦ univEigfun hk (succP i.1)
        g := fun i ↦ univKerSolOp hk (univEigfun hk (succP i.1)) }
    refine (univKerNthMinError_le_of_rank_le hk A le_rfl).trans ?_
    refine worstCaseError_le_of_bound _ _ (Real.sqrt_nonneg _) fun f ↦ ?_
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [mul_pow, Real.sq_sqrt (univEigval_pos hk (succP n)).le]
    have hA_eval : A.eval f = ∑ i : Fin n, ⟪univEigfun hk (succP i.1), f⟫ •
        univKerSolOp hk (univEigfun hk (succP i.1)) := by
      simp [A, UnivKerLinAlgo.eval_apply]
    rw [hA_eval]
    exact univKerSolOp_sub_trunc_bound hk n f
  · refine le_csInf (nonempty_univKerNthMinError_set hk n) ?_
    rintro _ ⟨A, hAn, rfl⟩
    let L : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin A.n → ℝ) :=
      { toFun := fun c j ↦ ⟪A.η j, ∑ i : Fin (n + 1), c i • univEigfun hk (succP i.1)⟫
        map_add' := fun c₁ c₂ ↦ by
          ext j
          simp [Finset.sum_add_distrib, add_smul, inner_add_right]
        map_smul' := fun r c ↦ by
          ext j
          dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          simp_rw [mul_smul, ← Finset.smul_sum, inner_smul_right] }
    have hker_ne : LinearMap.ker L ≠ ⊥ := by
      intro hbot
      have hle := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hbot)
      simp only [Module.finrank_fin_fun] at hle
      omega
    obtain ⟨c₀, hc₀_mem, hc₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    let sqSum : ℝ := ∑ i : Fin (n + 1), c₀ i ^ 2
    have hsq_pos : 0 < sqSum := by
      have hne0 : ∃ i : Fin (n + 1), c₀ i ≠ 0 := by
        by_contra! hall
        exact hc₀_ne (funext hall)
      obtain ⟨i₀, hi₀⟩ := hne0
      exact lt_of_lt_of_le (sq_pos_iff.mpr hi₀)
        (Finset.single_le_sum (fun i _ ↦ sq_nonneg (c₀ i)) (Finset.mem_univ i₀))
    let c : Fin (n + 1) → ℝ := (Real.sqrt sqSum)⁻¹ • c₀
    have hc_sq : ∑ i : Fin (n + 1), c i ^ 2 = 1 := by
      calc
        ∑ i : Fin (n + 1), ((Real.sqrt sqSum)⁻¹ * c₀ i) ^ 2
          = ((Real.sqrt sqSum) ^ 2)⁻¹ * ∑ i : Fin (n + 1), c₀ i ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
        _ = sqSum⁻¹ * sqSum := by rw [Real.sq_sqrt hsq_pos.le]
        _ = 1 := inv_mul_cancel₀ hsq_pos.ne'
    let f : H₁ := ∑ i : Fin (n + 1), c i • univEigfun hk (succP i.1)
    have hf_norm : ‖f‖ = 1 := by
      refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp ?_
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      have horth : ∀ i : Fin (n + 1),
          ⟪c i • univEigfun hk (succP i.1), f⟫ = c i ^ 2 := fun i ↦ by
        rw [inner_sum, Finset.sum_eq_single i]
        · rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
            real_inner_self_eq_norm_sq, (univEigfun hk).orthonormal.1, one_pow, mul_one, sq]
        · intro j _ hji
          have hne : succP i.1 ≠ succP j.1 := fun h ↦ hji.symm (Fin.ext (succP_inj h))
          rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
            (univEigfun hk).orthonormal.2 hne, mul_zero, mul_zero]
        · intro hnot; exact (hnot (Finset.mem_univ i)).elim
      rw [Finset.sum_congr rfl fun i _ ↦ horth i, hc_sq]
    have hA_eval : A.eval f = 0 := by
      have hker_c : L c = 0 := by
        change L ((Real.sqrt sqSum)⁻¹ • c₀) = 0
        rw [map_smul, LinearMap.mem_ker.mp hc₀_mem, smul_zero]
      rw [UnivKerLinAlgo.eval_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj : ⟪A.η j, f⟫ = 0 := congrFun hker_c j
      rw [hj, zero_smul]
    have hS_sq : univEigval hk (succP n) ≤ ‖univKerSolOp hk f - A.eval f‖ ^ 2 := by
      rw [hA_eval, sub_zero, ← real_inner_self_eq_norm_sq, map_sum, sum_inner]
      have horth : ∀ i : Fin (n + 1),
          ⟪univKerSolOp hk (c i • univEigfun hk (succP i.1)),
            ∑ j : Fin (n + 1), univKerSolOp hk (c j • univEigfun hk (succP j.1))⟫ =
          univEigval hk (succP i.1) * c i ^ 2 := fun i ↦ by
        rw [inner_sum, Finset.sum_eq_single i]
        · simp only [map_smul, inner_smul_left, inner_smul_right, conj_trivial,
            inner_univKerSolOp_univEigfun hk (succP i.1) (succP i.1), ↓reduceIte]
          ring
        · intro j _ hji
          have hne : succP i.1 ≠ succP j.1 := fun h ↦ hji.symm (Fin.ext (succP_inj h))
          simp only [map_smul, map_smul, inner_smul_left, inner_smul_right,
            inner_univKerSolOp_univEigfun hk (succP i.1) (succP j.1), hne, ↓reduceIte, mul_zero]
        · intro hnot; exact (hnot (Finset.mem_univ i)).elim
      rw [Finset.sum_congr rfl fun i _ ↦ horth i]
      calc
        univEigval hk (succP n)
          = univEigval hk (succP n) * ∑ i : Fin (n + 1), c i ^ 2 := by
            rw [hc_sq, mul_one]
        _ = ∑ i : Fin (n + 1), univEigval hk (succP n) * c i ^ 2 := by
            rw [Finset.mul_sum]
        _ ≤ ∑ i : Fin (n + 1), univEigval hk (succP i.1) * c i ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hle_i : succP i.1 ≤ succP n := by
              change i.1 + 1 ≤ n + 1; omega
            exact mul_le_mul_of_nonneg_right (univEigval_antitone hk hle_i) (sq_nonneg _)
    calc
      Real.sqrt (univEigval hk (succP n))
        ≤ ‖univKerSolOp hk f - A.eval f‖ :=
          Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hS_sq⟩
      _ ≤ worstCaseError (univKerSolOp hk) A.eval * ‖f‖ := norm_sub_le_worstCaseError _ _ f
      _ = worstCaseError (univKerSolOp hk) A.eval := by rw [hf_norm, mul_one]

/-- $n$-th minimal error $e(n, H(1+k))$ on the extended univariate space $H(1+k)$. -/
def univNthMinError [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁) (n : ℕ) : ℝ :=
  sInf { e : ℝ | ∃ A : UnivLinAlgo ρ H₁, A.n ≤ n ∧ e = worstCaseError (univSolOp hk) A.eval }

private lemma bddBelow_univNthMinError_set [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) (n : ℕ) :
    BddBelow { e : ℝ | ∃ A : UnivLinAlgo ρ H₁,
      A.n ≤ n ∧ e = worstCaseError (univSolOp hk) A.eval } := by
  refine ⟨0, ?_⟩
  rintro _ ⟨A, _, rfl⟩
  exact worstCaseError_nonneg _ _

private lemma nonempty_univNthMinError_set [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) (n : ℕ) :
    { e : ℝ | ∃ A : UnivLinAlgo ρ H₁,
      A.n ≤ n ∧ e = worstCaseError (univSolOp hk) A.eval }.Nonempty :=
  ⟨‖univSolOp hk‖, zeroUnivLinAlgo ρ H₁, Nat.zero_le n, by
    rw [worstCaseError, zeroUnivLinAlgo_eval, sub_zero]⟩

private lemma univNthMinError_nonneg [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) (n : ℕ) :
    0 ≤ univNthMinError hk n := by
  refine le_csInf (nonempty_univNthMinError_set hk n) ?_
  rintro _ ⟨A, _, rfl⟩
  exact worstCaseError_nonneg _ _

theorem sqrt_univEigval_succ_le_univNthMinError [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) (n : ℕ) :
    Real.sqrt (univEigval hk ⟨n + 1, Nat.succ_pos n⟩) ≤ univNthMinError hk n := by
  rw [← univKerNthMinError_eq hk n]
  refine le_csInf (nonempty_univNthMinError_set hk n) ?_
  rintro _ ⟨A, hAn, rfl⟩
  let B : UnivKerLinAlgo ρ H₁ :=
    { n := A.n
      η := fun j ↦ (A.η j).snd
      g := A.g }
  refine (univKerNthMinError_le_of_rank_le hk B hAn).trans ?_
  refine worstCaseError_le_of_bound _ _ (worstCaseError_nonneg _ _) fun h ↦ ?_
  have hB_eval : B.eval h = A.eval (WithLp.toLp 2 ((0 : ℝ), h)) := by
    rw [UnivKerLinAlgo.eval_apply, UnivLinAlgo.eval_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hin : ⟪A.η j, WithLp.toLp 2 ((0 : ℝ), h)⟫ = ⟪(A.η j).snd, h⟫ := by
      rw [WithLp.prod_inner_apply]
      simp [RCLike.inner_apply]
    rw [hin]
  rw [← univSolOp_apply_zero_left hk h, hB_eval]
  calc
    ‖univSolOp hk (WithLp.toLp 2 (0, h)) - A.eval (WithLp.toLp 2 (0, h))‖
      ≤ worstCaseError (univSolOp hk) A.eval * ‖WithLp.toLp 2 ((0 : ℝ), h)‖ :=
        norm_sub_le_worstCaseError _ _ _
    _ = worstCaseError (univSolOp hk) A.eval * ‖h‖ := by simp

theorem univNthMinError_le_sqrt_univEigval [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) {n : ℕ} (hn : 1 ≤ n) :
    univNthMinError hk n ≤ Real.sqrt (univEigval hk ⟨n, hn⟩) := by
  let e1 : H₁Plus H₁ := WithLp.toLp 2 ((1 : ℝ), (0 : H₁))
  let A : UnivLinAlgo ρ H₁ :=
    { n := n
      η := fun i ↦ if hi : i.1 = 0 then e1
        else WithLp.toLp 2 ((0 : ℝ), univEigfun hk ⟨i.1, Nat.pos_of_ne_zero hi⟩)
      g := fun i ↦ if hi : i.1 = 0 then univSolOp hk e1
        else univKerSolOp hk (univEigfun hk ⟨i.1, Nat.pos_of_ne_zero hi⟩) }
  refine (csInf_le (bddBelow_univNthMinError_set hk n) ⟨A, le_rfl, rfl⟩).trans ?_
  refine worstCaseError_le_of_bound _ _ (Real.sqrt_nonneg _) fun p ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have hp_split : p = WithLp.toLp 2 (p.fst, (0 : H₁)) + WithLp.toLp 2 ((0 : ℝ), p.snd) := by
    apply (WithLp.equiv 2 (ℝ × H₁)).injective
    ext <;> simp
  have hp_norm_sq : ‖p‖ ^ 2 = p.fst ^ 2 + ‖p.snd‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs, sq_abs]
  have hS_p : univSolOp hk p = p.fst • univSolOp hk e1 + univKerSolOp hk p.snd := by
    nth_rw 1 [hp_split]
    rw [map_add, univSolOp_apply_zero_right, univSolOp_apply_zero_left]
  let i₀ : Fin n := ⟨0, hn⟩
  have hA_p : A.eval p = p.fst • univSolOp hk e1 +
      ∑ i : Fin (n - 1), ⟪univEigfun hk (succP i.1), p.snd⟫ •
        univKerSolOp hk (univEigfun hk (succP i.1)) := by
    rw [UnivLinAlgo.eval_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have h0 : ⟪A.η i₀, p⟫ • A.g i₀ = p.fst • univSolOp hk e1 := by
      have hin0 : ⟪e1, p⟫ = p.fst := by
        rw [WithLp.prod_inner_apply]
        simp [e1]
      simp [A, i₀, hin0]
    rw [h0]
    congr 1
    let emb : Fin (n - 1) → Fin n := fun i ↦ ⟨i.1 + 1, by omega⟩
    have hemb_inj : Function.Injective emb := fun a b h ↦ by
      have hval := congrArg Fin.val h
      change a.1 + 1 = b.1 + 1 at hval
      exact Fin.ext (by omega)
    have hrange : (Finset.univ.erase i₀) = Finset.univ.image emb := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
      constructor
      · intro hj
        have hj0 : j.1 ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
        refine ⟨⟨j.1 - 1, by omega⟩, Fin.ext (by change j.1 - 1 + 1 = j.1; omega)⟩
      · rintro ⟨i, rfl⟩ h
        have := congrArg Fin.val h
        change i.1 + 1 = 0 at this
        omega
    rw [hrange, Finset.sum_image (fun a _ b _ h ↦ hemb_inj h)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hin : ⟪WithLp.toLp 2 ((0 : ℝ), univEigfun hk (succP i.1)), p⟫ =
        ⟪univEigfun hk (succP i.1), p.snd⟫ := by
      rw [WithLp.prod_inner_apply]
      simp
    have hA_eta : A.η (emb i) = WithLp.toLp 2 ((0 : ℝ), univEigfun hk (succP i.1)) := by
      simp [A, emb, succP]
    have hA_g : A.g (emb i) = univKerSolOp hk (univEigfun hk (succP i.1)) := by
      simp [A, emb, succP]
    rw [hA_eta, hA_g, hin]
  have hdiff_eq : univSolOp hk p - A.eval p = univKerSolOp hk p.snd -
      ∑ i : Fin (n - 1), ⟪univEigfun hk (succP i.1), p.snd⟫ •
        univKerSolOp hk (univEigfun hk (succP i.1)) := by
    rw [hS_p, hA_p]
    abel
  rw [hdiff_eq, mul_pow, Real.sq_sqrt (univEigval_pos hk ⟨n, hn⟩).le]
  have hidx : succP (n - 1) = ⟨n, hn⟩ :=
    Subtype.coe_injective (by simp [succP]; omega)
  calc
    ‖univKerSolOp hk p.snd -
        ∑ i : Fin (n - 1), ⟪univEigfun hk (succP i.1), p.snd⟫ •
          univKerSolOp hk (univEigfun hk (succP i.1))‖ ^ 2
      ≤ univEigval hk (succP (n - 1)) * ‖p.snd‖ ^ 2 :=
        univKerSolOp_sub_trunc_bound hk (n - 1) p.snd
    _ = univEigval hk ⟨n, hn⟩ * ‖p.snd‖ ^ 2 := by rw [hidx]
    _ ≤ univEigval hk ⟨n, hn⟩ * (p.fst ^ 2 + ‖p.snd‖ ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (univEigval_pos hk _).le
        linarith [sq_nonneg p.fst]
    _ = univEigval hk ⟨n, hn⟩ * ‖p‖ ^ 2 := by rw [hp_norm_sq]

/-- Univariate convergence rate
$r_1(H(1+k)) = \mathrm{decay}(\{e(n, H(1+k))\}_{n \in \mathbb{N}^+})$. -/
def convRateUniv [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁) : ℝ≥0∞ :=
  lowerDecayRate (fun n : ℕ+ ↦ univNthMinError hk n)

private lemma summable_sqrt_rpow_iff {x : ℕ+ → ℝ} (hx : ∀ n : ℕ+, 0 ≤ x n) {r : ℝ} :
    Summable (fun n : ℕ+ ↦ (Real.sqrt (x n)) ^ (1 / r)) ↔
      Summable (fun n : ℕ+ ↦ x n ^ (1 / (2 * r))) := by
  refine summable_congr fun n ↦ ?_
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (hx n)]
  congr 1
  ring

private lemma summable_pnat_shift_iff {f : ℕ+ → ℝ} :
    Summable (fun n : ℕ+ ↦ f ⟨(n : ℕ) + 1, Nat.succ_pos (n : ℕ)⟩) ↔ Summable f := by
  let φ : ℕ ≃ ℕ+ := Equiv.pnatEquivNat.symm
  have h1 : Summable (fun n : ℕ+ ↦ f ⟨(n : ℕ) + 1, Nat.succ_pos (n : ℕ)⟩) ↔
      Summable (fun k : ℕ ↦ f (φ (k + 1))) := by
    rw [← φ.summable_iff]
    have hφ : ∀ k : ℕ, (⟨((φ k : ℕ+) : ℕ) + 1, Nat.succ_pos _⟩ : ℕ+) = φ (k + 1) :=
      fun _ ↦ Subtype.ext rfl
    exact summable_congr fun k ↦ congrArg f (hφ k)
  exact h1.trans ((summable_nat_add_iff 1).trans φ.summable_iff)

private lemma lowerDecayRate_sqrt_eq_half {x : ℕ+ → ℝ} (hx : ∀ n : ℕ+, 0 ≤ x n) :
    lowerDecayRate (fun n : ℕ+ ↦ Real.sqrt (x n)) = lowerDecayRate x / 2 := by
  apply le_antisymm
  · rw [lowerDecayRate_def]
    refine sSup_le ?_
    rintro _ ⟨r, hr, rfl, hsum⟩
    have hsum' : Summable (fun n : ℕ+ ↦ x n ^ (1 / (2 * r))) :=
      (summable_sqrt_rpow_iff hx).mp hsum
    have hle : ENNReal.ofReal (2 * r) ≤ lowerDecayRate x :=
      le_lowerDecayRate_of_summable (by positivity) hsum'
    have hdiv := ENNReal.div_le_div_right hle 2
    have h_eq : ENNReal.ofReal (2 * r) / 2 = ENNReal.ofReal r := by
      rw [mul_comm (2 : ℝ) r, ENNReal.ofReal_mul hr.le, ENNReal.ofReal_ofNat,
        ENNReal.mul_div_cancel_right (by positivity) (by norm_num)]
    exact h_eq ▸ hdiv
  · rw [ENNReal.div_le_iff_le_mul (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      lowerDecayRate_def]
    refine sSup_le ?_
    rintro _ ⟨s, hs, rfl, hsum⟩
    have hsum' : Summable (fun n : ℕ+ ↦ (Real.sqrt (x n)) ^ (1 / (s / 2))) :=
      (summable_sqrt_rpow_iff hx).mpr (by simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
        using hsum)
    have hle : ENNReal.ofReal (s / 2) ≤ lowerDecayRate (fun n : ℕ+ ↦ Real.sqrt (x n)) :=
      le_lowerDecayRate_of_summable (by positivity) hsum'
    have hmul := mul_le_mul_of_nonneg_right hle (zero_le : (0 : ℝ≥0∞) ≤ 2)
    have h_eq : ENNReal.ofReal (s / 2) * 2 = ENNReal.ofReal s := by
      rw [div_eq_mul_inv, ENNReal.ofReal_mul hs.le, mul_assoc,
        ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat,
        ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
    exact h_eq ▸ hmul

theorem convRateUniv_eq [IsProbabilityMeasure ρ] (hk : IsUnivariateKernel ρ H₁) :
    convRateUniv hk = lowerDecayRate (univEigval hk) / 2 := by
  rw [← lowerDecayRate_sqrt_eq_half fun n ↦ (univEigval_pos hk n).le]
  apply le_antisymm
  · unfold convRateUniv
    rw [lowerDecayRate_def]
    refine sSup_le ?_
    rintro _ ⟨r, hr, rfl, hsum⟩
    refine le_lowerDecayRate_of_summable hr ?_
    have hsum_shift : Summable (fun n : ℕ+ ↦
        (Real.sqrt (univEigval hk ⟨(n : ℕ) + 1, Nat.succ_pos (n : ℕ)⟩)) ^ (1 / r)) := by
      refine hsum.of_nonneg_of_le (fun n ↦ Real.rpow_nonneg (Real.sqrt_nonneg _) _) fun n ↦ ?_
      exact Real.rpow_le_rpow (Real.sqrt_nonneg _) (sqrt_univEigval_succ_le_univNthMinError hk n)
        (by positivity)
    exact summable_pnat_shift_iff.mp hsum_shift
  · rw [lowerDecayRate_def]
    refine sSup_le ?_
    rintro _ ⟨r, hr, rfl, hsum⟩
    unfold convRateUniv
    refine le_lowerDecayRate_of_summable hr ?_
    refine hsum.of_nonneg_of_le (fun n ↦ Real.rpow_nonneg (univNthMinError_nonneg hk n) _)
      fun n ↦ ?_
    exact Real.rpow_le_rpow (univNthMinError_nonneg hk n)
      (univNthMinError_le_sqrt_univEigval hk n.pos) (by positivity)

private lemma lp_singleton_subspaceSolOp_eq [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) :
    ∃ E : Lp ℝ 2 ρ ≃ₗᵢ[ℝ] Lp ℝ 2 (prodMeasure ρ {1}),
      ∀ h : H₁, E (univKerSolOp hk h) = subspaceSolOp hk {1} (singletonSubspaceEquiv H₁ 1 h) := by
  let j₁ : ({1} : Finset ℕ+) := ⟨1, Finset.mem_singleton_self 1⟩
  let e : (({1} : Finset ℕ+) → D) ≃ᵐ D :=
    { toEquiv :=
        { toFun := fun x ↦ x j₁
          invFun := fun y _ ↦ y
          left_inv := fun x ↦ funext fun i ↦
            congrArg x (Subtype.ext (Finset.mem_singleton.mp i.2)).symm
          right_inv := fun _ ↦ rfl }
      measurable_toFun := measurable_pi_apply j₁
      measurable_invFun := measurable_pi_iff.mpr fun _ ↦ measurable_id }
  have hmp_e : MeasurePreserving e (prodMeasure ρ {1}) ρ := by
    rw [prodMeasure_def]
    exact measurePreserving_eval (fun _ : ({1} : Finset ℕ+) ↦ ρ) j₁
  have hmp_symm : MeasurePreserving e.symm ρ (prodMeasure ρ {1}) :=
    hmp_e.symm
  let E : Lp ℝ 2 ρ ≃ₗᵢ[ℝ] Lp ℝ 2 (prodMeasure ρ {1}) :=
    Lp.compMeasurePreservingₗᵢEquiv ℝ hmp_e hmp_symm (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine ⟨E, fun h ↦ ?_⟩
  refine Lp.ext ?_
  have hae1 : (E (univKerSolOp hk h) : (({1} : Finset ℕ+) → D) → ℝ) =ᵐ[prodMeasure ρ {1}]
      ⇑(univKerSolOp hk h) ∘ e :=
    Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ hmp_e hmp_symm
      (Filter.Eventually.of_forall fun _ ↦ rfl) (univKerSolOp hk h)
  have hae2 : ⇑(univKerSolOp hk h) ∘ e =ᵐ[prodMeasure ρ {1}] fun x ↦ h (e x) :=
    hmp_e.quasiMeasurePreserving.ae_eq_comp (univKerSolOp_ae_eq hk h)
  have hae3 := subspaceSolOp_ae_eq hk {1} (singletonSubspaceEquiv H₁ 1 h)
  filter_upwards [hae1, hae2, hae3] with x hx1 hx2 hx3
  rw [hx1, hx2, hx3, singletonSubspaceEquiv_apply]
  rfl

theorem sqrt_weight_mul_univKerNthMinError_le_nthMinError [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights} (hw1 : 0 < w.γ 1)
    {S : WeightedRKHS H₁ w →L[ℝ] Lp ℝ 2 (infMeasure ρ)}
    (hS : ∀ (hx₀ : Nonempty (DomainX H₁ w)) (g : SubspaceRKHS H₁ {1}),
      S (compIncl hk hx₀ ⟨{1}, by simp [hw1]⟩ g) = infLiftL2 ρ {1} (subspaceSolOp hk {1} g))
    (hx₀ : Nonempty (DomainX H₁ w)) {cost : ℕ → ℝ} (hcost : CostFn cost) (n : ℕ) :
    Real.sqrt (w.γ 1) * univKerNthMinError hk n ≤ nthMinError S cost n := by
  let u₁ : ActiveSubsets w := ⟨{1}, by simp [hw1]⟩
  have hw_u1 : weightSubset w u₁.1 = w.γ 1 := by simp [u₁, weightSubset_def]
  let P : H₁ →L[ℝ] WeightedRKHS H₁ w :=
    Real.sqrt (w.γ 1) • ((compIncl hk hx₀ u₁).comp
      (singletonSubspaceEquiv H₁ 1).toLinearIsometry.toContinuousLinearMap)
  have hP_norm : ∀ h : H₁, ‖P h‖ = ‖h‖ := fun h ↦ by
    simp only [P, smul_apply, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), norm_compIncl, hw_u1,
      (singletonSubspaceEquiv H₁ 1).norm_map, ← mul_assoc,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hw1).ne', one_mul]
  obtain ⟨E, hE⟩ := lp_singleton_subspaceSolOp_eq (D := D) (ρ := ρ) hk
  let L : Lp ℝ 2 ρ →L[ℝ] Lp ℝ 2 (infMeasure ρ) :=
    (infLiftL2 ρ {1}).toContinuousLinearMap.comp E.toLinearIsometry.toContinuousLinearMap
  have hL_isom : ∀ y : Lp ℝ 2 ρ, ‖L y‖ = ‖y‖ := fun y ↦ by
    simp only [L, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, (infLiftL2 ρ {1}).norm_map, E.norm_map]
  let Q : Lp ℝ 2 (infMeasure ρ) →L[ℝ] Lp ℝ 2 ρ := ContinuousLinearMap.adjoint L
  have hQ_norm : ‖Q‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
      rw [hL_isom y, one_mul]
  have hQL : ∀ y : Lp ℝ 2 ρ, Q (L y) = y := fun y ↦ by
    apply ext_inner_right ℝ
    intro z
    change ⟪ContinuousLinearMap.adjoint L (L y), z⟫ = ⟪y, z⟫
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp only [L, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry]
    exact ((infLiftL2 ρ {1}).inner_map_map _ _).trans (E.inner_map_map y z)
  have hSP : ∀ h : H₁, S (P h) = Real.sqrt (w.γ 1) • L (univKerSolOp hk h) := fun h ↦ by
    simp only [P, L, smul_apply, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      map_smul, hE h]
    rw [hS hx₀ (singletonSubspaceEquiv H₁ 1 h)]
  refine le_csInf (nonempty_nthMinError_set S cost n) ?_
  rintro _ ⟨A, hA_cost, rfl⟩
  have hAn : A.n ≤ n := by
    have h1 := (n_le_nssCost hcost A).trans hA_cost
    exact_mod_cast h1
  let B : UnivKerLinAlgo ρ H₁ :=
    { n := A.n
      η := fun j ↦ (Real.sqrt (w.γ 1))⁻¹ • (ContinuousLinearMap.adjoint P (A.η j))
      g := fun j ↦ Q (A.g j) }
  have hB_rank : B.n ≤ n := hAn
  have hB_err : Real.sqrt (w.γ 1) * worstCaseError (univKerSolOp hk) B.eval ≤
      worstCaseError S A.eval := by
    have hsqrt_pos : 0 < Real.sqrt (w.γ 1) := Real.sqrt_pos.mpr hw1
    have hbound : worstCaseError (univKerSolOp hk) B.eval ≤
        (Real.sqrt (w.γ 1))⁻¹ * worstCaseError S A.eval := by
      refine worstCaseError_le_of_bound _ _
        (mul_nonneg (inv_nonneg.mpr hsqrt_pos.le) (worstCaseError_nonneg _ _)) fun h ↦ ?_
      have hQA : Q (A.eval (P h)) = Real.sqrt (w.γ 1) • B.eval h := by
        rw [LinAlgo.eval_apply, map_sum, UnivKerLinAlgo.eval_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, smul_smul]
        congr 1
        dsimp only [B]
        rw [inner_smul_left, RCLike.conj_to_real, ContinuousLinearMap.adjoint_inner_left,
          ← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul]
      have hQdiff : Real.sqrt (w.γ 1) • (univKerSolOp hk h - B.eval h) =
          Q (S (P h) - A.eval (P h)) := by
        rw [smul_sub, ← hQA, map_sub, hSP, map_smul, hQL]
      have hnorm_eq : Real.sqrt (w.γ 1) * ‖univKerSolOp hk h - B.eval h‖ =
          ‖Q (S (P h) - A.eval (P h))‖ := by
        rw [← hQdiff, norm_smul, Real.norm_eq_abs, abs_of_nonneg hsqrt_pos.le]
      have hle_prod : Real.sqrt (w.γ 1) * ‖univKerSolOp hk h - B.eval h‖ ≤
          worstCaseError S A.eval * ‖h‖ := by
        rw [hnorm_eq]
        calc
          ‖Q (S (P h) - A.eval (P h))‖
            ≤ ‖Q‖ * ‖S (P h) - A.eval (P h)‖ := Q.le_opNorm _
          _ ≤ 1 * ‖S (P h) - A.eval (P h)‖ := mul_le_mul_of_nonneg_right hQ_norm (norm_nonneg _)
          _ = ‖S (P h) - A.eval (P h)‖ := one_mul _
          _ ≤ worstCaseError S A.eval * ‖P h‖ := norm_sub_le_worstCaseError _ _ _
          _ = worstCaseError S A.eval * ‖h‖ := by rw [hP_norm h]
      calc
        ‖univKerSolOp hk h - B.eval h‖
          = (Real.sqrt (w.γ 1))⁻¹ * (Real.sqrt (w.γ 1) * ‖univKerSolOp hk h - B.eval h‖) := by
            rw [← mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', one_mul]
        _ ≤ (Real.sqrt (w.γ 1))⁻¹ * (worstCaseError S A.eval * ‖h‖) :=
            mul_le_mul_of_nonneg_left hle_prod (inv_nonneg.mpr hsqrt_pos.le)
        _ = (Real.sqrt (w.γ 1))⁻¹ * worstCaseError S A.eval * ‖h‖ := by ring
    calc
      Real.sqrt (w.γ 1) * worstCaseError (univKerSolOp hk) B.eval
        ≤ Real.sqrt (w.γ 1) * ((Real.sqrt (w.γ 1))⁻¹ * worstCaseError S A.eval) :=
          mul_le_mul_of_nonneg_left hbound hsqrt_pos.le
      _ = worstCaseError S A.eval := by
          rw [← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul]
  exact (mul_le_mul_of_nonneg_left (univKerNthMinError_le_of_rank_le hk B hB_rank)
    (Real.sqrt_nonneg _)).trans hB_err

theorem convRateInf_le_univ [IsProbabilityMeasure ρ]
    (hk : IsUnivariateKernel ρ H₁) {w : ProductWeights} (hw1 : 0 < w.γ 1)
    {S : WeightedRKHS H₁ w →L[ℝ] Lp ℝ 2 (infMeasure ρ)}
    (hS : ∀ (hx₀ : Nonempty (DomainX H₁ w)) (g : SubspaceRKHS H₁ {1}),
      S (compIncl hk hx₀ ⟨{1}, by simp [hw1]⟩ g) = infLiftL2 ρ {1} (subspaceSolOp hk {1} g))
    (hx₀ : Nonempty (DomainX H₁ w)) {cost : ℕ → ℝ} (hcost : CostFn cost) :
    convRateInf S cost ≤ lowerDecayRate (univEigval hk) / 2 := by
  unfold convRateInf
  rw [← lowerDecayRate_sqrt_eq_half fun n ↦ (univEigval_pos hk n).le, lowerDecayRate_def]
  refine sSup_le ?_
  rintro _ ⟨r, hr, rfl, hsum⟩
  have hsum_eig : Summable (fun n : ℕ+ ↦
      (Real.sqrt (w.γ 1) * Real.sqrt (univEigval hk ⟨(n : ℕ) + 1, Nat.succ_pos (n : ℕ)⟩)) ^
        (1 / r)) := by
    refine hsum.of_nonneg_of_le (fun n ↦ Real.rpow_nonneg (by positivity) _) fun n ↦ ?_
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    calc
      Real.sqrt (w.γ 1) * Real.sqrt (univEigval hk ⟨(n : ℕ) + 1, Nat.succ_pos (n : ℕ)⟩)
        = Real.sqrt (w.γ 1) * univKerNthMinError hk n := by rw [univKerNthMinError_eq hk n]
      _ ≤ nthMinError S cost n :=
          sqrt_weight_mul_univKerNthMinError_le_nthMinError hk hw1 hS hx₀ hcost n
  have hpow_pos : 0 < (Real.sqrt (w.γ 1)) ^ (1 / r) :=
    Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hw1) _
  have hsum_shift : Summable (fun n : ℕ+ ↦
      (Real.sqrt (univEigval hk ⟨(n : ℕ) + 1, Nat.succ_pos (n : ℕ)⟩)) ^ (1 / r)) := by
    have hm := hsum_eig.mul_left ((Real.sqrt (w.γ 1)) ^ (1 / r))⁻¹
    refine hm.congr fun n ↦ ?_
    rw [Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ← mul_assoc,
      inv_mul_cancel₀ hpow_pos.ne', one_mul]
  exact le_lowerDecayRate_of_summable hr (summable_pnat_shift_iff.mp hsum_shift)

end UnivariateReduction

end Papers.arxiv_2301_13177
