module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keiichi Morikuni, Koya Sakakibara, Asuka
   Takatsu, "Error estimate for regularized optimal transport problems via Bregman divergence",
   arXiv:2309.11666, https://arxiv.org/abs/2309.11666. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.Intrinsic
public import Papers.arxiv_2309_11666.ScalarBregman
public import Papers.arxiv_2309_11666.TransportPolytope
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Error Estimate for Bregman-Regularized Optimal Transport

This module formalizes under standard Lean axioms the vector and plan Bregman divergences,
the Bregman radius $\mathfrak{D}_U(x, y)$, existence, uniqueness, zero-temperature asymptotic
convergence, and relative-interior characterization of the Bregman-regularized optimal transport
plan $\Pi^U(C, x, y, \varepsilon)$, and the main quantitative convergence-rate theorem
(Theorem 1.7) of Morikuni, Sakakibara, and Takatsu (`arXiv:2309.11666`).

## Main declarations

* `Papers.arxiv_2309_11666.vecBregman`, `Papers.arxiv_2309_11666.planBregman`,
  `Papers.arxiv_2309_11666.planBregmanReal`: extended and real-valued Bregman divergences on
  vectors in $\mathcal{P}_K$ and plans in $\Pi(x, y)$, with strict convexity, nonnegativity,
  definiteness, and continuity on $\Pi(x, y) \times \{x \otimes y\}$.
* `Papers.arxiv_2309_11666.bregmanRadius`, `Papers.arxiv_2309_11666.bregmanRadius_pos`: the
  Bregman radius $\mathfrak{D}_U(x, y)$ and positivity under Assumption 1.2.
* `Papers.arxiv_2309_11666.regObjective`, `Papers.arxiv_2309_11666.regPlan`,
  `Papers.arxiv_2309_11666.regPlan_eq_of_isMinOn`: the Bregman-regularized objective
  $\langle C, \Pi \rangle + \varepsilon D_U(\Pi, x \otimes y)$ and its unique minimizer
  $\Pi^U(C, x, y, \varepsilon)$.
* `Papers.arxiv_2309_11666.regPlan_mem_intrinsicInterior_iff_unitDerivZero_eq_bot`: the
  regularized plan lies in the relative interior of $\Pi(x, y)$ for all $(C, x, y, \varepsilon)
  \in \Omega$ if and only if $U'(0) = -\infty$.
* `Papers.arxiv_2309_11666.regPlanZero`,
  `Papers.arxiv_2309_11666.tendsto_regPlan_zero`,
  `Papers.arxiv_2309_11666.tendsto_regObjective_cost`: zero-temperature convergence
  $\lim_{\varepsilon \downarrow 0} \Pi^U(C, x, y, \varepsilon) = \Pi^U(C, x, y, 0)$ to the unique
  Bregman projection onto $\mathrm{argmin}_{\Pi \in \Pi(x, y)} \langle C, \Pi \rangle$, and
  cost convergence $\langle C, \Pi^U(\omega) \rangle \to \inf_{\Pi \in \Pi(x, y)} \langle C,
  \Pi \rangle$.
* `Papers.arxiv_2309_11666.radiusParam`, `Papers.arxiv_2309_11666.curvatureBound`,
  `Papers.arxiv_2309_11666.regAdmissibleInterval`,
  `Papers.arxiv_2309_11666.regAdmissibleInterval_nonempty`,
  `Papers.arxiv_2309_11666.regTransport_error_le`,
  `Papers.arxiv_2309_11666.regAdmissibleInterval_affineGen_iff`: well-definedness of
  $R_U(x, y)$, $\nu_U(x, y)$, nonemptiness of the admissible $\varepsilon$-interval, Theorem 1.7,
  and affine-normalization invariance.

## Source correspondence

* Section 1, Definition 1.1 (`main.tex` lines 145–161) and Section 2 (`main.tex` lines 364–413):
  `vecBregman`, `planBregman`, `planBregmanReal`, definiteness, continuity, and `bregmanRadius`.
* Section 1 (`main.tex` lines 166–184) and Subsection 2.4 (`main.tex` lines 541–583):
  `regObjective`, `regPlan`, `regPlan_cost_sub_le`, `tendsto_regObjective_cost`,
  `regPlanZero`, `tendsto_regPlan_zero`.
* Subsection 2.2 (`main.tex` lines 425–444) and Definition 1.6 (`main.tex` lines 230–244):
  `radiusParam`, `curvatureBound`, `regAdmissibleInterval_nonempty`.
* Subsection 2.3 (`main.tex` lines 455–464):
  `regPlan_mem_intrinsicInterior_iff_unitDerivZero_eq_bot`.
* Section 1, Theorem 1.7 (`main.tex` lines 247–266), Section 3 (`main.tex` lines 669–865), and
  Subsection 4.1 (`main.tex` lines 881–931): `regTransport_error_le`,
  `regAdmissibleInterval_affineGen_iff`.
-/

public section

open Set Filter Topology
open scoped BigOperators ENNReal Pointwise

namespace Papers.arxiv_2309_11666

/-! ### 1. Vector and Matrix Bregman Divergences and the Bregman Radius -/

/-- Vector Bregman divergence $D_U(z, w) = \sum_k d_U(z_k, w_k)$ on $\mathbb{R}^K$, valued in
$[0, \infty]$. -/
@[expose] noncomputable def vecBregman (U : ℝ → ℝ) {K : ℕ} (z w : Fin K → ℝ) : ℝ≥0∞ :=
  ∑ k, scalarBregman U (z k) (w k)

/-- Unfolding equation for `vecBregman`. -/
theorem vecBregman_def (U : ℝ → ℝ) {K : ℕ} (z w : Fin K → ℝ) :
    vecBregman U z w = ∑ k, scalarBregman U (z k) (w k) := rfl

/-- Real-valued vector Bregman divergence $D_U(z, w) = \sum_{k : w_k \neq 0} d_U(z_k, w_k)$ when
$\mathrm{spt}(z) \subseteq \mathrm{spt}(w)$. -/
@[expose] noncomputable def vecBregmanReal (U : ℝ → ℝ) {K : ℕ} (z w : Fin K → ℝ) : ℝ :=
  ∑ k, if w k = 0 then 0 else scalarBregmanReal U (z k) (w k)

/-- Unfolding equation for `vecBregmanReal`. -/
theorem vecBregmanReal_def (U : ℝ → ℝ) {K : ℕ} (z w : Fin K → ℝ) :
    vecBregmanReal U z w = ∑ k, if w k = 0 then 0 else scalarBregmanReal U (z k) (w k) := rfl

/-- When $z, w \in \mathcal{P}_K$ satisfy $w_k = 0 \implies z_k = 0$,
`vecBregman U z w = ENNReal.ofReal (vecBregmanReal U z w)`. -/
theorem vecBregman_eq_ofReal_vecBregmanReal {U : ℝ → ℝ} (hU : IsBregmanGen U) {K : ℕ}
    {z w : Fin K → ℝ} (hz : ∀ k, z k ∈ Icc 0 1) (hw : ∀ k, w k ∈ Icc 0 1)
    (hsupp : ∀ k, w k = 0 → z k = 0) :
    vecBregman U z w = ENNReal.ofReal (vecBregmanReal U z w) := by
  have hterm : ∀ k,
      scalarBregman U (z k) (w k) =
        ENNReal.ofReal (if w k = 0 then 0 else scalarBregmanReal U (z k) (w k)) := fun k ↦ by
    rcases (hw k).1.eq_or_lt with hk0 | hkpos
    · have hk0' : w k = 0 := hk0.symm
      simp [hk0', hsupp k hk0', scalarBregman_zero_zero]
    · simp [hkpos.ne', scalarBregman_of_pos hkpos]
  have hnn : ∀ k, 0 ≤ (if w k = 0 then 0 else scalarBregmanReal U (z k) (w k)) := fun k ↦ by
    split_ifs with hk0
    · exact le_rfl
    · exact scalarBregmanReal_nonneg hU (hz k) ⟨(hw k).1.lt_of_ne (Ne.symm hk0), (hw k).2⟩
  rw [vecBregman_def, vecBregmanReal_def]
  simp_rw [hterm]
  exact (ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hnn k).symm

/-- Definiteness of `vecBregman` on $\mathcal{P}_K \times \mathcal{P}_K$:
$D_U(z, w) = 0 \iff z = w$. -/
theorem vecBregman_eq_zero_iff {U : ℝ → ℝ} (hU : IsBregmanGen U) {K : ℕ}
    {z w : Fin K → ℝ} (hz : z ∈ probSimplex K) (hw : w ∈ probSimplex K) :
    vecBregman U z w = 0 ↔ z = w := by
  rw [vecBregman_def, Finset.sum_eq_zero_iff]
  refine ⟨fun h ↦ funext fun k ↦ ?_, fun h k _ ↦ by
    subst h; exact (scalarBregman_eq_zero_iff hU (mem_Icc_of_mem_probSimplex hz k)
      (mem_Icc_of_mem_probSimplex hz k)).mpr rfl⟩
  exact (scalarBregman_eq_zero_iff hU (mem_Icc_of_mem_probSimplex hz k)
    (mem_Icc_of_mem_probSimplex hw k)).mp (h k (Finset.mem_univ k))

/-- Matrix/plan Bregman divergence $D_U(P, Q) = \sum_{i, j} d_U(P_{ij}, Q_{ij})$, valued in
$[0, \infty]$. -/
@[expose] noncomputable def planBregman (U : ℝ → ℝ) {I J : ℕ}
    (P Q : Matrix (Fin I) (Fin J) ℝ) : ℝ≥0∞ :=
  ∑ i, ∑ j, scalarBregman U (P i j) (Q i j)

/-- Unfolding equation for `planBregman`. -/
theorem planBregman_def (U : ℝ → ℝ) {I J : ℕ} (P Q : Matrix (Fin I) (Fin J) ℝ) :
    planBregman U P Q = ∑ i, ∑ j, scalarBregman U (P i j) (Q i j) := rfl

/-- Real-valued plan Bregman divergence $D_U(P, Q) = \sum_{Q_{ij} \neq 0} d_U(P_{ij}, Q_{ij})$ when
$\mathrm{spt}(P) \subseteq \mathrm{spt}(Q)$. -/
@[expose] noncomputable def planBregmanReal (U : ℝ → ℝ) {I J : ℕ}
    (P Q : Matrix (Fin I) (Fin J) ℝ) : ℝ :=
  ∑ i, ∑ j, if Q i j = 0 then 0 else scalarBregmanReal U (P i j) (Q i j)

/-- Unfolding equation for `planBregmanReal`. -/
theorem planBregmanReal_def (U : ℝ → ℝ) {I J : ℕ} (P Q : Matrix (Fin I) (Fin J) ℝ) :
    planBregmanReal U P Q =
      ∑ i, ∑ j, if Q i j = 0 then 0 else scalarBregmanReal U (P i j) (Q i j) := rfl

/-- When $P, Q \in [0, 1]^{I \times J}$ satisfy $Q_{ij} = 0 \implies P_{ij} = 0$,
`planBregman U P Q = ENNReal.ofReal (planBregmanReal U P Q)`. -/
theorem planBregman_eq_ofReal_planBregmanReal {U : ℝ → ℝ} (hU : IsBregmanGen U)
    {I J : ℕ} {P Q : Matrix (Fin I) (Fin J) ℝ}
    (hP : ∀ i j, P i j ∈ Icc 0 1) (hQ : ∀ i j, Q i j ∈ Icc 0 1)
    (hsupp : ∀ i j, Q i j = 0 → P i j = 0) :
    planBregman U P Q = ENNReal.ofReal (planBregmanReal U P Q) := by
  have hterm : ∀ i j,
      scalarBregman U (P i j) (Q i j) =
        ENNReal.ofReal (if Q i j = 0 then 0 else scalarBregmanReal U (P i j) (Q i j)) := by
    intro i j
    rcases (hQ i j).1.eq_or_lt with hq0 | hqpos
    · have hq0' : Q i j = 0 := hq0.symm
      simp [hq0', hsupp i j hq0', scalarBregman_zero_zero]
    · simp [hqpos.ne', scalarBregman_of_pos hqpos]
  have hnn : ∀ i j,
      0 ≤ (if Q i j = 0 then 0 else scalarBregmanReal U (P i j) (Q i j)) := by
    intro i j; split_ifs with hq0
    · exact le_rfl
    · exact scalarBregmanReal_nonneg hU (hP i j) ⟨(hQ i j).1.lt_of_ne (Ne.symm hq0), (hQ i j).2⟩
  rw [planBregman_def, planBregmanReal_def]
  simp_rw [hterm, ← ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hnn _ j]
  exact (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hnn i j).symm

/-- For $x \in \mathcal{P}_I$, $y \in \mathcal{P}_J$, and $P \in \Pi(x, y)$,
`planBregman U P (prodPlan x y) = ENNReal.ofReal (planBregmanReal U P (prodPlan x y))`. -/
theorem planBregman_prodPlan_eq_ofReal {U : ℝ → ℝ} (hU : IsBregmanGen U) {I J : ℕ}
    {x : Fin I → ℝ} {y : Fin J → ℝ} (hx : x ∈ probSimplex I) (hy : y ∈ probSimplex J)
    {P : Matrix (Fin I) (Fin J) ℝ} (hP : P ∈ transportPlans x y) :
    planBregman U P (prodPlan x y) = ENNReal.ofReal (planBregmanReal U P (prodPlan x y)) :=
  planBregman_eq_ofReal_planBregmanReal hU
    (fun i j ↦ entry_mem_Icc_of_mem_transportPlans hx hP i j)
    (fun i j ↦ entry_mem_Icc_of_mem_transportPlans hx (prodPlan_mem_transportPlans hx hy) i j)
    fun _ _ hxy ↦ eq_zero_of_prodPlan_eq_zero hP hxy

/-- Nonnegativity of `planBregmanReal U P Q` when $P, Q \in [0, 1]^{I \times J}$. -/
theorem planBregmanReal_nonneg {U : ℝ → ℝ} (hU : IsBregmanGen U) {I J : ℕ}
    {P Q : Matrix (Fin I) (Fin J) ℝ} (hP : ∀ i j, P i j ∈ Icc 0 1)
    (hQ : ∀ i j, Q i j ∈ Icc 0 1) : 0 ≤ planBregmanReal U P Q :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
    split_ifs with hq0
    · exact le_rfl
    · exact scalarBregmanReal_nonneg hU (hP i j) ⟨(hQ i j).1.lt_of_ne (Ne.symm hq0), (hQ i j).2⟩

/-- Nonnegativity of `planBregmanReal U P (prodPlan x y)` for $P \in \Pi(x, y)$ when
$x \in \mathcal{P}_I$ and $y \in \mathcal{P}_J$. -/
theorem planBregmanReal_prodPlan_nonneg {U : ℝ → ℝ} (hU : IsBregmanGen U) {I J : ℕ}
    {x : Fin I → ℝ} {y : Fin J → ℝ} (hx : x ∈ probSimplex I) (hy : y ∈ probSimplex J)
    {P : Matrix (Fin I) (Fin J) ℝ} (hP : P ∈ transportPlans x y) :
    0 ≤ planBregmanReal U P (prodPlan x y) :=
  planBregmanReal_nonneg hU
    (fun i j ↦ entry_mem_Icc_of_mem_transportPlans hx hP i j)
    (fun i j ↦ entry_mem_Icc_of_mem_transportPlans hx (prodPlan_mem_transportPlans hx hy) i j)

/-- Continuity of `P ↦ planBregmanReal U P (prodPlan x y)` on $\Pi(x, y)$ for a Bregman generator
$U$. -/
theorem continuousOn_planBregmanReal {U : ℝ → ℝ} (hU : IsBregmanGen U) {I J : ℕ}
    (x : Fin I → ℝ) (y : Fin J → ℝ) (hx : x ∈ probSimplex I) :
    ContinuousOn (fun P ↦ planBregmanReal U P (prodPlan x y)) (transportPlans x y) := by
  refine continuousOn_finsetSum Finset.univ fun i _ ↦
    continuousOn_finsetSum Finset.univ fun j _ ↦ ?_
  by_cases hxy : prodPlan x y i j = 0
  · simp only [hxy, ↓reduceIte]; exact continuousOn_const
  · simp only [hxy, ↓reduceIte]
    exact (continuousOn_scalarBregmanReal_left hU (prodPlan x y i j)).comp
      ((continuous_apply j).comp (continuous_apply i)).continuousOn
      fun P hP ↦ entry_mem_Icc_of_mem_transportPlans hx hP i j

/-- Definiteness of `planBregmanReal U P (prodPlan x y)` for $P \in \Pi(x, y)$:
$D_U(P, x \otimes y) = 0 \iff P = x \otimes y$. -/
theorem planBregmanReal_prodPlan_eq_zero_iff {U : ℝ → ℝ} (hU : IsBregmanGen U) {I J : ℕ}
    {x : Fin I → ℝ} {y : Fin J → ℝ} (hx : x ∈ probSimplex I) (hy : y ∈ probSimplex J)
    {P : Matrix (Fin I) (Fin J) ℝ} (hP : P ∈ transportPlans x y) :
    planBregmanReal U P (prodPlan x y) = 0 ↔ P = prodPlan x y := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by
    subst h
    simp only [planBregmanReal_def, scalarBregmanReal_def, sub_self, zero_mul,
      ite_self, Finset.sum_const_zero]⟩
  have hxy_Icc : ∀ i j, prodPlan x y i j ∈ Icc 0 1 := fun i j ↦
    entry_mem_Icc_of_mem_transportPlans hx (prodPlan_mem_transportPlans hx hy) i j
  have hnn : ∀ i j,
      0 ≤ (if prodPlan x y i j = 0 then 0 else scalarBregmanReal U (P i j) (prodPlan x y i j)) :=
    fun i j ↦ by
      split_ifs with hxy0
      · exact le_rfl
      · exact scalarBregmanReal_nonneg hU (entry_mem_Icc_of_mem_transportPlans hx hP i j)
          ⟨(hxy_Icc i j).1.lt_of_ne (Ne.symm hxy0), (hxy_Icc i j).2⟩
  rw [planBregmanReal,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hnn i j] at h0
  ext i j
  have hij := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnn i j).mp
    (h0 i (Finset.mem_univ i)) j (Finset.mem_univ j)
  by_cases hxy0 : prodPlan x y i j = 0
  · rw [hxy0]; exact eq_zero_of_prodPlan_eq_zero hP hxy0
  · simp only [hxy0, ↓reduceIte] at hij
    exact (scalarBregmanReal_eq_zero_iff hU (entry_mem_Icc_of_mem_transportPlans hx hP i j)
      ⟨(hxy_Icc i j).1.lt_of_ne (Ne.symm hxy0), (hxy_Icc i j).2⟩).mp hij

/-- Strict convexity of `P ↦ planBregmanReal U P (prodPlan x y)` on $\Pi(x, y)$. -/
theorem strictConvexOn_planBregmanReal_prodPlan {U : ℝ → ℝ} (hU : IsBregmanGen U) {I J : ℕ}
    {x : Fin I → ℝ} (y : Fin J → ℝ) (hx : x ∈ probSimplex I) :
    StrictConvexOn ℝ (transportPlans x y) (fun P ↦ planBregmanReal U P (prodPlan x y)) := by
  refine ⟨convex_transportPlans x y, fun P hP Q hQ hPQ a b ha hb hab ↦ ?_⟩
  have hne_entry : ∃ i₀ j₀, P i₀ j₀ ≠ Q i₀ j₀ ∧ prodPlan x y i₀ j₀ ≠ 0 := by
    by_contra h; push Not at h; apply hPQ; ext i j
    by_cases hxy0 : prodPlan x y i j = 0
    · rw [eq_zero_of_prodPlan_eq_zero hP hxy0, eq_zero_of_prodPlan_eq_zero hQ hxy0]
    · exact by_contra fun hne ↦ hxy0 (h i j hne)
  obtain ⟨i₀, j₀, hne₀, hxy₀⟩ := hne_entry
  have hterm_le : ∀ i j,
      (if prodPlan x y i j = 0 then 0
        else scalarBregmanReal U (((a • P + b • Q) i j)) (prodPlan x y i j)) ≤
      a * (if prodPlan x y i j = 0 then 0 else scalarBregmanReal U (P i j) (prodPlan x y i j)) +
      b * (if prodPlan x y i j = 0 then 0 else scalarBregmanReal U (Q i j) (prodPlan x y i j)) := by
    intro i j; split_ifs with hxy0
    · simp
    · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have hc := (strictConvexOn_scalarBregmanReal_left hU (prodPlan x y i j)).convexOn.2
        (entry_mem_Icc_of_mem_transportPlans hx hP i j)
        (entry_mem_Icc_of_mem_transportPlans hx hQ i j) ha.le hb.le hab
      simpa [smul_eq_mul] using hc
  have hterm_lt :
      (if prodPlan x y i₀ j₀ = 0 then 0
        else scalarBregmanReal U (((a • P + b • Q) i₀ j₀)) (prodPlan x y i₀ j₀)) <
      a * (if prodPlan x y i₀ j₀ = 0 then 0
        else scalarBregmanReal U (P i₀ j₀) (prodPlan x y i₀ j₀)) +
      b * (if prodPlan x y i₀ j₀ = 0 then 0
        else scalarBregmanReal U (Q i₀ j₀) (prodPlan x y i₀ j₀)) := by
    simp only [hxy₀, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hsc := (strictConvexOn_scalarBregmanReal_left hU (prodPlan x y i₀ j₀)).2
      (entry_mem_Icc_of_mem_transportPlans hx hP i₀ j₀)
      (entry_mem_Icc_of_mem_transportPlans hx hQ i₀ j₀) hne₀ ha hb hab
    simpa [smul_eq_mul] using hsc
  simp only [planBregmanReal, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm_le i j)
    ⟨i₀, Finset.mem_univ i₀, Finset.sum_lt_sum (fun j _ ↦ hterm_le i₀ j)
      ⟨j₀, Finset.mem_univ j₀, hterm_lt⟩⟩

/-- Positive affine-normalization scaling of `planBregmanReal`: for $x \in \mathcal{P}_I$,
$y \in \mathcal{P}_J$, $D_{U_{l, \mu_0, \mu_1}}(P, x \otimes y) = l D_U(P, x \otimes y)$. -/
theorem planBregmanReal_affineGen {U : ℝ → ℝ} (hU : IsBregmanGen U) (l μ₀ μ₁ : ℝ) {I J : ℕ}
    {x : Fin I → ℝ} {y : Fin J → ℝ} (hx : x ∈ probSimplex I) (hy : y ∈ probSimplex J)
    (P : Matrix (Fin I) (Fin J) ℝ) :
    planBregmanReal (affineGen U l μ₀ μ₁) P (prodPlan x y) =
      l * planBregmanReal U P (prodPlan x y) := by
  simp only [planBregmanReal, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hxy0
  · simp
  · have hmem := entry_mem_Icc_of_mem_transportPlans hx (prodPlan_mem_transportPlans hx hy) i j
    exact scalarBregmanReal_affineGen hU l μ₀ μ₁ (P i j) ⟨hmem.1.lt_of_ne (Ne.symm hxy0), hmem.2⟩

/-- Real-valued Bregman radius $\mathfrak{D}_U(x, y) := \sup_{\Pi \in \Pi(x, y)} D_U(\Pi,
x \otimes y)$. -/
@[expose] noncomputable def bregmanRadius (U : ℝ → ℝ) {I J : ℕ}
    (x : Fin I → ℝ) (y : Fin J → ℝ) : ℝ :=
  sSup ((fun P ↦ planBregmanReal U P (prodPlan x y)) '' transportPlans x y)

/-- Unfolding equation for `bregmanRadius`. -/
theorem bregmanRadius_def (U : ℝ → ℝ) {I J : ℕ} (x : Fin I → ℝ) (y : Fin J → ℝ) :
    bregmanRadius U x y =
      sSup ((fun P ↦ planBregmanReal U P (prodPlan x y)) '' transportPlans x y) := rfl

/-- Boundedness from above of $\{D_U(\Pi, x \otimes y) \mid \Pi \in \Pi(x, y)\}$ for
$x \in \mathcal{P}_I$ and $y \in \mathcal{P}_J$. -/
theorem bddAbove_planBregmanReal_image {U : ℝ → ℝ} (hU : IsBregmanGen U) {I J : ℕ}
    {x : Fin I → ℝ} (y : Fin J → ℝ) (hx : x ∈ probSimplex I) :
    BddAbove ((fun P ↦ planBregmanReal U P (prodPlan x y)) '' transportPlans x y) :=
  ((isCompact_transportPlans x y).image_of_continuousOn
    (continuousOn_planBregmanReal hU x y hx)).bddAbove

/-- Pointwise upper bound $D_U(P, x \otimes y) \le \mathfrak{D}_U(x, y)$ for all
$P \in \Pi(x, y)$. -/
theorem planBregmanReal_le_bregmanRadius {U : ℝ → ℝ} (hU : IsBregmanGen U) {I J : ℕ}
    {x : Fin I → ℝ} {y : Fin J → ℝ} (hx : x ∈ probSimplex I)
    {P : Matrix (Fin I) (Fin J) ℝ} (hP : P ∈ transportPlans x y) :
    planBregmanReal U P (prodPlan x y) ≤ bregmanRadius U x y :=
  le_csSup (bddAbove_planBregmanReal_image hU y hx) ⟨P, hP, rfl⟩

/-- Nonnegativity of `bregmanRadius U x y` for probability marginals $x \in \mathcal{P}_I$ and
$y \in \mathcal{P}_J$. -/
theorem bregmanRadius_nonneg {U : ℝ → ℝ} (hU : IsBregmanGen U) {I J : ℕ}
    {x : Fin I → ℝ} {y : Fin J → ℝ} (hx : x ∈ probSimplex I) (hy : y ∈ probSimplex J) :
    0 ≤ bregmanRadius U x y := by
  have hmem := prodPlan_mem_transportPlans hx hy
  have hle := planBregmanReal_le_bregmanRadius hU hx hmem
  have h0 : planBregmanReal U (prodPlan x y) (prodPlan x y) = 0 :=
    (planBregmanReal_prodPlan_eq_zero_iff hU hx hy hmem).mpr rfl
  linarith

/-- Strict positivity of `bregmanRadius U x y` under `IsNontrivialTransport C x y` for probability
marginals $x \in \mathcal{P}_I$ and $y \in \mathcal{P}_J$. -/
theorem bregmanRadius_pos {U : ℝ → ℝ} (hU : IsBregmanGen U) {I J : ℕ}
    {C : Matrix (Fin I) (Fin J) ℝ} {x : Fin I → ℝ} {y : Fin J → ℝ}
    (hx : x ∈ probSimplex I) (hy : y ∈ probSimplex J) (hxy : IsNontrivialTransport C x y) :
    0 < bregmanRadius U x y := by
  obtain ⟨P, hP, hne⟩ := exists_mem_transportPlans_ne_prodPlan hx hy hxy
  have hnn := planBregmanReal_prodPlan_nonneg hU hx hy hP
  have hne0 : planBregmanReal U P (prodPlan x y) ≠ 0 := by
    intro h0; exact hne ((planBregmanReal_prodPlan_eq_zero_iff hU hx hy hP).mp h0)
  exact (hnn.lt_of_ne (Ne.symm hne0)).trans_le (planBregmanReal_le_bregmanRadius hU hx hP)

/-- Affine-generator scaling law for `bregmanRadius`: for $l > 0$,
$\mathfrak{D}_{U_{l, \mu_0, \mu_1}}(x, y) = l \mathfrak{D}_U(x, y)$. -/
theorem bregmanRadius_affineGen {U : ℝ → ℝ} (hU : IsBregmanGen U) {l : ℝ} (hl : 0 < l)
    (μ₀ μ₁ : ℝ) {I J : ℕ} {x : Fin I → ℝ} {y : Fin J → ℝ}
    (hx : x ∈ probSimplex I) (hy : y ∈ probSimplex J) :
    bregmanRadius (affineGen U l μ₀ μ₁) x y = l * bregmanRadius U x y := by
  have himg : (fun P ↦ planBregmanReal (affineGen U l μ₀ μ₁) P (prodPlan x y)) ''
        transportPlans x y =
      (fun t ↦ l * t) ''
        ((fun P ↦ planBregmanReal U P (prodPlan x y)) '' transportPlans x y) := by
    ext t; simp only [mem_image, exists_exists_and_eq_and]
    refine exists_congr fun P ↦ and_congr_right fun _ ↦ ?_
    rw [planBregmanReal_affineGen hU l μ₀ μ₁ hx hy P, eq_comm]
  have hne : ((fun P ↦ planBregmanReal U P (prodPlan x y)) '' transportPlans x y).Nonempty :=
    ⟨_, ⟨prodPlan x y, prodPlan_mem_transportPlans hx hy, rfl⟩⟩
  have hbdd := bddAbove_planBregmanReal_image hU y hx
  have hbdd' : BddAbove ((fun t ↦ l * t) ''
      ((fun P ↦ planBregmanReal U P (prodPlan x y)) '' transportPlans x y)) := by
    rcases hbdd with ⟨M, hM⟩
    exact ⟨l * M, by rintro _ ⟨t, ht, rfl⟩; exact mul_le_mul_of_nonneg_left (hM ht) hl.le⟩
  rw [bregmanRadius, himg]
  refine le_antisymm (csSup_le (hne.image _) ?_) ?_
  · rintro _ ⟨t, ht, rfl⟩; exact mul_le_mul_of_nonneg_left (le_csSup hbdd ht) hl.le
  · have hle : bregmanRadius U x y ≤
        l⁻¹ * sSup ((fun t ↦ l * t) ''
          ((fun P ↦ planBregmanReal U P (prodPlan x y)) '' transportPlans x y)) := by
      refine csSup_le hne fun t ht ↦ ?_
      have ht' := le_csSup hbdd' (mem_image_of_mem (fun s ↦ l * s) ht)
      rw [inv_mul_eq_div, le_div_iff₀' hl]; linarith
    rw [inv_mul_eq_div, le_div_iff₀' hl] at hle; linarith

/-! ### 2. Regularized Objective, Unique Minimizer, and Zero-Temperature Limit -/

/-- The Bregman-regularized optimal transport objective
$\langle C, P \rangle + \varepsilon D_U(P, x \otimes y)$. -/
@[expose] noncomputable def regObjective (U : ℝ → ℝ) {I J : ℕ} (C : Matrix (Fin I) (Fin J) ℝ)
    (x : Fin I → ℝ) (y : Fin J → ℝ) (ε : ℝ) (P : Matrix (Fin I) (Fin J) ℝ) : ℝ :=
  transportCost C P + ε * planBregmanReal U P (prodPlan x y)

/-- Unfolding equation for `regObjective`. -/
theorem regObjective_def (U : ℝ → ℝ) {I J : ℕ} (C : Matrix (Fin I) (Fin J) ℝ)
    (x : Fin I → ℝ) (y : Fin J → ℝ) (ε : ℝ) (P : Matrix (Fin I) (Fin J) ℝ) :
    regObjective U C x y ε P = transportCost C P + ε * planBregmanReal U P (prodPlan x y) := rfl

/-- Continuity of `regObjective U C x y ε` on $\Pi(x, y)$. -/
theorem continuousOn_regObjective {U : ℝ → ℝ} (hU : IsBregmanGen U) {I J : ℕ}
    (C : Matrix (Fin I) (Fin J) ℝ) {x : Fin I → ℝ} (y : Fin J → ℝ) (hx : x ∈ probSimplex I)
    (ε : ℝ) : ContinuousOn (regObjective U C x y ε) (transportPlans x y) :=
  (continuous_transportCost C).continuousOn.add
    (continuousOn_const.mul (continuousOn_planBregmanReal hU x y hx))

/-- Strict convexity of `regObjective U C x y ε` on $\Pi(x, y)$ for $\varepsilon > 0$. -/
theorem strictConvexOn_regObjective {U : ℝ → ℝ} (hU : IsBregmanGen U) {I J : ℕ}
    (C : Matrix (Fin I) (Fin J) ℝ) {x : Fin I → ℝ} (y : Fin J → ℝ)
    (hx : x ∈ probSimplex I) {ε : ℝ} (hε : 0 < ε) :
    StrictConvexOn ℝ (transportPlans x y) (regObjective U C x y ε) := by
  refine ⟨convex_transportPlans x y, fun P hP Q hQ hPQ a b ha hb hab ↦ ?_⟩
  have hsc := (strictConvexOn_planBregmanReal_prodPlan hU y hx).2 hP hQ hPQ ha hb hab
  have hlin : transportCost C (a • P + b • Q) =
      a * transportCost C P + b * transportCost C Q := by
    rw [transportCost_add, transportCost_smul, transportCost_smul]
  simp only [regObjective, smul_eq_mul] at hsc ⊢
  rw [hlin]; nlinarith

/-- Existence and uniqueness of the minimizer of `regObjective U C x y ε` over $\Pi(x, y)$ for
$\varepsilon > 0$, $x \in \mathcal{P}_I$, and $y \in \mathcal{P}_J$. -/
theorem existsUnique_isMinOn_regObjective {U : ℝ → ℝ} (hU : IsBregmanGen U) {I J : ℕ}
    (C : Matrix (Fin I) (Fin J) ℝ) {x : Fin I → ℝ} {y : Fin J → ℝ}
    (hx : x ∈ probSimplex I) (hy : y ∈ probSimplex J) {ε : ℝ} (hε : 0 < ε) :
    ∃! P, P ∈ transportPlans x y ∧ IsMinOn (regObjective U C x y ε) (transportPlans x y) P := by
  obtain ⟨P, hP, hmin⟩ := (isCompact_transportPlans x y).exists_isMinOn
    (transportPlans_nonempty hx hy) (continuousOn_regObjective hU C y hx ε)
  refine ⟨P, ⟨hP, hmin⟩, fun Q ⟨hQ, hminQ⟩ ↦ ?_⟩
  by_contra hQP
  let M := (1 / 2 : ℝ) • Q + (1 / 2 : ℝ) • P
  have hM : M ∈ transportPlans x y :=
    convex_transportPlans x y hQ hP (by norm_num) (by norm_num) (by norm_num)
  have hlt := (strictConvexOn_regObjective hU C y hx hε).2 hQ hP hQP
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hle_Q := isMinOn_iff.mp hminQ M hM
  have hle_P := isMinOn_iff.mp hmin Q hQ
  simp only [smul_eq_mul] at hlt
  linarith

/-- The unique Bregman-regularized optimal transport plan $\Pi^U(C, x, y, \varepsilon)$ minimizing
`regObjective U C x y ε` over $\Pi(x, y)$. -/
noncomputable def regPlan (U : ℝ → ℝ) {I J : ℕ} (C : Matrix (Fin I) (Fin J) ℝ)
    (x : Fin I → ℝ) (y : Fin J → ℝ) (ε : ℝ) : Matrix (Fin I) (Fin J) ℝ := by
  classical
  exact if h : ∃ P ∈ transportPlans x y, IsMinOn (regObjective U C x y ε) (transportPlans x y) P
    then Classical.choose h else 0

/-- Feasibility of `regPlan U C x y ε` in $\Pi(x, y)$. -/
theorem regPlan_mem_transportPlans {U : ℝ → ℝ} (hU : IsBregmanGen U) {I J : ℕ}
    (C : Matrix (Fin I) (Fin J) ℝ) {x : Fin I → ℝ} {y : Fin J → ℝ}
    (hx : x ∈ probSimplex I) (hy : y ∈ probSimplex J) {ε : ℝ} (hε : 0 < ε) :
    regPlan U C x y ε ∈ transportPlans x y := by
  classical
  obtain ⟨P, ⟨hP, hmin⟩, _⟩ := existsUnique_isMinOn_regObjective hU C hx hy hε
  have hex : ∃ Q ∈ transportPlans x y, IsMinOn (regObjective U C x y ε) (transportPlans x y) Q :=
    ⟨P, hP, hmin⟩
  rw [regPlan, dite_eq_left hex]
  exact (Classical.choose_spec hex).1

/-- Minimality of `regPlan U C x y ε` for `regObjective U C x y ε` over $\Pi(x, y)$. -/
theorem isMinOn_regPlan {U : ℝ → ℝ} (hU : IsBregmanGen U) {I J : ℕ}
    (C : Matrix (Fin I) (Fin J) ℝ) {x : Fin I → ℝ} {y : Fin J → ℝ}
    (hx : x ∈ probSimplex I) (hy : y ∈ probSimplex J) {ε : ℝ} (hε : 0 < ε) :
    IsMinOn (regObjective U C x y ε) (transportPlans x y) (regPlan U C x y ε) := by
  classical
  obtain ⟨P, ⟨hP, hmin⟩, _⟩ := existsUnique_isMinOn_regObjective hU C hx hy hε
  have hex : ∃ Q ∈ transportPlans x y, IsMinOn (regObjective U C x y ε) (transportPlans x y) Q :=
    ⟨P, hP, hmin⟩
  rw [regPlan, dite_eq_left hex]
  exact (Classical.choose_spec hex).2

/-- Any feasible minimizer of `regObjective U C x y ε` equals `regPlan U C x y ε`. -/
theorem regPlan_eq_of_isMinOn {U : ℝ → ℝ} (hU : IsBregmanGen U) {I J : ℕ}
    (C : Matrix (Fin I) (Fin J) ℝ) {x : Fin I → ℝ} {y : Fin J → ℝ}
    (hx : x ∈ probSimplex I) (hy : y ∈ probSimplex J) {ε : ℝ} (hε : 0 < ε)
    {P : Matrix (Fin I) (Fin J) ℝ} (hP : P ∈ transportPlans x y)
    (hmin : IsMinOn (regObjective U C x y ε) (transportPlans x y) P) :
    regPlan U C x y ε = P := by
  obtain ⟨_, _, huniq⟩ := existsUnique_isMinOn_regObjective hU C hx hy hε
  exact (huniq _ ⟨regPlan_mem_transportPlans hU C hx hy hε, isMinOn_regPlan hU C hx hy hε⟩).trans
    (huniq _ ⟨hP, hmin⟩).symm

/-- Affine-generator covariance: for $l > 0$,
$\Pi^{U_{l, \mu_0, \mu_1}}(C, x, y, \varepsilon) = \Pi^U(C, x, y, l \varepsilon)$. -/
theorem regPlan_affineGen {U : ℝ → ℝ} (hU : IsBregmanGen U) {l : ℝ} (hl : 0 < l)
    (μ₀ μ₁ : ℝ) {I J : ℕ} (C : Matrix (Fin I) (Fin J) ℝ) {x : Fin I → ℝ} {y : Fin J → ℝ}
    (hx : x ∈ probSimplex I) (hy : y ∈ probSimplex J) {ε : ℝ} (hε : 0 < ε) :
    regPlan (affineGen U l μ₀ μ₁) C x y ε = regPlan U C x y (l * ε) := by
  refine regPlan_eq_of_isMinOn (hU.affineGen hl μ₀ μ₁) C hx hy hε
    (regPlan_mem_transportPlans hU C hx hy (mul_pos hl hε)) (isMinOn_iff.mpr fun Q hQ ↦ ?_)
  have hobj : ∀ P, regObjective (affineGen U l μ₀ μ₁) C x y ε P =
      regObjective U C x y (l * ε) P := fun P ↦ by
    simp only [regObjective, planBregmanReal_affineGen hU l μ₀ μ₁ hx hy P]; ring
  rw [hobj, hobj]
  exact isMinOn_iff.mp (isMinOn_regPlan hU C hx hy (mul_pos hl hε)) Q hQ

/-- Cost-rescaling covariance: $\Pi^U(\lambda C, x, y, \lambda \varepsilon) = \Pi^U(C, x, y,
\varepsilon)$ for $\lambda > 0$. -/
theorem regPlan_smul_cost {U : ℝ → ℝ} (hU : IsBregmanGen U) {lam : ℝ} (hlam : 0 < lam)
    {I J : ℕ} (C : Matrix (Fin I) (Fin J) ℝ) {x : Fin I → ℝ} {y : Fin J → ℝ}
    (hx : x ∈ probSimplex I) (hy : y ∈ probSimplex J) {ε : ℝ} (hε : 0 < ε) :
    regPlan U (lam • C) x y (lam * ε) = regPlan U C x y ε := by
  refine regPlan_eq_of_isMinOn hU (lam • C) hx hy (mul_pos hlam hε)
    (regPlan_mem_transportPlans hU C hx hy hε) (isMinOn_iff.mpr fun Q hQ ↦ ?_)
  have hobj : ∀ P, regObjective U (lam • C) x y (lam * ε) P = lam * regObjective U C x y ε P :=
    fun P ↦ by simp only [regObjective, transportCost_smul_left]; ring
  rw [hobj, hobj]
  exact mul_le_mul_of_nonneg_left (isMinOn_iff.mp (isMinOn_regPlan hU C hx hy hε) Q hQ) hlam.le

/-- Basic energy inequality for any optimal plan $P^\ast$:
$\langle C, \Pi^U(\omega) \rangle - \langle C, P^\ast \rangle \le \varepsilon (D_U(P^\ast,
x \otimes y) - D_U(\Pi^U(\omega), x \otimes y)) \le \varepsilon D_U(P^\ast, x \otimes y)$. -/
theorem regPlan_cost_sub_le {U : ℝ → ℝ} (hU : IsBregmanGen U) {I J : ℕ}
    (C : Matrix (Fin I) (Fin J) ℝ) {x : Fin I → ℝ} {y : Fin J → ℝ}
    (hx : x ∈ probSimplex I) (hy : y ∈ probSimplex J) {ε : ℝ} (hε : 0 < ε)
    {P_opt : Matrix (Fin I) (Fin J) ℝ} (hP_opt : P_opt ∈ optimalPlans C x y) :
    transportCost C (regPlan U C x y ε) - transportCost C P_opt ≤
      ε * (planBregmanReal U P_opt (prodPlan x y) -
        planBregmanReal U (regPlan U C x y ε) (prodPlan x y)) ∧
    transportCost C (regPlan U C x y ε) - transportCost C P_opt ≤
      ε * planBregmanReal U P_opt (prodPlan x y) := by
  have hmin := isMinOn_iff.mp (isMinOn_regPlan hU C hx hy hε) P_opt hP_opt.1
  simp only [regObjective] at hmin
  have hnn := planBregmanReal_prodPlan_nonneg hU hx hy (regPlan_mem_transportPlans hU C hx hy hε)
  refine ⟨by linarith, ?_⟩
  nlinarith

/-- Convergence of the regularized transport cost to the optimal cost as $\varepsilon \downarrow 0$:
$\lim_{\varepsilon \downarrow 0} \langle C, \Pi^U(C, x, y, \varepsilon) \rangle =
\inf_{\Pi \in \Pi(x, y)} \langle C, \Pi \rangle$. -/
theorem tendsto_regObjective_cost {U : ℝ → ℝ} (hU : IsBregmanGen U) {I J : ℕ}
    (C : Matrix (Fin I) (Fin J) ℝ) {x : Fin I → ℝ} {y : Fin J → ℝ}
    (hx : x ∈ probSimplex I) (hy : y ∈ probSimplex J) :
    Tendsto (fun ε ↦ transportCost C (regPlan U C x y ε)) (𝓝[>] 0)
      (𝓝 (optimalValue C x y)) := by
  obtain ⟨P_opt, hP_opt⟩ := optimalPlans_nonempty_of_mem_probSimplex C hx hy
  have hopt := (mem_optimalPlans_iff_transportCost_eq.mp hP_opt).2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa [hopt] using ((continuous_id.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds).mul_const (planBregmanReal U P_opt (prodPlan x y))
      |>.add_const (optimalValue C x y))
    (Eventually.mono self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦
      optimalValue_le_transportCost (regPlan_mem_transportPlans hU C hx hy hε))
    (Eventually.mono self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ by
      linarith [(regPlan_cost_sub_le hU C hx hy hε hP_opt).2, hopt])

/-- Existence and uniqueness of the minimal-Bregman-divergence optimal transport plan
$\Pi^U(C, x, y, 0)$ over $\mathrm{argmin}_{\Pi \in \Pi(x, y)} \langle C, \Pi \rangle$. -/
theorem existsUnique_isMinOn_optimalPlans {U : ℝ → ℝ} (hU : IsBregmanGen U) {I J : ℕ}
    (C : Matrix (Fin I) (Fin J) ℝ) {x : Fin I → ℝ} {y : Fin J → ℝ}
    (hx : x ∈ probSimplex I) (hy : y ∈ probSimplex J) :
    ∃! P₀, P₀ ∈ optimalPlans C x y ∧
      IsMinOn (fun P ↦ planBregmanReal U P (prodPlan x y)) (optimalPlans C x y) P₀ := by
  obtain ⟨P₀, hP₀, hmin⟩ := (isCompact_optimalPlans C x y).exists_isMinOn
    (optimalPlans_nonempty_of_mem_probSimplex C hx hy)
    ((continuousOn_planBregmanReal hU x y hx).mono (optimalPlans_subset_transportPlans C x y))
  refine ⟨P₀, ⟨hP₀, hmin⟩, fun Q ⟨hQ, hminQ⟩ ↦ ?_⟩
  by_contra hQP
  let M := (1 / 2 : ℝ) • Q + (1 / 2 : ℝ) • P₀
  have hM : M ∈ optimalPlans C x y :=
    convex_optimalPlans C x y hQ hP₀ (by norm_num) (by norm_num) (by norm_num)
  have hlt := (strictConvexOn_planBregmanReal_prodPlan hU y hx).2 hQ.1 hP₀.1 hQP
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hle_Q := isMinOn_iff.mp hminQ M hM
  have hle_P := isMinOn_iff.mp hmin Q hQ
  simp only [smul_eq_mul] at hlt
  linarith

/-- The zero-temperature limit plan $\Pi^U(C, x, y, 0)$, defined as the unique minimizer of
$D_U(\cdot, x \otimes y)$ over $\mathrm{argmin}_{\Pi \in \Pi(x, y)} \langle C, \Pi \rangle$. -/
noncomputable def regPlanZero (U : ℝ → ℝ) {I J : ℕ} (C : Matrix (Fin I) (Fin J) ℝ)
    (x : Fin I → ℝ) (y : Fin J → ℝ) : Matrix (Fin I) (Fin J) ℝ := by
  classical
  exact if h : ∃ P₀ ∈ optimalPlans C x y,
      IsMinOn (fun P ↦ planBregmanReal U P (prodPlan x y)) (optimalPlans C x y) P₀
    then Classical.choose h else 0

/-- Characterization of `regPlanZero U C x y` as the unique Bregman projection on optimal plans. -/
theorem regPlanZero_spec {U : ℝ → ℝ} (hU : IsBregmanGen U) {I J : ℕ}
    (C : Matrix (Fin I) (Fin J) ℝ) {x : Fin I → ℝ} {y : Fin J → ℝ}
    (hx : x ∈ probSimplex I) (hy : y ∈ probSimplex J) :
    regPlanZero U C x y ∈ optimalPlans C x y ∧
      IsMinOn (fun P ↦ planBregmanReal U P (prodPlan x y)) (optimalPlans C x y)
        (regPlanZero U C x y) := by
  classical
  obtain ⟨P₀, ⟨hP₀, hmin⟩, _⟩ := existsUnique_isMinOn_optimalPlans hU C hx hy
  have hex : ∃ Q ∈ optimalPlans C x y,
      IsMinOn (fun P ↦ planBregmanReal U P (prodPlan x y)) (optimalPlans C x y) Q :=
    ⟨P₀, hP₀, hmin⟩
  rw [regPlanZero, dite_eq_left hex]
  exact Classical.choose_spec hex

/-- Zero-temperature convergence $\lim_{\varepsilon \downarrow 0} \Pi^U(C, x, y, \varepsilon) =
\Pi^U(C, x, y, 0)$ in $\mathbb{R}^{I \times J}$. -/
theorem tendsto_regPlan_zero {U : ℝ → ℝ} (hU : IsBregmanGen U) {I J : ℕ}
    (C : Matrix (Fin I) (Fin J) ℝ) {x : Fin I → ℝ} {y : Fin J → ℝ}
    (hx : x ∈ probSimplex I) (hy : y ∈ probSimplex J) :
    Tendsto (fun ε ↦ regPlan U C x y ε) (𝓝[>] 0) (𝓝 (regPlanZero U C x y)) := by
  obtain ⟨hP₀_opt, hP₀_min⟩ := regPlanZero_spec hU C hx hy
  set P₀ := regPlanZero U C x y
  refine (isCompact_transportPlans x y).tendsto_nhds_of_unique_mapClusterPt ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact regPlan_mem_transportPlans hU C hx hy hε
  intro Q hQ_mem hQ_cl
  have hQ_opt : Q ∈ optimalPlans C x y := by
    rw [mem_optimalPlans_iff_transportCost_eq]
    refine ⟨hQ_mem, ?_⟩
    have h1 : Tendsto (fun ε ↦ transportCost C (regPlan U C x y ε))
        (comap (regPlan U C x y) (𝓝 Q) ⊓ 𝓝[>] 0) (𝓝 (transportCost C Q)) :=
      ((continuous_transportCost C).continuousAt.tendsto.comp tendsto_comap).mono_left inf_le_left
    have h2 : Tendsto (fun ε ↦ transportCost C (regPlan U C x y ε))
        (comap (regPlan U C x y) (𝓝 Q) ⊓ 𝓝[>] 0) (𝓝 (optimalValue C x y)) :=
      (tendsto_regObjective_cost hU C hx hy).mono_left inf_le_right
    have : NeBot (comap (regPlan U C x y) (𝓝 Q) ⊓ 𝓝[>] 0) :=
      Filter.neBot_inf_comap_iff_map'.mpr hQ_cl.neBot
    exact tendsto_nhds_unique h1 h2
  have hD_le : planBregmanReal U Q (prodPlan x y) ≤ planBregmanReal U P₀ (prodPlan x y) := by
    have hD_eps : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        planBregmanReal U (regPlan U C x y ε) (prodPlan x y) ≤
          planBregmanReal U P₀ (prodPlan x y) := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      have hsub := (regPlan_cost_sub_le hU C hx hy hε hP₀_opt).1
      have hopt_le : 0 ≤ transportCost C (regPlan U C x y ε) - transportCost C P₀ := by
        rw [(mem_optimalPlans_iff_transportCost_eq.mp hP₀_opt).2]
        exact sub_nonneg.mpr (optimalValue_le_transportCost
          (regPlan_mem_transportPlans hU C hx hy hε))
      nlinarith
    have hD_lim : Tendsto (fun P ↦ planBregmanReal U P (prodPlan x y))
        (𝓝 Q ⊓ map (regPlan U C x y) (𝓝[>] 0))
        (𝓝 (planBregmanReal U Q (prodPlan x y))) := by
      have hc := (continuousOn_planBregmanReal hU x y hx Q hQ_mem).tendsto
      refine hc.mono_left (le_inf inf_le_left ?_)
      rw [le_principal_iff]
      refine Filter.mem_inf_of_right ?_
      change ∀ᶠ ε in 𝓝[>] (0 : ℝ), regPlan U C x y ε ∈ transportPlans x y
      exact Eventually.mono self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦
        regPlan_mem_transportPlans hU C hx hy hε
    have hD_ev : ∀ᶠ P in 𝓝 Q ⊓ map (regPlan U C x y) (𝓝[>] 0),
        planBregmanReal U P (prodPlan x y) ≤ planBregmanReal U P₀ (prodPlan x y) :=
      Filter.Eventually.filter_mono inf_le_right (Filter.eventually_map.mpr hD_eps)
    have : NeBot (𝓝 Q ⊓ map (regPlan U C x y) (𝓝[>] 0)) := hQ_cl.neBot
    exact le_of_tendsto hD_lim hD_ev
  obtain ⟨_, _, huniq⟩ := existsUnique_isMinOn_optimalPlans hU C hx hy
  have hQ_min : IsMinOn (fun P ↦ planBregmanReal U P (prodPlan x y)) (optimalPlans C x y) Q :=
    isMinOn_iff.mpr fun R hR ↦ hD_le.trans (isMinOn_iff.mp hP₀_min R hR)
  exact (huniq Q ⟨hQ_opt, hQ_min⟩).trans (huniq P₀ ⟨hP₀_opt, hP₀_min⟩).symm

/-! ### 3. Relative-Interior Characterization ($U'(0) = -\infty$ Equivalence) -/

/-- For a feasible plan $P \in \Pi(x, y)$, $P$ lies in the intrinsic interior of $\Pi(x, y)$ iff
$P_{ij} > 0$ for every $(i, j) \in \mathrm{spt}(x) \times \mathrm{spt}(y)$ (equivalently,
$\mathrm{spt}(P) = \mathrm{spt}(x \otimes y)$). -/
theorem mem_intrinsicInterior_transportPlans_iff {I J : ℕ} {x : Fin I → ℝ} {y : Fin J → ℝ}
    (hx : x ∈ probSimplex I) (hy : y ∈ probSimplex J) {P : Matrix (Fin I) (Fin J) ℝ}
    (hP : P ∈ transportPlans x y) :
    P ∈ intrinsicInterior ℝ (transportPlans x y) ↔
      ∀ i j, 0 < prodPlan x y i j → 0 < P i j := by
  constructor
  · intro hPi i j hxy
    have hmem_pi : prodPlan x y ∈ transportPlans x y := prodPlan_mem_transportPlans hx hy
    have hPi' := (TauCeti.mem_intrinsicInterior_iff_eventually.mp hPi).2
    have hcont : Continuous fun t : ℝ ↦ P + t • (prodPlan x y - P) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have haff : ∀ t : ℝ,
        P + t • (prodPlan x y - P) ∈ affineSpan ℝ (transportPlans x y) := fun t ↦ by
      have ht : P + t • (prodPlan x y - P) = AffineMap.lineMap P (prodPlan x y) t := by
        ext i j; simp [AffineMap.lineMap_apply_module]; ring
      rw [ht]
      exact AffineMap.lineMap_mem t (subset_affineSpan ℝ _ hP) (subset_affineSpan ℝ _ hmem_pi)
    have hev : ∀ᶠ t : ℝ in 𝓝 0, P + t • (prodPlan x y - P) ∈ transportPlans x y := by
      have ht0 : P + (0 : ℝ) • (prodPlan x y - P) = P := by simp
      have h_ev := (hcont.continuousAt (x := (0 : ℝ))).tendsto.eventually (ht0 ▸ hPi')
      filter_upwards [h_ev] with t ht
      exact ht (haff t)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδpos, hδ⟩ := hev
    let t : ℝ := -min (δ / 2) (1 / 2)
    have hmin_pos : 0 < min (δ / 2) (1 / 2 : ℝ) := lt_min (half_pos hδpos) (by norm_num)
    have ht_norm : dist t 0 < δ := by
      simp only [Real.dist_eq, sub_zero, abs_neg, t, abs_of_pos hmin_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδpos)
    have htneg : t < 0 := by simp [t, hδpos]
    have htmem := hδ ht_norm
    by_contra hP0
    have hPe0 : P i j = 0 := le_antisymm (not_lt.mp hP0) (hP.1 i j)
    have hneg_entry : 0 ≤ (P + t • (prodPlan x y - P)) i j := htmem.1 i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, hPe0,
      sub_zero, zero_add] at hneg_entry
    nlinarith
  · intro hpos
    rw [TauCeti.mem_intrinsicInterior_iff_eventually]
    refine ⟨subset_affineSpan ℝ _ hP, ?_⟩
    let S := (Finset.univ : Finset (Fin I × Fin J)).filter fun p ↦ 0 < prodPlan x y p.1 p.2
    let δ : ℝ := if hS : S.Nonempty then S.inf' hS (fun p ↦ P p.1 p.2) else 1
    have hδ_pos : 0 < δ := by
      dsimp only [δ]; split_ifs with hS
      · exact (Finset.lt_inf'_iff hS).mpr fun p hp ↦ hpos p.1 p.2 (Finset.mem_filter.mp hp).2
      · exact one_pos
    let U_op : Set (Matrix (Fin I) (Fin J) ℝ) :=
      {Q | ∀ p ∈ S, P p.1 p.2 - δ < Q p.1 p.2}
    have hU_open : IsOpen U_op := by
      have : U_op = ⋂ p ∈ S, {Q : Matrix (Fin I) (Fin J) ℝ | P p.1 p.2 - δ < Q p.1 p.2} := by
        ext Q; simp [U_op]
      rw [this]
      exact isOpen_biInter_finset fun p _ ↦
        isOpen_lt continuous_const ((continuous_apply p.2).comp (continuous_apply p.1))
    filter_upwards [hU_open.mem_nhds fun p _ ↦ sub_lt_self _ hδ_pos] with Q hQU hQspan
    let dir : Submodule ℝ (Matrix (Fin I) (Fin J) ℝ) :=
      { carrier := {M | (∀ i j, prodPlan x y i j = 0 → M i j = 0) ∧
            (∀ i, ∑ j, M i j = 0) ∧ (∀ j, ∑ i, M i j = 0)}
        add_mem' := fun {A B} hA hB ↦ ⟨fun i j hxy ↦ by simp [hA.1 i j hxy, hB.1 i j hxy],
          fun i ↦ by simp [Finset.sum_add_distrib, hA.2.1 i, hB.2.1 i],
          fun j ↦ by simp [Finset.sum_add_distrib, hA.2.2 j, hB.2.2 j]⟩
        zero_mem' := ⟨fun _ _ _ ↦ rfl, fun _ ↦ by simp, fun _ ↦ by simp⟩
        smul_mem' := fun c {A} hA ↦ ⟨fun i j hxy ↦ by simp [hA.1 i j hxy],
          fun i ↦ by simp [← Finset.mul_sum, hA.2.1 i],
          fun j ↦ by simp [← Finset.mul_sum, hA.2.2 j]⟩ }
    have hmem_pi : prodPlan x y ∈ transportPlans x y := prodPlan_mem_transportPlans hx hy
    have haff : affineSpan ℝ (transportPlans x y) ≤ AffineSubspace.mk' (prodPlan x y) dir := by
      refine affineSpan_le.mpr fun M hM ↦ ?_
      change M ∈ AffineSubspace.mk' (prodPlan x y) dir
      rw [AffineSubspace.mem_mk', vsub_eq_sub]
      refine ⟨fun i j hxy ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
      · rw [Matrix.sub_apply, eq_zero_of_prodPlan_eq_zero hM hxy, hxy, sub_self]
      · simp only [Matrix.sub_apply, Finset.sum_sub_distrib]
        rw [hM.2.1 i, hmem_pi.2.1 i, sub_self]
      · simp only [Matrix.sub_apply, Finset.sum_sub_distrib]
        rw [hM.2.2 j, hmem_pi.2.2 j, sub_self]
    have hQprop : Q ∈ AffineSubspace.mk' (prodPlan x y) dir := haff hQspan
    rw [AffineSubspace.mem_mk', vsub_eq_sub] at hQprop
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · by_cases hxy0 : prodPlan x y i j = 0
      · have := hQprop.1 i j hxy0
        simp only [Matrix.sub_apply, hxy0, sub_zero] at this
        rw [this]
      · have hpS : (i, j) ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (mul_nonneg (hx.1 i) (hy.1 j)).lt_of_ne' hxy0⟩
        have hmin : δ ≤ P i j := by
          dsimp only [δ]; rw [dite_eq_left ⟨(i, j), hpS⟩]
          exact Finset.inf'_le _ hpS
        linarith [hQU (i, j) hpS]
    · have hi := hQprop.2.1 i
      simp only [Matrix.sub_apply, Finset.sum_sub_distrib, hmem_pi.2.1 i, sub_eq_zero] at hi
      exact hi
    · have hj := hQprop.2.2 j
      simp only [Matrix.sub_apply, Finset.sum_sub_distrib, hmem_pi.2.2 j, sub_eq_zero] at hj
      exact hj

private lemma not_isMinOn_regObjective_at_zero_entry {U : ℝ → ℝ} (hU : IsBregmanGen U)
    (hbot : unitDerivZero U = ⊥) {I J : ℕ} (C : Matrix (Fin I) (Fin J) ℝ)
    {x : Fin I → ℝ} {y : Fin J → ℝ} (hx : x ∈ probSimplex I) (hy : y ∈ probSimplex J)
    {ε : ℝ} (hε : 0 < ε) {P : Matrix (Fin I) (Fin J) ℝ} (hP : P ∈ transportPlans x y)
    {i₀ : Fin I} {j₀ : Fin J} (hxy₀ : 0 < prodPlan x y i₀ j₀) (hP₀ : P i₀ j₀ = 0) :
    ¬ IsMinOn (regObjective U C x y ε) (transportPlans x y) P := by
  intro hmin
  let Q := prodPlan x y
  have hQ : Q ∈ transportPlans x y := prodPlan_mem_transportPlans hx hy
  have hb_all : ∀ p : Fin I × Fin J, prodPlan x y p.1 p.2 ≠ 0 →
      ∃ M : ℝ, ∀ t ∈ Ioo (0 : ℝ) 1,
        (scalarBregmanReal U (((1 - t) • P + t • Q) p.1 p.2) (prodPlan x y p.1 p.2) -
          scalarBregmanReal U (P p.1 p.2) (prodPlan x y p.1 p.2)) / t ≤ M := by
    intro p _
    have hUconv : ConvexOn ℝ (Icc 0 1) U := hU.2.1.convexOn
    have hPi : P p.1 p.2 ∈ Icc 0 1 := entry_mem_Icc_of_mem_transportPlans hx hP p.1 p.2
    have hQi : Q p.1 p.2 ∈ Icc 0 1 := entry_mem_Icc_of_mem_transportPlans hx hQ p.1 p.2
    refine ⟨U (Q p.1 p.2) - U (P p.1 p.2) -
        (Q p.1 p.2 - P p.1 p.2) * unitDeriv U (prodPlan x y p.1 p.2), fun t ht ↦ ?_⟩
    have hsc := hUconv.2 hPi hQi (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
    simp only [scalarBregmanReal_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hsc ⊢
    rw [div_le_iff₀ ht.1]; nlinarith
  let M : Fin I × Fin J → ℝ := fun p ↦
    if h : prodPlan x y p.1 p.2 ≠ 0 then Classical.choose (hb_all p h) else 0
  have hM : ∀ p : Fin I × Fin J, prodPlan x y p.1 p.2 ≠ 0 → ∀ t ∈ Ioo (0 : ℝ) 1,
      (scalarBregmanReal U (((1 - t) • P + t • Q) p.1 p.2) (prodPlan x y p.1 p.2) -
        scalarBregmanReal U (P p.1 p.2) (prodPlan x y p.1 p.2)) / t ≤ M p := by
    intro p hp t ht
    simp only [M, dite_eq_left hp]
    exact Classical.choose_spec (hb_all p hp) t ht
  let S_pos := (Finset.univ : Finset (Fin I × Fin J)).filter fun p ↦ prodPlan x y p.1 p.2 ≠ 0
  let B₀ : ℝ := transportCost C Q - transportCost C P + ε * ∑ p ∈ S_pos, |M p|
  let q₀ := Q i₀ j₀
  have hq₀_pos : 0 < q₀ := hxy₀
  have hq₀_le : q₀ ≤ 1 := (entry_mem_Icc_of_mem_transportPlans hx hQ i₀ j₀).2
  have hU_tend : Tendsto (fun t ↦ (U (t * q₀) - U 0) / t) (𝓝[>] 0) atBot := by
    have ht_map : Tendsto (fun t ↦ t * q₀) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using
        ((continuous_id.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds).mul_const q₀,
        Eventually.mono self_mem_nhdsWithin fun _ ht ↦ mul_pos ht hq₀_pos⟩
    have hderiv_bot : Tendsto (fun r ↦ q₀ * unitDeriv U r) (𝓝[>] 0) atBot :=
      ((unitDerivZero_eq_bot_iff hU).mp hbot).const_mul_atBot hq₀_pos
    have hmvt : ∀ᶠ t in 𝓝[>] (0 : ℝ), (U (t * q₀) - U 0) / t ≤ q₀ * unitDeriv U (t * q₀) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hmem : t * q₀ ∈ Ioc (0 : ℝ) 1 :=
        ⟨mul_pos ht.1 hq₀_pos, mul_le_of_le_one_left hq₀_pos.le ht.2.le |>.trans hq₀_le⟩
      have hsl := hU.sub_lt_mul_unitDeriv ⟨le_rfl, zero_le_one⟩ hmem hmem.1.ne
      rw [zero_sub] at hsl
      rw [div_le_iff₀ ht.1]
      linarith
    exact tendsto_atBot_mono' (𝓝[>] 0) hmvt (hderiv_bot.comp ht_map)
  have hgoal_bot : Tendsto
      (fun t ↦ (U (t * q₀) - U 0) / t - q₀ * unitDeriv U q₀) (𝓝[>] 0) atBot :=
    hU_tend.atBot_add tendsto_const_nhds
  obtain ⟨t, ht_lt, ht_mem⟩ :=
    ((hgoal_bot.eventually (eventually_lt_atBot (-(B₀ + 1) / ε))).and
      (Ioo_mem_nhdsGT zero_lt_one)).exists
  let P_t := (1 - t) • P + t • Q
  have hP_t : P_t ∈ transportPlans x y :=
    convex_transportPlans x y hP hQ (sub_nonneg.mpr ht_mem.2.le) ht_mem.1.le (by ring)
  have hmin_t := isMinOn_iff.mp hmin P_t hP_t
  have hdiff_cost : transportCost C P_t - transportCost C P =
      t * (transportCost C Q - transportCost C P) := by
    calc transportCost C ((1 - t) • P + t • Q) - transportCost C P
        = (1 - t) * transportCost C P + t * transportCost C Q - transportCost C P := by
          rw [transportCost_add, transportCost_smul, transportCost_smul]
      _ = t * (transportCost C Q - transportCost C P) := by ring
  have hsum_breg : planBregmanReal U P_t Q - planBregmanReal U P Q ≤
      t * ((∑ p ∈ S_pos, |M p|) +
        ((U (t * q₀) - U 0) / t - q₀ * unitDeriv U q₀)) := by
    have hsplit : planBregmanReal U P_t Q - planBregmanReal U P Q =
        ∑ p ∈ S_pos, (scalarBregmanReal U (P_t p.1 p.2) (Q p.1 p.2) -
          scalarBregmanReal U (P p.1 p.2) (Q p.1 p.2)) := by
      simp only [planBregmanReal, ← Finset.sum_sub_distrib]
      rw [← Fintype.sum_prod_type', Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      change (if Q p.1 p.2 = 0 then 0 else scalarBregmanReal U (P_t p.1 p.2) (Q p.1 p.2)) -
          (if Q p.1 p.2 = 0 then 0 else scalarBregmanReal U (P p.1 p.2) (Q p.1 p.2)) =
        if Q p.1 p.2 ≠ 0 then scalarBregmanReal U (P_t p.1 p.2) (Q p.1 p.2) -
          scalarBregmanReal U (P p.1 p.2) (Q p.1 p.2) else 0
      split_ifs <;> simp_all
    have hi₀_mem : (i₀, j₀) ∈ S_pos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy₀.ne'⟩
    have h_other : ∀ p ∈ S_pos, p ≠ (i₀, j₀) →
        scalarBregmanReal U (P_t p.1 p.2) (Q p.1 p.2) -
          scalarBregmanReal U (P p.1 p.2) (Q p.1 p.2) ≤ t * |M p| := by
      intro p hp _
      have hp_ne : Q p.1 p.2 ≠ 0 := (Finset.mem_filter.mp hp).2
      have hMp := hM p hp_ne t ht_mem
      rw [div_le_iff₀ ht_mem.1] at hMp
      exact hMp.trans (by
        rw [mul_comm t]
        exact mul_le_mul_of_nonneg_right (le_abs_self _) ht_mem.1.le)
    have h_i₀ : scalarBregmanReal U (P_t i₀ j₀) (Q i₀ j₀) -
          scalarBregmanReal U (P i₀ j₀) (Q i₀ j₀) =
        t * ((U (t * q₀) - U 0) / t - q₀ * unitDeriv U q₀) := by
      have hPt_i₀ : P_t i₀ j₀ = t * q₀ := by
        simp [P_t, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hP₀, q₀]
      rw [scalarBregmanReal_def, scalarBregmanReal_def, hPt_i₀, hP₀]
      field_simp [ht_mem.1.ne']; ring
    rw [hsplit, ← Finset.add_sum_erase S_pos _ hi₀_mem, h_i₀]
    have hrest : ∑ p ∈ S_pos.erase (i₀, j₀),
        (scalarBregmanReal U (P_t p.1 p.2) (Q p.1 p.2) -
          scalarBregmanReal U (P p.1 p.2) (Q p.1 p.2)) ≤
        t * ∑ p ∈ S_pos, |M p| := by
      calc ∑ p ∈ S_pos.erase (i₀, j₀),
            (scalarBregmanReal U (P_t p.1 p.2) (Q p.1 p.2) -
              scalarBregmanReal U (P p.1 p.2) (Q p.1 p.2))
          ≤ ∑ p ∈ S_pos.erase (i₀, j₀), t * |M p| :=
            Finset.sum_le_sum fun p hp ↦
              h_other p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp)
        _ ≤ ∑ p ∈ S_pos, t * |M p| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              fun _ _ _ ↦ mul_nonneg ht_mem.1.le (abs_nonneg _)
        _ = t * ∑ p ∈ S_pos, |M p| := (Finset.mul_sum _ _ _).symm
    linarith
  have hobj_lt : regObjective U C x y ε P_t < regObjective U C x y ε P := by
    have hmul_lt : ε * ((U (t * q₀) - U 0) / t - q₀ * unitDeriv U q₀) < -(B₀ + 1) := by
      rw [← lt_div_iff₀' hε]; exact ht_lt
    have hmain_neg : (transportCost C Q - transportCost C P) +
        ε * ((∑ p ∈ S_pos, |M p|) + ((U (t * q₀) - U 0) / t - q₀ * unitDeriv U q₀)) < 0 := by
      dsimp only [B₀] at hmul_lt; linarith
    have htot := mul_neg_of_pos_of_neg ht_mem.1 hmain_neg
    simp only [regObjective] at hmin_t ⊢
    nlinarith [mul_le_mul_of_nonneg_left hsum_breg hε.le]
  linarith

/-- Relative-interior characterization: for a Bregman generator $U$, the regularized optimal
plan $\Pi^U(C, x, y, \varepsilon)$ belongs to the intrinsic interior of $\Pi(x, y)$ for every
$I, J \in \mathbb{N}$, $C \in \mathbb{R}^{I \times J}$, $x \in \mathcal{P}_I$,
$y \in \mathcal{P}_J$, and $\varepsilon > 0$ if and only if $U'(0) = -\infty$. -/
theorem regPlan_mem_intrinsicInterior_iff_unitDerivZero_eq_bot {U : ℝ → ℝ} (hU : IsBregmanGen U) :
    (∀ {I J : ℕ} (C : Matrix (Fin I) (Fin J) ℝ) (x : Fin I → ℝ) (y : Fin J → ℝ) (ε : ℝ),
      x ∈ probSimplex I → y ∈ probSimplex J → 0 < ε →
        regPlan U C x y ε ∈ intrinsicInterior ℝ (transportPlans x y)) ↔
      unitDerivZero U = ⊥ := by
  constructor
  · intro hall
    by_contra hbot
    let c₀ := (unitDerivZero U).toReal
    let x : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let y : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    have hx : x ∈ probSimplex 2 :=
      ⟨fun i ↦ by fin_cases i <;> norm_num [x], by simp [Fin.sum_univ_two, x]; norm_num⟩
    have hy : y ∈ probSimplex 2 :=
      ⟨fun j ↦ by fin_cases j <;> norm_num [y], by simp [Fin.sum_univ_two, y]; norm_num⟩
    let M : ℝ := max (unitDeriv U (1 / 2) - c₀) 0 + 1
    have hM_gt : unitDeriv U (1 / 2) - c₀ < M := by
      dsimp only [M]; linarith [le_max_left (unitDeriv U (1 / 2) - c₀) 0]
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![M, 0], ![0, M]]
    let P_opt : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1 / 2], ![1 / 2, 0]]
    have hP_opt : P_opt ∈ transportPlans x y := by
      refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [P_opt], ?_, ?_⟩
      · intro i; fin_cases i <;> simp [Fin.sum_univ_two, P_opt, x]
      · intro j; fin_cases j <;> simp [Fin.sum_univ_two, P_opt, y]
    let P := regPlan U C x y 1
    have hP_mem := regPlan_mem_transportPlans hU C hx hy zero_lt_one
    have hreg := hall C x y 1 hx hy zero_lt_one
    have hpos : 0 < P 0 0 := (mem_intrinsicInterior_transportPlans_iff hx hy hP_mem).mp hreg 0 0
      (by simp [prodPlan_apply, x, y])
    have hP_symm : P 1 1 = P 0 0 ∧ P 0 1 = 1 / 2 - P 0 0 ∧ P 1 0 = 1 / 2 - P 0 0 := by
      have hr0 := hP_mem.2.1 0; have hr1 := hP_mem.2.1 1
      have hc0 := hP_mem.2.2 0; have hc1 := hP_mem.2.2 1
      simp only [Fin.sum_univ_two, x, y, Matrix.cons_val_zero, Matrix.cons_val_one]
        at hr0 hr1 hc0 hc1
      exact ⟨by linarith, by linarith, by linarith⟩
    have hcost_diff : transportCost C P - transportCost C P_opt = 2 * M * P 0 0 := by
      simp only [transportCost_def, Fin.sum_univ_two, C, P_opt, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hP_symm.1]; ring
    have hc₀_le : ∀ r ∈ Ioc (0 : ℝ) 1, c₀ ≤ unitDeriv U r := fun r hr ↦ by
      refine EReal.coe_le_coe_iff.mp ?_
      rw [EReal.coe_toReal (unitDerivZero_lt_top U).ne hbot]
      exact sInf_le (mem_image_of_mem _ hr)
    have hD_diff : planBregmanReal U P_opt (prodPlan x y) - planBregmanReal U P (prodPlan x y) ≤
        2 * P 0 0 * (unitDeriv U (1 / 2) - c₀) := by
      have hxy_val : ∀ i j : Fin 2, prodPlan x y i j = 1 / 4 := fun i j ↦ by
        fin_cases i <;> fin_cases j <;> simp [prodPlan_apply, x, y] <;> norm_num
      have hU_0 : U (P 0 0) - U 0 ≥ P 0 0 * c₀ := by
        have hle_diff :
            ∀ r ∈ Ioc (0 : ℝ) (P 0 0), c₀ * (P 0 0 - r) ≤ U (P 0 0) - U r := fun r hr ↦ by
          have hr_Ioc : r ∈ Ioc 0 1 :=
            ⟨hr.1, hr.2.trans (entry_mem_Icc_of_mem_transportPlans hx hP_mem 0 0).2⟩
          rcases eq_or_ne (P 0 0) r with heq | hne
          · simp [heq]
          · have hsub := hU.sub_lt_mul_unitDeriv
              (entry_mem_Icc_of_mem_transportPlans hx hP_mem 0 0) hr_Ioc hne
            have := hc₀_le r hr_Ioc
            nlinarith [sub_nonneg.mpr hr.2]
        have hlim : Tendsto (fun r : ℝ ↦ c₀ * (P 0 0 - r)) (𝓝[>] 0) (𝓝 (c₀ * P 0 0)) := by
          simpa using (((tendsto_const_nhds (x := P 0 0)).sub
            ((continuous_id.continuousAt (x := (0 : ℝ))).tendsto.mono_left
              nhdsWithin_le_nhds)).const_mul c₀)
        have hlim2 : Tendsto (fun r : ℝ ↦ U (P 0 0) - U r) (𝓝[>] 0) (𝓝 (U (P 0 0) - U 0)) :=
          (tendsto_const_nhds (x := U (P 0 0))).sub hU.tendsto_nhdsGT_zero
        have hge : c₀ * P 0 0 ≤ U (P 0 0) - U 0 :=
          le_of_tendsto_of_tendsto hlim hlim2
            (Eventually.mono (Ioc_mem_nhdsGT hpos) fun r hr ↦ hle_diff r hr)
        linarith
      have hU_half : U (1 / 2) - U (1 / 2 - P 0 0) ≤ P 0 0 * unitDeriv U (1 / 2) := by
        have hmem_sub : 1 / 2 - P 0 0 ∈ Icc (0 : ℝ) 1 := by
          have h01 := entry_mem_Icc_of_mem_transportPlans hx hP_mem 0 1
          change regPlan U C x y 1 0 1 ∈ Icc 0 1 at h01
          rw [show regPlan U C x y 1 0 1 = 1 / 2 - P 0 0 from hP_symm.2.1] at h01
          exact h01
        have hsl := hU.sub_lt_mul_unitDeriv hmem_sub
          (show (1 / 2 : ℝ) ∈ Ioc 0 1 from ⟨by norm_num, by norm_num⟩) (by linarith)
        linarith
      simp only [planBregmanReal, Fin.sum_univ_two, hxy_val]
      simp only [show (1 / 4 : ℝ) ≠ 0 by norm_num, ↓reduceIte, scalarBregmanReal_def, P_opt,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hP_symm.1, hP_symm.2.1,
        hP_symm.2.2]
      linarith
    have hmin_opt := isMinOn_iff.mp (isMinOn_regPlan hU C hx hy zero_lt_one) P_opt hP_opt
    simp only [regObjective, one_mul] at hmin_opt
    nlinarith [mul_lt_mul_of_pos_left hM_gt hpos]
  · intro hbot I J C x y ε hx hy hε
    rw [mem_intrinsicInterior_transportPlans_iff hx hy (regPlan_mem_transportPlans hU C hx hy hε)]
    intro i j hxy
    by_contra h0
    have heq0 : regPlan U C x y ε i j = 0 :=
      le_antisymm (not_lt.mp h0) ((regPlan_mem_transportPlans hU C hx hy hε).1 i j)
    exact not_isMinOn_regObjective_at_zero_entry hU hbot C hx hy hε
      (regPlan_mem_transportPlans hU C hx hy hε) hxy heq0 (isMinOn_regPlan hU C hx hy hε)

/-! ### 4. Radius Parameter $R_U(x, y)$, Curvature Bound $\nu_U(x, y)$, and Theorem 1.7 -/

/-- The radius parameter $R_U(x, y) := R_U(\mathfrak{D}_U(x, y)) \in [1/2, 1)$ solving
$U'(R) - U'(1 - R) = \mathfrak{D}_U(x, y)$. -/
@[expose] noncomputable def radiusParam (U : ℝ → ℝ) {I J : ℕ} (x : Fin I → ℝ) (y : Fin J → ℝ) : ℝ :=
  radiusParamScalar U (bregmanRadius U x y)

/-- Unfolding equation for `radiusParam`. -/
theorem radiusParam_def (U : ℝ → ℝ) {I J : ℕ} (x : Fin I → ℝ) (y : Fin J → ℝ) :
    radiusParam U x y = radiusParamScalar U (bregmanRadius U x y) := rfl

/-- The curvature bound $\nu_U(x, y) := \nu_U(R_U(x, y)) \in \mathbb{R}$. -/
@[expose] noncomputable def curvatureBound (U : ℝ → ℝ) {I J : ℕ}
    (x : Fin I → ℝ) (y : Fin J → ℝ) : ℝ :=
  curvatureBoundScalar U (radiusParam U x y)

/-- Unfolding equation for `curvatureBound`. -/
theorem curvatureBound_def (U : ℝ → ℝ) {I J : ℕ} (x : Fin I → ℝ) (y : Fin J → ℝ) :
    curvatureBound U x y = curvatureBoundScalar U (radiusParam U x y) := rfl

/-- Under `IsRegularBregmanGen U`, `IsNontrivialTransport C x y`, and $x \in \mathcal{P}_I$,
$y \in \mathcal{P}_J$, we have $R_U(x, y) \in (1/2, 1)$ and $U'(1) \le \nu_U(x, y)$. -/
theorem radiusParam_mem_Ioo_and_unitDeriv_le_curvatureBound {U : ℝ → ℝ}
    (hU : IsRegularBregmanGen U) {I J : ℕ} {C : Matrix (Fin I) (Fin J) ℝ}
    {x : Fin I → ℝ} {y : Fin J → ℝ} (hx : x ∈ probSimplex I) (hy : y ∈ probSimplex J)
    (hxy : IsNontrivialTransport C x y) :
    radiusParam U x y ∈ Ioo (1 / 2 : ℝ) 1 ∧ unitDeriv U 1 ≤ curvatureBound U x y := by
  have hDpos := bregmanRadius_pos hU.isBregmanGen hx hy hxy
  have hR := radiusParamScalar_mem_Ioo hU hDpos
  rw [radiusParam_def, curvatureBound_def, radiusParam_def]
  exact ⟨hR, unitDeriv_one_le_curvatureBoundScalar hU ⟨by linarith [hR.1], hR.2⟩⟩

/-- Admissibility interval for the regularization parameter $\varepsilon$:
$(0, \Delta_C(x, y) R_U(x, y) / \mathfrak{D}_U(x, y)] \cap
(0, \Delta_C(x, y) / (\mathfrak{D}_U(x, y) + \nu_U(x, y) - U'(1))]$. -/
@[expose] noncomputable def regAdmissibleInterval (U : ℝ → ℝ) {I J : ℕ}
    (C : Matrix (Fin I) (Fin J) ℝ) (x : Fin I → ℝ) (y : Fin J → ℝ) : Set ℝ :=
  Ioc 0 (suboptimalityGap C x y * radiusParam U x y / bregmanRadius U x y) ∩
    Ioc 0 (suboptimalityGap C x y /
      (bregmanRadius U x y + curvatureBound U x y - unitDeriv U 1))

/-- Unfolding equation for `regAdmissibleInterval`. -/
theorem regAdmissibleInterval_def (U : ℝ → ℝ) {I J : ℕ} (C : Matrix (Fin I) (Fin J) ℝ)
    (x : Fin I → ℝ) (y : Fin J → ℝ) :
    regAdmissibleInterval U C x y =
      Ioc 0 (suboptimalityGap C x y * radiusParam U x y / bregmanRadius U x y) ∩
        Ioc 0 (suboptimalityGap C x y /
          (bregmanRadius U x y + curvatureBound U x y - unitDeriv U 1)) := rfl

/-- Under `IsRegularBregmanGen U`, `IsNontrivialTransport C x y`, and probability marginals
$x \in \mathcal{P}_I$, $y \in \mathcal{P}_J$, the admissible $\varepsilon$-interval is nonempty. -/
theorem regAdmissibleInterval_nonempty {U : ℝ → ℝ} (hU : IsRegularBregmanGen U) {I J : ℕ}
    {C : Matrix (Fin I) (Fin J) ℝ} {x : Fin I → ℝ} {y : Fin J → ℝ}
    (hx : x ∈ probSimplex I) (hy : y ∈ probSimplex J) (hxy : IsNontrivialTransport C x y) :
    (regAdmissibleInterval U C x y).Nonempty := by
  have hDpos := bregmanRadius_pos hU.isBregmanGen hx hy hxy
  have hGpos := suboptimalityGap_pos hxy
  obtain ⟨hR, hν⟩ := radiusParam_mem_Ioo_and_unitDeriv_le_curvatureBound hU hx hy hxy
  have h1pos : 0 < suboptimalityGap C x y * radiusParam U x y / bregmanRadius U x y :=
    div_pos (mul_pos hGpos (by linarith [hR.1])) hDpos
  have h2pos : 0 < suboptimalityGap C x y /
      (bregmanRadius U x y + curvatureBound U x y - unitDeriv U 1) :=
    div_pos hGpos (by linarith)
  refine ⟨min (suboptimalityGap C x y * radiusParam U x y / bregmanRadius U x y)
      (suboptimalityGap C x y / (bregmanRadius U x y + curvatureBound U x y - unitDeriv U 1)),
    ⟨lt_min h1pos h2pos, min_le_left _ _⟩, ⟨lt_min h1pos h2pos, min_le_right _ _⟩⟩

private theorem regTransport_error_le_of_normalized {U : ℝ → ℝ} (hU : IsRegularBregmanGen U)
    (h0 : U 0 = 0) (h1 : U 1 = 0) {I J : ℕ} {C : Matrix (Fin I) (Fin J) ℝ}
    {x : Fin I → ℝ} {y : Fin J → ℝ} (hx : x ∈ probSimplex I) (hy : y ∈ probSimplex J)
    (hxy : IsNontrivialTransport C x y) {ε : ℝ} (hε : ε ∈ regAdmissibleInterval U C x y) :
    transportCost C (regPlan U C x y ε) - optimalValue C x y ≤
      suboptimalityGap C x y *
        derivInv U (-suboptimalityGap C x y / ε + bregmanRadius U x y + curvatureBound U x y) := by
  have hB := hU.isBregmanGen
  have hεpos : 0 < ε := hε.1.1
  have hDpos : 0 < bregmanRadius U x y := bregmanRadius_pos hB hx hy hxy
  have hGpos : 0 < suboptimalityGap C x y := suboptimalityGap_pos hxy
  obtain ⟨hR, hν⟩ := radiusParam_mem_Ioo_and_unitDeriv_le_curvatureBound hU hx hy hxy
  set P := regPlan U C x y ε
  have hP_mem : P ∈ transportPlans x y := regPlan_mem_transportPlans hB C hx hy hεpos
  obtain ⟨t, ht, P_opt, hP_opt, P_sub, hP_sub, hdecomp, hgap_le, hnot_opt⟩ :=
    exists_optimal_suboptimal_decomposition hxy hP_mem
  have hcost_opt : transportCost C P_opt = optimalValue C x y :=
    (mem_optimalPlans_iff_transportCost_eq.mp hP_opt).2
  set r : ℝ := (transportCost C P - optimalValue C x y) / suboptimalityGap C x y
  have hr_eq : r * suboptimalityGap C x y = transportCost C P - optimalValue C x y :=
    div_mul_cancel₀ _ hGpos.ne'
  have htr : t ≤ r := by
    rw [← mul_le_mul_iff_left₀ hGpos]
    linarith
  have hbasic := (regPlan_cost_sub_le hB C hx hy hεpos hP_opt).1
  rw [hcost_opt] at hbasic
  have hr_le_R : r ≤ radiusParam U x y := by
    have hbasic2 : transportCost C P - optimalValue C x y ≤ ε * bregmanRadius U x y := by
      have hnn := planBregmanReal_prodPlan_nonneg hB hx hy hP_mem
      have hleD := planBregmanReal_le_bregmanRadius hB hx hP_opt.1
      nlinarith
    have hε_le1 : ε ≤ suboptimalityGap C x y * radiusParam U x y / bregmanRadius U x y := hε.1.2
    have hmul : ε * bregmanRadius U x y ≤ suboptimalityGap C x y * radiusParam U x y := by
      rwa [le_div_iff₀ hDpos] at hε_le1
    rw [div_le_iff₀ hGpos]; linarith
  have hτ_le : -suboptimalityGap C x y / ε + bregmanRadius U x y + curvatureBound U x y ≤
      unitDeriv U 1 := by
    have hε_le2 : ε ≤ suboptimalityGap C x y /
        (bregmanRadius U x y + curvatureBound U x y - unitDeriv U 1) := hε.2.2
    have hden_pos : 0 < bregmanRadius U x y + curvatureBound U x y - unitDeriv U 1 := by linarith
    rw [le_div_iff₀ hden_pos] at hε_le2
    rw [neg_div, show -(suboptimalityGap C x y / ε) + bregmanRadius U x y + curvatureBound U x y =
        (-suboptimalityGap C x y + ε * (bregmanRadius U x y + curvatureBound U x y)) / ε by
      field_simp [hεpos.ne']; ring, div_le_iff₀ hεpos]
    nlinarith
  rcases (sub_nonneg.mpr (optimalValue_le_transportCost hP_mem)).eq_or_lt with h0err | hpos_err
  · have hr0 : r = 0 := by simp only [r]; rw [← h0err, zero_div]
    rw [← hr_eq, hr0, zero_mul]
    exact mul_nonneg hGpos.le (derivInv_mem_Ioc hU hτ_le).1.le
  · have hP_not_opt : P ∉ optimalPlans C x y := by
      intro hopt; rw [(mem_optimalPlans_iff_transportCost_eq.mp hopt).2] at hpos_err; linarith
    have ht_pos : 0 < t := hnot_opt hP_not_opt
    have hr_pos : 0 < r := ht_pos.trans_le htr
    have hterm_lower :
        (1 - t) * planBregmanReal U P_opt (prodPlan x y) +
          t * planBregmanReal U P_sub (prodPlan x y) + U (1 - t) + U t ≤
        planBregmanReal U P (prodPlan x y) := by
      have hP_opt_Icc : ∀ i j, P_opt i j ∈ Icc 0 1 := fun i j ↦
        entry_mem_Icc_of_mem_transportPlans hx hP_opt.1 i j
      have hP_sub_Icc : ∀ i j, P_sub i j ∈ Icc 0 1 := fun i j ↦
        entry_mem_Icc_of_mem_transportPlans hx hP_sub i j
      have hsum_opt : ∑ i, ∑ j, (if prodPlan x y i j = 0 then 0 else P_opt i j) = 1 := by
        calc ∑ i, ∑ j, (if prodPlan x y i j = 0 then 0 else P_opt i j)
            = ∑ i, ∑ j, P_opt i j :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
                split_ifs with hxy0
                · exact (eq_zero_of_prodPlan_eq_zero hP_opt.1 hxy0).symm
                · rfl
          _ = 1 := sum_sum_eq_one_of_mem_transportPlans hx hP_opt.1
      have hsum_sub : ∑ i, ∑ j, (if prodPlan x y i j = 0 then 0 else P_sub i j) = 1 := by
        calc ∑ i, ∑ j, (if prodPlan x y i j = 0 then 0 else P_sub i j)
            = ∑ i, ∑ j, P_sub i j :=
              Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
                split_ifs with hxy0
                · exact (eq_zero_of_prodPlan_eq_zero hP_sub hxy0).symm
                · rfl
          _ = 1 := sum_sum_eq_one_of_mem_transportPlans hx hP_sub
      have hcell : ∀ i j,
          (1 - t) * (if prodPlan x y i j = 0 then 0
              else scalarBregmanReal U (P_opt i j) (prodPlan x y i j)) +
            t * (if prodPlan x y i j = 0 then 0
              else scalarBregmanReal U (P_sub i j) (prodPlan x y i j)) +
            (if prodPlan x y i j = 0 then 0 else P_opt i j) * U (1 - t) +
            (if prodPlan x y i j = 0 then 0 else P_sub i j) * U t ≤
          (if prodPlan x y i j = 0 then 0 else scalarBregmanReal U (P i j) (prodPlan x y i j)) := by
        intro i j; split_ifs with hxy0
        · simp
        · have hPij : P i j = (1 - t) * P_opt i j + t * P_sub i j := by
            rw [hdecomp]; simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          rw [hPij]
          exact scalarBregmanReal_convex_comb_ge hU h0 h1 (hP_opt_Icc i j) (hP_sub_Icc i j) ht
            (prodPlan x y i j)
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
        Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hcell i j
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hsum
      rw [hsum_opt, hsum_sub, one_mul, one_mul] at hsum
      exact hsum
    have hD_diff :
        planBregmanReal U P_opt (prodPlan x y) - planBregmanReal U P (prodPlan x y) ≤
          r * (bregmanRadius U x y - unitDeriv U r + curvatureBound U x y) := by
      have hD_opt_le := planBregmanReal_le_bregmanRadius hB hx hP_opt.1
      have hD_sub_nn := planBregmanReal_prodPlan_nonneg hB hx hy hP_sub
      have h1_est : planBregmanReal U P_opt (prodPlan x y) - planBregmanReal U P (prodPlan x y) ≤
          t * bregmanRadius U x y - U t - U (1 - t) := by
        nlinarith [mul_nonneg ht.1 hD_sub_nn, mul_le_mul_of_nonneg_left hD_opt_le ht.1]
      have hmono := strictMonoOn_linear_sub_symm_gen hU ⟨hR.1, hR.2⟩
        (radiusParamScalar_spec hU hDpos.le)
      have h2_est : t * bregmanRadius U x y - U t - U (1 - t) ≤
          r * bregmanRadius U x y - U r - U (1 - r) := by
        have hle := hmono.monotoneOn ⟨ht.1, htr.trans hr_le_R⟩ ⟨hr_pos.le, hr_le_R⟩ htr
        change bregmanRadius U x y * t - U t - U (1 - t) ≤
          bregmanRadius U x y * r - U r - U (1 - r) at hle
        linarith
      have h3_est := neg_symm_gen_le_curvatureBoundScalar hU h0 h1 ⟨by linarith [hR.1], hR.2⟩ r
        ⟨hr_pos, hr_le_R⟩
      change -U r - U (1 - r) ≤ -r * unitDeriv U r + r * curvatureBound U x y at h3_est
      linarith
    have hbasic' : (transportCost C P - optimalValue C x y) / ε ≤
        r * (bregmanRadius U x y - unitDeriv U r + curvatureBound U x y) := by
      rw [div_le_iff₀ hεpos]; nlinarith
    have hU'r : unitDeriv U r ≤
        -suboptimalityGap C x y / ε + bregmanRadius U x y + curvatureBound U x y := by
      have hdiv : (transportCost C P - optimalValue C x y) / (ε * r) ≤
          bregmanRadius U x y - unitDeriv U r + curvatureBound U x y := by
        rw [div_le_iff₀ (mul_pos hεpos hr_pos)]
        rw [div_le_iff₀ hεpos] at hbasic'
        nlinarith
      have heq_sub : (transportCost C P - optimalValue C x y) / (ε * r) =
          suboptimalityGap C x y / ε := by
        rw [← hr_eq]; field_simp [hεpos.ne', hr_pos.ne']
      rw [heq_sub] at hdiv
      rw [neg_div]
      linarith
    have hr_Ioc : r ∈ Ioc 0 1 := ⟨hr_pos, hr_le_R.trans hR.2.le⟩
    have hmon_e := monotoneOn_derivInv hU
      (show unitDeriv U r ≤ unitDeriv U 1 from
        hB.strictMonoOn_unitDeriv.monotoneOn hr_Ioc ⟨zero_lt_one, le_rfl⟩ hr_Ioc.2)
      hτ_le hU'r
    rw [derivInv_unitDeriv hU hr_Ioc] at hmon_e
    rw [← hr_eq, mul_comm r]
    exact mul_le_mul_of_nonneg_left hmon_e hGpos.le

/-- **Main quantitative convergence-rate estimate**: for a regular Bregman generator $U$,
probability marginals $x \in \mathcal{P}_I$ and $y \in \mathcal{P}_J$ with nontrivial transport
cost (`IsNontrivialTransport C x y`), and any $\varepsilon$ in the admissible interval
$(0, \Delta_C(x, y) R_U(x, y) / \mathfrak{D}_U(x, y)] \cap
(0, \Delta_C(x, y) / (\mathfrak{D}_U(x, y) + \nu_U(x, y) - U'(1))]$,
$$\langle C, \Pi^U(C, x, y, \varepsilon) \rangle - \inf_{\Pi \in \Pi(x, y)} \langle C, \Pi \rangle
\le \Delta_C(x, y) \cdot e_U\left(-\frac{\Delta_C(x, y)}{\varepsilon} + \mathfrak{D}_U(x, y)
+ \nu_U(x, y)\right).$$ -/
theorem regTransport_error_le {U : ℝ → ℝ} (hU : IsRegularBregmanGen U) {I J : ℕ}
    {C : Matrix (Fin I) (Fin J) ℝ} {x : Fin I → ℝ} {y : Fin J → ℝ}
    (hx : x ∈ probSimplex I) (hy : y ∈ probSimplex J) (hxy : IsNontrivialTransport C x y)
    {ε : ℝ} (hε : ε ∈ regAdmissibleInterval U C x y) :
    transportCost C (regPlan U C x y ε) - optimalValue C x y ≤
      suboptimalityGap C x y *
        derivInv U (-suboptimalityGap C x y / ε + bregmanRadius U x y + curvatureBound U x y) := by
  let U' := affineGen U 1 (-U 0) (U 0 - U 1)
  have hU' : IsRegularBregmanGen U' := hU.affineGen zero_lt_one (-U 0) (U 0 - U 1)
  have hnorm := exists_zero_one_normalized_affineGen U
  have hB := hU.isBregmanGen
  have hDpos := bregmanRadius_pos hB hx hy hxy
  have hD_eq : bregmanRadius U' x y = bregmanRadius U x y := by
    simpa using bregmanRadius_affineGen hB zero_lt_one (-U 0) (U 0 - U 1) hx hy
  have hR_eq : radiusParam U' x y = radiusParam U x y := by
    rw [radiusParam_def, radiusParam_def, hD_eq]
    simpa [U'] using radiusParamScalar_affineGen hU zero_lt_one (-U 0) (U 0 - U 1) hDpos.le
  have hR_mem : radiusParam U x y ∈ Ioo 0 1 := by
    have hR := (radiusParam_mem_Ioo_and_unitDeriv_le_curvatureBound hU hx hy hxy).1
    exact ⟨by linarith [hR.1], hR.2⟩
  have hν_eq : curvatureBound U' x y = curvatureBound U x y + (U 0 - U 1) := by
    rw [curvatureBound_def, curvatureBound_def, hR_eq]
    simpa [U'] using curvatureBoundScalar_affineGen hU zero_lt_one (-U 0) (U 0 - U 1) hR_mem
  have hd1_eq : unitDeriv U' 1 = unitDeriv U 1 + (U 0 - U 1) := by
    simpa [U'] using unitDeriv_affineGen hU.2.1 1 (-U 0) (U 0 - U 1) ⟨zero_lt_one, le_rfl⟩
  have hε' : ε ∈ regAdmissibleInterval U' C x y := by
    rcases hε with ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
    refine ⟨⟨h1a, ?_⟩, ⟨h2a, ?_⟩⟩
    · rwa [hR_eq, hD_eq]
    · rwa [hD_eq, hν_eq, hd1_eq, show bregmanRadius U x y + (curvatureBound U x y + (U 0 - U 1)) -
        (unitDeriv U 1 + (U 0 - U 1)) = bregmanRadius U x y + curvatureBound U x y - unitDeriv U 1
        by ring]
  have hmain := regTransport_error_le_of_normalized hU' hnorm.1 hnorm.2 hx hy hxy hε'
  have hplan_eq : regPlan U' C x y ε = regPlan U C x y ε := by
    simpa [U'] using regPlan_affineGen hB zero_lt_one (-U 0) (U 0 - U 1) C hx hy hε.1.1
  have hτ_le : -suboptimalityGap C x y / ε + bregmanRadius U x y + curvatureBound U x y ≤
      unitDeriv U 1 := by
    have hden_pos : 0 < bregmanRadius U x y + curvatureBound U x y - unitDeriv U 1 := by
      linarith [(radiusParam_mem_Ioo_and_unitDeriv_le_curvatureBound hU hx hy hxy).2]
    have h2b := hε.2.2
    rw [le_div_iff₀ hden_pos] at h2b
    rw [neg_div, show -(suboptimalityGap C x y / ε) + bregmanRadius U x y + curvatureBound U x y =
        (-suboptimalityGap C x y + ε * (bregmanRadius U x y + curvatureBound U x y)) / ε by
      field_simp [hε.1.1.ne']; ring, div_le_iff₀ hε.1.1]
    nlinarith
  have he_eq : derivInv U'
      (-suboptimalityGap C x y / ε + bregmanRadius U' x y + curvatureBound U' x y) =
      derivInv U (-suboptimalityGap C x y / ε + bregmanRadius U x y + curvatureBound U x y) := by
    rw [hD_eq, hν_eq]
    have hle' : -suboptimalityGap C x y / ε + bregmanRadius U x y +
        (curvatureBound U x y + (U 0 - U 1)) ≤ 1 * unitDeriv U 1 + (U 0 - U 1) := by linarith
    rw [show derivInv U' (-suboptimalityGap C x y / ε + bregmanRadius U x y +
        (curvatureBound U x y + (U 0 - U 1))) =
        derivInv U (1⁻¹ * (-suboptimalityGap C x y / ε + bregmanRadius U x y +
          (curvatureBound U x y + (U 0 - U 1)) - (U 0 - U 1))) from
      derivInv_affineGen hU zero_lt_one (-U 0) (U 0 - U 1) hle']
    congr 1; ring
  rwa [hplan_eq, he_eq] at hmain

/-- Affine-normalization invariance of the admissible interval and quantitative error bound:
for $\lambda > 0$ and $\mu_0, \mu_1 \in \mathbb{R}$, $\varepsilon$ lies in the admissible
interval for $U_{\lambda, \mu_0, \mu_1}$ if and only if $\lambda \varepsilon$ lies in the
admissible interval for $U$, with equal inverse-derivative factors. -/
theorem regAdmissibleInterval_affineGen_iff {U : ℝ → ℝ} (hU : IsRegularBregmanGen U) {l : ℝ}
    (hl : 0 < l) (μ₀ μ₁ : ℝ) {I J : ℕ} (C : Matrix (Fin I) (Fin J) ℝ)
    {x : Fin I → ℝ} {y : Fin J → ℝ} (hx : x ∈ probSimplex I) (hy : y ∈ probSimplex J)
    (hxy : IsNontrivialTransport C x y) {ε : ℝ} :
    (ε ∈ regAdmissibleInterval (affineGen U l μ₀ μ₁) C x y ↔
      l * ε ∈ regAdmissibleInterval U C x y) ∧
    (l * ε ∈ regAdmissibleInterval U C x y →
      derivInv (affineGen U l μ₀ μ₁)
          (-suboptimalityGap C x y / ε + bregmanRadius (affineGen U l μ₀ μ₁) x y +
            curvatureBound (affineGen U l μ₀ μ₁) x y) =
        derivInv U (-suboptimalityGap C x y / (l * ε) + bregmanRadius U x y +
          curvatureBound U x y)) := by
  have hB := hU.isBregmanGen
  have hDpos := bregmanRadius_pos hB hx hy hxy
  have hD_eq : bregmanRadius (affineGen U l μ₀ μ₁) x y = l * bregmanRadius U x y :=
    bregmanRadius_affineGen hB hl μ₀ μ₁ hx hy
  have hR_eq : radiusParam (affineGen U l μ₀ μ₁) x y = radiusParam U x y := by
    rw [radiusParam_def, radiusParam_def, hD_eq]
    exact radiusParamScalar_affineGen hU hl μ₀ μ₁ hDpos.le
  have hR_mem : radiusParam U x y ∈ Ioo 0 1 := by
    have hR := (radiusParam_mem_Ioo_and_unitDeriv_le_curvatureBound hU hx hy hxy).1
    exact ⟨by linarith [hR.1], hR.2⟩
  have hν_eq : curvatureBound (affineGen U l μ₀ μ₁) x y = l * curvatureBound U x y + μ₁ := by
    rw [curvatureBound_def, curvatureBound_def, hR_eq]
    exact curvatureBoundScalar_affineGen hU hl μ₀ μ₁ hR_mem
  have hd1_eq : unitDeriv (affineGen U l μ₀ μ₁) 1 = l * unitDeriv U 1 + μ₁ :=
    unitDeriv_affineGen hU.2.1 l μ₀ μ₁ ⟨zero_lt_one, le_rfl⟩
  have hIff : ε ∈ regAdmissibleInterval (affineGen U l μ₀ μ₁) C x y ↔
      l * ε ∈ regAdmissibleInterval U C x y := by
    simp only [regAdmissibleInterval, mem_inter_iff, mem_Ioc, hD_eq, hR_eq, hν_eq, hd1_eq]
    have hl1 : suboptimalityGap C x y * radiusParam U x y / (l * bregmanRadius U x y) =
        l⁻¹ * (suboptimalityGap C x y * radiusParam U x y / bregmanRadius U x y) := by
      field_simp [hl.ne']
    have hl2 : suboptimalityGap C x y /
        (l * bregmanRadius U x y + (l * curvatureBound U x y + μ₁) - (l * unitDeriv U 1 + μ₁)) =
        l⁻¹ * (suboptimalityGap C x y /
          (bregmanRadius U x y + curvatureBound U x y - unitDeriv U 1)) := by
      rw [show l * bregmanRadius U x y + (l * curvatureBound U x y + μ₁) -
          (l * unitDeriv U 1 + μ₁) =
          l * (bregmanRadius U x y + curvatureBound U x y - unitDeriv U 1) by ring]
      field_simp [hl.ne']
    rw [hl1, hl2]
    constructor
    · rintro ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
      refine ⟨⟨mul_pos hl h1a, ?_⟩, ⟨mul_pos hl h2a, ?_⟩⟩
      · exact (le_inv_mul_iff₀ hl).mp h1b
      · exact (le_inv_mul_iff₀ hl).mp h2b
    · rintro ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
      refine ⟨⟨(mul_pos_iff_of_pos_left hl).mp h1a, ?_⟩,
        ⟨(mul_pos_iff_of_pos_left hl).mp h2a, ?_⟩⟩
      · exact (le_inv_mul_iff₀ hl).mpr h1b
      · exact (le_inv_mul_iff₀ hl).mpr h2b
  refine ⟨hIff, fun hlε ↦ ?_⟩
  have hεpos : 0 < ε := (mul_pos_iff_of_pos_left hl).mp hlε.1.1
  have hden_pos : 0 < bregmanRadius U x y + curvatureBound U x y - unitDeriv U 1 := by
    linarith [(radiusParam_mem_Ioo_and_unitDeriv_le_curvatureBound hU hx hy hxy).2]
  have h2b := hlε.2.2
  rw [le_div_iff₀ hden_pos] at h2b
  have hτ_le : -suboptimalityGap C x y / ε + (l * bregmanRadius U x y) +
      (l * curvatureBound U x y + μ₁) ≤ l * unitDeriv U 1 + μ₁ := by
    rw [neg_div, show -(suboptimalityGap C x y / ε) + l * bregmanRadius U x y +
        (l * curvatureBound U x y + μ₁) =
        (-suboptimalityGap C x y + (l * ε) * (bregmanRadius U x y + curvatureBound U x y) +
          ε * μ₁) / ε by field_simp [hεpos.ne']; ring, div_le_iff₀ hεpos]
    nlinarith
  rw [hD_eq, hν_eq, derivInv_affineGen hU hl μ₀ μ₁ hτ_le]
  congr 1; field_simp [hl.ne']; ring

end Papers.arxiv_2309_11666
