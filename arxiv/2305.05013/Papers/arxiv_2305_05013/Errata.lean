/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Shanpu Shen, Hongyu Li,
   Bruno Clerckx, "Beyond Diagonal Reconfigurable Intelligent Surfaces Utilizing Graph Theory:
   Modeling, Architecture Design, and Optimization", arXiv:2305.05013 (v2),
   https://arxiv.org/abs/2305.05013v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05013.Model
public import Papers.arxiv_2305_05013.Architectures
public import Papers.arxiv_2305_05013.TreeOptimization
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Source Formalization Notes: Counterexamples and Sharp Repairs

This module documents and formally verifies five boundary refinements and algebraic corrections
for Nerini, Shen, Li, and Clerckx (`arXiv:2305.05013v2`), providing compiling counterexamples on
the paper's canonical carriers and linking to the sharp repaired statements (see
`Papers/arxiv_2305_05013/README.md`, `## Formalization Notes`):

1. **Lemma 1 (`\label{lem:connected}`, `main.tex:441-443` & `main.tex:1144-1190`; specifically
   `main.tex:435-443` & `main.tex:1182-1189`)**: Section III.A and Appendix A state without an
   explicit generic-channel qualification that a BD-RIS achieves the MISO upper bound $\bar{P}_R$
   for *every* channel realization if and only if its graph $\mathcal{G}$ is connected. While
   connectedness is unconditionally necessary for $N \ge 2$ and sufficient on the open dense
   non-collinear locus, unconditional universal optimality does not hold even on the $N = 3$ path
   tree $P_3$ (`tridiagonalGraph 3`): for $\mathbf{h}_{RI} = [0, 0, 1]$ and
   $\mathbf{H}_{IT} = [1, 0, 0]^T$, achieving $\bar{P}_R = 1$ requires
   $\boldsymbol{\Theta} e_0 = e^{j\phi} e_2$, which under the Cayley transform forces
   $j Z_0 B_{0,0} = 1$, impossible for real $B_{0,0}$.
2. **Proposition 1 (`\label{pro:N-1}`, `main.tex:448-450` & `main.tex:1191-1203`)**: Under the
   strict universal definition `IsMISOOptimal` (requiring $\bar{P}_R$ for *every* channel
   realization), no BD-RIS graph on $N = 3$ ports with at most $N - 1 = 2$ edges is MISO optimal
   (connected or disconnected): any such graph omits at least one pair $\{a, b\}$ of distinct
   ports, and on the point-to-point channel between $a$ and $b$ the Cayley relation forces
   $j Z_0 B_{a,a} = 1$. The sharp edge lower bound holds for both `IsGenericallyMISOOptimal`
   (`genericallyMISOOptimal_ncard_edgeSet_ge`) and `IsMISOOptimal` (`misoOptimal_ncard_edgeSet_ge`),
   with minimum-edge attainment holding generically on trees
   (`tree_isGenericallyMISOOptimal_and_minEdges`).
3. **Propositions 2 and 3 (`\label{pro:rank1}`, `main.tex:742-755` &
   `main.tex:1205-1385`)**: Section IV.A and Appendices C–D state $\mathrm{rank}(\mathbf{A}) =
   2N - 1$ and $\mathrm{rank}([\mathbf{A} \mid \mathbf{b}]) = 2N - 1$ for every tree-connected RIS
   without explicitly carrying the edge non-collinearity hypothesis `TreeEdgeNonCollinear T α`
   (noted informally as holding "in general" / "with probability 1" at `main.tex:1222`,
   `main.tex:1290-1292`). For $N = 2$ and aligned unit channels
   $\mathbf{u}_{IT} = \hat{\mathbf{h}}_{RI}^H = (1/\sqrt{2}, 1/\sqrt{2})^T$, both ranks drop to
   $2 < 3 = 2N - 1$. The sharp characterizations are given in `treeSystemMatrix_rank_eq_iff` and
   `augmentedMatrix_rank_eq`.
4. **Global phase non-uniqueness of optimal susceptance (`main.tex:164-166`, `main.tex:634-637`,
   `main.tex:666-668`, `main.tex:786-789`)**: Section I and Section IV.A state that there is "one
   and only one global optimal solution" $\mathbf{B}$ achieving $\bar{P}_R$ for a tree-connected
   RIS, treating $\hat{\mathbf{h}}_{RI}^H = \boldsymbol{\Theta} \mathbf{u}_{IT}$
   (`\eqref{eq:optimal fully}`, `main.tex:642-644`) as both necessary and sufficient. Because the
   received power $P_T |\mathbf{h}_{RI} \boldsymbol{\Theta} \mathbf{H}_{IT} \mathbf{w}|^2$ is
   invariant under replacing $\hat{\mathbf{h}}_{RI}^H$ by $e^{j\phi}\hat{\mathbf{h}}_{RI}^H$,
   fixing $\zeta = 1$ selects one canonical optimal $\mathbf{B}$ (`algBDesign_unique`), whereas
   different global phases yield distinct optimal susceptance matrices even on $N = 2$, $M = 1$,
   $T = P_2$, $Z_0 = 50\,\Omega$ with $\bar{P}_R = P_T$ (`erratum_optimal_phase_nonunique`).
5. **Appendix D (`main.tex:1300-1336` & `main.tex:1375-1384`)**: Appendix D
   (`main.tex:1375-1384`) writes $+j Z_0(|\hat{h}_{RI,n}|^2 - |u_{IT,n}|^2)$, which contains an
   extraneous imaginary unit $j$ relative to the exact real identity
   $+Z_0(|\hat{h}_{RI,n}|^2 - |u_{IT,n}|^2) = -Z_0(|u_{IT,n}|^2 - |\hat{h}_{RI,n}|^2)$ (not an
   opposite sign relative to $+Z_0(|\hat{h}_{RI,n}|^2 - |u_{IT,n}|^2)$). Furthermore, the row
   scaling $\mathbf{r}_{N+n} - (\Im[\boldsymbol{\alpha}]_n /
   \Re[\boldsymbol{\alpha}]_n)\mathbf{r}_n$ (`main.tex:1300-1336`) divides by zero whenever
   $\Re[\boldsymbol{\alpha}]_n = 0$ (e.g. on purely real channels).
-/

public section

namespace Papers.arxiv_2305_05013

open Complex Matrix SimpleGraph

section Lemma1Counterexample

/-- Channel vector $\mathbf{h}_{RI} = [0, 0, 1] \in \mathbb{C}^{1 \times 3}$ for the $N = 3$
path-tree counterexample to unconditional MISO optimality (`\label{lem:connected}`,
`main.tex:435-443`, `arXiv:2305.05013v2`). -/
def erratumHRI : Matrix (Fin 1) (Fin 3) ℂ :=
  Matrix.of fun _ j ↦ if j = 2 then 1 else 0

/-- Unfolding lemma for `erratumHRI`. -/
theorem erratumHRI_def :
    erratumHRI = Matrix.of fun _ j ↦ if j = 2 then 1 else 0 := by
  unfold erratumHRI; rfl

/-- Entrywise evaluation of `erratumHRI`. -/
@[simp]
theorem erratumHRI_apply (i : Fin 1) (j : Fin 3) :
    erratumHRI i j = if j = 2 then 1 else 0 := by
  unfold erratumHRI; rfl

/-- Channel matrix $\mathbf{H}_{IT} = [1, 0, 0]^T \in \mathbb{C}^{3 \times 1}$ for the $N = 3$
path-tree counterexample to unconditional MISO optimality (`\label{lem:connected}`,
`main.tex:435-443`, `arXiv:2305.05013v2`). -/
def erratumHIT : Matrix (Fin 3) (Fin 1) ℂ :=
  Matrix.of fun i _ ↦ if i = 0 then 1 else 0

/-- Unfolding lemma for `erratumHIT`. -/
theorem erratumHIT_def :
    erratumHIT = Matrix.of fun i _ ↦ if i = 0 then 1 else 0 := by
  unfold erratumHIT; rfl

/-- Entrywise evaluation of `erratumHIT`. -/
@[simp]
theorem erratumHIT_apply (i : Fin 3) (j : Fin 1) :
    erratumHIT i j = if i = 0 then 1 else 0 := by
  unfold erratumHIT; rfl

/-- Boundary counterexample for Lemma 1 (`\label{lem:connected}`, `main.tex:435-443`,
`main.tex:1144-1190` / `main.tex:1182-1189`, `arXiv:2305.05013v2`): the $N = 3$ tridiagonal RIS
(`tridiagonalGraph 3`, a connected tree) does not achieve the MISO upper bound $\bar{P}_R = 1$ on
`(erratumHRI, erratumHIT)` at $Z_0 = 50\,\Omega$, confirming the generic non-collinearity
hypothesis in the sharp statement (see `Papers/arxiv_2305_05013/README.md`
`## Formalization Notes`). -/
theorem erratum_lem_connected_counterexample :
    (tridiagonalGraph 3).IsTree ∧
      ¬ AchievesMISOUpperBound z0Standard (tridiagonalGraph 3) erratumHRI erratumHIT ∧
      ¬ IsMISOOptimal z0Standard (tridiagonalGraph 3) (Fin 1) := by
  have hnot_ach :
      ¬ AchievesMISOUpperBound z0Standard (tridiagonalGraph 3) erratumHRI erratumHIT := by
    intro hach
    rcases hach with ⟨B, w, hB, hsupp, hw, hopt⟩
    have h1 := hopt 1 zero_le_one
    have hhRI_norm : vecNormSq (erratumHRI 0) = 1 := by
      rw [vecNormSq_def, Fin.sum_univ_three]
      simp
    have hHIT_op : 1 ≤ ‖erratumHIT.toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by
      let e0 : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℂ))
      have he0_norm : ‖e0‖ = 1 := by
        have hsq : ‖e0‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp [e0]
        nlinarith [norm_nonneg e0]
      have himg_sq : ‖erratumHIT.toEuclideanLin.toContinuousLinearMap e0‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [e0, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
      have hle := ContinuousLinearMap.le_opNorm erratumHIT.toEuclideanLin.toContinuousLinearMap e0
      rw [he0_norm, mul_one] at hle
      have hnonneg : 0 ≤ ‖erratumHIT.toEuclideanLin.toContinuousLinearMap e0‖ := norm_nonneg _
      nlinarith
    have hub : 1 ≤ receivedPowerUpperBound 1 erratumHRI erratumHIT := by
      rw [receivedPowerUpperBound_def, hhRI_norm, one_mul, one_mul]
      exact hHIT_op
    rw [← h1] at hub
    set Θ := cayleyScattering z0Standard B
    have hch : ((misoChannel erratumHRI Θ erratumHIT) *ᵥ w) 0 = Θ 2 0 * w 0 := by
      simp [misoChannel_def, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    have hw0_sq : Complex.normSq (w 0) = 1 := by
      rw [vecNormSq_def, Fin.sum_univ_one] at hw
      exact hw
    have hp_eq : receivedPower 1 erratumHRI Θ erratumHIT w = Complex.normSq (Θ 2 0) := by
      rw [receivedPower_def, hch, Complex.normSq_mul, hw0_sq, mul_one, one_mul]
    rw [hp_eq] at hub
    have hΘ_unit : Θ ∈ Matrix.unitaryGroup (Fin 3) ℂ := cayleyScattering_mem_unitaryGroup _ hB
    have hcol0 :
        Complex.normSq (Θ 0 0) + Complex.normSq (Θ 1 0) + Complex.normSq (Θ 2 0) = 1 := by
      have h00 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hΘ_unit) 0) 0
      have hre := congrArg Complex.re h00
      simp only [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_three, Matrix.one_apply_eq,
        Complex.one_re, Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
        Complex.conj_im] at hre
      simp only [Complex.normSq_apply]
      linarith
    have hΘ00 : Θ 0 0 = 0 := Complex.normSq_eq_zero.mp (by
      nlinarith [Complex.normSq_nonneg (Θ 0 0), Complex.normSq_nonneg (Θ 1 0)])
    have hΘ10 : Θ 1 0 = 0 := Complex.normSq_eq_zero.mp (by
      nlinarith [Complex.normSq_nonneg (Θ 0 0), Complex.normSq_nonneg (Θ 1 0)])
    let u : Fin 3 → ℂ := Pi.single 0 1
    let v : Fin 3 → ℂ := (Θ 2 0) • Pi.single 2 1
    have hΘu : Θ *ᵥ u = v := by
      ext i
      fin_cases i <;>
        simp [u, v, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hΘ00, hΘ10]
    rw [cayleyScattering_mulVec_eq_iff z0Standard hB] at hΘu
    have hrow0 := congrFun hΘu 0
    have hnotadj02 : ¬ (tridiagonalGraph 3).Adj 0 2 := by
      simp [tridiagonalGraph_def, SimpleGraph.pathGraph_adj]
    have hB02 : B 0 2 = 0 := hsupp (by decide) hnotadj02
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, ofRealMatrix_apply, Pi.smul_apply,
      Pi.add_apply, Pi.sub_apply, u, v, Pi.single_apply, smul_eq_mul, hB02,
      Complex.ofReal_zero, zero_mul, add_zero] at hrow0
    have hre0 := congrArg Complex.re hrow0
    simp [z0Standard_def] at hre0
  exact ⟨tridiagonalGraph_isTree (by omega), hnot_ach,
    fun hiso ↦ hnot_ach (hiso erratumHRI erratumHIT)⟩

end Lemma1Counterexample

section Proposition1Counterexample

/-- Boundary counterexample for Proposition 1 (`\label{pro:N-1}`, `main.tex:448-450`,
`arXiv:2305.05013v2`): under the strict universal definition `IsMISOOptimal`, no BD-RIS graph
on $N = 3$ ports with at most $N - 1 = 2$ edges is MISO optimal (whether connected or
disconnected), because every such graph omits at least one pair $\{a, b\}$ of distinct vertices
and fails to achieve $\bar{P}_R = 1$ on the point-to-point channel between $a$ and $b$. -/
theorem erratum_pro_N1_universal_counterexample :
    ∀ G : SimpleGraph (Fin 3), G.edgeSet.ncard ≤ 2 → ¬ IsMISOOptimal z0Standard G (Fin 1) := by
  intro G hcard hiso
  have hex : ∃ a b : Fin 3, a ≠ b ∧ ¬ G.Adj a b := by
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    let E : Finset (Sym2 (Fin 3)) := {s(0, 1), s(0, 2), s(1, 2)}
    have hE_card : E.card = 3 := by decide
    classical
    by_contra hnone
    push Not at hnone
    have hadj01 : G.Adj 0 1 := hnone 0 1 h01
    have hadj02 : G.Adj 0 2 := hnone 0 2 h02
    have hadj12 : G.Adj 1 2 := hnone 1 2 h12
    have hE_sub : E ⊆ G.edgeFinset := by
      intro e he
      simp only [E, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> rw [SimpleGraph.mem_edgeFinset]
      · exact hadj01
      · exact hadj02
      · exact hadj12
    have hle : E.card ≤ G.edgeFinset.card := Finset.card_le_card hE_sub
    rw [← coe_edgeFinset, Set.ncard_coe_finset] at hcard
    omega
  obtain ⟨a, b, hab, hnotadj⟩ := hex
  let hRI : Matrix (Fin 1) (Fin 3) ℂ := Matrix.of fun _ k ↦ if k = b then 1 else 0
  let HIT : Matrix (Fin 3) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = a then 1 else 0
  rcases hiso hRI HIT with ⟨B, w, hB, hsupp, hw, hopt⟩
  have h1 := hopt 1 zero_le_one
  have hhRI_norm : vecNormSq (hRI 0) = 1 := by
    rw [vecNormSq_def, Fin.sum_univ_three]
    fin_cases b <;> simp [hRI]
  have hHIT_op : 1 ≤ ‖HIT.toEuclideanLin.toContinuousLinearMap‖ ^ 2 := by
    let e0 : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℂ))
    have he0_norm : ‖e0‖ = 1 := by
      have hsq : ‖e0‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [e0]
      nlinarith [norm_nonneg e0]
    have himg_sq : ‖HIT.toEuclideanLin.toContinuousLinearMap e0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      fin_cases a <;> simp [e0, HIT, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
    have hle := ContinuousLinearMap.le_opNorm HIT.toEuclideanLin.toContinuousLinearMap e0
    rw [he0_norm, mul_one] at hle
    have hnonneg : 0 ≤ ‖HIT.toEuclideanLin.toContinuousLinearMap e0‖ := norm_nonneg _
    nlinarith
  have hub : 1 ≤ receivedPowerUpperBound 1 hRI HIT := by
    rw [receivedPowerUpperBound_def, hhRI_norm, one_mul, one_mul]
    exact hHIT_op
  rw [← h1] at hub
  set Θ := cayleyScattering z0Standard B
  have hch : ((misoChannel hRI Θ HIT) *ᵥ w) 0 = Θ b a * w 0 := by
    fin_cases a <;> fin_cases b <;>
      simp [misoChannel_def, Matrix.mulVec, dotProduct, Matrix.mul_apply, hRI, HIT]
  have hw0_sq : Complex.normSq (w 0) = 1 := by
    rw [vecNormSq_def, Fin.sum_univ_one] at hw
    exact hw
  have hp_eq : receivedPower 1 hRI Θ HIT w = Complex.normSq (Θ b a) := by
    rw [receivedPower_def, hch, Complex.normSq_mul, hw0_sq, mul_one, one_mul]
  rw [hp_eq] at hub
  have hΘ_unit : Θ ∈ Matrix.unitaryGroup (Fin 3) ℂ := cayleyScattering_mem_unitaryGroup _ hB
  have hcol : ∑ i : Fin 3, Complex.normSq (Θ i a) = 1 := by
    have haa := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hΘ_unit) a) a
    have hre := congrArg Complex.re haa
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq, Complex.one_re,
      Complex.re_sum, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Complex.normSq_apply]
    ring
  have hsplit :
      Complex.normSq (Θ b a) + ∑ i ∈ Finset.univ.erase b, Complex.normSq (Θ i a) = 1 := by
    rw [Finset.add_sum_erase Finset.univ (fun i ↦ Complex.normSq (Θ i a)) (Finset.mem_univ b),
      hcol]
  have hrest0 : ∑ i ∈ Finset.univ.erase b, Complex.normSq (Θ i a) = 0 := by
    have hnn : 0 ≤ ∑ i ∈ Finset.univ.erase b, Complex.normSq (Θ i a) :=
      Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
    linarith
  have hΘ_zero : ∀ i : Fin 3, i ≠ b → Θ i a = 0 := by
    intro i hi
    exact Complex.normSq_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Complex.normSq_nonneg _)).mp hrest0 i
        (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩))
  let u : Fin 3 → ℂ := Pi.single a 1
  let v : Fin 3 → ℂ := (Θ b a) • Pi.single b 1
  have hΘu : Θ *ᵥ u = v := by
    ext i
    change (Θ *ᵥ Pi.single a 1) i = v i
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
    by_cases hib : i = b
    · subst hib
      simp [v]
    · simp [v, hib, hΘ_zero i hib]
  rw [cayleyScattering_mulVec_eq_iff z0Standard hB] at hΘu
  have hrowa := congrFun hΘu a
  have hBab : B a b = 0 := hsupp hab hnotadj
  have hlhs :
      (ofRealMatrix B *ᵥ ((Complex.I * (z0Standard : ℂ)) • (u + v))) a =
        (B a a : ℂ) * (Complex.I * (z0Standard : ℂ)) := by
    simp only [Matrix.mulVec, dotProduct, ofRealMatrix_apply, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, u, v, Pi.single_apply]
    rw [Finset.sum_eq_single a]
    · split_ifs <;> first | omega | ring
    · intro j _ hja
      by_cases hjb : j = b
      · subst hjb
        rw [hBab, Complex.ofReal_zero, zero_mul]
      · split_ifs <;> first | omega | ring
    · intro ha_mem; exact (ha_mem (Finset.mem_univ a)).elim
  have hrhs : (u - v) a = 1 := by
    dsimp only [u, v]
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Pi.single_apply]
    split_ifs <;> first | omega | ring
  rw [hlhs, hrhs] at hrowa
  have hre := congrArg Complex.re hrowa
  simp [z0Standard_def] at hre

end Proposition1Counterexample

section Proposition2And3Counterexample

/-- Aligned unit vector $(1/\sqrt{2}, 1/\sqrt{2})^T \in \mathbb{C}^2$ for the $N = 2$
rank-deficiency counterexample to unconditional Propositions 2 and 3 (`\label{pro:rank1}`,
`main.tex:742-755`, `arXiv:2305.05013v2`). -/
noncomputable def erratumAlignedVec : Fin 2 → ℂ :=
  fun _ ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ)

/-- Unfolding lemma for `erratumAlignedVec`. -/
theorem erratumAlignedVec_def :
    erratumAlignedVec = fun _ ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
  unfold erratumAlignedVec; rfl

/-- Entrywise evaluation of `erratumAlignedVec`. -/
@[simp]
theorem erratumAlignedVec_apply (i : Fin 2) :
    erratumAlignedVec i = (Real.sqrt 2 : ℂ)⁻¹ := by
  unfold erratumAlignedVec
  simp [one_div]

/-- Boundary counterexample for Propositions 2 and 3 (`\label{pro:rank1}`,
`main.tex:742-755` & `main.tex:1205-1385`, `arXiv:2305.05013v2`): on the unique $2$-element tree
$T = P_2$ (`tridiagonalGraph 2`), when $\mathbf{u}_{IT} = \hat{\mathbf{h}}_{RI}^H =
(1/\sqrt{2}, 1/\sqrt{2})^T$ have unit $\ell^2$-norm, `TreeEdgeNonCollinear T α` fails and both
$\mathrm{rank}(\mathbf{A})$ and $\mathrm{rank}([\mathbf{A} \mid \mathbf{b}])$ drop strictly
below $2N - 1 = 3$ (see `Papers/arxiv_2305_05013/README.md`, `## Formalization Notes`). -/
theorem erratum_pro_rank_counterexample :
    (tridiagonalGraph 2).IsTree ∧
      vecNormSq erratumAlignedVec = 1 ∧
      ¬ TreeEdgeNonCollinear (tridiagonalGraph 2)
        ((Complex.I * (z0Standard : ℂ)) • (erratumAlignedVec + erratumAlignedVec)) ∧
      (treeSystemMatrix (tridiagonalGraph 2)
        ((Complex.I * (z0Standard : ℂ)) • (erratumAlignedVec + erratumAlignedVec))).rank < 3 ∧
      (augmentedMatrix
        (treeSystemMatrix (tridiagonalGraph 2)
          ((Complex.I * (z0Standard : ℂ)) • (erratumAlignedVec + erratumAlignedVec)))
        (realImagVec (erratumAlignedVec - erratumAlignedVec))).rank < 3 := by
  set T := tridiagonalGraph 2
  set α := (Complex.I * (z0Standard : ℂ)) • (erratumAlignedVec + erratumAlignedVec)
  set β := erratumAlignedVec - erratumAlignedVec
  have hT : T.IsTree := tridiagonalGraph_isTree (by omega)
  have hnorm : vecNormSq erratumAlignedVec = 1 := by
    rw [vecNormSq_def, Fin.sum_univ_two]
    simp only [erratumAlignedVec_def, Complex.normSq_ofReal, ← sq, div_pow, one_pow,
      Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    norm_num
  have hnot_nc : ¬ TreeEdgeNonCollinear T α := by
    intro hnc
    have hadj01 : T.Adj 0 1 := by
      simp [T, tridiagonalGraph_def, SimpleGraph.pathGraph_adj]
    have him := hnc.2 0 1 hadj01
    apply him
    simp [α, z0Standard_def]
  have hrkA : (treeSystemMatrix T α).rank < 3 := by
    have hnot_inj : ¬ Function.Injective (treeSystemMatrix T α).mulVec := by
      rw [injective_treeSystemMatrix_mulVec_iff hT α]
      exact hnot_nc
    have hker_ne : LinearMap.ker (treeSystemMatrix T α).mulVecLin ≠ ⊥ := by
      intro hbot
      exact hnot_inj (LinearMap.ker_eq_bot.mp hbot)
    have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker (treeSystemMatrix T α).mulVecLin) :=
      Nat.pos_of_ne_zero (fun h0 ↦ hker_ne (Submodule.finrank_eq_zero.mp h0))
    have hrr := LinearMap.finrank_range_add_finrank_ker (treeSystemMatrix T α).mulVecLin
    have hcard : Fintype.card (Fin 2 ⊕ T.edgeSet) = 3 := by
      have htree := (SimpleGraph.isTree_iff_connected_and_card.mp hT).2
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin] at htree
      rw [Fintype.card_sum, Fintype.card_fin]
      omega
    rw [Module.finrank_fintype_fun_eq_card, hcard] at hrr
    change Module.finrank ℝ (LinearMap.range (treeSystemMatrix T α).mulVecLin) < 3
    omega
  have hrkAug : (augmentedMatrix (treeSystemMatrix T α) (realImagVec β)).rank < 3 := by
    have hb0 : realImagVec β = 0 := by
      ext ⟨p, k⟩
      fin_cases p <;> simp [β]
    rw [hb0, Matrix.rank_eq_finrank_span_cols]
    have hspan :
        Submodule.span ℝ (Set.range (augmentedMatrix (treeSystemMatrix T α) 0).col) =
          Submodule.span ℝ (Set.range (treeSystemMatrix T α).col) := by
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · rintro _ ⟨col | ⟨⟩, rfl⟩
        · exact Submodule.subset_span ⟨col, rfl⟩
        · have hzero_col : (augmentedMatrix (treeSystemMatrix T α) 0).col (Sum.inr ()) = 0 := rfl
          rw [hzero_col]
          exact Submodule.zero_mem _
      · rintro _ ⟨j, rfl⟩
        exact Submodule.subset_span ⟨Sum.inl j, rfl⟩
    rw [hspan, ← Matrix.rank_eq_finrank_span_cols]
    exact hrkA
  exact ⟨hT, hnorm, hnot_nc, hrkA, hrkAug⟩

end Proposition2And3Counterexample

section PhaseNonUniquenessCounterexample

/-- Unit vector $\mathbf{u} = (1/\sqrt{2}, -j/\sqrt{2})^T \in \mathbb{C}^2$ for the $N = 2$,
$M = 1$ phase non-uniqueness counterexample (`main.tex:164-166`, `main.tex:634-637`,
`main.tex:666-668`, `main.tex:786-789`, `arXiv:2305.05013v2`). -/
noncomputable def erratumPhaseVec : Fin 2 → ℂ :=
  ![((1 / Real.sqrt 2 : ℝ) : ℂ), -Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)]

/-- Unfolding lemma for `erratumPhaseVec`. -/
theorem erratumPhaseVec_def :
    erratumPhaseVec =
      ![((1 / Real.sqrt 2 : ℝ) : ℂ), -Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ)] := by
  unfold erratumPhaseVec; rfl

/-- Zero-coordinate evaluation of `erratumPhaseVec`. -/
@[simp]
theorem erratumPhaseVec_zero : erratumPhaseVec 0 = (Real.sqrt 2 : ℂ)⁻¹ := by
  unfold erratumPhaseVec
  simp [one_div]

/-- One-coordinate evaluation of `erratumPhaseVec`. -/
@[simp]
theorem erratumPhaseVec_one : erratumPhaseVec 1 = -(Complex.I * (Real.sqrt 2 : ℂ)⁻¹) := by
  unfold erratumPhaseVec
  simp [one_div]

/-- Receive channel $\mathbf{h}_{RI} = \mathbf{u}^H \in \mathbb{C}^{1 \times 2}$ for the
$N = 2$ phase non-uniqueness counterexample (`main.tex:634-637`, `arXiv:2305.05013v2`). -/
noncomputable def erratumPhaseHRI : Matrix (Fin 1) (Fin 2) ℂ :=
  Matrix.of fun _ j ↦ star (erratumPhaseVec j)

/-- Unfolding lemma for `erratumPhaseHRI`. -/
theorem erratumPhaseHRI_def :
    erratumPhaseHRI = Matrix.of fun _ j ↦ star (erratumPhaseVec j) := by
  unfold erratumPhaseHRI; rfl

/-- Entrywise evaluation of `erratumPhaseHRI`. -/
@[simp]
theorem erratumPhaseHRI_apply (i : Fin 1) (j : Fin 2) :
    erratumPhaseHRI i j = star (erratumPhaseVec j) := by
  unfold erratumPhaseHRI; rfl

/-- Transmit channel $\mathbf{H}_{IT} = \mathbf{u} \in \mathbb{C}^{2 \times 1}$ for the
$N = 2$ phase non-uniqueness counterexample (`main.tex:634-637`, `arXiv:2305.05013v2`). -/
noncomputable def erratumPhaseHIT : Matrix (Fin 2) (Fin 1) ℂ :=
  Matrix.of fun i _ ↦ erratumPhaseVec i

/-- Unfolding lemma for `erratumPhaseHIT`. -/
theorem erratumPhaseHIT_def :
    erratumPhaseHIT = Matrix.of fun i _ ↦ erratumPhaseVec i := by
  unfold erratumPhaseHIT; rfl

/-- Entrywise evaluation of `erratumPhaseHIT`. -/
@[simp]
theorem erratumPhaseHIT_apply (i : Fin 2) (j : Fin 1) :
    erratumPhaseHIT i j = erratumPhaseVec i := by
  unfold erratumPhaseHIT; rfl

/-- Boundary counterexample for global optimal susceptance uniqueness (`main.tex:164-166`,
`main.tex:634-637`, `main.tex:666-668`, `main.tex:786-789`, `arXiv:2305.05013v2`): without
fixing the global phase $\zeta = 1$ in `\eqref{eq:optimal fully}` ($\hat{\mathbf{h}}_{RI}^H =
\boldsymbol{\Theta}\mathbf{u}_{IT}$), the optimal susceptance matrix $\mathbf{B}$ achieving
$\bar{P}_R = P_T$ is not unique even on $N = 2$, $M = 1$, $T = P_2$ (`tridiagonalGraph 2`),
$Z_0 = 50\,\Omega$: both $\mathbf{B}_1 = \mathbf{0}$ (corresponding to $\zeta = 1$) and
$\mathbf{B}_2 = \mathrm{algBDesign}(P_2, Z_0, \mathbf{u}, j\mathbf{u}) \ne \mathbf{0}$
(corresponding to $\zeta = j$) achieve `receivedPowerUpperBound` for every $P_T \ge 0$. -/
theorem erratum_optimal_phase_nonunique :
    (tridiagonalGraph 2).IsTree ∧
      0 < vecNormSq (erratumPhaseHRI 0) ∧
      erratumPhaseHIT ≠ 0 ∧
      vecNormSq (fun _ : Fin 1 ↦ (1 : ℂ)) = 1 ∧
      (∀ PT : ℝ, receivedPowerUpperBound PT erratumPhaseHRI erratumPhaseHIT = PT) ∧
      ∃ B₁ B₂ : Matrix (Fin 2) (Fin 2) ℝ,
        B₁ ≠ B₂ ∧
        B₁.IsSymm ∧ B₁.IsGraphSupported (tridiagonalGraph 2) ∧
        B₂.IsSymm ∧ B₂.IsGraphSupported (tridiagonalGraph 2) ∧
        (∀ PT : ℝ, 0 ≤ PT →
          receivedPower PT erratumPhaseHRI (cayleyScattering z0Standard B₁) erratumPhaseHIT
            (fun _ ↦ 1) = receivedPowerUpperBound PT erratumPhaseHRI erratumPhaseHIT) ∧
        (∀ PT : ℝ, 0 ≤ PT →
          receivedPower PT erratumPhaseHRI (cayleyScattering z0Standard B₂) erratumPhaseHIT
            (fun _ ↦ 1) = receivedPowerUpperBound PT erratumPhaseHRI erratumPhaseHIT) := by
  set T := tridiagonalGraph 2
  set u := erratumPhaseVec
  set w : Fin 1 → ℂ := fun _ ↦ 1
  have hT : T.IsTree := tridiagonalGraph_isTree (by omega)
  have hr_sq : (Real.sqrt 2)⁻¹ ^ 2 = (2 : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
  have hu_norm : vecNormSq u = 1 := by
    rw [vecNormSq_def, Fin.sum_univ_two]
    dsimp only [u]
    rw [erratumPhaseVec_zero, erratumPhaseVec_one, Complex.normSq_neg, Complex.normSq_mul,
      Complex.normSq_I, one_mul, Complex.normSq_inv, Complex.normSq_ofReal, ← sq,
      Real.sq_sqrt (by norm_num)]
    norm_num
  have hsum_u : Complex.normSq (u 0) + Complex.normSq (u 1) = 1 := by
    simpa [vecNormSq_def, Fin.sum_univ_two] using hu_norm
  have hhRI_norm : vecNormSq (erratumPhaseHRI 0) = 1 := by
    rw [vecNormSq_def, Fin.sum_univ_two]
    simp only [erratumPhaseHRI_apply, Complex.star_def, Complex.normSq_conj]
    exact hsum_u
  have hhRI_pos : 0 < vecNormSq (erratumPhaseHRI 0) := by
    rw [hhRI_norm]; exact zero_lt_one
  have hHIT_ne : erratumPhaseHIT ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    rw [erratumPhaseHIT_apply, erratumPhaseVec_zero, Matrix.zero_apply, inv_eq_zero,
      Complex.ofReal_eq_zero] at h00
    exact (Real.sqrt_pos.mpr (by norm_num)).ne' h00
  have hw_norm : vecNormSq w = 1 := by
    rw [vecNormSq_def, Fin.sum_univ_one]
    dsimp only [w]
    exact Complex.normSq_one
  have hHIT_op : ‖erratumPhaseHIT.toEuclideanLin.toContinuousLinearMap‖ = 1 := by
    let M := erratumPhaseHIT.toEuclideanLin.toContinuousLinearMap
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound M zero_le_one fun x ↦ ?_
      have hMx_sq : ‖M x‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
          Fin.sum_univ_one]
        have hMx_i : ∀ i : Fin 2, ‖M x i‖ ^ 2 = Complex.normSq (u i) * ‖x 0‖ ^ 2 := fun i ↦ by
          have h1 : M x i = (erratumPhaseHIT *ᵥ x.ofLp) i := by
            simp [M, Matrix.toEuclideanLin]
          have h2 : (erratumPhaseHIT *ᵥ x.ofLp) i = u i * x.ofLp 0 := by
            rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_one, erratumPhaseHIT_apply]
          have hval : M x i = u i * x 0 := h1.trans h2
          rw [hval, norm_mul, mul_pow, ← Complex.normSq_eq_norm_sq]
        rw [hMx_i 0, hMx_i 1, ← add_mul, hsum_u, one_mul]
      nlinarith [norm_nonneg (M x), norm_nonneg x]
    · let e0 : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 w
      have he0_norm : ‖e0‖ = 1 := by
        have hsq : ‖e0‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
          have h0 : ‖e0 0‖ = 1 := by
            change ‖(1 : ℂ)‖ = 1
            exact norm_one
          rw [h0, one_pow]
        nlinarith [norm_nonneg e0]
      have hMe0_norm : ‖M e0‖ = 1 := by
        have hsq : ‖M e0‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          have hMe0_i : ∀ i : Fin 2, ‖M e0 i‖ ^ 2 = Complex.normSq (u i) := fun i ↦ by
            have h1 : M e0 i = (erratumPhaseHIT *ᵥ e0.ofLp) i := by
              simp [M, Matrix.toEuclideanLin]
            have h2 : (erratumPhaseHIT *ᵥ e0.ofLp) i = u i := by
              rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_one, erratumPhaseHIT_apply]
              simp [e0, w, u]
            rw [h1.trans h2, ← Complex.normSq_eq_norm_sq]
          rw [hMe0_i 0, hMe0_i 1]
          exact hsum_u
        nlinarith [norm_nonneg (M e0)]
      have hle := ContinuousLinearMap.le_opNorm M e0
      rwa [hMe0_norm, he0_norm, mul_one] at hle
  have hub_eq : ∀ PT : ℝ, receivedPowerUpperBound PT erratumPhaseHRI erratumPhaseHIT = PT := by
    intro PT
    rw [receivedPowerUpperBound_def, hhRI_norm, hHIT_op, one_pow, mul_one, mul_one]
  have hnc : TreeEdgeNonCollinear T ((Complex.I * (z0Standard : ℂ)) • (u + Complex.I • u)) := by
    set α := (Complex.I * (z0Standard : ℂ)) • (u + Complex.I • u)
    have hr_pos : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
    refine ⟨fun v ↦ ?_, fun a b hadj ↦ ?_⟩
    · fin_cases v
      · intro h0
        have hre : (α 0).re = 0 := by simpa using congrArg Complex.re h0
        have hval : (α 0).re = -(50 * (Real.sqrt 2)⁻¹) := by
          simp only [α, Pi.smul_apply, Pi.add_apply, smul_eq_mul, u, erratumPhaseVec_zero,
            z0Standard_def, ← Complex.ofReal_inv, Complex.mul_re, Complex.mul_im, Complex.I_re,
            Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im]
          ring
        linarith
      · intro h1
        have hre : (α 1).re = 0 := by simpa using congrArg Complex.re h1
        have hval : (α 1).re = 50 * (Real.sqrt 2)⁻¹ := by
          simp only [α, Pi.smul_apply, Pi.add_apply, smul_eq_mul, u, erratumPhaseVec_one,
            z0Standard_def, ← Complex.ofReal_inv, Complex.mul_re, Complex.mul_im, Complex.I_re,
            Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
            Complex.neg_re, Complex.neg_im]
          ring
        linarith
    · have him01 : (star (α 0) * α 1).im ≠ 0 := by
        have him_eq : (star (α 0) * α 1).im = -5000 * (Real.sqrt 2)⁻¹ ^ 2 := by
          simp only [α, Pi.smul_apply, Pi.add_apply, smul_eq_mul, u, erratumPhaseVec_zero,
            erratumPhaseVec_one, z0Standard_def, ← Complex.ofReal_inv, Complex.star_def,
            Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re,
            Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, Complex.ofReal_im]
          ring
        rw [him_eq, hr_sq]
        norm_num
      fin_cases a <;> fin_cases b
      · simp [T, tridiagonalGraph_def] at hadj
      · exact him01
      · intro h10
        apply him01
        have h10' : (star (α 1) * α 0).im = 0 := by simpa using h10
        have hconj : (star (star (α 1) * α 0)).im = 0 := by
          change (starRingEnd ℂ (star (α 1) * α 0)).im = 0
          rw [Complex.conj_im, h10', neg_zero]
        rw [star_mul, star_star] at hconj
        exact hconj
      · simp [T, tridiagonalGraph_def] at hadj
  let B₁ : Matrix (Fin 2) (Fin 2) ℝ := 0
  let B₂ : Matrix (Fin 2) (Fin 2) ℝ := algBDesign T z0Standard u (Complex.I • u)
  have hB₁_symm : B₁.IsSymm := Matrix.isSymm_zero
  have hB₁_supp : B₁.IsGraphSupported T := fun _ _ _ _ ↦ rfl
  have hB₂_symm : B₂.IsSymm := algBDesign_isSymm T z0Standard u (Complex.I • u)
  have hB₂_supp : B₂.IsGraphSupported T :=
    algBDesign_isGraphSupported T z0Standard u (Complex.I • u)
  have hnorm_Iu : vecNormSq u = vecNormSq (Complex.I • u) := by
    rw [vecNormSq_def, vecNormSq_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, Complex.normSq_I, one_mul]
  have hΘ₂ : cayleyScattering z0Standard B₂ *ᵥ u = Complex.I • u :=
    algBDesign_cayley_mulVec (by omega : 0 < 2) hT z0Standard hnorm_Iu hnc
  have hne : B₁ ≠ B₂ := by
    intro heq
    have hmul : cayleyScattering z0Standard B₁ *ᵥ u = cayleyScattering z0Standard B₂ *ᵥ u := by
      rw [heq]
    have hLHS : cayleyScattering z0Standard B₁ *ᵥ u = u := by
      dsimp only [B₁]
      rw [cayleyScattering_zero, Matrix.one_mulVec]
    rw [hLHS, hΘ₂] at hmul
    have h0 := congrFun hmul 0
    have hre := congrArg Complex.re h0
    simp only [u, Pi.smul_apply, smul_eq_mul, erratumPhaseVec_zero, ← Complex.ofReal_inv,
      Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] at hre
    have hpos : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
    linarith
  have hstar_u_dot : ∑ k : Fin 2, star (u k) * u k = 1 := by
    rw [Fin.sum_univ_two]
    have h01 : star (u 0) * u 0 + star (u 1) * u 1 =
        ((Complex.normSq (u 0) + Complex.normSq (u 1) : ℝ) : ℂ) := by
      have hm0 : star (u 0) * u 0 = (Complex.normSq (u 0) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj]
      have hm1 : star (u 1) * u 1 = (Complex.normSq (u 1) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj]
      rw [hm0, hm1, Complex.ofReal_add]
    rw [h01, hsum_u, Complex.ofReal_one]
  have hHIT_w : erratumPhaseHIT *ᵥ w = u := by
    ext i
    rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_one, erratumPhaseHIT_apply]
    dsimp only [u, w]
    exact mul_one _
  refine ⟨hT, hhRI_pos, hHIT_ne, hw_norm, hub_eq, B₁, B₂, hne, hB₁_symm, hB₁_supp,
    hB₂_symm, hB₂_supp, ?_, ?_⟩
  · intro PT _
    have hch : ((misoChannel erratumPhaseHRI (cayleyScattering z0Standard B₁) erratumPhaseHIT) *ᵥ
        w) 0 = 1 := by
      rw [misoChannel_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        hHIT_w]
      dsimp only [B₁]
      rw [cayleyScattering_zero, Matrix.one_mulVec, Matrix.mulVec_apply_eq_sum]
      simp only [erratumPhaseHRI_apply, u]
      exact hstar_u_dot
    rw [receivedPower_def, hch, Complex.normSq_one, mul_one, hub_eq]
  · intro PT _
    have hch : ((misoChannel erratumPhaseHRI (cayleyScattering z0Standard B₂) erratumPhaseHIT) *ᵥ
        w) 0 = Complex.I := by
      rw [misoChannel_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        hHIT_w, hΘ₂]
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_apply_eq_sum]
      simp only [erratumPhaseHRI_apply, u]
      rw [hstar_u_dot, mul_one]
    rw [receivedPower_def, hch, Complex.normSq_I, mul_one, hub_eq]

end PhaseNonUniquenessCounterexample

section AppendixDCounterexample

/-- Corrected Appendix D identity (`main.tex:1375-1384`, `arXiv:2305.05013v2`):
for $\alpha = j Z_0 (u + h)$ and $\beta = u - h$, the real determinant
$\Re(\alpha)\Im(\beta) - \Im(\alpha)\Re(\beta)$ equals the real quantity
$+Z_0(|h|^2 - |u|^2) = -Z_0(|u|^2 - |h|^2)$, matching the sign of $+Z_0(|h|^2 - |u|^2)$ without
the extraneous imaginary unit $j$ written in Appendix D
(`+j Z_0 (|\hat{h}_{RI,n}|^2 - |u_{IT,n}|^2)`). -/
theorem erratum_appendix_d_sign_identity (Z0 : ℝ) (u h : ℂ) :
    ((Complex.I * (Z0 : ℂ)) * (u + h)).re * (u - h).im -
      ((Complex.I * (Z0 : ℂ)) * (u + h)).im * (u - h).re =
        Z0 * (Complex.normSq h - Complex.normSq u) := by
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.normSq_apply]
  ring

/-- Appendix D counterexample (`main.tex:1300-1336` & `main.tex:1375-1384`,
`arXiv:2305.05013v2`): for $Z_0 = 50$, $u = 1$, and $h = 0$, we have $\Re(\alpha) = 0$ (so the row
scaling dividing by $\Re(\alpha)$ at `main.tex:1300-1336` divides by zero),
$\Re(\alpha)\Im(\beta) - \Im(\alpha)\Re(\beta) = -50 \in \mathbb{R}$, and this real value differs
from the compiled complex expression $+j Z_0 (|h|^2 - |u|^2) = -50 j$ in Appendix D at
`main.tex:1375-1384` (see `Papers/arxiv_2305_05013/README.md`, `## Formalization Notes`). -/
theorem erratum_appendix_d_real_channel_zero_re :
    let α : ℂ := (Complex.I * (z0Standard : ℂ)) * ((1 : ℂ) + 0)
    let β : ℂ := (1 : ℂ) - 0
    α.re = 0 ∧
      α.re * β.im - α.im * β.re = -50 ∧
      ((α.re * β.im - α.im * β.re : ℝ) : ℂ) ≠
        Complex.I * (z0Standard : ℂ) *
          ((Complex.normSq (0 : ℂ) - Complex.normSq (1 : ℂ) : ℝ) : ℂ) := by
  refine ⟨?_, ?_, ?_⟩
  · simp
  · simp [z0Standard_def]
  · intro h
    have him := congrArg Complex.im h
    simp only [Complex.ofReal_im, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.normSq_zero, Complex.normSq_one, z0Standard_def] at him
    norm_num at him

end AppendixDCounterexample

end Papers.arxiv_2305_05013
