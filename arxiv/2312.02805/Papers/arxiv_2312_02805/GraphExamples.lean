module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Avena, Rajat Subhra Hazra, Nandan
   Malhotra, "Limiting Spectra of inhomogeneous random graphs", arXiv:2312.02805 (v1),
   https://arxiv.org/abs/2312.02805. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02805.DenseStieltjes
public import Papers.arxiv_2312_02805.RankOneExamples

import Mathlib.MeasureTheory.Integral.Pi

/-!
# Random Graph Examples 2–5, Coupling Reductions, and Joint Non-Vacuity Witness

Formalizes Section 2.3 Examples 2–5 of `arXiv:2312.02805v1` under standard Lean axioms:

1. **Example 2 (Chung–Lu random graph, `main.tex:726–762`)**: connectivity kernel
   `chungLuKernel x y = min (max x 0 * max y 0) 1`, degree-normalized weights and sparsity scale
   `chungLuWeights`, `chungLuEps`, weak convergence in probability to `sparseLSD chungLuKernel`,
   repaired even-moment expansion with vertex degrees `deg_{G_{γπ}}(U)`, identification of
   `denseLSD chungLuKernel μ_w` with the rank-1 free multiplicative convolution `μ_s ⊠ μ_W`, and
   the counterexample `chungLu_blockSize_vs_degree_counterexample` on `SS_1(4)` showing block size
   `#U` cannot replace graph degree `deg_{G_{γπ}}(U)` in `main.tex:744, 758`.
2. **Examples 3 & 4 (Generalized Random Graph & Norros–Reittu, `main.tex:774–860`)**: law
   invariance of empirical spectral convergence across `IsSymmetricBernoulliMatrix` realizations,
   edge-probability comparison bounds `chungLuEdgeProb_sub_grgEdgeProb_le` and
   `nrEdgeProb_sub_grgEdgeProb_le`, coupled expected cubic Lévy bounds, and weak convergence in
   probability of both GRG and Norros–Reittu scaled adjacency spectra to `sparseLSD chungLuKernel`.
3. **Example 5 & Joint Non-Vacuity (`main.tex:868–894`)**: uniform grid weights `w_i = i / N`
   converging to `uniformMeasure 0 1`, sparse convergence for general `IsIERKernel`, and the
   non-degenerate rank-2 kernel `f(x, y) = r_1(x) r_1(y) + r_2(x) r_2(y)` from Figure 3 witnessing
   all headline theorems (Theorems 2.1, 2.6, 2.7, Proposition 2.2(b), Corollaries 2.8–2.9) jointly.

## Source correspondence & errata

`main.tex` (`arXiv:2312.02805v1`), Section 2.3:
* Example 2 (`main.tex:726–762`): `chungLuKernel`, `tendstoSpectralDistributionInProb_chungLu`,
  `integral_pow_two_mul_sparseLSD_chungLu`, `denseLSD_chungLu_eq_rankOne`,
  `chungLu_blockSize_vs_degree_counterexample`.
* Examples 3 & 4 (`main.tex:774–860`): `grgEdgeProb`, `nrEdgeProb`,
  `integral_levyDist_pow_three_chungLu_grg_le`, `integral_levyDist_pow_three_grg_nr_le`,
  `tendstoSpectralDistributionInProb_grg`, `tendstoSpectralDistributionInProb_nr`.
* Example 5 (`main.tex:868–894`): `uniformGridWeights`, `uniformProbMeasure`,
  `hasLimitingWeightLaw_uniformGridWeights`, `tendstoSpectralDistributionInProb_uniformGrid_sparse`,
  `figRankTwoKernel`, `main_theorems_joint_nonvacuity_witness`.
-/

public section

noncomputable section

open Complex Filter Finset Matrix MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2312_02805

/-! ### 1. Example 2: Chung–Lu random graph and block-size vs. degree counterexample -/

/-- Chung–Lu connectivity kernel `f(x, y) = (x y) ∧ 1` extended continuously to `ℝ²` via clamping
negative inputs to `0`. -/
def chungLuKernel (x y : ℝ) : ℝ := min (max x 0 * max y 0) 1

theorem chungLuKernel_def (x y : ℝ) : chungLuKernel x y = min (max x 0 * max y 0) 1 := by rfl

@[simp]
theorem chungLuKernel_apply (x y : ℝ) : chungLuKernel x y = min (max x 0 * max y 0) 1 := by rfl

/-- On `[0, 1]²`, `chungLuKernel x y` equals the rank-1 product `x * y`. -/
theorem chungLuKernel_eq_mul_of_mem_Icc {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) : chungLuKernel x y = x * y := by
  rw [chungLuKernel_def, max_eq_left hx.1, max_eq_left hy.1,
    min_eq_left ((mul_le_mul hx.2 hy.2 hy.1 zero_le_one).trans_eq (one_mul 1))]

/-- `chungLuKernel` satisfies `IsIERKernel` with uniform bound `1`. -/
theorem isIERKernel_chungLuKernel : IsIERKernel chungLuKernel := by
  rw [isIERKernel_def]
  refine ⟨fun x y _ _ ↦ by rw [chungLuKernel_def, chungLuKernel_def, mul_comm],
    fun x y _ _ ↦ le_min (mul_nonneg (le_max_right x 0) (le_max_right y 0)) zero_le_one,
    ?_, ⟨1, zero_lt_one, fun _ _ _ _ ↦ min_le_right _ _⟩⟩
  exact (((continuous_fst.max continuous_const).mul
    (continuous_snd.max continuous_const)).min continuous_const).continuousOn

/-- Total degree `m_1(N) = ∑_{i < N} d_N(i)` of a degree array `d`. -/
def totalDegree (d : ℕ → ℕ → ℝ) (N : ℕ) : ℝ := ∑ i : Fin N, d N i.val

theorem totalDegree_def (d : ℕ → ℕ → ℝ) (N : ℕ) :
    totalDegree d N = ∑ i : Fin N, d N i.val := by rfl

/-- Maximum degree `m_∞(N) = max_{i < N} d_N(i)` of a degree array `d` (`0` for `N = 0`). -/
def maxDegree (d : ℕ → ℕ → ℝ) (N : ℕ) : ℝ :=
  if h : 0 < N then Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun i : Fin N ↦ d N i.val) else 0

theorem maxDegree_def (d : ℕ → ℕ → ℝ) (N : ℕ) :
    maxDegree d N = if h : 0 < N then
      Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun i : Fin N ↦ d N i.val) else 0 := by rfl

/-- Sum of squared degrees `m_2(N) = ∑_{i < N} d_N(i)²`. -/
def sumSqDegree (d : ℕ → ℕ → ℝ) (N : ℕ) : ℝ := ∑ i : Fin N, (d N i.val) ^ 2

theorem sumSqDegree_def (d : ℕ → ℕ → ℝ) (N : ℕ) :
    sumSqDegree d N = ∑ i : Fin N, (d N i.val) ^ 2 := by rfl

/-- Normalized Chung–Lu vertex weights `w_N(i) = d_N(i) / m_∞(N)`. -/
def chungLuWeights (d : ℕ → ℕ → ℝ) (N i : ℕ) : ℝ := d N i / maxDegree d N

theorem chungLuWeights_def (d : ℕ → ℕ → ℝ) (N i : ℕ) :
    chungLuWeights d N i = d N i / maxDegree d N := by rfl

/-- Chung–Lu sparsity scale `ε_N = m_∞(N)² / m_1(N)`. -/
def chungLuEps (d : ℕ → ℕ → ℝ) (N : ℕ) : ℝ := (maxDegree d N) ^ 2 / totalDegree d N

theorem chungLuEps_def (d : ℕ → ℕ → ℝ) (N : ℕ) :
    chungLuEps d N = (maxDegree d N) ^ 2 / totalDegree d N := by rfl

/-- Chung–Lu connection probability `p_{ij}^{cl} = min (max (d_i d_j / m_1) 0) 1`. -/
def chungLuEdgeProb (d : ℕ → ℕ → ℝ) (N i j : ℕ) : ℝ :=
  min (max (d N i * d N j / totalDegree d N) 0) 1

theorem chungLuEdgeProb_def (d : ℕ → ℕ → ℝ) (N i j : ℕ) :
    chungLuEdgeProb d N i j = min (max (d N i * d N j / totalDegree d N) 0) 1 := by rfl

private lemma le_maxDegree {d : ℕ → ℕ → ℝ} {N : ℕ} (i : Fin N) :
    d N i.val ≤ maxDegree d N := by
  have hN : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ (h0 ▸ i).elim0
  rw [maxDegree_def]; split_ifs
  exact Finset.le_sup' (fun k : Fin N ↦ d N k.val) (Finset.mem_univ i)

private lemma totalDegree_le_mul_maxDegree {d : ℕ → ℕ → ℝ} (N : ℕ) :
    totalDegree d N ≤ (N : ℝ) * maxDegree d N := by
  rw [totalDegree_def]
  exact (Finset.sum_le_sum fun i _ ↦ le_maxDegree i).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])

private lemma sumSqDegree_le_maxDegree_mul_totalDegree {d : ℕ → ℕ → ℝ} {N : ℕ}
    (hd : ∀ i : Fin N, 0 ≤ d N i.val) :
    sumSqDegree d N ≤ maxDegree d N * totalDegree d N := by
  rw [sumSqDegree_def, totalDegree_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [sq, mul_comm]
  exact mul_le_mul_of_nonneg_right (le_maxDegree i) (hd i)

/-- Under positive `m_1(N)` and `m_∞(N)` with non-negative degrees, `ierEdgeProb` for
`chungLuKernel` and `chungLuWeights` matches `chungLuEdgeProb`. -/
theorem ierEdgeProb_chungLu_eq {d : ℕ → ℕ → ℝ} {N : ℕ} (hd : ∀ i : Fin N, 0 ≤ d N i.val)
    (hm1 : 0 < totalDegree d N) (hminf : 0 < maxDegree d N) (i j : Fin N) :
    ierEdgeProb (chungLuEps d N) chungLuKernel (chungLuWeights d N) i.val j.val =
      chungLuEdgeProb d N i.val j.val := by
  have hwi : chungLuWeights d N i.val ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (hd i) hminf.le, (div_le_one hminf).mpr (le_maxDegree i)⟩
  have hwj : chungLuWeights d N j.val ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (hd j) hminf.le, (div_le_one hminf).mpr (le_maxDegree j)⟩
  rw [ierEdgeProb_def, chungLuKernel_eq_mul_of_mem_Icc hwi hwj, chungLuEdgeProb_def,
    chungLuEps_def, chungLuWeights_def, chungLuWeights_def]
  congr 2
  field_simp [hminf.ne', hm1.ne']

/-- When `m_∞(N)² ≤ m_1(N)`, `chungLuEdgeProb` simplifies to `d_i d_j / m_1`. -/
theorem chungLuEdgeProb_eq_div {d : ℕ → ℕ → ℝ} {N : ℕ} (hd : ∀ i : Fin N, 0 ≤ d N i.val)
    (hm1 : 0 < totalDegree d N) (hle : (maxDegree d N) ^ 2 ≤ totalDegree d N) (i j : Fin N) :
    chungLuEdgeProb d N i.val j.val = d N i.val * d N j.val / totalDegree d N := by
  have hnn : 0 ≤ d N i.val * d N j.val / totalDegree d N :=
    div_nonneg (mul_nonneg (hd i) (hd j)) hm1.le
  have h1 : d N i.val * d N j.val / totalDegree d N ≤ 1 := by
    rw [div_le_one hm1]
    have hminf_nn : 0 ≤ maxDegree d N := (hd i).trans (le_maxDegree i)
    calc d N i.val * d N j.val ≤ maxDegree d N * maxDegree d N :=
          mul_le_mul (le_maxDegree i) (le_maxDegree j) (hd j) hminf_nn
      _ = (maxDegree d N) ^ 2 := (sq _).symm
      _ ≤ totalDegree d N := hle
  rw [chungLuEdgeProb_def, max_eq_left hnn, min_eq_left h1]

/-- **Example 2 (Chung–Lu LSD convergence, `main.tex:739`)**: under `IsSparseScaling (chungLuEps d)
lam` and `HasLimitingWeightLaw (chungLuWeights d) μ_w`, the empirical spectral distribution of the
scaled Chung–Lu adjacency matrix converges weakly in probability to
`sparseLSD chungLuKernel μ_w lam`. -/
theorem tendstoSpectralDistributionInProb_chungLu {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {d : ℕ → ℕ → ℝ} {lam : ℝ} {μ_w : ProbabilityMeasure ℝ}
    (hε : IsSparseScaling (chungLuEps d) lam) (hw : HasLimitingWeightLaw (chungLuWeights d) μ_w)
    (hM : IsIERAdjacencyEnsemble P M (chungLuEps d) chungLuKernel (chungLuWeights d)) :
    TendstoSpectralDistributionInProb (fun N ↦ P (N + 1))
      (fun N ω ↦ sparseScaledAdj lam (M (N + 1) ω))
      (fun N ω ↦ hM.isHermitian_sparseScaledAdj lam (N + 1) ω)
      (sparseLSD chungLuKernel μ_w lam : Measure ℝ) :=
  tendstoSpectralDistributionInProb_sparseScaledAdj hε isIERKernel_chungLuKernel hw hM

private lemma prod_sym2_mul_eq_prod_pow_deg {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag) (g : V → ℝ) :
    (∏ e ∈ E, Sym2.lift ⟨fun a b ↦ g a * g b, fun _ _ ↦ mul_comm _ _⟩ e) =
      ∏ v : V, g v ^ (E.filter fun e ↦ v ∈ e).card := by
  classical
  induction E using Finset.induction_on with
  | empty => simp
  | insert e E he ih =>
    have hdiag : ¬ e.IsDiag := hE e (Finset.mem_insert_self e E)
    have ih' := ih fun e' he' ↦ hE e' (Finset.mem_insert_of_mem he')
    rw [Finset.prod_insert he, ih']
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by simpa [Sym2.mk_isDiag_iff] using hdiag
      simp only [Sym2.lift_mk]
      have hdeg (v : V) : (Finset.filter (fun e' ↦ v ∈ e') (insert s(a, b) E)).card =
          (Finset.filter (fun e' ↦ v ∈ e') E).card + (if v = a ∨ v = b then 1 else 0) := by
        by_cases hv : v ∈ s(a, b)
        · have hveq : v = a ∨ v = b := by simpa [Sym2.mem_iff] using hv
          have hfil : Finset.filter (fun e' ↦ v ∈ e') (insert s(a, b) E) =
              insert s(a, b) (Finset.filter (fun e' ↦ v ∈ e') E) := by
            ext e'; simp only [Finset.mem_filter, Finset.mem_insert]; aesop
          rw [hfil, Finset.card_insert_of_notMem (fun h ↦ he (Finset.mem_filter.mp h).1),
            ite_eq_left_iff.mpr fun h ↦ absurd hveq h]
        · have hvne : ¬ (v = a ∨ v = b) := by simpa [Sym2.mem_iff] using hv
          have hfil : Finset.filter (fun e' ↦ v ∈ e') (insert s(a, b) E) =
              Finset.filter (fun e' ↦ v ∈ e') E := by
            ext e'; simp only [Finset.mem_filter, Finset.mem_insert]; aesop
          rw [hfil, ite_eq_right_iff.mpr fun h ↦ absurd h hvne, add_zero]
      simp_rw [hdeg]
      have hsplit : ∀ v : V, g v ^ ((Finset.filter (fun e' ↦ v ∈ e') E).card +
          (if v = a ∨ v = b then 1 else 0)) =
          g v ^ (Finset.filter (fun e' ↦ v ∈ e') E).card *
            (if v = a ∨ v = b then g v else 1) := fun v ↦ by split_ifs <;> simp [pow_succ]
      simp_rw [hsplit, Finset.prod_mul_distrib]
      have hprod_ab : (∏ v : V, if v = a ∨ v = b then g v else 1) = g a * g b := by
        have hpart : ∀ v : V, (if v = a ∨ v = b then g v else 1) =
            (if v = a then g v else 1) * (if v = b then g v else 1) := fun v ↦ by
          by_cases hva : v = a
          · subst hva; simp [hab]
          · by_cases hvb : v = b <;> simp [hva, hvb, hab.symm]
        simp_rw [hpart, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
      rw [hprod_ab, mul_comm]

/-- For any finite simple graph `H` and weight law `μ_w` supported on `[0, 1]`, the Chung–Lu
homomorphism density factors over vertex degrees as `∏ v, ∫ x^(H.degree v) dμ_w(x)`. -/
theorem ierHomDensity_chungLuKernel_eq_prod_degree {V : Type*} [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {μ_w : ProbabilityMeasure ℝ}
    (hsupp : (μ_w : Measure ℝ) (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    ierHomDensity H chungLuKernel μ_w =
      ∏ v : V, ∫ x : ℝ, x ^ (H.degree v) ∂(μ_w : Measure ℝ) := by
  classical
  have hae : ∀ᵐ x : V → ℝ ∂(Measure.pi fun _ : V ↦ (μ_w : Measure ℝ)),
      ∀ v : V, x v ∈ Set.Icc (0 : ℝ) 1 := by
    rw [eventually_all]
    intro v
    have hmp := measurePreserving_eval (fun _ : V ↦ (μ_w : Measure ℝ)) v
    rw [ae_iff, show {x : V → ℝ | x v ∉ Set.Icc (0 : ℝ) 1} =
        Function.eval v ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ by ext; simp,
      ← Measure.map_apply hmp.measurable measurableSet_Icc.compl, hmp.map_eq]
    exact hsupp
  rw [ierHomDensity_def]
  have hno : ∀ e ∈ H.edgeFinset, ¬ e.IsDiag := fun e he ↦ by
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeFinset] at he
      simpa [Sym2.mk_isDiag_iff] using H.ne_of_adj he
  have hcongr : (fun x : V → ℝ ↦ ∏ e ∈ H.edgeFinset, Sym2.lift ⟨fun a b ↦
      (chungLuKernel (x a) (x b) + chungLuKernel (x b) (x a)) / 2, fun _ _ ↦ by ring⟩ e)
      =ᵐ[Measure.pi fun _ : V ↦ (μ_w : Measure ℝ)]
      fun x : V → ℝ ↦ ∏ v : V, (x v) ^ (H.degree v) := by
    refine hae.mono fun x hx ↦ ?_
    have hfac : ∀ e ∈ H.edgeFinset, Sym2.lift ⟨fun a b ↦
        (chungLuKernel (x a) (x b) + chungLuKernel (x b) (x a)) / 2, fun _ _ ↦ by ring⟩ e =
        Sym2.lift ⟨fun a b ↦ x a * x b, fun _ _ ↦ mul_comm _ _⟩ e := fun e _ ↦ by
      induction e using Sym2.ind with
      | _ a b =>
        simp only [Sym2.lift_mk, chungLuKernel_eq_mul_of_mem_Icc (hx a) (hx b),
          chungLuKernel_eq_mul_of_mem_Icc (hx b) (hx a)]
        ring
    dsimp only
    rw [Finset.prod_congr rfl hfac, prod_sym2_mul_eq_prod_pow_deg H.edgeFinset hno x]
    exact Finset.prod_congr rfl fun v _ ↦ by
      rw [← H.incidenceFinset_eq_filter, H.card_incidenceFinset_eq_degree]
  rw [integral_congr_ae hcongr,
    MeasureTheory.integral_fintype_prod_eq_prod (fun (v : V) (x : ℝ) ↦ x ^ (H.degree v))]

/-- Clamped identity weight function `r(x) = min (max x 0) 1` realizing `chungLuKernel` on `[0, 1]²`
as a rank-1 kernel. -/
def clampUnitReal (x : ℝ) : ℝ := min (max x 0) 1

theorem clampUnitReal_def (x : ℝ) : clampUnitReal x = min (max x 0) 1 := by rfl

/-- When `μ_w` is supported on `[0, 1]`, the dense Chung–Lu limiting distribution equals the rank-1
limiting distribution `denseLSD (rankOneKernel clampUnitReal) μ_w` (whose moments agree with
`μ_s ⊠ μ_W` via `rankOneFreeProdState`). -/
theorem denseLSD_chungLu_eq_rankOne {μ_w : ProbabilityMeasure ℝ}
    (hsupp : (μ_w : Measure ℝ) (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    denseLSD chungLuKernel μ_w = denseLSD (rankOneKernel clampUnitReal) μ_w := by
  have hμ0 : (μ_w : Measure ℝ) (Set.Iio 0) = 0 :=
    measure_mono_null (fun x hx ↦ fun hc ↦ not_lt_of_ge hc.1 hx) hsupp
  have hr_cont : ContinuousOn clampUnitReal (Set.Ici 0) :=
    ((continuous_id.max continuous_const).min continuous_const).continuousOn
  have hr_nn : ∀ ⦃x : ℝ⦄, 0 ≤ x → 0 ≤ clampUnitReal x := fun _ _ ↦
    le_min (le_max_right _ _) zero_le_one
  have hr_le : ∀ ⦃x : ℝ⦄, 0 ≤ x → clampUnitReal x ≤ 1 := fun _ _ ↦ min_le_right _ _
  have hr_ier : IsIERKernel (rankOneKernel clampUnitReal) :=
    isIERKernel_rankOneKernel hr_cont hr_nn zero_lt_one hr_le
  refine eq_denseLSD_of_forall_integral_pow_eq hr_ier hμ0 fun k ↦ ?_
  refine ⟨integrable_pow_denseLSD isIERKernel_chungLuKernel hμ0 k, ?_⟩
  rw [integral_pow_denseLSD isIERKernel_chungLuKernel hμ0 k]
  rcases k.even_or_odd' with ⟨m, rfl | rfl⟩
  · rw [denseMomentSeq_two_mul, denseMomentSeq_two_mul]
    refine Finset.sum_congr rfl fun π hπ ↦ ?_
    rw [ierHomDensity_chungLuKernel_eq_prod_degree (partitionGraph π) hsupp,
      ierHomDensity_partitionGraph_rankOneKernel clampUnitReal μ_w hπ]
    have hdeg : (∏ U : (gammaPi π).parts,
          ∫ x : ℝ, x ^ ((partitionGraph π).degree U) ∂(μ_w : Measure ℝ)) =
        ∏ U ∈ (gammaPi π).parts, ∫ x : ℝ, x ^ (#U) ∂(μ_w : Measure ℝ) := by
      rw [← Finset.prod_coe_sort (gammaPi π).parts fun U ↦ ∫ x : ℝ, x ^ (#U) ∂(μ_w : Measure ℝ)]
      exact Finset.prod_congr rfl fun U _ ↦ by
        rw [degree_partitionGraph_eq_card_of_mem_noncrossingPairingFinset hπ U]
    rw [hdeg, prod_card_parts_gammaPi_eq_kreweras hπ fun d ↦ ∫ x : ℝ, x ^ d ∂(μ_w : Measure ℝ)]
    refine Finset.prod_congr rfl fun B _ ↦ integral_congr_ae ?_
    have hae : ∀ᵐ x : ℝ ∂(μ_w : Measure ℝ), x ∈ Set.Icc (0 : ℝ) 1 := ae_iff.mpr hsupp
    exact hae.mono fun x hx ↦ by
      simp only [clampUnitReal_def, max_eq_left hx.1, min_eq_left hx.2]
  · rw [denseMomentSeq_of_odd _ _ ⟨m, rfl⟩, denseMomentSeq_of_odd _ _ ⟨m, rfl⟩]

/-- **Example 2 (repaired sparse Chung–Lu even-moment expansion and `λ → ∞` limit,
`main.tex:743–762`)**: for `μ_w` supported on `[0, 1]`, `lam > 0`, and `m > 0`, the `(2 * m)`-th
moment of `sparseLSD chungLuKernel μ_w lam` equals the dense rank-1 (`μ_s ⊠ μ_W`) moment plus the
lower-order `SS_l(2 * m)` sum weighted by vertex degrees `deg_{G_{γπ}}(U)`, and `sparseLSD`
converges weakly to `denseLSD (rankOneKernel clampUnitReal) μ_w` as `λ → ∞`. -/
theorem integral_pow_two_mul_sparseLSD_chungLu {μ_w : ProbabilityMeasure ℝ}
    (hsupp : (μ_w : Measure ℝ) (Set.Icc (0 : ℝ) 1)ᶜ = 0) {lam : ℝ} (hlam : 0 < lam)
    {m : ℕ} (hm : 0 < m) :
    (∫ x : ℝ, x ^ (2 * m) ∂(sparseLSD chungLuKernel μ_w lam : Measure ℝ) =
      (∫ x : ℝ, x ^ (2 * m) ∂(denseLSD (rankOneKernel clampUnitReal) μ_w : Measure ℝ)) +
        ∑ l ∈ Finset.Icc 1 (m - 1),
          ∑ π ∈ (specialSymmetricFinset (2 * m)).filter (fun π ↦ #π.parts = l),
            lam ^ ((l : ℤ) - (m : ℤ)) *
              ∏ U : (gammaPi π).parts,
                ∫ x : ℝ, x ^ ((partitionGraph π).degree U) ∂(μ_w : Measure ℝ)) ∧
      Tendsto (fun lam' : ℝ ↦ sparseLSD chungLuKernel μ_w lam') atTop
        (𝓝 (denseLSD (rankOneKernel clampUnitReal) μ_w)) := by
  classical
  have hμ0 : (μ_w : Measure ℝ) (Set.Iio 0) = 0 :=
    measure_mono_null (fun x hx ↦ fun hc ↦ not_lt_of_ge hc.1 hx) hsupp
  refine ⟨?_, denseLSD_chungLu_eq_rankOne hsupp ▸
    tendsto_sparseLSD_atTop isIERKernel_chungLuKernel hμ0⟩
  rw [integral_pow_sparseLSD isIERKernel_chungLuKernel hμ0 hlam (2 * m),
    sparseMomentSeq_even_eq_noncrossing_add chungLuKernel μ_w lam hm,
    ← denseLSD_chungLu_eq_rankOne hsupp,
    integral_pow_two_mul_denseLSD_eq_noncrossing isIERKernel_chungLuKernel hμ0 m]
  congr 1
  refine (Finset.sum_bij (fun l _ ↦ l + 1)
    (fun l hl ↦ by rw [Finset.mem_Icc] at hl ⊢; omega)
    (fun a _ b _ h ↦ by omega)
    (fun l hl ↦ ⟨l - 1, by rw [Finset.mem_Icc] at hl ⊢; omega, by
      rw [Finset.mem_Icc] at hl; omega⟩)
    (fun l hl ↦ ?_)).symm
  have hfil : ((specialSymmetricFinset (2 * m) \ noncrossingPairingFinset (2 * m)).filter
      fun π ↦ (gammaPi π).parts.card = l + 1) =
      (specialSymmetricFinset (2 * m)).filter fun π ↦ #π.parts = l := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨hss, _⟩, hcard⟩
      rw [card_gammaPi_parts (by omega) hss] at hcard
      exact ⟨hss, by omega⟩
    · rintro ⟨hss, hcard⟩
      refine ⟨⟨hss, fun hnc ↦ ?_⟩, ?_⟩
      · have hnc' := filter_card_parts_specialSymmetricFinset_eq_noncrossingPairingFinset m ▸ hnc
        have := (Finset.mem_filter.mp hnc').2
        rw [Finset.mem_Icc] at hl
        omega
      · rw [card_gammaPi_parts (by omega) hss, hcard]
  rw [hfil]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [ierHomDensity_chungLuKernel_eq_prod_degree (partitionGraph π) hsupp]
  congr 2
  push_cast
  ring

/-- **Counterexample to `main.tex:744, 758` (block size vs. graph degree on `SS_1(4)`)**:
for `π = ⊤ ∈ SS_1(4)` and `μ_w = δ_{1/2}` (supported on `[0, 1]`), `gammaPi π = {{0, 2}, {1, 3}}`
has two blocks of size `2`, while `partitionGraph π` is a single edge (`K_2`) whose vertices each
have degree `1`. Hence `t(G_{γπ}, f, μ_w) = 1/4 ≠ 1/16 = ∏_{B ∈ γπ} ∫ x^{#B} dμ_w(x)`. -/
theorem chungLu_blockSize_vs_degree_counterexample :
    let π : Finpartition (Finset.univ : Finset (Fin 4)) := ⊤
    let μ_w : ProbabilityMeasure ℝ :=
      ⟨Measure.dirac (1 / 2 : ℝ), Measure.dirac.isProbabilityMeasure⟩
    π ∈ specialSymmetricFinset 4 ∧
      #π.parts = 1 ∧
      (μ_w : Measure ℝ) (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
      ierHomDensity (partitionGraph π) chungLuKernel μ_w = 1 / 4 ∧
      (∏ U ∈ (gammaPi π).parts, ∫ x : ℝ, x ^ (#U) ∂(μ_w : Measure ℝ)) = 1 / 16 ∧
      ierHomDensity (partitionGraph π) chungLuKernel μ_w ≠
        ∏ U ∈ (gammaPi π).parts, ∫ x : ℝ, x ^ (#U) ∂(μ_w : Measure ℝ) := by
  classical
  intro π μ_w
  have htop_parts : π.parts = {Finset.univ} := Finpartition.parts_top (by decide)
  have hss : π ∈ specialSymmetricFinset 4 := by
    rw [mem_specialSymmetricFinset, isSpecialSymmetricPartition_def]
    refine ⟨fun V hV ↦ ?_, fun V hV a b hab W hW ↦ ?_⟩
    · rw [htop_parts, Finset.mem_singleton] at hV; subst hV; decide
    · rw [htop_parts, Finset.mem_singleton] at hV hW; subst hV; subst hW
      have hab' := (isSuccessiveIn_def Finset.univ a b).mp hab
      have hemp : (Finset.univ.filter fun x : Fin 4 ↦ a < x ∧ x < b) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        rintro ⟨hax, hxb⟩
        exact hab'.2.2.2 x hax hxb (Finset.mem_univ x)
      rw [hemp, Finset.card_empty]
      exact Even.zero
  have hcard1 : #π.parts = 1 := by rw [htop_parts, Finset.card_singleton]
  have hsupp : (μ_w : Measure ℝ) (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    change Measure.dirac (1 / 2 : ℝ) (Set.Icc (0 : ℝ) 1)ᶜ = 0
    rw [Measure.dirac_apply' _ measurableSet_Icc.compl]
    norm_num [Set.mem_Icc]
  have hshift_eq : shiftPartPerm π = cyclicShiftPerm 4 * cyclicShiftPerm 4 := by
    rw [shiftPartPerm_def]
    congr 1
    have hV : (Finset.univ : Finset (Fin 4)) ∈ π.parts := by rw [htop_parts]; simp
    have hs01 : IsSuccessiveIn (Finset.univ : Finset (Fin 4)) 0 1 := by
      rw [isSuccessiveIn_def]
      refine ⟨Finset.mem_univ _, Finset.mem_univ _, by decide, fun c h1 h2 _ ↦ by omega⟩
    have hs12 : IsSuccessiveIn (Finset.univ : Finset (Fin 4)) 1 2 := by
      rw [isSuccessiveIn_def]
      refine ⟨Finset.mem_univ _, Finset.mem_univ _, by decide, fun c h1 h2 _ ↦ by omega⟩
    have hs23 : IsSuccessiveIn (Finset.univ : Finset (Fin 4)) 2 3 := by
      rw [isSuccessiveIn_def]
      refine ⟨Finset.mem_univ _, Finset.mem_univ _, by decide, fun c h1 h2 _ ↦ by omega⟩
    have hp0 : partPerm π 0 = 1 := partPerm_eq_of_isSuccessiveIn hV hs01
    have hp1 : partPerm π 1 = 2 := partPerm_eq_of_isSuccessiveIn hV hs12
    have hp2 : partPerm π 2 = 3 := partPerm_eq_of_isSuccessiveIn hV hs23
    have hp3 : partPerm π 3 = 0 := by
      have hv : ∀ v : Fin 4, partPerm π 3 = v → v = 0 := fun v hv ↦ by
        fin_cases v
        · rfl
        · exact absurd ((partPerm π).injective (hv.trans hp0.symm)) (by decide)
        · exact absurd ((partPerm π).injective (hv.trans hp1.symm)) (by decide)
        · exact absurd ((partPerm π).injective (hv.trans hp2.symm)) (by decide)
      exact hv _ rfl
    ext x : 1
    apply Fin.ext
    rw [val_cyclicShiftPerm]
    fin_cases x
    · simp [hp0]
    · simp [hp1]
    · simp [hp2]
    · simp [hp3]
  have hgp_part (x : Fin 4) : (gammaPi π).part x =
      if x.val % 2 = 0 then ({0, 2} : Finset (Fin 4)) else {1, 3} := by
    ext y
    rw [mem_part_gammaPi_iff, hshift_eq]
    have hsq : ∀ z : Fin 4, (cyclicShiftPerm 4 * cyclicShiftPerm 4) z =
        ⟨(z.val + 2) % 4, Nat.mod_lt _ (by decide)⟩ := fun z ↦ by
      apply Fin.ext
      simp only [Equiv.Perm.mul_apply, val_cyclicShiftPerm]
      fin_cases z <;> decide
    have hpow2 : (cyclicShiftPerm 4 * cyclicShiftPerm 4) ^ 2 = 1 := by
      ext z : 1
      simp only [sq, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, hsq]
      fin_cases z <;> decide
    have hsc : (cyclicShiftPerm 4 * cyclicShiftPerm 4).SameCycle x y ↔
        y = x ∨ y = (cyclicShiftPerm 4 * cyclicShiftPerm 4) x := by
      constructor
      · rintro ⟨n, rfl⟩
        rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · left
          rw [show k + k = 2 * k by ring, _root_.zpow_mul,
            show (cyclicShiftPerm 4 * cyclicShiftPerm 4) ^ (2 : ℤ) = 1 from by exact_mod_cast hpow2,
            _root_.one_zpow, Equiv.Perm.one_apply]
        · right
          rw [_root_.zpow_add, _root_.zpow_mul,
            show (cyclicShiftPerm 4 * cyclicShiftPerm 4) ^ (2 : ℤ) = 1 from by exact_mod_cast hpow2,
            _root_.one_zpow, one_mul, zpow_one]
      · rintro (rfl | rfl)
        · exact Equiv.Perm.SameCycle.refl _ _
        · exact ⟨1, by simp⟩
    rw [hsc]; simp only [hsq]
    fin_cases x <;> fin_cases y <;> decide
  have hgp_parts : (gammaPi π).parts = ({{0, 2}, {1, 3}} : Finset (Finset (Fin 4))) := by
    ext U
    constructor
    · intro hU
      obtain ⟨x, hx⟩ := (gammaPi π).nonempty_of_mem_parts hU
      rw [← (gammaPi π).part_eq_of_mem hU hx, hgp_part x]
      fin_cases x <;> decide
    · intro hU
      rcases Finset.mem_insert.mp hU with rfl | hU'
      · simpa [hgp_part 0] using (gammaPi π).part_mem.mpr (Finset.mem_univ (0 : Fin 4))
      · rw [Finset.mem_singleton] at hU'; subst hU'
        simpa [hgp_part 1] using (gammaPi π).part_mem.mpr (Finset.mem_univ (1 : Fin 4))
  have hcard_gp : #(gammaPi π).parts = 2 := by rw [hgp_parts]; decide
  have hdeg_one : ∀ U : (gammaPi π).parts, (partitionGraph π).degree U = 1 := by
    intro U
    have htree : (partitionGraph π).IsTree := isTree_partitionGraph (by decide) hss
    have hpos : 0 < (partitionGraph π).degree U := by
      have hcard_ge : 2 ≤ Fintype.card (gammaPi π).parts := by
        rw [Fintype.card_coe, hcard_gp]
      obtain ⟨W, hW⟩ : ∃ W : (gammaPi π).parts, W ≠ U := by
        by_contra hno; push Not at hno
        have : Fintype.card (gammaPi π).parts ≤ 1 :=
          Fintype.card_le_one_iff.mpr fun a b ↦ (hno a).trans (hno b).symm
        omega
      obtain ⟨p⟩ := htree.connected U W
      cases p with
      | nil => exact absurd rfl hW.symm
      | cons h _ =>
        exact Finset.card_pos.mpr ⟨_, (SimpleGraph.mem_neighborFinset _ _ _).mpr h⟩
    have hle : (partitionGraph π).degree U ≤ 1 := by
      have := (partitionGraph π).degree_lt_card_verts U
      rw [Fintype.card_coe, hcard_gp] at this
      omega
    omega
  have hhom : ierHomDensity (partitionGraph π) chungLuKernel μ_w = 1 / 4 := by
    rw [ierHomDensity_chungLuKernel_eq_prod_degree (partitionGraph π) hsupp]
    simp_rw [hdeg_one, pow_one]
    have hdir : ∫ x : ℝ, x ∂(μ_w : Measure ℝ) = 1 / 2 := by
      change ∫ x : ℝ, x ∂Measure.dirac (1 / 2 : ℝ) = 1 / 2
      rw [integral_dirac]
    simp_rw [hdir, Finset.prod_const, Finset.card_univ, Fintype.card_coe, hcard_gp]
    norm_num
  have hblk : (∏ U ∈ (gammaPi π).parts, ∫ x : ℝ, x ^ (#U) ∂(μ_w : Measure ℝ)) = 1 / 16 := by
    rw [hgp_parts, Finset.prod_pair (by decide : ({0, 2} : Finset (Fin 4)) ≠ {1, 3})]
    have hdir (k : ℕ) : ∫ x : ℝ, x ^ k ∂(μ_w : Measure ℝ) = (1 / 2 : ℝ) ^ k := by
      change ∫ x : ℝ, x ^ k ∂Measure.dirac (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ k
      rw [integral_dirac]
    rw [hdir, hdir]
    norm_num
  exact ⟨hss, hcard1, hsupp, hhom, hblk, by rw [hhom, hblk]; norm_num⟩

/-! ### 2. Examples 3 & 4: Generalized Random Graph and Norros–Reittu coupling -/

/-- Generalized Random Graph edge probability `p_{ij}^{grg} = d_i d_j / (m_1 + d_i d_j)`. -/
def grgEdgeProb (d : ℕ → ℕ → ℝ) (N i j : ℕ) : ℝ :=
  d N i * d N j / (totalDegree d N + d N i * d N j)

theorem grgEdgeProb_def (d : ℕ → ℕ → ℝ) (N i j : ℕ) :
    grgEdgeProb d N i j = d N i * d N j / (totalDegree d N + d N i * d N j) := by rfl

/-- Norros–Reittu edge probability `p_{ij}^{nr} = 1 - exp(-d_i d_j / m_1)`. -/
def nrEdgeProb (d : ℕ → ℕ → ℝ) (N i j : ℕ) : ℝ :=
  1 - Real.exp (-(d N i * d N j / totalDegree d N))

theorem nrEdgeProb_def (d : ℕ → ℕ → ℝ) (N i j : ℕ) :
    nrEdgeProb d N i j = 1 - Real.exp (-(d N i * d N j / totalDegree d N)) := by rfl

/-- Symmetry and `[0, 1]` range of `grgEdgeProb`. -/
theorem grgEdgeProb_mem_Icc {d : ℕ → ℕ → ℝ} {N : ℕ} (hd : ∀ i : Fin N, 0 ≤ d N i.val)
    (hm1 : 0 < totalDegree d N) (i j : Fin N) :
    grgEdgeProb d N i.val j.val = grgEdgeProb d N j.val i.val ∧
      0 ≤ grgEdgeProb d N i.val j.val ∧ grgEdgeProb d N i.val j.val ≤ 1 := by
  have hprod : 0 ≤ d N i.val * d N j.val := mul_nonneg (hd i) (hd j)
  have hden : 0 < totalDegree d N + d N i.val * d N j.val := by linarith
  refine ⟨by simp [grgEdgeProb_def, mul_comm], div_nonneg hprod hden.le,
    (div_le_one hden).mpr (by linarith)⟩

/-- Symmetry and `[0, 1]` range of `nrEdgeProb`. -/
theorem nrEdgeProb_mem_Icc {d : ℕ → ℕ → ℝ} {N : ℕ} (hd : ∀ i : Fin N, 0 ≤ d N i.val)
    (hm1 : 0 < totalDegree d N) (i j : Fin N) :
    nrEdgeProb d N i.val j.val = nrEdgeProb d N j.val i.val ∧
      0 ≤ nrEdgeProb d N i.val j.val ∧ nrEdgeProb d N i.val j.val ≤ 1 := by
  have hx : 0 ≤ d N i.val * d N j.val / totalDegree d N :=
    div_nonneg (mul_nonneg (hd i) (hd j)) hm1.le
  refine ⟨by simp [nrEdgeProb_def, mul_comm], ?_, ?_⟩
  · rw [nrEdgeProb_def, sub_nonneg, Real.exp_le_one_iff]; linarith
  · rw [nrEdgeProb_def]; linarith [Real.exp_pos (-(d N i.val * d N j.val / totalDegree d N))]

/-- **Example 3 pointwise inequality (`main.tex:808`)**: when `m_∞² ≤ m_1`,
`0 ≤ p_{ij}^{cl} - p_{ij}^{grg} ≤ (d_i d_j / m_1)² ≤ m_∞⁴ / m_1²`. -/
theorem chungLuEdgeProb_sub_grgEdgeProb_le {d : ℕ → ℕ → ℝ} {N : ℕ}
    (hd : ∀ i : Fin N, 0 ≤ d N i.val) (hm1 : 0 < totalDegree d N)
    (hle : (maxDegree d N) ^ 2 ≤ totalDegree d N) (i j : Fin N) :
    0 ≤ chungLuEdgeProb d N i.val j.val - grgEdgeProb d N i.val j.val ∧
      chungLuEdgeProb d N i.val j.val - grgEdgeProb d N i.val j.val ≤
        (d N i.val * d N j.val / totalDegree d N) ^ 2 ∧
      (d N i.val * d N j.val / totalDegree d N) ^ 2 ≤
        (maxDegree d N) ^ 4 / (totalDegree d N) ^ 2 := by
  rw [chungLuEdgeProb_eq_div hd hm1 hle i j, grgEdgeProb_def]
  set x : ℝ := d N i.val * d N j.val / totalDegree d N
  have hx : 0 ≤ x := div_nonneg (mul_nonneg (hd i) (hd j)) hm1.le
  have hgrg : d N i.val * d N j.val / (totalDegree d N + d N i.val * d N j.val) =
      x / (1 + x) := by
    dsimp [x]; field_simp [hm1.ne', (by linarith [mul_nonneg (hd i) (hd j)] :
      totalDegree d N + d N i.val * d N j.val ≠ 0)]
  have hsub : x - x / (1 + x) = x ^ 2 / (1 + x) := by
    field_simp [(by linarith : 1 + x ≠ 0)]; ring
  rw [hgrg, hsub]
  refine ⟨div_nonneg (sq_nonneg x) (by linarith),
    div_le_self (sq_nonneg x) (by linarith), ?_⟩
  rw [div_pow]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  have hminf_nn : 0 ≤ maxDegree d N := (hd i).trans (le_maxDegree i)
  have hmul : d N i.val * d N j.val ≤ (maxDegree d N) ^ 2 := by
    rw [sq]; exact mul_le_mul (le_maxDegree i) (le_maxDegree j) (hd j) hminf_nn
  calc (d N i.val * d N j.val) ^ 2 ≤ ((maxDegree d N) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (hd i) (hd j)) hmul 2
    _ = (maxDegree d N) ^ 4 := by ring

/-- **Example 4 pointwise inequality (`main.tex:847–849`)**: for all non-negative degrees with
`m_1 > 0`, `0 ≤ p_{ij}^{nr} - p_{ij}^{grg} ≤ (d_i d_j / m_1)²`. -/
theorem nrEdgeProb_sub_grgEdgeProb_le {d : ℕ → ℕ → ℝ} {N : ℕ}
    (hd : ∀ i : Fin N, 0 ≤ d N i.val) (hm1 : 0 < totalDegree d N) (i j : Fin N) :
    0 ≤ nrEdgeProb d N i.val j.val - grgEdgeProb d N i.val j.val ∧
      nrEdgeProb d N i.val j.val - grgEdgeProb d N i.val j.val ≤
        (d N i.val * d N j.val / totalDegree d N) ^ 2 := by
  rw [nrEdgeProb_def, grgEdgeProb_def]
  set x : ℝ := d N i.val * d N j.val / totalDegree d N
  have hx : 0 ≤ x := div_nonneg (mul_nonneg (hd i) (hd j)) hm1.le
  have hgrg : d N i.val * d N j.val / (totalDegree d N + d N i.val * d N j.val) =
      x / (1 + x) := by
    dsimp [x]; field_simp [hm1.ne', (by linarith [mul_nonneg (hd i) (hd j)] :
      totalDegree d N + d N i.val * d N j.val ≠ 0)]
  rw [hgrg]
  have hdiff : 1 - Real.exp (-x) - x / (1 + x) = (1 - (1 + x) * Real.exp (-x)) / (1 + x) := by
    field_simp [(by linarith : 1 + x ≠ 0)]; ring
  rw [hdiff]
  have hlb : 0 ≤ 1 - (1 + x) * Real.exp (-x) := by
    have h1 : (1 + x) * Real.exp (-x) ≤ Real.exp x * Real.exp (-x) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp x]) (Real.exp_pos _).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
    linarith
  have hub : 1 - (1 + x) * Real.exp (-x) ≤ x ^ 2 := by
    have h1 : (1 + x) * (1 - x) ≤ (1 + x) * Real.exp (-x) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-x)]) (by linarith)
    nlinarith
  exact ⟨div_nonneg hlb (by linarith),
    (div_le_self hlb (by linarith)).trans hub⟩

/-- **Example 3 coupled cubic Lévy bound (`main.tex:818`)**: under the optimal Bernoulli coupling
between Chung–Lu and GRG edge probabilities, the expected cubic Lévy distance between their
`λ^{-1/2}`-scaled adjacency matrices is at most `(N * λ)⁻¹ * N² * (m_∞⁴ / m_1²)`. -/
theorem integral_levyDist_pow_three_chungLu_grg_le {d : ℕ → ℕ → ℝ} {N : ℕ} [NeZero N]
    {lam : ℝ} (hlam : 0 < lam) (hd : ∀ i : Fin N, 0 ≤ d N i.val)
    (hm1 : 0 < totalDegree d N) (hle : (maxDegree d N) ^ 2 ≤ totalDegree d N) :
    let p_cl : Fin N → Fin N → ℝ := fun i j ↦ chungLuEdgeProb d N i.val j.val
    let p_grg : Fin N → Fin N → ℝ := fun i j ↦ grgEdgeProb d N i.val j.val
    let s : ℝ := (Real.sqrt lam)⁻¹
    ∫ ω, (levyDist (((s • bernoulliCouplingMatrixLeft N ω).spectralMeasure
          (isHermitian_smul_bernoulliCouplingMatrixLeft s N ω)) : Measure ℝ)
        (((s • bernoulliCouplingMatrixRight N ω).spectralMeasure
          (isHermitian_smul_bernoulliCouplingMatrixRight s N ω)) : Measure ℝ)) ^ 3
      ∂(bernoulliCouplingMeasure p_cl p_grg) ≤
      ((N : ℝ) * lam)⁻¹ * (N : ℝ) ^ 2 * ((maxDegree d N) ^ 4 / (totalDegree d N) ^ 2) := by
  intro p_cl p_grg s
  have hp_cl : ∀ i j : Fin N, p_cl i j = p_cl j i ∧ 0 ≤ p_cl i j ∧ p_cl i j ≤ 1 := fun i j ↦
    ⟨by simp [p_cl, chungLuEdgeProb_def, mul_comm],
      le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  have hp_grg : ∀ i j : Fin N, p_grg i j = p_grg j i ∧ 0 ≤ p_grg i j ∧ p_grg i j ≤ 1 :=
    fun i j ↦ grgEdgeProb_mem_Icc hd hm1 i j
  refine (integral_levyDist_pow_three_bernoulliCoupling_le hp_cl hp_grg s).trans ?_
  have hs_sq : ((N : ℝ))⁻¹ * s ^ 2 = ((N : ℝ) * lam)⁻¹ := by
    dsimp [s]; rw [inv_pow, Real.sq_sqrt hlam.le, mul_inv]
  rw [hs_sq, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ∑ i : Fin N, ∑ j : Fin N, |p_cl i j - p_grg i j|
      ≤ ∑ _i : Fin N, ∑ _j : Fin N, (maxDegree d N) ^ 4 / (totalDegree d N) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        obtain ⟨h0, h1, h2⟩ := chungLuEdgeProb_sub_grgEdgeProb_le hd hm1 hle i j
        rw [abs_of_nonneg h0]; exact h1.trans h2
    _ = (N : ℝ) ^ 2 * ((maxDegree d N) ^ 4 / (totalDegree d N) ^ 2) := by
        simp [Finset.sum_const, nsmul_eq_mul, sq, mul_assoc]

/-- **Example 4 coupled cubic Lévy bound (`main.tex:854`, Eq. `\ref{eq:distm2m1}`)**: under the
optimal Bernoulli coupling between GRG and Norros–Reittu edge probabilities, the expected cubic
Lévy distance between their `λ^{-1/2}`-scaled adjacency matrices is at most
`(N * λ)⁻¹ * (m_2² / m_1²)`. -/
theorem integral_levyDist_pow_three_grg_nr_le {d : ℕ → ℕ → ℝ} {N : ℕ} [NeZero N]
    {lam : ℝ} (hlam : 0 < lam) (hd : ∀ i : Fin N, 0 ≤ d N i.val)
    (hm1 : 0 < totalDegree d N) :
    let p_grg : Fin N → Fin N → ℝ := fun i j ↦ grgEdgeProb d N i.val j.val
    let p_nr : Fin N → Fin N → ℝ := fun i j ↦ nrEdgeProb d N i.val j.val
    let s : ℝ := (Real.sqrt lam)⁻¹
    ∫ ω, (levyDist (((s • bernoulliCouplingMatrixLeft N ω).spectralMeasure
          (isHermitian_smul_bernoulliCouplingMatrixLeft s N ω)) : Measure ℝ)
        (((s • bernoulliCouplingMatrixRight N ω).spectralMeasure
          (isHermitian_smul_bernoulliCouplingMatrixRight s N ω)) : Measure ℝ)) ^ 3
      ∂(bernoulliCouplingMeasure p_grg p_nr) ≤
      ((N : ℝ) * lam)⁻¹ * ((sumSqDegree d N) ^ 2 / (totalDegree d N) ^ 2) := by
  intro p_grg p_nr s
  have hp_grg : ∀ i j : Fin N, p_grg i j = p_grg j i ∧ 0 ≤ p_grg i j ∧ p_grg i j ≤ 1 :=
    fun i j ↦ grgEdgeProb_mem_Icc hd hm1 i j
  have hp_nr : ∀ i j : Fin N, p_nr i j = p_nr j i ∧ 0 ≤ p_nr i j ∧ p_nr i j ≤ 1 :=
    fun i j ↦ nrEdgeProb_mem_Icc hd hm1 i j
  refine (integral_levyDist_pow_three_bernoulliCoupling_le hp_grg hp_nr s).trans ?_
  have hs_sq : ((N : ℝ))⁻¹ * s ^ 2 = ((N : ℝ) * lam)⁻¹ := by
    dsimp [s]; rw [inv_pow, Real.sq_sqrt hlam.le, mul_inv]
  rw [hs_sq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ∑ i : Fin N, ∑ j : Fin N, |p_grg i j - p_nr i j|
      ≤ ∑ i : Fin N, ∑ j : Fin N, (d N i.val * d N j.val / totalDegree d N) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        obtain ⟨h0, h1⟩ := nrEdgeProb_sub_grgEdgeProb_le hd hm1 i j
        rw [abs_sub_comm, abs_of_nonneg h0]; exact h1
    _ = (sumSqDegree d N) ^ 2 / (totalDegree d N) ^ 2 := by
        have hterm (i j : Fin N) : (d N i.val * d N j.val / totalDegree d N) ^ 2 =
            ((d N i.val) ^ 2 * (d N j.val) ^ 2) / (totalDegree d N) ^ 2 := by ring
        simp_rw [hterm, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul, ← sq,
          ← sumSqDegree_def]

private lemma measureReal_levyDist_eq_canonical {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]
    {P : Measure Ω} {M : Ω → Matrix (Fin N) (Fin N) ℝ} {p : Fin N → Fin N → ℝ}
    (h : IsSymmetricBernoulliMatrix P M p) (lam : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (δ : ℝ) :
    P.real {ω | δ ≤ levyDist ((sparseScaledAdj lam (M ω)).spectralMeasure
        (isHermitian_sparseScaledAdj lam (h.isSymm ω)) : Measure ℝ) μ} =
      (canonicalBernoulliMeasure p).real {σ | δ ≤ levyDist
        ((sparseScaledAdj lam (canonicalBernoulliMatrix N σ)).spectralMeasure
          (isHermitian_sparseScaledAdj lam
            ((isSymmetricBernoulliMatrix_canonical
              ((isSymmetricBernoulliMatrix_def P M p ▸ h).2.1)).isSymm σ)) : Measure ℝ) μ} := by
  have hP := (isSymmetricBernoulliMatrix_def P M p ▸ h).1
  have hmE := (isSymmetricBernoulliMatrix_def P M p ▸ h).2.2.2.1
  let Ψ : {B : Matrix (Fin N) (Fin N) ℝ // B.IsSymm} → ℝ := fun B ↦
    if δ ≤ levyDist ((sparseScaledAdj lam B.1).spectralMeasure
      (isHermitian_sparseScaledAdj lam B.2) : Measure ℝ) μ then 1 else 0
  have hint := integral_eq_canonicalBernoulli h Ψ
  have hm_set : MeasurableSet {ω : Ω | δ ≤ levyDist ((sparseScaledAdj lam (M ω)).spectralMeasure
      (isHermitian_sparseScaledAdj lam (h.isSymm ω)) : Measure ℝ) μ} := by
    let hmX : Measurable fun ω ↦
        (⟨sparseScaledAdj lam (M ω), isHermitian_sparseScaledAdj lam (h.isSymm ω)⟩ :
          {X : Matrix (Fin N) (Fin N) ℝ // X.IsHermitian}) :=
      (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ by
        simp only [sparseScaledAdj_apply]; exact (hmE i j).const_mul _).subtype_mk
    let μP : ProbabilityMeasure ℝ := ⟨μ, inferInstance⟩
    have hcont : Continuous fun q : Fin N → ℝ ↦
        levyDist (TauCeti.Probability.empiricalMeasureOfFintype q : Measure ℝ) μ :=
      continuous_levyDist_probabilityMeasure.comp
        ((TauCeti.Probability.continuous_empiricalMeasureOfFintype.comp continuous_id).prodMk
          (continuous_const : Continuous fun _ : Fin N → ℝ ↦ μP))
    have hmeas : Measurable fun ω ↦ levyDist ((sparseScaledAdj lam (M ω)).spectralMeasure
        (isHermitian_sparseScaledAdj lam (h.isSymm ω)) : Measure ℝ) μ := by
      simp_rw [Matrix.spectralMeasure_def]
      exact hcont.measurable.comp (Matrix.measurable_eigenvalues.comp hmX)
    exact measurableSet_le measurable_const hmeas
  have hlhs : ∫ ω, Ψ ⟨M ω, h.isSymm ω⟩ ∂P =
      P.real {ω | δ ≤ levyDist ((sparseScaledAdj lam (M ω)).spectralMeasure
        (isHermitian_sparseScaledAdj lam (h.isSymm ω)) : Measure ℝ) μ} := by
    rw [← integral_indicator_one hm_set]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
      simp only [Ψ, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply])
  have hrhs : ∫ σ, Ψ ⟨canonicalBernoulliMatrix N σ,
        (isSymmetricBernoulliMatrix_canonical
          ((isSymmetricBernoulliMatrix_def P M p ▸ h).2.1)).isSymm σ⟩
        ∂(canonicalBernoulliMeasure p) =
      (canonicalBernoulliMeasure p).real {σ | δ ≤ levyDist
        ((sparseScaledAdj lam (canonicalBernoulliMatrix N σ)).spectralMeasure
          (isHermitian_sparseScaledAdj lam
            ((isSymmetricBernoulliMatrix_canonical
              ((isSymmetricBernoulliMatrix_def P M p ▸ h).2.1)).isSymm σ)) : Measure ℝ) μ} := by
    rw [← integral_indicator_one .of_discrete]
    exact integral_congr_ae (Eventually.of_forall fun σ ↦ by
      simp only [Ψ, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply])
  exact hlhs.symm.trans (hint.trans hrhs)

private lemma tendstoSpectralDistributionInProb_transfer_of_coupling
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)] {P : ∀ N, Measure (Ω N)}
    {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {p q : ∀ N, Fin N → Fin N → ℝ} {lam : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hp : ∀ N i j, p N i j = p N j i ∧ 0 ≤ p N i j ∧ p N i j ≤ 1)
    (hq : ∀ N i j, q N i j = q N j i ∧ 0 ≤ q N i j ∧ q N i j ≤ 1)
    (hM : ∀ N, IsSymmetricBernoulliMatrix (P N) (M N) (q N))
    (hlim_p : TendstoSpectralDistributionInProb
      (fun N ↦ bernoulliCouplingMeasure (p (N + 1)) (q (N + 1)))
      (fun N ω ↦ (Real.sqrt lam)⁻¹ • bernoulliCouplingMatrixLeft (N + 1) ω)
      (fun _ ω ↦ isHermitian_smul_bernoulliCouplingMatrixLeft _ _ ω) μ)
    {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0))
    (hbound : ∀ᶠ N in atTop,
      ∫ ω, (levyDist
        ((((Real.sqrt lam)⁻¹ • bernoulliCouplingMatrixLeft (N + 1) ω).spectralMeasure
          (isHermitian_smul_bernoulliCouplingMatrixLeft _ _ ω)) : Measure ℝ)
        ((((Real.sqrt lam)⁻¹ • bernoulliCouplingMatrixRight (N + 1) ω).spectralMeasure
          (isHermitian_smul_bernoulliCouplingMatrixRight _ _ ω)) : Measure ℝ)) ^ 3
        ∂(bernoulliCouplingMeasure (p (N + 1)) (q (N + 1))) ≤ u N) :
    TendstoSpectralDistributionInProb (fun N ↦ P (N + 1))
      (fun N ω ↦ sparseScaledAdj lam (M (N + 1) ω))
      (fun N ω ↦ isHermitian_sparseScaledAdj lam ((hM (N + 1)).isSymm ω)) μ := by
  have hP_fin (N : ℕ) : IsFiniteMeasure (P (N + 1)) := by
    have : IsProbabilityMeasure (P (N + 1)) :=
      (isSymmetricBernoulliMatrix_def (P (N + 1)) (M (N + 1)) (q (N + 1)) ▸ hM (N + 1)).1
    infer_instance
  have hdist : ∀ {δ : ℝ}, 0 < δ → Tendsto (fun N : ℕ ↦
      (bernoulliCouplingMeasure (p (N + 1)) (q (N + 1))).real {ω |
        δ ≤ levyDist
          ((((Real.sqrt lam)⁻¹ • bernoulliCouplingMatrixLeft (N + 1) ω).spectralMeasure
            (isHermitian_smul_bernoulliCouplingMatrixLeft _ _ ω)) : Measure ℝ)
          ((((Real.sqrt lam)⁻¹ • bernoulliCouplingMatrixRight (N + 1) ω).spectralMeasure
            (isHermitian_smul_bernoulliCouplingMatrixRight _ _ ω)) : Measure ℝ)})
      atTop (𝓝 0) := fun {δ} hδ ↦ by
    have hup0 : Tendsto (fun N ↦ (δ ^ 3)⁻¹ * max (u N) 0) atTop (𝓝 0) := by
      simpa [max_self, mul_zero] using ((hu.max (tendsto_const_nhds (x := (0 : ℝ)))).const_mul
        (δ ^ 3)⁻¹)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hup0
    filter_upwards [hbound] with N hN
    let L := fun ω : bernoulliCouplingSpace (N + 1) ↦ levyDist
      ((((Real.sqrt lam)⁻¹ • bernoulliCouplingMatrixLeft (N + 1) ω).spectralMeasure
        (isHermitian_smul_bernoulliCouplingMatrixLeft _ _ ω)) : Measure ℝ)
      ((((Real.sqrt lam)⁻¹ • bernoulliCouplingMatrixRight (N + 1) ω).spectralMeasure
        (isHermitian_smul_bernoulliCouplingMatrixRight _ _ ω)) : Measure ℝ)
    have hset : {ω | δ ≤ L ω} = {ω | δ ^ 3 ≤ (L ω) ^ 3} := by
      ext ω; simp only [Set.mem_ofPred_eq]
      exact ⟨fun h ↦ pow_le_pow_left₀ hδ.le h 3,
        fun h ↦ le_of_pow_le_pow_left₀ (by decide) (levyDist_nonneg _ _) h⟩
    rw [hset]
    have hmarkov : δ ^ 3 * (bernoulliCouplingMeasure (p (N + 1)) (q (N + 1))).real
        {ω | δ ^ 3 ≤ (L ω) ^ 3} ≤
        ∫ ω, (L ω) ^ 3 ∂(bernoulliCouplingMeasure (p (N + 1)) (q (N + 1))) :=
      mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ pow_nonneg (levyDist_nonneg _ _) 3)
        Integrable.of_finite (δ ^ 3)
    rw [← le_div_iff₀' (pow_pos hδ 3), div_eq_inv_mul] at hmarkov
    exact hmarkov.trans (mul_le_mul_of_nonneg_left (hN.trans (le_max_left _ _)) (by positivity))
  have hlim_q := (tendstoSpectralDistributionInProb_congr_of_levyDist_inProb _ _ hdist).mp hlim_p
  rw [tendstoSpectralDistributionInProb_iff_tendsto_levyDist_inProb] at hlim_q ⊢
  intro δ hδ
  have hsm_eq : ∀ {N : ℕ} [NeZero N] {A B : Matrix (Fin N) (Fin N) ℝ} (h : A = B)
      (hA : A.IsHermitian) (hB : B.IsHermitian),
      A.spectralMeasure hA = B.spectralMeasure hB := by
    rintro _ _ _ _ rfl _ _; rfl
  refine (hlim_q hδ).congr fun N ↦ ?_
  have h1 := measureReal_levyDist_eq_canonical (hM (N + 1)) lam μ δ
  have h2 := measureReal_levyDist_eq_canonical
    (isSymmetricBernoulliMatrix_bernoulliCoupling_right (hp (N + 1)) (hq (N + 1))) lam μ δ
  have h3 : (bernoulliCouplingMeasure (p (N + 1)) (q (N + 1))).real {ω | δ ≤ levyDist
      (((Real.sqrt lam)⁻¹ • bernoulliCouplingMatrixRight (N + 1) ω).spectralMeasure
        (isHermitian_smul_bernoulliCouplingMatrixRight _ _ ω) : Measure ℝ) μ} =
      (bernoulliCouplingMeasure (p (N + 1)) (q (N + 1))).real {σ | δ ≤ levyDist
        ((sparseScaledAdj lam (bernoulliCouplingMatrixRight (N + 1) σ)).spectralMeasure
          (isHermitian_sparseScaledAdj lam
            ((isSymmetricBernoulliMatrix_bernoulliCoupling_right
              (hp (N + 1)) (hq (N + 1))).isSymm σ)) : Measure ℝ) μ} := by
    congr 2; ext ω
    rw [hsm_eq (sparseScaledAdj_def lam _).symm _
      (isHermitian_sparseScaledAdj lam
        ((isSymmetricBernoulliMatrix_bernoulliCoupling_right (hp (N + 1)) (hq (N + 1))).isSymm ω))]
  exact h3.trans (h2.trans h1.symm)

/-- **Example 3 (`main.tex:822`)**: under the Chung–Lu assumptions (`0 < m_1`, `0 < m_∞`,
`IsSparseScaling (chungLuEps d) lam`, `HasLimitingWeightLaw (chungLuWeights d) μ_w`), any
symmetric Bernoulli Generalized Random Graph adjacency ensemble `M_N^{grg}` satisfies
`ESD(λ^{-1/2} M_N^{grg}) → sparseLSD chungLuKernel μ_w lam` weakly in probability. -/
theorem tendstoSpectralDistributionInProb_grg {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {d : ℕ → ℕ → ℝ} {lam : ℝ} {μ_w : ProbabilityMeasure ℝ}
    (hd : ∀ N, ∀ i : Fin N, 0 ≤ d N i.val) (hm1 : ∀ N, 0 < totalDegree d (N + 1))
    (hminf : ∀ N, 0 < maxDegree d (N + 1))
    (hε : IsSparseScaling (chungLuEps d) lam) (hw : HasLimitingWeightLaw (chungLuWeights d) μ_w)
    (hM : ∀ N, IsSymmetricBernoulliMatrix (P N) (M N) (fun i j ↦ grgEdgeProb d N i.val j.val)) :
    TendstoSpectralDistributionInProb (fun N ↦ P (N + 1))
      (fun N ω ↦ sparseScaledAdj lam (M (N + 1) ω))
      (fun N ω ↦ isHermitian_sparseScaledAdj lam ((hM (N + 1)).isSymm ω))
      (sparseLSD chungLuKernel μ_w lam : Measure ℝ) := by
  have hlam : 0 < lam := (isSparseScaling_def _ _ ▸ hε).1
  let p_cl : ∀ N, Fin N → Fin N → ℝ := fun N i j ↦
    ierEdgeProb (chungLuEps d N) chungLuKernel (chungLuWeights d N) i.val j.val
  let p_grg : ∀ N, Fin N → Fin N → ℝ := fun N i j ↦ grgEdgeProb d N i.val j.val
  have hp_cl : ∀ N i j, p_cl N i j = p_cl N j i ∧ 0 ≤ p_cl N i j ∧ p_cl N i j ≤ 1 := fun N i j ↦
    ⟨by simp [p_cl, ierEdgeProb_def, mul_comm],
      (ierEdgeProb_mem_Icc _ _ _ _ _).1, (ierEdgeProb_mem_Icc _ _ _ _ _).2⟩
  have hp_grg : ∀ N i j, p_grg N i j = p_grg N j i ∧ 0 ≤ p_grg N i j ∧ p_grg N i j ≤ 1 :=
    fun N i j ↦ by
      cases N with
      | zero => exact i.elim0
      | succ n => exact grgEdgeProb_mem_Icc (hd (n + 1)) (hm1 n) i j
  have hcl_ens : IsIERAdjacencyEnsemble
      (fun N ↦ bernoulliCouplingMeasure (p_cl N) (p_grg N))
      bernoulliCouplingMatrixLeft (chungLuEps d) chungLuKernel (chungLuWeights d) := by
    rw [isIERAdjacencyEnsemble_def]
    exact fun N ↦ isSymmetricBernoulliMatrix_bernoulliCoupling_left (hp_cl N) (hp_grg N)
  have hlim_cl : TendstoSpectralDistributionInProb
      (fun N ↦ bernoulliCouplingMeasure (p_cl (N + 1)) (p_grg (N + 1)))
      (fun N ω ↦ (Real.sqrt lam)⁻¹ • bernoulliCouplingMatrixLeft (N + 1) ω)
      (fun N ω ↦ isHermitian_smul_bernoulliCouplingMatrixLeft _ _ ω)
      (sparseLSD chungLuKernel μ_w lam : Measure ℝ) := by
    have hc := tendstoSpectralDistributionInProb_chungLu hε hw hcl_ens
    rw [tendstoSpectralDistributionInProb_iff_tendsto_levyDist_inProb] at hc ⊢
    intro δ hδ
    refine (hc hδ).congr fun N ↦ ?_
    congr 2; ext ω
    have hsm : ∀ {A B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (h : A = B) hA hB,
        A.spectralMeasure hA = B.spectralMeasure hB := by rintro _ _ rfl _ _; rfl
    rw [hsm (sparseScaledAdj_def lam _)]
  have hε0 : Tendsto (fun N : ℕ ↦ chungLuEps d (N + 1)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr hε.tendsto_zero
  have hNε : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) * chungLuEps d (N + 1)) atTop (𝓝 lam) :=
    (tendsto_add_atTop_iff_nat 1).mpr (isSparseScaling_def _ _ ▸ hε).2.2
  have hu : Tendsto (fun N : ℕ ↦
      lam⁻¹ * (((N + 1 : ℕ) : ℝ) * chungLuEps d (N + 1)) * chungLuEps d (N + 1))
      atTop (𝓝 0) := by
    simpa [mul_zero] using ((hNε.const_mul lam⁻¹).mul hε0)
  refine tendstoSpectralDistributionInProb_transfer_of_coupling hp_cl hp_grg hM hlim_cl hu ?_
  filter_upwards [hε0.eventually (gt_mem_nhds zero_lt_one)] with N hε_lt1
  have hle : (maxDegree d (N + 1)) ^ 2 ≤ totalDegree d (N + 1) :=
    (div_le_one (hm1 N)).mp hε_lt1.le
  have hp_eq : p_cl (N + 1) = fun i j ↦ chungLuEdgeProb d (N + 1) i.val j.val := by
    ext i j; exact ierEdgeProb_chungLu_eq (hd (N + 1)) (hm1 N) (hminf N) i j
  rw [hp_eq]
  refine (integral_levyDist_pow_three_chungLu_grg_le hlam (hd (N + 1)) (hm1 N) hle).trans_eq ?_
  have hN0 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [chungLuEps_def]
  field_simp [hN0, hlam.ne', (hm1 N).ne']

/-- **Example 4 (`main.tex:859`)**: under the same Chung–Lu assumptions, any symmetric Bernoulli
Norros–Reittu adjacency ensemble `M_N^{nr}` satisfies
`ESD(λ^{-1/2} M_N^{nr}) → sparseLSD chungLuKernel μ_w lam` weakly in probability. -/
theorem tendstoSpectralDistributionInProb_nr {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {d : ℕ → ℕ → ℝ} {lam : ℝ} {μ_w : ProbabilityMeasure ℝ}
    (hd : ∀ N, ∀ i : Fin N, 0 ≤ d N i.val) (hm1 : ∀ N, 0 < totalDegree d (N + 1))
    (hminf : ∀ N, 0 < maxDegree d (N + 1))
    (hε : IsSparseScaling (chungLuEps d) lam) (hw : HasLimitingWeightLaw (chungLuWeights d) μ_w)
    (hM : ∀ N, IsSymmetricBernoulliMatrix (P N) (M N) (fun i j ↦ nrEdgeProb d N i.val j.val)) :
    TendstoSpectralDistributionInProb (fun N ↦ P (N + 1))
      (fun N ω ↦ sparseScaledAdj lam (M (N + 1) ω))
      (fun N ω ↦ isHermitian_sparseScaledAdj lam ((hM (N + 1)).isSymm ω))
      (sparseLSD chungLuKernel μ_w lam : Measure ℝ) := by
  have hlam : 0 < lam := (isSparseScaling_def _ _ ▸ hε).1
  let p_grg : ∀ N, Fin N → Fin N → ℝ := fun N i j ↦ grgEdgeProb d N i.val j.val
  let p_nr : ∀ N, Fin N → Fin N → ℝ := fun N i j ↦ nrEdgeProb d N i.val j.val
  have hp_grg : ∀ N i j, p_grg N i j = p_grg N j i ∧ 0 ≤ p_grg N i j ∧ p_grg N i j ≤ 1 :=
    fun N i j ↦ by
      cases N with
      | zero => exact i.elim0
      | succ n => exact grgEdgeProb_mem_Icc (hd (n + 1)) (hm1 n) i j
  have hp_nr : ∀ N i j, p_nr N i j = p_nr N j i ∧ 0 ≤ p_nr N i j ∧ p_nr N i j ≤ 1 :=
    fun N i j ↦ by
      cases N with
      | zero => exact i.elim0
      | succ n => exact nrEdgeProb_mem_Icc (hd (n + 1)) (hm1 n) i j
  have hlim_grg : TendstoSpectralDistributionInProb
      (fun N ↦ bernoulliCouplingMeasure (p_grg (N + 1)) (p_nr (N + 1)))
      (fun N ω ↦ (Real.sqrt lam)⁻¹ • bernoulliCouplingMatrixLeft (N + 1) ω)
      (fun N ω ↦ isHermitian_smul_bernoulliCouplingMatrixLeft _ _ ω)
      (sparseLSD chungLuKernel μ_w lam : Measure ℝ) := by
    have hg := tendstoSpectralDistributionInProb_grg hd hm1 hminf hε hw
      fun N ↦ isSymmetricBernoulliMatrix_bernoulliCoupling_left (hp_grg N) (hp_nr N)
    rw [tendstoSpectralDistributionInProb_iff_tendsto_levyDist_inProb] at hg ⊢
    intro δ hδ
    refine (hg hδ).congr fun N ↦ ?_
    congr 2; ext ω
    have hsm : ∀ {A B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (h : A = B) hA hB,
        A.spectralMeasure hA = B.spectralMeasure hB := by rintro _ _ rfl _ _; rfl
    rw [hsm (sparseScaledAdj_def lam _)]
  have hNε : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) * chungLuEps d (N + 1)) atTop (𝓝 lam) :=
    (tendsto_add_atTop_iff_nat 1).mpr (isSparseScaling_def _ _ ▸ hε).2.2
  have hinv : Tendsto (fun N : ℕ ↦ (((N + 1 : ℕ) : ℝ) * lam)⁻¹) atTop (𝓝 0) := by
    simpa [mul_inv] using ((tendsto_add_atTop_iff_nat 1).mpr
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).const_mul lam⁻¹
  have hu : Tendsto (fun N : ℕ ↦
      (((N + 1 : ℕ) : ℝ) * lam)⁻¹ * (((N + 1 : ℕ) : ℝ) * chungLuEps d (N + 1)) ^ 2)
      atTop (𝓝 0) := by
    simpa [zero_mul] using hinv.mul (hNε.pow 2)
  refine tendstoSpectralDistributionInProb_transfer_of_coupling hp_grg hp_nr hM hlim_grg hu
    (Eventually.of_forall fun N ↦ ?_)
  refine (integral_levyDist_pow_three_grg_nr_le hlam (hd (N + 1)) (hm1 N)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hminf_le : maxDegree d (N + 1) ≤ ((N + 1 : ℕ) : ℝ) * chungLuEps d (N + 1) := by
    rw [chungLuEps_def, mul_div_assoc', le_div_iff₀ (hm1 N), sq, ← mul_assoc]
    have hmul := mul_le_mul_of_nonneg_right (totalDegree_le_mul_maxDegree (d := d) (N + 1))
      (hminf N).le
    linarith
  have hm2_le : sumSqDegree d (N + 1) / totalDegree d (N + 1) ≤ maxDegree d (N + 1) :=
    (div_le_iff₀ (hm1 N)).mpr (sumSqDegree_le_maxDegree_mul_totalDegree (hd (N + 1)))
  rw [← div_pow]
  have hm2_nn : 0 ≤ sumSqDegree d (N + 1) / totalDegree d (N + 1) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hm1 N).le
  exact pow_le_pow_left₀ hm2_nn (hm2_le.trans hminf_le) 2

/-! ### 3. Example 5: Uniform-grid IER graph & rank-2 joint non-vacuity witness -/

/-- Uniform grid vertex weights `w_N(i) = (i + 1) / N` corresponding to `{1/N, 2/N, …, N/N}` on
`Fin N` (`main.tex:868`). -/
def uniformGridWeights (N i : ℕ) : ℝ := ((i + 1 : ℕ) : ℝ) / (N : ℝ)

theorem uniformGridWeights_def (N i : ℕ) :
    uniformGridWeights N i = ((i + 1 : ℕ) : ℝ) / (N : ℝ) := by rfl

/-- Standard uniform probability measure on `[0, 1]`. -/
def uniformProbMeasure : ProbabilityMeasure ℝ :=
  ⟨TauCeti.Probability.uniformMeasure 0 1,
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure_zero_one⟩

theorem uniformProbMeasure_coe :
    (uniformProbMeasure : Measure ℝ) = TauCeti.Probability.uniformMeasure 0 1 := by rfl

/-- The uniform grid weights `w_N(i) = (i + 1) / N` satisfy `HasLimitingWeightLaw` with limit
`uniformProbMeasure`. -/
theorem hasLimitingWeightLaw_uniformGridWeights :
    HasLimitingWeightLaw uniformGridWeights uniformProbMeasure := by
  have hμ0 : (uniformProbMeasure : Measure ℝ) (Set.Iio 0) = 0 := by
    rw [uniformProbMeasure_coe, TauCeti.Probability.uniformMeasure_Iio zero_lt_one zero_le_one]
    simp
  rw [hasLimitingWeightLaw_iff_tendsto_empiricalWeightMeasure
    (fun N i ↦ by rw [uniformGridWeights_def]; positivity) hμ0,
    tendsto_probabilityMeasure_iff_tendsto_levyDist_zero]
  have hinv : Tendsto (fun N : ℕ ↦ (((N + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero (fun _ ↦ levyDist_nonneg _ _) (fun N ↦ ?_) hinv
  set n : ℕ := N + 1
  set nR : ℝ := (n : ℝ)
  have hn_pos : 0 < nR := by positivity
  have hks (x : ℝ) :
      |cdf (empiricalWeightMeasure uniformGridWeights n : Measure ℝ) x -
        cdf (uniformProbMeasure : Measure ℝ) x| ≤ nR⁻¹ := by
    have hcdf_emp :
        cdf (empiricalWeightMeasure uniformGridWeights n : Measure ℝ) x =
          nR⁻¹ *
            ((Finset.univ.filter fun i : Fin n ↦ ((i.val + 1 : ℕ) : ℝ) ≤ x * nR).card : ℝ) := by
      rw [cdf_eq_real, ← integral_indicator_one measurableSet_Iic, integral_empiricalWeightMeasure]
      congr 1; rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, uniformGridWeights_def]
      change (Set.Iic x).indicator 1 (((i.val + 1 : ℕ) : ℝ) / nR) = _
      by_cases hi : ((i.val + 1 : ℕ) : ℝ) ≤ x * nR
      · rw [indicator_of_mem (Set.mem_Iic.mpr ((div_le_iff₀ hn_pos).mpr hi)), Pi.one_apply]
        exact (ite_eq_left_iff.mpr fun h ↦ absurd hi h).symm
      · rw [indicator_of_notMem (mt Set.mem_Iic.mp (by rwa [div_le_iff₀ hn_pos]))]
        exact (ite_eq_right_iff.mpr fun h ↦ absurd h hi).symm
    rw [hcdf_emp, uniformProbMeasure_coe, TauCeti.Probability.cdf_uniformMeasure zero_lt_one x]
    split_ifs with hx0 hx1
    · have hemp : (Finset.univ.filter fun i : Fin n ↦ ((i.val + 1 : ℕ) : ℝ) ≤ x * nR) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i _
        have h1 : (1 : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i.val
        have h2 : x * nR ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hx0 hn_pos.le
        linarith
      rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero, abs_zero]
      exact inv_nonneg.mpr hn_pos.le
    · have hall : (Finset.univ.filter fun i : Fin n ↦ ((i.val + 1 : ℕ) : ℝ) ≤ x * nR) =
          Finset.univ := by
        rw [Finset.filter_eq_self]
        intro i _
        have h1 : ((i.val + 1 : ℕ) : ℝ) ≤ nR := by dsimp [nR]; exact_mod_cast i.isLt
        nlinarith
      rw [hall, Finset.card_univ, Fintype.card_fin, inv_mul_cancel₀ hn_pos.ne', sub_self, abs_zero]
      exact inv_nonneg.mpr hn_pos.le
    · push Not at hx0 hx1
      set m : ℕ := Nat.floor (x * nR)
      have hm_le : (m : ℝ) ≤ x * nR := Nat.floor_le (mul_nonneg hx0.le hn_pos.le)
      have hm_lt : x * nR < (m : ℝ) + 1 := Nat.lt_floor_add_one (x * nR)
      have hm_lt_n : m < n := by
        have hmn : (m : ℝ) < nR := hm_le.trans_lt (by nlinarith)
        change (m : ℝ) < (n : ℝ) at hmn
        exact_mod_cast hmn
      have hcard : (Finset.univ.filter fun i : Fin n ↦ ((i.val + 1 : ℕ) : ℝ) ≤ x * nR).card =
          m := by
        have hset : (Finset.univ.filter fun i : Fin n ↦ ((i.val + 1 : ℕ) : ℝ) ≤ x * nR) =
            Finset.univ.filter fun i : Fin n ↦ i.val < m := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hi
            have : i.val + 1 ≤ m := Nat.le_floor hi
            omega
          · intro hi
            have hle : ((i.val + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hi
            exact hle.trans hm_le
        rw [hset]
        let e : Fin m ↪ Fin n := ⟨fun k ↦ ⟨k.val, k.isLt.trans hm_lt_n⟩,
          fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
        have himg : (Finset.univ.filter fun i : Fin n ↦ i.val < m) = Finset.univ.map e := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
          exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.isLt⟩
        rw [himg, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      rw [hcard, sub_zero, sub_zero, div_one, abs_le]
      have h1 : x - nR⁻¹ = nR⁻¹ * (x * nR - 1) := by field_simp [hn_pos.ne']
      have h2 : nR⁻¹ * (x * nR) = x := by field_simp [hn_pos.ne']
      constructor
      · linarith [mul_le_mul_of_nonneg_left (by linarith : x * nR - 1 ≤ (m : ℝ))
          (inv_nonneg.mpr hn_pos.le)]
      · linarith [mul_le_mul_of_nonneg_left hm_le (inv_nonneg.mpr hn_pos.le),
          inv_nonneg.mpr hn_pos.le]
  refine levyDist_le_of_forall_cdf (inv_pos.mpr hn_pos) fun x ↦ ⟨?_, ?_⟩
  · have hm := monotone_cdf (uniformProbMeasure : Measure ℝ)
      (by linarith [inv_pos.mpr hn_pos] : x - nR⁻¹ ≤ x)
    change cdf (empiricalWeightMeasure uniformGridWeights n : Measure ℝ) (x - nR⁻¹) - nR⁻¹ ≤
      cdf (uniformProbMeasure : Measure ℝ) x
    linarith [(abs_le.mp (hks (x - nR⁻¹))).2]
  · have hm := monotone_cdf (empiricalWeightMeasure uniformGridWeights n : Measure ℝ)
      (by linarith [inv_pos.mpr hn_pos] : x ≤ x + nR⁻¹)
    change cdf (uniformProbMeasure : Measure ℝ) x ≤
      cdf (empiricalWeightMeasure uniformGridWeights n : Measure ℝ) (x + nR⁻¹) + nR⁻¹
    linarith [(abs_le.mp (hks x)).1]

/-- **Example 5 (`main.tex:868–872`)**: any sparse inhomogeneous random graph on uniform grid
weights `w_i = i / N` with continuous bounded symmetric kernel `f` has limiting spectral
distribution `sparseLSD f uniformProbMeasure lam`. -/
theorem tendstoSpectralDistributionInProb_uniformGrid_sparse
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} {M : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℝ}
    {ε : ℕ → ℝ} {lam : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : IsIERKernel f) (hε : IsSparseScaling ε lam)
    (hM : IsIERAdjacencyEnsemble P M ε f uniformGridWeights) :
    TendstoSpectralDistributionInProb (fun N ↦ P (N + 1))
      (fun N ω ↦ sparseScaledAdj lam (M (N + 1) ω))
      (fun N ω ↦ hM.isHermitian_sparseScaledAdj lam (N + 1) ω)
      (sparseLSD f uniformProbMeasure lam : Measure ℝ) :=
  tendstoSpectralDistributionInProb_sparseScaledAdj hε hf hasLimitingWeightLaw_uniformGridWeights hM

/-- Rank-2 connectivity kernel `f(x, y) = r_1(x) r_1(y) + r_2(x) r_2(y)` from Figure 3
(`main.tex:892`, `\label{pap1-fig:IRG}`), with `r_1(x) = x / (1 + x)` and `r_2(x) = x` on `[0, 1]`.
-/
def figRankTwoKernel (x y : ℝ) : ℝ :=
  let r₁ := fun t : ℝ ↦ max t 0 / (1 + max t 0)
  let r₂ := fun t : ℝ ↦ min (max t 0) 1
  r₁ x * r₁ y + r₂ x * r₂ y

theorem figRankTwoKernel_def (x y : ℝ) :
    figRankTwoKernel x y =
      (max x 0 / (1 + max x 0)) * (max y 0 / (1 + max y 0)) +
        min (max x 0) 1 * min (max y 0) 1 := by rfl

/-- On `[0, 1]²`, `figRankTwoKernel x y` equals `(x / (1 + x)) * (y / (1 + y)) + x * y`. -/
theorem figRankTwoKernel_eq_of_mem_Icc {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    figRankTwoKernel x y = (x / (1 + x)) * (y / (1 + y)) + x * y := by
  rw [figRankTwoKernel_def, max_eq_left hx.1, max_eq_left hy.1,
    min_eq_left hx.2, min_eq_left hy.2]

/-- `figRankTwoKernel` satisfies `IsLipschitzIERKernel` (bounded by `2`, Lipschitz constant `2`). -/
theorem isLipschitzIERKernel_figRankTwoKernel : IsLipschitzIERKernel figRankTwoKernel := by
  let r₁ : ℝ → ℝ := fun t ↦ max t 0 / (1 + max t 0)
  let r₂ : ℝ → ℝ := fun t ↦ min (max t 0) 1
  have hr₁_mem (t : ℝ) : 0 ≤ r₁ t ∧ r₁ t ≤ 1 := by
    have h0 : 0 ≤ max t 0 := le_max_right t 0
    exact ⟨div_nonneg h0 (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
  have hr₂_mem (t : ℝ) : 0 ≤ r₂ t ∧ r₂ t ≤ 1 :=
    ⟨le_min (le_max_right t 0) zero_le_one, min_le_right _ _⟩
  have hr₁_cont : Continuous r₁ :=
    (continuous_id.max continuous_const).div
      (continuous_const.add (continuous_id.max continuous_const))
      fun t ↦ by linarith [le_max_right t 0]
  have hr₂_cont : Continuous r₂ := (continuous_id.max continuous_const).min continuous_const
  have hcont : Continuous (Function.uncurry figRankTwoKernel) :=
    ((hr₁_cont.comp continuous_fst).mul (hr₁_cont.comp continuous_snd)).add
      ((hr₂_cont.comp continuous_fst).mul (hr₂_cont.comp continuous_snd))
  have hier : IsIERKernel figRankTwoKernel := by
    rw [isIERKernel_def]
    refine ⟨fun x y _ _ ↦ by simp only [figRankTwoKernel_def]; ring,
      fun x y _ _ ↦ add_nonneg (mul_nonneg (hr₁_mem x).1 (hr₁_mem y).1)
        (mul_nonneg (hr₂_mem x).1 (hr₂_mem y).1),
      hcont.continuousOn, ⟨2, two_pos, fun x y _ _ ↦ ?_⟩⟩
    change r₁ x * r₁ y + r₂ x * r₂ y ≤ 2
    linarith [(mul_le_mul (hr₁_mem x).2 (hr₁_mem y).2 (hr₁_mem y).1 zero_le_one).trans_eq
        (one_mul 1),
      (mul_le_mul (hr₂_mem x).2 (hr₂_mem y).2 (hr₂_mem y).1 zero_le_one).trans_eq (one_mul 1)]
  rw [isLipschitzIERKernel_def]
  refine ⟨hier, ⟨2, by norm_num, fun x₁ x₂ y _ _ _ ↦ ?_⟩⟩
  change |r₁ x₁ * r₁ y + r₂ x₁ * r₂ y - (r₁ x₂ * r₁ y + r₂ x₂ * r₂ y)| ≤ 2 * |x₁ - x₂|
  have hmax_lip : |max x₁ 0 - max x₂ 0| ≤ |x₁ - x₂| := by
    simpa [Real.dist_eq] using ((LipschitzWith.id).max_const (0 : ℝ)).dist_le_mul x₁ x₂
  have hr₁_lip : |r₁ x₁ - r₁ x₂| ≤ |x₁ - x₂| := by
    set a := max x₁ 0; set b := max x₂ 0
    have ha : 0 ≤ a := le_max_right x₁ 0; have hb : 0 ≤ b := le_max_right x₂ 0
    have hdiff : r₁ x₁ - r₁ x₂ = (a - b) / ((1 + a) * (1 + b)) := by
      dsimp [r₁, a, b]; field_simp [(by linarith : 1 + a ≠ 0), (by linarith : 1 + b ≠ 0)]; ring
    rw [hdiff, abs_div, abs_of_pos (by positivity : 0 < (1 + a) * (1 + b))]
    exact (div_le_self (abs_nonneg _) (by nlinarith)).trans hmax_lip
  have hr₂_lip : |r₂ x₁ - r₂ x₂| ≤ |x₁ - x₂| := by
    have h1 : |r₂ x₁ - r₂ x₂| ≤ |max x₁ 0 - max x₂ 0| := by
      simpa [Real.dist_eq, r₂] using
        ((LipschitzWith.id).min_const (1 : ℝ)).dist_le_mul (max x₁ 0) (max x₂ 0)
    exact h1.trans hmax_lip
  calc |r₁ x₁ * r₁ y + r₂ x₁ * r₂ y - (r₁ x₂ * r₁ y + r₂ x₂ * r₂ y)|
      = |(r₁ x₁ - r₁ x₂) * r₁ y + (r₂ x₁ - r₂ x₂) * r₂ y| := by congr 1; ring
    _ ≤ |(r₁ x₁ - r₁ x₂) * r₁ y| + |(r₂ x₁ - r₂ x₂) * r₂ y| := abs_add_le _ _
    _ = |r₁ x₁ - r₁ x₂| * r₁ y + |r₂ x₁ - r₂ x₂| * r₂ y := by
        rw [abs_mul, abs_mul, abs_of_nonneg (hr₁_mem y).1, abs_of_nonneg (hr₂_mem y).1]
    _ ≤ |r₁ x₁ - r₁ x₂| * 1 + |r₂ x₁ - r₂ x₂| * 1 := by
        gcongr; exacts [(hr₁_mem y).2, (hr₂_mem y).2]
    _ ≤ 2 * |x₁ - x₂| := by linarith

/-- **Joint non-vacuity witness across all headline theorems (`arXiv:2312.02805v1`)**:
on the non-rank-1 Figure 3 kernel `figRankTwoKernel`, uniform grid weights `w_i = i / N` with limit
`uniformProbMeasure`, sparse scaling `ε_sparse N = min 1 (5 / N)` (`λ = 5`), dense scaling
`ε_dense N = min 1 ((√(N + 1))⁻¹)`, canonical Bernoulli ensembles, and `z = i`, Theorems 2.1,
2.6(a,b), 2.7, Proposition 2.2(b), and Corollaries 2.8–2.9 all hold simultaneously. -/
theorem main_theorems_joint_nonvacuity_witness :
    let f := figRankTwoKernel
    let w := uniformGridWeights
    let μ_w := uniformProbMeasure
    let lam : ℝ := 5
    let ε_s : ℕ → ℝ := fun N ↦ if N = 0 then 0 else min 1 (lam / (N : ℝ))
    let ε_d : ℕ → ℝ := fun N ↦ min 1 ((Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹)
    let P_s : ∀ N, Measure (canonicalBernoulliSpace N) := fun N ↦
      canonicalBernoulliMeasure fun i j : Fin N ↦ ierEdgeProb (ε_s N) f (w N) i.val j.val
    let P_d : ∀ N, Measure (canonicalBernoulliSpace N) := fun N ↦
      canonicalBernoulliMeasure fun i j : Fin N ↦ ierEdgeProb (ε_d N) f (w N) i.val j.val
    IsLipschitzIERKernel f ∧
      HasLimitingWeightLaw w μ_w ∧
      IsSparseScaling ε_s lam ∧
      IsDenseScaling ε_d ∧
      (∀ (hMs : IsIERAdjacencyEnsemble P_s canonicalBernoulliMatrix ε_s f w)
         (hMd : IsIERAdjacencyEnsemble P_d canonicalBernoulliMatrix ε_d f w),
        TendstoSpectralDistributionInProb (fun N ↦ P_d (N + 1))
          (fun N ω ↦ denseScaledAdj (N + 1) (ε_d (N + 1)) (canonicalBernoulliMatrix (N + 1) ω))
          (fun N ω ↦ hMd.isHermitian_denseScaledAdj (N + 1) ω)
          (denseLSD f μ_w : Measure ℝ) ∧
        TendstoSpectralDistributionInProb (fun N ↦ P_s (N + 1))
          (fun N ω ↦ sparseScaledAdj lam (canonicalBernoulliMatrix (N + 1) ω))
          (fun N ω ↦ hMs.isHermitian_sparseScaledAdj lam (N + 1) ω)
          (sparseLSD f μ_w lam : Measure ℝ) ∧
        Tendsto (fun lam' : ℝ ↦ sparseLSD f μ_w lam') atTop (𝓝 (denseLSD f μ_w)) ∧
        khorunzhyOp f μ_w lam Complex.I (khorunzhyFixedPoint f μ_w lam Complex.I) =
          khorunzhyFixedPoint f μ_w lam Complex.I ∧
        resolventTransform (sparseLSD f μ_w lam : Measure ℝ) Complex.I =
          Complex.I * ∫ y, (Real.exp (-lam * degreeFn f μ_w y) : ℂ) *
            (∫ v in Set.Ioi (0 : ℝ), Complex.exp (Complex.I * (v : ℂ) * Complex.I) *
              Complex.exp ((lam : ℂ) *
                khorunzhyFixedPoint f μ_w lam Complex.I (Real.toNNReal y, Real.toNNReal (v / lam))))
            ∂(μ_w : Measure ℝ) ∧
        resolventTransform (denseLSD f μ_w : Measure ℝ) Complex.I =
          ∫ x, denseStieltjesKernel f μ_w Complex.I x ∂(μ_w : Measure ℝ) ∧
        Tendsto (fun lam' : ℝ ↦ resolventTransform (sparseLSD f μ_w lam' : Measure ℝ) Complex.I)
          atTop (𝓝 (resolventTransform (denseLSD f μ_w : Measure ℝ) Complex.I))) := by
  intro f w μ_w lam ε_s ε_d P_s P_d
  have hf : IsLipschitzIERKernel f := isLipschitzIERKernel_figRankTwoKernel
  have hw : HasLimitingWeightLaw w μ_w := hasLimitingWeightLaw_uniformGridWeights
  have hμ0 : (μ_w : Measure ℝ) (Set.Iio 0) = 0 := (hasLimitingWeightLaw_def w μ_w ▸ hw).2.1
  have hε_s : IsSparseScaling ε_s lam := by
    rw [isSparseScaling_def]
    refine ⟨by norm_num [lam], fun N ↦ ?_, tendsto_const_nhds.congr' ?_⟩
    · dsimp [ε_s]; split_ifs
      · exact le_rfl
      · exact le_min zero_le_one (by dsimp [lam]; positivity)
    · filter_upwards [eventually_ge_atTop 5] with N hN
      have hN0 : N ≠ 0 := by omega
      have hN5 : (5 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hle : lam / (N : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hN5
      dsimp [ε_s]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hN0, min_eq_right hle,
        mul_div_cancel₀ _ (by positivity)]
  have hε_d : IsDenseScaling ε_d := by
    rw [isDenseScaling_def]
    have hsqrt_top : Tendsto (fun N : ℕ ↦ Real.sqrt ((N + 1 : ℕ) : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp
        ((tendsto_add_atTop_iff_nat 1).mpr tendsto_natCast_atTop_atTop)
    have hinv0 : Tendsto (fun N : ℕ ↦ (Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hsqrt_top
    refine ⟨fun N ↦ le_min zero_le_one (by positivity), ?_, ?_⟩
    · refine hinv0.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hge1 : (1 : ℝ) ≤ Real.sqrt ((N + 1 : ℕ) : ℝ) :=
        Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ N + 1))
      exact (min_eq_right (inv_le_one_of_one_le₀ hge1)).symm
    · have hhalf : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) * Real.sqrt ((N + 1 : ℕ) : ℝ)) atTop atTop :=
        Tendsto.const_mul_atTop (by norm_num) hsqrt_top
      refine tendsto_atTop_mono' atTop ?_ hhalf
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hge1 : (1 : ℝ) ≤ Real.sqrt ((N + 1 : ℕ) : ℝ) :=
        Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ N + 1))
      have hmin : ε_d N = (Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹ :=
        min_eq_right (inv_le_one_of_one_le₀ hge1)
      rw [hmin]
      have hN_ge : (1 / 2 : ℝ) * ((N + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        push_cast; linarith
      have hrt_pos : 0 < Real.sqrt ((N + 1 : ℕ) : ℝ) := by positivity
      calc (1 / 2 : ℝ) * Real.sqrt ((N + 1 : ℕ) : ℝ)
          = (1 / 2 : ℝ) * ((N + 1 : ℕ) : ℝ) * (Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹ := by
              field_simp [hrt_pos.ne']
              rw [Real.sq_sqrt (by positivity)]
        _ ≤ (N : ℝ) * (Real.sqrt ((N + 1 : ℕ) : ℝ))⁻¹ :=
              mul_le_mul_of_nonneg_right hN_ge (by positivity)
  have hz : (0 : ℝ) < Complex.I.im := by simp
  have hlam : (0 : ℝ) < lam := by norm_num [lam]
  refine ⟨hf, hw, hε_s, hε_d, fun hMs hMd ↦
    ⟨tendstoSpectralDistributionInProb_denseScaledAdj hε_d hf.isIERKernel hw hMd,
     tendstoSpectralDistributionInProb_sparseScaledAdj hε_s hf.isIERKernel hw hMs,
     tendsto_sparseLSD_atTop hf.isIERKernel hμ0,
     khorunzhyOp_khorunzhyFixedPoint hf hμ0 hlam hz,
     resolventTransform_sparseLSD hf hμ0 hlam hz,
     resolventTransform_denseLSD_eq_integral hf.isIERKernel hμ0 hz,
     tendsto_resolventTransform_sparseLSD_atTop hf.isIERKernel hμ0 hz⟩⟩

end Papers.arxiv_2312_02805

end
