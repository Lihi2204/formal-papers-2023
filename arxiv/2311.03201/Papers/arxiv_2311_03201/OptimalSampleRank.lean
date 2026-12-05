module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Zhang, "Spatial Process Approximations:
   Assessing Their Necessity", arXiv:2311.03201 (v1), https://arxiv.org/abs/2311.03201. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_03201.OptimalLowRank

/-!
# Sample-Site Optimal Low-Rank Approximation (Theorem 4 / Optimality C)

This module proves the finite sample-site low-rank approximation optimality theorem from Section 4
of `arXiv:2311.03201v1` (`JRSSB.tex`, Theorem 4 /
`\label{Thm-Optm-C}`):

* **Lower bound (`optimality_C_lower_bound`)**: for every $k$-dimensional subspace $W_k \le H$,
  $\sum_{j=0}^{n-1} E(Y(s_j) - \Pi[Y(s_j) \mid W_k])^2 \ge \sum_{i=k}^{n-1} \lambda_{n,i}$.
* **Attainment (`optimality_C_attained`)**: for any $k \le \dim H_n$, the subspace
  $W_k = \mathrm{span}\{Z_0, \dots, Z_{k-1}\} \le H_n \le H$ spanned by the first $k$ sample
  principal components has $\dim W_k = k$ and attains
  $\sum_{j=0}^{n-1} E(Y(s_j) - \Pi[Y(s_j) \mid W_k])^2 = \sum_{i=k}^{n-1} \lambda_{n,i}$.
* **Rank-$k$ factor lower bound (`optimality_C_factor_lower_bound`)**: for any matrix
  $A \in \mathbb{R}^{n \times k}$ and random variables $Z_0, \dots, Z_{k-1} \in L^2(\mathbb{P})$,
  $\sum_{j=0}^{n-1} E(Y(s_j) - \sum_{r=0}^{k-1} a_{jr} Z_r)^2 \ge \sum_{i=k}^{n-1} \lambda_{n,i}$.

## Main declarations

* `CenteredSpatialProcess.optimality_C_lower_bound`
* `CenteredSpatialProcess.optimality_C_attained`
* `CenteredSpatialProcess.optimality_C_factor_lower_bound`

## Source correspondence

* Formalized version: `arXiv:2311.03201v1` (`JRSSB.tex`).
* Section 3, sample-site optimality inequality (line 155): `optimality_C_attained`.
* Section 4, Optimality C (`\label{Thm-Optm-C}`): `optimality_C_lower_bound`,
  `optimality_C_attained`, `optimality_C_factor_lower_bound`.

-/

@[expose] public section

open MeasureTheory Finset Filter Topology
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2311_03201

private lemma hilbertBasis_tsum_inner_sq_sample {ι : Type*} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : HilbertBasis ι ℝ E) (x : E) :
    Summable (fun i : ι ↦ ⟪b i, x⟫_ℝ ^ 2) ∧ ∑' i : ι, ⟪b i, x⟫_ℝ ^ 2 = ‖x‖ ^ 2 := by
  have hsumm := b.summable_inner_mul_inner x x
  have htsum := b.tsum_inner_mul_inner x x
  have heq : (fun i : ι ↦ ⟪x, b i⟫_ℝ * ⟪b i, x⟫_ℝ) = fun i : ι ↦ ⟪b i, x⟫_ℝ ^ 2 := by
    ext i
    rw [real_inner_comm x (b i), sq]
  rw [heq] at hsumm htsum
  rw [real_inner_self_eq_norm_sq] at htsum
  exact ⟨hsumm, htsum⟩

private lemma orthonormalBasis_sum_inner_sq_sample {ι : Type*} [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (b : OrthonormalBasis ι ℝ E) (x : E) :
    ∑ i : ι, ⟪b i, x⟫_ℝ ^ 2 = ‖x‖ ^ 2 := by
  simpa using (hilbertBasis_tsum_inner_sq_sample b.toHilbertBasis x).2

private lemma norm_sub_starProjection_le_sample {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (U : Submodule ℝ E) [U.HasOrthogonalProjection] {x z : E}
    (hz : z ∈ U) :
    ‖x - U.starProjection x‖ ≤ ‖x - z‖ := by
  have hPz : U.starProjection z = z := Submodule.starProjection_eq_self_iff.mpr hz
  have hdiff : x - U.starProjection x = (x - z) - U.starProjection (x - z) := by
    rw [map_sub, hPz]
    abel
  have horth : ⟪(x - z) - U.starProjection (x - z), U.starProjection (x - z)⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal
      (Submodule.sub_starProjection_mem_orthogonal (K := U) (x - z))
      (Submodule.le_orthogonal_orthogonal (K := U) (U.starProjection_apply_mem (x - z)))
  have hadd := norm_add_sq_real ((x - z) - U.starProjection (x - z)) (U.starProjection (x - z))
  rw [sub_add_cancel, horth] at hadd
  have hsq : ‖x - U.starProjection x‖ ^ 2 ≤ ‖x - z‖ ^ 2 := by
    rw [hdiff]
    nlinarith [sq_nonneg ‖U.starProjection (x - z)‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma exists_finrank_subspace_sup_sample {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {k : ℕ} (W₀ : Submodule ℝ E)
    [FiniteDimensional ℝ W₀] (hW₀ : Module.finrank ℝ W₀ ≤ k)
    (hdim : ¬ FiniteDimensional ℝ E ∨ k ≤ Module.finrank ℝ E) :
    ∃ (W : Submodule ℝ E) (_ : FiniteDimensional ℝ W), W₀ ≤ W ∧ Module.finrank ℝ W = k := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hW₀
  induction m generalizing k with
  | zero =>
    exact ⟨W₀, inferInstance, le_rfl, by omega⟩
  | succ m ih =>
    have hdim1 : ¬ FiniteDimensional ℝ E ∨ k - 1 ≤ Module.finrank ℝ E :=
      hdim.imp id (fun h ↦ by omega)
    obtain ⟨W, hfinW, hW₀W, hrankW⟩ := ih (k := k - 1) (by omega) hdim1 (by omega)
    have hW_ne_top : W ≠ ⊤ := by
      intro htop
      rcases hdim with hnotfin | hle
      · apply hnotfin
        have htop_fin : FiniteDimensional ℝ (⊤ : Submodule ℝ E) := htop ▸ hfinW
        exact LinearEquiv.finiteDimensional (Submodule.topEquiv (R := ℝ) (M := E))
      · have hrank_top : Module.finrank ℝ W = Module.finrank ℝ E := by
          rw [htop]
          exact finrank_top ℝ E
        omega
    have hex_v : ∃ v : E, v ∉ W := by
      by_contra hall
      push Not at hall
      apply hW_ne_top
      exact eq_top_iff.mpr fun v _ ↦ hall v
    obtain ⟨v, hv⟩ := hex_v
    let L : Submodule ℝ E := Submodule.span ℝ {v}
    have hdisj : Disjoint W L := by
      rw [Submodule.disjoint_span_singleton]
      exact fun hvW ↦ (hv hvW).elim
    have hv_ne : v ≠ 0 := fun h0 ↦ hv (h0 ▸ W.zero_mem)
    have hrankL : Module.finrank ℝ L = 1 := finrank_span_singleton hv_ne
    have hfinL : FiniteDimensional ℝ L :=
      FiniteDimensional.span_of_finite ℝ (Set.finite_singleton v)
    let W' : Submodule ℝ E := W ⊔ L
    have hfinW' : FiniteDimensional ℝ W' := Submodule.finiteDimensional_sup W L
    have hrankW' : Module.finrank ℝ W' = k := by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq W L
      rw [hdisj.eq_bot, finrank_bot, add_zero, hrankW, hrankL] at hsup
      have hk1 : k - 1 + 1 = k := by omega
      rw [hk1] at hsup
      exact hsup
    exact ⟨W', hfinW', hW₀W.trans le_sup_left, hrankW'⟩

namespace CenteredSpatialProcess

variable {d : ℕ} {Ω : Type*} [MeasureSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (proc : CenteredSpatialProcess d Ω P)

/-- **Theorem 4 / Optimality C (Lower Bound)** (`arXiv:2311.03201v1`, `\label{Thm-Optm-C}`):
for every $k$-dimensional subspace $W_k \le H$,
$\sum_{j=0}^{n-1} E(Y(s_j) - \Pi[Y(s_j) \mid W_k])^2 \ge \sum_{i=k}^{n-1} \lambda_{n,i}$. -/
theorem optimality_C_lower_bound {n k : ℕ} (hk : k ≤ n) (s : Fin n → proc.domain)
    (W : Submodule ℝ proc.processHilbertSpace) [FiniteDimensional ℝ W]
    (hdim : Module.finrank ℝ W = k) :
    ∑ i : Fin n with k ≤ i.1, proc.sampleEigenvalues s i ≤
      ∑ j : Fin n,
        ‖proc.field (s j) -
          (W.map proc.processHilbertSpace.subtype).starProjection (proc.field (s j))‖ ^ 2 := by
  classical
  set W_Lp : Submodule ℝ (Lp ℝ 2 P) := W.map proc.processHilbertSpace.subtype with hWLp_def
  have hfin_W_Lp : FiniteDimensional ℝ W_Lp := hWLp_def ▸ inferInstance
  have hcomp_W_Lp : CompleteSpace W_Lp := FiniteDimensional.completeSpace ℝ W_Lp
  let Q : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P := ContinuousLinearMap.id ℝ (Lp ℝ 2 P) - W_Lp.starProjection
  let b := proc.sampleEigenvectorBasis s
  let Z : Fin n → Lp ℝ 2 P := fun i ↦ proc.principalComponent s i
  have hsum_Q : ∑ j : Fin n, ‖Q (proc.field (s j))‖ ^ 2 = ∑ i : Fin n, ‖Q (Z i)‖ ^ 2 := by
    have hexp (j : Fin n) : Q (proc.field (s j)) = ∑ i : Fin n, (b i).ofLp j • Q (Z i) := by
      rw [proc.sample_eq_sum_principalComponent s j, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul]
      rfl
    simp_rw [hexp, ← real_inner_self_eq_norm_sq, sum_inner, inner_sum, inner_smul_left,
      inner_smul_right, conj_trivial]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    have hterm (l : Fin n) :
        ∑ j : Fin n, (b i).ofLp j * ((b l).ofLp j * ⟪Q (Z i), Q (Z l)⟫_ℝ) =
          (if i = l then 1 else 0) * ⟪Q (Z i), Q (Z l)⟫_ℝ := by
      have hfactor :
          ∑ j : Fin n, (b i).ofLp j * ((b l).ofLp j * ⟪Q (Z i), Q (Z l)⟫_ℝ) =
            (∑ j : Fin n, (b i).ofLp j * (b l).ofLp j) * ⟪Q (Z i), Q (Z l)⟫_ℝ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hfactor]
      have horth_b : ∑ j : Fin n, (b i).ofLp j * (b l).ofLp j = if i = l then 1 else 0 := by
        have h1 : ⟪b i, b l⟫_ℝ = if i = l then 1 else 0 :=
          orthonormal_iff_ite.mp b.orthonormal i l
        rw [← h1, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [RCLike.inner_apply, conj_trivial, mul_comm]
      rw [horth_b]
    simp_rw [hterm]
    simp
  obtain ⟨u⟩ : Nonempty (OrthonormalBasis (Fin k) ℝ W_Lp) :=
    ⟨(stdOrthonormalBasis ℝ W_Lp).reindex (finCongr (by
      rw [← hdim, hWLp_def]
      exact (LinearEquiv.finrank_eq
        (Submodule.equivMapOfInjective proc.processHilbertSpace.subtype
          (fun _ _ h ↦ Subtype.ext h) W)).symm))⟩
  have hQ_Z (i : Fin n) :
      ‖Q (Z i)‖ ^ 2 = proc.sampleEigenvalues s i - ∑ r : Fin k, ⟪(u r : Lp ℝ 2 P), Z i⟫_ℝ ^ 2 := by
    have horth : ⟪Q (Z i), W_Lp.starProjection (Z i)⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal
        (Submodule.sub_starProjection_mem_orthogonal (K := W_Lp) (Z i))
        (Submodule.le_orthogonal_orthogonal (K := W_Lp)
          (Submodule.starProjection_apply_mem W_Lp (Z i)))
    have hpyth : ‖Q (Z i)‖ ^ 2 + ‖W_Lp.starProjection (Z i)‖ ^ 2 = ‖Z i‖ ^ 2 := by
      have hadd := norm_add_sq_real (Q (Z i)) (W_Lp.starProjection (Z i))
      have hsum_v : Q (Z i) + W_Lp.starProjection (Z i) = Z i := sub_add_cancel _ _
      rw [hsum_v, horth] at hadd
      linarith
    have hproj_norm : ‖W_Lp.starProjection (Z i)‖ ^ 2 =
        ∑ r : Fin k, ⟪(u r : Lp ℝ 2 P), Z i⟫_ℝ ^ 2 := by
      let pz : W_Lp := ⟨W_Lp.starProjection (Z i), Submodule.starProjection_apply_mem W_Lp (Z i)⟩
      have hp := orthonormalBasis_sum_inner_sq_sample u pz
      change ∑ r : Fin k, ⟪u r, pz⟫_ℝ ^ 2 = ‖W_Lp.starProjection (Z i)‖ ^ 2 at hp
      rw [← hp]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have h1 : ⟪u r, pz⟫_ℝ = ⟪W_Lp.starProjection (Z i), (u r : Lp ℝ 2 P)⟫_ℝ :=
        real_inner_comm _ _
      rw [h1, Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr (u r).2, real_inner_comm]
    have hZ_norm := proc.norm_sq_principalComponent s i
    change ‖Z i‖ ^ 2 = proc.sampleEigenvalues s i at hZ_norm
    linarith
  let I_pos := Finset.univ.filter fun i : Fin n ↦ 0 < proc.sampleEigenvalues s i
  let e_pos : I_pos → Lp ℝ 2 P := fun i ↦
    (Real.sqrt (proc.sampleEigenvalues s i.1))⁻¹ • Z i.1
  have he_orth : Orthonormal ℝ e_pos := by
    rw [orthonormal_iff_ite]
    intro i l
    have hi_pos : 0 < proc.sampleEigenvalues s i.1 := (Finset.mem_filter.mp i.2).2
    simp only [e_pos, inner_smul_left, inner_smul_right, conj_trivial]
    have hip := proc.inner_principalComponent s i.1 l.1
    change ⟪Z i.1, Z l.1⟫_ℝ = _ at hip
    rw [hip]
    by_cases hil : i = l
    · subst hil
      rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
        ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt hi_pos.le, inv_mul_cancel₀ hi_pos.ne']
    · have hval : i.1 ≠ l.1 := fun h ↦ hil (Subtype.ext h)
      simp only [ite_eq_right_iff.mpr fun h ↦ (hil h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hval h).elim, mul_zero]
  let w : Fin n → ℝ := fun i ↦
    if 0 < proc.sampleEigenvalues s i then
      ∑ r : Fin k, ⟪(u r : Lp ℝ 2 P), (Real.sqrt (proc.sampleEigenvalues s i))⁻¹ • Z i⟫_ℝ ^ 2
    else 0
  have hw_nn (i : Fin n) : 0 ≤ w i := by
    dsimp only [w]
    split_ifs
    · exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    · exact le_rfl
  have hw_le_one (i : Fin n) : w i ≤ 1 := by
    dsimp only [w]
    split_ifs with hpos
    · let ei : Lp ℝ 2 P := (Real.sqrt (proc.sampleEigenvalues s i))⁻¹ • Z i
      have hu_coe_orth : Orthonormal ℝ (fun r : Fin k ↦ (u r : Lp ℝ 2 P)) := by
        rw [orthonormal_iff_ite]
        intro r₁ r₂
        change ⟪u r₁, u r₂⟫_ℝ = _
        exact orthonormal_iff_ite.mp u.orthonormal r₁ r₂
      have hb := hu_coe_orth.sum_inner_products_le (s := Finset.univ) ei
      simp only [Real.norm_eq_abs, sq_abs] at hb
      have hei_norm : ‖ei‖ ^ 2 = 1 := by
        have h1 : ‖Z i‖ ^ 2 = proc.sampleEigenvalues s i := proc.norm_sq_principalComponent s i
        simp only [ei, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
          Real.sq_sqrt hpos.le, h1]
        exact inv_mul_cancel₀ hpos.ne'
      linarith
    · exact zero_le_one
  have hw_tot : ∑ i : Fin n, w i ≤ (k : ℝ) := by
    have hsum_Ipos : ∑ i : Fin n, w i =
        ∑ i : I_pos, ∑ r : Fin k, ⟪(u r : Lp ℝ 2 P), e_pos i⟫_ℝ ^ 2 := by
      rw [← Finset.sum_filter (p := fun i : Fin n ↦ 0 < proc.sampleEigenvalues s i)
        (f := fun i ↦ ∑ r : Fin k,
          ⟪(u r : Lp ℝ 2 P), (Real.sqrt (proc.sampleEigenvalues s i))⁻¹ • Z i⟫_ℝ ^ 2)]
      exact (Finset.sum_coe_sort I_pos _).symm
    rw [hsum_Ipos, Finset.sum_comm]
    calc ∑ r : Fin k, ∑ i : I_pos, ⟪(u r : Lp ℝ 2 P), e_pos i⟫_ℝ ^ 2
        ≤ ∑ r : Fin k, ‖(u r : Lp ℝ 2 P)‖ ^ 2 := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          have hb := he_orth.sum_inner_products_le (s := Finset.univ) (u r : Lp ℝ 2 P)
          simpa only [Real.norm_eq_abs, sq_abs, real_inner_comm] using hb
      _ = ∑ _r : Fin k, (1 : ℝ) := Finset.sum_congr rfl fun r _ ↦ by
          change ‖u r‖ ^ 2 = 1
          rw [u.orthonormal.1 r, one_pow]
      _ = (k : ℝ) := by simp
  have hQ_Z_eq (i : Fin n) :
      ‖Q (Z i)‖ ^ 2 = proc.sampleEigenvalues s i * (1 - w i) := by
    rw [hQ_Z i]
    dsimp only [w]
    split_ifs with hpos
    · simp only [inner_smul_right, mul_pow, inv_pow, Real.sq_sqrt hpos.le, ← Finset.mul_sum]
      have hne : proc.sampleEigenvalues s i ≠ 0 := hpos.ne'
      field_simp
    · push Not at hpos
      have h0 : proc.sampleEigenvalues s i = 0 :=
        le_antisymm hpos (proc.sampleEigenvalues_nonneg s i)
      have hZ0 : Z i = 0 := by
        rw [← norm_eq_zero]
        have h1 : ‖Z i‖ ^ 2 = proc.sampleEigenvalues s i := proc.norm_sq_principalComponent s i
        rw [h0] at h1
        nlinarith [norm_nonneg (Z i)]
      simp [h0, hZ0]
  have hky_fin : ∑ i : Fin n, proc.sampleEigenvalues s i * w i ≤
      ∑ i : Fin n with i.1 < k, proc.sampleEigenvalues s i := by
    by_cases hkn : k = n
    · subst hkn
      have huniv_eq : (Finset.univ.filter fun i : Fin k ↦ i.1 < k) = Finset.univ := by
        ext i
        simp
      rw [huniv_eq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact mul_le_of_le_one_right (proc.sampleEigenvalues_nonneg s i) (hw_le_one i)
    · have hk_lt_n : k < n := lt_of_le_of_ne hk hkn
      let ik : Fin n := ⟨k, hk_lt_n⟩
      let lam_k : ℝ := proc.sampleEigenvalues s ik
      have hlam_k_nn : 0 ≤ lam_k := proc.sampleEigenvalues_nonneg s ik
      have hsplit_w : ∑ i : Fin n, proc.sampleEigenvalues s i * w i =
          (∑ i : Fin n with i.1 < k, proc.sampleEigenvalues s i * w i) +
            ∑ i : Fin n with ¬ i.1 < k, proc.sampleEigenvalues s i * w i :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.1 < k) _).symm
      have hge_k : ∑ i : Fin n with ¬ i.1 < k, proc.sampleEigenvalues s i * w i ≤
          ∑ i : Fin n with ¬ i.1 < k, lam_k * w i := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hnot_lt : ¬ i.1 < k := (Finset.mem_filter.mp hi).2
        have hle : proc.sampleEigenvalues s i ≤ lam_k :=
          proc.sampleEigenvalues_antitone s (Fin.le_def.mpr (by dsimp only [ik]; omega))
        exact mul_le_mul_of_nonneg_right hle (hw_nn i)
      have hlt_k : ∑ i : Fin n with i.1 < k, proc.sampleEigenvalues s i * w i ≤
          (∑ i : Fin n with i.1 < k, proc.sampleEigenvalues s i) -
            ∑ i : Fin n with i.1 < k, lam_k * (1 - w i) := by
        have hterm (i : Fin n) (hi : i.1 < k) :
            proc.sampleEigenvalues s i * w i ≤
              proc.sampleEigenvalues s i - lam_k * (1 - w i) := by
          have hge : lam_k ≤ proc.sampleEigenvalues s i :=
            proc.sampleEigenvalues_antitone s (Fin.le_def.mpr (by dsimp only [ik]; omega))
          have h1mw : 0 ≤ 1 - w i := sub_nonneg.mpr (hw_le_one i)
          nlinarith
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum fun i hi ↦ hterm i (Finset.mem_filter.mp hi).2
      have hcard_lt : (Finset.univ.filter fun i : Fin n ↦ i.1 < k).card = k := by
        conv_rhs => rw [← Finset.card_range k]
        refine Finset.card_bij (fun (i : Fin n) _ ↦ i.1)
          (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun r hr ↦ ⟨⟨r, lt_trans (Finset.mem_range.mp hr) hk_lt_n⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩)
      have hcombine :
          (∑ i : Fin n with ¬ i.1 < k, lam_k * w i) -
            (∑ i : Fin n with i.1 < k, lam_k * (1 - w i)) =
          lam_k * ((∑ i : Fin n, w i) - k) := by
        have h1 : ∑ i : Fin n with i.1 < k, lam_k * (1 - w i) =
            lam_k * (k : ℝ) - ∑ i : Fin n with i.1 < k, lam_k * w i := by
          simp_rw [mul_sub, mul_one]
          rw [Finset.sum_sub_distrib, Finset.sum_const, hcard_lt, nsmul_eq_mul]
          ring
        have h2 : (∑ i : Fin n with i.1 < k, lam_k * w i) +
            (∑ i : Fin n with ¬ i.1 < k, lam_k * w i) =
            lam_k * ∑ i : Fin n, w i := by
          rw [Finset.sum_filter_add_sum_filter_not, ← Finset.mul_sum]
        linarith
      have hneg : lam_k * ((∑ i : Fin n, w i) - k) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hlam_k_nn (sub_nonpos.mpr hw_tot)
      linarith
  have hsplit_all : ∑ i : Fin n, proc.sampleEigenvalues s i =
      (∑ i : Fin n with i.1 < k, proc.sampleEigenvalues s i) +
        ∑ i : Fin n with k ≤ i.1, proc.sampleEigenvalues s i := by
    have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin n ↦ i.1 < k) (fun i ↦ proc.sampleEigenvalues s i)).symm
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ ¬ i.1 < k) =
        Finset.univ.filter fun i : Fin n ↦ k ≤ i.1 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    rwa [hfilt] at h1
  change ∑ i : Fin n with k ≤ i.1, proc.sampleEigenvalues s i ≤
    ∑ j : Fin n, ‖Q (proc.field (s j))‖ ^ 2
  rw [hsum_Q]
  simp_rw [hQ_Z_eq, mul_sub, mul_one]
  rw [Finset.sum_sub_distrib]
  linarith

/-- **Theorem 4 / Optimality C (Attainment)** (`arXiv:2311.03201v1`, `\label{Thm-Optm-C}`):
for any $k \le \dim H_n$, the subspace $W_k = \mathrm{span}\{Z_0, \dots, Z_{k-1}\} \le H_n \le H$
spanned by the first $k$ principal components has $\dim W_k = k$ and attains
$\sum_{j=0}^{n-1} E(Y(s_j) - \Pi[Y(s_j) \mid W_k])^2 = \sum_{i=k}^{n-1} \lambda_{n,i}$. -/
theorem optimality_C_attained {n k : ℕ} (s : Fin n → proc.domain)
    (hk : k ≤ Module.finrank ℝ (proc.sampleSubspace s)) :
    ∃ (W : Submodule ℝ proc.processHilbertSpace) (_ : FiniteDimensional ℝ W),
      W.map proc.processHilbertSpace.subtype ≤ proc.sampleSubspace s ∧
      Module.finrank ℝ W = k ∧
      ∑ j : Fin n,
        ‖proc.field (s j) -
          (W.map proc.processHilbertSpace.subtype).starProjection (proc.field (s j))‖ ^ 2 =
        ∑ i : Fin n with k ≤ i.1, proc.sampleEigenvalues s i := by
  classical
  have hrank_sn_le_n : Module.finrank ℝ (proc.sampleSubspace s) ≤ n := by
    have hle := finrank_span_le_card (R := ℝ) (Set.range fun i : Fin n ↦ proc.field (s i))
    have hcard : (Set.range fun i : Fin n ↦ proc.field (s i)).toFinset.card ≤ n := by
      rw [Set.toFinset_range]
      exact Finset.card_image_le.trans (by simp)
    exact hle.trans hcard
  have hk_n : k ≤ n := hk.trans hrank_sn_le_n
  let Z_H : Fin k → proc.processHilbertSpace := fun r ↦
    ⟨proc.principalComponent s ⟨r.1, lt_of_lt_of_le r.2 hk_n⟩,
      proc.sampleSubspace_le_processHilbertSpace s (proc.principalComponent_mem_sampleSubspace s _)⟩
  let W : Submodule ℝ proc.processHilbertSpace := Submodule.span ℝ (Set.range Z_H)
  have hfin_W : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hW_le_sn : W.map proc.processHilbertSpace.subtype ≤ proc.sampleSubspace s := by
    refine Submodule.map_le_iff_le_comap.mpr (Submodule.span_le.mpr ?_)
    rintro _ ⟨r, rfl⟩
    exact proc.principalComponent_mem_sampleSubspace s _
  have hZ_pos (r : Fin k) : 0 < proc.sampleEigenvalues s ⟨r.1, lt_of_lt_of_le r.2 hk_n⟩ := by
    by_contra hle
    push Not at hle
    have h0 : proc.sampleEigenvalues s ⟨r.1, lt_of_lt_of_le r.2 hk_n⟩ = 0 :=
      le_antisymm hle (proc.sampleEigenvalues_nonneg s _)
    have hZ_zero (i : Fin n) (hi : r.1 ≤ i.1) : proc.principalComponent s i = 0 := by
      rw [← norm_eq_zero]
      have heig : proc.sampleEigenvalues s i ≤
          proc.sampleEigenvalues s ⟨r.1, lt_of_lt_of_le r.2 hk_n⟩ :=
        proc.sampleEigenvalues_antitone s (Fin.le_def.mpr hi)
      have hnorm_eq := proc.norm_sq_principalComponent s i
      nlinarith [norm_nonneg (proc.principalComponent s i), proc.sampleEigenvalues_nonneg s i]
    let Z_head : Fin r.1 → Lp ℝ 2 P := fun a ↦
      proc.principalComponent s ⟨a.1, lt_of_lt_of_le a.2 (le_trans (Nat.le_of_lt r.2) hk_n)⟩
    have hsn_le : proc.sampleSubspace s ≤ Submodule.span ℝ (Set.range Z_head) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      dsimp only
      rw [proc.sample_eq_sum_principalComponent s j]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      by_cases hir : i.1 < r.1
      · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i.1, hir⟩, ?_⟩)
        rfl
      · push Not at hir
        rw [hZ_zero i hir, smul_zero]
        exact zero_mem _
    have hrank_le : Module.finrank ℝ (proc.sampleSubspace s) ≤ r.1 := by
      have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range Z_head)) :=
        FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
      have hle1 : Module.finrank ℝ (proc.sampleSubspace s) ≤
          Module.finrank ℝ (Submodule.span ℝ (Set.range Z_head)) :=
        Submodule.finrank_mono hsn_le
      have hle2 : Module.finrank ℝ (Submodule.span ℝ (Set.range Z_head)) ≤ r.1 := by
        have h := finrank_span_le_card (R := ℝ) (Set.range Z_head)
        rw [Set.toFinset_range] at h
        exact h.trans (Finset.card_image_le.trans (by simp))
      exact hle1.trans hle2
    have hr_lt : r.1 < Module.finrank ℝ (proc.sampleSubspace s) := lt_of_lt_of_le r.2 hk
    omega
  have hZ_H_orth : Pairwise fun r₁ r₂ : Fin k ↦ ⟪Z_H r₁, Z_H r₂⟫_ℝ = 0 := by
    intro r₁ r₂ hr
    change ⟪proc.principalComponent s ⟨r₁.1, _⟩, proc.principalComponent s ⟨r₂.1, _⟩⟫_ℝ = 0
    rw [proc.inner_principalComponent,
      ite_eq_right_iff.mpr (fun heq ↦ (hr (Fin.ext (Fin.mk.inj heq))).elim)]
  have hZ_H_ne : ∀ r : Fin k, Z_H r ≠ 0 := by
    intro r hr
    have ha_norm : ‖(Z_H r : Lp ℝ 2 P)‖ ^ 2 = 0 := by simp [hr]
    have hnorm_eq := proc.norm_sq_principalComponent s ⟨r.1, lt_of_lt_of_le r.2 hk_n⟩
    change ‖(Z_H r : Lp ℝ 2 P)‖ ^ 2 = _ at hnorm_eq
    linarith [hZ_pos r]
  have hli_W : LinearIndependent ℝ Z_H :=
    linearIndependent_of_ne_zero_of_inner_eq_zero hZ_H_ne hZ_H_orth
  have hdim_W : Module.finrank ℝ W = k := by
    rw [finrank_span_eq_card hli_W, Fintype.card_fin]
  refine ⟨W, hfin_W, hW_le_sn, hdim_W,
    le_antisymm ?_ (proc.optimality_C_lower_bound hk_n s W hdim_W)⟩
  set W_Lp : Submodule ℝ (Lp ℝ 2 P) := W.map proc.processHilbertSpace.subtype with hWLp_def
  have hfin_W_Lp : FiniteDimensional ℝ W_Lp := hWLp_def ▸ inferInstance
  have hcomp_W_Lp : CompleteSpace W_Lp := FiniteDimensional.completeSpace ℝ W_Lp
  let Q : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 P := ContinuousLinearMap.id ℝ (Lp ℝ 2 P) - W_Lp.starProjection
  let b := proc.sampleEigenvectorBasis s
  let Z : Fin n → Lp ℝ 2 P := fun i ↦ proc.principalComponent s i
  have hsum_Q : ∑ j : Fin n, ‖Q (proc.field (s j))‖ ^ 2 = ∑ i : Fin n, ‖Q (Z i)‖ ^ 2 := by
    have hexp (j : Fin n) : Q (proc.field (s j)) = ∑ i : Fin n, (b i).ofLp j • Q (Z i) := by
      rw [proc.sample_eq_sum_principalComponent s j, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul]
      rfl
    simp_rw [hexp, ← real_inner_self_eq_norm_sq, sum_inner, inner_sum, inner_smul_left,
      inner_smul_right, conj_trivial]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    have hterm (l : Fin n) :
        ∑ j : Fin n, (b i).ofLp j * ((b l).ofLp j * ⟪Q (Z i), Q (Z l)⟫_ℝ) =
          (if i = l then 1 else 0) * ⟪Q (Z i), Q (Z l)⟫_ℝ := by
      have hfactor :
          ∑ j : Fin n, (b i).ofLp j * ((b l).ofLp j * ⟪Q (Z i), Q (Z l)⟫_ℝ) =
            (∑ j : Fin n, (b i).ofLp j * (b l).ofLp j) * ⟪Q (Z i), Q (Z l)⟫_ℝ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hfactor]
      have horth_b : ∑ j : Fin n, (b i).ofLp j * (b l).ofLp j = if i = l then 1 else 0 := by
        have h1 : ⟪b i, b l⟫_ℝ = if i = l then 1 else 0 :=
          orthonormal_iff_ite.mp b.orthonormal i l
        rw [← h1, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [RCLike.inner_apply, conj_trivial, mul_comm]
      rw [horth_b]
    simp_rw [hterm]
    simp
  change ∑ j : Fin n, ‖Q (proc.field (s j))‖ ^ 2 ≤
    ∑ i : Fin n with k ≤ i.1, proc.sampleEigenvalues s i
  rw [hsum_Q]
  have hsplit : ∑ i : Fin n, ‖Q (Z i)‖ ^ 2 =
      (∑ i : Fin n with i.1 < k, ‖Q (Z i)‖ ^ 2) +
        ∑ i : Fin n with k ≤ i.1, ‖Q (Z i)‖ ^ 2 := by
    have h1 := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin n ↦ i.1 < k) (fun i ↦ ‖Q (Z i)‖ ^ 2)).symm
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ ¬ i.1 < k) =
        Finset.univ.filter fun i : Fin n ↦ k ≤ i.1 := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    rwa [hfilt] at h1
  have hlt_zero : ∑ i : Fin n with i.1 < k, ‖Q (Z i)‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hik : i.1 < k := (Finset.mem_filter.mp hi).2
    have hmem : Z i ∈ W_Lp := by
      rw [hWLp_def]
      exact ⟨Z_H ⟨i.1, hik⟩, Submodule.subset_span ⟨⟨i.1, hik⟩, rfl⟩, rfl⟩
    have hproj : W_Lp.starProjection (Z i) = Z i :=
      Submodule.starProjection_eq_self_iff.mpr hmem
    simp [Q, hproj]
  have hge_le : ∑ i : Fin n with k ≤ i.1, ‖Q (Z i)‖ ^ 2 ≤
      ∑ i : Fin n with k ≤ i.1, proc.sampleEigenvalues s i := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have horth : ⟪Q (Z i), W_Lp.starProjection (Z i)⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal
        (Submodule.sub_starProjection_mem_orthogonal (K := W_Lp) (Z i))
        (Submodule.le_orthogonal_orthogonal (K := W_Lp)
          (Submodule.starProjection_apply_mem W_Lp (Z i)))
    have hpyth : ‖Q (Z i)‖ ^ 2 + ‖W_Lp.starProjection (Z i)‖ ^ 2 = ‖Z i‖ ^ 2 := by
      have hadd := norm_add_sq_real (Q (Z i)) (W_Lp.starProjection (Z i))
      have hsum_v : Q (Z i) + W_Lp.starProjection (Z i) = Z i := sub_add_cancel _ _
      rw [hsum_v, horth] at hadd
      linarith
    have hZ_norm := proc.norm_sq_principalComponent s i
    change ‖Z i‖ ^ 2 = proc.sampleEigenvalues s i at hZ_norm
    nlinarith [sq_nonneg ‖W_Lp.starProjection (Z i)‖]
  linarith

/-- **Optimality C (Rank-$k$ Factor Lower Bound)** (`arXiv:2311.03201v1`, Section 4, lines 272–283):
for any matrix $A \in \mathbb{R}^{n \times k}$ and any $k$ random variables
$Z_0, \dots, Z_{k-1} \in L^2(\mathbb{P})$ with $k \le n$ and $k \le \dim H$,
$\sum_{j=0}^{n-1} E(Y(s_j) - \sum_{r=0}^{k-1} a_{jr} Z_r)^2 \ge \sum_{i=k}^{n-1} \lambda_{n,i}$. -/
theorem optimality_C_factor_lower_bound {n k : ℕ} (hk : k ≤ n)
    (hkH : ¬ FiniteDimensional ℝ proc.processHilbertSpace ∨
      k ≤ Module.finrank ℝ proc.processHilbertSpace)
    (s : Fin n → proc.domain) (a : Fin n → Fin k → ℝ) (Z : Fin k → Lp ℝ 2 P) :
    ∑ i : Fin n with k ≤ i.1, proc.sampleEigenvalues s i ≤
      ∑ j : Fin n, ‖proc.field (s j) - ∑ r : Fin k, a j r • Z r‖ ^ 2 := by
  classical
  let Z_H : Fin k → proc.processHilbertSpace := fun r ↦
    ⟨(proc.processHilbertSpace).starProjection (Z r), Submodule.starProjection_apply_mem _ _⟩
  let W₀ : Submodule ℝ proc.processHilbertSpace := Submodule.span ℝ (Set.range Z_H)
  have hfin_W₀ : FiniteDimensional ℝ W₀ := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  have hdim_W₀ : Module.finrank ℝ W₀ ≤ k := by
    have hle := finrank_span_le_card (R := ℝ) (Set.range Z_H)
    rw [Set.toFinset_range] at hle
    exact hle.trans (Finset.card_image_le.trans (by simp))
  obtain ⟨W, hfin_W, hW₀_le, hdim_W⟩ := exists_finrank_subspace_sup_sample W₀ hdim_W₀ hkH
  set W_Lp : Submodule ℝ (Lp ℝ 2 P) := W.map proc.processHilbertSpace.subtype with hWLp_def
  have hfin_W_Lp : FiniteDimensional ℝ W_Lp := hWLp_def ▸ inferInstance
  have hcomp_W_Lp : CompleteSpace W_Lp := FiniteDimensional.completeSpace ℝ W_Lp
  refine (proc.optimality_C_lower_bound hk s W hdim_W).trans ?_
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hsum_mem : ∑ r : Fin k, a j r • (Z_H r : Lp ℝ 2 P) ∈ W_Lp := by
    rw [hWLp_def]
    refine Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ (a j r) ?_
    exact ⟨Z_H r, hW₀_le (Submodule.subset_span ⟨r, rfl⟩), rfl⟩
  have hle1 : ‖proc.field (s j) - W_Lp.starProjection (proc.field (s j))‖ ≤
      ‖proc.field (s j) - ∑ r : Fin k, a j r • (Z_H r : Lp ℝ 2 P)‖ :=
    norm_sub_starProjection_le_sample W_Lp hsum_mem
  have hproj_H : (proc.processHilbertSpace).starProjection (proc.field (s j)) = proc.field (s j) :=
    Submodule.starProjection_eq_self_iff.mpr (proc.field_mem_processHilbertSpace (s j))
  have hproj_sum : (proc.processHilbertSpace).starProjection (∑ r : Fin k, a j r • Z r) =
      ∑ r : Fin k, a j r • (Z_H r : Lp ℝ 2 P) := by
    simp only [map_sum, map_smul, Z_H]
  have hcontr : ‖proc.field (s j) - ∑ r : Fin k, a j r • (Z_H r : Lp ℝ 2 P)‖ ≤
      ‖proc.field (s j) - ∑ r : Fin k, a j r • Z r‖ := by
    calc ‖proc.field (s j) - ∑ r : Fin k, a j r • (Z_H r : Lp ℝ 2 P)‖
        = ‖(proc.processHilbertSpace).starProjection
            (proc.field (s j) - ∑ r : Fin k, a j r • Z r)‖ := by
          rw [map_sub, hproj_H, hproj_sum]
      _ ≤ ‖proc.field (s j) - ∑ r : Fin k, a j r • Z r‖ :=
          Submodule.norm_starProjection_apply_le _ _
  exact sq_le_sq.mpr (by
    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
    exact hle1.trans hcontr)

end CenteredSpatialProcess

end Papers.arxiv_2311_03201
