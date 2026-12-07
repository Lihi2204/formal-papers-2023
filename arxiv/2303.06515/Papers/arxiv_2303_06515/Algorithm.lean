module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Bertsimas, Kimberly Villalobos
   Carballo, "Multistage Stochastic Optimization via Kernels", arXiv:2303.06515,
   https://arxiv.org/abs/2303.06515. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2303_06515.FunctionalSGD

/-!
# Proximal Subspace Projection, KOMP, and the SMOK Algorithm

Formalizes Section 4.2 (Eqs. (12)–(14), Algorithm 1) and Section 4.3 (Eqs. (15)–(16), Algorithm 2)
of Dimitris Bertsimas and Kimberly Villalobos Carballo, *"Multistage Stochastic Optimization via
Kernels"* (`arXiv:2303.06515v1`).

## Main declarations

* `Papers.arxiv_2303_06515.dictListSpan`, `Papers.arxiv_2303_06515.dictProj`,
  `Papers.arxiv_2303_06515.norm_dictProj_le`, `Papers.arxiv_2303_06515.norm_sub_dictProj_sq_le`,
  `Papers.arxiv_2303_06515.dictProj_matrix_solution`: dictionary subspace projection (Eq. (12)),
  least-squares optimality (Eq. (13)), and transposed Gram-inverse closed form (Eq. (14)).
* `Papers.arxiv_2303_06515.argminFin`, `Papers.arxiv_2303_06515.kompDict`,
  `Papers.arxiv_2303_06515.komp`, `Papers.arxiv_2303_06515.norm_sub_komp_le`,
  `Papers.arxiv_2303_06515.kompDict_stopping_gt`: Kernel Orthogonal Matching Pursuit
  (`Algorithm 1`, KOMP).
* `Papers.arxiv_2303_06515.SMOKIterate`, `Papers.arxiv_2303_06515.smokStep`,
  `Papers.arxiv_2303_06515.projectedGrad`, `Papers.arxiv_2303_06515.smokIterateSeq`,
  `Papers.arxiv_2303_06515.smokIterate`, `Papers.arxiv_2303_06515.smokDictSize`,
  `Papers.arxiv_2303_06515.smokEmpiricalMin`, `Papers.arxiv_2303_06515.smokPopMin`,
  `Papers.arxiv_2303_06515.smokAvgIterate`: Sparse Multistage Optimization via Kernels
  (`Algorithm 2`, SMOK).

## Source correspondence

* Section 4.2 (Eqs. (12)–(14), Algorithm 1, lines 309–354):
  `dictProj`, `norm_sub_dictProj_sq_le`, `dictProj_matrix_solution`, `kompDict`, `komp`,
  `norm_sub_komp_le`, `kompDict_stopping_gt`.
* Section 4.3 (Eqs. (15)–(16), Algorithm 2, lines 355–377):
  `projectedGrad`, `smokStep_u_eq_sub_projectedGrad`, `smokIterate`, `smokEmpiricalMin`,
  `smokPopMin`, `smokAvgIterate`.

## Formalization notes

* **Section 4.2, Eq. (14) (`arXiv:2303.06515v1`, line 327)**: since
  $\mathbf{A}_t \in \mathbb{R}^{r_t \times M}$ multiplies $\mathbf{K}_t(\mathbf{D}_t, \cdot)$ on
  the left, the closed-form solution is
  $\mathbf{A}_t^{n+1} = \tilde{\mathbf{A}}_t^{n+1} \mathbf{K}_t[\tilde{\mathbf{D}}_t^{n+1},
  \mathbf{D}_t^{n+1}] (\mathbf{K}_t[\mathbf{D}_t^{n+1}, \mathbf{D}_t^{n+1}])^{-1}$ (transposed
  relative to line 327).
* **Section 4.2, Algorithm 1 (KOMP, lines 339–349)**: evaluating the greedy pruning
  residual incrementally against the intermediate function rather than the pre-fitted target
  $\tilde{\mathbf{u}}$ allows cumulative error $\sqrt{k}\,\varepsilon > \varepsilon$; referencing
  $\tilde{\mathbf{u}}$ (`kompDict`) guarantees $\|\tilde{\mathbf{u}} - \mathbf{u}\|_{\mathcal{H}}
  \le \varepsilon$ unconditionally for Lemma 4.
-/

public section

noncomputable section

open MeasureTheory InnerProductSpace Filter Set
open scoped BigOperators Topology Matrix

namespace Papers.arxiv_2303_06515

section ProximalProjectionAndKOMP

variable {X : Type*} {T : ℕ} {W : Fin T → Type*}
variable (H : Fin T → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
  [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData X W t) ℝ] {r : Fin T → ℕ}

/-- Subspace of `ProductRKHS H r` spanned by a list-represented dictionary
`D : List (FullData X W)`. -/
def dictListSpan (D : List (FullData X W)) : Submodule ℝ (ProductRKHS H r) :=
  multistageSampleSubspace H D.get

theorem dictListSpan_def (D : List (FullData X W)) :
    dictListSpan (r := r) H D = multistageSampleSubspace H D.get := by
  rw [dictListSpan]

/-- Finite dimensionality of `dictListSpan H D`. -/
instance instFiniteDimensionalDictListSpan (D : List (FullData X W)) :
    FiniteDimensional ℝ (dictListSpan (r := r) H D) := by
  rw [dictListSpan_def]; infer_instance

/-- Orthogonal projection availability on `dictListSpan H D`. -/
instance instHasOrthogonalProjectionDictListSpan (D : List (FullData X W)) :
    (dictListSpan (r := r) H D).HasOrthogonalProjection := by
  have : CompleteSpace (dictListSpan (r := r) H D) := FiniteDimensional.completeSpace ℝ _
  infer_instance

/-- Orthogonal projection $\Pi_{\mathbf{D}}(\mathbf{u})$ onto the dictionary subspace
`dictListSpan H D` (Eq. (12)). -/
def dictProj (D : List (FullData X W)) : ProductRKHS H r →L[ℝ] ProductRKHS H r :=
  (dictListSpan (r := r) H D).starProjection

theorem dictProj_def (D : List (FullData X W)) :
    dictProj (r := r) H D = (dictListSpan (r := r) H D).starProjection := by
  rw [dictProj]

/-- Projection membership `dictProj H D u ∈ dictListSpan H D`. -/
theorem dictProj_mem (D : List (FullData X W)) (u : ProductRKHS H r) :
    dictProj H D u ∈ dictListSpan (r := r) H D := by
  rw [dictProj_def]
  exact Submodule.starProjection_apply_mem _ u

@[simp, grind =]
theorem dictProj_nil : dictProj (r := r) H ([] : List (FullData X W)) = 0 := by
  have hbot : dictListSpan (r := r) H ([] : List (FullData X W)) = ⊥ := by
    rw [dictListSpan_def, multistageSampleSubspace_def]
    have hempty : IsEmpty (Σ t : Fin T, Fin (r t) × Fin ([] : List (FullData X W)).length) :=
      ⟨fun p ↦ Fin.elim0 p.2.2⟩
    rw [Set.range_eq_empty, Submodule.span_empty]
  refine ContinuousLinearMap.ext fun u ↦ ?_
  have hmem : dictProj (r := r) H ([] : List (FullData X W)) u ∈
      (⊥ : Submodule ℝ (ProductRKHS H r)) := hbot ▸ dictProj_mem (r := r) H [] u
  simpa only [zero_apply] using (Submodule.mem_bot ℝ).mp hmem

/-- Non-expansiveness $\|\Pi_{\mathbf{D}}(\mathbf{u})\|_{\mathcal{H}} \le
\|\mathbf{u}\|_{\mathcal{H}}$ used in Lemma 2b (line 882). -/
theorem norm_dictProj_le (D : List (FullData X W)) (u : ProductRKHS H r) :
    ‖dictProj (r := r) H D u‖ ≤ ‖u‖ := by
  have hop := (dictListSpan (r := r) H D).starProjection_norm_le
  rw [dictProj_def]
  exact ((dictListSpan (r := r) H D).starProjection.le_opNorm u).trans
    (mul_le_of_le_one_left (norm_nonneg u) hop)

private lemma norm_sub_starProjection_sq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (U : Submodule ℝ E) [U.HasOrthogonalProjection] (u : E) {v : E}
    (hv : v ∈ U) : ‖u - U.starProjection u‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by
  have hmem : U.starProjection u - v ∈ U := Submodule.sub_mem U (U.starProjection_apply_mem u) hv
  have horth : ⟪u - U.starProjection u, U.starProjection u - v⟫_ℝ = 0 :=
    U.starProjection_inner_eq_zero u _ hmem
  have hsplit : u - v = (u - U.starProjection u) + (U.starProjection u - v) := by abel
  have hpyth : ‖u - v‖ ^ 2 = ‖u - U.starProjection u‖ ^ 2 + ‖U.starProjection u - v‖ ^ 2 := by
    rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero]
  linarith [sq_nonneg ‖U.starProjection u - v‖]

/-- **Least-squares characterization (Eq. (13))**: `dictProj H D u` minimizes
$\|\mathbf{u} - \hat{\mathbf{u}}\|_{\mathcal{H}}^2$ over all $\hat{\mathbf{u}} \in
\mathrm{dictListSpan}\;H\;D$. -/
theorem norm_sub_dictProj_sq_le (D : List (FullData X W)) (u : ProductRKHS H r)
    {v : ProductRKHS H r} (hv : v ∈ dictListSpan (r := r) H D) :
    ‖u - dictProj H D u‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by
  rw [dictProj_def]
  exact norm_sub_starProjection_sq_le _ u hv

private lemma multistageKernelExpansion_coord' {M : ℕ} (D : Fin M → FullData X W)
    (A : (t : Fin T) → Matrix (Fin (r t)) (Fin M) ℝ) (t : Fin T) (i : Fin (r t)) :
    (multistageKernelExpansion H D A) t i =
      singleKernelExpansion (H := H t) (fun m ↦ prefixDataProj t (D m)) (A t i) := by
  rw [multistageKernelExpansion_def]

/-- Normal-equation characterization of Eq. (13): a matrix representation `A` on dictionary
`D_out` equals `multistageSampleProj H D_out (multistageKernelExpansion H D_in A_in)` whenever it
satisfies the stagewise Gram normal equations
$\mathbf{K}_t[\mathbf{D}_{\mathrm{out}}, \mathbf{D}_{\mathrm{out}}] (\mathbf{A}_t)^\top =
\mathbf{K}_t[\mathbf{D}_{\mathrm{out}}, \mathbf{D}_{\mathrm{in}}] (\tilde{\mathbf{A}}_t)^\top$. -/
theorem multistageKernelExpansion_eq_sampleProj_of_normal_eq {M M_tilde : ℕ}
    (D_out : Fin M → FullData X W) (D_in : Fin M_tilde → FullData X W)
    (A_in : (t : Fin T) → Matrix (Fin (r t)) (Fin M_tilde) ℝ)
    (A : (t : Fin T) → Matrix (Fin (r t)) (Fin M) ℝ)
    (hnorm : ∀ t : Fin T,
      kernelMatrix (stageKernel H t) (fun m ↦ prefixDataProj t (D_out m))
          (fun m ↦ prefixDataProj t (D_out m)) * (A t)ᵀ =
        kernelMatrix (stageKernel H t) (fun m ↦ prefixDataProj t (D_out m))
          (fun m ↦ prefixDataProj t (D_in m)) * (A_in t)ᵀ) :
    multistageKernelExpansion H D_out A =
      multistageSampleProj H D_out (multistageKernelExpansion H D_in A_in) := by
  let u_in := multistageKernelExpansion H D_in A_in
  let u_out := multistageKernelExpansion H D_out A
  refine PiLp.ext fun t ↦ PiLp.ext fun i ↦ ?_
  rw [multistageSampleProj_def]
  change u_out t i =
    RKHS.sampleProj (H t) (fun m ↦ prefixDataProj t (D_out m)) (u_in t i)
  rw [RKHS.sampleProj_def]
  have hmem_ti : u_out t i ∈
      RKHS.sampleSubspace (H t) (fun m ↦ prefixDataProj t (D_out m)) := by
    rw [mem_sampleSubspace_iff_exists_singleKernelExpansion]
    exact ⟨A t i, multistageKernelExpansion_coord' H D_out A t i⟩
  have horth : u_in t i - u_out t i ∈
      (RKHS.sampleSubspace (H t) (fun m ↦ prefixDataProj t (D_out m)))ᗮ := by
    rw [RKHS.sampleSubspace_def]
    refine (Submodule.mem_orthogonal _ _).mpr fun z hz ↦ ?_
    induction hz using Submodule.span_induction with
    | mem x hx =>
        rcases hx with ⟨m, rfl⟩
        dsimp only
        rw [← RKHS.scalarKer_def, inner_sub_right, RKHS.inner_scalarKer_left,
          RKHS.inner_scalarKer_left]
        have hv1 := evalStage_multistageKernelExpansion H D_in A_in t (prefixDataProj t (D_out m)) i
        have hv2 := evalStage_multistageKernelExpansion H D_out A t (prefixDataProj t (D_out m)) i
        rw [evalStage_apply] at hv1 hv2
        have hmat := congr_fun (congr_fun (hnorm t) m) i
        simp only [Matrix.mul_apply, Matrix.transpose_apply, kernelMatrix_apply] at hmat
        have hsum1 : u_in t i (prefixDataProj t (D_out m)) =
            ∑ k : Fin M_tilde,
              stageKernel H t (prefixDataProj t (D_out m)) (prefixDataProj t (D_in k)) *
                A_in t i k := by
          rw [hv1]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [stageKernel_symm, mul_comm]
        have hsum2 : u_out t i (prefixDataProj t (D_out m)) =
            ∑ k : Fin M,
              stageKernel H t (prefixDataProj t (D_out m)) (prefixDataProj t (D_out k)) *
                A t i k := by
          rw [hv2]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [stageKernel_symm, mul_comm]
        linarith
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]
  have hproj_eq : (RKHS.sampleSubspace (H t) (fun m ↦ prefixDataProj t (D_out m))).starProjection
      (u_in t i) = u_out t i := by
    have hdecomp : u_in t i = u_out t i + (u_in t i - u_out t i) := by abel
    rw [hdecomp, map_add, Submodule.starProjection_eq_self_iff.mpr hmem_ti,
      (Submodule.starProjection_apply_eq_zero_iff _).mpr horth, add_zero]
  exact hproj_eq.symm

/-- **Corrected closed-form least-squares solution (Eq. (14))**: when each stage Gram
matrix $K_t = \mathbf{K}_t[\mathbf{D}_{\mathrm{out}}, \mathbf{D}_{\mathrm{out}}]$ is nonsingular
(`IsUnit K_t.det`), the transposed parameter matrix
$\mathbf{A}_t = \tilde{\mathbf{A}}_t \mathbf{K}_t[\mathbf{D}_{\mathrm{in}},
\mathbf{D}_{\mathrm{out}}] K_t^{-1}$ (equivalently
$(\mathbf{A}_t)^\top = K_t^{-1} \mathbf{K}_t[\mathbf{D}_{\mathrm{out}},
\mathbf{D}_{\mathrm{in}}] (\tilde{\mathbf{A}}_t)^\top$) realizes the exact orthogonal projection
onto `multistageSampleSubspace H D_out`. -/
theorem dictProj_matrix_solution {M M_tilde : ℕ}
    (D_out : Fin M → FullData X W) (D_in : Fin M_tilde → FullData X W)
    (A_in : (t : Fin T) → Matrix (Fin (r t)) (Fin M_tilde) ℝ)
    (hdet : ∀ t : Fin T, IsUnit (kernelMatrix (stageKernel H t)
      (fun m ↦ prefixDataProj t (D_out m)) (fun m ↦ prefixDataProj t (D_out m))).det) :
    let A : (t : Fin T) → Matrix (Fin (r t)) (Fin M) ℝ := fun t ↦
      ((kernelMatrix (stageKernel H t) (fun m ↦ prefixDataProj t (D_out m))
          (fun m ↦ prefixDataProj t (D_out m)))⁻¹ *
        kernelMatrix (stageKernel H t) (fun m ↦ prefixDataProj t (D_out m))
          (fun m ↦ prefixDataProj t (D_in m)) * (A_in t)ᵀ)ᵀ
    IsMinOn (fun u ↦ ‖multistageKernelExpansion H D_in A_in - u‖ ^ 2)
      (multistageSampleSubspace (r := r) H D_out : Set (ProductRKHS H r))
      (multistageKernelExpansion H D_out A) ∧
    multistageKernelExpansion H D_out A =
      multistageSampleProj H D_out (multistageKernelExpansion H D_in A_in) := by
  intro A
  have heq : multistageKernelExpansion H D_out A =
      multistageSampleProj H D_out (multistageKernelExpansion H D_in A_in) := by
    refine multistageKernelExpansion_eq_sampleProj_of_normal_eq H D_out D_in A_in A fun t ↦ ?_
    dsimp [A]
    rw [Matrix.transpose_transpose, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv_cancel_left _ _ (hdet t)]
  refine ⟨fun v hv ↦ ?_, heq⟩
  change ‖multistageKernelExpansion H D_in A_in - multistageKernelExpansion H D_out A‖ ^ 2 ≤
    ‖multistageKernelExpansion H D_in A_in - v‖ ^ 2
  rw [heq, productRKHS_norm_sq, productRKHS_norm_sq]
  obtain ⟨B, rfl⟩ := (mem_multistageSampleSubspace_iff H D_out).mp hv
  refine Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
  rw [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_sub, Pi.sub_apply,
    WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_sub, Pi.sub_apply, multistageSampleProj_def]
  change ‖(multistageKernelExpansion H D_in A_in) t i -
      RKHS.sampleProj (H t) (fun m ↦ prefixDataProj t (D_out m))
        ((multistageKernelExpansion H D_in A_in) t i)‖ ^ 2 ≤
    ‖(multistageKernelExpansion H D_in A_in) t i -
      (multistageKernelExpansion H D_out B) t i‖ ^ 2
  rw [RKHS.sampleProj_def]
  have hBmem : (multistageKernelExpansion H D_out B) t i ∈
      RKHS.sampleSubspace (H t) (fun m ↦ prefixDataProj t (D_out m)) :=
    (mem_sampleSubspace_iff_exists_singleKernelExpansion _).mpr
      ⟨B t i, multistageKernelExpansion_coord' H D_out B t i⟩
  exact norm_sub_starProjection_sq_le _ _ hBmem

/-- Deterministic tie-breaking `argmin` on `Fin (k + 1)` selecting the smallest index attaining the
minimum of `γ : Fin (k + 1) → ℝ`. -/
def argminFin : ∀ {k : ℕ}, (Fin (k + 1) → ℝ) → Fin (k + 1)
  | 0, _ => 0
  | _ + 1, γ =>
      let jRest := argminFin (fun i ↦ γ i.succ)
      if γ 0 ≤ γ jRest.succ then 0 else jRest.succ

/-- Minimality `γ (argminFin γ) ≤ γ i` for every index `i : Fin (k + 1)`. -/
theorem argminFin_le {k : ℕ} (γ : Fin (k + 1) → ℝ) (i : Fin (k + 1)) :
    γ (argminFin γ) ≤ γ i := by
  induction k with
  | zero =>
      rw [Fin.eq_zero i, Fin.eq_zero (argminFin γ)]
  | succ k ih =>
      dsimp [argminFin]
      split_ifs with h0
      · refine Fin.cases le_rfl (fun j ↦ h0.trans (ih (fun m ↦ γ m.succ) j)) i
      · push Not at h0
        refine Fin.cases h0.le (fun j ↦ ih (fun m ↦ γ m.succ) j) i

/-- Step unfolding equation for `argminFin` on `Fin (k + 2)`. -/
theorem argminFin_succ {k : ℕ} (γ : Fin (k + 2) → ℝ) :
    argminFin γ =
      let jRest := argminFin (fun i ↦ γ i.succ)
      if γ 0 ≤ γ jRest.succ then 0 else jRest.succ := by
  rw [argminFin]

/-- Destructive Kernel Orthogonal Matching Pursuit dictionary pruning (`Algorithm 1`) using the
cumulative `u_tilde`-referenced approximation residual
`‖u_tilde - dictProj H (D.eraseIdx j) u_tilde‖ ≤ ε` so that Lemma 4's invariant
`‖u_tilde - u‖ ≤ ε` holds unconditionally. -/
def kompDict (u_tilde : ProductRKHS H r) (ε : ℝ) : List (FullData X W) → List (FullData X W)
  | [] => []
  | d :: ds =>
      let D := d :: ds
      let γ : Fin (ds.length + 1) → ℝ := fun j ↦
        ‖u_tilde - dictProj H (D.eraseIdx j.1) u_tilde‖
      let jStar := argminFin γ
      if γ jStar ≤ ε then kompDict u_tilde ε (D.eraseIdx jStar.1) else D
termination_by D => D.length
decreasing_by
  have hlt := (argminFin
    (fun j : Fin (ds.length + 1) ↦ ‖u_tilde - dictProj H ((d :: ds).eraseIdx j.1) u_tilde‖)).2
  simp only [List.length_eraseIdx, List.length_cons]
  split_ifs; omega

@[simp, grind =]
theorem kompDict_nil (u_tilde : ProductRKHS H r) (ε : ℝ) :
    kompDict (r := r) H u_tilde ε ([] : List (FullData X W)) = [] := by
  rw [kompDict]

theorem kompDict_cons (u_tilde : ProductRKHS H r) (ε : ℝ) (d : FullData X W)
    (ds : List (FullData X W)) :
    kompDict (r := r) H u_tilde ε (d :: ds) =
      let D := d :: ds
      let γ : Fin (ds.length + 1) → ℝ := fun j ↦
        ‖u_tilde - dictProj H (D.eraseIdx j.1) u_tilde‖
      let jStar := argminFin γ
      if γ jStar ≤ ε then kompDict H u_tilde ε (D.eraseIdx jStar.1) else D := by
  rw [kompDict]

/-- Output function $\mathbf{u} = \Pi_{\mathbf{D}_{\mathrm{KOMP}}}(\tilde{\mathbf{u}})$ of
`Algorithm 1`. -/
def komp (u_tilde : ProductRKHS H r) (ε : ℝ) (D : List (FullData X W)) : ProductRKHS H r :=
  dictProj H (kompDict H u_tilde ε D) u_tilde

theorem komp_def (u_tilde : ProductRKHS H r) (ε : ℝ) (D : List (FullData X W)) :
    komp H u_tilde ε D = dictProj H (kompDict H u_tilde ε D) u_tilde := by
  rw [komp]

/-- Every dictionary returned by `kompDict` is a sublist of its input dictionary `D`. -/
theorem kompDict_sublist (u_tilde : ProductRKHS H r) (ε : ℝ) :
    ∀ D : List (FullData X W), (kompDict H u_tilde ε D).Sublist D
  | [] => by simp
  | d :: ds => by
      rw [kompDict_cons]
      dsimp only
      split_ifs with h
      · exact (kompDict_sublist u_tilde ε ((d :: ds).eraseIdx _)).trans
          (List.eraseIdx_sublist (d :: ds) _)
      · exact List.Sublist.refl _
termination_by D => D.length
decreasing_by
  have hlt := (argminFin
    (fun j : Fin (ds.length + 1) ↦ ‖u_tilde - dictProj H ((d :: ds).eraseIdx j.1) u_tilde‖)).2
  simp only [List.length_eraseIdx, List.length_cons]
  split_ifs; omega

/-- Length monotonicity `(kompDict H u_tilde ε D).length ≤ D.length`. -/
theorem length_kompDict_le (u_tilde : ProductRKHS H r) (ε : ℝ) (D : List (FullData X W)) :
    (kompDict H u_tilde ε D).length ≤ D.length :=
  (kompDict_sublist H u_tilde ε D).length_le

/-- **KOMP approximation guarantee (`Algorithm 1` & Lemma 4)**: whenever
`‖u_tilde - dictProj H D u_tilde‖ ≤ ε` holds initially (in particular whenever
`u_tilde ∈ dictListSpan H D` and `0 ≤ ε`), `komp` satisfies `‖u_tilde - komp H u_tilde ε D‖ ≤ ε`.
-/
theorem norm_sub_komp_le_of_init (u_tilde : ProductRKHS H r) {ε : ℝ} :
    ∀ (D : List (FullData X W)), ‖u_tilde - dictProj H D u_tilde‖ ≤ ε →
      ‖u_tilde - komp H u_tilde ε D‖ ≤ ε
  | [], hinit => by simpa [komp_def] using hinit
  | d :: ds, hinit => by
      rw [komp_def, kompDict_cons]
      dsimp only
      split_ifs with h
      · rw [← komp_def]
        exact norm_sub_komp_le_of_init u_tilde ((d :: ds).eraseIdx _) h
      · exact hinit
termination_by D => D.length
decreasing_by
  have hlt := (argminFin
    (fun j : Fin (ds.length + 1) ↦ ‖u_tilde - dictProj H ((d :: ds).eraseIdx j.1) u_tilde‖)).2
  simp only [List.length_eraseIdx, List.length_cons]
  split_ifs; omega

/-- When `u_tilde ∈ dictListSpan H D` and `0 ≤ ε`, `‖u_tilde - komp H u_tilde ε D‖ ≤ ε`. -/
theorem norm_sub_komp_le {u_tilde : ProductRKHS H r} {ε : ℝ} (hε : 0 ≤ ε)
    {D : List (FullData X W)} (hu : u_tilde ∈ dictListSpan (r := r) H D) :
    ‖u_tilde - komp H u_tilde ε D‖ ≤ ε := by
  refine norm_sub_komp_le_of_init H u_tilde D ?_
  rw [dictProj_def, Submodule.starProjection_eq_self_iff.mpr hu, sub_self, norm_zero]
  exact hε

/-- **KOMP stopping-criterion separation**: upon termination of `kompDict`, removing *any* single
remaining element at index `j < (kompDict H u_tilde ε D).length` strictly exceeds the tolerance
$\varepsilon$: `ε < ‖u_tilde - dictProj H (D_out.eraseIdx j) u_tilde‖`. -/
theorem kompDict_stopping_gt (u_tilde : ProductRKHS H r) (ε : ℝ) :
    ∀ (D : List (FullData X W)) {j : ℕ}, j < (kompDict H u_tilde ε D).length →
      ε < ‖u_tilde - dictProj H ((kompDict H u_tilde ε D).eraseIdx j) u_tilde‖
  | [], _, hj => by simp at hj
  | d :: ds, j, hj => by
      rw [kompDict_cons] at hj ⊢
      dsimp only at hj ⊢
      split_ifs at hj ⊢ with h
      · exact kompDict_stopping_gt u_tilde ε ((d :: ds).eraseIdx _) hj
      · push Not at h
        have hj' : j < ds.length + 1 := hj
        exact h.trans_le (argminFin_le
          (fun k : Fin (ds.length + 1) ↦ ‖u_tilde - dictProj H ((d :: ds).eraseIdx k.1) u_tilde‖)
          ⟨j, hj'⟩)
termination_by D => D.length
decreasing_by
  have hlt := (argminFin
    (fun j : Fin (ds.length + 1) ↦ ‖u_tilde - dictProj H ((d :: ds).eraseIdx j.1) u_tilde‖)).2
  simp only [List.length_eraseIdx, List.length_cons]
  split_ifs; omega

/-- Non-expansiveness `‖komp H u_tilde ε D‖ ≤ ‖u_tilde‖`. -/
theorem norm_komp_le (u_tilde : ProductRKHS H r) (ε : ℝ) (D : List (FullData X W)) :
    ‖komp H u_tilde ε D‖ ≤ ‖u_tilde‖ := by
  rw [komp_def]
  exact norm_dictProj_le H _ u_tilde

/-- Membership `komp H u_tilde ε D ∈ dictListSpan H (kompDict H u_tilde ε D)`. -/
theorem komp_mem_dictListSpan (u_tilde : ProductRKHS H r) (ε : ℝ) (D : List (FullData X W)) :
    komp H u_tilde ε D ∈ dictListSpan (r := r) H (kompDict H u_tilde ε D) := by
  rw [komp_def]
  exact dictProj_mem H _ u_tilde

end ProximalProjectionAndKOMP

section SMOKAlgorithm

variable {X : Type*} {T : ℕ} {W : Fin T → Type*}
variable (H : Fin T → Type*) [∀ t, NormedAddCommGroup (H t)] [∀ t, InnerProductSpace ℝ (H t)]
  [∀ t, CompleteSpace (H t)] [∀ t, RKHS ℝ (H t) (PrefixData X W t) ℝ] {r : Fin T → ℕ}

/-- Dictionary-and-decision iterate $(\mathbf{D}^n, \mathbf{u}^n)$ of `Algorithm 2` at iteration
$n$. -/
@[ext]
structure SMOKIterate (X : Type*) {T : ℕ} (W : Fin T → Type*) (H : Fin T → Type*)
    [∀ t, NormedAddCommGroup (H t)] (r : Fin T → ℕ) where
  /-- Active dictionary $\mathbf{D}^n \subseteq \mathcal{Z}$ of retained observations. -/
  dict : List (FullData X W)
  /-- Active multistage decision rule $\mathbf{u}^n \in \mathcal{H}$. -/
  u : ProductRKHS H r

/-- Span-membership invariant `u^n ∈ dictListSpan H D^n` preserved across all SMOK iterations. -/
def SMOKIterate.MemSpan (it : SMOKIterate X W H r) : Prop :=
  it.u ∈ dictListSpan (r := r) H it.dict

@[simp, grind =]
theorem SMOKIterate.memSpan_iff (it : SMOKIterate X W H r) :
    it.MemSpan H ↔ it.u ∈ dictListSpan (r := r) H it.dict := Iff.rfl

/-- Appending `z` to `D` contains both `dictListSpan H D` and `lossFuncGrad H L z u`, so the
unprojected FSGD iterate `fsgdStep H L lam η u z` lies in `dictListSpan H (D ++ [z])`. -/
theorem fsgdStep_mem_dictListSpan_append (L : DecisionVec T r → FullData X W → ℝ)
    (lam η : ℝ) {D : List (FullData X W)} {u : ProductRKHS H r}
    (hu : u ∈ dictListSpan (r := r) H D) (z : FullData X W) :
    fsgdStep H L lam η u z ∈ dictListSpan (r := r) H (D ++ [z]) := by
  rw [fsgdStep_def]
  have hsub_mono : dictListSpan (r := r) H D ≤ dictListSpan (r := r) H (D ++ [z]) := by
    rw [dictListSpan_def, dictListSpan_def, multistageSampleSubspace_def,
      multistageSampleSubspace_def]
    refine Submodule.span_mono ?_
    rintro _ ⟨⟨t, i, m⟩, rfl⟩
    refine ⟨⟨t, i, ⟨m.1, m.2.trans_le (by simp)⟩⟩, ?_⟩
    simp [List.get_eq_getElem, List.getElem_append_left m.2]
  have hgrad_mem : lossFuncGrad H L z u ∈ dictListSpan (r := r) H (D ++ [z]) := by
    rw [lossFuncGrad_def, fullGradAtom_def]
    refine Submodule.sum_mem _ fun t _ ↦ ?_
    rw [stageGradAtom_def]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    rw [dictListSpan_def, multistageSampleSubspace_def]
    refine Submodule.subset_span ⟨⟨t, i, ⟨D.length, by simp⟩⟩, ?_⟩
    simp [List.get_eq_getElem]
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (hsub_mono hu))
    (Submodule.smul_mem _ _ hgrad_mem)

/-- One iteration of SMOK (`Algorithm 2`): take an FSGD step on sample `z`, append
`z` to `it.dict`, and prune via `kompDict`/`komp` with tolerance `ε`. -/
def smokStep (L : DecisionVec T r → FullData X W → ℝ) (lam η ε : ℝ)
    (it : SMOKIterate X W H r) (z : FullData X W) : SMOKIterate X W H r :=
  let u_tilde := fsgdStep H L lam η it.u z
  let D_next := kompDict H u_tilde ε (it.dict ++ [z])
  ⟨D_next, dictProj H D_next u_tilde⟩

theorem smokStep_dict_eq_kompDict (L : DecisionVec T r → FullData X W → ℝ) (lam η ε : ℝ)
    (it : SMOKIterate X W H r) (z : FullData X W) :
    (smokStep H L lam η ε it z).dict =
      kompDict H (fsgdStep H L lam η it.u z) ε (it.dict ++ [z]) := by
  unfold smokStep
  exact Eq.refl (kompDict H (fsgdStep H L lam η it.u z) ε (it.dict ++ [z]))

theorem smokStep_u_eq_komp (L : DecisionVec T r → FullData X W → ℝ) (lam η ε : ℝ)
    (it : SMOKIterate X W H r) (z : FullData X W) :
    (smokStep H L lam η ε it z).u = komp H (fsgdStep H L lam η it.u z) ε (it.dict ++ [z]) := by
  unfold smokStep
  exact (komp_def H (fsgdStep H L lam η it.u z) ε (it.dict ++ [z])).symm

theorem smokStep_memSpan (L : DecisionVec T r → FullData X W → ℝ) (lam η ε : ℝ)
    (it : SMOKIterate X W H r) (z : FullData X W) :
    (smokStep H L lam η ε it z).MemSpan H :=
  dictProj_mem H _ _

/-- Projected stochastic gradient (Eq. (15)):
$\tilde{\nabla}_{\mathbf{u}} E^\lambda_n(\mathbf{u}^n) =
\frac{\mathbf{u}^n - \Pi_{\mathbf{D}^{n+1}}[\mathbf{u}^n - \eta_n \nabla_{\mathbf{u}}
E^\lambda_n(\mathbf{u}^n)]}{\eta_n}$. -/
def projectedGrad (L : DecisionVec T r → FullData X W → ℝ) (lam η ε : ℝ)
    (it : SMOKIterate X W H r) (z : FullData X W) : ProductRKHS H r :=
  (1 / η) • (it.u - (smokStep H L lam η ε it z).u)

theorem projectedGrad_def (L : DecisionVec T r → FullData X W → ℝ) (lam η ε : ℝ)
    (it : SMOKIterate X W H r) (z : FullData X W) :
    projectedGrad H L lam η ε it z = (1 / η) • (it.u - (smokStep H L lam η ε it z).u) := by
  unfold projectedGrad
  exact Eq.refl ((1 / η) • (it.u - (smokStep H L lam η ε it z).u))

/-- **SMOK update identity (Eq. (16))**: whenever $\eta \ne 0$,
$\mathbf{u}^{n+1} = \mathbf{u}^n - \eta \tilde{\nabla}_{\mathbf{u}} E^\lambda_n(\mathbf{u}^n)$. -/
theorem smokStep_u_eq_sub_projectedGrad (L : DecisionVec T r → FullData X W → ℝ) (lam : ℝ)
    {η : ℝ} (hη : η ≠ 0) (ε : ℝ) (it : SMOKIterate X W H r) (z : FullData X W) :
    (smokStep H L lam η ε it z).u = it.u - η • projectedGrad H L lam η ε it z := by
  rw [projectedGrad_def, smul_smul, mul_one_div_cancel hη, one_smul, sub_sub_cancel]

/-- Trajectory of SMOK iterates $(\mathbf{D}^k, \mathbf{u}^k)$ for $k \in \mathrm{Fin}\;(N + 1)$
given sample sequence `S : Fin N → FullData X W`, step sizes `η : Fin N → ℝ`, and error tolerances
`ε : Fin N → ℝ` (`Algorithm 2`). -/
def smokIterateSeq {N : ℕ} (L : DecisionVec T r → FullData X W → ℝ) (lam : ℝ)
    (η ε : Fin N → ℝ) (it₀ : SMOKIterate X W H r) (S : Fin N → FullData X W)
    (k : Fin (N + 1)) : SMOKIterate X W H r :=
  Nat.rec (motive := fun m ↦ m ≤ N → SMOKIterate X W H r)
    (fun _ ↦ it₀)
    (fun m rec hm ↦
      have hmlt : m < N := Nat.lt_of_succ_le hm
      smokStep H L lam (η ⟨m, hmlt⟩) (ε ⟨m, hmlt⟩) (rec hmlt.le) (S ⟨m, hmlt⟩))
    k.1 (Nat.le_of_lt_succ k.2)

@[simp, grind =]
theorem smokIterateSeq_zero {N : ℕ} (L : DecisionVec T r → FullData X W → ℝ) (lam : ℝ)
    (η ε : Fin N → ℝ) (it₀ : SMOKIterate X W H r) (S : Fin N → FullData X W) :
    smokIterateSeq H L lam η ε it₀ S 0 = it₀ := by
  rw [smokIterateSeq]; rfl

@[simp, grind =]
theorem smokIterateSeq_succ {N : ℕ} (L : DecisionVec T r → FullData X W → ℝ) (lam : ℝ)
    (η ε : Fin N → ℝ) (it₀ : SMOKIterate X W H r) (S : Fin N → FullData X W) (n : Fin N) :
    smokIterateSeq H L lam η ε it₀ S n.succ =
      smokStep H L lam (η n) (ε n) (smokIterateSeq H L lam η ε it₀ S n.castSucc) (S n) := by
  rw [smokIterateSeq, smokIterateSeq]; rfl

/-- Decision rule trajectory $\mathbf{u}^k \in \mathcal{H}$ for $k \in \mathrm{Fin}\;(N + 1)$. -/
def smokIterate {N : ℕ} (L : DecisionVec T r → FullData X W → ℝ) (lam : ℝ)
    (η ε : Fin N → ℝ) (it₀ : SMOKIterate X W H r) (S : Fin N → FullData X W)
    (k : Fin (N + 1)) : ProductRKHS H r :=
  (smokIterateSeq H L lam η ε it₀ S k).u

theorem smokIterate_def {N : ℕ} (L : DecisionVec T r → FullData X W → ℝ) (lam : ℝ)
    (η ε : Fin N → ℝ) (it₀ : SMOKIterate X W H r) (S : Fin N → FullData X W)
    (k : Fin (N + 1)) :
    smokIterate H L lam η ε it₀ S k = (smokIterateSeq H L lam η ε it₀ S k).u := by
  rw [smokIterate]

@[simp, grind =]
theorem smokIterate_zero {N : ℕ} (L : DecisionVec T r → FullData X W → ℝ) (lam : ℝ)
    (η ε : Fin N → ℝ) (it₀ : SMOKIterate X W H r) (S : Fin N → FullData X W) :
    smokIterate H L lam η ε it₀ S 0 = it₀.u := by
  rw [smokIterate_def, smokIterateSeq_zero]

@[simp, grind =]
theorem smokIterate_succ {N : ℕ} (L : DecisionVec T r → FullData X W → ℝ) (lam : ℝ)
    (η ε : Fin N → ℝ) (it₀ : SMOKIterate X W H r) (S : Fin N → FullData X W) (n : Fin N) :
    smokIterate H L lam η ε it₀ S n.succ =
      (smokStep H L lam (η n) (ε n) (smokIterateSeq H L lam η ε it₀ S n.castSucc) (S n)).u := by
  rw [smokIterate_def, smokIterateSeq_succ]

/-- Invariant preservation: every iterate along `smokIterateSeq` satisfies `MemSpan` whenever `it₀`
does. -/
theorem smokIterateSeq_memSpan {N : ℕ} (L : DecisionVec T r → FullData X W → ℝ) (lam : ℝ)
    (η ε : Fin N → ℝ) {it₀ : SMOKIterate X W H r} (hit₀ : it₀.MemSpan H)
    (S : Fin N → FullData X W) (k : Fin (N + 1)) :
    (smokIterateSeq H L lam η ε it₀ S k).MemSpan H := by
  rcases k with ⟨m, hm⟩
  induction m with
  | zero => exact hit₀
  | succ m _ =>
      have hm' : m < N := Nat.lt_of_succ_lt_succ hm
      change (smokIterateSeq H L lam η ε it₀ S (⟨m, hm'⟩ : Fin N).succ).MemSpan H
      rw [smokIterateSeq_succ]
      exact smokStep_memSpan H L lam _ _ _ _

/-- Dictionary size $M_k = |\mathbf{D}^k|$ at step $k \in \mathrm{Fin}\;(N + 1)$ (`Section 6`). -/
def smokDictSize {N : ℕ} (L : DecisionVec T r → FullData X W → ℝ) (lam : ℝ)
    (η ε : Fin N → ℝ) (it₀ : SMOKIterate X W H r) (S : Fin N → FullData X W)
    (k : Fin (N + 1)) : ℕ :=
  (smokIterateSeq H L lam η ε it₀ S k).dict.length

theorem smokDictSize_def {N : ℕ} (L : DecisionVec T r → FullData X W → ℝ) (lam : ℝ)
    (η ε : Fin N → ℝ) (it₀ : SMOKIterate X W H r) (S : Fin N → FullData X W)
    (k : Fin (N + 1)) :
    smokDictSize H L lam η ε it₀ S k = (smokIterateSeq H L lam η ε it₀ S k).dict.length := by
  rw [smokDictSize]

/-- Zero-initialized SMOK starting iterate $(\emptyset, 0)$ (`Section 4.3`, line 356). -/
def smokZeroInit : SMOKIterate X W H r :=
  ⟨[], 0⟩

omit [∀ t, InnerProductSpace ℝ (H t)] [∀ t, CompleteSpace (H t)]
  [∀ t, RKHS ℝ (H t) (PrefixData X W t) ℝ] in
@[simp, grind =]
theorem smokZeroInit_dict : (smokZeroInit (X := X) (W := W) H (r := r)).dict = [] := by
  rw [smokZeroInit]

omit [∀ t, InnerProductSpace ℝ (H t)] [∀ t, CompleteSpace (H t)]
  [∀ t, RKHS ℝ (H t) (PrefixData X W t) ℝ] in
@[simp, grind =]
theorem smokZeroInit_u : (smokZeroInit (X := X) (W := W) H (r := r)).u = 0 := by
  rw [smokZeroInit]

theorem smokZeroInit_memSpan : (smokZeroInit (X := X) (W := W) H (r := r)).MemSpan H := by
  rw [SMOKIterate.memSpan_iff, smokZeroInit_u]
  exact Submodule.zero_mem _

/-- Empirical-argmin output $\mathbf{u}^*_{\mathcal{S}} =
\mathrm{argmin}_{u \in \{\mathbf{u}^1, \dots, \mathbf{u}^N\}} E^\lambda_{\mathcal{S}}(u)$
of `Algorithm 2` (line 375, for $N = M + 1 \ge 1$). -/
def smokEmpiricalMin {M : ℕ} (L : DecisionVec T r → FullData X W → ℝ) (lam : ℝ)
    (η ε : Fin (M + 1) → ℝ) (it₀ : SMOKIterate X W H r) (S : Fin (M + 1) → FullData X W) :
    ProductRKHS H r :=
  let uSeq : Fin (M + 1) → ProductRKHS H r := fun n ↦
    smokIterate H L lam η ε it₀ S n.succ
  uSeq (argminFin (fun n ↦ regEmpiricalLoss H L S lam (uSeq n)))

theorem smokEmpiricalMin_def {M : ℕ} (L : DecisionVec T r → FullData X W → ℝ) (lam : ℝ)
    (η ε : Fin (M + 1) → ℝ) (it₀ : SMOKIterate X W H r) (S : Fin (M + 1) → FullData X W) :
    smokEmpiricalMin H L lam η ε it₀ S =
      let uSeq : Fin (M + 1) → ProductRKHS H r := fun n ↦
        smokIterate H L lam η ε it₀ S n.succ
      uSeq (argminFin (fun n ↦ regEmpiricalLoss H L S lam (uSeq n))) := by
  rw [smokEmpiricalMin]

/-- Empirical minimality of `smokEmpiricalMin` across $\{\mathbf{u}^1, \dots, \mathbf{u}^N\}$. -/
theorem regEmpiricalLoss_smokEmpiricalMin_le {M : ℕ} (L : DecisionVec T r → FullData X W → ℝ)
    (lam : ℝ) (η ε : Fin (M + 1) → ℝ) (it₀ : SMOKIterate X W H r)
    (S : Fin (M + 1) → FullData X W) (n : Fin (M + 1)) :
    regEmpiricalLoss H L S lam (smokEmpiricalMin H L lam η ε it₀ S) ≤
      regEmpiricalLoss H L S lam (smokIterate H L lam η ε it₀ S n.succ) := by
  rw [smokEmpiricalMin_def]
  exact argminFin_le
    (fun m : Fin (M + 1) ↦ regEmpiricalLoss H L S lam (smokIterate H L lam η ε it₀ S m.succ)) n

/-- Pre-step empirical-argmin variant over $\{\mathbf{u}^0, \dots, \mathbf{u}^{N-1}\}$ aligned with
the telescoping index set of Lemma 6 (Eq. (48)). -/
def smokEmpiricalMinPre {M : ℕ} (L : DecisionVec T r → FullData X W → ℝ) (lam : ℝ)
    (η ε : Fin (M + 1) → ℝ) (it₀ : SMOKIterate X W H r) (S : Fin (M + 1) → FullData X W) :
    ProductRKHS H r :=
  let uSeq : Fin (M + 1) → ProductRKHS H r := fun n ↦
    smokIterate H L lam η ε it₀ S n.castSucc
  uSeq (argminFin (fun n ↦ regEmpiricalLoss H L S lam (uSeq n)))

theorem smokEmpiricalMinPre_def {M : ℕ} (L : DecisionVec T r → FullData X W → ℝ) (lam : ℝ)
    (η ε : Fin (M + 1) → ℝ) (it₀ : SMOKIterate X W H r) (S : Fin (M + 1) → FullData X W) :
    smokEmpiricalMinPre H L lam η ε it₀ S =
      let uSeq : Fin (M + 1) → ProductRKHS H r := fun n ↦
        smokIterate H L lam η ε it₀ S n.castSucc
      uSeq (argminFin (fun n ↦ regEmpiricalLoss H L S lam (uSeq n))) := by
  rw [smokEmpiricalMinPre]

/-- Empirical minimality of `smokEmpiricalMinPre` across
$\{\mathbf{u}^0, \dots, \mathbf{u}^{N-1}\}$. -/
theorem regEmpiricalLoss_smokEmpiricalMinPre_le {M : ℕ} (L : DecisionVec T r → FullData X W → ℝ)
    (lam : ℝ) (η ε : Fin (M + 1) → ℝ) (it₀ : SMOKIterate X W H r)
    (S : Fin (M + 1) → FullData X W) (n : Fin (M + 1)) :
    regEmpiricalLoss H L S lam (smokEmpiricalMinPre H L lam η ε it₀ S) ≤
      regEmpiricalLoss H L S lam (smokIterate H L lam η ε it₀ S n.castSucc) := by
  rw [smokEmpiricalMinPre_def]
  exact argminFin_le
    (fun m : Fin (M + 1) ↦ regEmpiricalLoss H L S lam (smokIterate H L lam η ε it₀ S m.castSucc)) n

/-- Population-argmin iterate $\mathbf{u}^{N^*} =
\mathrm{argmin}_{u \in \{\mathbf{u}^0, \dots, \mathbf{u}^{N-1}\}} E^\lambda(u)$ appearing in
the statement of Lemma 6 (lines 978 & 1004). -/
def smokPopMin [MeasurableSpace (FullData X W)] {M : ℕ}
    (L : DecisionVec T r → FullData X W → ℝ) (μ : Measure (FullData X W)) (lam : ℝ)
    (η ε : Fin (M + 1) → ℝ) (it₀ : SMOKIterate X W H r) (S : Fin (M + 1) → FullData X W) :
    ProductRKHS H r :=
  let uSeq : Fin (M + 1) → ProductRKHS H r := fun n ↦
    smokIterate H L lam η ε it₀ S n.castSucc
  uSeq (argminFin (fun n ↦ regExpectedLoss H L μ lam (uSeq n)))

theorem smokPopMin_def [MeasurableSpace (FullData X W)] {M : ℕ}
    (L : DecisionVec T r → FullData X W → ℝ) (μ : Measure (FullData X W)) (lam : ℝ)
    (η ε : Fin (M + 1) → ℝ) (it₀ : SMOKIterate X W H r) (S : Fin (M + 1) → FullData X W) :
    smokPopMin H L μ lam η ε it₀ S =
      let uSeq : Fin (M + 1) → ProductRKHS H r := fun n ↦
        smokIterate H L lam η ε it₀ S n.castSucc
      uSeq (argminFin (fun n ↦ regExpectedLoss H L μ lam (uSeq n))) := by
  rw [smokPopMin]

/-- Population minimality of `smokPopMin` across $\{\mathbf{u}^0, \dots, \mathbf{u}^{N-1}\}$. -/
theorem regExpectedLoss_smokPopMin_le [MeasurableSpace (FullData X W)] {M : ℕ}
    (L : DecisionVec T r → FullData X W → ℝ) (μ : Measure (FullData X W)) (lam : ℝ)
    (η ε : Fin (M + 1) → ℝ) (it₀ : SMOKIterate X W H r) (S : Fin (M + 1) → FullData X W)
    (n : Fin (M + 1)) :
    regExpectedLoss H L μ lam (smokPopMin H L μ lam η ε it₀ S) ≤
      regExpectedLoss H L μ lam (smokIterate H L lam η ε it₀ S n.castSucc) := by
  rw [smokPopMin_def]
  exact argminFin_le
    (fun m : Fin (M + 1) ↦ regExpectedLoss H L μ lam (smokIterate H L lam η ε it₀ S m.castSucc)) n

/-- Step-size-weighted ergodic average $\bar{\mathbf{u}}^N =
\frac{\sum_{n=0}^{N-1} \eta_n \mathbf{u}^n}{\sum_{n=0}^{N-1} \eta_n}$ satisfying Jensen's
inequality unconditionally without empirical selection bias. -/
def smokAvgIterate {N : ℕ} (L : DecisionVec T r → FullData X W → ℝ) (lam : ℝ)
    (η ε : Fin N → ℝ) (it₀ : SMOKIterate X W H r) (S : Fin N → FullData X W) :
    ProductRKHS H r :=
  (1 / ∑ n : Fin N, η n) • ∑ n : Fin N, η n • smokIterate H L lam η ε it₀ S n.castSucc

theorem smokAvgIterate_def {N : ℕ} (L : DecisionVec T r → FullData X W → ℝ) (lam : ℝ)
    (η ε : Fin N → ℝ) (it₀ : SMOKIterate X W H r) (S : Fin N → FullData X W) :
    smokAvgIterate H L lam η ε it₀ S =
      (1 / ∑ n : Fin N, η n) • ∑ n : Fin N, η n • smokIterate H L lam η ε it₀ S n.castSucc := by
  rw [smokAvgIterate]

end SMOKAlgorithm

end Papers.arxiv_2303_06515
