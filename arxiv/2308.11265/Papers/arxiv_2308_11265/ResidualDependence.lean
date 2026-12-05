module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Żuławiński, Aleksandra Grzesiek,
   Radosław Zimroz, Agnieszka Wyłomańska, "Identification and validation of periodic
   autoregressive model with additive noise: finite-variance case", arXiv:2308.11265 (v2),
   https://arxiv.org/abs/2308.11265v2, DOI: https://doi.org/10.1016/j.cam.2023.115131. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_11265.ResidualMatrix

import Mathlib.Probability.Independence.Integration

/-!
# Dependence Structure and Cross-Covariances of Residual Blocks

This module establishes the distributional invariance and dependence properties of the
$T$-dimensional residual block sequence $\{\mathbf{R}_n\}_{n \in \mathbb{Z}}$ of a finite-variance
noise-corrupted $\mathrm{PAR}(p)$ model: identical distribution of $\mathbf{R}_n$ across all
$n \in \mathbb{Z}$, $1$-dependence when $p < T$, pairwise independence and vanishing
cross-covariance for $|n - m| \ge 2$, mutual independence of the even and odd subsequences
$\{\mathbf{R}_{2n}\}$ and $\{\mathbf{R}_{2n+1}\}$ when $p < T$, mutual independence of the
trimmed $(T - p)$-dimensional residual blocks across all $n \in \mathbb{Z}$, mutual independence
of the full blocks in the degenerate cases $p = 0$ or $\sigma_Z^2 = 0$, and the exact lag-$1$
cross-covariance formula between adjacent blocks $\mathbf{R}_n$ and $\mathbf{R}_{n+1}$.

## Main declarations

- `Papers.arxiv_2308_11265.iIndepFun_sumElim_of_indepFun`: mutual independence of `Sum.elim ξ Z`
  from two mutually independent families that are independent as stochastic processes.
- `Papers.arxiv_2308_11265.IsNoiseCorruptedPAR.identDistrib_residualVec`: identical distribution
  of $\mathbf{R}_n$ and $\mathbf{R}_0$ for all $n \in \mathbb{Z}$.
- `Papers.arxiv_2308_11265.IsNoiseCorruptedPAR.oneDependent_residualVec`,
  `Papers.arxiv_2308_11265.IsNoiseCorruptedPAR.indepFun_residualVec_of_two_le_dist`,
  `Papers.arxiv_2308_11265.IsNoiseCorruptedPAR.cov_residualVec_of_two_le_dist`,
  `Papers.arxiv_2308_11265.IsNoiseCorruptedPAR.integral_residualVec_mul_of_two_le_dist`:
  $1$-dependence and vanishing cross-covariance/cross-moment for $|n - m| \ge 2$ when $p < T$.
- `Papers.arxiv_2308_11265.IsNoiseCorruptedPAR.iIndepFun_residualVec_even`,
  `Papers.arxiv_2308_11265.IsNoiseCorruptedPAR.iIndepFun_residualVec_odd`,
  `Papers.arxiv_2308_11265.IsNoiseCorruptedPAR.iIndepFun_trimmedResidualVec`,
  `Papers.arxiv_2308_11265.IsNoiseCorruptedPAR.iIndepFun_residualVec_of_p_zero`,
  `Papers.arxiv_2308_11265.IsNoiseCorruptedPAR.iIndepFun_residualVec_of_sigmaZSq_eq_zero`:
  mutual independence of even/odd subsequences, trimmed $(T - p)$-dimensional blocks, and full
  blocks when $p = 0$ or $\sigma_Z^2 = 0$.
- `Papers.arxiv_2308_11265.IsNoiseCorruptedPAR.cov_residualVec_succ_eq`,
  `Papers.arxiv_2308_11265.IsNoiseCorruptedPAR.integral_residualVec_succ_mul_eq`: exact lag-$1$
  cross-covariance and cross-moment between $\mathbf{R}_n$ and $\mathbf{R}_{n+1}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2308.11265v2`):

- Section 2, Eqs. (6)–(7):
  `IsNoiseCorruptedPAR.identDistrib_residualVec`,
  `IsNoiseCorruptedPAR.oneDependent_residualVec`,
  `IsNoiseCorruptedPAR.indepFun_residualVec_of_two_le_dist`,
  `IsNoiseCorruptedPAR.cov_residualVec_of_two_le_dist`,
  `IsNoiseCorruptedPAR.integral_residualVec_mul_of_two_le_dist`,
  `IsNoiseCorruptedPAR.iIndepFun_residualVec_even`,
  `IsNoiseCorruptedPAR.iIndepFun_residualVec_odd`,
  `IsNoiseCorruptedPAR.iIndepFun_trimmedResidualVec`,
  `IsNoiseCorruptedPAR.iIndepFun_residualVec_of_p_zero`,
  `IsNoiseCorruptedPAR.iIndepFun_residualVec_of_sigmaZSq_eq_zero`,
  `IsNoiseCorruptedPAR.cov_residualVec_succ_eq`, and
  `IsNoiseCorruptedPAR.integral_residualVec_succ_mul_eq`.

## Formalization notes

Section 2 (Eq. (6)) states $\mathbb{E}(\mathbf{R}_n \mathbf{R}_m') = 0$ for all $n \neq m$ and
treats $\{\mathbf{R}_n\}$ as i.i.d. when $p < T$. In fact, $\{\mathbf{R}_n\}$ is identically
distributed and $1$-dependent when $p < T$: blocks with $|n - m| \ge 2$ are independent
(`oneDependent_residualVec`, `indepFun_residualVec_of_two_le_dist`), whereas adjacent blocks
$\mathbf{R}_n$ and $\mathbf{R}_{n+1}$ share $p$ overlapping noise terms
$Z_{(n+1)T+1-p}, \dots, Z_{(n+1)T}$ and have lag-$1$ cross-covariance
$\mathrm{Cov}((\mathbf{R}_n)_k, (\mathbf{R}_{n+1})_l) =
\sigma_Z^2 \sum_{j=0}^p \phi_j(k+1) \phi_{j+T+l-k}(l+1)$ (`cov_residualVec_succ_eq`). See
`Papers/arxiv_2308_11265/README.md` (`## Formalization Notes`).
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped Matrix ProbabilityTheory

namespace Papers.arxiv_2308_11265

/-! ### Combining independent stochastic processes into a jointly independent family -/

section SumElimIndependence

/-- Combining two mutually independent families $\xi$ and $Z$ that are independent as stochastic
processes yields mutual independence of `Sum.elim ξ Z`, without requiring coordinate
measurability. -/
theorem iIndepFun_sumElim_of_indepFun {Ω ι₁ ι₂ E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {ξ : ι₁ → Ω → E} {Z : ι₂ → Ω → E} {P : Measure Ω}
    (hξ : iIndepFun ξ P) (hZ : iIndepFun Z P)
    (hξZ : IndepFun (fun ω t ↦ ξ t ω) (fun ω t ↦ Z t ω) P) :
    iIndepFun (Sum.elim ξ Z) P := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hξ hZ ⊢
  intro S sets hsets
  let S₁ : Finset ι₁ := S.preimage Sum.inl Sum.inl_injective.injOn
  let S₂ : Finset ι₂ := S.preimage Sum.inr Sum.inr_injective.injOn
  let A : Set (ι₁ → E) := ⋂ i ∈ S₁, (fun f : ι₁ → E ↦ f i) ⁻¹' sets (Sum.inl i)
  let B : Set (ι₂ → E) := ⋂ j ∈ S₂, (fun g : ι₂ → E ↦ g j) ⁻¹' sets (Sum.inr j)
  have hA_meas : MeasurableSet A :=
    Finset.measurableSet_biInter S₁ fun i hi ↦
      (measurable_pi_apply i) (hsets _ (Finset.mem_preimage.mp hi))
  have hB_meas : MeasurableSet B :=
    Finset.measurableSet_biInter S₂ fun j hj ↦
      (measurable_pi_apply j) (hsets _ (Finset.mem_preimage.mp hj))
  have hinter :
      (⋂ x ∈ S, Sum.elim ξ Z x ⁻¹' sets x) =
        ((fun ω t ↦ ξ t ω) ⁻¹' A) ∩ ((fun ω t ↦ Z t ω) ⁻¹' B) := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage, A, B, S₁, S₂,
      Finset.mem_preimage, Sum.forall, Sum.elim_inl, Sum.elim_inr]
  have hinter₁ : (fun ω t ↦ ξ t ω) ⁻¹' A = ⋂ i ∈ S₁, ξ i ⁻¹' sets (Sum.inl i) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iInter, A]
  have hinter₂ : (fun ω t ↦ Z t ω) ⁻¹' B = ⋂ j ∈ S₂, Z j ⁻¹' sets (Sum.inr j) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iInter, B]
  have hS_eq :
      S = S₁.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ S₂.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext x
    cases x with
    | inl i => simp [S₁, S₂]
    | inr j => simp [S₁, S₂]
  have hdisj :
      Disjoint (S₁.map ⟨Sum.inl, Sum.inl_injective⟩) (S₂.map ⟨Sum.inr, Sum.inr_injective⟩) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx1 hx2
    rcases hx1 with ⟨i, _, rfl⟩
    rcases hx2 with ⟨j, _, h⟩
    exact Sum.inl_ne_inr h.symm
  rw [hinter, hξZ.measure_inter_preimage_eq_mul A B hA_meas hB_meas, hinter₁, hinter₂,
    hξ S₁ (fun i hi ↦ hsets _ (Finset.mem_preimage.mp hi)),
    hZ S₂ (fun j hj ↦ hsets _ (Finset.mem_preimage.mp hj))]
  conv_rhs => rw [hS_eq, Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]
  rfl

end SumElimIndependence

/-! ### Identical distribution, 1-dependence, i.i.d. subsequences, and cross-covariance -/

section ResidualDependenceStructure

private lemma measurable_piLp_eval {T : ℕ} (l : Fin T) :
    Measurable (fun v : EuclideanSpace ℝ (Fin T) ↦ v l) :=
  (measurable_pi_apply l).comp (WithLp.measurable_ofLp 2 (Fin T → ℝ))

private lemma measurable_pi_of_eval {Ω ι : Type*} {π : ι → Type*}
    {mΩ : MeasurableSpace Ω} [∀ i, MeasurableSpace (π i)] {f : Ω → ∀ i, π i}
    (hf : ∀ i, Measurable[mΩ] (fun ω ↦ f ω i)) :
    Measurable[mΩ] f :=
  Measurable.of_eval hf

private noncomputable def IsNoiseCorruptedPAR.innovMk {p T : ℕ} {φ : ℕ → ℤ → ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P) (t : ℤ) : Ω → ℝ :=
  (h.par.innov_iid.memLp t).aemeasurable.mk (ξ t)

private noncomputable def IsNoiseCorruptedPAR.noiseMk {p T : ℕ} {φ : ℕ → ℤ → ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P) (s : ℤ) : Ω → ℝ :=
  (h.noise_iid.memLp s).aemeasurable.mk (Z s)

private lemma IsNoiseCorruptedPAR.measurable_sumElim_mk {p T : ℕ} {φ : ℕ → ℤ → ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P) (x : ℤ ⊕ ℤ) :
    Measurable (Sum.elim h.innovMk h.noiseMk x) := by
  cases x with
  | inl t => exact (h.par.innov_iid.memLp t).aemeasurable.measurable_mk
  | inr s => exact (h.noise_iid.memLp s).aemeasurable.measurable_mk

private lemma IsNoiseCorruptedPAR.iIndepFun_sumElim_mk {p T : ℕ} {φ : ℕ → ℤ → ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P) :
    iIndepFun (Sum.elim h.innovMk h.noiseMk) P := by
  have hind : iIndepFun (Sum.elim ξ Z) P :=
    iIndepFun_sumElim_of_indepFun h.par.innov_iid.iIndepFun h.noise_iid.iIndepFun
      h.indep_innov_noise
  refine (iIndepFun_congr ?_).mp hind
  intro x
  cases x with
  | inl t => exact (h.par.innov_iid.memLp t).aemeasurable.ae_eq_mk
  | inr s => exact (h.noise_iid.memLp s).aemeasurable.ae_eq_mk

private lemma iIndepFun_of_measurable_blockSigma {Ω α ι E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {P : Measure Ω} {W : α → Ω → ℝ} (hW : iIndepFun W P)
    (hW_meas : ∀ a, Measurable (W a)) {S : ι → Set α}
    (hS : Pairwise fun i j ↦ Disjoint (S i) (S j))
    {f : ι → Ω → E} (hf : ∀ i : ι, Measurable[TauCeti.Probability.blockSigma W (S i)] (f i)) :
    iIndepFun f P := by
  classical
  have _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro I
  induction I using Finset.induction with
  | empty =>
    intro sets _
    simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ, Finset.prod_empty,
      measure_univ]
  | insert i I hi ih =>
    intro sets hsets
    let T_set : Set α := ⋃ j ∈ I, S j
    have hdisj : Disjoint (S i) T_set := by
      rw [Set.disjoint_iUnion₂_right]
      intro j hj
      exact hS (fun heq ↦ hi (heq ▸ hj))
    have hW_sub : iIndepFun (fun a : ↥(S i ∪ T_set) ↦ W a.1) P :=
      hW.precomp Subtype.val_injective
    have hf_tuple :
        Measurable[TauCeti.Probability.blockSigma W T_set] (fun ω (j : I) ↦ f j.1 ω) := by
      refine measurable_pi_of_eval fun j ↦ ?_
      exact (hf j.1).mono (TauCeti.Probability.blockSigma_mono (Set.subset_biUnion_of_mem j.2))
        le_rfl
    have hind : IndepFun (f i) (fun ω (j : I) ↦ f j.1 ω) P :=
      TauCeti.Probability.indepFun_of_measurable_blockSigma hW_sub (fun a _ ↦ hW_meas a) hdisj
        (hf i) hf_tuple
    let B : Set (I → E) := ⋂ j : I, (fun g : I → E ↦ g j) ⁻¹' sets j.1
    have hB_meas : MeasurableSet B :=
      MeasurableSet.iInter fun j ↦
        (measurable_pi_apply j) (hsets j.1 (Finset.mem_insert_of_mem j.2))
    have hinter_B :
        (fun ω (j : I) ↦ f j.1 ω) ⁻¹' B = ⋂ j ∈ I, f j ⁻¹' sets j := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iInter, B, Subtype.forall]
    have hinter_all :
        (⋂ j ∈ insert i I, f j ⁻¹' sets j) =
          (f i ⁻¹' sets i) ∩ ((fun ω (j : I) ↦ f j.1 ω) ⁻¹' B) := by
      rw [hinter_B, Finset.set_biInter_insert]
    rw [hinter_all,
      hind.measure_inter_preimage_eq_mul (sets i) B (hsets i (Finset.mem_insert_self i I)) hB_meas,
      hinter_B, ih (fun j hj ↦ hsets j (Finset.mem_insert_of_mem hj)), Finset.prod_insert hi]

private lemma IsNoiseCorruptedPAR.iIndepFun_of_blockSigma_mk {p T : ℕ} {φ : ℕ → ℤ → ℝ}
    {Ω ι E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {Y X ξ Z : ℤ → Ω → ℝ}
    {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P)
    (S : ι → Set (ℤ ⊕ ℤ)) (hS : Pairwise fun i j ↦ Disjoint (S i) (S j))
    (approx : ι → Ω → E) {target : ι → Ω → E}
    (happrox : ∀ i : ι,
      Measurable[TauCeti.Probability.blockSigma (Sum.elim h.innovMk h.noiseMk) (S i)] (approx i))
    (hae : ∀ i : ι, ∀ᵐ ω ∂P, target i ω = approx i ω) :
    iIndepFun target P := by
  have hind := iIndepFun_of_measurable_blockSigma h.iIndepFun_sumElim_mk h.measurable_sumElim_mk
    hS happrox
  exact (iIndepFun_congr fun i ↦ (hae i).mono fun _ hω ↦ hω.symm).mp hind

/-- The $T$-dimensional residual blocks $\mathbf{R}_n$ are identically distributed across all
$n \in \mathbb{Z}$, for any $p, T \in \mathbb{N}$. -/
theorem IsNoiseCorruptedPAR.identDistrib_residualVec {p T : ℕ} {φ : ℕ → ℤ → ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P) (n : ℤ) :
    IdentDistrib (residualVec T (residual p φ Y) n) (residualVec T (residual p φ Y) 0) P P := by
  have _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hind_all : iIndepFun (Sum.elim ξ Z) P :=
    iIndepFun_sumElim_of_indepFun h.par.innov_iid.iIndepFun h.noise_iid.iIndepFun
      h.indep_innov_noise
  let idx (m : ℤ) : Fin T ⊕ Fin (p + T) → ℤ ⊕ ℤ :=
    Sum.elim (fun l ↦ Sum.inl (m * (T : ℤ) + (l : ℤ) + 1))
      (fun k ↦ Sum.inr (m * (T : ℤ) + (T : ℤ) - (k : ℤ)))
  have hidx_inj (m : ℤ) : Function.Injective (idx m) := by
    intro a b hab
    cases a with
    | inl l₁ =>
      cases b with
      | inl l₂ =>
        simp only [idx, Sum.elim_inl, Sum.inl.injEq] at hab
        exact congrArg Sum.inl (Fin.ext (by omega))
      | inr k₂ =>
        simp only [idx, Sum.elim_inl, Sum.elim_inr] at hab
        exact absurd hab Sum.inl_ne_inr
    | inr k₁ =>
      cases b with
      | inl l₂ =>
        simp only [idx, Sum.elim_inr, Sum.elim_inl] at hab
        exact absurd hab Sum.inr_ne_inl
      | inr k₂ =>
        simp only [idx, Sum.elim_inr, Sum.inr.injEq] at hab
        exact congrArg Sum.inr (Fin.ext (by omega))
  let F (m : ℤ) : Fin T ⊕ Fin (p + T) → Ω → ℝ := fun x ↦ Sum.elim ξ Z (idx m x)
  have hF_indep (m : ℤ) : iIndepFun (F m) P := hind_all.precomp (hidx_inj m)
  have hF_ae (m : ℤ) (x : Fin T ⊕ Fin (p + T)) : AEMeasurable (F m x) P := by
    cases x with
    | inl l => exact (h.par.innov_iid.memLp _).aemeasurable
    | inr k => exact (h.noise_iid.memLp _).aemeasurable
  have hmap_eq :
      P.map (fun ω x ↦ F n x ω) = P.map (fun ω x ↦ F 0 x ω) := by
    rw [(hF_indep n).map_fun_eq_pi_map (hF_ae n), (hF_indep 0).map_fun_eq_pi_map (hF_ae 0)]
    congr 1
    ext x
    cases x with
    | inl l =>
      dsimp only [F, idx, Sum.elim_inl]
      exact DFunLike.congr_fun ((h.par.innov_iid.identDistrib (n * (T : ℤ) + (l : ℤ) + 1)).trans
        (h.par.innov_iid.identDistrib (0 * (T : ℤ) + (l : ℤ) + 1)).symm).map_eq _
    | inr k =>
      dsimp only [F, idx, Sum.elim_inr]
      exact DFunLike.congr_fun ((h.noise_iid.identDistrib (n * (T : ℤ) + (T : ℤ) - (k : ℤ))).trans
        (h.noise_iid.identDistrib (0 * (T : ℤ) + (T : ℤ) - (k : ℤ))).symm).map_eq _
  let Φ : (Fin T ⊕ Fin (p + T) → ℝ) → EuclideanSpace ℝ (Fin T) := fun g ↦
    WithLp.toLp 2 fun l : Fin T ↦
      g (Sum.inl l) + ((fun k : Fin (p + T) ↦ g (Sum.inr k)) ᵥ* residualMatrix p T φ) l
  have hΦ_meas : Measurable Φ := by
    have htoLp : Measurable (WithLp.toLp 2 : (Fin T → ℝ) → EuclideanSpace ℝ (Fin T)) :=
      WithLp.measurable_toLp 2 (Fin T → ℝ)
    refine htoLp.comp (Measurable.of_eval fun l ↦ ?_)
    refine (measurable_pi_apply (Sum.inl l)).add ?_
    change Measurable fun g : Fin T ⊕ Fin (p + T) → ℝ ↦
      ∑ k : Fin (p + T), g (Sum.inr k) * residualMatrix p T φ k l
    exact Finset.measurable_sum Finset.univ fun k _ ↦
      (measurable_pi_apply (Sum.inr k)).mul measurable_const
  have hvec_eq (m : ℤ) : residualVec T (residual p φ Y) m = Φ ∘ (fun ω x ↦ F m x ω) := by
    ext ω l
    exact h.residualVec_eq_matrix_rep m ω l
  have hid_F : IdentDistrib (fun ω x ↦ F n x ω) (fun ω x ↦ F 0 x ω) P P :=
    ⟨AEMeasurable.of_eval fun x ↦ hF_ae n x, AEMeasurable.of_eval fun x ↦ hF_ae 0 x, hmap_eq⟩
  rw [hvec_eq n, hvec_eq 0]
  exact hid_F.comp hΦ_meas

private noncomputable def approxResidualVec (p T : ℕ) (φ : ℕ → ℤ → ℝ) {Ω : Type*}
    (ξ' Z' : ℤ → Ω → ℝ) (n : ℤ) (ω : Ω) : EuclideanSpace ℝ (Fin T) :=
  WithLp.toLp 2 fun l : Fin T ↦
    ξ' (n * (T : ℤ) + (l : ℤ) + 1) ω +
      ∑ k : Fin (p + T), Z' (n * (T : ℤ) + (T : ℤ) - (k : ℤ)) ω * residualMatrix p T φ k l

private lemma measurable_approxResidualVec {p T : ℕ} {φ : ℕ → ℤ → ℝ} {Ω : Type*}
    {W : ℤ ⊕ ℤ → Ω → ℝ} {ξ' Z' : ℤ → Ω → ℝ} (hW : W = Sum.elim ξ' Z') {S : Set (ℤ ⊕ ℤ)}
    (n : ℤ)
    (hξ_in : ∀ l : Fin T, Sum.inl (n * (T : ℤ) + (l : ℤ) + 1) ∈ S)
    (hZ_in : ∀ k : Fin (p + T), Sum.inr (n * (T : ℤ) + (T : ℤ) - (k : ℤ)) ∈ S) :
    Measurable[TauCeti.Probability.blockSigma W S] (approxResidualVec p T φ ξ' Z' n) := by
  have htoLp : Measurable (WithLp.toLp 2 : (Fin T → ℝ) → EuclideanSpace ℝ (Fin T)) :=
    WithLp.measurable_toLp 2 (Fin T → ℝ)
  refine htoLp.comp (measurable_pi_of_eval fun l ↦ ?_)
  refine Measurable.add ?_ ?_
  · have hm := TauCeti.Probability.measurable_blockSigma_of_mem (Z := W) (hξ_in l)
    simpa only [hW, Sum.elim_inl] using hm
  · refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
    have hm := TauCeti.Probability.measurable_blockSigma_of_mem (Z := W) (hZ_in k)
    simp only [hW, Sum.elim_inr] at hm
    exact hm.mul measurable_const

private lemma IsNoiseCorruptedPAR.residualVec_ae_eq_approx {p T : ℕ} {φ : ℕ → ℤ → ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P) :
    ∀ᵐ ω ∂P, ∀ n : ℤ,
      residualVec T (residual p φ Y) n ω = approxResidualVec p T φ h.innovMk h.noiseMk n ω := by
  have hξ_ae : ∀ᵐ ω ∂P, ∀ t : ℤ, ξ t ω = h.innovMk t ω :=
    ae_all_iff.mpr fun t ↦ (h.par.innov_iid.memLp t).aemeasurable.ae_eq_mk
  have hZ_ae : ∀ᵐ ω ∂P, ∀ s : ℤ, Z s ω = h.noiseMk s ω :=
    ae_all_iff.mpr fun s ↦ (h.noise_iid.memLp s).aemeasurable.ae_eq_mk
  filter_upwards [hξ_ae, hZ_ae] with ω hωξ hωZ n
  ext l
  rw [h.residualVec_eq_matrix_rep n ω l, innovBlockVec_apply, approxResidualVec, WithLp.ofLp_toLp]
  rw [hωξ, Matrix.vecMul, dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ by rw [noiseBlockVec_apply, hωZ]

/-- $1$-dependence of the $T$-dimensional residual block sequence when $p < T$: for every cut
$n \in \mathbb{Z}$, the family $\{\mathbf{R}_k : k \le n\}$ is independent of
$\{\mathbf{R}_k : k \ge n + 2\}$. -/
theorem IsNoiseCorruptedPAR.oneDependent_residualVec {p T : ℕ} {φ : ℕ → ℤ → ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P) (hpT : p < T) (n : ℤ) :
    IndepFun
      (fun ω (k : {k : ℤ // k ≤ n}) ↦ residualVec T (residual p φ Y) k.1 ω)
      (fun ω (k : {k : ℤ // n + 2 ≤ k}) ↦ residualVec T (residual p φ Y) k.1 ω) P := by
  let W' : ℤ ⊕ ℤ → Ω → ℝ := Sum.elim h.innovMk h.noiseMk
  let M : ℤ := (n + 1) * (T : ℤ)
  let S_le : Set (ℤ ⊕ ℤ) := {x | Sum.elim (· ≤ M) (· ≤ M) x}
  let S_ge : Set (ℤ ⊕ ℤ) := {x | Sum.elim (M < ·) (M < ·) x}
  have hdisj : Disjoint S_le S_ge := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    cases x with
    | inl t =>
      simp only [Set.mem_ofPred_eq, Sum.elim_inl, S_le, S_ge] at hx1 hx2
      omega
    | inr s =>
      simp only [Set.mem_ofPred_eq, Sum.elim_inr, S_le, S_ge] at hx1 hx2
      omega
  have hle_meas :
      Measurable[TauCeti.Probability.blockSigma W' S_le]
        (fun ω (k : {k : ℤ // k ≤ n}) ↦ approxResidualVec p T φ h.innovMk h.noiseMk k.1 ω) := by
    refine measurable_pi_of_eval fun k ↦ ?_
    have hk : k.1 ≤ n := k.2
    refine measurable_approxResidualVec (W := W') rfl k.1 (fun l ↦ ?_) (fun m ↦ ?_)
    · simp only [Set.mem_ofPred_eq, Sum.elim_inl, S_le, M]
      have hl := l.isLt
      nlinarith
    · simp only [Set.mem_ofPred_eq, Sum.elim_inr, S_le, M]
      nlinarith
  have hge_meas :
      Measurable[TauCeti.Probability.blockSigma W' S_ge]
        (fun ω (k : {k : ℤ // n + 2 ≤ k}) ↦
          approxResidualVec p T φ h.innovMk h.noiseMk k.1 ω) := by
    refine measurable_pi_of_eval fun k ↦ ?_
    have hk : n + 2 ≤ k.1 := k.2
    refine measurable_approxResidualVec (W := W') rfl k.1 (fun l ↦ ?_) (fun m ↦ ?_)
    · simp only [Set.mem_ofPred_eq, Sum.elim_inl, S_ge, M]
      have hT : 0 < T := h.par.period_pos
      nlinarith
    · simp only [Set.mem_ofPred_eq, Sum.elim_inr, S_ge, M]
      have hm := m.isLt
      nlinarith
  have hind_approx :
      IndepFun
        (fun ω (k : {k : ℤ // k ≤ n}) ↦ approxResidualVec p T φ h.innovMk h.noiseMk k.1 ω)
        (fun ω (k : {k : ℤ // n + 2 ≤ k}) ↦ approxResidualVec p T φ h.innovMk h.noiseMk k.1 ω) P :=
    TauCeti.Probability.indepFun_of_measurable_blockSigma
      (h.iIndepFun_sumElim_mk.precomp Subtype.val_injective)
      (fun x _ ↦ h.measurable_sumElim_mk x) hdisj hle_meas hge_meas
  have hae := h.residualVec_ae_eq_approx
  refine hind_approx.congr ?_ ?_
  · filter_upwards [hae] with ω hω
    ext k l
    exact (hω k.1).symm ▸ rfl
  · filter_upwards [hae] with ω hω
    ext k l
    exact (hω k.1).symm ▸ rfl

/-- Pairwise independence of residual blocks $\mathbf{R}_n$ and $\mathbf{R}_m$ separated by
$|n - m| \ge 2$ when $p < T$. -/
theorem IsNoiseCorruptedPAR.indepFun_residualVec_of_two_le_dist {p T : ℕ} {φ : ℕ → ℤ → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P) (hpT : p < T) {n m : ℤ}
    (hnm : 2 ≤ (n - m).natAbs) :
    IndepFun (residualVec T (residual p φ Y) n) (residualVec T (residual p φ Y) m) P := by
  have hcases : n + 2 ≤ m ∨ m + 2 ≤ n := by omega
  rcases hcases with h1 | h2
  · have hind := h.oneDependent_residualVec hpT n
    exact hind.comp (measurable_pi_apply ⟨n, le_rfl⟩) (measurable_pi_apply ⟨m, h1⟩)
  · have hind := (h.oneDependent_residualVec hpT m).symm
    exact hind.comp (measurable_pi_apply ⟨n, h2⟩) (measurable_pi_apply ⟨m, le_rfl⟩)

/-- Vanishing cross-covariance $\mathrm{Cov}((\mathbf{R}_n)_k, (\mathbf{R}_m)_l) = 0$ for blocks
with $|n - m| \ge 2$ when $p < T$. -/
theorem IsNoiseCorruptedPAR.cov_residualVec_of_two_le_dist {p T : ℕ} {φ : ℕ → ℤ → ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P) (hpT : p < T) {n m : ℤ}
    (hnm : 2 ≤ (n - m).natAbs) (k l : Fin T) :
    cov[fun ω ↦ residualVec T (residual p φ Y) n ω k,
        fun ω ↦ residualVec T (residual p φ Y) m ω l; P] = 0 := by
  have hind := (h.indepFun_residualVec_of_two_le_dist hpT hnm).comp
    (measurable_piLp_eval k) (measurable_piLp_eval l)
  exact hind.covariance_eq_zero (h.memLp_residual (n * (T : ℤ) + (k : ℤ) + 1))
    (h.memLp_residual (m * (T : ℤ) + (l : ℤ) + 1))

/-- Vanishing cross-moment $\mathbb{E}[(\mathbf{R}_n)_k (\mathbf{R}_m)_l] = 0$ for blocks with
$|n - m| \ge 2$ when $p < T$. -/
theorem IsNoiseCorruptedPAR.integral_residualVec_mul_of_two_le_dist {p T : ℕ} {φ : ℕ → ℤ → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P) (hpT : p < T) {n m : ℤ}
    (hnm : 2 ≤ (n - m).natAbs) (k l : Fin T) :
    ∫ ω, residualVec T (residual p φ Y) n ω k * residualVec T (residual p φ Y) m ω l ∂P = 0 := by
  have _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hc := covariance_eq_sub (h.memLp_residual (n * (T : ℤ) + (k : ℤ) + 1))
    (h.memLp_residual (m * (T : ℤ) + (l : ℤ) + 1))
  have hcov := h.cov_residualVec_of_two_le_dist hpT hnm k l
  have hn0 := h.integral_residualVec_coord_eq_zero n k
  have hm0 := h.integral_residualVec_coord_eq_zero m l
  simp only [residualVec_apply] at hcov hn0 hm0 hc
  rw [hcov, hn0, hm0, mul_zero, sub_zero] at hc
  simpa only [Pi.mul_apply, residualVec_apply] using hc.symm

private def fullBlockSet (p T : ℕ) (m : ℤ) : Set (ℤ ⊕ ℤ) :=
  {x | Sum.elim
    (fun t ↦ m * (T : ℤ) + 1 ≤ t ∧ t ≤ (m + 1) * (T : ℤ))
    (fun s ↦ m * (T : ℤ) + 1 - (p : ℤ) ≤ s ∧ s ≤ (m + 1) * (T : ℤ)) x}

private lemma fullBlockSet_disjoint_of_two_le {p T : ℕ} (hpT : p < T) {m₁ m₂ : ℤ}
    (hm : 2 ≤ (m₁ - m₂).natAbs) :
    Disjoint (fullBlockSet p T m₁) (fullBlockSet p T m₂) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  have hcases : m₁ + 2 ≤ m₂ ∨ m₂ + 2 ≤ m₁ := by omega
  cases x with
  | inl t =>
    simp only [fullBlockSet, Set.mem_ofPred_eq, Sum.elim_inl] at hx1 hx2
    rcases hcases with h12 | h21 <;> nlinarith
  | inr s =>
    simp only [fullBlockSet, Set.mem_ofPred_eq, Sum.elim_inr] at hx1 hx2
    rcases hcases with h12 | h21 <;> nlinarith

private lemma IsNoiseCorruptedPAR.iIndepFun_residualVec_subseq {p T : ℕ} {φ : ℕ → ℤ → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P) (hpT : p < T) (g : ℤ → ℤ)
    (hg : ∀ i j : ℤ, i ≠ j → 2 ≤ (g i - g j).natAbs) :
    iIndepFun (fun n : ℤ ↦ residualVec T (residual p φ Y) (g n)) P := by
  refine h.iIndepFun_of_blockSigma_mk (fun n ↦ fullBlockSet p T (g n))
    (fun i j hij ↦ fullBlockSet_disjoint_of_two_le hpT (hg i j hij))
    (fun n ↦ approxResidualVec p T φ h.innovMk h.noiseMk (g n))
    (fun n ↦ measurable_approxResidualVec rfl (g n)
      (fun l ↦ by
        simp only [fullBlockSet, Set.mem_ofPred_eq, Sum.elim_inl]
        have hl := l.isLt
        constructor <;> nlinarith)
      (fun k ↦ by
        simp only [fullBlockSet, Set.mem_ofPred_eq, Sum.elim_inr]
        have hk := k.isLt
        constructor <;> nlinarith))
    (fun n ↦ ?_)
  filter_upwards [h.residualVec_ae_eq_approx] with ω hω
  exact hω (g n)

/-- Mutual independence (hence i.i.d.) of the even-indexed residual blocks
$\{\mathbf{R}_{2n}\}_{n \in \mathbb{Z}}$ when $p < T$. -/
theorem IsNoiseCorruptedPAR.iIndepFun_residualVec_even {p T : ℕ} {φ : ℕ → ℤ → ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P) (hpT : p < T) :
    iIndepFun (fun n : ℤ ↦ residualVec T (residual p φ Y) (2 * n)) P :=
  h.iIndepFun_residualVec_subseq hpT (fun n ↦ 2 * n) fun _ _ hij ↦ by omega

/-- Mutual independence (hence i.i.d.) of the odd-indexed residual blocks
$\{\mathbf{R}_{2n+1}\}_{n \in \mathbb{Z}}$ when $p < T$. -/
theorem IsNoiseCorruptedPAR.iIndepFun_residualVec_odd {p T : ℕ} {φ : ℕ → ℤ → ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P) (hpT : p < T) :
    iIndepFun (fun n : ℤ ↦ residualVec T (residual p φ Y) (2 * n + 1)) P :=
  h.iIndepFun_residualVec_subseq hpT (fun n ↦ 2 * n + 1) fun _ _ hij ↦ by omega

private def withinBlockSet (T : ℕ) (n : ℤ) : Set (ℤ ⊕ ℤ) :=
  {x | Sum.elim
    (fun t ↦ n * (T : ℤ) + 1 ≤ t ∧ t ≤ (n + 1) * (T : ℤ))
    (fun s ↦ n * (T : ℤ) + 1 ≤ s ∧ s ≤ (n + 1) * (T : ℤ)) x}

private lemma withinBlockSet_pairwise_disjoint (T : ℕ) :
    Pairwise fun i j : ℤ ↦ Disjoint (withinBlockSet T i) (withinBlockSet T j) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro x hx1 hx2
  have hcases : i + 1 ≤ j ∨ j + 1 ≤ i := by omega
  cases x with
  | inl t =>
    simp only [withinBlockSet, Set.mem_ofPred_eq, Sum.elim_inl] at hx1 hx2
    rcases hcases with h12 | h21 <;> nlinarith
  | inr s =>
    simp only [withinBlockSet, Set.mem_ofPred_eq, Sum.elim_inr] at hx1 hx2
    rcases hcases with h12 | h21 <;> nlinarith

/-- Mutual independence of the trimmed residual blocks $[R_{nT+p+1}, \dots, R_{(n+1)T}]$ across
all $n \in \mathbb{Z}$ (nontrivial whenever $p < T$). -/
theorem IsNoiseCorruptedPAR.iIndepFun_trimmedResidualVec {p T : ℕ} {φ : ℕ → ℤ → ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P) :
    iIndepFun (trimmedResidualVec p T (residual p φ Y)) P := by
  let approxTrim (n : ℤ) (ω : Ω) : EuclideanSpace ℝ (Fin (T - p)) :=
    WithLp.toLp 2 fun l : Fin (T - p) ↦
      h.innovMk (n * (T : ℤ) + (p : ℤ) + (l : ℤ) + 1) ω -
        ∑ j ∈ Finset.Icc (0 : ℤ) (p : ℤ),
          extCoeff p φ j (n * (T : ℤ) + (p : ℤ) + (l : ℤ) + 1) *
            h.noiseMk (n * (T : ℤ) + (p : ℤ) + (l : ℤ) + 1 - j) ω
  refine h.iIndepFun_of_blockSigma_mk (withinBlockSet T) (withinBlockSet_pairwise_disjoint T)
    approxTrim (fun n ↦ ?_) (fun n ↦ ?_)
  · refine (WithLp.measurable_toLp 2 (Fin (T - p) → ℝ)).comp
      (measurable_pi_of_eval
        (mΩ := TauCeti.Probability.blockSigma (Sum.elim h.innovMk h.noiseMk) (withinBlockSet T n))
        fun l ↦ ?_)
    have hlt : (p : ℤ) + (l : ℤ) < (T : ℤ) := by have := l.isLt; omega
    have hξ_in : Sum.inl (n * (T : ℤ) + (p : ℤ) + (l : ℤ) + 1) ∈ withinBlockSet T n := by
      simp only [withinBlockSet, Set.mem_ofPred_eq, Sum.elim_inl]
      constructor <;> nlinarith
    have hm_ξ := TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := Sum.elim h.innovMk h.noiseMk) hξ_in
    simp only [Sum.elim_inl] at hm_ξ
    refine hm_ξ.sub (Finset.measurable_sum (Finset.Icc (0 : ℤ) (p : ℤ)) fun j hj ↦ ?_)
    simp only [Finset.mem_Icc] at hj
    have hZ_in : Sum.inr (n * (T : ℤ) + (p : ℤ) + (l : ℤ) + 1 - j) ∈ withinBlockSet T n := by
      simp only [withinBlockSet, Set.mem_ofPred_eq, Sum.elim_inr]
      constructor <;> nlinarith
    have hm_Z := TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := Sum.elim h.innovMk h.noiseMk) hZ_in
    simp only [Sum.elim_inr] at hm_Z
    exact measurable_const.mul hm_Z
  · have hξ_ae : ∀ᵐ ω ∂P, ∀ t : ℤ, ξ t ω = h.innovMk t ω :=
      ae_all_iff.mpr fun t ↦ (h.par.innov_iid.memLp t).aemeasurable.ae_eq_mk
    have hZ_ae : ∀ᵐ ω ∂P, ∀ s : ℤ, Z s ω = h.noiseMk s ω :=
      ae_all_iff.mpr fun s ↦ (h.noise_iid.memLp s).aemeasurable.ae_eq_mk
    filter_upwards [hξ_ae, hZ_ae] with ω hωξ hωZ
    ext l
    rw [trimmedResidualVec_apply, h.residual_eq_innov_sub_extCoeff, hωξ]
    dsimp only [approxTrim]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ by rw [hωZ]

/-- When the autoregressive order is $p = 0$, the full $T$-dimensional residual blocks
$\{\mathbf{R}_n\}_{n \in \mathbb{Z}}$ are mutually independent. -/
theorem IsNoiseCorruptedPAR.iIndepFun_residualVec_of_p_zero {p T : ℕ} {φ : ℕ → ℤ → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P) (hp : p = 0) :
    iIndepFun (residualVec T (residual p φ Y)) P := by
  subst hp
  let approxZero (n : ℤ) (ω : Ω) : EuclideanSpace ℝ (Fin T) :=
    WithLp.toLp 2 fun l : Fin T ↦
      h.innovMk (n * (T : ℤ) + (l : ℤ) + 1) ω + h.noiseMk (n * (T : ℤ) + (l : ℤ) + 1) ω
  refine h.iIndepFun_of_blockSigma_mk (withinBlockSet T) (withinBlockSet_pairwise_disjoint T)
    approxZero (fun n ↦ ?_) (fun n ↦ ?_)
  · refine (WithLp.measurable_toLp 2 (Fin T → ℝ)).comp
      (measurable_pi_of_eval
        (mΩ := TauCeti.Probability.blockSigma (Sum.elim h.innovMk h.noiseMk) (withinBlockSet T n))
        fun l ↦ ?_)
    have hl := l.isLt
    have hξ_in : Sum.inl (n * (T : ℤ) + (l : ℤ) + 1) ∈ withinBlockSet T n := by
      simp only [withinBlockSet, Set.mem_ofPred_eq, Sum.elim_inl]
      constructor <;> nlinarith
    have hZ_in : Sum.inr (n * (T : ℤ) + (l : ℤ) + 1) ∈ withinBlockSet T n := by
      simp only [withinBlockSet, Set.mem_ofPred_eq, Sum.elim_inr]
      constructor <;> nlinarith
    have hm_ξ := TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := Sum.elim h.innovMk h.noiseMk) hξ_in
    have hm_Z := TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := Sum.elim h.innovMk h.noiseMk) hZ_in
    simp only [Sum.elim_inl, Sum.elim_inr] at hm_ξ hm_Z
    exact hm_ξ.add hm_Z
  · have hξ_ae : ∀ᵐ ω ∂P, ∀ t : ℤ, ξ t ω = h.innovMk t ω :=
      ae_all_iff.mpr fun t ↦ (h.par.innov_iid.memLp t).aemeasurable.ae_eq_mk
    have hZ_ae : ∀ᵐ ω ∂P, ∀ s : ℤ, Z s ω = h.noiseMk s ω :=
      ae_all_iff.mpr fun s ↦ (h.noise_iid.memLp s).aemeasurable.ae_eq_mk
    filter_upwards [hξ_ae, hZ_ae] with ω hωξ hωZ
    ext l
    have hIcc : Finset.Icc 1 0 = ∅ := by decide
    rw [residualVec_apply, h.residual_eq_noise, hIcc, Finset.sum_empty, sub_zero, hωξ, hωZ]

/-- When the additive noise has zero variance ($\sigma_Z^2 = 0$), the full $T$-dimensional
residual blocks $\{\mathbf{R}_n\}_{n \in \mathbb{Z}}$ are mutually independent. -/
theorem IsNoiseCorruptedPAR.iIndepFun_residualVec_of_sigmaZSq_eq_zero {p T : ℕ} {φ : ℕ → ℤ → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P) (hσZ : σZSq = 0) :
    iIndepFun (residualVec T (residual p φ Y)) P := by
  let ξ' : ℤ → Ω → ℝ := fun t ↦ (h.par.innov_iid.memLp t).aemeasurable.mk (ξ t)
  have hξ'_meas : ∀ t : ℤ, Measurable (ξ' t) := fun t ↦
    (h.par.innov_iid.memLp t).aemeasurable.measurable_mk
  have hξ'_ind : iIndepFun ξ' P := by
    refine (iIndepFun_congr ?_).mp h.par.innov_iid.iIndepFun
    intro t
    exact (h.par.innov_iid.memLp t).aemeasurable.ae_eq_mk
  let S_ξ (n : ℤ) : Set ℤ := {t | n * (T : ℤ) + 1 ≤ t ∧ t ≤ (n + 1) * (T : ℤ)}
  have hdisj : Pairwise fun i j : ℤ ↦ Disjoint (S_ξ i) (S_ξ j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro t ht1 ht2
    simp only [Set.mem_ofPred_eq, S_ξ] at ht1 ht2
    have hcases : i + 1 ≤ j ∨ j + 1 ≤ i := by omega
    rcases hcases with h12 | h21 <;> nlinarith
  let approxξ (n : ℤ) (ω : Ω) : EuclideanSpace ℝ (Fin T) :=
    WithLp.toLp 2 fun l : Fin T ↦ ξ' (n * (T : ℤ) + (l : ℤ) + 1) ω
  have hf_meas : ∀ n : ℤ,
      Measurable[TauCeti.Probability.blockSigma ξ' (S_ξ n)] (approxξ n) := by
    intro n
    have htoLp : Measurable (WithLp.toLp 2 : (Fin T → ℝ) → EuclideanSpace ℝ (Fin T)) :=
      WithLp.measurable_toLp 2 (Fin T → ℝ)
    refine htoLp.comp
      (measurable_pi_of_eval
        (mΩ := TauCeti.Probability.blockSigma ξ' (S_ξ n)) fun l ↦ ?_)
    have hl := l.isLt
    have hin : n * (T : ℤ) + (l : ℤ) + 1 ∈ S_ξ n := by
      simp only [Set.mem_ofPred_eq, S_ξ]
      constructor <;> nlinarith
    exact TauCeti.Probability.measurable_blockSigma_of_mem (Z := ξ') hin
  have hind := iIndepFun_of_measurable_blockSigma hξ'_ind hξ'_meas hdisj hf_meas
  have hZ_zero : ∀ s : ℤ, Z s =ᵐ[P] 0 := by
    intro s
    have hsq0 : ∫ ω, (Z s ω) ^ 2 ∂P = 0 := by
      rw [h.noise_iid.integral_sq_eq s, hσZ]
    have hint_sq : Integrable (fun ω ↦ (Z s ω) ^ 2) P := by
      have hsq_eq : (fun ω ↦ (Z s ω) ^ 2) = Z s * Z s := funext fun ω ↦ sq (Z s ω)
      rw [hsq_eq]
      exact (h.noise_iid.memLp s).integrable_mul (h.noise_iid.memLp s)
    have hae_sq : (fun ω ↦ (Z s ω) ^ 2) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg (Z s ω)) hint_sq).mp hsq0
    filter_upwards [hae_sq] with ω hω
    simpa only [Pi.zero_apply, sq_eq_zero_iff] using hω
  have hξ_ae : ∀ᵐ ω ∂P, ∀ t : ℤ, ξ t ω = ξ' t ω :=
    ae_all_iff.mpr fun t ↦ (h.par.innov_iid.memLp t).aemeasurable.ae_eq_mk
  have hZ_ae : ∀ᵐ ω ∂P, ∀ s : ℤ, Z s ω = 0 := ae_all_iff.mpr hZ_zero
  refine (iIndepFun_congr ?_).mp hind
  intro n
  filter_upwards [hξ_ae, hZ_ae] with ω hωξ hωZ
  ext l
  rw [residualVec_apply, h.residual_eq_noise, hωξ, hωZ]
  have hsum0 : ∑ j ∈ Finset.Icc 1 p,
      φ j (n * (T : ℤ) + (l : ℤ) + 1) * Z (n * (T : ℤ) + (l : ℤ) + 1 - (j : ℤ)) ω = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hωZ, mul_zero]
  rw [hsum0, add_zero, sub_zero]

/-- Exact cross-covariance formula between adjacent residual blocks $\mathbf{R}_n$ and
$\mathbf{R}_{n+1}$:
$\mathrm{Cov}((\mathbf{R}_n)_k, (\mathbf{R}_{n+1})_l) =
\sigma_Z^2 \sum_{j=0}^p \phi_j(k + 1) \phi_{j + T + l - k}(l + 1)$.
In particular, when $1 \le p < T$ and $\sigma_Z^2 > 0$, adjacent blocks are generally correlated. -/
theorem IsNoiseCorruptedPAR.cov_residualVec_succ_eq {p T : ℕ} {φ : ℕ → ℤ → ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P) (n : ℤ) (k l : Fin T) :
    cov[fun ω ↦ residualVec T (residual p φ Y) n ω k,
        fun ω ↦ residualVec T (residual p φ Y) (n + 1) ω l; P] =
      σZSq * ∑ j ∈ Finset.Icc (0 : ℤ) (p : ℤ),
        extCoeff p φ j ((k : ℤ) + 1) *
          extCoeff p φ (j + (T : ℤ) + (l : ℤ) - (k : ℤ)) ((l : ℤ) + 1) := by
  have _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  let t₁ : ℤ := n * (T : ℤ) + (k : ℤ) + 1
  let t₂ : ℤ := (n + 1) * (T : ℤ) + (l : ℤ) + 1
  have hper1 (j : ℤ) : extCoeff p φ j t₁ = extCoeff p φ j ((k : ℤ) + 1) := by
    have heq : t₁ = ((k : ℤ) + 1) + n * (T : ℤ) := by
      change n * (T : ℤ) + (k : ℤ) + 1 = ((k : ℤ) + 1) + n * (T : ℤ)
      ring
    rw [heq]
    exact h.par.isPeriodicCoeff.extCoeff_add_zsmul j n ((k : ℤ) + 1)
  have hper2 (j : ℤ) : extCoeff p φ j t₂ = extCoeff p φ j ((l : ℤ) + 1) := by
    have heq : t₂ = ((l : ℤ) + 1) + (n + 1) * (T : ℤ) := by
      change (n + 1) * (T : ℤ) + (l : ℤ) + 1 = ((l : ℤ) + 1) + (n + 1) * (T : ℤ)
      ring
    rw [heq]
    exact h.par.isPeriodicCoeff.extCoeff_add_zsmul j (n + 1) ((l : ℤ) + 1)
  have hrep1 :
      (fun ω ↦ residualVec T (residual p φ Y) n ω k) =
        ξ t₁ + ∑ j₁ ∈ Finset.Icc (0 : ℤ) (p : ℤ),
          fun ω ↦ (-extCoeff p φ j₁ ((k : ℤ) + 1)) * Z (t₁ - j₁) ω := by
    ext ω
    rw [residualVec_apply, h.residual_eq_innov_sub_extCoeff t₁ ω, Pi.add_apply, Finset.sum_apply,
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [hper1 j₁, neg_mul]
  have hrep2 :
      (fun ω ↦ residualVec T (residual p φ Y) (n + 1) ω l) =
        ξ t₂ + ∑ j₂ ∈ Finset.Icc (0 : ℤ) (p : ℤ),
          fun ω ↦ (-extCoeff p φ j₂ ((l : ℤ) + 1)) * Z (t₂ - j₂) ω := by
    ext ω
    rw [residualVec_apply, h.residual_eq_innov_sub_extCoeff t₂ ω, Pi.add_apply, Finset.sum_apply,
      sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    rw [hper2 j₂, neg_mul]
  have hL_ξ1 : MemLp (ξ t₁) 2 P := h.par.innov_iid.memLp _
  have hL_ξ2 : MemLp (ξ t₂) 2 P := h.par.innov_iid.memLp _
  have hL_Z1 (j₁ : ℤ) : MemLp (fun ω ↦ (-extCoeff p φ j₁ ((k : ℤ) + 1)) * Z (t₁ - j₁) ω) 2 P :=
    (h.noise_iid.memLp _).const_mul _
  have hL_Z2 (j₂ : ℤ) : MemLp (fun ω ↦ (-extCoeff p φ j₂ ((l : ℤ) + 1)) * Z (t₂ - j₂) ω) 2 P :=
    (h.noise_iid.memLp _).const_mul _
  have hL_S1 :
      MemLp (∑ j₁ ∈ Finset.Icc (0 : ℤ) (p : ℤ),
        fun ω ↦ (-extCoeff p φ j₁ ((k : ℤ) + 1)) * Z (t₁ - j₁) ω) 2 P :=
    memLp_finsetSum' _ fun j₁ _ ↦ hL_Z1 j₁
  have hL_S2 :
      MemLp (∑ j₂ ∈ Finset.Icc (0 : ℤ) (p : ℤ),
        fun ω ↦ (-extCoeff p φ j₂ ((l : ℤ) + 1)) * Z (t₂ - j₂) ω) 2 P :=
    memLp_finsetSum' _ fun j₂ _ ↦ hL_Z2 j₂
  rw [hrep1, hrep2,
    covariance_add_left hL_ξ1 hL_S1 (hL_ξ2.add hL_S2),
    covariance_add_right hL_ξ1 hL_ξ2 hL_S2,
    covariance_add_right hL_S1 hL_ξ2 hL_S2]
  have hξξ : cov[ξ t₁, ξ t₂; P] = 0 := by
    have hk_lt : k.1 < T := k.isLt
    have hne : t₁ ≠ t₂ := by
      change n * (T : ℤ) + (k : ℤ) + 1 ≠ (n + 1) * (T : ℤ) + (l : ℤ) + 1
      nlinarith [l.isLt]
    exact h.par.innov_iid.isWhiteNoise.cov_eq_zero hne
  have hξZ1 :
      cov[ξ t₁, ∑ j₂ ∈ Finset.Icc (0 : ℤ) (p : ℤ),
        fun ω ↦ (-extCoeff p φ j₂ ((l : ℤ) + 1)) * Z (t₂ - j₂) ω; P] = 0 := by
    rw [covariance_sum_right' (fun j₂ _ ↦ hL_Z2 j₂) hL_ξ1]
    refine Finset.sum_eq_zero fun j₂ _ ↦ ?_
    rw [covariance_const_mul_right, h.cov_innov_noise_eq_zero, mul_zero]
  have hξZ2 :
      cov[∑ j₁ ∈ Finset.Icc (0 : ℤ) (p : ℤ),
        fun ω ↦ (-extCoeff p φ j₁ ((k : ℤ) + 1)) * Z (t₁ - j₁) ω, ξ t₂; P] = 0 := by
    rw [covariance_sum_left' (fun j₁ _ ↦ hL_Z1 j₁) hL_ξ2]
    refine Finset.sum_eq_zero fun j₁ _ ↦ ?_
    rw [covariance_const_mul_left, covariance_comm, h.cov_innov_noise_eq_zero, mul_zero]
  rw [hξξ, hξZ1, hξZ2, add_zero, zero_add, zero_add,
    covariance_sum_sum' (fun j₁ _ ↦ hL_Z1 j₁) (fun j₂ _ ↦ hL_Z2 j₂), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j₁ hj₁ ↦ ?_
  simp only [Finset.mem_Icc] at hj₁
  let j₂₀ : ℤ := j₁ + (T : ℤ) + (l : ℤ) - (k : ℤ)
  have hmatch (j₂ : ℤ) : t₁ - j₁ = t₂ - j₂ ↔ j₂ = j₂₀ := by
    change n * (T : ℤ) + (k : ℤ) + 1 - j₁ = (n + 1) * (T : ℤ) + (l : ℤ) + 1 - j₂ ↔
      j₂ = j₁ + (T : ℤ) + (l : ℤ) - (k : ℤ)
    constructor <;> intro h_eq <;> nlinarith
  by_cases hj₂₀ : j₂₀ ∈ Finset.Icc (0 : ℤ) (p : ℤ)
  · rw [Finset.sum_eq_single j₂₀]
    · have heq_t : t₁ - j₁ = t₂ - j₂₀ := (hmatch j₂₀).mpr rfl
      rw [heq_t, covariance_const_mul_left, covariance_const_mul_right,
        covariance_self (h.noise_iid.memLp _).aemeasurable, h.noise_iid.variance_eq]
      ring
    · intro j₂ _ hj₂_ne
      have hne : t₁ - j₁ ≠ t₂ - j₂ := fun heq ↦ hj₂_ne ((hmatch j₂).mp heq)
      rw [covariance_const_mul_left, covariance_const_mul_right,
        h.noise_iid.isWhiteNoise.cov_eq_zero hne, mul_zero, mul_zero]
    · intro hnot
      exact absurd hj₂₀ hnot
  · have hzero :
        ∑ j₂ ∈ Finset.Icc (0 : ℤ) (p : ℤ),
          cov[fun ω ↦ (-extCoeff p φ j₁ ((k : ℤ) + 1)) * Z (t₁ - j₁) ω,
              fun ω ↦ (-extCoeff p φ j₂ ((l : ℤ) + 1)) * Z (t₂ - j₂) ω; P] = 0 := by
      refine Finset.sum_eq_zero fun j₂ hj₂ ↦ ?_
      have hne : t₁ - j₁ ≠ t₂ - j₂ := fun heq ↦ hj₂₀ ((hmatch j₂).mp heq ▸ hj₂)
      rw [covariance_const_mul_left, covariance_const_mul_right,
        h.noise_iid.isWhiteNoise.cov_eq_zero hne, mul_zero, mul_zero]
    have hgt : (p : ℤ) < j₂₀ := by
      have hk_lt : k.1 < T := k.isLt
      simp only [Finset.mem_Icc] at hj₂₀
      omega
    rw [hzero, extCoeff_of_gt p φ hgt, mul_zero, mul_zero]

/-- Uncentered adjacent-block cross-moment $\mathbb{E}[(\mathbf{R}_n)_k (\mathbf{R}_{n+1})_l]$
matching the adjacent cross-covariance formula `cov_residualVec_succ_eq`. -/
theorem IsNoiseCorruptedPAR.integral_residualVec_succ_mul_eq {p T : ℕ} {φ : ℕ → ℤ → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P) (n : ℤ) (k l : Fin T) :
    ∫ ω, residualVec T (residual p φ Y) n ω k *
        residualVec T (residual p φ Y) (n + 1) ω l ∂P =
      σZSq * ∑ j ∈ Finset.Icc (0 : ℤ) (p : ℤ),
        extCoeff p φ j ((k : ℤ) + 1) *
          extCoeff p φ (j + (T : ℤ) + (l : ℤ) - (k : ℤ)) ((l : ℤ) + 1) := by
  have _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hc := covariance_eq_sub (h.memLp_residual (n * (T : ℤ) + (k : ℤ) + 1))
    (h.memLp_residual ((n + 1) * (T : ℤ) + (l : ℤ) + 1))
  have hcov := h.cov_residualVec_succ_eq n k l
  have hn0 := h.integral_residualVec_coord_eq_zero n k
  have hn1 := h.integral_residualVec_coord_eq_zero (n + 1) l
  simp only [residualVec_apply] at hcov hn0 hn1 hc
  rw [hcov, hn0, hn1, mul_zero, sub_zero] at hc
  simpa only [Pi.mul_apply, residualVec_apply] using hc.symm

end ResidualDependenceStructure

end Papers.arxiv_2308_11265
