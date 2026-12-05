module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lennart Binkowski, Gereon Koßmann, Timo
   Ziegler, René Schwonnek, "Elementary Proof of QAOA Convergence", arXiv:2302.04968,
   https://arxiv.org/abs/2302.04968, DOI: https://doi.org/10.1088/1367-2630/ad59bb. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Papers.arxiv_2302_04968.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Papers.arxiv_2302_04968.KatoSplitting
import Papers.arxiv_2302_04968.PerronMixing

/-!
# Global Smooth Top-Eigenprojection Continuation for `H_{lin(B,C)}(t)|_𝒮`

Building on `Papers.arxiv_2302_04968.exists_analytic_eigenprojection_splitting`
(Kato's Theorem II.6.1), this module glues local real-analytic spectral decompositions on `[0, 1]`
when the largest eigenvalue is simple on `[0, 1)`, lifts real-symmetric operators to complex
inner product spaces via complexification, and produces the `C²` top eigenprojection curve `P₁(t)`
for the linearly interpolated QAOA Hamiltonian `H_{lin(B,C)}(t)|_𝒮` (Section III, proof of
Theorem 7 in `arXiv:2302.04968`).

## Main results

* `Papers.arxiv_2302_04968.exists_smooth_top_projection_real`: Global `C^ω` continuation on
  `[0, 1]` of the largest-eigenvalue spectral projection when the largest eigenvalue is simple on
  `[0, 1)`.
* `Papers.arxiv_2302_04968.restrictToSolutionSpace` and
  `Papers.arxiv_2302_04968.liftFromSolutionSpace`: Restriction and lifting of operators
  preserving `solutionSpace P`.
* `Papers.arxiv_2302_04968.exists_smooth_top_projection_for_linearInterp`: Existence of a `C²`
  family of nonzero orthogonal projections `P₁(t)` on `solutionSpace P` tracking the largest
  eigenvalue of `H_{lin(B,C)}(t)|_𝒮`, agreeing with its full eigenspace projection on `[0, 1)`
  (hence almost everywhere on `[0, 1]`), and landing inside `optimalSpace P` at `t = 1`.
-/

public section

noncomputable section

open scoped InnerProductSpace ContDiff
open Set Filter Topology

namespace Papers.arxiv_2302_04968

/-! ### Global smooth continuation of a simple largest eigenvalue on `[0, 1]` -/

section GlobalTopProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Given a complete orthogonal family of nonzero eigenprojections `P_i` of `A` with eigenvalues
`μ_i`, the eigenspace projection onto `ker (A - λ • 1)` is the sum of `P_i` over `μ_i = λ`. -/
private theorem starProjection_ker_eq_sum_of_splitting {n : ℕ}
    {A : E →L[ℝ] E} {μ : Fin n → ℝ} {P : Fin n → E →L[ℝ] E}
    (hP_sa : ∀ i, IsSelfAdjoint (P i))
    (hP_sum : ∑ i, P i = 1)
    (hP_eig : ∀ i, A * P i = μ i • P i)
    (lam : ℝ) :
    let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    (LinearMap.ker (A.toLinearMap - lam • LinearMap.id)).starProjection =
      ∑ i ∈ Finset.univ.filter (fun i ↦ μ i = lam), P i := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  classical
  set K := LinearMap.ker (A.toLinearMap - lam • LinearMap.id)
  set Q := ∑ i ∈ Finset.univ.filter (fun i ↦ μ i = lam), P i
  ext v
  refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
  · rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero]
    change A (Q v) = lam • Q v
    simp only [Q, sum_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hμ : μ i = lam := (Finset.mem_filter.mp hi).2
    have h1 := congrArg (fun X : E →L[ℝ] E ↦ X v) (hP_eig i)
    simpa only [mul_apply_eq_comp, smul_apply, hμ] using h1
  · intro w hw
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero] at hw
    have hAw : A w = lam • w := hw
    have hP_w : ∀ i : Fin n, μ i ≠ lam → P i w = 0 := fun i hne ↦ by
      have h2 : P i (A w) = μ i • P i w := by
        have hPA : P i * A = μ i • P i := by
          have hA_sa : IsSelfAdjoint A := by
            have hA_eq : A = ∑ j, μ j • P j := by
              calc A = A * 1 := (mul_one A).symm
                _ = A * ∑ j, P j := by rw [hP_sum]
                _ = ∑ j, A * P j := Finset.mul_sum _ _ _
                _ = ∑ j, μ j • P j := Finset.sum_congr rfl fun j _ ↦ hP_eig j
            rw [hA_eq, isSelfAdjoint_iff, star_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by
              rw [star_smul, star_trivial (μ j), (hP_sa j).star_eq]
          have hst := congrArg star (hP_eig i)
          rw [star_mul, star_smul, star_trivial (μ i), (hP_sa i).star_eq, hA_sa.star_eq] at hst
          exact hst
        simpa [mul_apply_eq_comp, smul_apply] using congrArg (fun X : E →L[ℝ] E ↦ X w) hPA
      rw [hAw, map_smul] at h2
      have hsub : (μ i - lam) • P i w = 0 := by rw [sub_smul, h2, sub_self]
      exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
    have hQw : Q w = w := by
      conv_rhs => rw [show w = (1 : E →L[ℝ] E) w from rfl, ← hP_sum, sum_apply]
      simp only [Q, sum_apply]
      exact Finset.sum_subset (Finset.filter_subset (fun i ↦ μ i = lam) Finset.univ)
        fun i _ hi ↦ hP_w i (fun heq ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩))
    have hQ_sa : IsSelfAdjoint Q := by
      rw [isSelfAdjoint_iff, star_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (hP_sa i).star_eq
    have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hQ_sa
    rw [inner_sub_right]
    have hinner : ⟪w, Q v⟫_ℝ = ⟪Q w, v⟫_ℝ := (hsym w v).symm
    rw [hinner, hQw, sub_self]

/-- In a complete orthogonal family of nonzero eigenprojections of `A`, every eigenvalue of `A`
equals `μ i` for some `i`, and every `μ i` is an eigenvalue of `A`. -/
private theorem hasEigenvalue_iff_exists_eq_of_splitting {n : ℕ}
    {A : E →L[ℝ] E} {μ : Fin n → ℝ} {P : Fin n → E →L[ℝ] E}
    (hP_sa : ∀ i, IsSelfAdjoint (P i))
    (hP_sum : ∑ i, P i = 1)
    (hP_ne : ∀ i, P i ≠ 0)
    (hP_eig : ∀ i, A * P i = μ i • P i)
    (lam : ℝ) :
    (∃ v : E, v ≠ 0 ∧ A v = lam • v) ↔ ∃ i : Fin n, μ i = lam := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  classical
  constructor
  · rintro ⟨v, hv0, hAv⟩
    by_contra hno
    push Not at hno
    have hQ := starProjection_ker_eq_sum_of_splitting hP_sa hP_sum hP_eig lam
    have hfilt : Finset.univ.filter (fun i ↦ μ i = lam) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun i _ ↦ hno i
    rw [hfilt, Finset.sum_empty] at hQ
    have hmem : v ∈ LinearMap.ker (A.toLinearMap - lam • LinearMap.id) := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        sub_eq_zero]
      exact hAv
    have hvfix := Submodule.starProjection_eq_self_iff.mpr hmem
    have h0 := congrArg (fun X : E →L[ℝ] E ↦ X v) hQ
    rw [hvfix, zero_apply] at h0
    exact hv0 h0
  · rintro ⟨i, rfl⟩
    have hex : ∃ v : E, P i v ≠ 0 := by
      by_contra h
      push Not at h
      exact hP_ne i (ContinuousLinearMap.ext fun v ↦ h v)
    obtain ⟨v, hv⟩ := hex
    refine ⟨P i v, hv, ?_⟩
    simpa [mul_apply_eq_comp, smul_apply] using congrArg (fun X : E →L[ℝ] E ↦ X v) (hP_eig i)

/-- **Global smooth continuation of a simple largest eigenvalue**:
Let `A : ℝ → E →L[ℝ] E` be a real-analytic family of self-adjoint operators on a nonzero
finite-dimensional real inner product space `E`. Suppose that for every `t ∈ [0, 1)`, the
largest eigenvalue `λ_max(t)` of `A t` is simple (`finrank (ker (A t - λ_max(t) • 1)) = 1`).
Then there exist `C^ω` (hence `C²`) functions `lam : ℝ → ℝ` and `P : ℝ → E →L[ℝ] E` on `[0, 1]`
such that `P t` is a nonzero orthogonal projection with `A t * P t = lam t • P t`, `lam t` is
the largest eigenvalue of `A t` for all `t ∈ [0, 1]`, and `P t` equals the full eigenspace
projection onto `ker (A t - lam t • 1)` for all `t ∈ [0, 1)`. -/
theorem exists_smooth_top_projection_real
    (hdim : 0 < Module.finrank ℝ E)
    {A : ℝ → E →L[ℝ] E}
    (hA_ana : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℝ A t)
    (hA_sa : ∀ t, IsSelfAdjoint (A t))
    (hsimple : ∀ t ∈ Ico (0 : ℝ) 1, ∃ lam : ℝ,
      (∃ v : E, v ≠ 0 ∧ A t v = lam • v) ∧
      (∀ ν : ℝ, (∃ v : E, v ≠ 0 ∧ A t v = ν • v) → ν ≤ lam) ∧
      Module.finrank ℝ (LinearMap.ker ((A t).toLinearMap - lam • LinearMap.id)) = 1) :
    let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
    ∃ (lam : ℝ → ℝ) (P : ℝ → E →L[ℝ] E),
      ContDiffOn ℝ ω lam (Icc 0 1) ∧
      ContDiffOn ℝ ω P (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (P t)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, P t * P t = P t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, P t ≠ 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, A t * P t = lam t • P t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∃ v : E, v ≠ 0 ∧ A t v = lam t • v) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ ν : ℝ, (∃ v : E, v ≠ 0 ∧ A t v = ν • v) → ν ≤ lam t) ∧
      (∀ t ∈ Ico (0 : ℝ) 1,
        P t = (LinearMap.ker ((A t).toLinearMap - lam t • LinearMap.id)).starProjection) := by
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have _ := hdim
  classical
  -- Step 1: Local splitting at `t₀ = 1`.
  obtain ⟨r1, hr1_pos, μ1, P1, hμ1_cd, hP1_cd, hP1_sa, hP1_id, hP1_orth, hP1_sum, hP1_ne,
      hP1_eig⟩ :=
    exists_analytic_eigenprojection_splitting (hA_ana 1 ⟨zero_le_one, le_rfl⟩)
      (Filter.Eventually.of_forall hA_sa)
  have huniq_max : ∀ {r : ℝ} {t₀ t : ℝ} {μ : Fin (Module.finrank ℝ E) → ℝ → ℝ}
      {P : Fin (Module.finrank ℝ E) → ℝ → E →L[ℝ] E},
      t ∈ Metric.ball t₀ r → t ∈ Ico (0 : ℝ) 1 →
      (∀ i, IsSelfAdjoint (P i t)) →
      (∀ i, P i t * P i t = P i t) →
      (∀ i j, i ≠ j → P i t * P j t = 0) →
      (∑ i, P i t = 1) →
      (∀ i, P i t ≠ 0) →
      (∀ i, A t * P i t = μ i t • P i t) →
      ∃ i : Fin (Module.finrank ℝ E),
        (∀ j, j ≠ i → μ j t < μ i t) ∧
        (∀ ν, (∃ v : E, v ≠ 0 ∧ A t v = ν • v) → ν ≤ μ i t) ∧
        P i t = (LinearMap.ker ((A t).toLinearMap - μ i t • LinearMap.id)).starProjection := by
    intro r t₀ t μ P _ ht_ico hPsa _ hPorth hPsum hPne hPeig
    obtain ⟨lam, hlam_ev, hlam_max, hlam_fr⟩ := hsimple t ht_ico
    obtain ⟨i, hi⟩ := (hasEigenvalue_iff_exists_eq_of_splitting hPsa hPsum hPne hPeig
      lam).mp hlam_ev
    have hstrict : ∀ j, j ≠ i → μ j t < μ i t := by
      intro j hji
      have hle : μ j t ≤ μ i t := by
        rw [hi]
        exact hlam_max (μ j t) ((hasEigenvalue_iff_exists_eq_of_splitting hPsa hPsum
          hPne hPeig (μ j t)).mpr ⟨j, rfl⟩)
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have hex_i : ∃ u : E, P i t u ≠ 0 := by
        by_contra h; push Not at h; exact hPne i (ContinuousLinearMap.ext h)
      have hex_j : ∃ v : E, P j t v ≠ 0 := by
        by_contra h; push Not at h; exact hPne j (ContinuousLinearMap.ext h)
      obtain ⟨u, hu⟩ := hex_i
      obtain ⟨v, hv⟩ := hex_j
      have hui : P i t u ∈ LinearMap.ker ((A t).toLinearMap - lam • LinearMap.id) := by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          sub_eq_zero, ← hi]
        simpa [mul_apply_eq_comp, smul_apply] using congrArg (fun X : E →L[ℝ] E ↦ X u) (hPeig i)
      have hvj : P j t v ∈ LinearMap.ker ((A t).toLinearMap - lam • LinearMap.id) := by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          sub_eq_zero, ← hi, ← heq]
        simpa [mul_apply_eq_comp, smul_apply] using congrArg (fun X : E →L[ℝ] E ↦ X v) (hPeig j)
      have horth_uv : ⟪P i t u, P j t v⟫_ℝ = 0 := by
        have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hPsa i)
        have h1 : ⟪P i t u, P j t v⟫_ℝ = ⟪u, P i t (P j t v)⟫_ℝ := hsym u (P j t v)
        rw [h1]
        have h0 := congrArg (fun X : E →L[ℝ] E ↦ X v) (hPorth i j hji.symm)
        simp only [mul_apply_eq_comp, zero_apply] at h0
        rw [h0, inner_zero_right]
      have hspan : Submodule.span ℝ {(⟨P i t u, hui⟩ :
          LinearMap.ker ((A t).toLinearMap - lam • LinearMap.id))} = ⊤ := by
        refine Submodule.eq_top_of_finrank_eq ?_
        rw [finrank_span_singleton (fun h ↦ hu (congrArg Subtype.val h)), hlam_fr]
      have hv_mem : (⟨P j t v, hvj⟩ :
          LinearMap.ker ((A t).toLinearMap - lam • LinearMap.id)) ∈
          Submodule.span ℝ {(⟨P i t u, hui⟩ :
            LinearMap.ker ((A t).toLinearMap - lam • LinearMap.id))} := by
        rw [hspan]; trivial
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv_mem
      have hceq : c • P i t u = P j t v := congrArg Subtype.val hc
      have h0 : ‖P j t v‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, ← hceq, inner_smul_left, RCLike.conj_to_real, hceq,
          horth_uv, mul_zero]
      exact hv (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
    have hproj : P i t =
        (LinearMap.ker ((A t).toLinearMap - μ i t • LinearMap.id)).starProjection := by
      rw [starProjection_ker_eq_sum_of_splitting hPsa hPsum hPeig (μ i t)]
      have hfilt : Finset.univ.filter (fun j ↦ μ j t = μ i t) = {i} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h ↦ by by_contra hne; exact (hstrict j hne).ne h, fun h ↦ by rw [h]⟩
      rw [hfilt, Finset.sum_singleton]
    exact ⟨i, hstrict, fun ν hν ↦ hi ▸ hlam_max ν hν, hproj⟩
  -- Step 2: Connectedness on `Ioo a 1` where `a := max 0 (1 - r1)` picks a single branch `i₀`.
  let a : ℝ := max 0 (1 - r1)
  have ha_lt : a < 1 := max_lt zero_lt_one (by linarith)
  have hI_sub_ball : Ioo a 1 ⊆ Metric.ball (1 : ℝ) r1 := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have ha1 : 1 - r1 ≤ a := le_max_right _ _
    constructor <;> linarith [ht.1, ht.2]
  have hI_sub_ico : Ioo a 1 ⊆ Ico (0 : ℝ) 1 := fun t ht ↦
    ⟨(le_max_left 0 (1 - r1)).trans ht.1.le, ht.2⟩
  let tmid : ℝ := (a + 1) / 2
  have htmid_mem : tmid ∈ Ioo a 1 := ⟨by simp only [tmid]; linarith, by simp only [tmid]; linarith⟩
  obtain ⟨i₀, hi₀_strict, _, _⟩ := huniq_max (hI_sub_ball htmid_mem) (hI_sub_ico htmid_mem)
    (hP1_sa tmid (hI_sub_ball htmid_mem)) (hP1_id tmid (hI_sub_ball htmid_mem))
    (hP1_orth tmid (hI_sub_ball htmid_mem)) (hP1_sum tmid (hI_sub_ball htmid_mem))
    (hP1_ne tmid (hI_sub_ball htmid_mem)) (hP1_eig tmid (hI_sub_ball htmid_mem))
  let U : Fin (Module.finrank ℝ E) → Set ℝ :=
    fun i ↦ {t ∈ Ioo a 1 | ∀ j, j ≠ i → μ1 j t < μ1 i t}
  have hU_open : ∀ i, IsOpen (U i) := fun i ↦ by
    have hU_eq : U i = Ioo a 1 ∩ ⋂ (j : Fin (Module.finrank ℝ E)) (_ : j ≠ i),
        {t ∈ Metric.ball (1 : ℝ) r1 | μ1 j t < μ1 i t} := by
      ext t
      simp only [U, mem_ofPred_eq, mem_inter_iff, mem_iInter]
      exact ⟨fun ⟨ht, h⟩ ↦ ⟨ht, fun j hj ↦ ⟨hI_sub_ball ht, h j hj⟩⟩,
        fun ⟨ht, h⟩ ↦ ⟨ht, fun j hj ↦ (h j hj).2⟩⟩
    rw [hU_eq]
    refine isOpen_Ioo.inter (isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun _ ↦ ?_)
    have hcont : ContinuousOn (fun t ↦ μ1 i t - μ1 j t) (Metric.ball (1 : ℝ) r1) :=
      (hμ1_cd i).continuousOn.sub (hμ1_cd j).continuousOn
    have heq : {t ∈ Metric.ball (1 : ℝ) r1 | μ1 j t < μ1 i t} =
        Metric.ball (1 : ℝ) r1 ∩ (fun t ↦ μ1 i t - μ1 j t) ⁻¹' Ioi 0 := by
      ext t; simp [sub_pos]
    rw [heq]
    exact hcont.isOpen_inter_preimage Metric.isOpen_ball isOpen_Ioi
  have hI_cover : Ioo a 1 ⊆ U i₀ ∪ ⋃ (j : Fin (Module.finrank ℝ E)) (_ : j ≠ i₀), U j := by
    intro t ht
    obtain ⟨i, hi, _, _⟩ := huniq_max (hI_sub_ball ht) (hI_sub_ico ht)
      (hP1_sa t (hI_sub_ball ht)) (hP1_id t (hI_sub_ball ht))
      (hP1_orth t (hI_sub_ball ht)) (hP1_sum t (hI_sub_ball ht))
      (hP1_ne t (hI_sub_ball ht)) (hP1_eig t (hI_sub_ball ht))
    by_cases h : i = i₀
    · exact Or.inl ⟨ht, h ▸ hi⟩
    · exact Or.inr (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨h, ⟨ht, hi⟩⟩⟩)
  have hdisj : Disjoint (U i₀) (⋃ (j : Fin (Module.finrank ℝ E)) (_ : j ≠ i₀), U j) := by
    rw [Set.disjoint_left]
    intro t ht1 ht2
    obtain ⟨j, hj⟩ := mem_iUnion.mp ht2
    obtain ⟨hne, htj⟩ := mem_iUnion.mp hj
    exact lt_asymm (ht1.2 j hne) (htj.2 i₀ hne.symm)
  have hI_sub_Ui0 : Ioo a 1 ⊆ U i₀ := by
    have hopen_rest : IsOpen (⋃ (j : Fin (Module.finrank ℝ E)) (_ : j ≠ i₀), U j) :=
      isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ hU_open j
    exact isPreconnected_Ioo.subset_left_of_subset_union (hU_open i₀) hopen_rest hdisj hI_cover
      ⟨tmid, htmid_mem, htmid_mem, hi₀_strict⟩
  -- Step 3: Define global `lam` and `P` on `[0, 1]`.
  let lam : ℝ → ℝ := fun t ↦
    if ht : t ∈ Ico (0 : ℝ) 1 then (hsimple t ht).choose else μ1 i₀ t
  let P : ℝ → E →L[ℝ] E := fun t ↦
    if t < 1 then (LinearMap.ker ((A t).toLinearMap - lam t • LinearMap.id)).starProjection
    else P1 i₀ t
  have hlam_ico : ∀ t (ht : t ∈ Ico (0 : ℝ) 1),
      (∃ v : E, v ≠ 0 ∧ A t v = lam t • v) ∧
      (∀ ν : ℝ, (∃ v : E, v ≠ 0 ∧ A t v = ν • v) → ν ≤ lam t) := fun t ht ↦ by
    simp only [lam, ht, ↓reduceDIte]
    exact ⟨(hsimple t ht).choose_spec.1, (hsimple t ht).choose_spec.2.1⟩
  have hagree_right : ∀ t ∈ Ioc a 1, lam t = μ1 i₀ t ∧ P t = P1 i₀ t := by
    intro t ht
    by_cases ht1 : t = 1
    · subst ht1
      simp [lam, P]
    · have ht_oo : t ∈ Ioo a 1 := ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
      have ht_ico : t ∈ Ico (0 : ℝ) 1 := hI_sub_ico ht_oo
      have ht_ball : t ∈ Metric.ball (1 : ℝ) r1 := hI_sub_ball ht_oo
      have hi0_s : ∀ j, j ≠ i₀ → μ1 j t < μ1 i₀ t := (hI_sub_Ui0 ht_oo).2
      have hlam_eq : lam t = μ1 i₀ t := by
        have h1 : μ1 i₀ t ≤ lam t := (hlam_ico t ht_ico).2 (μ1 i₀ t)
          ((hasEigenvalue_iff_exists_eq_of_splitting (hP1_sa t ht_ball)
            (hP1_sum t ht_ball) (hP1_ne t ht_ball) (hP1_eig t ht_ball)
            (μ1 i₀ t)).mpr ⟨i₀, rfl⟩)
        obtain ⟨j, hj⟩ := (hasEigenvalue_iff_exists_eq_of_splitting (hP1_sa t ht_ball)
          (hP1_sum t ht_ball) (hP1_ne t ht_ball)
          (hP1_eig t ht_ball) (lam t)).mp (hlam_ico t ht_ico).1
        have h2 : lam t ≤ μ1 i₀ t := by
          rw [← hj]
          by_cases hji : j = i₀
          · rw [hji]
          · exact (hi0_s j hji).le
        exact le_antisymm h2 h1
      have hP_eq : P t = P1 i₀ t := by
        simp only [P, ht_oo.2, ↓reduceIte, hlam_eq]
        rw [starProjection_ker_eq_sum_of_splitting (hP1_sa t ht_ball)
          (hP1_sum t ht_ball) (hP1_eig t ht_ball) (μ1 i₀ t)]
        have hfilt : Finset.univ.filter (fun j ↦ μ1 j t = μ1 i₀ t) = {i₀} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h ↦ by by_contra hne; exact (hi0_s j hne).ne h, fun h ↦ by rw [h]⟩
        rw [hfilt, Finset.sum_singleton]
      exact ⟨hlam_eq, hP_eq⟩
  -- Step 4: Smoothness of `lam` and `P` at every `t ∈ [0, 1]`.
  have hlocal_smooth : ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffWithinAt ℝ ω lam (Icc 0 1) t ∧ ContDiffWithinAt ℝ ω P (Icc 0 1) t := by
    intro t ht
    by_cases ht1 : t = 1
    · subst ht1
      have hmem : Ioc a 1 ∈ 𝓝[Icc (0 : ℝ) 1] (1 : ℝ) := by
        rw [mem_nhdsWithin]
        refine ⟨Ioi a, isOpen_Ioi, ha_lt, fun s hs ↦ ⟨hs.1, hs.2.2⟩⟩
      have h1_ball : (1 : ℝ) ∈ Metric.ball (1 : ℝ) r1 := Metric.mem_ball_self hr1_pos
      have hμ_cd : ContDiffWithinAt ℝ ω (μ1 i₀) (Icc 0 1) 1 :=
        ((hμ1_cd i₀).contDiffAt (Metric.isOpen_ball.mem_nhds h1_ball)).contDiffWithinAt
      have hP_cd : ContDiffWithinAt ℝ ω (P1 i₀) (Icc 0 1) 1 :=
        ((hP1_cd i₀).contDiffAt (Metric.isOpen_ball.mem_nhds h1_ball)).contDiffWithinAt
      exact ⟨hμ_cd.congr_of_eventuallyEq (Filter.eventually_of_mem hmem fun s hs ↦
          (hagree_right s hs).1) (hagree_right 1 ⟨ha_lt, le_rfl⟩).1,
        hP_cd.congr_of_eventuallyEq (Filter.eventually_of_mem hmem fun s hs ↦
          (hagree_right s hs).2) (hagree_right 1 ⟨ha_lt, le_rfl⟩).2⟩
    · have ht_ico : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
      obtain ⟨rt, hrt_pos, μt, Pt, hμt_cd, hPt_cd, hPt_sa, hPt_id, hPt_orth, hPt_sum, hPt_ne,
        hPt_eig⟩ := exists_analytic_eigenprojection_splitting (hA_ana t ht)
          (Filter.Eventually.of_forall hA_sa)
      obtain ⟨j₀, hj₀_strict, _, _⟩ := huniq_max (Metric.mem_ball_self hrt_pos) ht_ico
        (hPt_sa t (Metric.mem_ball_self hrt_pos)) (hPt_id t (Metric.mem_ball_self hrt_pos))
        (hPt_orth t (Metric.mem_ball_self hrt_pos)) (hPt_sum t (Metric.mem_ball_self hrt_pos))
        (hPt_ne t (Metric.mem_ball_self hrt_pos)) (hPt_eig t (Metric.mem_ball_self hrt_pos))
      have hopen_gt : ∀ᶠ s in 𝓝 t, s ∈ Metric.ball t rt ∧ s < 1 ∧
          ∀ j, j ≠ j₀ → μt j s < μt j₀ s := by
        have hball : ∀ᶠ s in 𝓝 t, s ∈ Metric.ball t rt := Metric.ball_mem_nhds t hrt_pos
        have hlt1 : ∀ᶠ s in 𝓝 t, s < 1 := gt_mem_nhds ht_ico.2
        have hall_j : ∀ᶠ s in 𝓝 t, ∀ j, j ≠ j₀ → μt j s < μt j₀ s := by
          rw [Filter.eventually_all]
          intro j
          by_cases hjj : j = j₀
          · exact Filter.Eventually.of_forall fun _ h ↦ (h hjj).elim
          · have hcont : ContinuousAt (fun s ↦ μt j₀ s - μt j s) t :=
              ((hμt_cd j₀).continuousOn.continuousAt
                (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrt_pos))).sub
              ((hμt_cd j).continuousOn.continuousAt
                (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrt_pos)))
            have hpos : 0 < μt j₀ t - μt j t := sub_pos.mpr (hj₀_strict j hjj)
            filter_upwards [hcont.eventually (lt_mem_nhds hpos)] with s hs _
            linarith
        exact hball.and (hlt1.and hall_j)
      have hagree_t : ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] t, lam s = μt j₀ s ∧ P s = Pt j₀ s := by
        filter_upwards [nhdsWithin_le_nhds hopen_gt, self_mem_nhdsWithin] with s
          ⟨hs_b, hs_lt, hs_s⟩ hs_icc
        have hs_ico : s ∈ Ico (0 : ℝ) 1 := ⟨hs_icc.1, hs_lt⟩
        have hlam_eq : lam s = μt j₀ s := by
          have h1 : μt j₀ s ≤ lam s := (hlam_ico s hs_ico).2 (μt j₀ s)
            ((hasEigenvalue_iff_exists_eq_of_splitting (hPt_sa s hs_b)
              (hPt_sum s hs_b) (hPt_ne s hs_b) (hPt_eig s hs_b)
              (μt j₀ s)).mpr ⟨j₀, rfl⟩)
          obtain ⟨j, hj⟩ := (hasEigenvalue_iff_exists_eq_of_splitting (hPt_sa s hs_b)
            (hPt_sum s hs_b) (hPt_ne s hs_b) (hPt_eig s hs_b)
            (lam s)).mp (hlam_ico s hs_ico).1
          have h2 : lam s ≤ μt j₀ s := by
            rw [← hj]
            by_cases hjj : j = j₀
            · rw [hjj]
            · exact (hs_s j hjj).le
          exact le_antisymm h2 h1
        have hP_eq : P s = Pt j₀ s := by
          simp only [P, hs_lt, ↓reduceIte, hlam_eq]
          rw [starProjection_ker_eq_sum_of_splitting (hPt_sa s hs_b)
            (hPt_sum s hs_b) (hPt_eig s hs_b) (μt j₀ s)]
          have hfilt : Finset.univ.filter (fun j ↦ μt j s = μt j₀ s) = {j₀} := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            exact ⟨fun h ↦ by by_contra hne; exact (hs_s j hne).ne h, fun h ↦ by rw [h]⟩
          rw [hfilt, Finset.sum_singleton]
        exact ⟨hlam_eq, hP_eq⟩
      have hμ_cd : ContDiffWithinAt ℝ ω (μt j₀) (Icc 0 1) t :=
        ((hμt_cd j₀).contDiffAt (Metric.isOpen_ball.mem_nhds
          (Metric.mem_ball_self hrt_pos))).contDiffWithinAt
      have hP_cd : ContDiffWithinAt ℝ ω (Pt j₀) (Icc 0 1) t :=
        ((hPt_cd j₀).contDiffAt (Metric.isOpen_ball.mem_nhds
          (Metric.mem_ball_self hrt_pos))).contDiffWithinAt
      have hself : lam t = μt j₀ t ∧ P t = Pt j₀ t := hagree_t.self_of_nhdsWithin ht
      exact ⟨hμ_cd.congr_of_eventuallyEq (hagree_t.mono fun _ h ↦ h.1) hself.1,
        hP_cd.congr_of_eventuallyEq (hagree_t.mono fun _ h ↦ h.2) hself.2⟩
  -- Step 5: Verify all properties on `[0, 1]`.
  have h1_ball : (1 : ℝ) ∈ Metric.ball (1 : ℝ) r1 := Metric.mem_ball_self hr1_pos
  have hlam1_max : ∀ ν : ℝ, (∃ v : E, v ≠ 0 ∧ A 1 v = ν • v) → ν ≤ lam 1 := by
    intro ν hν
    rw [(hagree_right 1 ⟨ha_lt, le_rfl⟩).1]
    obtain ⟨j, hj⟩ := (hasEigenvalue_iff_exists_eq_of_splitting (hP1_sa 1 h1_ball)
      (hP1_sum 1 h1_ball) (hP1_ne 1 h1_ball) (hP1_eig 1 h1_ball) ν).mp hν
    rw [← hj]
    have hcont_j : ContinuousWithinAt (μ1 j) (Ioo a 1) 1 :=
      ((hμ1_cd j).continuousOn.continuousAt
        (Metric.isOpen_ball.mem_nhds h1_ball)).continuousWithinAt
    have hcont_i : ContinuousWithinAt (μ1 i₀) (Ioo a 1) 1 :=
      ((hμ1_cd i₀).continuousOn.continuousAt
        (Metric.isOpen_ball.mem_nhds h1_ball)).continuousWithinAt
    have _ : (𝓝[Ioo a 1] (1 : ℝ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo ha_lt.ne]; exact ⟨ha_lt.le, le_rfl⟩)
    exact le_of_tendsto_of_tendsto hcont_j hcont_i
      (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦ by
        by_cases hji : j = i₀
        · rw [hji]
        · exact ((hI_sub_Ui0 hs).2 j hji).le)
  refine ⟨lam, P, fun t ht ↦ (hlocal_smooth t ht).1, fun t ht ↦ (hlocal_smooth t ht).2,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    by_cases ht1 : t < 1
    · simp only [P, ht1, ↓reduceIte]
      exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
        (Submodule.starProjection_isSymmetric _)
    · have heq : t = 1 := le_antisymm ht.2 (not_lt.mp ht1)
      subst heq
      rw [(hagree_right 1 ⟨ha_lt, le_rfl⟩).2]
      exact hP1_sa 1 h1_ball i₀
  · intro t ht
    by_cases ht1 : t < 1
    · simp only [P, ht1, ↓reduceIte]
      ext x; simp [mul_apply_eq_comp, Submodule.starProjection_eq_self_iff]
    · have heq : t = 1 := le_antisymm ht.2 (not_lt.mp ht1)
      subst heq
      rw [(hagree_right 1 ⟨ha_lt, le_rfl⟩).2]
      exact hP1_id 1 h1_ball i₀
  · intro t ht
    by_cases ht1 : t < 1
    · simp only [P, ht1, ↓reduceIte]
      obtain ⟨v, hv0, hAv⟩ := (hlam_ico t ⟨ht.1, ht1⟩).1
      intro h0
      have hmem : v ∈ LinearMap.ker ((A t).toLinearMap - lam t • LinearMap.id) := by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
          sub_eq_zero]
        exact hAv
      have h1 := congrArg (fun X : E →L[ℝ] E ↦ X v) h0
      rw [Submodule.starProjection_eq_self_iff.mpr hmem, zero_apply] at h1
      exact hv0 h1
    · have heq : t = 1 := le_antisymm ht.2 (not_lt.mp ht1)
      subst heq
      rw [(hagree_right 1 ⟨ha_lt, le_rfl⟩).2]
      exact hP1_ne 1 h1_ball i₀
  · intro t ht
    by_cases ht1 : t < 1
    · simp only [P, ht1, ↓reduceIte]
      ext v
      have hmem := Submodule.starProjection_apply_mem
        (LinearMap.ker ((A t).toLinearMap - lam t • LinearMap.id)) v
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        sub_eq_zero] at hmem
      exact hmem
    · have heq : t = 1 := le_antisymm ht.2 (not_lt.mp ht1)
      subst heq
      rw [(hagree_right 1 ⟨ha_lt, le_rfl⟩).1, (hagree_right 1 ⟨ha_lt, le_rfl⟩).2]
      exact hP1_eig 1 h1_ball i₀
  · intro t ht
    by_cases ht1 : t < 1
    · exact (hlam_ico t ⟨ht.1, ht1⟩).1
    · have heq : t = 1 := le_antisymm ht.2 (not_lt.mp ht1)
      subst heq
      rw [(hagree_right 1 ⟨ha_lt, le_rfl⟩).1]
      exact (hasEigenvalue_iff_exists_eq_of_splitting (hP1_sa 1 h1_ball)
        (hP1_sum 1 h1_ball) (hP1_ne 1 h1_ball) (hP1_eig 1 h1_ball) (μ1 i₀ 1)).mpr ⟨i₀, rfl⟩
  · intro t ht
    by_cases ht1 : t < 1
    · exact (hlam_ico t ⟨ht.1, ht1⟩).2
    · have heq : t = 1 := le_antisymm ht.2 (not_lt.mp ht1)
      subst heq
      exact hlam1_max
  · intro t ht
    simp only [P, ht.2, ↓reduceIte]

end GlobalTopProjection

/-! ### Complexification of real operators on `EuclideanSpace ℝ ι` -/

section Complexification

variable {ι : Type*} [Fintype ι]

private def reVec : EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℝ ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (fun i ↦ (v i).re)
      map_add' := fun _ _ ↦ by ext i; simp
      map_smul' := fun _ _ ↦ by ext i; simp }

private def imVec : EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℝ ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2 (fun i ↦ (v i).im)
      map_add' := fun _ _ ↦ by ext i; simp
      map_smul' := fun _ _ ↦ by ext i; simp }

private def ofRealVec : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℂ ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun i ↦ (x i : ℂ))
      map_add' := fun _ _ ↦ by ext i; simp
      map_smul' := fun _ _ ↦ by ext i; simp }

private theorem reVec_apply (v : EuclideanSpace ℂ ι) (i : ι) : reVec v i = (v i).re := rfl
private theorem imVec_apply (v : EuclideanSpace ℂ ι) (i : ι) : imVec v i = (v i).im := rfl
private theorem ofRealVec_apply (x : EuclideanSpace ℝ ι) (i : ι) : ofRealVec x i = (x i : ℂ) := rfl

private theorem reVec_ofRealVec (x : EuclideanSpace ℝ ι) : reVec (ofRealVec x) = x := by
  ext i; simp [reVec_apply, ofRealVec_apply]

private theorem imVec_ofRealVec (x : EuclideanSpace ℝ ι) : imVec (ofRealVec x) = 0 := by
  ext i; simp [imVec_apply, ofRealVec_apply]

private theorem reVec_I_smul_ofRealVec (x : EuclideanSpace ℝ ι) :
    reVec (Complex.I • ofRealVec x) = 0 := by
  ext i; simp [reVec_apply, ofRealVec_apply]

private theorem imVec_I_smul_ofRealVec (x : EuclideanSpace ℝ ι) :
    imVec (Complex.I • ofRealVec x) = x := by
  ext i; simp [imVec_apply, ofRealVec_apply]

private theorem eq_ofRealVec_add_I_smul (v : EuclideanSpace ℂ ι) :
    v = ofRealVec (reVec v) + Complex.I • ofRealVec (imVec v) := by
  ext i
  apply Complex.ext <;> simp [ofRealVec_apply, reVec_apply, imVec_apply]

private theorem inner_ofRealVec (x y : EuclideanSpace ℝ ι) :
    ⟪ofRealVec x, ofRealVec y⟫_ℂ = (⟪x, y⟫_ℝ : ℂ) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, RCLike.star_def,
    ofRealVec_apply, Complex.conj_ofReal, Complex.ofReal_sum, Complex.ofReal_mul]
  rfl

private def complexifyOpFun (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ ofRealVec (A (reVec v)) + Complex.I • ofRealVec (A (imVec v))
      map_add' := fun u v ↦ by
        simp only [map_add, smul_add]
        abel
      map_smul' := fun c v ↦ by
        have hre : reVec (c • v) = c.re • reVec v - c.im • imVec v := by
          ext i; simp [reVec_apply, imVec_apply, Complex.mul_re]
        have him : imVec (c • v) = c.re • imVec v + c.im • reVec v := by
          ext i; simp [reVec_apply, imVec_apply, Complex.mul_im]
        rw [hre, him, map_sub, map_add, map_smul, map_smul, map_smul, map_smul,
          map_sub, map_add, map_smul, map_smul, map_smul, map_smul]
        ext i
        apply Complex.ext
        · simp [ofRealVec_apply, Complex.mul_re]; ring
        · simp [ofRealVec_apply, Complex.mul_im]; ring }

private def complexifyOp :
    (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) →L[ℝ]
      (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :=
  LinearMap.toContinuousLinearMap
    { toFun := complexifyOpFun
      map_add' := fun A B ↦ by
        ext v i
        change (ofRealVec ((A + B) (reVec v)) + Complex.I • ofRealVec ((A + B) (imVec v))) i =
          (ofRealVec (A (reVec v)) + Complex.I • ofRealVec (A (imVec v)) +
            (ofRealVec (B (reVec v)) + Complex.I • ofRealVec (B (imVec v)))) i
        simp only [add_apply, map_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      map_smul' := fun r A ↦ by
        ext v i
        change (ofRealVec ((r • A) (reVec v)) + Complex.I • ofRealVec ((r • A) (imVec v))) i =
          (r • (ofRealVec (A (reVec v)) + Complex.I • ofRealVec (A (imVec v)))) i
        simp only [smul_apply, map_smul, PiLp.add_apply, PiLp.smul_apply, ofRealVec_apply,
          Complex.real_smul, smul_eq_mul]
        ring }

private theorem complexifyOp_apply (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (v : EuclideanSpace ℂ ι) :
    complexifyOp A v = ofRealVec (A (reVec v)) + Complex.I • ofRealVec (A (imVec v)) := rfl

private theorem complexifyOp_ofRealVec (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) :
    complexifyOp A (ofRealVec x) = ofRealVec (A x) := by
  rw [complexifyOp_apply, reVec_ofRealVec, imVec_ofRealVec, map_zero, map_zero, smul_zero, add_zero]

private theorem complexifyOp_mul (A B : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    complexifyOp (A * B) = complexifyOp A * complexifyOp B := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [complexifyOp_apply, mul_apply_eq_comp, map_add, reVec_ofRealVec,
    reVec_I_smul_ofRealVec, imVec_ofRealVec, imVec_I_smul_ofRealVec, map_zero, smul_zero,
    add_zero, zero_add]

private theorem complexifyOp_isSelfAdjoint {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hA : IsSelfAdjoint A) : IsSelfAdjoint (complexifyOp A) := by
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  change ⟪complexifyOp A u, v⟫_ℂ = ⟪u, complexifyOp A v⟫_ℂ
  conv_lhs => rw [eq_ofRealVec_add_I_smul u, eq_ofRealVec_add_I_smul v]
  conv_rhs => rw [eq_ofRealVec_add_I_smul u, eq_ofRealVec_add_I_smul v]
  simp only [map_add, map_smul, complexifyOp_ofRealVec, inner_add_left, inner_add_right,
    inner_smul_left, inner_smul_right, inner_ofRealVec]
  have h1 : ⟪A (reVec u), reVec v⟫_ℝ = ⟪reVec u, A (reVec v)⟫_ℝ := hsym (reVec u) (reVec v)
  have h2 : ⟪A (reVec u), imVec v⟫_ℝ = ⟪reVec u, A (imVec v)⟫_ℝ := hsym (reVec u) (imVec v)
  have h3 : ⟪A (imVec u), reVec v⟫_ℝ = ⟪imVec u, A (reVec v)⟫_ℝ := hsym (imVec u) (reVec v)
  have h4 : ⟪A (imVec u), imVec v⟫_ℝ = ⟪imVec u, A (imVec v)⟫_ℝ := hsym (imVec u) (imVec v)
  rw [h1, h2, h3, h4]

private theorem complexifyOp_smul_real (r : ℝ)
    (A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    complexifyOp (r • A) = (r : ℂ) • complexifyOp A := by
  ext v i
  simp only [complexifyOp_apply, smul_apply, map_smul, PiLp.add_apply, PiLp.smul_apply,
    ofRealVec_apply, smul_eq_mul]
  apply Complex.ext <;> simp

private theorem complexifyOp_starProjection_ker
    {A : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} (lam : ℝ) :
    complexifyOp ((LinearMap.ker (A.toLinearMap - lam • LinearMap.id)).starProjection) =
      (LinearMap.ker ((complexifyOp A).toLinearMap - (lam : ℂ) • LinearMap.id)).starProjection := by
  set KR := LinearMap.ker (A.toLinearMap - lam • LinearMap.id)
  set KC := LinearMap.ker ((complexifyOp A).toLinearMap - (lam : ℂ) • LinearMap.id)
  have hmem_iff : ∀ v : EuclideanSpace ℂ ι, v ∈ KC ↔ reVec v ∈ KR ∧ imVec v ∈ KR := fun v ↦ by
    simp only [KC, KR, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, sub_eq_zero]
    change complexifyOp A v = (lam : ℂ) • v ↔
      A (reVec v) = lam • reVec v ∧ A (imVec v) = lam • imVec v
    constructor
    · intro h
      have hre := congrArg reVec h
      have him := congrArg imVec h
      rw [complexifyOp_apply, map_add, reVec_ofRealVec, reVec_I_smul_ofRealVec, add_zero] at hre
      rw [complexifyOp_apply, map_add, imVec_ofRealVec, imVec_I_smul_ofRealVec, zero_add] at him
      have hsr : reVec ((lam : ℂ) • v) = lam • reVec v := by ext i; simp [reVec_apply]
      have hsi : imVec ((lam : ℂ) • v) = lam • imVec v := by ext i; simp [imVec_apply]
      exact ⟨hre.trans hsr, him.trans hsi⟩
    · rintro ⟨h1, h2⟩
      rw [complexifyOp_apply, h1, h2, map_smul, map_smul]
      conv_rhs => rw [eq_ofRealVec_add_I_smul v]
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, ofRealVec_apply, Complex.real_smul, smul_eq_mul]
      ring
  apply ContinuousLinearMap.ext
  intro v
  symm
  refine Submodule.eq_starProjection_of_mem_orthogonal (K := KC) ?_ ?_
  · rw [hmem_iff, complexifyOp_apply, map_add, map_add, reVec_ofRealVec, reVec_I_smul_ofRealVec,
      imVec_ofRealVec, imVec_I_smul_ofRealVec, add_zero, zero_add]
    exact ⟨Submodule.starProjection_apply_mem KR _, Submodule.starProjection_apply_mem KR _⟩
  · intro w hw
    obtain ⟨hw1, hw2⟩ := (hmem_iff w).mp hw
    have hQ_sa : IsSelfAdjoint (complexifyOp KR.starProjection) :=
      complexifyOp_isSelfAdjoint (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
        (Submodule.starProjection_isSymmetric KR))
    have hQw : complexifyOp KR.starProjection w = w := by
      rw [complexifyOp_apply, Submodule.starProjection_eq_self_iff.mpr hw1,
        Submodule.starProjection_eq_self_iff.mpr hw2, ← eq_ofRealVec_add_I_smul w]
    have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hQ_sa
    rw [inner_sub_right]
    have hinner : ⟪w, complexifyOp KR.starProjection v⟫_ℂ =
        ⟪complexifyOp KR.starProjection w, v⟫_ℂ := (hsym w v).symm
    rw [hinner, hQw, sub_self]

end Complexification

/-! ### Restriction/lifting on `solutionSpace P` and smooth top projection for `H_{lin(B,C)}` -/

section LinearInterpPerturbation

variable {N : ℕ}

/-- Restriction of a bounded operator on `QubitSpace N` to `solutionSpace P`, defined as
`π_𝒮 ∘ A ∘ ι_𝒮`. When `A` leaves `solutionSpace P` invariant,
`(restrictToSolutionSpace P A x : QubitSpace N) = A x`. -/
def restrictToSolutionSpace (P : CombinatorialOptProblem N)
    (A : QubitSpace N →L[ℂ] QubitSpace N) :
    solutionSpace P →L[ℂ] solutionSpace P :=
  (solutionSpace P).orthogonalProjectionOnto.comp (A.comp (solutionSpace P).subtypeL)

/-- Lifting an operator on `solutionSpace P` back to `QubitSpace N` (extended by `0` on
`(solutionSpace P)ᗮ`), defined as `ι_𝒮 ∘ B ∘ π_𝒮`. -/
def liftFromSolutionSpace (P : CombinatorialOptProblem N)
    (B : solutionSpace P →L[ℂ] solutionSpace P) :
    QubitSpace N →L[ℂ] QubitSpace N :=
  (solutionSpace P).subtypeL.comp (B.comp (solutionSpace P).orthogonalProjectionOnto)

/-- Action of `liftFromSolutionSpace P B` on an arbitrary vector `ψ : QubitSpace N`. -/
theorem liftFromSolutionSpace_apply {P : CombinatorialOptProblem N}
    (B : solutionSpace P →L[ℂ] solutionSpace P) (ψ : QubitSpace N) :
    liftFromSolutionSpace P B ψ =
      (B ((solutionSpace P).orthogonalProjectionOnto ψ) : QubitSpace N) := by
  rfl

/-- When `A` leaves `solutionSpace P` invariant, `restrictToSolutionSpace P A` agrees with `A`
on `solutionSpace P`. -/
theorem coe_restrictToSolutionSpace_apply {P : CombinatorialOptProblem N}
    {A : QubitSpace N →L[ℂ] QubitSpace N}
    (hinv : ∀ ψ ∈ solutionSpace P, A ψ ∈ solutionSpace P) (x : solutionSpace P) :
    (restrictToSolutionSpace P A x : QubitSpace N) = A x := by
  simp only [restrictToSolutionSpace, ContinuousLinearMap.comp_apply,
    Submodule.coe_orthogonalProjectionOnto_apply]
  exact Submodule.starProjection_eq_self_iff.mpr (hinv x.1 x.2)

/-- `restrictToSolutionSpace P` preserves self-adjointness on `solutionSpace P`-invariant
operators. -/
theorem isSelfAdjoint_restrictToSolutionSpace {P : CombinatorialOptProblem N}
    {A : QubitSpace N →L[ℂ] QubitSpace N} (hsa : IsSelfAdjoint A)
    (hinv : ∀ ψ ∈ solutionSpace P, A ψ ∈ solutionSpace P) :
    IsSelfAdjoint (restrictToSolutionSpace P A) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa
  intro x y
  change ⟪(restrictToSolutionSpace P A x : QubitSpace N), (y : QubitSpace N)⟫_ℂ =
    ⟪(x : QubitSpace N), (restrictToSolutionSpace P A y : QubitSpace N)⟫_ℂ
  rw [coe_restrictToSolutionSpace_apply hinv x, coe_restrictToSolutionSpace_apply hinv y]
  exact hsym x.1 y.1

/-- `liftFromSolutionSpace P` applied to a vector in `solutionSpace P` coincides with `B`. -/
theorem liftFromSolutionSpace_apply_mem {P : CombinatorialOptProblem N}
    (B : solutionSpace P →L[ℂ] solutionSpace P) (x : solutionSpace P) :
    liftFromSolutionSpace P B x = (B x : QubitSpace N) := by
  change (B ((solutionSpace P).orthogonalProjectionOnto x.1) : QubitSpace N) = (B x : QubitSpace N)
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

/-- `liftFromSolutionSpace P` preserves self-adjointness. -/
theorem isSelfAdjoint_liftFromSolutionSpace {P : CombinatorialOptProblem N}
    {B : solutionSpace P →L[ℂ] solutionSpace P} (hB : IsSelfAdjoint B) :
    IsSelfAdjoint (liftFromSolutionSpace P B) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hB
  intro x y
  set π := (solutionSpace P).orthogonalProjectionOnto
  change ⟪(B (π x) : QubitSpace N), y⟫_ℂ = ⟪x, (B (π y) : QubitSpace N)⟫_ℂ
  have h1 : ⟪(B (π x) : QubitSpace N), y⟫_ℂ =
      ⟪(B (π x) : QubitSpace N), (π y : QubitSpace N)⟫_ℂ := by
    have horth := Submodule.sub_starProjection_mem_orthogonal (K := solutionSpace P) y
    have h0 : ⟪(B (π x) : QubitSpace N), y - (π y : QubitSpace N)⟫_ℂ = 0 :=
      horth (B (π x)) (B (π x)).2
    rw [inner_sub_right] at h0
    exact sub_eq_zero.mp h0
  have h2 : ⟪x, (B (π y) : QubitSpace N)⟫_ℂ =
      ⟪(π x : QubitSpace N), (B (π y) : QubitSpace N)⟫_ℂ := by
    have horth := Submodule.sub_starProjection_mem_orthogonal (K := solutionSpace P) x
    have h0 : ⟪x - (π x : QubitSpace N), (B (π y) : QubitSpace N)⟫_ℂ = 0 :=
      inner_eq_zero_symm.mp (horth (B (π y)) (B (π y)).2)
    rw [inner_sub_left] at h0
    exact sub_eq_zero.mp h0
  rw [h1, h2]
  exact hsym (π x) (π y)

/-- `liftFromSolutionSpace P` preserves multiplication. -/
theorem liftFromSolutionSpace_mul {P : CombinatorialOptProblem N}
    (B₁ B₂ : solutionSpace P →L[ℂ] solutionSpace P) :
    liftFromSolutionSpace P (B₁ * B₂) =
      liftFromSolutionSpace P B₁ * liftFromSolutionSpace P B₂ := by
  apply ContinuousLinearMap.ext
  intro x
  change (B₁ (B₂ ((solutionSpace P).orthogonalProjectionOnto x)) : QubitSpace N) =
    (B₁ ((solutionSpace P).orthogonalProjectionOnto
      (B₂ ((solutionSpace P).orthogonalProjectionOnto x) : QubitSpace N)) : QubitSpace N)
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

/-- Unitary equivalence `EuclideanSpace ℂ P.feasible ≃ₗᵢ[ℂ] solutionSpace P` given by the
feasible computational basis `{|z⟩ : z ∈ S}`. -/
private def feasibleEquiv (P : CombinatorialOptProblem N) [Fintype P.feasible] :
    EuclideanSpace ℂ P.feasible ≃ₗᵢ[ℂ] solutionSpace P :=
  { toFun := fun v ↦ ⟨∑ z : P.feasible, v z • ket z.1,
      Submodule.sum_mem _ fun z _ ↦ Submodule.smul_mem _ _ (ket_mem_solutionSpace z.2)⟩
    map_add' := fun u v ↦ Subtype.ext <| by
      change ∑ z : P.feasible, (u z + v z) • ket z.1 =
        (∑ z : P.feasible, u z • ket z.1) + (∑ z : P.feasible, v z • ket z.1)
      simp only [add_smul, Finset.sum_add_distrib]
    map_smul' := fun c v ↦ Subtype.ext <| by
      change ∑ z : P.feasible, (c * v z) • ket z.1 = c • ∑ z : P.feasible, v z • ket z.1
      simp only [Finset.smul_sum, mul_smul]
    invFun := fun ψ ↦ WithLp.toLp 2 (fun z : P.feasible ↦ ψ.1 z.1)
    left_inv := fun v ↦ by
      ext z
      change (∑ w : P.feasible, v w • ket w.1) z.1 = v z
      rw [← inner_ket_left, inner_sum]
      have hsum : (∑ w : P.feasible, ⟪ket z.1, v w • ket w.1⟫_ℂ) =
          ∑ w : P.feasible, if w = z then v w else 0 := by
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [inner_smul_right, inner_ket_ket]
        by_cases hwz : w = z
        · subst hwz; simp
        · have hne : z.1 ≠ w.1 := fun h ↦ hwz (Subtype.ext h.symm)
          simp [hwz, hne]
      rw [hsum, Finset.sum_ite_eq']
      simp
    right_inv := fun ψ ↦ by
      classical
      apply Subtype.ext
      change ∑ z : P.feasible, ψ.1 z.1 • ket z.1 = ψ.1
      conv_rhs => rw [← sum_inner_ket_smul ψ.1]
      have hsub : ∑ z : P.feasible, ψ.1 z.1 • ket z.1 =
          ∑ w ∈ Finset.univ.filter (· ∈ P.feasible), ψ.1 w • ket w :=
        (Finset.sum_subtype (Finset.univ.filter (· ∈ P.feasible)) (fun _ ↦ by simp)
          (fun w ↦ ψ.1 w • ket w)).symm
      rw [hsub]
      exact Finset.sum_filter_of_ne fun w _ hne ↦ by
        by_contra hnot
        exact hne (by simp [(mem_solutionSpace_iff P ψ.1).mp ψ.2 w hnot])
    norm_map' := fun u ↦ by
      have hsq : ‖(⟨∑ z : P.feasible, u z • ket z.1,
          Submodule.sum_mem _ fun z _ ↦ Submodule.smul_mem _ _ (ket_mem_solutionSpace z.2)⟩ :
          solutionSpace P)‖ ^ 2 = ‖u‖ ^ 2 := by
        rw [← Complex.ofReal_inj]
        have h1 : ⟪∑ z : P.feasible, u z • ket z.1, ∑ w : P.feasible, u w • ket w.1⟫_ℂ =
            ((‖∑ z : P.feasible, u z • ket z.1‖ ^ 2 : ℝ) : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K]; norm_cast
        have h2 : ⟪u, u⟫_ℂ = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K]; norm_cast
        change ((‖∑ z : P.feasible, u z • ket z.1‖ ^ 2 : ℝ) : ℂ) = ((‖u‖ ^ 2 : ℝ) : ℂ)
        rw [← h1, ← h2, sum_inner]
        have hterm : ∀ z : P.feasible,
            ⟪u z • ket z.1, ∑ w : P.feasible, u w • ket w.1⟫_ℂ = star (u z) * u z := fun z ↦ by
          rw [inner_sum]
          have hsum : (∑ w : P.feasible, ⟪u z • ket z.1, u w • ket w.1⟫_ℂ) =
              ∑ w : P.feasible, if w = z then star (u z) * u w else 0 := by
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            rw [inner_smul_left, inner_smul_right, inner_ket_ket]
            by_cases hwz : w = z
            · subst hwz; simp
            · have hne : z.1 ≠ w.1 := fun h ↦ hwz (Subtype.ext h.symm)
              simp [hwz, hne]
          rw [hsum, Finset.sum_ite_eq']
          simp
        simp only [hterm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
        exact Finset.sum_congr rfl fun z _ ↦ mul_comm _ _
      change ‖(⟨∑ z : P.feasible, u z • ket z.1,
        Submodule.sum_mem _ fun z _ ↦ Submodule.smul_mem _ _ (ket_mem_solutionSpace z.2)⟩ :
        solutionSpace P)‖ = ‖u‖
      nlinarith [norm_nonneg u, norm_nonneg (⟨∑ z : P.feasible, u z • ket z.1,
        Submodule.sum_mem _ fun z _ ↦ Submodule.smul_mem _ _ (ket_mem_solutionSpace z.2)⟩ :
        solutionSpace P)] }

private def opOfRealMat {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun z ↦ ∑ w : ι, M z w * x w)
      map_add' := fun x y ↦ by ext z; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by
        ext z
        change (∑ w : ι, M z w * (r * x w)) = r * (∑ w : ι, M z w * x w)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ ↦ by ring }

private theorem opOfRealMat_apply {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) (z : ι) :
    (opOfRealMat M x) z = ∑ w : ι, M z w * x w := rfl

private theorem isSelfAdjoint_opOfRealMat_realPart (P : CombinatorialOptProblem N)
    [Fintype P.feasible] {T : QubitSpace N →L[ℂ] QubitSpace N} (hT : IsSelfAdjoint T) :
    IsSelfAdjoint (opOfRealMat (realPartMatrix (feasibleMatrix P T))) := by
  have hTsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪opOfRealMat (realPartMatrix (feasibleMatrix P T)) x, y⟫_ℝ =
    ⟪x, opOfRealMat (realPartMatrix (feasibleMatrix P T)) y⟫_ℝ
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, star_trivial,
    opOfRealMat_apply, realPartMatrix_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  have hsym_mat : (feasibleMatrix P T z w).re = (feasibleMatrix P T w z).re := by
    have h1 : feasibleMatrix P T z w = star (feasibleMatrix P T w z) := by
      have hsym_zw : ⟪T (ket z.1), ket w.1⟫_ℂ = ⟪ket z.1, T (ket w.1)⟫_ℂ :=
        hTsym (ket z.1) (ket w.1)
      rw [feasibleMatrix_apply, feasibleMatrix_apply, ← hsym_zw, ← inner_conj_symm]
      rfl
    simpa [Complex.star_def] using congrArg Complex.re h1
  rw [hsym_mat]; ring

private def conjFeasible (P : CombinatorialOptProblem N) [Fintype P.feasible] :
    (EuclideanSpace ℂ P.feasible →L[ℂ] EuclideanSpace ℂ P.feasible) →L[ℂ]
      (solutionSpace P →L[ℂ] solutionSpace P) :=
  let φ := feasibleEquiv P
  (ContinuousLinearMap.compL ℂ (solutionSpace P) (EuclideanSpace ℂ P.feasible) (solutionSpace P)
    φ.toContinuousLinearMap).comp
    ((ContinuousLinearMap.compL ℂ (solutionSpace P) (EuclideanSpace ℂ P.feasible)
      (EuclideanSpace ℂ P.feasible)).flip φ.symm.toContinuousLinearMap)

private theorem conjFeasible_apply (P : CombinatorialOptProblem N) [Fintype P.feasible]
    (X : EuclideanSpace ℂ P.feasible →L[ℂ] EuclideanSpace ℂ P.feasible) (x : solutionSpace P) :
    conjFeasible P X x = feasibleEquiv P (X ((feasibleEquiv P).symm x)) := rfl

private theorem conjFeasible_mul (P : CombinatorialOptProblem N) [Fintype P.feasible]
    (X Y : EuclideanSpace ℂ P.feasible →L[ℂ] EuclideanSpace ℂ P.feasible) :
    conjFeasible P (X * Y) = conjFeasible P X * conjFeasible P Y := by
  apply ContinuousLinearMap.ext
  intro x
  simp [conjFeasible_apply, mul_apply_eq_comp]

private theorem conjFeasible_isSelfAdjoint (P : CombinatorialOptProblem N) [Fintype P.feasible]
    {X : EuclideanSpace ℂ P.feasible →L[ℂ] EuclideanSpace ℂ P.feasible} (hX : IsSelfAdjoint X) :
    IsSelfAdjoint (conjFeasible P X) := by
  let φ := feasibleEquiv P
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hX
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪conjFeasible P X x, y⟫_ℂ = ⟪x, conjFeasible P X y⟫_ℂ
  rw [conjFeasible_apply, conjFeasible_apply]
  calc ⟪φ (X (φ.symm x)), y⟫_ℂ
      = ⟪φ (X (φ.symm x)), φ (φ.symm y)⟫_ℂ := by rw [φ.apply_symm_apply]
    _ = ⟪X (φ.symm x), φ.symm y⟫_ℂ := φ.inner_map_map _ _
    _ = ⟪φ.symm x, X (φ.symm y)⟫_ℂ := hsym (φ.symm x) (φ.symm y)
    _ = ⟪φ (φ.symm x), φ (X (φ.symm y))⟫_ℂ := (φ.inner_map_map _ _).symm
    _ = ⟪x, φ (X (φ.symm y))⟫_ℂ := by rw [φ.apply_symm_apply]

private theorem restrictToSolutionSpace_eq_conj_complexify (P : CombinatorialOptProblem N)
    [Fintype P.feasible] {T : QubitSpace N →L[ℂ] QubitSpace N}
    (hTinv : ∀ ψ ∈ solutionSpace P, T ψ ∈ solutionSpace P)
    (hTreal : ∀ z w : P.feasible, (feasibleMatrix P T z w).im = 0) :
    restrictToSolutionSpace P T =
      conjFeasible P (complexifyOp (opOfRealMat (realPartMatrix (feasibleMatrix P T)))) := by
  let φ := feasibleEquiv P
  apply ContinuousLinearMap.ext
  intro x
  apply φ.symm.injective
  ext z
  rw [conjFeasible_apply, φ.symm_apply_apply]
  have hcoeff : (φ.symm (restrictToSolutionSpace P T x)) z = (T x.1) z.1 := by
    change (restrictToSolutionSpace P T x : QubitSpace N) z.1 = (T x.1) z.1
    rw [coe_restrictToSolutionSpace_apply hTinv x]
  rw [hcoeff]
  have hTmul : (T x.1) z.1 = ∑ w : P.feasible, feasibleMatrix P T z w * (x.1 w.1) := by
    rw [← inner_ket_left]
    have hx_eq : x.1 = ∑ w : P.feasible, x.1 w.1 • ket w.1 :=
      congrArg Subtype.val (φ.apply_symm_apply x).symm
    conv_lhs => rw [hx_eq]
    rw [map_sum, inner_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [map_smul, inner_smul_right, ← feasibleMatrix_apply, mul_comm]
  rw [hTmul, complexifyOp_apply]
  have hrhs : (ofRealVec (opOfRealMat (realPartMatrix (feasibleMatrix P T)) (reVec (φ.symm x))) +
      Complex.I • ofRealVec (opOfRealMat (realPartMatrix (feasibleMatrix P T))
        (imVec (φ.symm x)))) z =
      ∑ w : P.feasible, ((feasibleMatrix P T z w).re : ℂ) * (x.1 w.1) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ofRealVec_apply, opOfRealMat_apply,
      realPartMatrix_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hxw : (φ.symm x) w = x.1 w.1 := rfl
    rw [reVec_apply, imVec_apply, hxw]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  rw [hrhs]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hzw : ((feasibleMatrix P T z w).re : ℂ) = feasibleMatrix P T z w :=
    Complex.ext rfl (by rw [Complex.ofReal_im, hTreal z w])
  rw [hzw]

private theorem eig_real_iff_of_conj_complexify {P : CombinatorialOptProblem N}
    [Fintype P.feasible] {T : QubitSpace N →L[ℂ] QubitSpace N}
    {A : EuclideanSpace ℝ P.feasible →L[ℝ] EuclideanSpace ℝ P.feasible}
    (hTinv : ∀ ψ ∈ solutionSpace P, T ψ ∈ solutionSpace P)
    (hTeq : restrictToSolutionSpace P T = conjFeasible P (complexifyOp A)) (μ : ℝ) :
    (∃ v : EuclideanSpace ℝ P.feasible, v ≠ 0 ∧ A v = μ • v) ↔
      HasRealEigenvalueOn T (solutionSpace P) μ := by
  let φ := feasibleEquiv P
  rw [hasRealEigenvalueOn_iff]
  constructor
  · rintro ⟨v, hv0, hHv⟩
    refine ⟨(φ (ofRealVec v)).1, (φ (ofRealVec v)).2, fun h0 ↦ hv0 ?_, ?_⟩
    · have h1 : ofRealVec v = 0 := φ.injective (by rw [map_zero]; exact Subtype.ext h0)
      simpa [reVec_ofRealVec] using congrArg reVec h1
    · have h1 : restrictToSolutionSpace P T (φ (ofRealVec v)) = (μ : ℂ) • φ (ofRealVec v) := by
        rw [hTeq, conjFeasible_apply, φ.symm_apply_apply, complexifyOp_ofRealVec, hHv,
          ← map_smul φ]
        congr 1; ext z; simp [ofRealVec_apply]
      have h2 := congrArg Subtype.val h1
      rwa [coe_restrictToSolutionSpace_apply hTinv] at h2
  · rintro ⟨ψ, hψS, hψ0, hHψ⟩
    let u := φ.symm ⟨ψ, hψS⟩
    have hu_eig : complexifyOp A u = (μ : ℂ) • u := by
      have h1 : restrictToSolutionSpace P T ⟨ψ, hψS⟩ = (μ : ℂ) • (⟨ψ, hψS⟩ : solutionSpace P) :=
        Subtype.ext (by rw [coe_restrictToSolutionSpace_apply hTinv]; exact hHψ)
      rw [hTeq, conjFeasible_apply] at h1
      have h2 := congrArg φ.symm h1
      rw [φ.symm_apply_apply, map_smul] at h2
      exact h2
    have hre : A (reVec u) = μ • reVec u := by
      have h := congrArg reVec hu_eig
      rw [complexifyOp_apply, map_add, reVec_ofRealVec, reVec_I_smul_ofRealVec, add_zero] at h
      have hs : reVec ((μ : ℂ) • u) = μ • reVec u := by ext z; simp [reVec_apply]
      exact h.trans hs
    have him : A (imVec u) = μ • imVec u := by
      have h := congrArg imVec hu_eig
      rw [complexifyOp_apply, map_add, imVec_ofRealVec, imVec_I_smul_ofRealVec, zero_add] at h
      have hs : imVec ((μ : ℂ) • u) = μ • imVec u := by ext z; simp [imVec_apply]
      exact h.trans hs
    by_cases hre0 : reVec u ≠ 0
    · exact ⟨reVec u, hre0, hre⟩
    · push Not at hre0
      refine ⟨imVec u, fun him0 ↦ hψ0 ?_, him⟩
      have hu0 : u = 0 := by rw [eq_ofRealVec_add_I_smul u, hre0, him0]; simp
      have hsub0 : (⟨ψ, hψS⟩ : solutionSpace P) = 0 := φ.symm.injective (by simpa [u] using hu0)
      exact congrArg Subtype.val hsub0

private theorem finrank_real_ker_eq_one_of_complex {P : CombinatorialOptProblem N}
    [Fintype P.feasible] {T : QubitSpace N →L[ℂ] QubitSpace N}
    {A : EuclideanSpace ℝ P.feasible →L[ℝ] EuclideanSpace ℝ P.feasible}
    (hTinv : ∀ ψ ∈ solutionSpace P, T ψ ∈ solutionSpace P)
    (hTeq : restrictToSolutionSpace P T = conjFeasible P (complexifyOp A))
    {lam : ℝ} (hv_ex : ∃ v : EuclideanSpace ℝ P.feasible, v ≠ 0 ∧ A v = lam • v)
    (hfr : Module.finrank ℂ (eigenspaceOn T (solutionSpace P) lam) = 1) :
    Module.finrank ℝ (LinearMap.ker (A.toLinearMap - lam • LinearMap.id)) = 1 := by
  let φ := feasibleEquiv P
  obtain ⟨v₀, hv₀_ne, hv₀_eig⟩ := hv_ex
  have hv₀_mem : v₀ ∈ LinearMap.ker (A.toLinearMap - lam • LinearMap.id) := by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero]
    exact hv₀_eig
  have hmem_eig : ∀ w : EuclideanSpace ℝ P.feasible, A w = lam • w →
      (φ (ofRealVec w)).1 ∈ eigenspaceOn T (solutionSpace P) lam := fun w hw ↦ by
    rw [mem_eigenspaceOn_iff]
    refine ⟨(φ (ofRealVec w)).2, ?_⟩
    have h1 : restrictToSolutionSpace P T (φ (ofRealVec w)) = (lam : ℂ) • φ (ofRealVec w) := by
      rw [hTeq, conjFeasible_apply, φ.symm_apply_apply, complexifyOp_ofRealVec, hw, ← map_smul φ]
      congr 1; ext z; simp [ofRealVec_apply]
    have h2 := congrArg Subtype.val h1
    rwa [coe_restrictToSolutionSpace_apply hTinv] at h2
  have hψ0_mem := hmem_eig v₀ hv₀_eig
  have hψ0_ne : (⟨(φ (ofRealVec v₀)).1, hψ0_mem⟩ : eigenspaceOn T (solutionSpace P) lam) ≠ 0 := by
    intro h0
    have h0' : (φ (ofRealVec v₀)).1 = 0 := congrArg Subtype.val h0
    have h1 : ofRealVec v₀ = 0 := φ.injective (by rw [map_zero]; exact Subtype.ext h0')
    exact hv₀_ne (by simpa [reVec_ofRealVec] using congrArg reVec h1)
  have hspan_C : Submodule.span ℂ
      {(⟨(φ (ofRealVec v₀)).1, hψ0_mem⟩ : eigenspaceOn T (solutionSpace P) lam)} = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_singleton hψ0_ne, hfr]
  have hspan_top : Submodule.span ℝ
      {(⟨v₀, hv₀_mem⟩ : LinearMap.ker (A.toLinearMap - lam • LinearMap.id))} = ⊤ := by
    rw [eq_top_iff]
    intro ⟨w, hw⟩ _
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero] at hw
    change A w = lam • w at hw
    have hψw_mem := hmem_eig w hw
    have hwC : (⟨(φ (ofRealVec w)).1, hψw_mem⟩ : eigenspaceOn T (solutionSpace P) lam) ∈
        Submodule.span ℂ
          {(⟨(φ (ofRealVec v₀)).1, hψ0_mem⟩ : eigenspaceOn T (solutionSpace P) lam)} := by
      rw [hspan_C]; trivial
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hwC
    have hc' : c • (φ (ofRealVec v₀)).1 = (φ (ofRealVec w)).1 := congrArg Subtype.val hc
    have hceq : c • ofRealVec v₀ = ofRealVec w :=
      φ.injective (by rw [map_smul]; exact Subtype.ext hc')
    have hre : c.re • v₀ = w := by
      have h := congrArg reVec hceq
      have h1 : reVec (c • ofRealVec v₀) = c.re • v₀ := by
        ext z; simp [reVec_apply, ofRealVec_apply, Complex.mul_re]
      rw [h1, reVec_ofRealVec] at h
      exact h
    rw [Submodule.mem_span_singleton]
    exact ⟨c.re, Subtype.ext hre⟩
  rw [← finrank_top ℝ (LinearMap.ker (A.toLinearMap - lam • LinearMap.id)), ← hspan_top,
    finrank_span_singleton (fun h ↦ hv₀_ne (congrArg Subtype.val h))]

private theorem conjFeasible_starProjection_ker {P : CombinatorialOptProblem N}
    [Fintype P.feasible] {H_S : solutionSpace P →L[ℂ] solutionSpace P}
    {A : EuclideanSpace ℝ P.feasible →L[ℝ] EuclideanSpace ℝ P.feasible}
    (hHeq : H_S = conjFeasible P (complexifyOp A)) (lam : ℝ) :
    conjFeasible P (complexifyOp
        ((LinearMap.ker (A.toLinearMap - lam • LinearMap.id)).starProjection)) =
      (LinearMap.ker (H_S.toLinearMap - (lam : ℂ) • LinearMap.id)).starProjection := by
  let φ := feasibleEquiv P
  rw [complexifyOp_starProjection_ker lam]
  set KC := LinearMap.ker ((complexifyOp A).toLinearMap - (lam : ℂ) • LinearMap.id)
  set KS := LinearMap.ker (H_S.toLinearMap - (lam : ℂ) • LinearMap.id)
  apply ContinuousLinearMap.ext
  intro x
  symm
  refine Submodule.eq_starProjection_of_mem_orthogonal (K := KS) ?_ ?_
  · rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero, ContinuousLinearMap.coe_coe, hHeq, conjFeasible_apply, conjFeasible_apply,
      φ.symm_apply_apply]
    have hmem := Submodule.starProjection_apply_mem KC (φ.symm x)
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero, ContinuousLinearMap.coe_coe] at hmem
    change φ (complexifyOp A (KC.starProjection (φ.symm x))) =
      (lam : ℂ) • φ (KC.starProjection (φ.symm x))
    rw [hmem, map_smul]
  · intro w hw
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      sub_eq_zero, ContinuousLinearMap.coe_coe, hHeq, conjFeasible_apply] at hw
    have hwKC : φ.symm w ∈ KC := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        sub_eq_zero, ContinuousLinearMap.coe_coe]
      exact φ.injective (by rw [map_smul, φ.apply_symm_apply]; exact hw)
    have hQ_sa : IsSelfAdjoint (conjFeasible P KC.starProjection) :=
      conjFeasible_isSelfAdjoint P (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
        (Submodule.starProjection_isSymmetric KC))
    have hQw : conjFeasible P KC.starProjection w = w := by
      rw [conjFeasible_apply, Submodule.starProjection_eq_self_iff.mpr hwKC, φ.apply_symm_apply]
    have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hQ_sa
    rw [inner_sub_right]
    have hinner : ⟪w, conjFeasible P KC.starProjection x⟫_ℂ =
        ⟪conjFeasible P KC.starProjection w, x⟫_ℂ := (hsym w x).symm
    rw [hinner, hQw, sub_self]

private theorem lift_top_projection_from_real {N : ℕ}
    {P : CombinatorialOptProblem N} [Fintype P.feasible]
    {B C : QubitSpace N →L[ℂ] QubitSpace N}
    (hB : IsMixerHamiltonian P B) (hC : IsPhaseSeparatorHamiltonian P C)
    (H_R : ℝ → EuclideanSpace ℝ P.feasible →L[ℝ] EuclideanSpace ℝ P.feasible)
    (hinv_lin : ∀ t : ℝ, ∀ ψ ∈ solutionSpace P,
      linearInterpHamiltonian B C t ψ ∈ solutionSpace P)
    (hHR_ana : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℝ H_R t)
    (hHR_sa : ∀ t : ℝ, IsSelfAdjoint (H_R t))
    (hHS_eq : ∀ t : ℝ, restrictToSolutionSpace P (linearInterpHamiltonian B C t) =
      conjFeasible P (complexifyOp (H_R t))) :
    let H_S : ℝ → solutionSpace P →L[ℂ] solutionSpace P :=
      fun t ↦ restrictToSolutionSpace P (linearInterpHamiltonian B C t)
    ∃ (lam : ℝ → ℝ) (P₁ : ℝ → solutionSpace P →L[ℂ] solutionSpace P),
      ContDiffOn ℝ 2 lam (Icc 0 1) ∧
      ContDiffOn ℝ 2 P₁ (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (P₁ t)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, P₁ t * P₁ t = P₁ t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, P₁ t ≠ 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, H_S t * P₁ t = (lam t : ℂ) • P₁ t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∃ v : solutionSpace P, v ≠ 0 ∧ H_S t v = (lam t : ℂ) • v) ∧
      (∀ t ∈ Ico (0 : ℝ) 1,
        P₁ t = (LinearMap.ker ((H_S t).toLinearMap - (lam t : ℂ) • LinearMap.id)).starProjection) ∧
      (∀ᵐ t ∂(MeasureTheory.volume.restrict (Icc (0 : ℝ) 1)),
        P₁ t = (LinearMap.ker ((H_S t).toLinearMap - (lam t : ℂ) • LinearMap.id)).starProjection) ∧
      IsLargestEigenvalueOn B (solutionSpace P) (lam 0) ∧
      (∀ x : solutionSpace P, (P₁ 1 x : QubitSpace N) ∈ optimalSpace P) := by
  intro H_S
  change ∀ t : ℝ, H_S t = conjFeasible P (complexifyOp (H_R t)) at hHS_eq
  have heig_iff_R : ∀ (t μ : ℝ),
      (∃ v : EuclideanSpace ℝ P.feasible, v ≠ 0 ∧ H_R t v = μ • v) ↔
        HasRealEigenvalueOn (linearInterpHamiltonian B C t) (solutionSpace P) μ := fun t μ ↦
    eig_real_iff_of_conj_complexify (hinv_lin t) (hHS_eq t) μ
  have hsimple_R : ∀ t ∈ Ico (0 : ℝ) 1, ∃ lam : ℝ,
      (∃ v : EuclideanSpace ℝ P.feasible, v ≠ 0 ∧ H_R t v = lam • v) ∧
      (∀ ν : ℝ, (∃ v : EuclideanSpace ℝ P.feasible, v ≠ 0 ∧ H_R t v = ν • v) → ν ≤ lam) ∧
      Module.finrank ℝ (LinearMap.ker ((H_R t).toLinearMap - lam • LinearMap.id)) = 1 := by
    intro t ht
    obtain ⟨lam, hlam_lg, hfr⟩ := linearInterp_hasSimpleLargestEigenvalue hB hC ht.1 ht.2
    have hv_ex := (heig_iff_R t lam).mpr hlam_lg.hasEigenvalue
    exact ⟨lam, hv_ex, fun ν hν ↦ hlam_lg.le_largest ν ((heig_iff_R t ν).mp hν),
      finrank_real_ker_eq_one_of_complex (hinv_lin t) (hHS_eq t) hv_ex hfr⟩
  have hdim_pos : 0 < Module.finrank ℝ (EuclideanSpace ℝ P.feasible) := by
    have : Nonempty P.feasible := P.nonempty_feasible.to_subtype
    rw [finrank_euclideanSpace]; exact Fintype.card_pos
  obtain ⟨lam, P_R, hlam_cd, hPR_cd, hPR_sa, hPR_id, hPR_ne, hPR_eig, hlam_ev, hlam_max,
    hPR_ker⟩ := exists_smooth_top_projection_real hdim_pos hHR_ana hHR_sa hsimple_R
  let P₁ : ℝ → solutionSpace P →L[ℂ] solutionSpace P :=
    fun t ↦ conjFeasible P (complexifyOp (P_R t))
  have hPR_c : ContDiffOn ℝ ω (fun t ↦ complexifyOp (P_R t)) (Icc 0 1) :=
    (complexifyOp (ι := P.feasible)).contDiff.comp_contDiffOn hPR_cd
  have hP₁_cd : ContDiffOn ℝ ω P₁ (Icc 0 1) :=
    ((conjFeasible P).restrictScalars ℝ).contDiff.comp_contDiffOn hPR_c
  have hP₁_ker : ∀ t ∈ Ico (0 : ℝ) 1,
      P₁ t = (LinearMap.ker ((H_S t).toLinearMap - (lam t : ℂ) • LinearMap.id)).starProjection :=
    fun t ht ↦ by
      simp only [P₁, hPR_ker t ht]
      exact conjFeasible_starProjection_ker (hHS_eq t) (lam t)
  have hP₁_ae : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Icc (0 : ℝ) 1)),
      P₁ t = (LinearMap.ker ((H_S t).toLinearMap - (lam t : ℂ) • LinearMap.id)).starProjection := by
    have hnull : MeasureTheory.volume.restrict (Icc (0 : ℝ) 1) {(1 : ℝ)} = 0 := by
      rw [MeasureTheory.Measure.restrict_apply (measurableSet_singleton (1 : ℝ))]
      exact MeasureTheory.measure_mono_null Set.inter_subset_left
        (MeasureTheory.measure_singleton (1 : ℝ))
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc,
      MeasureTheory.compl_mem_ae_iff.mpr hnull] with t ht ht1
    exact hP₁_ker t ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
  refine ⟨lam, P₁, hlam_cd.of_le le_top, hP₁_cd.of_le le_top,
    fun t ht ↦ conjFeasible_isSelfAdjoint P (complexifyOp_isSelfAdjoint (hPR_sa t ht)),
    fun t ht ↦ by rw [← conjFeasible_mul, ← complexifyOp_mul, hPR_id t ht],
    ?_, ?_, ?_, hP₁_ker, hP₁_ae, ?_, ?_⟩
  · intro t ht h0
    apply hPR_ne t ht
    apply ContinuousLinearMap.ext
    intro v
    have h1 := congrArg
      (fun X : solutionSpace P →L[ℂ] solutionSpace P ↦ X (feasibleEquiv P (ofRealVec v))) h0
    simp only [P₁, conjFeasible_apply, LinearIsometryEquiv.symm_apply_apply,
      complexifyOp_ofRealVec, zero_apply] at h1
    have h2 : ofRealVec (P_R t v) = 0 := (feasibleEquiv P).injective (by rw [map_zero]; exact h1)
    simpa [reVec_ofRealVec] using congrArg reVec h2
  · intro t ht
    dsimp only [P₁]
    rw [hHS_eq t, ← conjFeasible_mul, ← complexifyOp_mul, hPR_eig t ht, complexifyOp_smul_real,
      map_smul]
  · intro t ht
    obtain ⟨v, hv0, hHv⟩ := hlam_ev t ht
    refine ⟨feasibleEquiv P (ofRealVec v), fun h0 ↦ hv0 ?_, ?_⟩
    · have h1 : ofRealVec v = 0 := (feasibleEquiv P).injective (by rw [map_zero]; exact h0)
      simpa [reVec_ofRealVec] using congrArg reVec h1
    · rw [hHS_eq t, conjFeasible_apply, (feasibleEquiv P).symm_apply_apply, complexifyOp_ofRealVec,
        hHv, ← map_smul (feasibleEquiv P)]
      congr 1; ext z; simp [ofRealVec_apply]
  · have hB0 : linearInterpHamiltonian B C 0 = B := by
      simp [linearInterpHamiltonian_eq]
    have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    exact ⟨by simpa [hB0] using (heig_iff_R 0 (lam 0)).mp (hlam_ev 0 h0_mem),
      fun ν hν ↦ hlam_max 0 h0_mem ν ((heig_iff_R 0 ν).mpr (by simpa [hB0] using hν))⟩
  · intro x
    have hC1 : linearInterpHamiltonian B C 1 = C := by
      simp [linearInterpHamiltonian_eq]
    have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hlam1_lg : IsLargestEigenvalueOn C (solutionSpace P) (lam 1) :=
      ⟨by simpa [hC1] using (heig_iff_R 1 (lam 1)).mp (hlam_ev 1 h1_mem),
        fun ν hν ↦ hlam_max 1 h1_mem ν ((heig_iff_R 1 ν).mpr (by simpa [hC1] using hν))⟩
    have hCP1 : C (P₁ 1 x : QubitSpace N) = (lam 1 : ℂ) • (P₁ 1 x : QubitSpace N) := by
      have h1 : H_S 1 (P₁ 1 x) = (lam 1 : ℂ) • P₁ 1 x := by
        have hmul : H_S 1 * P₁ 1 = (lam 1 : ℂ) • P₁ 1 := by
          dsimp only [P₁]
          rw [hHS_eq 1, ← conjFeasible_mul, ← complexifyOp_mul, hPR_eig 1 h1_mem,
            complexifyOp_smul_real, map_smul]
        have he := congrArg (fun X : solutionSpace P →L[ℂ] solutionSpace P ↦ X x) hmul
        simpa [mul_apply_eq_comp, smul_apply] using he
      have h2 := congrArg Subtype.val h1
      rwa [coe_restrictToSolutionSpace_apply (hinv_lin 1), hC1] at h2
    have hmem_eig : (P₁ 1 x : QubitSpace N) ∈ eigenspaceOn C (solutionSpace P) (lam 1) :=
      mem_eigenspaceOn_iff.mpr ⟨(P₁ 1 x).2, hCP1⟩
    obtain ⟨μ_opt, hμ_opt_lg, hμ_opt_eq⟩ := hC.exists_largest_eigenspace
    rw [← hμ_opt_eq, ← hlam1_lg.unique hμ_opt_lg]
    exact hmem_eig

/-- **Main spectral perturbation theorem for `H_{lin(B,C)}(t)|_𝒮`** (used in Theorem 7,
`main.tex:327-350`): given a COP `P`, a mixer Hamiltonian `B`, and a phase separator `C`,
there exist a real-valued `C²` function `lam : ℝ → ℝ` and a `C²` family of nonzero orthogonal
projections `P₁ : ℝ → solutionSpace P →L[ℂ] solutionSpace P` on `[0, 1]` such that:
1. `H_S t * P₁ t = (lam t : ℂ) • P₁ t` for all `t ∈ [0, 1]` (where `H_S t` is the restriction of
   `linearInterpHamiltonian B C t` to `solutionSpace P`);
2. `P₁ t` equals the full eigenspace projection onto `ker (H_S t - lam t • 1)` for all
   `t ∈ [0, 1)`, hence almost everywhere on `[0, 1]` and in particular at `t = 0`;
3. `lam 0` is the largest eigenvalue of `B` on `solutionSpace P`;
4. every vector in the range of `P₁ 1` lies in `optimalSpace P` (when coerced to `QubitSpace N`). -/
theorem exists_smooth_top_projection_for_linearInterp {N : ℕ}
    {P : CombinatorialOptProblem N}
    {B C : QubitSpace N →L[ℂ] QubitSpace N}
    (hB : IsMixerHamiltonian P B) (hC : IsPhaseSeparatorHamiltonian P C) :
    let H_S : ℝ → solutionSpace P →L[ℂ] solutionSpace P :=
      fun t ↦ restrictToSolutionSpace P (linearInterpHamiltonian B C t)
    ∃ (lam : ℝ → ℝ) (P₁ : ℝ → solutionSpace P →L[ℂ] solutionSpace P),
      ContDiffOn ℝ 2 lam (Icc 0 1) ∧
      ContDiffOn ℝ 2 P₁ (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (P₁ t)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, P₁ t * P₁ t = P₁ t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, P₁ t ≠ 0) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, H_S t * P₁ t = (lam t : ℂ) • P₁ t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∃ v : solutionSpace P, v ≠ 0 ∧ H_S t v = (lam t : ℂ) • v) ∧
      (∀ t ∈ Ico (0 : ℝ) 1,
        P₁ t = (LinearMap.ker ((H_S t).toLinearMap - (lam t : ℂ) • LinearMap.id)).starProjection) ∧
      (∀ᵐ t ∂(MeasureTheory.volume.restrict (Icc (0 : ℝ) 1)),
        P₁ t = (LinearMap.ker ((H_S t).toLinearMap - (lam t : ℂ) • LinearMap.id)).starProjection) ∧
      IsLargestEigenvalueOn B (solutionSpace P) (lam 0) ∧
      (∀ x : solutionSpace P, (P₁ 1 x : QubitSpace N) ∈ optimalSpace P) := by
  have : Fintype P.feasible := Fintype.ofFinite P.feasible
  let B_R := opOfRealMat (realPartMatrix (feasibleMatrix P B))
  let C_R := opOfRealMat (realPartMatrix (feasibleMatrix P C))
  let H_R : ℝ → EuclideanSpace ℝ P.feasible →L[ℝ] EuclideanSpace ℝ P.feasible :=
    fun t ↦ (1 - t) • B_R + t • C_R
  obtain ⟨d, hC_eq⟩ := (isDiagonalInCompBasis_iff_exists_diag hC.isSelfAdjoint).mp hC.isDiagonal
  have hC_real : ∀ z w : P.feasible, (feasibleMatrix P C z w).im = 0 := fun z w ↦ by
    rw [feasibleMatrix_apply, hC_eq, diagHamiltonian_ket, inner_smul_right, inner_ket_ket]
    split_ifs <;> simp
  have hB_real : ∀ z w : P.feasible, (feasibleMatrix P B z w).im = 0 := fun z w ↦
    (isEntrywiseNonnegComplex_iff.mp hB.entrywise_nonneg z w).1
  have hC_inv := preserves_solutionSpace_of_isDiagonal P hC.isSelfAdjoint hC.isDiagonal
  have hinv_lin : ∀ t : ℝ, ∀ ψ ∈ solutionSpace P,
      linearInterpHamiltonian B C t ψ ∈ solutionSpace P := fun t ψ hψ ↦ by
    rw [linearInterpHamiltonian_eq, add_apply, smul_apply, smul_apply]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hB.preserves_solutionSpace ψ hψ))
      (Submodule.smul_mem _ _ (hC_inv ψ hψ))
  have hHR_ana : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℝ H_R t := fun t _ ↦
    ((analyticAt_const.sub analyticAt_id).smul analyticAt_const).add
      (analyticAt_id.smul analyticAt_const)
  have hHR_sa : ∀ t : ℝ, IsSelfAdjoint (H_R t) := fun t ↦
    (by
      rw [isSelfAdjoint_iff, star_smul, star_trivial (1 - t),
        (isSelfAdjoint_opOfRealMat_realPart P hB.isSelfAdjoint).star_eq] :
        IsSelfAdjoint ((1 - t) • B_R)).add
    (by
      rw [isSelfAdjoint_iff, star_smul, star_trivial t,
        (isSelfAdjoint_opOfRealMat_realPart P hC.isSelfAdjoint).star_eq] :
        IsSelfAdjoint (t • C_R))
  have hHS_eq : ∀ t : ℝ, restrictToSolutionSpace P (linearInterpHamiltonian B C t) =
      conjFeasible P (complexifyOp (H_R t)) := fun t ↦ by
    have hB_c := restrictToSolutionSpace_eq_conj_complexify P hB.preserves_solutionSpace hB_real
    have hC_c := restrictToSolutionSpace_eq_conj_complexify P hC_inv hC_real
    have hHS_lin : restrictToSolutionSpace P (linearInterpHamiltonian B C t) =
        ((1 - t : ℝ) : ℂ) • restrictToSolutionSpace P B +
        ((t : ℝ) : ℂ) • restrictToSolutionSpace P C := by
      apply ContinuousLinearMap.ext
      intro x
      apply Subtype.ext
      simp only [add_apply, smul_apply, Submodule.coe_add, Submodule.coe_smul_of_tower]
      rw [coe_restrictToSolutionSpace_apply (hinv_lin t) x,
        coe_restrictToSolutionSpace_apply hB.preserves_solutionSpace x,
        coe_restrictToSolutionSpace_apply hC_inv x,
        linearInterpHamiltonian_eq, add_apply, smul_apply, smul_apply]
    rw [hHS_lin, hB_c, hC_c]
    simp only [H_R]
    rw [map_add, complexifyOp_smul_real, complexifyOp_smul_real, map_add, map_smul, map_smul]
  exact lift_top_projection_from_real hB hC H_R hinv_lin hHR_ana hHR_sa hHS_eq

end LinearInterpPerturbation

end Papers.arxiv_2302_04968
