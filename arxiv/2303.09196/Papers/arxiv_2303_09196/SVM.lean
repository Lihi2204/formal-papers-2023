module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Coppens, Panagiotis Patrinos,
   "Ordered Risk Minimization: Learning More from Less Data", arXiv:2303.09196,
   https://arxiv.org/abs/2303.09196. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09196.SVMDuality

/-!
# Ordered-Risk SVM Optimality Characterization

Primal attainment, uniqueness of the RKHS function $f^\star$, and KKT/support-vector formula for
the bias $b^\star$ (`svm_reformulation`, `\label{prop:svm-reformulation}`), together with the
support-set emptiness characterization (`svmSupportSetJ_eq_empty_iff`), average support-vector
bias optimality (`svm_reformulation_biasAvg`), and a non-degenerate linear-kernel witness
(`exists_svm_reformulation_witness`).

## Source correspondence

- `content-old/appendix/svm.tex`, Appendix B (`\label{app:svm}`):
  - Proposition 3 (`\label{prop:svm-reformulation}`, lines 26–156): `svm_reformulation`,
    `svmSupportSetJ_eq_empty_iff`, `svmBiasAvg`, `svm_reformulation_biasAvg`.

## Formalization note

In `content-old/appendix/svm.tex` (line 87), the proof of `\label{prop:svm-reformulation}` claims
$\rho^* = \iota_{\mathcal{A}}$ for $\rho(x) = \sup_{\mu \in \mathcal{A}} \langle \mu, x \rangle$,
implicitly assuming $\mathcal{A}$ is nonempty, closed, and convex. See
`Papers/arxiv_2303_09196/SVMCounterexample.lean` (`svm_nonconvex_strict_duality_gap`) for the
strict duality gap when convexity of $\mathcal{A}$ is omitted, and
`exists_svm_gaussianRBF_witness` for the 2D Gaussian RBF SVM instantiation (`content-old/cases.tex`,
lines 101–113).
-/

@[expose] public section

noncomputable section

open Filter Finset Function Real Set Topology
open scoped InnerProductSpace Pointwise

namespace Papers.arxiv_2303_09196

/-! ### Primal attainment and optimality characterization -/

section SVMReformulation

variable {H XDom : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H XDom ℝ]

private lemma exists_svmDual_max {n : ℕ} {A : Set (Fin n → ℝ)} (hAne : A.Nonempty)
    (hAclosed : IsClosed A) (hAsub : A ⊆ simplex n) (X : Fin n → XDom) (Y : Fin n → ℝ)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ αStar βStar : Fin n → ℝ, IsSVMDualFeasible A Y lam αStar βStar ∧
      ∀ α β : Fin n → ℝ, IsSVMDualFeasible A Y lam α β →
        svmDualObj H X Y α ≤ svmDualObj H X Y αStar := by
  let S : Set ((Fin n → ℝ) × (Fin n → ℝ)) := {p | IsSVMDualFeasible A Y lam p.1 p.2}
  have hS_ne : S.Nonempty := by
    obtain ⟨μ₀, hμ₀⟩ := hAne
    refine ⟨(0, lam • μ₀), fun _ ↦ le_rfl,
      fun i ↦ mul_nonneg hlam.le ((mem_simplex_iff.mp (hAsub hμ₀)).1 i), by simp, ?_⟩
    convert hμ₀ using 1
    ext i
    simp [mul_div_cancel_left₀ _ hlam.ne']
  have hS_closed : IsClosed S := by
    have heq : S = (⋂ i : Fin n, {p : (Fin n → ℝ) × (Fin n → ℝ) | 0 ≤ p.1 i}) ∩
        (⋂ i : Fin n, {p : (Fin n → ℝ) × (Fin n → ℝ) | 0 ≤ p.2 i}) ∩
        {p : (Fin n → ℝ) × (Fin n → ℝ) | ∑ i : Fin n, p.1 i * Y i = 0} ∩
        ((fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ fun i ↦ (p.1 i + p.2 i) / lam) ⁻¹' A) := by
      ext ⟨α, β⟩
      simp [S, isSVMDualFeasible_iff, and_assoc]
    rw [heq]
    have hfst : Continuous (Prod.fst : (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ) := continuous_fst
    have hsnd : Continuous (Prod.snd : (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ) := continuous_snd
    refine (((isClosed_iInter fun i ↦
        isClosed_le continuous_const ((continuous_apply i).comp hfst)).inter
      (isClosed_iInter fun i ↦
        isClosed_le continuous_const ((continuous_apply i).comp hsnd))).inter
      (isClosed_eq (by fun_prop : Continuous fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
        ∑ i : Fin n, p.1 i * Y i) continuous_const)).inter ?_
    exact hAclosed.preimage (continuous_pi fun i ↦
      (((continuous_apply i).comp hfst).add ((continuous_apply i).comp hsnd)).div_const lam)
  have hS_bdd : S ⊆ (Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) lam) ×ˢ
      (Set.univ.pi fun _ : Fin n ↦ Set.Icc (0 : ℝ) lam) := by
    rintro ⟨α, β⟩ ⟨hα, hβ, -, hμ⟩
    refine ⟨fun i _ ↦ ⟨hα i, ?_⟩, fun i _ ↦ ⟨hβ i, ?_⟩⟩
    · have hi := (mem_Icc_of_mem_simplex (hAsub hμ) i).2
      have hmul : α i + β i ≤ lam := by
        simpa [div_le_iff₀ hlam, one_mul] using hi
      linarith [hβ i]
    · have hi := (mem_Icc_of_mem_simplex (hAsub hμ) i).2
      have hmul : α i + β i ≤ lam := by
        simpa [div_le_iff₀ hlam, one_mul] using hi
      linarith [hα i]
  have hS_compact : IsCompact S :=
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)).of_isClosed_subset hS_closed hS_bdd
  have hcont : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ svmDualObj H X Y p.1) := by
    simp_rw [svmDualObj_def]
    fun_prop
  obtain ⟨⟨αStar, βStar⟩, hmem, hmax⟩ := hS_compact.exists_isMaxOn hS_ne hcont.continuousOn
  exact ⟨αStar, βStar, hmem, fun α β h ↦ hmax (show (α, β) ∈ S from h)⟩

private lemma svm_gap_identity {n : ℕ} (X : Fin n → XDom) (Y : Fin n → ℝ) (lam : ℝ)
    {A : Set (Fin n → ℝ)} {α β : Fin n → ℝ} (hfeas : IsSVMDualFeasible A Y lam α β)
    (f : H) (b : ℝ) :
    let fStar := svmDualWeight H X Y α
    let s := svmHingeVec X Y f b
    svmPrimalObjReal A X Y lam f b - svmDualObj H X Y α =
      (1 / 2 : ℝ) * ‖f - fStar‖ ^ 2 +
        (lam * orderedRiskReal A s - (α + β) ⬝ᵥ s) +
        (∑ i : Fin n, α i * (s i - (1 - Y i * (f (X i) - b)))) +
        (∑ i : Fin n, β i * s i) := by
  intro fStar s
  rw [svmPrimalObjReal_def, svmDualObj_eq_norm_sq]
  have hnorm_diff : (1 / 2 : ℝ) * ‖f - fStar‖ ^ 2 =
      (1 / 2 : ℝ) * ‖f‖ ^ 2 - ⟪f, fStar⟫_ℝ + (1 / 2 : ℝ) * ‖fStar‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq (f - fStar), inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_comm fStar f, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  have hinner : ⟪f, fStar⟫_ℝ = ∑ i : Fin n, α i * Y i * f (X i) := inner_svmDualWeight X Y α f
  have hsum_α : ∑ i : Fin n, α i * (s i - (1 - Y i * (f (X i) - b))) =
      (∑ i : Fin n, α i * s i) - (∑ i : Fin n, α i) + ⟪f, fStar⟫_ℝ := by
    rw [hinner]
    have hb : ∑ i : Fin n, α i * Y i * b = 0 := by
      rw [← Finset.sum_mul, hfeas.2.2.1, zero_mul]
    calc ∑ i : Fin n, α i * (s i - (1 - Y i * (f (X i) - b)))
        = ∑ i : Fin n, (α i * s i - α i + α i * Y i * f (X i) - α i * Y i * b) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
      _ = (∑ i : Fin n, α i * s i) - (∑ i : Fin n, α i) +
            (∑ i : Fin n, α i * Y i * f (X i)) - (∑ i : Fin n, α i * Y i * b) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = (∑ i : Fin n, α i * s i) - (∑ i : Fin n, α i) +
            (∑ i : Fin n, α i * Y i * f (X i)) := by
          rw [hb, sub_zero]
  have hdot : (α + β) ⬝ᵥ s = (∑ i : Fin n, α i * s i) + (∑ i : Fin n, β i * s i) := by
    simp only [dotProduct, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  rw [hnorm_diff, hsum_α, hdot]
  ring

private lemma exists_svmPrimal_min_of_class_zero {n : ℕ} {A : Set (Fin n → ℝ)}
    (hAne : A.Nonempty) (hAsub : A ⊆ simplex n) (X : Fin n → XDom) {Y : Fin n → ℝ}
    (hY : ∀ i, Y i = 1 ∨ Y i = -1) {lam : ℝ} (hlam : 0 < lam) {αStar βStar : Fin n → ℝ}
    (hfeas : IsSVMDualFeasible A Y lam αStar βStar) {c : ℝ} (hc : c = 1 ∨ c = -1)
    (hμc_zero : ∀ μ ∈ A, ∀ i, Y i = c → μ i = 0) :
    ∃ b₁ : ℝ,
      svmPrimalObjReal A X Y lam (svmDualWeight H X Y αStar) b₁ = svmDualObj H X Y αStar := by
  have hαc : ∀ i, Y i = c → αStar i = 0 := fun i hYi ↦ by
    have hsum0 := hμc_zero _ hfeas.2.2.2 i hYi
    have h0 : αStar i + βStar i = 0 := (div_eq_zero_iff.mp hsum0).resolve_right hlam.ne'
    linarith [hfeas.1 i, hfeas.2.1 i]
  have hsum_zero : ∑ i : Fin n, αStar i = 0 := by
    have h := hfeas.2.2.1
    have hterm : ∀ i : Fin n, αStar i * Y i = (-c) * αStar i := fun i ↦ by
      rcases hc with rfl | rfl <;> rcases hY i with h1 | h1
      · rw [h1, hαc i h1]; ring
      · rw [h1]; ring
      · rw [h1]; ring
      · rw [h1, hαc i h1]; ring
    simp_rw [hterm, ← Finset.mul_sum, mul_eq_zero] at h
    refine h.resolve_left ?_
    rcases hc with rfl | rfl <;> norm_num
  have hα_zero : αStar = 0 := by
    ext i
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hfeas.1 j).mp hsum_zero i
      (Finset.mem_univ i)
  have hf_zero : svmDualWeight H X Y αStar = 0 := by
    rw [svmDualWeight_def, hα_zero]
    simp
  have hdual_zero : svmDualObj H X Y αStar = 0 := by
    rw [svmDualObj_def, hα_zero]
    simp
  refine ⟨c, ?_⟩
  rw [hf_zero, hdual_zero, svmPrimalObjReal_def, norm_zero, sq, mul_zero, mul_zero, zero_add]
  have hrisk0 : orderedRiskReal A (svmHingeVec X Y (0 : H) c) = 0 := by
    refine le_antisymm ?_ (orderedRiskReal_nonneg_of_nonneg hAne hAsub fun _ ↦ le_max_right _ _)
    refine csSup_le (hAne.image _) ?_
    rintro _ ⟨μ, hμ, rfl⟩
    refine le_of_eq (Finset.sum_eq_zero fun i _ ↦ ?_)
    rcases hY i with hYi | hYi
    · rcases hc with rfl | rfl
      · rw [hμc_zero μ hμ i hYi, zero_mul]
      · simp [svmHingeVec_apply, hYi]
    · rcases hc with rfl | rfl
      · simp [svmHingeVec_apply, hYi]
      · rw [hμc_zero μ hμ i hYi, zero_mul]
  rw [hrisk0, mul_zero]

private lemma exists_svmPrimal_min_of_dual {n : ℕ} {A : Set (Fin n → ℝ)} (hAne : A.Nonempty)
    (hAconv : Convex ℝ A) (hAsub : A ⊆ simplex n) (X : Fin n → XDom) {Y : Fin n → ℝ}
    (hY : ∀ i, Y i = 1 ∨ Y i = -1) {lam : ℝ} (hlam : 0 < lam) {αStar βStar : Fin n → ℝ}
    (hfeas : IsSVMDualFeasible A Y lam αStar βStar)
    (hval_eq : (⨅ p : H × ℝ, (svmPrimalObjReal A X Y lam p.1 p.2 : EReal)) =
      (svmDualObj H X Y αStar : EReal)) :
    ∃ b₁ : ℝ,
      svmPrimalObjReal A X Y lam (svmDualWeight H X Y αStar) b₁ = svmDualObj H X Y αStar := by
  let fStar : H := svmDualWeight H X Y αStar
  by_cases hpos : (∃ μ ∈ A, 0 < ∑ i ∈ Finset.univ.filter (fun i ↦ Y i = 1), μ i) ∧
      (∃ μ ∈ A, 0 < ∑ i ∈ Finset.univ.filter (fun i ↦ Y i = -1), μ i)
  · obtain ⟨⟨μ₁, hμ₁A, hμ₁_pos⟩, ⟨μ₂, hμ₂A, hμ₂_pos⟩⟩ := hpos
    let μ₀ : Fin n → ℝ := (1 / 2 : ℝ) • μ₁ + (1 / 2 : ℝ) • μ₂
    have hμ₀A : μ₀ ∈ A := hAconv hμ₁A hμ₂A (by norm_num) (by norm_num) (by norm_num)
    let cPos : ℝ := ∑ i ∈ Finset.univ.filter (fun i ↦ Y i = 1), μ₀ i
    let cNeg : ℝ := ∑ i ∈ Finset.univ.filter (fun i ↦ Y i = -1), μ₀ i
    have hcPos : 0 < cPos := by
      have hsum : cPos = (1 / 2 : ℝ) * (∑ i ∈ Finset.univ.filter (fun i ↦ Y i = 1), μ₁ i) +
          (1 / 2 : ℝ) * (∑ i ∈ Finset.univ.filter (fun i ↦ Y i = 1), μ₂ i) := by
        simp only [cPos, μ₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum]
      have hnn : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ Y i = 1), μ₂ i :=
        Finset.sum_nonneg fun i _ ↦ (mem_simplex_iff.mp (hAsub hμ₂A)).1 i
      nlinarith
    have hcNeg : 0 < cNeg := by
      have hsum : cNeg = (1 / 2 : ℝ) * (∑ i ∈ Finset.univ.filter (fun i ↦ Y i = -1), μ₁ i) +
          (1 / 2 : ℝ) * (∑ i ∈ Finset.univ.filter (fun i ↦ Y i = -1), μ₂ i) := by
        simp only [cNeg, μ₀, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum]
      have hnn : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i ↦ Y i = -1), μ₁ i :=
        Finset.sum_nonneg fun i _ ↦ (mem_simplex_iff.mp (hAsub hμ₁A)).1 i
      nlinarith
    have hseq : ∀ k : ℕ, ∃ p : H × ℝ,
        svmPrimalObjReal A X Y lam p.1 p.2 < svmDualObj H X Y αStar + ((k : ℝ) + 1)⁻¹ :=
      fun k ↦ by
        have hlt : (⨅ p : H × ℝ, (svmPrimalObjReal A X Y lam p.1 p.2 : EReal)) <
            ((svmDualObj H X Y αStar + ((k : ℝ) + 1)⁻¹ : ℝ) : EReal) := by
          rw [hval_eq, EReal.coe_lt_coe_iff]
          linarith [show (0 : ℝ) < ((k : ℝ) + 1)⁻¹ from by positivity]
        obtain ⟨p, hp⟩ := iInf_lt_iff.mp hlt
        exact ⟨p, EReal.coe_lt_coe_iff.mp hp⟩
    choose seq hseq_lt using hseq
    let f_seq : ℕ → H := fun k ↦ (seq k).1
    let b_seq : ℕ → ℝ := fun k ↦ (seq k).2
    have hgap_seq : ∀ k : ℕ, (1 / 2 : ℝ) * ‖f_seq k - fStar‖ ^ 2 ≤ ((k : ℝ) + 1)⁻¹ := fun k ↦ by
      have hgap := svm_gap_identity X Y lam hfeas (f_seq k) (b_seq k)
      have ht2 : 0 ≤ lam * orderedRiskReal A (svmHingeVec X Y (f_seq k) (b_seq k)) -
          (αStar + βStar) ⬝ᵥ svmHingeVec X Y (f_seq k) (b_seq k) := by
        have hμStar : (fun i ↦ (αStar i + βStar i) / lam) ⬝ᵥ svmHingeVec X Y (f_seq k) (b_seq k) ≤
            orderedRiskReal A (svmHingeVec X Y (f_seq k) (b_seq k)) :=
          le_csSup (bddAbove_dotProduct_of_subset_simplex hAsub _) ⟨_, hfeas.2.2.2, rfl⟩
        have hmul := mul_le_mul_of_nonneg_left hμStar hlam.le
        have heq :
            lam * ((fun i ↦ (αStar i + βStar i) / lam) ⬝ᵥ svmHingeVec X Y (f_seq k) (b_seq k)) =
              (αStar + βStar) ⬝ᵥ svmHingeVec X Y (f_seq k) (b_seq k) := by
          simp only [dotProduct, Pi.add_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          field_simp [hlam.ne']
        linarith
      have ht3 : 0 ≤ ∑ i : Fin n, αStar i *
          (svmHingeVec X Y (f_seq k) (b_seq k) i -
            (1 - Y i * ((f_seq k) (X i) - b_seq k))) :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (hfeas.1 i) (sub_nonneg.mpr (le_max_left _ _))
      have ht4 : 0 ≤ ∑ i : Fin n, βStar i * svmHingeVec X Y (f_seq k) (b_seq k) i :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (hfeas.2.1 i) (le_max_right _ _)
      linarith [hseq_lt k]
    have hf_tend : Tendsto f_seq atTop (𝓝 fStar) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show (0 : ℝ) < (1 / 2 : ℝ) * ε ^ 2 by positivity)
      refine ⟨N, fun k hk ↦ ?_⟩
      have hinv : ((k : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
      have hsq : ‖f_seq k - fStar‖ ^ 2 < ε ^ 2 := by
        have hle := (hgap_seq k).trans hinv
        rw [one_div] at hN
        linarith
      rw [dist_eq_norm]
      nlinarith [norm_nonneg (f_seq k - fStar)]
    have hf_norm_bdd : ∃ M_f : ℝ, ∀ k : ℕ, ‖f_seq k‖ ≤ M_f := by
      refine ⟨‖fStar‖ + Real.sqrt 2, fun k ↦ ?_⟩
      have h1 : ((k : ℝ) + 1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [show (0 : ℝ) ≤ k by positivity])
      have h2 : ‖f_seq k - fStar‖ ^ 2 ≤ 2 := by linarith [hgap_seq k]
      have h3 : ‖f_seq k - fStar‖ ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le h2
      calc ‖f_seq k‖ = ‖(f_seq k - fStar) + fStar‖ := by rw [sub_add_cancel]
        _ ≤ ‖f_seq k - fStar‖ + ‖fStar‖ := norm_add_le _ _
        _ ≤ ‖fStar‖ + Real.sqrt 2 := by linarith
    obtain ⟨M_f, hM_f⟩ := hf_norm_bdd
    let M_eval : ℝ := ∑ i : Fin n, M_f * ‖RKHS.kerFun H (X i) (1 : ℝ)‖
    have heval_le : ∀ k : ℕ, ∀ i : Fin n, |f_seq k (X i)| ≤ M_eval := fun k i ↦ by
      have h1 : |f_seq k (X i)| = |⟪f_seq k, RKHS.kerFun H (X i) (1 : ℝ)⟫_ℝ| := by
        simp [RKHS.inner_kerFun]
      have h2 : |⟪f_seq k, RKHS.kerFun H (X i) (1 : ℝ)⟫_ℝ| ≤
          ‖f_seq k‖ * ‖RKHS.kerFun H (X i) (1 : ℝ)‖ := abs_real_inner_le_norm _ _
      have h3 : ‖f_seq k‖ * ‖RKHS.kerFun H (X i) (1 : ℝ)‖ ≤
          M_f * ‖RKHS.kerFun H (X i) (1 : ℝ)‖ :=
        mul_le_mul_of_nonneg_right (hM_f k) (norm_nonneg _)
      exact (h1.trans_le (h2.trans h3)).trans
        (Finset.single_le_sum
          (f := fun j : Fin n ↦ M_f * ‖RKHS.kerFun H (X j) (1 : ℝ)‖)
          (fun j _ ↦ mul_nonneg ((norm_nonneg _).trans (hM_f 0)) (norm_nonneg _))
          (Finset.mem_univ i))
    let Vtop : ℝ := svmDualObj H X Y αStar + 1
    let B : ℝ := max (max 0 ((Vtop / lam) / cPos + M_eval - 1))
      (max 0 ((Vtop / lam) / cNeg + M_eval - 1))
    have hb_bdd : ∀ k : ℕ, b_seq k ∈ Set.Icc (-B) B := fun k ↦ by
      have hval_lt : svmPrimalObjReal A X Y lam (f_seq k) (b_seq k) ≤ Vtop := by
        have h1 : ((k : ℝ) + 1)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by linarith [show (0 : ℝ) ≤ k by positivity])
        exact (hseq_lt k).le.trans (by dsimp [Vtop]; linarith)
      have hrisk_le : lam * orderedRiskReal A (svmHingeVec X Y (f_seq k) (b_seq k)) ≤ Vtop := by
        have hnn : 0 ≤ (1 / 2 : ℝ) * ‖f_seq k‖ ^ 2 := by positivity
        rw [svmPrimalObjReal_def] at hval_lt
        linarith
      have hdot_le : μ₀ ⬝ᵥ svmHingeVec X Y (f_seq k) (b_seq k) ≤ Vtop / lam := by
        have h1 : μ₀ ⬝ᵥ svmHingeVec X Y (f_seq k) (b_seq k) ≤
            orderedRiskReal A (svmHingeVec X Y (f_seq k) (b_seq k)) :=
          le_csSup (bddAbove_dotProduct_of_subset_simplex hAsub _) ⟨μ₀, hμ₀A, rfl⟩
        exact h1.trans ((le_div_iff₀ hlam).mpr (by linarith))
      have hb_pos : b_seq k ≤ B := by
        have hsum_pos : ∑ i ∈ Finset.univ.filter (fun i ↦ Y i = 1),
            μ₀ i * svmHingeVec X Y (f_seq k) (b_seq k) i ≤ Vtop / lam := by
          have hsub : ∑ i ∈ Finset.univ.filter (fun i ↦ Y i = 1),
              μ₀ i * svmHingeVec X Y (f_seq k) (b_seq k) i ≤
              μ₀ ⬝ᵥ svmHingeVec X Y (f_seq k) (b_seq k) :=
            Finset.sum_le_univ_sum_of_nonneg fun i ↦
              mul_nonneg ((mem_simplex_iff.mp (hAsub hμ₀A)).1 i) (le_max_right _ _)
          exact hsub.trans hdot_le
        have hlow : cPos * (1 - M_eval + b_seq k) ≤
            ∑ i ∈ Finset.univ.filter (fun i ↦ Y i = 1),
              μ₀ i * svmHingeVec X Y (f_seq k) (b_seq k) i := by
          dsimp only [cPos]
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hYi : Y i = 1 := (Finset.mem_filter.mp hi).2
          have hhinge : 1 - M_eval + b_seq k ≤ svmHingeVec X Y (f_seq k) (b_seq k) i := by
            rw [svmHingeVec_apply, hYi, one_mul]
            refine le_trans ?_ (le_max_left _ _)
            linarith [(abs_le.mp (heval_le k i)).2]
          exact mul_le_mul_of_nonneg_left hhinge ((mem_simplex_iff.mp (hAsub hμ₀A)).1 i)
        have hdiv : 1 - M_eval + b_seq k ≤ (Vtop / lam) / cPos :=
          (le_div_iff₀' hcPos).mpr (hlow.trans hsum_pos)
        have hle : b_seq k ≤ (Vtop / lam) / cPos + M_eval - 1 := by linarith
        exact hle.trans ((le_max_right _ _).trans (le_max_left _ _))
      have hb_neg : -B ≤ b_seq k := by
        have hsum_neg : ∑ i ∈ Finset.univ.filter (fun i ↦ Y i = -1),
            μ₀ i * svmHingeVec X Y (f_seq k) (b_seq k) i ≤ Vtop / lam := by
          have hsub : ∑ i ∈ Finset.univ.filter (fun i ↦ Y i = -1),
              μ₀ i * svmHingeVec X Y (f_seq k) (b_seq k) i ≤
              μ₀ ⬝ᵥ svmHingeVec X Y (f_seq k) (b_seq k) :=
            Finset.sum_le_univ_sum_of_nonneg fun i ↦
              mul_nonneg ((mem_simplex_iff.mp (hAsub hμ₀A)).1 i) (le_max_right _ _)
          exact hsub.trans hdot_le
        have hlow : cNeg * (1 - M_eval - b_seq k) ≤
            ∑ i ∈ Finset.univ.filter (fun i ↦ Y i = -1),
              μ₀ i * svmHingeVec X Y (f_seq k) (b_seq k) i := by
          dsimp only [cNeg]
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hYi : Y i = -1 := (Finset.mem_filter.mp hi).2
          have hhinge : 1 - M_eval - b_seq k ≤ svmHingeVec X Y (f_seq k) (b_seq k) i := by
            rw [svmHingeVec_apply, hYi]
            refine le_trans ?_ (le_max_left _ _)
            linarith [(abs_le.mp (heval_le k i)).1]
          exact mul_le_mul_of_nonneg_left hhinge ((mem_simplex_iff.mp (hAsub hμ₀A)).1 i)
        have hdiv : 1 - M_eval - b_seq k ≤ (Vtop / lam) / cNeg :=
          (le_div_iff₀' hcNeg).mpr (hlow.trans hsum_neg)
        have hle : -b_seq k ≤ (Vtop / lam) / cNeg + M_eval - 1 := by linarith
        have hleB : -b_seq k ≤ B := hle.trans ((le_max_right _ _).trans (le_max_right _ _))
        linarith
      exact ⟨hb_neg, hb_pos⟩
    obtain ⟨b₁, -, φ, hφ_strict, hb_tend⟩ := isCompact_Icc.tendsto_subseq hb_bdd
    have hf_sub : Tendsto (fun m ↦ f_seq (φ m)) atTop (𝓝 fStar) :=
      hf_tend.comp hφ_strict.tendsto_atTop
    have hp_tend : Tendsto (fun m ↦ (f_seq (φ m), b_seq (φ m))) atTop (𝓝 (fStar, b₁)) :=
      hf_sub.prodMk_nhds hb_tend
    have hobj_tend : Tendsto (fun m ↦ svmPrimalObjReal A X Y lam (f_seq (φ m)) (b_seq (φ m)))
        atTop (𝓝 (svmPrimalObjReal A X Y lam fStar b₁)) :=
      (continuous_svmPrimalObjReal hAne hAsub X Y lam).continuousAt.tendsto.comp hp_tend
    have hge_dual : svmDualObj H X Y αStar ≤ svmPrimalObjReal A X Y lam fStar b₁ := by
      have h1 : (svmDualObj H X Y αStar : EReal) ≤
          (svmPrimalObjReal A X Y lam fStar b₁ : EReal) :=
        hval_eq ▸ iInf_le (fun p : H × ℝ ↦ (svmPrimalObjReal A X Y lam p.1 p.2 : EReal))
          (fStar, b₁)
      exact EReal.coe_le_coe_iff.mp h1
    have hle_dual : svmPrimalObjReal A X Y lam fStar b₁ ≤ svmDualObj H X Y αStar := by
      have htend_rhs : Tendsto (fun m ↦ svmDualObj H X Y αStar + ((φ m : ℝ) + 1)⁻¹)
          atTop (𝓝 (svmDualObj H X Y αStar)) := by
        have hinv : Tendsto (fun m ↦ ((φ m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1
            (tendsto_natCast_atTop_atTop.comp hφ_strict.tendsto_atTop)))
        simpa using tendsto_const_nhds.add hinv
      exact le_of_tendsto_of_tendsto hobj_tend htend_rhs
        (Eventually.of_forall fun m ↦ (hseq_lt (φ m)).le)
    exact ⟨b₁, le_antisymm hle_dual hge_dual⟩
  · have hzero : ∀ c : ℝ, (¬ ∃ μ ∈ A, 0 < ∑ i ∈ Finset.univ.filter (fun i ↦ Y i = c), μ i) →
        ∀ μ ∈ A, ∀ i, Y i = c → μ i = 0 := fun c hμ_not μ hμ i hYi ↦ by
      push Not at hμ_not
      have hsum0 : ∑ j ∈ Finset.univ.filter (fun j ↦ Y j = c), μ j ≤ 0 := hμ_not μ hμ
      have hnn : ∀ j ∈ Finset.univ.filter (fun j ↦ Y j = c), 0 ≤ μ j :=
        fun j _ ↦ (mem_simplex_iff.mp (hAsub hμ)).1 j
      exact le_antisymm
        ((Finset.single_le_sum hnn (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hYi⟩)).trans hsum0)
        ((mem_simplex_iff.mp (hAsub hμ)).1 i)
    rw [not_and_or] at hpos
    rcases hpos with h1 | h2
    · exact exists_svmPrimal_min_of_class_zero hAne hAsub X hY hlam hfeas (Or.inl rfl)
        (hzero 1 h1)
    · exact exists_svmPrimal_min_of_class_zero hAne hAsub X hY hlam hfeas (Or.inr rfl)
        (hzero (-1) h2)

/-- Characterization of when the support-vector index set `svmSupportSetJ α β` is empty for
nonnegative dual variables `(α, β)` (`prop:svm-reformulation`). -/
theorem svmSupportSetJ_eq_empty_iff {n : ℕ} {α β : Fin n → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hβ : ∀ i, 0 ≤ β i) :
    svmSupportSetJ α β = ∅ ↔ ∀ i, α i = 0 ∨ β i = 0 := by
  rw [Set.eq_empty_iff_forall_notMem]
  refine forall_congr' fun i ↦ ?_
  rw [mem_svmSupportSetJ_iff, not_and_or, not_lt, not_lt,
    le_antisymm_iff, le_antisymm_iff]
  simp [hα i, hβ i]

variable (H) in
/-- Bias estimate $b^\star$ obtained by averaging $\sum_i \alpha_i Y_i \kappa(X_i, X_j) - Y_j$ over
all $j \in \mathcal{J} = \{j \in [n] : \alpha_j > 0,\, \beta_j > 0\}$
(`content-old/appendix/svm.tex`, Footnote 5, line 40). -/
def svmBiasAvg {n : ℕ} (X : Fin n → XDom) (Y α β : Fin n → ℝ) : ℝ :=
  let J := Finset.univ.filter (fun j : Fin n ↦ 0 < α j ∧ 0 < β j)
  (J.card : ℝ)⁻¹ * ∑ j ∈ J, ((∑ i : Fin n, α i * Y i * RKHS.kernel H (X i) (X j) 1) - Y j)

/-- Definitional unfolding of `svmBiasAvg`. -/
lemma svmBiasAvg_def {n : ℕ} (X : Fin n → XDom) (Y α β : Fin n → ℝ) :
    svmBiasAvg H X Y α β =
      ((Finset.univ.filter (fun j : Fin n ↦ 0 < α j ∧ 0 < β j)).card : ℝ)⁻¹ *
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ 0 < α j ∧ 0 < β j),
          ((∑ i : Fin n, α i * Y i * RKHS.kernel H (X i) (X j) 1) - Y j) :=
  rfl

/-- **Proposition 3 (`prop:svm-reformulation`, repaired under closed convex `A ⊆ simplex n`)**:
for any nonempty closed convex ambiguity set `A ⊆ simplex n`, RKHS `H`, labels `Y_i ∈ {-1, 1}`,
and `lam > 0`:
1. Strong duality holds between the ordered-risk SVM primal (`eq:primal-problem`) and the
   quadratic dual (`eq:svm-dual-problem`).
2. Dual maximizers `(αStar, βStar)` exist.
3. For every dual maximizer `(αStar, βStar)`, `fStar = svmDualWeight H X Y αStar` is the unique RKHS
   component of all global primal minimizers, every primal minimizer `(f, b)` satisfies
   `b = ∑ i, αStar i * Y i * RKHS.kernel H (X i) (X j) 1 - Y j` for all
   `j ∈ svmSupportSetJ αStar βStar`, any such `b` yields a global primal minimizer when
   `(svmSupportSetJ αStar βStar).Nonempty`, and when `svmSupportSetJ αStar βStar = ∅` any `bStar`
   minimizing `b ↦ svmPrimalObjReal A X Y lam fStar b` yields a global primal minimizer (and at
   least one exists). -/
theorem svm_reformulation {n : ℕ} {A : Set (Fin n → ℝ)} (hAne : A.Nonempty)
    (hAclosed : IsClosed A) (hAconv : Convex ℝ A) (hAsub : A ⊆ simplex n)
    (X : Fin n → XDom) {Y : Fin n → ℝ} (hY : ∀ i, Y i = 1 ∨ Y i = -1)
    {lam : ℝ} (hlam : 0 < lam) :
    ((⨅ p : H × ℝ, svmPrimalObj A X Y lam p.1 p.2) =
      ⨆ p : {p : (Fin n → ℝ) × (Fin n → ℝ) // IsSVMDualFeasible A Y lam p.1 p.2},
        (svmDualObj H X Y p.1.1 : EReal)) ∧
    (∃ αStar βStar : Fin n → ℝ, IsSVMDualFeasible A Y lam αStar βStar ∧
      ∀ α β : Fin n → ℝ, IsSVMDualFeasible A Y lam α β →
        svmDualObj H X Y α ≤ svmDualObj H X Y αStar) ∧
    (∀ αStar βStar : Fin n → ℝ, IsSVMDualFeasible A Y lam αStar βStar →
      (∀ α β : Fin n → ℝ, IsSVMDualFeasible A Y lam α β →
        svmDualObj H X Y α ≤ svmDualObj H X Y αStar) →
      let fStar := svmDualWeight H X Y αStar
      (∃ b₁ : ℝ, IsMinOn (fun p : H × ℝ ↦ svmPrimalObjReal A X Y lam p.1 p.2) Set.univ
          (fStar, b₁) ∧
        svmPrimalObjReal A X Y lam fStar b₁ = svmDualObj H X Y αStar) ∧
      (∀ f b, IsMinOn (fun p : H × ℝ ↦ svmPrimalObjReal A X Y lam p.1 p.2) Set.univ (f, b) →
        f = fStar ∧
          ∀ j ∈ svmSupportSetJ αStar βStar,
            b = (∑ i : Fin n, αStar i * Y i * RKHS.kernel H (X i) (X j) 1) - Y j) ∧
      (∀ j ∈ svmSupportSetJ αStar βStar,
        let bStar := (∑ i : Fin n, αStar i * Y i * RKHS.kernel H (X i) (X j) 1) - Y j
        IsMinOn (fun p : H × ℝ ↦ svmPrimalObjReal A X Y lam p.1 p.2) Set.univ (fStar, bStar)) ∧
      (svmSupportSetJ αStar βStar = ∅ →
        ∀ bStar : ℝ, IsMinOn (fun b ↦ svmPrimalObjReal A X Y lam fStar b) Set.univ bStar →
          IsMinOn (fun p : H × ℝ ↦ svmPrimalObjReal A X Y lam p.1 p.2) Set.univ (fStar, bStar))) :=
  by
  have hprimal_coe : ∀ p : H × ℝ,
      svmPrimalObj A X Y lam p.1 p.2 = (svmPrimalObjReal A X Y lam p.1 p.2 : EReal) :=
    fun p ↦ svmPrimalObj_eq_coe hAne hAsub X Y lam p.1 p.2
  have hstrong : (⨅ p : H × ℝ, (svmPrimalObjReal A X Y lam p.1 p.2 : EReal)) =
      ⨆ p : {p : (Fin n → ℝ) × (Fin n → ℝ) // IsSVMDualFeasible A Y lam p.1 p.2},
        (svmDualObj H X Y p.1.1 : EReal) :=
    svm_fenchel_strong_duality hAne hAclosed hAconv hAsub X Y hlam
  obtain ⟨α₀, β₀, hfeas₀, hmax₀⟩ := exists_svmDual_max (H := H) hAne hAclosed hAsub X Y hlam
  have hsup_eq_max :
      (⨆ p : {p : (Fin n → ℝ) × (Fin n → ℝ) // IsSVMDualFeasible A Y lam p.1 p.2},
        (svmDualObj H X Y p.1.1 : EReal)) = (svmDualObj H X Y α₀ : EReal) := by
    apply le_antisymm
    · refine iSup_le ?_
      rintro ⟨⟨α, β⟩, h⟩
      exact EReal.coe_le_coe_iff.mpr (hmax₀ α β h)
    · exact le_iSup
        (fun p : {p : (Fin n → ℝ) × (Fin n → ℝ) // IsSVMDualFeasible A Y lam p.1 p.2} ↦
          (svmDualObj H X Y p.1.1 : EReal)) ⟨(α₀, β₀), hfeas₀⟩
  refine ⟨?_, ⟨α₀, β₀, hfeas₀, hmax₀⟩, ?_⟩
  · simpa only [hprimal_coe] using hstrong
  · intro αStar βStar hfeasStar hmaxStar
    have hopt_eq : svmDualObj H X Y αStar = svmDualObj H X Y α₀ :=
      le_antisymm (hmax₀ αStar βStar hfeasStar) (hmaxStar α₀ β₀ hfeas₀)
    have hval_eq : (⨅ p : H × ℝ, (svmPrimalObjReal A X Y lam p.1 p.2 : EReal)) =
        (svmDualObj H X Y αStar : EReal) := by
      rw [hstrong, hsup_eq_max, hopt_eq]
    have hgap_ge : ∀ f b, svmDualObj H X Y αStar ≤ svmPrimalObjReal A X Y lam f b := fun f b ↦ by
      have hle := hval_eq.symm.trans_le
        (iInf_le (fun p : H × ℝ ↦ (svmPrimalObjReal A X Y lam p.1 p.2 : EReal)) (f, b))
      exact EReal.coe_le_coe_iff.mp hle
    obtain ⟨b₁, hb₁⟩ := exists_svmPrimal_min_of_dual hAne hAconv hAsub X hY hlam
      hfeasStar hval_eq
    have hb₁_min : IsMinOn (fun p : H × ℝ ↦ svmPrimalObjReal A X Y lam p.1 p.2) Set.univ
        (svmDualWeight H X Y αStar, b₁) := by
      intro p _
      change svmPrimalObjReal A X Y lam (svmDualWeight H X Y αStar) b₁ ≤
        svmPrimalObjReal A X Y lam p.1 p.2
      rw [hb₁]
      exact hgap_ge p.1 p.2
    have hchar : ∀ f b,
        IsMinOn (fun p : H × ℝ ↦ svmPrimalObjReal A X Y lam p.1 p.2) Set.univ (f, b) →
          f = svmDualWeight H X Y αStar ∧ ∀ j ∈ svmSupportSetJ αStar βStar,
            b = (∑ i : Fin n, αStar i * Y i * RKHS.kernel H (X i) (X j) 1) - Y j :=
      fun f b hmin ↦ by
        have hval : svmPrimalObjReal A X Y lam f b = svmDualObj H X Y αStar :=
          le_antisymm ((hmin (Set.mem_univ (svmDualWeight H X Y αStar, b₁))).trans_eq hb₁)
            (hgap_ge f b)
        have hgap := svm_gap_identity X Y lam hfeasStar f b
        rw [hval, sub_self] at hgap
        have ht1_nn : 0 ≤ (1 / 2 : ℝ) * ‖f - svmDualWeight H X Y αStar‖ ^ 2 := by positivity
        have ht2_nn : 0 ≤ lam * orderedRiskReal A (svmHingeVec X Y f b) -
            (αStar + βStar) ⬝ᵥ svmHingeVec X Y f b := by
          have hμStar : (fun i ↦ (αStar i + βStar i) / lam) ⬝ᵥ svmHingeVec X Y f b ≤
              orderedRiskReal A (svmHingeVec X Y f b) :=
            le_csSup (bddAbove_dotProduct_of_subset_simplex hAsub _) ⟨_, hfeasStar.2.2.2, rfl⟩
          have hmul := mul_le_mul_of_nonneg_left hμStar hlam.le
          have heq : lam * ((fun i ↦ (αStar i + βStar i) / lam) ⬝ᵥ svmHingeVec X Y f b) =
              (αStar + βStar) ⬝ᵥ svmHingeVec X Y f b := by
            simp only [dotProduct, Pi.add_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            field_simp [hlam.ne']
          linarith
        have hterm3 : ∀ i : Fin n, 0 ≤ αStar i *
            (svmHingeVec X Y f b i - (1 - Y i * (f (X i) - b))) := fun i ↦
          mul_nonneg (hfeasStar.1 i) (sub_nonneg.mpr (le_max_left _ _))
        have ht3_nn : 0 ≤ ∑ i : Fin n, αStar i *
            (svmHingeVec X Y f b i - (1 - Y i * (f (X i) - b))) :=
          Finset.sum_nonneg fun i _ ↦ hterm3 i
        have hterm4 : ∀ i : Fin n, 0 ≤ βStar i * svmHingeVec X Y f b i := fun i ↦
          mul_nonneg (hfeasStar.2.1 i) (le_max_right _ _)
        have ht4_nn : 0 ≤ ∑ i : Fin n, βStar i * svmHingeVec X Y f b i :=
          Finset.sum_nonneg fun i _ ↦ hterm4 i
        have ht1_0 : (1 / 2 : ℝ) * ‖f - svmDualWeight H X Y αStar‖ ^ 2 = 0 := by linarith
        have ht3_0 : ∑ i : Fin n, αStar i *
            (svmHingeVec X Y f b i - (1 - Y i * (f (X i) - b))) = 0 := by linarith
        have ht4_0 : ∑ i : Fin n, βStar i * svmHingeVec X Y f b i = 0 := by linarith
        have hf_eq : f = svmDualWeight H X Y αStar := by
          have hnorm0 : ‖f - svmDualWeight H X Y αStar‖ = 0 := by nlinarith
          exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
        refine ⟨hf_eq, fun j ⟨hjα, hjβ⟩ ↦ ?_⟩
        have h3j :=
          (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hterm3 i).mp ht3_0 j (Finset.mem_univ j)
        have h4j :=
          (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hterm4 i).mp ht4_0 j (Finset.mem_univ j)
        have hsj : svmHingeVec X Y f b j = 0 := (mul_eq_zero.mp h4j).resolve_left hjβ.ne'
        have hhinge_eq : svmHingeVec X Y f b j - (1 - Y j * (f (X j) - b)) = 0 :=
          (mul_eq_zero.mp h3j).resolve_left hjα.ne'
        rw [hsj, zero_sub, neg_eq_zero, sub_eq_zero] at hhinge_eq
        have hYsq : Y j * Y j = 1 := by
          rcases hY j with hj1 | hj1 <;> rw [hj1] <;> norm_num
        have hmul := congrArg (Y j * ·) hhinge_eq.symm
        rw [← mul_assoc, hYsq, one_mul, mul_one] at hmul
        have hfXj : f (X j) = ∑ i : Fin n, αStar i * Y i * RKHS.kernel H (X i) (X j) 1 := by
          rw [hf_eq, svmDualWeight_apply]
        linarith
    refine ⟨⟨b₁, hb₁_min, hb₁⟩, hchar, fun j hj ↦ ?_, fun _ bStar hbStar_min ↦ ?_⟩
    · have hb₁_eq := (hchar (svmDualWeight H X Y αStar) b₁ hb₁_min).2 j hj
      simpa only [← hb₁_eq] using hb₁_min
    · rintro ⟨f, b⟩ _
      change svmPrimalObjReal A X Y lam (svmDualWeight H X Y αStar) bStar ≤
        svmPrimalObjReal A X Y lam f b
      exact (hbStar_min (Set.mem_univ b₁)).trans (hb₁_min (Set.mem_univ (f, b)))

/-- **Footnote 5 (`content-old/appendix/svm.tex`, line 40)**: when `(svmSupportSetJ αStar βStar)` is
nonempty for a dual maximizer `(αStar, βStar)`, averaging the bias values over `j ∈ J` yields a
global primal minimizer `(svmDualWeight H X Y αStar, svmBiasAvg H X Y αStar βStar)`. -/
theorem svm_reformulation_biasAvg {n : ℕ} {A : Set (Fin n → ℝ)} (hAne : A.Nonempty)
    (hAclosed : IsClosed A) (hAconv : Convex ℝ A) (hAsub : A ⊆ simplex n)
    (X : Fin n → XDom) {Y : Fin n → ℝ} (hY : ∀ i, Y i = 1 ∨ Y i = -1)
    {lam : ℝ} (hlam : 0 < lam) {αStar βStar : Fin n → ℝ}
    (hfeas : IsSVMDualFeasible A Y lam αStar βStar)
    (hmax : ∀ α β : Fin n → ℝ, IsSVMDualFeasible A Y lam α β →
      svmDualObj H X Y α ≤ svmDualObj H X Y αStar)
    (hJ : (svmSupportSetJ αStar βStar).Nonempty) :
    IsMinOn (fun p : H × ℝ ↦ svmPrimalObjReal A X Y lam p.1 p.2) Set.univ
      (svmDualWeight H X Y αStar, svmBiasAvg H X Y αStar βStar) := by
  have href := (svm_reformulation (H := H) hAne hAclosed hAconv hAsub X hY hlam).2.2
    αStar βStar hfeas hmax
  obtain ⟨b₁, hb₁_min, -⟩ := href.1
  have hb₁_eq : ∀ j ∈ svmSupportSetJ αStar βStar,
      (∑ i : Fin n, αStar i * Y i * RKHS.kernel H (X i) (X j) 1) - Y j = b₁ :=
    fun j hj ↦ ((href.2.1 _ b₁ hb₁_min).2 j hj).symm
  let J : Finset (Fin n) := Finset.univ.filter (fun j : Fin n ↦ 0 < αStar j ∧ 0 < βStar j)
  obtain ⟨j₀, hj₀⟩ := hJ
  have hJ_ne : J.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
  have havg : svmBiasAvg H X Y αStar βStar = b₁ := by
    rw [svmBiasAvg_def]
    change (J.card : ℝ)⁻¹ *
        ∑ j ∈ J, ((∑ i : Fin n, αStar i * Y i * RKHS.kernel H (X i) (X j) 1) - Y j) = b₁
    have hsum : (∑ j ∈ J, ((∑ i : Fin n, αStar i * Y i * RKHS.kernel H (X i) (X j) 1) - Y j)) =
        ∑ _ ∈ J, b₁ :=
      Finset.sum_congr rfl fun j hj ↦ hb₁_eq j (Finset.mem_filter.mp hj).2
    rw [hsum, Finset.sum_const, nsmul_eq_mul,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hJ_ne.card_pos.ne')]
  simpa only [havg] using hb₁_min

/-- Unconditional non-degenerate joint-hypothesis witness for `svm_reformulation` and
`svm_reformulation_biasAvg`, with linear kernel `κ(x, y) = x * y`, `n = 2`, `A = simplex 2`,
`X = ![1, -1]`, `Y = ![1, -1]`, `lam = 2`, `αStar = ![1 / 2, 1 / 2]`, `βStar = ![1 / 2, 1 / 2]`,
and nonempty support set `svmSupportSetJ αStar βStar`. -/
theorem exists_svm_reformulation_witness :
    let K := RKHS.outerKernel ℝ (id : ℝ → ℝ)
    let HEx := RKHS.OfKernel K
    let A : Set (Fin 2 → ℝ) := simplex 2
    let X : Fin 2 → ℝ := ![1, -1]
    let Y : Fin 2 → ℝ := ![1, -1]
    let lam : ℝ := 2
    let αStar : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let βStar : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    Function.Injective X ∧
      A.Nonempty ∧ IsClosed A ∧ Convex ℝ A ∧ A ⊆ simplex 2 ∧ Convex.IsPermInvariant A ∧
      (∀ i, Y i = 1 ∨ Y i = -1) ∧ 0 < lam ∧
      IsSVMDualFeasible A Y lam αStar βStar ∧
      (∀ α β : Fin 2 → ℝ, IsSVMDualFeasible A Y lam α β →
        svmDualObj HEx X Y α ≤ svmDualObj HEx X Y αStar) ∧
      (svmSupportSetJ αStar βStar).Nonempty ∧
      IsMinOn (fun p : HEx × ℝ ↦ svmPrimalObjReal A X Y lam p.1 p.2) Set.univ
        (svmDualWeight HEx X Y αStar, svmBiasAvg HEx X Y αStar βStar) := by
  intro K HEx A X Y lam αStar βStar
  have hXinj : Function.Injective X := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · norm_num [X] at hij
    · norm_num [X] at hij
    · rfl
  have hAne : A.Nonempty := ⟨fun _ ↦ (2 : ℝ)⁻¹, barycenter_mem_simplex (by omega : 0 < 2)⟩
  have hAclosed : IsClosed A := isClosed_simplex 2
  have hAconv : Convex ℝ A := convex_simplex 2
  have hAsub : A ⊆ simplex 2 := Subset.rfl
  have hAperm : Convex.IsPermInvariant A := isPermInvariant_simplex 2
  have hY : ∀ i, Y i = 1 ∨ Y i = -1 := fun i ↦ by fin_cases i <;> simp [Y]
  have hlam : (0 : ℝ) < lam := two_pos
  have hker : ∀ x y : ℝ, RKHS.kernel HEx x y 1 = x * y := fun x y ↦ by
    have hk : RKHS.kernel HEx x y = K x y :=
      congrFun (congrFun (RKHS.OfKernel.kernel_ofKernel (K := K)) x) y
    rw [hk]
    dsimp only [K]
    rw [RKHS.outerKernel_apply, InnerProductSpace.rankOne_apply]
    simp [mul_comm]
  have hfeasStar : IsSVMDualFeasible A Y lam αStar βStar := by
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [αStar],
      fun i ↦ by fin_cases i <;> norm_num [βStar], ?_, ?_⟩
    · simp [Fin.sum_univ_two, αStar, Y]
    · rw [mem_simplex_iff]
      refine ⟨fun i ↦ by fin_cases i <;> norm_num [αStar, βStar, lam], ?_⟩
      simp [Fin.sum_univ_two, αStar, βStar, lam]
      norm_num
  have hdual_formula : ∀ α : Fin 2 → ℝ,
      svmDualObj HEx X Y α =
        (α 0 + α 1) - (1 / 2 : ℝ) * ((α 0 + α 1) * (α 0 + α 1)) := fun α ↦ by
    rw [svmDualObj_def]
    simp only [Fin.sum_univ_two, hker, X, Y, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hoptStar : svmDualObj HEx X Y αStar = 1 / 2 := by
    rw [hdual_formula]
    simp [αStar]
    norm_num
  have hmax : ∀ α β : Fin 2 → ℝ, IsSVMDualFeasible A Y lam α β →
      svmDualObj HEx X Y α ≤ svmDualObj HEx X Y αStar := by
    intro α β _
    rw [hdual_formula, hoptStar]
    nlinarith [sq_nonneg ((α 0 + α 1) - 1)]
  have hJ : (svmSupportSetJ αStar βStar).Nonempty :=
    ⟨0, by simp [mem_svmSupportSetJ_iff, αStar, βStar]⟩
  have hmin : IsMinOn (fun p : HEx × ℝ ↦ svmPrimalObjReal A X Y lam p.1 p.2) Set.univ
      (svmDualWeight HEx X Y αStar, svmBiasAvg HEx X Y αStar βStar) :=
    svm_reformulation_biasAvg (H := HEx) hAne hAclosed hAconv hAsub X hY hlam hfeasStar hmax hJ
  exact ⟨hXinj, hAne, hAclosed, hAconv, hAsub, hAperm, hY, hlam, hfeasStar, hmax, hJ, hmin⟩

end SVMReformulation

end Papers.arxiv_2303_09196
