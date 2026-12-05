module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuyang Wu, Changxin Liu, Sindri Magnusson,
   Mikael Johansson, "Asynchronous Distributed Optimization with Delay-free Parameters",
   arXiv:2312.06508 (v2), https://arxiv.org/abs/2312.06508. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_06508.WitnessSetup

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Theorem 4 Shrinkage Counterexample (`\eqref{eq:shrink_error_adapt}`)

Provides the compiling counterexample `erratum_shrinkErrorAdapt_counterexample` under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) for the literal per-epoch inequality
`\eqref{eq:shrink_error_adapt}` (`arxiv.tex:879, 930–936`) in Theorem 4 (`thm:adapt`) at $m = 1$,
as documented in `Papers/arxiv_2312_06508/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2312_06508

open scoped InnerProductSpace RealInnerProductSpace

private lemma hasGradientAt_half_norm_sub_sq_se {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (c x : E) :
    HasGradientAt (fun z ↦ (1 / 2 : ℝ) * ‖z - c‖ ^ 2) (x - c) x := by
  have hsub : HasFDerivAt (fun z : E ↦ z - c) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const c
  have hfd : HasFDerivAt (fun z ↦ ⟪z - c, z - c⟫_ℝ) (innerSL ℝ ((2 : ℝ) • (x - c))) x := by
    refine (hsub.inner ℝ hsub).congr_fderiv ?_; ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, innerSL_apply_apply,
      real_inner_smul_left]
    rw [real_inner_comm (x - c) v, two_mul]
  simp_rw [real_inner_self_eq_norm_sq] at hfd
  refine hasGradientAt_iff_hasFDerivAt_innerSL.mpr ((hfd.const_mul (1 / 2 : ℝ)).congr_fderiv ?_)
  ext v; simp

private lemma convexOn_half_norm_sub_sq_se {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (c : E) :
    ConvexOn ℝ Set.univ (fun z ↦ (1 / 2 : ℝ) * ‖z - c‖ ^ 2) :=
  (convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ
    fun z _ ↦ hasGradientAt_half_norm_sub_sq_se c z).mpr fun x _ y _ ↦ by
    rw [show (y - c) - (x - c) = y - x by abel, real_inner_self_eq_norm_sq]
    exact sq_nonneg _

private lemma strongConvexOn_half_norm_sub_sq_se {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (c : E) :
    StrongConvexOn Set.univ 1 (fun z ↦ (1 / 2 : ℝ) * ‖z - c‖ ^ 2) :=
  (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
    fun z _ ↦ hasGradientAt_half_norm_sub_sq_se c z).mpr fun x _ y _ ↦ by
    rw [show (y - c) - (x - c) = y - x by abel, real_inner_self_eq_norm_sq, one_mul]

private lemma localSpace1_norm_sq_se (x : LocalSpace 1) : ‖x‖ ^ 2 = (x 0) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]

private lemma effTimestamp_twoNodeGraph (s : Fin 2 → Fin 2 → ℕ → ℕ) :
    effTimestamp twoNodeGraph s = s := by
  ext i j k
  by_cases hij : i = j
  · subst hij; rw [effTimestamp_self]
  · rw [effTimestamp_of_adj twoNodeGraph s hij]

private lemma proximalMap_zero_const_local {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (τ : NNReal) (u : E) :
    TauCeti.proximalMap (fun _ : E ↦ (0 : EReal)) τ u = u := by
  have hzero : (fun _ : E ↦ (0 : EReal)) = (0 : E → EReal) := rfl
  rw [hzero, ← TauCeti.proxGradStep_zero_grad, TauCeti.proxGradStep_zero_regularizer]
  simp

private noncomputable abbrev seE0 : LocalSpace 1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
private noncomputable abbrev seF : Fin 2 → LocalSpace 1 → ℝ := fun _ x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
private noncomputable abbrev seH : Fin 2 → LocalSpace 1 → EReal := fun _ _ ↦ 0
private abbrev seK : Fin 2 → Set ℕ := fun i ↦ if i = 0 then {k | k = 0 ∨ 3 ≤ k} else {k | 1 ≤ k}
private abbrev seS : Fin 2 → Fin 2 → ℕ → ℕ :=
  fun i j k ↦ if i = 1 ∧ j = 0 ∧ k = 2 then 0 else k
private noncomputable abbrev seX0 : NetState 2 1 :=
  WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (10 : ℝ) • seE0 else 0
private noncomputable abbrev seX : ℕ → NetState 2 1 :=
  asyncProxDgdIter twoNodeGraph twoNodeMetroMatrix (1 / 2) seF seH seK seS seX0

private lemma seGradF (i : Fin 2) (z : LocalSpace 1) : gradient (seF i) z = z := by
  simpa only [sub_zero] using (hasGradientAt_half_norm_sub_sq_se (0 : LocalSpace 1) z).gradient

private lemma sePropH (i : Fin 2) : TauCeti.IsProper (seH i) :=
  TauCeti.isProper_iff.mpr ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩

private lemma seLscH (i : Fin 2) : LowerSemicontinuous (seH i) := lowerSemicontinuous_const

private lemma seConvH (i : Fin 2) : Convex ℝ {p : LocalSpace 1 × ℝ | seH i p.1 ≤ p.2} := by
  rintro ⟨_, r₁⟩ h1 ⟨_, r₂⟩ h2 a b ha hb _
  simp only [Set.mem_ofPred_eq, Prod.smul_snd, Prod.snd_add, smul_eq_mul,
    EReal.coe_nonneg] at h1 h2 ⊢
  exact add_nonneg (mul_nonneg ha h1) (mul_nonneg hb h2)

private lemma seAsmProb : AsmProb seF seH (fun _ ↦ 1) := by
  refine ⟨fun _ ↦ by simpa only [sub_zero] using convexOn_half_norm_sub_sq_se (0 : LocalSpace 1),
    fun _ z ↦ by
      simpa only [sub_zero] using
        (hasGradientAt_half_norm_sub_sq_se (0 : LocalSpace 1) z).differentiableAt,
    fun _ ↦ one_pos, fun i u v ↦ ?_, sePropH, seLscH, seConvH,
    fun _ ↦ ⟨0, fun z ↦ EReal.coe_nonneg.mpr (by dsimp [seF]; positivity)⟩,
    ⟨0, by
      rw [consensusObj_def, netObj_eq_sum, Fin.sum_univ_two]
      simp only [seF, seH, add_zero, ← EReal.coe_add]
      exact EReal.coe_ne_top _,
      fun z _ ↦ by
      change consensusObj seF seH 0 ≤ consensusObj seF seH z
      simp only [consensusObj_def, netObj_eq_sum, consensusVec_apply, seF, seH, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, Fin.sum_univ_two,
        EReal.coe_zero]
      exact EReal.coe_nonneg.mpr (by positivity)⟩⟩
  rw [seGradF i u, seGradF i v, one_mul]

private lemma seAsmStrongConvexity : AsmStrongConvexity seF (fun _ ↦ 1) :=
  ⟨fun _ ↦ one_pos, fun _ ↦ by
    simpa only [sub_zero] using strongConvexOn_half_norm_sub_sq_se (0 : LocalSpace 1)⟩

private lemma seAsmPartialAsync : AsmPartialAsync twoNodeGraph 2 2 seK seS := by
  refine ⟨fun i k ↦ ?_, fun i k _ ↦ by fin_cases i <;> simp [seS], fun i j k _ _ ↦ ?_⟩
  · fin_cases i
    · rcases eq_or_ne k 0 with rfl | hk0
      · exact ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, Or.inl rfl⟩
      · by_cases hk3 : k < 3
        · exact ⟨3, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Or.inr le_rfl⟩
        · exact ⟨k, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, Or.inr (by omega)⟩
    · by_cases hk0 : k = 0
      · exact ⟨1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by change 1 ≤ 1; omega⟩
      · exact ⟨k, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by change 1 ≤ k; omega⟩
  · dsimp [seS]; split_ifs <;> omega

private lemma seFixedPt : proxDgdOp twoNodeMetroMatrix (1 / 2) seF seH 0 = 0 := by
  refine PiLp.ext fun i ↦ ?_
  rw [proxDgdOp_apply sePropH seLscH seConvH twoNodeMetroMatrix (by norm_num) seF 0 i]
  simp only [map_zero, PiLp.zero_apply, seGradF i 0, smul_zero, sub_zero]
  exact proximalMap_zero_const_local _ _

private lemma seFixedPtUniq (y : NetState 2 1)
    (hy : proxDgdOp twoNodeMetroMatrix (1 / 2) seF seH y = y) : y = 0 := by
  have hcoord : ∀ i : Fin 2, y i = (mixOp twoNodeMetroMatrix y) i - (1 / 2 : ℝ) • y i := fun i ↦ by
    have hi := congrArg (fun u : NetState 2 1 ↦ u i) hy.symm
    rw [proxDgdOp_apply sePropH seLscH seConvH twoNodeMetroMatrix (by norm_num) seF y i,
      seGradF i (y i)] at hi
    change _ = TauCeti.proximalMap (fun _ : LocalSpace 1 ↦ (0 : EReal)) _ _ at hi
    rw [proximalMap_zero_const_local] at hi
    exact hi
  have h0 := congrArg (fun u : LocalSpace 1 ↦ u 0) (hcoord 0)
  have h1 := congrArg (fun u : LocalSpace 1 ↦ u 0) (hcoord 1)
  simp only [mixOp_apply, Fin.sum_univ_two, twoNodeMetroMatrix_apply, PiLp.sub_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h0 h1
  have hy0 : (y 0) 0 = 0 := by linarith
  have hy1 : (y 1) 0 = 0 := by linarith
  refine PiLp.ext fun i ↦ PiLp.ext fun j ↦ ?_
  fin_cases j
  fin_cases i
  · simpa using hy0
  · simpa using hy1

private lemma seEpoch1 : delayEpoch twoNodeGraph seK seS 1 = 2 := by
  rw [delayEpoch_def, Optimization.asyncEpoch_succ, Optimization.asyncEpoch_zero,
    effTimestamp_twoNodeGraph]
  let S₁ : Set ℕ∞ := {(q : ℕ∞) | ∃ k₀ : ℕ, q = k₀ ∧
    ∀ r ≥ k₀, ∀ i, (∃ ℓ ≤ r, ℓ ∈ seK i) ∧
      ∀ j, (0 : ℕ∞) ≤ (seS i j (Optimization.lastActive seK i r) : ℕ∞)}
  have hmem1 : (1 : ℕ∞) ∈ S₁ := ⟨1, rfl, fun r hr i ↦ ⟨by
    fin_cases i
    · exact ⟨0, by omega, Or.inl rfl⟩
    · exact ⟨1, by omega, by change 1 ≤ 1; omega⟩, fun _ ↦ Nat.cast_nonneg _⟩⟩
  have hle1 : (1 : ℕ∞) ≤ sInf S₁ := le_sInf fun q hq ↦ by
    obtain ⟨k₀, rfl, hk₀⟩ := hq
    have hk₀_pos : 1 ≤ k₀ := by
      by_contra! h0
      have hk0 : k₀ = 0 := by omega
      subst hk0
      obtain ⟨⟨ℓ, hℓ0, hℓ1⟩, _⟩ := hk₀ 0 le_rfl 1
      change 1 ≤ ℓ at hℓ1
      omega
    exact Nat.cast_le.mpr hk₀_pos
  have hsInf1 : sInf S₁ = 1 := le_antisymm (csInf_le (OrderBot.bddBelow _) hmem1) hle1
  change sInf S₁ + 1 = 2
  rw [hsInf1]
  norm_cast

private lemma seEpoch2 : delayEpoch twoNodeGraph seK seS 2 = 4 := by
  rw [delayEpoch_def, Optimization.asyncEpoch_succ, ← delayEpoch_def, seEpoch1,
    effTimestamp_twoNodeGraph]
  let S₂ : Set ℕ∞ := {(q : ℕ∞) | ∃ k₀ : ℕ, q = k₀ ∧
    ∀ r ≥ k₀, ∀ i, (∃ ℓ ≤ r, ℓ ∈ seK i) ∧
      ∀ j, (2 : ℕ∞) ≤ (seS i j (Optimization.lastActive seK i r) : ℕ∞)}
  have hlast_ge3 : ∀ r ≥ 3, ∀ i : Fin 2, Optimization.lastActive seK i r = r := fun r hr i ↦ by
    refine le_antisymm (Optimization.lastActive_le seK i r) (Optimization.le_lastActive le_rfl ?_)
    fin_cases i
    · exact Or.inr hr
    · change 1 ≤ r; omega
  have hlast_0_2 : Optimization.lastActive seK 0 2 = 0 := by
    have hmem := Optimization.lastActive_mem (K := seK) (i := 0) (k := 2)
      ⟨0, by omega, Or.inl rfl⟩
    have hle := Optimization.lastActive_le seK 0 2
    change Optimization.lastActive seK 0 2 = 0 ∨ 3 ≤ Optimization.lastActive seK 0 2 at hmem
    omega
  have hmem3 : (3 : ℕ∞) ∈ S₂ := ⟨3, rfl, fun r hr i ↦ ⟨⟨r, le_rfl, by
    fin_cases i
    · exact Or.inr hr
    · change 1 ≤ r; omega⟩, fun j ↦ by
    rw [hlast_ge3 r hr i]
    have hs_r : seS i j r = r := by dsimp [seS]; split_ifs <;> omega
    rw [hs_r]
    exact Nat.cast_le.mpr (by change 2 ≤ r; omega)⟩⟩
  have hle3 : (3 : ℕ∞) ≤ sInf S₂ := le_sInf fun q hq ↦ by
    obtain ⟨k₀, rfl, hk₀⟩ := hq
    have hk₀_ge : 3 ≤ k₀ := by
      by_contra! hlt
      obtain ⟨_, h2⟩ := hk₀ 2 (by omega) 0
      have hbad := h2 0
      rw [hlast_0_2] at hbad
      simp only [seS, zero_ne_one, false_and, ↓reduceIte, Nat.cast_zero] at hbad
      simp at hbad
    exact Nat.cast_le.mpr hk₀_ge
  have hsInf3 : sInf S₂ = 3 := le_antisymm (csInf_le (OrderBot.bddBelow _) hmem3) hle3
  change sInf S₂ + 1 = 4
  rw [hsInf3]
  norm_cast

private lemma seStepMem {k : ℕ} {i : Fin 2} (hk : k ∈ seK i) (j : Fin 2) (hij : i ≠ j) :
    seX (k + 1) i = (1 / 2 : ℝ) • seX (seS i j k) j := by
  have hiter := asyncProxDgdIter_succ_of_mem isAveragingMatrix_twoNodeMetroMatrix
    (by norm_num : (0 : ℝ) < 1 / 2) (f := seF) sePropH seLscH seConvH seAsmPartialAsync.s_self
    (fun a b t ht hadj ↦ (seAsmPartialAsync.bounded_delay a b t ht hadj).2) seX0 hk
  change seX (k + 1) i = _ at hiter
  rw [hiter]
  change TauCeti.proximalMap (fun _ : LocalSpace 1 ↦ (0 : EReal)) _ _ = _
  rw [proximalMap_zero_const_local]
  have herase : Finset.univ.erase i = {j} := by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  change (twoNodeMetroMatrix i i • seX k i +
      ∑ r ∈ Finset.univ.erase i, twoNodeMetroMatrix i r • seX (seS i r k) r) -
    (1 / 2 : ℝ) • gradient (seF i) (seX k i) = (1 / 2 : ℝ) • seX (seS i j k) j
  rw [herase, Finset.sum_singleton, seGradF i (seX k i),
    twoNodeMetroMatrix_apply i i, twoNodeMetroMatrix_apply i j]
  exact add_sub_cancel_left ((1 / 2 : ℝ) • seX k i) ((1 / 2 : ℝ) • seX (seS i j k) j)

private lemma seIter2And4 :
    seX 2 = 0 ∧ seX 4 = (WithLp.toLp 2 fun i : Fin 2 ↦ if i =
      0 then (5 / 2 : ℝ) • seE0 else 0) := by
  have hx0 : seX 0 = seX0 :=
    asyncProxDgdIter_zero twoNodeGraph twoNodeMetroMatrix (1 / 2) seF seH seK seS seX0
  have hx0_0 : seX0 0 = (10 : ℝ) • seE0 := rfl
  have hx0_1 : seX0 1 = 0 := rfl
  have hx1_0 : seX 1 0 = 0 := by
    have hk : (0 : ℕ) ∈ seK 0 := Or.inl rfl
    rw [seStepMem hk 1 (by decide)]
    have hs010 : seS 0 1 0 = 0 := rfl
    rw [hs010, hx0, hx0_1, smul_zero]
  have hx1_1 : seX 1 1 = 0 := by
    have hnot : (0 : ℕ) ∉ seK 1 := fun hmem ↦ by change 1 ≤ (0 : ℕ) at hmem; omega
    rw [asyncProxDgdIter_succ_of_notMem twoNodeGraph twoNodeMetroMatrix (1 / 2) seF seH seK seS
      seX0 hnot]
    change seX 0 1 = 0
    rw [hx0, hx0_1]
  have hx2_0 : seX 2 0 = 0 := by
    have hnot : (1 : ℕ) ∉ seK 0 := fun hmem ↦ by change 1 = 0 ∨ 3 ≤ 1 at hmem; omega
    rw [asyncProxDgdIter_succ_of_notMem twoNodeGraph twoNodeMetroMatrix (1 / 2) seF seH seK seS
      seX0 hnot]
    exact hx1_0
  have hx2_1 : seX 2 1 = 0 := by
    have hk : (1 : ℕ) ∈ seK 1 := by change 1 ≤ 1; omega
    rw [seStepMem hk 0 (by decide)]
    have hs101 : seS 1 0 1 = 1 := rfl
    rw [hs101, hx1_0, smul_zero]
  have hx2 : seX 2 = 0 := PiLp.ext fun i ↦ by fin_cases i <;> [exact hx2_0; exact hx2_1]
  have hx3_0 : seX 3 0 = 0 := by
    have hnot : (2 : ℕ) ∉ seK 0 := fun hmem ↦ by change 2 = 0 ∨ 3 ≤ 2 at hmem; omega
    rw [asyncProxDgdIter_succ_of_notMem twoNodeGraph twoNodeMetroMatrix (1 / 2) seF seH seK seS
      seX0 hnot]
    exact hx2_0
  have hx3_1 : seX 3 1 = (5 : ℝ) • seE0 := by
    have hk : (2 : ℕ) ∈ seK 1 := by change 1 ≤ 2; omega
    rw [seStepMem hk 0 (by decide)]
    have hs102 : seS 1 0 2 = 0 := rfl
    rw [hs102, hx0, hx0_0, smul_smul]
    norm_num
  have hx4_0 : seX 4 0 = (5 / 2 : ℝ) • seE0 := by
    have hk : (3 : ℕ) ∈ seK 0 := Or.inr le_rfl
    rw [seStepMem hk 1 (by decide)]
    have hs013 : seS 0 1 3 = 3 := rfl
    rw [hs013, hx3_1, smul_smul]
    norm_num
  have hx4_1 : seX 4 1 = 0 := by
    have hk : (3 : ℕ) ∈ seK 1 := by change 1 ≤ 3; omega
    rw [seStepMem hk 0 (by decide)]
    have hs103 : seS 1 0 3 = 3 := rfl
    rw [hs103, hx3_0, smul_zero]
  have hx4 : seX 4 = (WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (5 / 2 : ℝ) • seE0 else 0) :=
    PiLp.ext fun i ↦ by fin_cases i <;> [exact hx4_0; exact hx4_1]
  exact ⟨hx2, hx4⟩

/-- **Formalization Note 3 (`eq:shrink_error_adapt`, Theorem 4 `thm:adapt`,
`arxiv.tex:879, 930–936`)**:
On $K_2$ with $f_i(x) = \frac{1}{2}\|x\|^2$, $h_i \equiv 0$, $L_i = \mu_i = 1$, $\alpha = 1/2$,
$K_0 = \{0\} \cup [3, \infty)$, $K_1 = [1, \infty)$, delayed edge timestamp $s_{1,0}^2 = 0$, and
initial state $x_0 = (10 e_0, 0)$, all hypotheses of Theorem 4 hold with $(2, 2)$-partial
asynchrony and unique fixed point `xStar = 0`, yet `delayEpoch` yields $k^1 = 2$ and $k^2 = 4$
with $x^2 = 0$ and $x^4 = (\frac{5}{2}e_0, 0)$, refuting
$\|\mathbf{x}^k - \mathbf{x}^\star\|_\infty^b \le \rho \|\mathbf{x}^{k^m} -
\mathbf{x}^\star\|_\infty^b$
at $m = 1, k = 4$. -/
theorem erratum_shrinkErrorAdapt_counterexample :
    let e₀ : LocalSpace 1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    let f : Fin 2 → LocalSpace 1 → ℝ := fun _ x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let h : Fin 2 → LocalSpace 1 → EReal := fun _ _ ↦ 0
    let L : Fin 2 → ℝ := fun _ ↦ 1
    let μ : Fin 2 → ℝ := fun _ ↦ 1
    let α : ℝ := 1 / 2
    let K : Fin 2 → Set ℕ := fun i ↦ if i = 0 then {k | k = 0 ∨ 3 ≤ k} else {k | 1 ≤ k}
    let s : Fin 2 → Fin 2 → ℕ → ℕ := fun i j k ↦ if i = 1 ∧ j = 0 ∧ k = 2 then 0 else k
    let x₀ : NetState 2 1 := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (10 : ℝ) • e₀ else 0
    let x := asyncProxDgdIter twoNodeGraph twoNodeMetroMatrix α f h K s x₀
    2 ≤ 2 ∧ twoNodeGraph.Connected ∧
      IsAveragingMatrix twoNodeGraph twoNodeMetroMatrix ∧
      AsmProb f h L ∧
      AsmStrongConvexity f μ ∧
      AsmPartialAsync twoNodeGraph 2 2 K s ∧
      proxDgdStepCond twoNodeMetroMatrix L α ∧
      proxDgdOp twoNodeMetroMatrix α f h 0 = 0 ∧
      (∀ y : NetState 2 1, proxDgdOp twoNodeMetroMatrix α f h y = y → y = 0) ∧
      delayEpoch twoNodeGraph K s 1 = 2 ∧
      delayEpoch twoNodeGraph K s 2 = 4 ∧
      x 2 = 0 ∧
      x 4 = (WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (5 / 2 : ℝ) • e₀ else 0) ∧
      proxDgdRate twoNodeMetroMatrix L μ α * blockMaxNorm (x 2 - 0) < blockMaxNorm (x 4 - 0) := by
  intro e₀ f h L μ α K s x₀ x
  obtain ⟨hx2, hx4⟩ := seIter2And4
  have hstep : proxDgdStepCond twoNodeMetroMatrix L α :=
    proxDgdStepCond_iff.mpr ⟨by norm_num, fun i ↦ by
      rw [twoNodeMetroMatrix_apply i i]; dsimp [L, α]; norm_num⟩
  have hnorm_e₀ : ‖seE0‖ = 1 := by
    have hsq : ‖seE0‖ ^ 2 = 1 := by
      rw [localSpace1_norm_sq_se seE0]
      change (1 : ℝ) ^ 2 = 1
      norm_num
    nlinarith [norm_nonneg seE0]
  have hviol : proxDgdRate twoNodeMetroMatrix L μ α * blockMaxNorm (x 2 - 0) <
      blockMaxNorm (x 4 - 0) := by
    change proxDgdRate twoNodeMetroMatrix L μ α * blockMaxNorm (seX 2 - 0) <
      blockMaxNorm (seX 4 - 0)
    rw [hx2, sub_self, blockMaxNorm_zero, mul_zero]
    have hle := norm_node_le_blockMaxNorm (seX 4 - 0) 0
    have h0 : (WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (5 / 2 : ℝ) • seE0 else 0) 0 =
        (5 / 2 : ℝ) • seE0 := rfl
    have hpos : (0 : ℝ) < ‖(seX 4 - 0) 0‖ := by
      rw [sub_zero, hx4, h0, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 2), hnorm_e₀, mul_one]
      norm_num
    exact hpos.trans_le hle
  exact ⟨le_rfl, connected_twoNodeGraph, isAveragingMatrix_twoNodeMetroMatrix, seAsmProb,
    seAsmStrongConvexity, seAsmPartialAsync, hstep, seFixedPt, seFixedPtUniq,
    seEpoch1, seEpoch2, hx2, hx4, hviol⟩

end Papers.arxiv_2312_06508
