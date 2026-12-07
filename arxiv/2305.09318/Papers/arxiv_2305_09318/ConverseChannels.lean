module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xueyan Niu, Deniz Gündüz, Bo Bai, Wei Han,
   "Conditional Rate-Distortion-Perception Trade-Off", arXiv:2305.09318 (v2),
   https://arxiv.org/abs/2305.09318. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_09318.EmpiricalConcentrate

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Time-Mixed Single-Letter Channels and Section V Mutual-Information Chains

Construction of the time-mixed single-letter reconstruction channel $W_{Y_T \mid X_T, Z_T}$ and
auxiliary encoder/decoder channels $W_{U \mid X_T, Z_T}$, $W_{Y_T \mid U, Z_T}$ with
$U = (T, M, K, Z^n)$, distortion and perception preservation under time mixing, and the Section V
multi-letter mutual-information chains Equation (5)
($n I(X_T; U \mid Z_T) \le \log_2 M$) and Equation (6)
($n I(Y_T; U \mid Z_T) \le \log_2(M M_0)$ under i.i.d. $(Y^n, Z^n)$) from Niu–Gündüz–Bai–Han
(`arXiv:2305.09318v2`, Section V, lines 538–604).

## Main declarations

- `Papers.arxiv_2305_09318.insertCoordPMF`,
  `Papers.arxiv_2305_09318.bind_insertCoordPMF`,
  `Papers.arxiv_2305_09318.channelJointPMF_bind_insertCoordPMF`.
- `Papers.arxiv_2305_09318.codeTimeMixedChannel`,
  `Papers.arxiv_2305_09318.codeCoordAuxChannel`,
  `Papers.arxiv_2305_09318.codeAuxEncoderChannel`,
  `Papers.arxiv_2305_09318.codeAuxDecoderChannel`,
  `Papers.arxiv_2305_09318.auxInducedChannel_codeAux`,
  `Papers.arxiv_2305_09318.channelJointPMF_codeTimeMixedChannel`,
  `Papers.arxiv_2305_09318.singleLetterOutputPMF_codeTimeMixedChannel`,
  `Papers.arxiv_2305_09318.singleLetterDistortion_codeTimeMixedChannel`,
  `Papers.arxiv_2305_09318.pmfTVDist_singleLetterOutputPMF_codeTimeMixedChannel_le_empirical`,
  `Papers.arxiv_2305_09318.pmfTVDist_singleLetterOutputPMF_codeTimeMixedChannel_le_strong`.
- `Papers.arxiv_2305_09318.singleLetterCondMutualInfo_codeTimeMixedChannel_le`,
  `Papers.arxiv_2305_09318.singleLetterCondMutualInfo_codeAuxEncoderChannel_eq_sum`,
  `Papers.arxiv_2305_09318.mul_singleLetterCondMutualInfo_codeAuxEncoderChannel_le_logb`,
  `Papers.arxiv_2305_09318.mul_singleLetterCondMutualInfo_codeTimeMixedChannel_le_logb`,
  `Papers.arxiv_2305_09318.mul_auxOutputCondMutualInfo_codeAux_le_logb_of_iid`.

## Source correspondence

In `main.tex` (Section V, lines 538–604):
- Time-mixing auxiliary channels (lines 550–568): `insertCoordPMF` through
  `auxInducedChannel_codeAux`.
- Distortion & perception under time mixing (lines 581, 595–603):
  `singleLetterDistortion_codeTimeMixedChannel`,
  `pmfTVDist_singleLetterOutputPMF_codeTimeMixedChannel_le_empirical`,
  `pmfTVDist_singleLetterOutputPMF_codeTimeMixedChannel_le_strong`.
- Equation (5) (lines 557–568):
  `mul_singleLetterCondMutualInfo_codeAuxEncoderChannel_le_logb`,
  `mul_singleLetterCondMutualInfo_codeTimeMixedChannel_le_logb`.
- Equation (6) (lines 570–580):
  `mul_auxOutputCondMutualInfo_codeAux_le_logb_of_iid`.

## Formalization Notes

None (in Section V, line 554, the paper informally writes $U := (T, M, K)$, whereas $Z^n$ is
retained in the conditioning in lines 560–567 and 573–579; defining $U = (T, M, K, Z^n)$
makes the single-letter Markov chain $X_T \perp Y_T \mid (U, Z_T)$ exact in
`auxInducedChannel_codeAux`).
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2305_09318

/-! ### Single-coordinate insertion and time-mixed single-letter code channels -/

section TimeMixedChannels
variable {X Z α : Type*}

/-- Block distribution on `Fin n → X × Z` fixing coordinate `t` to `xz₀` and drawing all
coordinates `j ≠ t` independently from `P_XZ`. -/
@[nolint defsWithUnderscore]
def insertCoordPMF {n : ℕ} (P_XZ : PMF (X × Z)) (t : Fin n) (xz₀ : X × Z) :
    PMF (Fin n → X × Z) :=
  (PMF.pi fun _ : {j : Fin n // j ≠ t} ↦ P_XZ).map
    (fun rest ↦ (Equiv.piSplitAt t (fun _ : Fin n ↦ X × Z)).symm (xz₀, rest))

/-- Definitional unfolding of `insertCoordPMF`. -/
lemma insertCoordPMF_def {n : ℕ} (P_XZ : PMF (X × Z)) (t : Fin n) (xz₀ : X × Z) :
    insertCoordPMF P_XZ t xz₀ =
      (PMF.pi fun _ : {j : Fin n // j ≠ t} ↦ P_XZ).map
        (fun rest ↦ (Equiv.piSplitAt t (fun _ : Fin n ↦ X × Z)).symm (xz₀, rest)) := by rfl

/-- Drawing `xz₀ ~ P_XZ` and then `xz ~ insertCoordPMF P_XZ t xz₀` recovers the $n$-fold i.i.d.
product distribution `PMF.pi (fun _ : Fin n ↦ P_XZ)`. -/
@[simp, grind =]
theorem bind_insertCoordPMF {n : ℕ} (P_XZ : PMF (X × Z)) (t : Fin n) :
    P_XZ.bind (insertCoordPMF P_XZ t) = PMF.pi (fun _ : Fin n ↦ P_XZ) := by
  classical
  ext xz
  let eqv : ((X × Z) × (∀ j : {j : Fin n // j ≠ t}, X × Z)) ≃ (Fin n → X × Z) :=
    (Equiv.piSplitAt t (fun _ : Fin n ↦ X × Z)).symm
  rw [PMF.bind_apply, tsum_eq_single (xz t)]
  · rw [insertCoordPMF_def, PMF.map_apply,
      tsum_eq_single (fun j : {j : Fin n // j ≠ t} ↦ xz j.1)]
    · have heq : eqv (xz t, fun j : {j : Fin n // j ≠ t} ↦ xz j.1) = xz := eqv.apply_symm_apply xz
      split_ifs with h
      · rw [PMF.pi_apply, PMF.pi_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t)]
        congr 1; rw [← Finset.prod_coe_sort (Finset.univ.erase t)]
        let esub : ↥(Finset.univ.erase t) ≃ {j : Fin n // j ≠ t} :=
          ⟨fun j ↦ ⟨j.1, (Finset.mem_erase.mp j.2).1⟩,
            fun j ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩,
            fun _ ↦ rfl, fun _ ↦ rfl⟩
        rw [← esub.symm.prod_comp]; refine Finset.prod_congr rfl fun _ _ ↦ rfl
      · exact False.elim (h heq.symm)
    · intro rest hrest; split_ifs with h
      · exfalso; apply hrest
        have := congrArg (fun p : (X × Z) × _ ↦ p.2) (congrArg eqv.symm h)
        simpa [eqv] using this.symm
      · rfl
  · intro xz₀ hxz₀; rw [insertCoordPMF_def, PMF.map_apply]
    suffices ∀ rest : ∀ j : {j : Fin n // j ≠ t}, X × Z,
        xz ≠ (Equiv.piSplitAt t (fun _ : Fin n ↦ X × Z)).symm (xz₀, rest) by simp [this]
    intro rest h; apply hxz₀
    have := congrArg (fun f : Fin n → X × Z ↦ f t) h; simpa [eqv] using this.symm

/-- Master joint-distribution identity for any coordinate-`t` block kernel factored through
`insertCoordPMF P_XZ t`. -/
theorem channelJointPMF_bind_insertCoordPMF {n : ℕ} (P_XZ : PMF (X × Z)) (t : Fin n)
    (H : (Fin n → X × Z) → PMF α) :
    channelJointPMF P_XZ (fun xz₀ ↦ (insertCoordPMF P_XZ t xz₀).bind H) =
      (PMF.pi fun _ : Fin n ↦ P_XZ).bind (fun xz ↦ (H xz).map (fun a ↦ (xz t, a))) := by
  let eqv : ((X × Z) × (∀ j : {j : Fin n // j ≠ t}, X × Z)) ≃ (Fin n → X × Z) :=
    (Equiv.piSplitAt t (fun _ : Fin n ↦ X × Z)).symm
  have hinner : ∀ xz₀ : X × Z,
      ((insertCoordPMF P_XZ t xz₀).bind H).map (Prod.mk xz₀) =
        (insertCoordPMF P_XZ t xz₀).bind (fun xz ↦ (H xz).map (fun a ↦ (xz t, a))) := fun xz₀ ↦ by
    rw [insertCoordPMF_def, PMF.bind_map, PMF.map_bind, PMF.bind_map]
    congr 1; funext rest
    have ht : eqv (xz₀, rest) t = xz₀ := by simp [eqv]
    simp only [Function.comp_def]
    change (H (eqv (xz₀, rest))).map (Prod.mk xz₀) =
      (H (eqv (xz₀, rest))).map (Prod.mk (eqv (xz₀, rest) t))
    rw [ht]
  rw [channelJointPMF_def, ← bind_insertCoordPMF P_XZ t, PMF.bind_bind]
  congr 1; funext xz₀; exact hinner xz₀

/-- Time-mixed single-letter reconstruction channel $W_{Y_T \mid X_T, Z_T}$ induced by a block code
`C : CondRDPCode X Z n M M₀` (Section V, lines 550–554). -/
@[nolint defsWithUnderscore]
def codeTimeMixedChannel {n M M₀ : ℕ} [NeZero n] [NeZero M₀]
    (P_XZ : PMF (X × Z)) (C : CondRDPCode X Z n M M₀) : X × Z → PMF X :=
  fun xz₀ ↦ (PMF.uniformFintype (Fin n)).bind fun t ↦
    (insertCoordPMF P_XZ t xz₀).bind fun xz ↦
      (PMF.uniformFintype (Fin M₀)).bind fun k ↦
        (C.enc (fun i ↦ (xz i).1) (fun i ↦ (xz i).2) k).bind fun m ↦
          (C.dec m (fun i ↦ (xz i).2) k).map fun y ↦ y t

/-- Definitional unfolding of `codeTimeMixedChannel`. -/
lemma codeTimeMixedChannel_def {n M M₀ : ℕ} [NeZero n] [NeZero M₀]
    (P_XZ : PMF (X × Z)) (C : CondRDPCode X Z n M M₀) :
    codeTimeMixedChannel P_XZ C =
      fun xz₀ ↦ (PMF.uniformFintype (Fin n)).bind fun t ↦
        (insertCoordPMF P_XZ t xz₀).bind fun xz ↦
          (PMF.uniformFintype (Fin M₀)).bind fun k ↦
            (C.enc (fun i ↦ (xz i).1) (fun i ↦ (xz i).2) k).bind fun m ↦
              (C.dec m (fun i ↦ (xz i).2) k).map fun y ↦ y t := by rfl

/-- Fixed-coordinate auxiliary encoder channel at time `t : Fin n` outputting `(M, K, Z^n)`. -/
@[nolint defsWithUnderscore]
def codeCoordAuxChannel {n M M₀ : ℕ} [NeZero M₀]
    (P_XZ : PMF (X × Z)) (C : CondRDPCode X Z n M M₀) (t : Fin n) :
    X × Z → PMF (Fin M × Fin M₀ × (Fin n → Z)) :=
  fun xz₀ ↦ (insertCoordPMF P_XZ t xz₀).bind fun xz ↦
    (PMF.uniformFintype (Fin M₀)).bind fun k ↦
      (C.enc (fun i ↦ (xz i).1) (fun i ↦ (xz i).2) k).map fun m ↦ (m, k, fun i ↦ (xz i).2)

/-- Definitional unfolding of `codeCoordAuxChannel`. -/
lemma codeCoordAuxChannel_def {n M M₀ : ℕ} [NeZero M₀]
    (P_XZ : PMF (X × Z)) (C : CondRDPCode X Z n M M₀) (t : Fin n) :
    codeCoordAuxChannel P_XZ C t =
      fun xz₀ ↦ (insertCoordPMF P_XZ t xz₀).bind fun xz ↦
        (PMF.uniformFintype (Fin M₀)).bind fun k ↦
          (C.enc (fun i ↦ (xz i).1) (fun i ↦ (xz i).2) k).map
            fun m ↦ (m, k, fun i ↦ (xz i).2) := by rfl

/-- Time-mixed auxiliary encoder channel $W_{U \mid X_T, Z_T}$ with auxiliary variable
$U = (T, M, K, Z^n)$ (Section V, lines 554–568). -/
@[nolint defsWithUnderscore]
def codeAuxEncoderChannel {n M M₀ : ℕ} [NeZero n] [NeZero M₀]
    (P_XZ : PMF (X × Z)) (C : CondRDPCode X Z n M M₀) :
    X × Z → PMF (Fin n × Fin M × Fin M₀ × (Fin n → Z)) :=
  fun xz₀ ↦ (PMF.uniformFintype (Fin n)).bind fun t ↦
    (codeCoordAuxChannel P_XZ C t xz₀).map fun v ↦ (t, v)

/-- Definitional unfolding of `codeAuxEncoderChannel`. -/
lemma codeAuxEncoderChannel_def {n M M₀ : ℕ} [NeZero n] [NeZero M₀]
    (P_XZ : PMF (X × Z)) (C : CondRDPCode X Z n M M₀) :
    codeAuxEncoderChannel P_XZ C =
      fun xz₀ ↦ (PMF.uniformFintype (Fin n)).bind fun t ↦
        (codeCoordAuxChannel P_XZ C t xz₀).map fun v ↦ (t, v) := by rfl

/-- Auxiliary decoder channel $W_{Y_T \mid U, Z_T}$ generating $Y_T$ from $U = (T, M, K, Z^n)$
via the block decoder `C.dec` (Section V, line 552). -/
@[nolint defsWithUnderscore]
def codeAuxDecoderChannel {n M M₀ : ℕ} (C : CondRDPCode X Z n M M₀) :
    (Fin n × Fin M × Fin M₀ × (Fin n → Z)) × Z → PMF X :=
  fun uz ↦ (C.dec uz.1.2.1 uz.1.2.2.2 uz.1.2.2.1).map (fun y ↦ y uz.1.1)

/-- Definitional unfolding of `codeAuxDecoderChannel`. -/
lemma codeAuxDecoderChannel_def {n M M₀ : ℕ} (C : CondRDPCode X Z n M M₀) :
    codeAuxDecoderChannel C =
      fun uz ↦ (C.dec uz.1.2.1 uz.1.2.2.2 uz.1.2.2.1).map (fun y ↦ y uz.1.1) := by rfl

/-- The induced channel of `(codeAuxEncoderChannel P_XZ C, codeAuxDecoderChannel C)` equals
`codeTimeMixedChannel P_XZ C`, witnessing the Markov chain $X_T \perp Y_T \mid (U, Z_T)$. -/
@[simp, grind =]
theorem auxInducedChannel_codeAux {n M M₀ : ℕ} [NeZero n] [NeZero M₀]
    (P_XZ : PMF (X × Z)) (C : CondRDPCode X Z n M M₀) :
    auxInducedChannel (codeAuxEncoderChannel P_XZ C) (codeAuxDecoderChannel C) =
      codeTimeMixedChannel P_XZ C := by
  funext xz₀
  rw [auxInducedChannel_def, codeAuxEncoderChannel_def P_XZ C,
    codeAuxDecoderChannel_def C, codeTimeMixedChannel_def P_XZ C]
  dsimp only; rw [PMF.bind_bind]; congr 1; funext t
  rw [codeCoordAuxChannel_def]; dsimp only; rw [PMF.bind_map, PMF.bind_bind]; congr 1; funext xz
  rw [PMF.bind_bind]; congr 1; funext k; rw [PMF.bind_map]; rfl

/-- Single-letter joint distribution `channelJointPMF P_XZ (codeTimeMixedChannel P_XZ C)` equals
the time-mixed coordinate marginal of `codeJointPMF P_XZ C`. -/
theorem channelJointPMF_codeTimeMixedChannel {n M M₀ : ℕ} [NeZero n] [NeZero M₀]
    (P_XZ : PMF (X × Z)) (C : CondRDPCode X Z n M M₀) :
    channelJointPMF P_XZ (codeTimeMixedChannel P_XZ C) =
      (PMF.uniformFintype (Fin n)).bind (fun t ↦
        (codeJointPMF P_XZ C).map (fun w ↦ ((w.1 t, w.2.1 t), w.2.2.2.2 t))) := by
  have h1 : channelJointPMF P_XZ (codeTimeMixedChannel P_XZ C) =
      (PMF.uniformFintype (Fin n)).bind (fun t ↦
        channelJointPMF P_XZ (fun xz₀ ↦
          (insertCoordPMF P_XZ t xz₀).bind fun xz ↦
            (PMF.uniformFintype (Fin M₀)).bind fun k ↦
              (C.enc (fun i ↦ (xz i).1) (fun i ↦ (xz i).2) k).bind fun m ↦
                (C.dec m (fun i ↦ (xz i).2) k).map fun y ↦ y t)) := by
    rw [channelJointPMF_def, codeTimeMixedChannel_def]
    conv_lhs => enter [2, xz₀]; rw [PMF.map_bind]
    exact PMF.bind_comm P_XZ (PMF.uniformFintype (Fin n)) _
  rw [h1]; congr 1; funext t
  rw [channelJointPMF_bind_insertCoordPMF, codeJointPMF_def, PMF.map_bind]
  congr 1; funext xz; simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, Prod.mk.eta]

/-- The single-letter output distribution of `codeTimeMixedChannel P_XZ C` is the time-mixed
marginal of `codeOutputPMF P_XZ C` (Section V, line 597). -/
@[simp, grind =]
theorem singleLetterOutputPMF_codeTimeMixedChannel {n M M₀ : ℕ} [NeZero n] [NeZero M₀]
    (P_XZ : PMF (X × Z)) (C : CondRDPCode X Z n M M₀) :
    singleLetterOutputPMF P_XZ (codeTimeMixedChannel P_XZ C) =
      timeMixedMarginal (codeOutputPMF P_XZ C) := by
  rw [singleLetterOutputPMF_def, ← map_snd_channelJointPMF,
    channelJointPMF_codeTimeMixedChannel P_XZ C,
    timeMixedMarginal_def, codeOutputPMF_def P_XZ C, PMF.map_bind]
  congr 1; funext t; rw [PMF.map_comp, PMF.map_comp]; rfl

private lemma sum_toReal_mul_comp {α β : Type*} [Fintype α] [Fintype β] (q : PMF α) (f : α → β)
    (φ : β → ℝ) :
    (∑ a : α, (q a).toReal * φ (f a)) = ∑ b : β, (q.map f b).toReal * φ b := by
  classical
  have hmap : ∀ b : β, (q.map f b).toReal = ∑ a with f a = b, (q a).toReal := fun b ↦ by
    have heq : q.map f b = ∑ a with f a = b, q a := by
      rw [PMF.map_apply, tsum_fintype, Finset.sum_filter]
      exact Finset.sum_congr rfl fun a _ ↦ by
        by_cases hfa : f a = b <;> [simp [hfa]; simp [hfa, Ne.symm hfa]]
    rw [heq, ENNReal.toReal_sum fun a _ ↦ q.apply_ne_top a]
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (fun a _ ↦ Finset.mem_univ (f a))]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [hmap b, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]

private lemma toReal_bind_apply_fintype' {ι α : Type*} [Fintype ι] (μ : PMF ι) (P : ι → PMF α)
    (a : α) : (μ.bind P a).toReal = ∑ i : ι, (μ i).toReal * (P i a).toReal := by
  rw [PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun i _ ↦ ENNReal.mul_ne_top (μ.apply_ne_top i) ((P i).apply_ne_top a)]
  exact Finset.sum_congr rfl fun i _ ↦ ENNReal.toReal_mul

/-- The single-letter distortion of `codeTimeMixedChannel P_XZ C` equals the block code expected
distortion `codeExpectedDistortion P_XZ D C` (Section V, line 581). -/
@[simp, grind =]
theorem singleLetterDistortion_codeTimeMixedChannel [Fintype X] [Fintype Z]
    {n M M₀ : ℕ} [NeZero n] [NeZero M₀]
    (P_XZ : PMF (X × Z)) (D : X → X → ℝ) (C : CondRDPCode X Z n M M₀) :
    singleLetterDistortion P_XZ D (codeTimeMixedChannel P_XZ C) =
      codeExpectedDistortion P_XZ D C := by
  have h1 : singleLetterDistortion P_XZ D (codeTimeMixedChannel P_XZ C) =
      ∑ ab : X × X,
        (((channelJointPMF P_XZ (codeTimeMixedChannel P_XZ C)).map
          (fun xzy ↦ (xzy.1.1, xzy.2))) ab).toReal * D ab.1 ab.2 := by
    rw [← sum_toReal_mul_comp (channelJointPMF P_XZ (codeTimeMixedChannel P_XZ C))
      (fun xzy ↦ (xzy.1.1, xzy.2)) (fun ab ↦ D ab.1 ab.2),
      singleLetterDistortion_def,
      Fintype.sum_prod_type (f := fun xzy : (X × Z) × X ↦
        (channelJointPMF P_XZ (codeTimeMixedChannel P_XZ C) xzy).toReal * D xzy.1.1 xzy.2)]
    exact Finset.sum_congr rfl fun xz _ ↦ Finset.sum_congr rfl fun y _ ↦ by
      rw [channelJointPMF_apply, ENNReal.toReal_mul]
  have hmap : (channelJointPMF P_XZ (codeTimeMixedChannel P_XZ C)).map
      (fun xzy ↦ (xzy.1.1, xzy.2)) =
      (PMF.uniformFintype (Fin n)).bind (fun t ↦
        (codeSourceOutputPMF P_XZ C).map (fun xy ↦ (xy.1 t, xy.2 t))) := by
    rw [channelJointPMF_codeTimeMixedChannel, PMF.map_bind, codeSourceOutputPMF_def]
    congr 1; funext t; rw [PMF.map_comp, PMF.map_comp]; rfl
  rw [h1, hmap]
  simp_rw [toReal_bind_apply_fintype', Finset.sum_mul]; rw [Finset.sum_comm]
  have hrow : ∀ t : Fin n,
      (∑ ab : X × X, (PMF.uniformFintype (Fin n) t).toReal *
        (((codeSourceOutputPMF P_XZ C).map (fun xy ↦ (xy.1 t, xy.2 t))) ab).toReal * D ab.1 ab.2) =
      (n : ℝ)⁻¹ * ∑ xy : (Fin n → X) × (Fin n → X),
        (codeSourceOutputPMF P_XZ C xy).toReal * D (xy.1 t) (xy.2 t) := fun t ↦ by
    simp_rw [mul_assoc, ← Finset.mul_sum, PMF.uniformFintype_apply, Fintype.card_fin,
      ENNReal.toReal_inv, ENNReal.toReal_natCast]
    congr 1
    exact (sum_toReal_mul_comp (codeSourceOutputPMF P_XZ C)
      (fun xy ↦ (xy.1 t, xy.2 t)) (fun ab ↦ D ab.1 ab.2)).symm
  simp_rw [hrow, ← Finset.mul_sum]
  rw [Finset.sum_comm, codeExpectedDistortion_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun xy _ ↦ ?_
  rw [blockDistortion_def, ← Finset.mul_sum]; ring

/-- Single-letter perception of `codeTimeMixedChannel P_XZ C` is bounded above by the expected
empirical perception `codeEmpiricalPerception P_XZ C` (Section V, lines 596–602). -/
theorem pmfTVDist_singleLetterOutputPMF_codeTimeMixedChannel_le_empirical
    [Fintype X] {n M M₀ : ℕ} [NeZero n] [NeZero M₀]
    (P_XZ : PMF (X × Z)) (C : CondRDPCode X Z n M M₀) :
    pmfTVDist (P_XZ.map Prod.fst) (singleLetterOutputPMF P_XZ (codeTimeMixedChannel P_XZ C)) ≤
      codeEmpiricalPerception P_XZ C := by
  rw [singleLetterOutputPMF_codeTimeMixedChannel]
  exact pmfTVDist_timeMixedMarginal_codeOutputPMF_le_codeEmpiricalPerception P_XZ C

/-- Single-letter perception of `codeTimeMixedChannel P_XZ C` is bounded above by the block strong
perception `codeStrongPerception P_XZ C`. -/
theorem pmfTVDist_singleLetterOutputPMF_codeTimeMixedChannel_le_strong
    [Fintype X] {n M M₀ : ℕ} [NeZero n] [NeZero M₀]
    (P_XZ : PMF (X × Z)) (C : CondRDPCode X Z n M M₀) :
    pmfTVDist (P_XZ.map Prod.fst) (singleLetterOutputPMF P_XZ (codeTimeMixedChannel P_XZ C)) ≤
      codeStrongPerception P_XZ C := by
  rw [singleLetterOutputPMF_codeTimeMixedChannel]
  exact pmfTVDist_timeMixedMarginal_codeOutputPMF_le_codeStrongPerception P_XZ C

end TimeMixedChannels

/-! ### Section V time-mixing mutual-information chains (Eqs. (9) & (10)) -/

section ConverseChains
variable {X Z U U' Y : Type*}

private lemma pmfShannonEntropyReal_ssa {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (R : PMF ((α × β) × γ)) :
    pmfShannonEntropyReal R + pmfShannonEntropyReal (R.map Prod.snd) ≤
      pmfShannonEntropyReal (R.map fun ω ↦ (ω.1.1, ω.2)) +
        pmfShannonEntropyReal (R.map fun ω ↦ (ω.1.2, ω.2)) := by
  let _ : MeasurableSpace ((α × β) × γ) := ⊤
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSpace β := ⊤
  let _ : MeasurableSpace γ := ⊤
  have _ : MeasurableSingletonClass ((α × β) × γ) := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass β := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass γ := ⟨fun _ ↦ trivial⟩
  have hU : AEMeasurable (fun ω : (α × β) × γ ↦ ω.1.1) R.toMeasure :=
    Measurable.of_discrete.aemeasurable
  have hV : AEMeasurable (fun ω : (α × β) × γ ↦ ω.1.2) R.toMeasure :=
    Measurable.of_discrete.aemeasurable
  have hW : AEMeasurable (fun ω : (α × β) × γ ↦ ω.2) R.toMeasure :=
    Measurable.of_discrete.aemeasurable
  have hssa := condMutualInfoRVReal_nonneg hU hV hW
  rw [condMutualInfoRVReal_eq_joint hU hV hW] at hssa
  simp only [shannonEntropyRVReal_def, PMF.toMeasure_map _ _ Measurable.of_discrete,
    shannonEntropyReal_toMeasure, Prod.mk.eta] at hssa
  have hid : R.map (fun ω ↦ ω) = R := R.map_id
  have hsnd : R.map (fun ω ↦ ω.2) = R.map Prod.snd := by rfl
  rw [hid, hsnd] at hssa; linarith

/-- Single-letter conditional mutual information of `codeTimeMixedChannel P_XZ C` is bounded above
by that of `codeAuxEncoderChannel P_XZ C` (Section V, lines 586–588). -/
theorem singleLetterCondMutualInfo_codeTimeMixedChannel_le
    [Fintype X] [Fintype Z] {n M M₀ : ℕ} [NeZero n] [NeZero M₀]
    (P_XZ : PMF (X × Z)) (C : CondRDPCode X Z n M M₀) :
    singleLetterCondMutualInfo P_XZ (codeTimeMixedChannel P_XZ C) ≤
      singleLetterCondMutualInfo P_XZ (codeAuxEncoderChannel P_XZ C) := by
  rw [← auxInducedChannel_codeAux P_XZ C]
  exact singleLetterCondMutualInfo_auxInducedChannel_le P_XZ
    (codeAuxEncoderChannel P_XZ C) (codeAuxDecoderChannel C)

private lemma pmfShannonEntropyReal_uniform_bind_map_pair {n : ℕ} [NeZero n] {α : Type*}
    [Fintype α] (F : Fin n → PMF α) :
    pmfShannonEntropyReal
      ((PMF.uniformFintype (Fin n)).bind (fun t ↦ (F t).map (fun a ↦ (t, a)))) =
    (n : ℝ) * Real.negMulLog ((n : ℝ)⁻¹) +
      (n : ℝ)⁻¹ * ∑ t : Fin n, pmfShannonEntropyReal (F t) := by
  classical
  let Q : PMF (Fin n × α) :=
    (PMF.uniformFintype (Fin n)).bind (fun t ↦ (F t).map (fun a ↦ (t, a)))
  have hQ : ∀ (t : Fin n) (a : α), (Q (t, a)).toReal = (n : ℝ)⁻¹ * (F t a).toReal := fun t a ↦ by
    have h1 : Q (t, a) = (n : ℝ≥0∞)⁻¹ * F t a := by
      dsimp only [Q]; rw [PMF.bind_apply, tsum_eq_single t]
      · rw [PMF.uniformFintype_apply, Fintype.card_fin, PMF.map_apply, tsum_eq_single a]
        · simp
        · intro a' ha'; simp [ha'.symm]
      · intro s hs; rw [PMF.map_apply]
        suffices ∀ a' : α, (t, a) ≠ (s, a') by simp [this]
        intro a' h; exact hs (Prod.ext_iff.mp h).1.symm
    rw [h1, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  change pmfShannonEntropyReal Q = _
  rw [pmfShannonEntropyReal_def, Fintype.sum_prod_type]
  have hrow : ∀ t : Fin n,
      (∑ a : α, Real.negMulLog (Q (t, a)).toReal) =
        Real.negMulLog ((n : ℝ)⁻¹) + (n : ℝ)⁻¹ * pmfShannonEntropyReal (F t) := fun t ↦ by
    have hterm : ∀ a : α, Real.negMulLog (Q (t, a)).toReal =
        (F t a).toReal * Real.negMulLog ((n : ℝ)⁻¹) +
          (n : ℝ)⁻¹ * Real.negMulLog (F t a).toReal := fun a ↦ by
      rw [hQ t a, Real.negMulLog_mul]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, (F t).sum_toReal_eq_one, one_mul,
      ← Finset.mul_sum, ← pmfShannonEntropyReal_def]
  simp_rw [hrow, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]

private lemma map_pi_snd {n : ℕ} [Finite X] [Finite Z] (P_XZ : PMF (X × Z)) :
    (PMF.pi fun _ : Fin n ↦ P_XZ).map (fun xz i ↦ (xz i).2) =
      PMF.pi fun _ : Fin n ↦ P_XZ.map Prod.snd := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype Z := Fintype.ofFinite Z
  ext z
  rw [PMF.map_apply, tsum_fintype, PMF.pi_apply]
  have hprod : (∏ i : Fin n, (P_XZ.map Prod.snd) (z i)) =
      ∏ i : Fin n, ∑ xz₀ : X × Z, if z i = xz₀.2 then P_XZ xz₀ else 0 :=
    Finset.prod_congr rfl fun i _ ↦ by rw [PMF.map_apply, tsum_fintype]
  rw [hprod, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun xz _ ↦ ?_
  by_cases hz : z = fun i ↦ (xz i).2
  · simp [hz, PMF.pi_apply]
  · have hnot : ¬ ∀ i : Fin n, z i = (xz i).2 := fun hall ↦ hz (funext hall)
    rw [not_forall] at hnot
    rcases hnot with ⟨i₀, hi₀⟩
    simp only [hz, ↓reduceIte]
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

private lemma pmfShannonEntropyReal_pi_const {n : ℕ} {α : Type*} [Fintype α] (P : PMF α) :
    pmfShannonEntropyReal (PMF.pi fun _ : Fin n ↦ P) = (n : ℝ) * pmfShannonEntropyReal P := by
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have h1 := pmfEntropyBase_pi 2 (fun _ : Fin n ↦ P)
  simp only [pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc] at h1
  exact (div_left_inj₀ hlog2).mp h1

private lemma sum_pmfShannonEntropyReal_coord_sub_ge {n : ℕ} {Ω A W : Type*}
    [Fintype A] [Fintype W] (J : PMF Ω) (fA : Ω → Fin n → A) (fW : Ω → W) :
    pmfShannonEntropyReal (J.map fun ω ↦ (fA ω, fW ω)) - pmfShannonEntropyReal (J.map fW) ≤
      ∑ t : Fin n,
        (pmfShannonEntropyReal (J.map fun ω ↦ (fA ω t, fW ω)) -
          pmfShannonEntropyReal (J.map fW)) := by
  induction n with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    have hinj : Function.Injective (fun w : W ↦ ((Fin.elim0 : Fin 0 → A), w)) :=
      fun _ _ h ↦ (Prod.mk.injEq _ _ _ _).mp h |>.2
    have hmap : J.map (fun ω ↦ (fA ω, fW ω)) =
        (J.map fW).map (fun w ↦ ((Fin.elim0 : Fin 0 → A), w)) := by
      rw [PMF.map_comp]; congr 1; funext ω; exact Prod.ext (Subsingleton.elim _ _) rfl
    rw [hmap, pmfShannonEntropyReal_map_of_injective _ hinj, sub_self]
  | succ m ih =>
    let R : PMF ((A × (Fin m → A)) × W) :=
      J.map (fun ω ↦ ((fA ω (Fin.last m), fun j : Fin m ↦ fA ω j.castSucc), fW ω))
    have hR : pmfShannonEntropyReal (J.map fun ω ↦ (fA ω, fW ω)) = pmfShannonEntropyReal R := by
      dsimp only [R]
      have heq : (fun ω ↦ ((fA ω (Fin.last m), fun j : Fin m ↦ fA ω j.castSucc), fW ω)) =
          (Prod.map (Fin.snocEquiv (fun _ : Fin (m + 1) ↦ A)).symm id) ∘
            (fun ω ↦ (fA ω, fW ω)) := by
        funext ω; ext1 <;> [ext1 <;> [rfl; (funext j; rfl)]; rfl]
      rw [heq, ← PMF.map_comp]
      exact (pmfShannonEntropyReal_map_of_injective _
        ((Fin.snocEquiv _).symm.injective.prodMap Function.injective_id)).symm
    have hssa := pmfShannonEntropyReal_ssa R
    have hsnd : R.map Prod.snd = J.map fW := by dsimp [R]; rw [PMF.map_comp]; rfl
    have h1 : R.map (fun ω ↦ (ω.1.1, ω.2)) = J.map (fun ω ↦ (fA ω (Fin.last m), fW ω)) := by
      dsimp [R]; rw [PMF.map_comp]; rfl
    have h2 : R.map (fun ω ↦ (ω.1.2, ω.2)) =
        J.map (fun ω ↦ (fun j : Fin m ↦ fA ω j.castSucc, fW ω)) := by
      dsimp [R]; rw [PMF.map_comp]; rfl
    rw [hsnd, h1, h2] at hssa; rw [hR, Fin.sum_univ_castSucc]
    linarith [ih (fun ω j ↦ fA ω j.castSucc)]

private lemma pmfShannonEntropyReal_sub_le_of_chain {Ω U V W : Type*}
    [Fintype U] [Fintype V] [Fintype W]
    (J : PMF Ω) (fU : Ω → U) (fV : Ω → V) (fW : Ω → W) :
    (pmfShannonEntropyReal (J.map fun ω ↦ (fU ω, fW ω)) - pmfShannonEntropyReal (J.map fW)) -
      (pmfShannonEntropyReal (J.map fun ω ↦ (fU ω, (fV ω, fW ω))) -
        pmfShannonEntropyReal (J.map fun ω ↦ (fV ω, fW ω))) ≤
      pmfShannonEntropyReal (J.map fV) := by
  have h1 : pmfShannonEntropyReal (J.map fun ω ↦ (fU ω, fW ω)) ≤
      pmfShannonEntropyReal (J.map fun ω ↦ (fU ω, (fV ω, fW ω))) := by
    rw [show J.map (fun ω ↦ (fU ω, fW ω)) =
        (J.map fun ω ↦ (fU ω, (fV ω, fW ω))).map (fun x ↦ (x.1, x.2.2)) by
      rw [PMF.map_comp]; rfl]
    exact pmfShannonEntropyReal_map_le _ _
  let R : PMF ((V × W) × Unit) := J.map (fun ω ↦ ((fV ω, fW ω), ()))
  have h2 := pmfShannonEntropyReal_ssa R
  have hR : pmfShannonEntropyReal R = pmfShannonEntropyReal (J.map fun ω ↦ (fV ω, fW ω)) := by
    dsimp [R]
    rw [show (fun ω ↦ ((fV ω, fW ω), ())) = (fun x ↦ (x, ())) ∘ (fun ω ↦ (fV ω, fW ω)) from rfl,
      ← PMF.map_comp]
    exact pmfShannonEntropyReal_map_of_injective _ (fun _ _ h ↦ (Prod.mk.injEq _ _ _ _).mp h |>.1)
  have hRsnd : pmfShannonEntropyReal (R.map Prod.snd) = 0 := by
    have hpure : R.map Prod.snd = PMF.pure () := by
      dsimp [R]
      rw [PMF.map_comp, show (Prod.snd ∘ fun ω ↦ ((fV ω, fW ω), ())) = Function.const Ω () from rfl,
        PMF.map_const]
    rw [hpure, pmfShannonEntropyReal_pure]
  have hR1 : pmfShannonEntropyReal (R.map fun ω ↦ (ω.1.1, ω.2)) =
      pmfShannonEntropyReal (J.map fV) := by
    dsimp [R]
    rw [PMF.map_comp, show ((fun ω : (V × W) × Unit ↦ (ω.1.1, ω.2)) ∘
        fun ω ↦ ((fV ω, fW ω), ())) = (fun x ↦ (x, ())) ∘ fV from rfl, ← PMF.map_comp]
    exact pmfShannonEntropyReal_map_of_injective _ (fun _ _ h ↦ (Prod.mk.injEq _ _ _ _).mp h |>.1)
  have hR2 : pmfShannonEntropyReal (R.map fun ω ↦ (ω.1.2, ω.2)) =
      pmfShannonEntropyReal (J.map fW) := by
    dsimp [R]
    rw [PMF.map_comp, show ((fun ω : (V × W) × Unit ↦ (ω.1.2, ω.2)) ∘
        fun ω ↦ ((fV ω, fW ω), ())) = (fun x ↦ (x, ())) ∘ fW from rfl, ← PMF.map_comp]
    exact pmfShannonEntropyReal_map_of_injective _ (fun _ _ h ↦ (Prod.mk.injEq _ _ _ _).mp h |>.1)
  linarith

private lemma channelJointPMF_codeCoordAuxChannel {n M M₀ : ℕ} [NeZero M₀]
    (P_XZ : PMF (X × Z)) (C : CondRDPCode X Z n M M₀) (t : Fin n) :
    channelJointPMF P_XZ (codeCoordAuxChannel P_XZ C t) =
      (codeJointPMF P_XZ C).map (fun w ↦ ((w.1 t, w.2.1 t), (w.2.2.2.1, w.2.2.1, w.2.1))) := by
  change channelJointPMF P_XZ (fun xz₀ ↦ (insertCoordPMF P_XZ t xz₀).bind _) = _
  rw [channelJointPMF_bind_insertCoordPMF, codeJointPMF_def, PMF.map_bind]
  congr 1; funext xz; rw [PMF.map_bind, PMF.map_bind]; congr 1; funext k
  rw [PMF.map_comp, PMF.map_bind]
  change (C.enc _ _ k).bind (fun m ↦ PMF.pure _) = (C.enc _ _ k).bind _
  congr 1; funext m; rw [PMF.map_comp]
  exact ((C.dec m (fun i ↦ (xz i).2) k).map_const ((xz t), (m, k, fun i ↦ (xz i).2))).symm

private lemma channelJointPMF_codeAuxEncoderChannel {n M M₀ : ℕ} [NeZero n] [NeZero M₀]
    (P_XZ : PMF (X × Z)) (C : CondRDPCode X Z n M M₀) :
    channelJointPMF P_XZ (codeAuxEncoderChannel P_XZ C) =
      (PMF.uniformFintype (Fin n)).bind (fun t ↦
        (channelJointPMF P_XZ (codeCoordAuxChannel P_XZ C t)).map
          (fun xzv ↦ (xzv.1, (t, xzv.2)))) := by
  rw [channelJointPMF_def, codeAuxEncoderChannel_def]
  conv_lhs => enter [2, xz₀]; rw [PMF.map_bind]
  rw [PMF.bind_comm P_XZ (PMF.uniformFintype (Fin n))]
  congr 1; funext t; rw [channelJointPMF_def, PMF.map_bind]
  congr 1; funext xz₀; rw [PMF.map_comp, PMF.map_comp]; rfl

/-- Time-mixing identity $n I(X_T; U \mid Z_T) = \sum_{t=1}^n I(X_t; M, K, Z^n \mid Z_t)$
(Section V, Eq. (9), lines 565–567). -/
theorem singleLetterCondMutualInfo_codeAuxEncoderChannel_eq_sum
    [Fintype X] [Fintype Z] {n M M₀ : ℕ} [NeZero n] [NeZero M₀]
    (P_XZ : PMF (X × Z)) (C : CondRDPCode X Z n M M₀) :
    (n : ℝ) * singleLetterCondMutualInfo P_XZ (codeAuxEncoderChannel P_XZ C) =
      ∑ t : Fin n, singleLetterCondMutualInfo P_XZ (codeCoordAuxChannel P_XZ C t) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  let G := fun t ↦ channelJointPMF P_XZ (codeCoordAuxChannel P_XZ C t)
  have hQ_ent : pmfShannonEntropyReal (channelJointPMF P_XZ (codeAuxEncoderChannel P_XZ C)) =
      (n : ℝ) * Real.negMulLog ((n : ℝ)⁻¹) +
        (n : ℝ)⁻¹ * ∑ t : Fin n, pmfShannonEntropyReal (G t) := by
    rw [channelJointPMF_codeAuxEncoderChannel]
    have heq : ((PMF.uniformFintype (Fin n)).bind fun t ↦
        (G t).map (fun xzv ↦ (xzv.1, (t, xzv.2)))) =
      (((PMF.uniformFintype (Fin n)).bind fun t ↦ (G t).map (fun xzv ↦ (t, xzv)))).map
        (fun txzv ↦ (txzv.2.1, (txzv.1, txzv.2.2))) := by
      rw [PMF.map_bind]; congr 1; funext t; rw [PMF.map_comp]; rfl
    have hinj : Function.Injective
        (fun txzv : Fin n × ((X × Z) × (Fin M × Fin M₀ × (Fin n → Z))) ↦
          (txzv.2.1, (txzv.1, txzv.2.2))) := by
      rintro ⟨t₁, xz₁, v₁⟩ ⟨t₂, xz₂, v₂⟩ h
      simp only [Prod.mk.injEq] at h; exact Prod.ext h.2.1 (Prod.ext h.1 h.2.2)
    rw [heq, pmfShannonEntropyReal_map_of_injective _ hinj,
      pmfShannonEntropyReal_uniform_bind_map_pair]
  have hQUZ_ent : pmfShannonEntropyReal
      ((channelJointPMF P_XZ (codeAuxEncoderChannel P_XZ C)).map (fun xzu ↦ (xzu.2, xzu.1.2))) =
      (n : ℝ) * Real.negMulLog ((n : ℝ)⁻¹) +
        (n : ℝ)⁻¹ * ∑ t : Fin n,
          pmfShannonEntropyReal ((G t).map (fun xzv ↦ (xzv.2, xzv.1.2))) := by
    rw [channelJointPMF_codeAuxEncoderChannel, PMF.map_bind]
    have heq : ((PMF.uniformFintype (Fin n)).bind fun t ↦
        ((G t).map (fun xzv ↦ (xzv.1, (t, xzv.2)))).map (fun xzu ↦ (xzu.2, xzu.1.2))) =
      (((PMF.uniformFintype (Fin n)).bind fun t ↦
        ((G t).map (fun xzv ↦ (xzv.2, xzv.1.2))).map (fun vz ↦ (t, vz)))).map
        (fun tvz ↦ ((tvz.1, tvz.2.1), tvz.2.2)) := by
      rw [PMF.map_bind]; congr 1; funext t; rw [PMF.map_comp, PMF.map_comp, PMF.map_comp]; rfl
    have hinj : Function.Injective
        (fun tvz : Fin n × ((Fin M × Fin M₀ × (Fin n → Z)) × Z) ↦
          ((tvz.1, tvz.2.1), tvz.2.2)) := by
      rintro ⟨t₁, v₁, z₁⟩ ⟨t₂, v₂, z₂⟩ h
      simp only [Prod.mk.injEq] at h; exact Prod.ext h.1.1 (Prod.ext h.1.2 h.2)
    rw [heq, pmfShannonEntropyReal_map_of_injective _ hinj,
      pmfShannonEntropyReal_uniform_bind_map_pair]
  simp only [singleLetterCondMutualInfo_def, pmfEntropyBase_def, Nat.cast_ofNat,
    ← pmfShannonEntropyReal_def, hQ_ent, hQUZ_ent, ← sub_div, ← add_div, ← Finset.sum_div]
  rw [← mul_div_assoc]; congr 1
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have := hn; field_simp; ring

/-- **Section V Converse Chain Eq. (5) (lines 557–568)**:
$n I(X_T; U \mid Z_T) \le \log_2 M$. -/
theorem mul_singleLetterCondMutualInfo_codeAuxEncoderChannel_le_logb
    [Fintype X] [Fintype Z] {n M M₀ : ℕ} [NeZero n] [NeZero M₀]
    (P_XZ : PMF (X × Z)) (C : CondRDPCode X Z n M M₀) :
    (n : ℝ) * singleLetterCondMutualInfo P_XZ (codeAuxEncoderChannel P_XZ C) ≤
      Real.logb 2 (M : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let J := codeJointPMF P_XZ C
  let fX := fun w : (Fin n → X) × (Fin n → Z) × Fin M₀ × Fin M × (Fin n → X) ↦ w.1
  let fM := fun w : (Fin n → X) × (Fin n → Z) × Fin M₀ × Fin M × (Fin n → X) ↦ w.2.2.2.1
  let fKZ := fun w : (Fin n → X) × (Fin n → Z) × Fin M₀ × Fin M × (Fin n → X) ↦ (w.2.2.1, w.2.1)
  let uAux := fun w ↦ (fM w, fKZ w)
  have hGt_UZ : ∀ t : Fin n,
      pmfShannonEntropyReal
        ((channelJointPMF P_XZ (codeCoordAuxChannel P_XZ C t)).map (fun xzv ↦ (xzv.2, xzv.1.2))) =
      pmfShannonEntropyReal (J.map uAux) := fun t ↦ by
    rw [channelJointPMF_codeCoordAuxChannel, PMF.map_comp]
    have heq : ((fun xzv : (X × Z) × (Fin M × Fin M₀ × (Fin n → Z)) ↦ (xzv.2, xzv.1.2)) ∘
        fun w ↦ ((w.1 t, w.2.1 t), uAux w)) =
        (fun v : Fin M × Fin M₀ × (Fin n → Z) ↦ (v, v.2.2 t)) ∘ uAux := by rfl
    rw [heq, ← PMF.map_comp]
    exact pmfShannonEntropyReal_map_of_injective _ (fun _ _ h ↦ (Prod.mk.injEq _ _ _ _).mp h |>.1)
  have hGt_all : ∀ t : Fin n,
      pmfShannonEntropyReal (channelJointPMF P_XZ (codeCoordAuxChannel P_XZ C t)) =
      pmfShannonEntropyReal (J.map (fun w ↦ (fX w t, uAux w))) := fun t ↦ by
    rw [channelJointPMF_codeCoordAuxChannel]
    have heq : (fun w ↦ ((w.1 t, w.2.1 t), uAux w)) =
      (fun xv : X × (Fin M × Fin M₀ × (Fin n → Z)) ↦ ((xv.1, xv.2.2.2 t), xv.2)) ∘
        (fun w ↦ (fX w t, uAux w)) := by rfl
    rw [heq, ← PMF.map_comp]; refine pmfShannonEntropyReal_map_of_injective _ ?_
    rintro ⟨x₁, v₁⟩ ⟨x₂, v₂⟩ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.1.1 h.2
  have hXKZ_map : J.map (fun w ↦ (fX w, fKZ w)) =
      (channelJointPMF (PMF.pi fun _ : Fin n ↦ P_XZ)
        (fun _ ↦ PMF.uniformFintype (Fin M₀))).map
        (fun xzk ↦ (fun i ↦ (xzk.1 i).1, (xzk.2, fun i ↦ (xzk.1 i).2))) := by
    dsimp only [J, fX, fKZ]
    rw [codeJointPMF_def, channelJointPMF_def, PMF.map_bind, PMF.map_bind]
    congr 1; funext xz; rw [PMF.map_bind, PMF.map_comp]
    change (PMF.uniformFintype (Fin M₀)).bind _ =
      (PMF.uniformFintype (Fin M₀)).bind (fun k ↦ PMF.pure _)
    congr 1; funext k
    have hmc : ∀ p : PMF (Fin n → X),
        (p.map fun _ ↦ ((fun i ↦ (xz i).1), (k, fun i ↦ (xz i).2))) =
          PMF.pure ((fun i ↦ (xz i).1), (k, fun i ↦ (xz i).2)) := fun p ↦ p.map_const _
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, hmc, PMF.bind_const]
  have hXKZ_ent : pmfShannonEntropyReal (J.map (fun w ↦ (fX w, fKZ w))) =
      (n : ℝ) * pmfShannonEntropyReal P_XZ +
        pmfShannonEntropyReal (PMF.uniformFintype (Fin M₀)) := by
    have hinj : Function.Injective
        (fun xzk : (Fin n → X × Z) × Fin M₀ ↦
          (fun i ↦ (xzk.1 i).1, (xzk.2, fun i ↦ (xzk.1 i).2))) := by
      rintro ⟨xz₁, k₁⟩ ⟨xz₂, k₂⟩ h; simp only [Prod.mk.injEq] at h
      exact Prod.ext (funext fun i ↦ Prod.ext (congrFun h.1 i) (congrFun h.2.2 i)) h.2.1
    rw [hXKZ_map, pmfShannonEntropyReal_map_of_injective _ hinj,
      pmfShannonEntropyReal_channelJointPMF, pmfShannonEntropyReal_pi_const,
      ← Finset.sum_mul, (PMF.pi fun _ : Fin n ↦ P_XZ).sum_toReal_eq_one, one_mul]
  have hKZ_ent : pmfShannonEntropyReal (J.map fKZ) =
      (n : ℝ) * pmfShannonEntropyReal (P_XZ.map Prod.snd) +
        pmfShannonEntropyReal (PMF.uniformFintype (Fin M₀)) := by
    have hKZ_map : J.map fKZ =
        (channelJointPMF ((PMF.pi fun _ : Fin n ↦ P_XZ).map (fun xz i ↦ (xz i).2))
          (fun _ ↦ PMF.uniformFintype (Fin M₀))).map Prod.swap := by
      rw [show J.map fKZ = (J.map (fun w ↦ (fX w, fKZ w))).map Prod.snd by
        rw [PMF.map_comp]; rfl, hXKZ_map, PMF.map_comp,
        channelJointPMF_def, channelJointPMF_def, PMF.bind_map, PMF.map_bind, PMF.map_bind]
      congr 1; funext xz; dsimp only [Function.comp_def]; rw [PMF.map_comp, PMF.map_comp]; rfl
    rw [hKZ_map, pmfShannonEntropyReal_map_of_injective _ Prod.swap_injective,
      pmfShannonEntropyReal_channelJointPMF, map_pi_snd, pmfShannonEntropyReal_pi_const,
      ← Finset.sum_mul, (PMF.pi fun _ : Fin n ↦ P_XZ.map Prod.snd).sum_toReal_eq_one, one_mul]
  have hcoord := sum_pmfShannonEntropyReal_coord_sub_ge J fX uAux
  have hchain := pmfShannonEntropyReal_sub_le_of_chain J fX fM fKZ
  have hM_card : pmfShannonEntropyReal (J.map fM) ≤ Real.log (M : ℝ) := by
    have h := pmfShannonEntropyReal_le_log_card (J.map fM); rw [Fintype.card_fin] at h; exact h
  rw [singleLetterCondMutualInfo_codeAuxEncoderChannel_eq_sum]
  simp only [singleLetterCondMutualInfo_def, pmfEntropyBase_def, Nat.cast_ofNat,
    ← pmfShannonEntropyReal_def, hGt_UZ, hGt_all, ← sub_div, ← add_div]
  rw [← Finset.sum_div, Real.logb, div_le_div_iff_of_pos_right hlog2]
  have hsum_eq : (∑ t : Fin n,
      (pmfShannonEntropyReal P_XZ + pmfShannonEntropyReal (J.map uAux) -
        pmfShannonEntropyReal (P_XZ.map Prod.snd) -
        pmfShannonEntropyReal (J.map fun w ↦ (fX w t, uAux w)))) =
      (n : ℝ) * (pmfShannonEntropyReal P_XZ - pmfShannonEntropyReal (P_XZ.map Prod.snd)) -
        ∑ t : Fin n,
          (pmfShannonEntropyReal (J.map fun w ↦ (fX w t, uAux w)) -
            pmfShannonEntropyReal (J.map uAux)) := by
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [hsum_eq]; linarith

/-- **Section V Converse Chain for the time-mixed channel $W_{Y_T \mid X_T, Z_T}$**:
$n I(X_T; Y_T \mid Z_T) \le \log_2 M$ (lines 557–568 & 586–588). -/
theorem mul_singleLetterCondMutualInfo_codeTimeMixedChannel_le_logb
    [Fintype X] [Fintype Z] {n M M₀ : ℕ} [NeZero n] [NeZero M₀]
    (P_XZ : PMF (X × Z)) (C : CondRDPCode X Z n M M₀) :
    (n : ℝ) * singleLetterCondMutualInfo P_XZ (codeTimeMixedChannel P_XZ C) ≤
      Real.logb 2 (M : ℝ) :=
  (mul_le_mul_of_nonneg_left (singleLetterCondMutualInfo_codeTimeMixedChannel_le P_XZ C)
    (Nat.cast_nonneg n)).trans
    (mul_singleLetterCondMutualInfo_codeAuxEncoderChannel_le_logb P_XZ C)

private lemma map_eval_pi_const'' {n : ℕ} {β : Type*} (P : PMF β) (i : Fin n) :
    (PMF.pi fun _ : Fin n ↦ P).map (fun x ↦ x i) = P := by
  classical
  ext a; rw [PMF.map_apply]
  let eqv : (β × (∀ j : {j : Fin n // j ≠ i}, β)) ≃ (Fin n → β) :=
    (Equiv.piSplitAt i (fun _ : Fin n ↦ β)).symm
  rw [← eqv.tsum_eq, _root_.tsum_prod']
  have hprod : ∀ (b : β) (g : ∀ j : {j : Fin n // j ≠ i}, β),
      PMF.pi (fun _ : Fin n ↦ P) (eqv (b, g)) =
        P b * PMF.pi (fun _ : {j : Fin n // j ≠ i} ↦ P) g := fun b g ↦ by
    rw [PMF.pi_apply, PMF.pi_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hi : eqv (b, g) i = b := by simp [eqv]
    rw [hi]; congr 1; rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
    let esub : ↥(Finset.univ.erase i) ≃ {j : Fin n // j ≠ i} :=
      ⟨fun j ↦ ⟨j.1, (Finset.mem_erase.mp j.2).1⟩,
        fun j ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [← esub.symm.prod_comp]; refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj : eqv (b, g) j.1 = g j := by simp [eqv, j.2]
    simpa [esub] using congrArg P hj
  have hrow : ∀ b : β, (∑' g : ∀ j : {j : Fin n // j ≠ i}, β,
      if a = eqv (b, g) i then PMF.pi (fun _ : Fin n ↦ P) (eqv (b, g)) else 0) =
      if a = b then P b else 0 := fun b ↦ by
    have hi : ∀ g, eqv (b, g) i = b := fun g ↦ by simp [eqv]
    simp_rw [hi, hprod b]
    by_cases hab : a = b <;>
      [simp only [hab, ↓reduceIte, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]; simp [hab]]
  simp_rw [hrow]; rw [tsum_eq_single a] <;> [simp; (intro b hb; simp [hb.symm])]

/-- **Section V Converse Chain Eq. (6) (lines 570–580)**:
when $(Y^n, Z^n)$ is i.i.d. under `C`,
$n I(Y_T; U \mid Z_T) \le \log_2 (M M_0)$. -/
theorem mul_auxOutputCondMutualInfo_codeAux_le_logb_of_iid
    [Fintype X] [Fintype Z] {n M M₀ : ℕ} [NeZero n] [NeZero M₀]
    (P_XZ : PMF (X × Z)) (C : CondRDPCode X Z n M M₀)
    {W_YZ : Z → PMF X}
    (h_iid : codeOutputSideInfoPMF P_XZ C =
      (PMF.pi fun _ : Fin n ↦ channelJointPMF (P_XZ.map Prod.snd) W_YZ).map
        (fun zy ↦ (fun i ↦ (zy i).2, fun i ↦ (zy i).1))) :
    (n : ℝ) * auxOutputCondMutualInfo P_XZ
        (codeAuxEncoderChannel P_XZ C) (codeAuxDecoderChannel C) ≤
      Real.logb 2 ((M * M₀ : ℕ) : ℝ) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let J := codeJointPMF P_XZ C
  let fY := fun w : (Fin n → X) × (Fin n → Z) × Fin M₀ × Fin M × (Fin n → X) ↦ w.2.2.2.2
  let fZ := fun w : (Fin n → X) × (Fin n → Z) × Fin M₀ × Fin M × (Fin n → X) ↦ w.2.1
  let fMK := fun w : (Fin n → X) × (Fin n → Z) × Fin M₀ × Fin M × (Fin n → X) ↦
    (w.2.2.2.1, w.2.2.1)
  let fMKZ := fun w ↦ (fMK w, fZ w)
  let P_UZ :=
    (channelJointPMF P_XZ (codeAuxEncoderChannel P_XZ C)).map (fun xzu ↦ (xzu.2, xzu.1.2))
  let Q_UZY := channelJointPMF P_UZ (codeAuxDecoderChannel C)
  have hPUZ_eq : P_UZ =
      (PMF.uniformFintype (Fin n)).bind (fun t ↦
        J.map (fun w ↦ ((t, w.2.2.2.1, w.2.2.1, w.2.1), w.2.1 t))) := by
    dsimp only [P_UZ, J]; rw [channelJointPMF_codeAuxEncoderChannel, PMF.map_bind]
    congr 1; funext t; rw [channelJointPMF_codeCoordAuxChannel, PMF.map_comp, PMF.map_comp]; rfl
  have hQUZY_eq : Q_UZY =
      (PMF.uniformFintype (Fin n)).bind (fun t ↦
        J.map (fun w ↦ (((t, w.2.2.2.1, w.2.2.1, w.2.1), w.2.1 t), w.2.2.2.2 t))) := by
    dsimp only [Q_UZY]; rw [hPUZ_eq, channelJointPMF_def, PMF.bind_bind]
    congr 1; funext t; dsimp only [J]
    rw [codeJointPMF_def, PMF.bind_map, PMF.bind_bind, PMF.map_bind]
    congr 1; funext xz; rw [PMF.bind_bind, PMF.map_bind]; congr 1; funext k
    rw [PMF.bind_bind, PMF.map_bind]; congr 1; funext m; rw [codeAuxDecoderChannel_def]
    dsimp only [Function.comp_def]
    have hmc : ∀ p : PMF (Fin n → X),
        (p.bind fun _ ↦ (C.dec m (fun i ↦ (xz i).2) k).map
          (fun y ↦ (((t, m, k, fun i ↦ (xz i).2), (xz t).2), y t))) =
        (C.dec m (fun i ↦ (xz i).2) k).map
          (fun y ↦ (((t, m, k, fun i ↦ (xz i).2), (xz t).2), y t)) := fun p ↦ p.bind_const _
    simp only [PMF.bind_map, Function.comp_def, hmc, PMF.map_comp]
  have hPUZ_ent : pmfShannonEntropyReal P_UZ =
      (n : ℝ) * Real.negMulLog ((n : ℝ)⁻¹) +
        (n : ℝ)⁻¹ * ∑ _t : Fin n, pmfShannonEntropyReal (J.map fMKZ) := by
    have heq : P_UZ =
        (((PMF.uniformFintype (Fin n)).bind fun t ↦
          (J.map fMKZ).map (fun mkz ↦ (t, mkz)))).map
          (fun tmkz ↦ ((tmkz.1, tmkz.2.1.1, tmkz.2.1.2, tmkz.2.2), tmkz.2.2 tmkz.1)) := by
      rw [hPUZ_eq, PMF.map_bind]; congr 1; funext t; rw [PMF.map_comp, PMF.map_comp]; rfl
    have hinj : Function.Injective
        (fun tmkz : Fin n × ((Fin M × Fin M₀) × (Fin n → Z)) ↦
          ((tmkz.1, tmkz.2.1.1, tmkz.2.1.2, tmkz.2.2), tmkz.2.2 tmkz.1)) := by
      rintro ⟨t₁, ⟨m₁, k₁⟩, z₁⟩ ⟨t₂, ⟨m₂, k₂⟩, z₂⟩ h; simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1.1 (Prod.ext (Prod.ext h.1.2.1 h.1.2.2.1) h.1.2.2.2)
    rw [heq, pmfShannonEntropyReal_map_of_injective _ hinj,
      pmfShannonEntropyReal_uniform_bind_map_pair]
  have hQUZY_ent : pmfShannonEntropyReal Q_UZY =
      (n : ℝ) * Real.negMulLog ((n : ℝ)⁻¹) +
        (n : ℝ)⁻¹ * ∑ t : Fin n,
          pmfShannonEntropyReal (J.map (fun w ↦ (fY w t, fMKZ w))) := by
    have heq : Q_UZY =
        (((PMF.uniformFintype (Fin n)).bind fun t ↦
          (J.map (fun w ↦ (fY w t, fMKZ w))).map (fun ymkz ↦ (t, ymkz)))).map
          (fun tymkz ↦
            (((tymkz.1, tymkz.2.2.1.1, tymkz.2.2.1.2, tymkz.2.2.2),
              tymkz.2.2.2 tymkz.1), tymkz.2.1)) := by
      rw [hQUZY_eq, PMF.map_bind]; congr 1; funext t; rw [PMF.map_comp, PMF.map_comp]; rfl
    have hinj : Function.Injective
        (fun tymkz : Fin n × (X × ((Fin M × Fin M₀) × (Fin n → Z))) ↦
          (((tymkz.1, tymkz.2.2.1.1, tymkz.2.2.1.2, tymkz.2.2.2),
            tymkz.2.2.2 tymkz.1), tymkz.2.1)) := by
      rintro ⟨t₁, y₁, ⟨m₁, k₁⟩, z₁⟩ ⟨t₂, y₂, ⟨m₂, k₂⟩, z₂⟩ h; simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1.1.1 (Prod.ext h.2 (Prod.ext (Prod.ext h.1.1.2.1 h.1.1.2.2.1) h.1.1.2.2.2))
    rw [heq, pmfShannonEntropyReal_map_of_injective _ hinj,
      pmfShannonEntropyReal_uniform_bind_map_pair]
  have hZ_map : J.map fZ = PMF.pi (fun _ : Fin n ↦ P_XZ.map Prod.snd) := by
    rw [← map_pi_snd P_XZ]; dsimp only [J, fZ]; rw [codeJointPMF_def, PMF.map_bind]
    change (PMF.pi fun _ : Fin n ↦ P_XZ).bind _ =
      (PMF.pi fun _ : Fin n ↦ P_XZ).bind (fun xz ↦ PMF.pure (fun i ↦ (xz i).2))
    congr 1; funext xz
    have hmc : ∀ p : PMF (Fin n → X),
        (p.map fun _ ↦ (fun i ↦ (xz i).2)) = PMF.pure (fun i ↦ (xz i).2) := fun p ↦ p.map_const _
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, hmc, PMF.bind_const]
  have hPUZ_snd : P_UZ.map Prod.snd = P_XZ.map Prod.snd := by
    rw [hPUZ_eq, PMF.map_bind]
    have hrow : ∀ t : Fin n,
        (J.map (fun w ↦ ((t, w.2.2.2.1, w.2.2.1, w.2.1), w.2.1 t))).map Prod.snd =
        P_XZ.map Prod.snd := fun t ↦ by
      rw [PMF.map_comp,
        show (Prod.snd ∘ fun w : (Fin n → X) × (Fin n → Z) × Fin M₀ × Fin M × (Fin n → X) ↦
          ((t, w.2.2.2.1, w.2.2.1, w.2.1), w.2.1 t)) = (fun z : Fin n → Z ↦ z t) ∘ fZ from rfl,
        ← PMF.map_comp, hZ_map, map_eval_pi_const'']
    simp_rw [hrow, PMF.bind_const]
  have hQUZY_YZ : Q_UZY.map (fun uzy ↦ (uzy.2, uzy.1.2)) =
      (channelJointPMF (P_XZ.map Prod.snd) W_YZ).map Prod.swap := by
    rw [hQUZY_eq, PMF.map_bind]
    have hrow : ∀ t : Fin n,
        (J.map (fun w ↦ (((t, w.2.2.2.1, w.2.2.1, w.2.1), w.2.1 t), w.2.2.2.2 t))).map
          (fun uzy ↦ (uzy.2, uzy.1.2)) =
        (channelJointPMF (P_XZ.map Prod.snd) W_YZ).map Prod.swap := fun t ↦ by
      have h1 : (J.map (fun w ↦ (((t, w.2.2.2.1, w.2.2.1, w.2.1), w.2.1 t), w.2.2.2.2 t))).map
          (fun uzy ↦ (uzy.2, uzy.1.2)) =
          (codeOutputSideInfoPMF P_XZ C).map (fun yz ↦ (yz.1 t, yz.2 t)) := by
        dsimp only [J]; rw [codeOutputSideInfoPMF_def, PMF.map_comp, PMF.map_comp]; rfl
      rw [h1, h_iid, PMF.map_comp,
        show ((fun yz : (Fin n → X) × (Fin n → Z) ↦ (yz.1 t, yz.2 t)) ∘
          fun zy : Fin n → Z × X ↦ (fun i ↦ (zy i).2, fun i ↦ (zy i).1)) =
          Prod.swap ∘ (fun zy : Fin n → Z × X ↦ zy t) from rfl,
        ← PMF.map_comp, map_eval_pi_const'']
    simp_rw [hrow, PMF.bind_const]
  have hYZ_ent : pmfShannonEntropyReal (J.map (fun w ↦ (fY w, fZ w))) =
      (n : ℝ) * pmfShannonEntropyReal (Q_UZY.map (fun uzy ↦ (uzy.2, uzy.1.2))) := by
    have hinj : Function.Injective
        (fun zy : Fin n → Z × X ↦ (fun i ↦ (zy i).2, fun i ↦ (zy i).1)) := by
      intro zy₁ zy₂ h; simp only [Prod.mk.injEq] at h
      exact funext fun i ↦ Prod.ext (congrFun h.2 i) (congrFun h.1 i)
    rw [show J.map (fun w ↦ (fY w, fZ w)) = codeOutputSideInfoPMF P_XZ C from
      (codeOutputSideInfoPMF_def P_XZ C).symm]
    rw [h_iid, pmfShannonEntropyReal_map_of_injective _ hinj, pmfShannonEntropyReal_pi_const,
      hQUZY_YZ, pmfShannonEntropyReal_map_of_injective _ Prod.swap_injective]
  have hZ_ent : pmfShannonEntropyReal (J.map fZ) =
      (n : ℝ) * pmfShannonEntropyReal (P_UZ.map Prod.snd) := by
    rw [hZ_map, pmfShannonEntropyReal_pi_const, hPUZ_snd]
  have hcoord := sum_pmfShannonEntropyReal_coord_sub_ge J fY fMKZ
  have hchain := pmfShannonEntropyReal_sub_le_of_chain J fY fMK fZ
  have hMK_card : pmfShannonEntropyReal (J.map fMK) ≤ Real.log ((M * M₀ : ℕ) : ℝ) := by
    have h := pmfShannonEntropyReal_le_log_card (J.map fMK)
    rwa [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
  rw [auxOutputCondMutualInfo_def, singleLetterCondMutualInfo_def]
  change (n : ℝ) * (pmfEntropyBase 2 P_UZ +
      pmfEntropyBase 2 (Q_UZY.map (fun uzy ↦ (uzy.2, uzy.1.2))) -
      pmfEntropyBase 2 (P_UZ.map Prod.snd) - pmfEntropyBase 2 Q_UZY) ≤ _
  simp only [pmfEntropyBase_def, Nat.cast_ofNat, ← pmfShannonEntropyReal_def, ← sub_div, ← add_div]
  rw [← mul_div_assoc, Real.logb, div_le_div_iff_of_pos_right hlog2, hPUZ_ent, hQUZY_ent]
  have hsum_eq : (n : ℝ) * ((n : ℝ) * Real.negMulLog ((n : ℝ)⁻¹) +
        (n : ℝ)⁻¹ * ∑ _t : Fin n, pmfShannonEntropyReal (J.map fMKZ) +
        pmfShannonEntropyReal (Q_UZY.map (fun uzy ↦ (uzy.2, uzy.1.2))) -
        pmfShannonEntropyReal (P_UZ.map Prod.snd) -
        ((n : ℝ) * Real.negMulLog ((n : ℝ)⁻¹) +
          (n : ℝ)⁻¹ * ∑ t : Fin n,
            pmfShannonEntropyReal (J.map (fun w ↦ (fY w t, fMKZ w))))) =
      (n : ℝ) * pmfShannonEntropyReal (Q_UZY.map (fun uzy ↦ (uzy.2, uzy.1.2))) -
        (n : ℝ) * pmfShannonEntropyReal (P_UZ.map Prod.snd) -
        ∑ t : Fin n,
          (pmfShannonEntropyReal (J.map (fun w ↦ (fY w t, fMKZ w))) -
            pmfShannonEntropyReal (J.map fMKZ)) := by
    simp_rw [Finset.sum_sub_distrib]; have := hn; field_simp; ring
  rw [hsum_eq]; linarith

end ConverseChains

end Papers.arxiv_2305_09318
end
