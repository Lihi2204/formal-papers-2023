module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xueyan Niu, Deniz Gündüz, Bo Bai, Wei Han,
   "Conditional Rate-Distortion-Perception Trade-Off", arXiv:2305.09318 (v1),
   https://arxiv.org/abs/2305.09318. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_09318.ChannelSynthesisDefs

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Local Channel Synthesis Lemma Conditioned on Side Information (Lemma 2)

Proof of the local channel synthesis (soft-covering) lemma conditioned on a side-information
sequence $w^n \in \mathcal{W}^n$ (Section III, Lemma 2 of Niu–Gündüz–Bai–Han, `arXiv:2305.09318v1`,
adapting Corollary VII.6 of Cuff 2013), together with non-asymptotic $L^2$-variance and Chebyshev
information-density tail bounds and the i.i.d. side-information averaged corollary used in the
achievability proof of Section IV.

## Main declarations

- `Papers.arxiv_2305_09318.sum_channelJointPMF_localBlock_mul_infoDensity`,
  `Papers.arxiv_2305_09318.sum_channelJointPMF_localBlock_mul_infoDensity_sub_sq`,
  `Papers.arxiv_2305_09318.localSynthesisExpectedTV_le`,
  `Papers.arxiv_2305_09318.localSynthesisExpectedTV_le_of_rate`,
  `Papers.arxiv_2305_09318.tendsto_localSynthesisExpectedTV_zero`,
  `Papers.arxiv_2305_09318.expect_localSynthesisExpectedTV_le_of_rate`,
  `Papers.arxiv_2305_09318.tendsto_expect_localSynthesisExpectedTV_zero`.

## Source correspondence

In `main.tex`:
- Section III, Lemma 2 (lines 358–366):
  `sum_channelJointPMF_localBlock_mul_infoDensity` through `tendsto_localSynthesisExpectedTV_zero`.
- Section IV, Equations (2)–(3) (lines 447–481):
  `expect_localSynthesisExpectedTV_le_of_rate`, `tendsto_expect_localSynthesisExpectedTV_zero`.

## Formalization Notes

None.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory Set

namespace Papers.arxiv_2305_09318

/-! ### Product-law moment identities and non-asymptotic local channel synthesis bound -/

section NonAsymptoticSynthesis
variable {U V W : Type*}

private def prodPiEquiv (n : ℕ) (X Y : Type*) : ((Fin n → X) × (Fin n → Y)) ≃ (Fin n → X × Y) :=
  { toFun := fun z i ↦ (z.1 i, z.2 i), invFun := fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2),
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

private lemma piSplit_toReal_family {ι α : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → PMF α)
    (i : ι) (a : α) (rest : {k // k ≠ i} → α) :
    (PMF.pi μ ((Equiv.piSplitAt i (fun _ ↦ α)).symm (a, rest))).toReal =
      (μ i a).toReal * (PMF.pi (fun k : {k // k ≠ i} ↦ μ k.1) rest).toReal := by
  let eqv := (Equiv.piSplitAt i (fun _ ↦ α)).symm
  rw [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hi : eqv (a, rest) i = a := by simp [eqv]
  rw [hi]; congr 1; rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
  let esub : ↥(Finset.univ.erase i) ≃ {k : ι // k ≠ i} :=
    { toFun := fun k ↦ ⟨k.1, (Finset.mem_erase.mp k.2).1⟩
      invFun := fun k ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← esub.symm.prod_comp]; refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hk : eqv (a, rest) k.1 = rest k := by simp [eqv, k.2]
  change (μ k.1 (eqv (a, rest) k.1)).toReal = (μ k.1 (rest k)).toReal; rw [hk]

private lemma sum_pi_eval_mul_family {α : Type*} [Fintype α] {n : ℕ} (μ : Fin n → PMF α)
    (g : α → ℝ) (i : Fin n) :
    (∑ z : Fin n → α, (PMF.pi μ z).toReal * g (z i)) = ∑ a : α, (μ i a).toReal * g a := by
  let eqv := (Equiv.piSplitAt i (fun _ : Fin n ↦ α)).symm
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (a : α) (rest : {k : Fin n // k ≠ i} → α),
      (PMF.pi μ (eqv (a, rest))).toReal * g (eqv (a, rest) i) =
        ((μ i a).toReal * g a) * (PMF.pi (fun k : {k // k ≠ i} ↦ μ k.1) rest).toReal :=
    fun a rest ↦ by
      have hi : eqv (a, rest) i = a := by simp [eqv]
      rw [hi, piSplit_toReal_family μ i a rest]; ring
  simp_rw [hterm, ← Finset.mul_sum,
    (PMF.pi (fun k : {k // k ≠ i} ↦ μ k.1)).sum_toReal_eq_one, mul_one]

private lemma sum_pi_pair_mul_family {α : Type*} [Fintype α] {n : ℕ} (μ : Fin n → PMF α)
    {i j : Fin n} (hne : j ≠ i) (G : α → α → ℝ) :
    (∑ z : Fin n → α, (PMF.pi μ z).toReal * G (z i) (z j)) =
      ∑ a : α, ∑ b : α, (μ i a).toReal * (μ j b).toReal * G a b := by
  let eqv1 := (Equiv.piSplitAt i (fun _ : Fin n ↦ α)).symm
  let j₀ : {k : Fin n // k ≠ i} := ⟨j, hne⟩
  rw [← eqv1.sum_comp, Fintype.sum_prod_type]
  have hs1 : ∀ (a : α) (rest : {k : Fin n // k ≠ i} → α),
      (PMF.pi μ (eqv1 (a, rest))).toReal * G (eqv1 (a, rest) i) (eqv1 (a, rest) j) =
        (μ i a).toReal *
          ((PMF.pi (fun k : {k // k ≠ i} ↦ μ k.1) rest).toReal * G a (rest j₀)) :=
    fun a rest ↦ by
      have h1 : eqv1 (a, rest) i = a := by simp [eqv1]
      have h2 : eqv1 (a, rest) j = rest j₀ := by simp [eqv1, j₀, hne]
      rw [h1, h2, piSplit_toReal_family μ i a rest]; ring
  simp_rw [hs1, ← Finset.mul_sum]
  let eqv2 := (Equiv.piSplitAt j₀ (fun _ : {k : Fin n // k ≠ i} ↦ α)).symm
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h2 : (∑ rest : {k : Fin n // k ≠ i} → α,
      (PMF.pi (fun k : {k // k ≠ i} ↦ μ k.1) rest).toReal * G a (rest j₀)) =
      ∑ b : α, (μ j b).toReal * G a b := by
    rw [← eqv2.sum_comp, Fintype.sum_prod_type]
    have hs2 : ∀ (b : α) (rest2 : {k // k ≠ j₀} → α),
        (PMF.pi (fun k : {k // k ≠ i} ↦ μ k.1) (eqv2 (b, rest2))).toReal *
            G a (eqv2 (b, rest2) j₀) =
          ((μ j b).toReal * G a b) *
            (PMF.pi (fun k : {k // k ≠ j₀} ↦ μ k.1.1) rest2).toReal :=
      fun b rest2 ↦ by
        have hj0 : eqv2 (b, rest2) j₀ = b := by simp [eqv2]
        rw [hj0, piSplit_toReal_family (fun k : {k : Fin n // k ≠ i} ↦ μ k.1) j₀ b rest2]; ring
    simp_rw [hs2, ← Finset.mul_sum,
      (PMF.pi (fun k : {k // k ≠ j₀} ↦ μ k.1.1)).sum_toReal_eq_one, mul_one]
  rw [h2, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring

private lemma sum_pi_centered_sq_family {α : Type*} [Fintype α] {n : ℕ} (μ : Fin n → PMF α)
    {g : Fin n → α → ℝ} (hmean : ∀ i : Fin n, ∑ a : α, (μ i a).toReal * g i a = 0) :
    (∑ z : Fin n → α, (PMF.pi μ z).toReal * (∑ i : Fin n, g i (z i)) ^ 2) =
      ∑ i : Fin n, ∑ a : α, (μ i a).toReal * (g i a) ^ 2 := by
  have hexp : ∀ z : Fin n → α, (PMF.pi μ z).toReal * (∑ i : Fin n, g i (z i)) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, (PMF.pi μ z).toReal * (g i (z i) * g j (z j)) := fun z ↦ by
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  simp_rw [hexp]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  have hpair : ∀ j : Fin n,
      (∑ z : Fin n → α, (PMF.pi μ z).toReal * (g i (z i) * g j (z j))) =
        if j = i then ∑ a : α, (μ i a).toReal * (g i a) ^ 2 else 0 := fun j ↦ by
    by_cases hji : j = i
    · subst hji; simp only [↓reduceIte, ← sq]
      exact sum_pi_eval_mul_family μ (fun a ↦ (g j a) ^ 2) j
    · simp only [hji, ↓reduceIte]
      rw [sum_pi_pair_mul_family μ hji (fun a b ↦ g i a * g j b)]
      have hfac : ∀ a : α, (∑ b : α, (μ i a).toReal * (μ j b).toReal * (g i a * g j b)) =
          ((μ i a).toReal * g i a) * ∑ b : α, (μ j b).toReal * g j b := fun a ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
      simp_rw [hfac, ← Finset.sum_mul, hmean j, mul_zero]
  simp_rw [hpair]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma sum_toReal_mul_abs_le_of_sq_le {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hsq : ∑ a : α, (μ a).toReal * (f a) ^ 2 ≤ B ^ 2) :
    ∑ a : α, (μ a).toReal * |f a| ≤ B := by
  set S : ℝ := ∑ a : α, (μ a).toReal * |f a|
  have hS_nn : 0 ≤ S :=
    Finset.sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg (abs_nonneg (f a))
  have hvar_nn : 0 ≤ ∑ a : α, (μ a).toReal * (|f a| - S) ^ 2 :=
    Finset.sum_nonneg fun a _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hvar_eq : (∑ a : α, (μ a).toReal * (|f a| - S) ^ 2) =
      (∑ a : α, (μ a).toReal * (f a) ^ 2) - S ^ 2 := by
    have hpt : ∀ a : α, (μ a).toReal * (|f a| - S) ^ 2 =
        (μ a).toReal * (f a) ^ 2 - 2 * S * ((μ a).toReal * |f a|) +
          S ^ 2 * (μ a).toReal := fun a ↦ by
      calc (μ a).toReal * (|f a| - S) ^ 2
          = (μ a).toReal * |f a| ^ 2 - 2 * S * ((μ a).toReal * |f a|) +
              S ^ 2 * (μ a).toReal := by ring
        _ = (μ a).toReal * (f a) ^ 2 - 2 * S * ((μ a).toReal * |f a|) +
              S ^ 2 * (μ a).toReal := by rw [sq_abs]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      μ.sum_toReal_eq_one, mul_one]
    change (∑ a : α, (μ a).toReal * (f a) ^ 2) - 2 * S * S + S ^ 2 =
      (∑ a : α, (μ a).toReal * (f a) ^ 2) - S ^ 2
    ring
  nlinarith

/-- Conditioned block information density expectation identity:
$\mathbb{E}_{(U^n, V^n) \sim P_{U^n V^n \mid W^n = w^n}}[\iota_{w^n}(U^n, V^n)] =
  \sum_{i=0}^{n-1} I(P_U(w_i), W_V(w_i))$. -/
theorem sum_channelJointPMF_localBlock_mul_infoDensity [Fintype U] [Fintype V] {n : ℕ}
    (P_U : W → PMF U) (W_V : W → DiscreteChannel U V) (w : Fin n → W) :
    (∑ z : (Fin n → U) × (Fin n → V),
      (channelJointPMF (localBlockInputPMF P_U w) (localBlockChannel W_V w) z).toReal *
        localBlockInfoDensity P_U W_V w z.1 z.2) =
      ∑ i : Fin n, channelMutualInfo (P_U (w i)) (W_V (w i)) := by
  rw [← (prodPiEquiv n U V).symm.sum_comp]
  have hcongr : ∀ z : Fin n → U × V,
      (channelJointPMF (localBlockInputPMF P_U w) (localBlockChannel W_V w)
          ((prodPiEquiv n U V).symm z)).toReal *
        localBlockInfoDensity P_U W_V w ((prodPiEquiv n U V).symm z).1
          ((prodPiEquiv n U V).symm z).2 =
      ∑ i : Fin n,
        (PMF.pi (fun j : Fin n ↦ channelJointPMF (P_U (w j)) (W_V (w j))) z).toReal *
          channelInfoDensity (P_U (w i)) (W_V (w i)) (z i) := fun z ↦ by
    dsimp only [prodPiEquiv]
    rw [channelJointPMF_localBlockInputPMF_apply, localBlockInfoDensity_def, Finset.mul_sum]; rfl
  simp_rw [hcongr]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sum_pi_eval_mul_family (fun j : Fin n ↦ channelJointPMF (P_U (w j)) (W_V (w j)))
    (channelInfoDensity (P_U (w i)) (W_V (w i))) i,
    sum_channelJointPMF_mul_channelInfoDensity (P_U (w i)) (W_V (w i))]

/-- Conditioned block information density variance identity:
$\mathrm{Var}_{P_{U^n V^n \mid W^n = w^n}}(\iota_{w^n}(U^n, V^n)) =
  \sum_{i=0}^{n-1} V(P_U(w_i), W_V(w_i))$. -/
theorem sum_channelJointPMF_localBlock_mul_infoDensity_sub_sq [Fintype U] [Fintype V] {n : ℕ}
    (P_U : W → PMF U) (W_V : W → DiscreteChannel U V) (w : Fin n → W) :
    (∑ z : (Fin n → U) × (Fin n → V),
      (channelJointPMF (localBlockInputPMF P_U w) (localBlockChannel W_V w) z).toReal *
        (localBlockInfoDensity P_U W_V w z.1 z.2 -
          ∑ i : Fin n, channelMutualInfo (P_U (w i)) (W_V (w i))) ^ 2) =
      ∑ i : Fin n, channelInfoVariance (P_U (w i)) (W_V (w i)) := by
  let μ : Fin n → PMF (U × V) := fun i ↦ channelJointPMF (P_U (w i)) (W_V (w i))
  let g : Fin n → U × V → ℝ := fun i z ↦
    channelInfoDensity (P_U (w i)) (W_V (w i)) z - channelMutualInfo (P_U (w i)) (W_V (w i))
  have hg_mean : ∀ i : Fin n, ∑ z : U × V, (μ i z).toReal * g i z = 0 := fun i ↦ by
    dsimp [μ, g]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      sum_channelJointPMF_mul_channelInfoDensity, (channelJointPMF _ _).sum_toReal_eq_one,
      one_mul, sub_self]
  rw [← (prodPiEquiv n U V).symm.sum_comp]
  have hcongr : ∀ z : Fin n → U × V,
      (channelJointPMF (localBlockInputPMF P_U w) (localBlockChannel W_V w)
          ((prodPiEquiv n U V).symm z)).toReal *
        (localBlockInfoDensity P_U W_V w ((prodPiEquiv n U V).symm z).1
          ((prodPiEquiv n U V).symm z).2 -
            ∑ i : Fin n, channelMutualInfo (P_U (w i)) (W_V (w i))) ^ 2 =
      (PMF.pi μ z).toReal * (∑ i : Fin n, g i (z i)) ^ 2 := fun z ↦ by
    dsimp only [prodPiEquiv, μ, g]
    rw [channelJointPMF_localBlockInputPMF_apply, localBlockInfoDensity_def,
      Finset.sum_sub_distrib]
    rfl
  simp_rw [hcongr]; rw [sum_pi_centered_sq_family μ hg_mean]; rfl

private lemma pos_of_prod_pos_fin {n : ℕ} {u : Fin n → ℝ} (hu : ∀ j, 0 ≤ u j)
    (hprod : 0 < ∏ j : Fin n, u j) (i : Fin n) : 0 < u i :=
  lt_of_le_of_ne (hu i) (Ne.symm fun h0 ↦ hprod.ne' (Finset.prod_eq_zero (Finset.mem_univ i) h0))

/-- Chebyshev upper bound on the atypical likelihood-ratio tail mass under
`channelJointPMF (localBlockInputPMF P_U w) (localBlockChannel W_V w)` at threshold
$\tau = n (I_{\widetilde{P}}(U; V \mid W) + \gamma / 2)$. -/
private lemma sum_atypical_localBlock_le_chebyshev [Fintype U] [Fintype V] [Fintype W] {n : ℕ}
    (hn : 0 < n) (P_U : W → PMF U) (W_V : W → DiscreteChannel U V) (w : Fin n → W)
    {γ : ℝ} (hγ : 0 < γ) :
    (∑ v : Fin n → V, ∑ u : Fin n → U,
      (localBlockInputPMF P_U w u).toReal *
        (if (localBlockChannel W_V w u v).toReal ≤
            (2 : ℝ) ^ ((n : ℝ) * (empiricalCondMutualInfo P_U W_V w + γ / 2)) *
              (localBlockTargetPMF P_U W_V w v).toReal
          then 0 else (localBlockChannel W_V w u v).toReal)) ≤
      4 * maxLocalInfoVariance P_U W_V / ((n : ℝ) * γ ^ 2) := by
  set τ : ℝ := (n : ℝ) * (empiricalCondMutualInfo P_U W_V w + γ / 2)
  set J : PMF ((Fin n → U) × (Fin n → V)) :=
    channelJointPMF (localBlockInputPMF P_U w) (localBlockChannel W_V w)
  set I_sum : ℝ := ∑ i : Fin n, channelMutualInfo (P_U (w i)) (W_V (w i))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnδ_pos : 0 < (n : ℝ) * (γ / 2) := mul_pos hn_pos (half_pos hγ)
  have hτ_eq : τ = I_sum + (n : ℝ) * (γ / 2) := by
    dsimp [τ, I_sum]; rw [mul_add, mul_empiricalCondMutualInfo hn P_U W_V w]
  have hpoint : ∀ z : (Fin n → U) × (Fin n → V),
      ((localBlockInputPMF P_U w z.1).toReal *
        (if (localBlockChannel W_V w z.1 z.2).toReal ≤
            (2 : ℝ) ^ τ * (localBlockTargetPMF P_U W_V w z.2).toReal
          then 0 else (localBlockChannel W_V w z.1 z.2).toReal)) *
        ((n : ℝ) * (γ / 2)) ^ 2 ≤
      (J z).toReal * (localBlockInfoDensity P_U W_V w z.1 z.2 - I_sum) ^ 2 :=
    fun ⟨u, v⟩ ↦ by
      dsimp only; split_ifs with hle
      · rw [mul_zero, zero_mul]; exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
      · have hJ_eq : (localBlockInputPMF P_U w u).toReal *
            (localBlockChannel W_V w u v).toReal = (J (u, v)).toReal := by
          rw [← ENNReal.toReal_mul, ← channelJointPMF_apply]
        rw [hJ_eq]
        rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := J (u, v))) with hJ0 | hJ_pos
        · simp [← hJ0]
        · have hprod : 0 < (∏ j : Fin n, (P_U (w j) (u j)).toReal) *
              (∏ j : Fin n, (W_V (w j) (u j) (v j)).toReal) := by
            simpa [J, channelJointPMF_apply, localBlockInputPMF_apply, localBlockChannel_apply,
              ENNReal.toReal_mul, ENNReal.toReal_prod] using hJ_pos
          have hp_pos := pos_of_prod_pos_fin (fun _ ↦ ENNReal.toReal_nonneg)
            (pos_of_mul_pos_left hprod (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg))
          have hw_pos := pos_of_prod_pos_fin (fun _ ↦ ENNReal.toReal_nonneg)
            (pos_of_mul_pos_right hprod (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg))
          have hq_pos : ∀ i : Fin n, 0 < (localTargetMarginal P_U W_V (w i) (v i)).toReal :=
            fun i ↦ by
              rw [localTargetMarginal_def, toReal_channelOutputPMF_apply]
              exact lt_of_lt_of_le (mul_pos (hp_pos i) (hw_pos i))
                (Finset.single_le_sum
                  (f := fun u' : U ↦ (P_U (w i) u').toReal * (W_V (w i) u' (v i)).toReal)
                  (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
                  (Finset.mem_univ (u i)))
          have hqn_pos : 0 < (localBlockTargetPMF P_U W_V w v).toReal := by
            rw [localBlockTargetPMF_apply, ENNReal.toReal_prod]
            exact Finset.prod_pos fun i _ ↦ hq_pos i
          have hratio_gt : (2 : ℝ) ^ τ <
              (localBlockChannel W_V w u v).toReal /
                (localBlockTargetPMF P_U W_V w v).toReal :=
            (lt_div_iff₀ hqn_pos).mpr (not_le.mp hle)
          have hbid_eq : localBlockInfoDensity P_U W_V w u v =
              Real.logb 2 ((localBlockChannel W_V w u v).toReal /
                (localBlockTargetPMF P_U W_V w v).toReal) := by
            rw [localBlockChannel_apply, localBlockTargetPMF_apply, ENNReal.toReal_prod,
              ENNReal.toReal_prod, ← Finset.prod_div_distrib, Real.logb,
              Real.log_prod fun i _ ↦ (div_pos (hw_pos i) (hq_pos i)).ne', Finset.sum_div,
              localBlockInfoDensity_def]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [channelInfoDensity_def, localTargetMarginal_def, Real.logb]
          have hbid_gt : τ < localBlockInfoDensity P_U W_V w u v := by
            rw [hbid_eq, Real.logb]
            have hlog := Real.log_lt_log (Real.rpow_pos_of_pos (by norm_num) τ) hratio_gt
            rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog
            exact (lt_div_iff₀ hlog2).mpr hlog
          have hdiff : (n : ℝ) * (γ / 2) ≤ localBlockInfoDensity P_U W_V w u v - I_sum := by
            linarith [hbid_gt, hτ_eq]
          exact mul_le_mul_of_nonneg_left
            (by nlinarith [mul_self_le_mul_self hnδ_pos.le hdiff]) hJ_pos.le
  have hsum_var : (∑ z : (Fin n → U) × (Fin n → V),
      (J z).toReal * (localBlockInfoDensity P_U W_V w z.1 z.2 - I_sum) ^ 2) ≤
      (n : ℝ) * maxLocalInfoVariance P_U W_V := by
    rw [sum_channelJointPMF_localBlock_mul_infoDensity_sub_sq P_U W_V w]
    calc ∑ i : Fin n, channelInfoVariance (P_U (w i)) (W_V (w i))
        ≤ ∑ _i : Fin n, maxLocalInfoVariance P_U W_V :=
          Finset.sum_le_sum fun i _ ↦ channelInfoVariance_le_maxLocalInfoVariance P_U W_V (w i)
      _ = (n : ℝ) * maxLocalInfoVariance P_U W_V := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum_pt := (Finset.sum_le_sum fun z _ ↦ hpoint z).trans hsum_var
  rw [← Finset.sum_mul, Fintype.sum_prod_type_right] at hsum_pt
  rw [le_div_iff₀ (mul_pos hn_pos (sq_pos_of_pos hγ))]; nlinarith

/-- $L^1$-deviation bound on the likelihood-ratio truncated part across $M$ i.i.d.\ codewords via
$L^2$ variance and Cauchy–Schwarz. -/
private lemma sum_typical_localBlock_l1_le [Fintype U] {n M : ℕ} [NeZero M]
    (P_U : W → PMF U) (W_V : W → DiscreteChannel U V) (w : Fin n → W) (τ : ℝ) (v : Fin n → V) :
    let W₁ : (Fin n → U) → ℝ := fun u ↦
      if (localBlockChannel W_V w u v).toReal ≤
          (2 : ℝ) ^ τ * (localBlockTargetPMF P_U W_V w v).toReal
        then (localBlockChannel W_V w u v).toReal else 0
    let q₁ : ℝ := ∑ u : Fin n → U, (localBlockInputPMF P_U w u).toReal * W₁ u
    (∑ c : Fin M → (Fin n → U),
      (localCodebookEnsemble P_U w c).toReal *
        |(M : ℝ)⁻¹ * (∑ j : Fin M, W₁ (c j)) - q₁|) ≤
      Real.sqrt ((2 : ℝ) ^ τ / (M : ℝ)) * (localBlockTargetPMF P_U W_V w v).toReal := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  set pₙ : PMF (Fin n → U) := localBlockInputPMF P_U w
  set Wₙ : DiscreteChannel (Fin n → U) (Fin n → V) := localBlockChannel W_V w
  set qₙ : PMF (Fin n → V) := localBlockTargetPMF P_U W_V w
  set C_pmf : PMF (Fin M → (Fin n → U)) := localCodebookEnsemble P_U w
  intro W₁ q₁
  let g : (Fin n → U) → ℝ := fun u ↦ W₁ u - q₁
  have hg_mean : ∑ u : Fin n → U, (pₙ u).toReal * g u = 0 := by
    dsimp [g, q₁]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, pₙ.sum_toReal_eq_one,
      one_mul, sub_self]
  have hdiff_eq : ∀ c : Fin M → (Fin n → U),
      (M : ℝ)⁻¹ * (∑ j : Fin M, W₁ (c j)) - q₁ = (M : ℝ)⁻¹ * ∑ j : Fin M, g (c j) := fun c ↦ by
    dsimp [g]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hM_pos.ne']
  have hvar_c : (∑ c : Fin M → (Fin n → U),
      (C_pmf c).toReal * ((M : ℝ)⁻¹ * (∑ j : Fin M, W₁ (c j)) - q₁) ^ 2) =
      (M : ℝ)⁻¹ * ∑ u : Fin n → U, (pₙ u).toReal * (g u) ^ 2 := by
    simp_rw [hdiff_eq, mul_pow]
    have hfactor : ∀ c : Fin M → (Fin n → U),
        (C_pmf c).toReal * ((M : ℝ)⁻¹ ^ 2 * (∑ j : Fin M, g (c j)) ^ 2) =
          (M : ℝ)⁻¹ ^ 2 * ((C_pmf c).toReal * (∑ j : Fin M, g (c j)) ^ 2) := fun _ ↦ by ring
    simp_rw [hfactor, ← Finset.mul_sum]
    rw [show C_pmf = PMF.pi (fun _ : Fin M ↦ pₙ) from localCodebookEnsemble_def P_U w,
      sum_pi_centered_sq_family (fun _ : Fin M ↦ pₙ) (g := fun _ ↦ g) (fun _ ↦ hg_mean)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [sq, mul_assoc, inv_mul_cancel_left₀ hM_pos.ne']
  have hgu_le : (∑ u : Fin n → U, (pₙ u).toReal * (g u) ^ 2) ≤
      (2 : ℝ) ^ τ * ((qₙ v).toReal) ^ 2 := by
    have h1 : (∑ u : Fin n → U, (pₙ u).toReal * (g u) ^ 2) ≤
        ∑ u : Fin n → U, (pₙ u).toReal * (W₁ u) ^ 2 := by
      have hexp : ∀ u : Fin n → U, (pₙ u).toReal * (g u) ^ 2 =
          (pₙ u).toReal * (W₁ u) ^ 2 - 2 * q₁ * ((pₙ u).toReal * W₁ u) +
            q₁ ^ 2 * (pₙ u).toReal := fun u ↦ by dsimp [g]; ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        pₙ.sum_toReal_eq_one, mul_one]
      change (∑ u : Fin n → U, (pₙ u).toReal * (W₁ u) ^ 2) - 2 * q₁ * q₁ + q₁ ^ 2 ≤ _
      nlinarith [sq_nonneg q₁]
    have h2 : (∑ u : Fin n → U, (pₙ u).toReal * (W₁ u) ^ 2) ≤
        ∑ u : Fin n → U, (2 : ℝ) ^ τ * (qₙ v).toReal * ((pₙ u).toReal * (Wₙ u v).toReal) :=
      Finset.sum_le_sum fun u _ ↦ by
        have hW1_sq : (W₁ u) ^ 2 ≤ (2 : ℝ) ^ τ * (qₙ v).toReal * (Wₙ u v).toReal := by
          dsimp [W₁]; split_ifs with hle
          · rw [sq]; exact mul_le_mul_of_nonneg_right hle ENNReal.toReal_nonneg
          · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
            exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) τ)
              ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
        have hmul := mul_le_mul_of_nonneg_left hW1_sq (ENNReal.toReal_nonneg (a := pₙ u))
        linarith
    have h3 : (∑ u : Fin n → U,
        (2 : ℝ) ^ τ * (qₙ v).toReal * ((pₙ u).toReal * (Wₙ u v).toReal)) =
        (2 : ℝ) ^ τ * ((qₙ v).toReal) ^ 2 := by
      rw [← Finset.mul_sum, ← toReal_channelOutputPMF_apply, channelOutputPMF_localBlockInputPMF]
      ring
    exact h1.trans (h2.trans_eq h3)
  have hB_nn : 0 ≤ Real.sqrt ((2 : ℝ) ^ τ / (M : ℝ)) * (qₙ v).toReal :=
    mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg
  refine sum_toReal_mul_abs_le_of_sq_le C_pmf
    (fun c ↦ (M : ℝ)⁻¹ * (∑ j : Fin M, W₁ (c j)) - q₁) hB_nn ?_
  rw [hvar_c, mul_pow, Real.sq_sqrt (div_nonneg (Real.rpow_nonneg (by norm_num) τ) hM_pos.le),
    div_eq_inv_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hgu_le (inv_nonneg.mpr hM_pos.le)

/-- **Non-asymptotic local channel synthesis (soft-covering) bound**: for any positive blocklength
`0 < n`, positive codebook size `M` (`[NeZero M]`), conditioned input family `P_U`, conditioned
memoryless channel `W_V`, conditioning sequence `w : Fin n → W`, and slack `0 < γ`,
$$\mathbb{E}_{\mathcal{C}^{(n)}}
    [d_{\mathrm{TV}}(P_{V^n \mid W^n = w^n}, \mathbf{Q}_{V^n \mid W^n = w^n})]
  \le \frac{1}{2}\sqrt{\frac{2^{n(I_{\widetilde{P}}(U; V \mid W) + \gamma / 2)}}{M}}
    + \frac{4 V_{\max}}{n \gamma^2}.$$ -/
theorem localSynthesisExpectedTV_le [Fintype U] [Fintype V] [Fintype W] {n M : ℕ} [NeZero M]
    (hn : 0 < n) (P_U : W → PMF U) (W_V : W → DiscreteChannel U V) (w : Fin n → W)
    {γ : ℝ} (hγ : 0 < γ) :
    localSynthesisExpectedTV (M := M) P_U W_V w ≤
      2⁻¹ * Real.sqrt
        ((2 : ℝ) ^ ((n : ℝ) * (empiricalCondMutualInfo P_U W_V w + γ / 2)) / (M : ℝ)) +
        4 * maxLocalInfoVariance P_U W_V / ((n : ℝ) * γ ^ 2) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  set τ : ℝ := (n : ℝ) * (empiricalCondMutualInfo P_U W_V w + γ / 2)
  set pₙ : PMF (Fin n → U) := localBlockInputPMF P_U w
  set Wₙ : DiscreteChannel (Fin n → U) (Fin n → V) := localBlockChannel W_V w
  set qₙ : PMF (Fin n → V) := localBlockTargetPMF P_U W_V w
  set C_pmf : PMF (Fin M → (Fin n → U)) := localCodebookEnsemble P_U w
  let W₁ : (Fin n → U) → (Fin n → V) → ℝ := fun u v ↦
    if (Wₙ u v).toReal ≤ (2 : ℝ) ^ τ * (qₙ v).toReal then (Wₙ u v).toReal else 0
  let W₂ : (Fin n → U) → (Fin n → V) → ℝ := fun u v ↦
    if (Wₙ u v).toReal ≤ (2 : ℝ) ^ τ * (qₙ v).toReal then 0 else (Wₙ u v).toReal
  let q₁ : (Fin n → V) → ℝ := fun v ↦ ∑ u : Fin n → U, (pₙ u).toReal * W₁ u v
  let q₂ : (Fin n → V) → ℝ := fun v ↦ ∑ u : Fin n → U, (pₙ u).toReal * W₂ u v
  have hW_split : ∀ u v, (Wₙ u v).toReal = W₁ u v + W₂ u v := fun u v ↦ by
    dsimp [W₁, W₂]; split_ifs <;> ring
  have hW₂_nn : ∀ u v, 0 ≤ W₂ u v := fun u v ↦ by
    dsimp [W₂]; split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
  have hq₂_nn : ∀ v, 0 ≤ q₂ v := fun v ↦
    Finset.sum_nonneg fun u _ ↦ mul_nonneg ENNReal.toReal_nonneg (hW₂_nn u v)
  have hq_split : ∀ v, (qₙ v).toReal = q₁ v + q₂ v := fun v ↦ by
    have hq_eq : (qₙ v).toReal = ∑ u : Fin n → U, (pₙ u).toReal * (Wₙ u v).toReal := by
      rw [← toReal_channelOutputPMF_apply, channelOutputPMF_localBlockInputPMF]
    rw [hq_eq]; simp_rw [hW_split, mul_add, Finset.sum_add_distrib, q₁, q₂]
  have hpt_abs : ∀ (c : Fin M → (Fin n → U)) (v : Fin n → V),
      |(qₙ v).toReal - (localSynthesizedOutputPMF W_V w c v).toReal| ≤
        |(M : ℝ)⁻¹ * (∑ j : Fin M, W₁ (c j) v) - q₁ v| +
          q₂ v + (M : ℝ)⁻¹ * ∑ j : Fin M, W₂ (c j) v := fun c v ↦ by
    rw [hq_split v, toReal_localSynthesizedOutputPMF_apply]
    have hsum_split : (M : ℝ)⁻¹ * (∑ j : Fin M, (Wₙ (c j) v).toReal) =
        (M : ℝ)⁻¹ * (∑ j : Fin M, W₁ (c j) v) + (M : ℝ)⁻¹ * (∑ j : Fin M, W₂ (c j) v) := by
      simp_rw [hW_split, Finset.sum_add_distrib, mul_add]
    rw [hsum_split]
    have hW2_sum_nn : 0 ≤ (M : ℝ)⁻¹ * ∑ j : Fin M, W₂ (c j) v :=
      mul_nonneg (inv_nonneg.mpr hM_pos.le) (Finset.sum_nonneg fun j _ ↦ hW₂_nn (c j) v)
    have hsub : (q₁ v + q₂ v) -
        ((M : ℝ)⁻¹ * (∑ j : Fin M, W₁ (c j) v) + (M : ℝ)⁻¹ * (∑ j : Fin M, W₂ (c j) v)) =
        -((M : ℝ)⁻¹ * (∑ j : Fin M, W₁ (c j) v) - q₁ v) +
          (q₂ v - (M : ℝ)⁻¹ * (∑ j : Fin M, W₂ (c j) v)) := by ring
    rw [hsub]; refine (abs_add_le _ _).trans ?_; rw [abs_neg]
    have habs2 : |q₂ v - (M : ℝ)⁻¹ * (∑ j : Fin M, W₂ (c j) v)| ≤
        q₂ v + (M : ℝ)⁻¹ * (∑ j : Fin M, W₂ (c j) v) := by
      refine (abs_sub _ _).trans_eq ?_; rw [abs_of_nonneg (hq₂_nn v), abs_of_nonneg hW2_sum_nn]
    linarith
  have hW2_exp : ∀ v : Fin n → V,
      (∑ c : Fin M → (Fin n → U),
        (C_pmf c).toReal * (q₂ v + (M : ℝ)⁻¹ * ∑ j : Fin M, W₂ (c j) v)) = 2 * q₂ v := fun v ↦ by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, C_pmf.sum_toReal_eq_one, one_mul,
      ← mul_assoc]
    have hinner : (∑ c : Fin M → (Fin n → U),
        (C_pmf c).toReal * (M : ℝ)⁻¹ * ∑ j : Fin M, W₂ (c j) v) = q₂ v := by
      have h1 : ∀ c : Fin M → (Fin n → U),
          (C_pmf c).toReal * (M : ℝ)⁻¹ * ∑ j : Fin M, W₂ (c j) v =
            (M : ℝ)⁻¹ * ∑ j : Fin M, (C_pmf c).toReal * W₂ (c j) v := fun c ↦ by
        rw [mul_comm (C_pmf c).toReal (M : ℝ)⁻¹, mul_assoc, Finset.mul_sum]
      simp_rw [h1]; rw [← Finset.mul_sum, Finset.sum_comm]
      have hj : ∀ j : Fin M,
          (∑ c : Fin M → (Fin n → U), (C_pmf c).toReal * W₂ (c j) v) = q₂ v := fun j ↦ by
        rw [show C_pmf = PMF.pi (fun _ : Fin M ↦ pₙ) from localCodebookEnsemble_def P_U w]
        exact sum_pi_eval_mul_family (fun _ : Fin M ↦ pₙ) (fun u ↦ W₂ u v) j
      simp_rw [hj]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        inv_mul_cancel_left₀ hM_pos.ne']
    rw [hinner]; ring
  have hsum_c_v : (∑ c : Fin M → (Fin n → U),
      (C_pmf c).toReal * pmfL1Dist qₙ (localSynthesizedOutputPMF W_V w c)) ≤
      Real.sqrt ((2 : ℝ) ^ τ / (M : ℝ)) + 2 * ∑ v : Fin n → V, q₂ v := by
    have hsplit_c : ∀ v : Fin n → V,
        (∑ c : Fin M → (Fin n → U),
          (C_pmf c).toReal * (|(M : ℝ)⁻¹ * (∑ j : Fin M, W₁ (c j) v) - q₁ v| +
            (q₂ v + (M : ℝ)⁻¹ * ∑ j : Fin M, W₂ (c j) v))) =
        (∑ c : Fin M → (Fin n → U),
          (C_pmf c).toReal * |(M : ℝ)⁻¹ * (∑ j : Fin M, W₁ (c j) v) - q₁ v|) + 2 * q₂ v :=
      fun v ↦ by
        rw [← hW2_exp v, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun c _ ↦ mul_add _ _ _
    calc ∑ c : Fin M → (Fin n → U),
          (C_pmf c).toReal * pmfL1Dist qₙ (localSynthesizedOutputPMF W_V w c)
        = ∑ v : Fin n → V, ∑ c : Fin M → (Fin n → U),
          (C_pmf c).toReal * |(qₙ v).toReal - (localSynthesizedOutputPMF W_V w c v).toReal| := by
          simp_rw [pmfL1Dist_def, Finset.mul_sum]; rw [Finset.sum_comm]
      _ ≤ ∑ v : Fin n → V, ∑ c : Fin M → (Fin n → U),
          (C_pmf c).toReal * (|(M : ℝ)⁻¹ * (∑ j : Fin M, W₁ (c j) v) - q₁ v| +
            (q₂ v + (M : ℝ)⁻¹ * ∑ j : Fin M, W₂ (c j) v)) :=
          Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun c _ ↦
            mul_le_mul_of_nonneg_left (by linarith [hpt_abs c v]) ENNReal.toReal_nonneg
      _ = (∑ v : Fin n → V, ∑ c : Fin M → (Fin n → U),
            (C_pmf c).toReal * |(M : ℝ)⁻¹ * (∑ j : Fin M, W₁ (c j) v) - q₁ v|) +
          2 * ∑ v : Fin n → V, q₂ v := by
          simp_rw [hsplit_c, Finset.sum_add_distrib]; rw [← Finset.mul_sum]
      _ ≤ (∑ v : Fin n → V, Real.sqrt ((2 : ℝ) ^ τ / (M : ℝ)) * (qₙ v).toReal) +
          2 * ∑ v : Fin n → V, q₂ v :=
          add_le_add (Finset.sum_le_sum fun v _ ↦
            sum_typical_localBlock_l1_le P_U W_V w τ v) le_rfl
      _ = Real.sqrt ((2 : ℝ) ^ τ / (M : ℝ)) + 2 * ∑ v : Fin n → V, q₂ v := by
          rw [← Finset.mul_sum, qₙ.sum_toReal_eq_one, mul_one]
  have htv_eq : localSynthesisExpectedTV (M := M) P_U W_V w =
      2⁻¹ * ∑ c : Fin M → (Fin n → U),
        (C_pmf c).toReal * pmfL1Dist qₙ (localSynthesizedOutputPMF W_V w c) := by
    rw [localSynthesisExpectedTV_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ ↦ by rw [pmfTVDist_eq_half_pmfL1Dist]; ring
  have hcheb : (∑ v : Fin n → V, q₂ v) ≤ 4 * maxLocalInfoVariance P_U W_V / ((n : ℝ) * γ ^ 2) :=
    sum_atypical_localBlock_le_chebyshev hn P_U W_V w hγ
  rw [htv_eq]; linarith

/-- **Rate-excess non-asymptotic local channel synthesis bound**: if
$I_{\widetilde{P}}(U; V \mid W) + \gamma \le R$ with $0 < \gamma$ and $2^{n R} / 2 \le M$, then
$$\mathbb{E}_{\mathcal{C}^{(n)}}
    [d_{\mathrm{TV}}(P_{V^n \mid W^n = w^n}, \mathbf{Q}_{V^n \mid W^n = w^n})]
  \le \frac{1}{2}\sqrt{2 \cdot 2^{-n \gamma / 2}} + \frac{4 V_{\max}}{n \gamma^2}.$$ -/
theorem localSynthesisExpectedTV_le_of_rate [Fintype U] [Fintype V] [Fintype W] {n M : ℕ}
    [NeZero M] (hn : 0 < n) (P_U : W → PMF U) (W_V : W → DiscreteChannel U V) (w : Fin n → W)
    {R γ : ℝ} (hγ : 0 < γ) (hR : empiricalCondMutualInfo P_U W_V w + γ ≤ R)
    (hM : (2 : ℝ) ^ ((n : ℝ) * R) / 2 ≤ (M : ℝ)) :
    localSynthesisExpectedTV (M := M) P_U W_V w ≤
      2⁻¹ * Real.sqrt (2 * (2 : ℝ) ^ (-(n : ℝ) * (γ / 2))) +
        4 * maxLocalInfoVariance P_U W_V / ((n : ℝ) * γ ^ 2) := by
  refine (localSynthesisExpectedTV_le hn P_U W_V w hγ).trans ?_
  refine add_le_add
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num : (0 : ℝ) ≤ 2⁻¹)) le_rfl
  have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hexp_le : (n : ℝ) * (empiricalCondMutualInfo P_U W_V w + γ / 2) ≤
      (n : ℝ) * R + (-(n : ℝ) * (γ / 2)) :=
    calc (n : ℝ) * (empiricalCondMutualInfo P_U W_V w + γ / 2)
        ≤ (n : ℝ) * (R - γ / 2) := mul_le_mul_of_nonneg_left (by linarith) hn_nn
      _ = (n : ℝ) * R + (-(n : ℝ) * (γ / 2)) := by ring
  have hpow_le : (2 : ℝ) ^ ((n : ℝ) * (empiricalCondMutualInfo P_U W_V w + γ / 2)) ≤
      (2 : ℝ) ^ ((n : ℝ) * R) * (2 : ℝ) ^ (-(n : ℝ) * (γ / 2)) :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le).trans_eq
      (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _)
  have hpowR_pos : 0 < (2 : ℝ) ^ ((n : ℝ) * R) := Real.rpow_pos_of_pos (by norm_num) _
  have hM_pos : 0 < (2 : ℝ) ^ ((n : ℝ) * R) / 2 := half_pos hpowR_pos
  have hpow_neg_nn : 0 ≤ (2 : ℝ) ^ (-(n : ℝ) * (γ / 2)) :=
    Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _
  calc (2 : ℝ) ^ ((n : ℝ) * (empiricalCondMutualInfo P_U W_V w + γ / 2)) / (M : ℝ)
      ≤ ((2 : ℝ) ^ ((n : ℝ) * R) * (2 : ℝ) ^ (-(n : ℝ) * (γ / 2))) /
          ((2 : ℝ) ^ ((n : ℝ) * R) / 2) :=
        div_le_div₀ (mul_nonneg hpowR_pos.le hpow_neg_nn) hpow_le hM_pos hM
    _ = 2 * (2 : ℝ) ^ (-(n : ℝ) * (γ / 2)) := by field_simp [hpowR_pos.ne']

end NonAsymptoticSynthesis

/-! ### Asymptotic local channel synthesis (Lemma 2) and i.i.d.\ side-information corollary -/

section AsymptoticSynthesis
variable {U V W : Type*} [Fintype U] [Fintype V]

private lemma tendsto_synthesis_upper_bound_zero [Fintype W] (P_U : W → PMF U)
    (W_V : W → DiscreteChannel U V) {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto
      (fun n : ℕ ↦
        2⁻¹ * Real.sqrt (2 * (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ) * (δ / 2))) +
          4 * maxLocalInfoVariance P_U W_V / (((n + 1 : ℕ) : ℝ) * δ ^ 2))
      Filter.atTop (nhds 0) := by
  have hpow_lt1 : (2 : ℝ) ^ (-(δ / 2)) < 1 := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
      (neg_lt_zero.mpr (half_pos hδ))
  have ht_exp : Filter.Tendsto
      (fun n : ℕ ↦ (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ) * (δ / 2))) Filter.atTop (nhds 0) := by
    have hrew : (fun n : ℕ ↦ (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ) * (δ / 2))) =
        fun n : ℕ ↦ ((2 : ℝ) ^ (-(δ / 2))) ^ (n + 1) := by
      ext n
      rw [show -((n + 1 : ℕ) : ℝ) * (δ / 2) = (-(δ / 2)) * ((n + 1 : ℕ) : ℝ) by ring,
        Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
    rw [hrew]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) hpow_lt1).comp
      (tendsto_add_atTop_nat 1)
  have ht1 : Filter.Tendsto
      (fun n : ℕ ↦ 2⁻¹ * Real.sqrt (2 * (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ) * (δ / 2))))
      Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto
        (fun n : ℕ ↦ 2 * (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ) * (δ / 2))) Filter.atTop (nhds 0) := by
      have hm := (tendsto_const_nhds (x := (2 : ℝ))).mul ht_exp; rwa [mul_zero] at hm
    have hsqrt : Filter.Tendsto
        (fun n : ℕ ↦ Real.sqrt (2 * (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ) * (δ / 2))))
        Filter.atTop (nhds 0) := by
      have hc := (Real.continuous_sqrt.tendsto 0).comp h0; rwa [Real.sqrt_zero] at hc
    have hm := (tendsto_const_nhds (x := (2⁻¹ : ℝ))).mul hsqrt; rwa [mul_zero] at hm
  have ht2 : Filter.Tendsto
      (fun n : ℕ ↦ 4 * maxLocalInfoVariance P_U W_V / (((n + 1 : ℕ) : ℝ) * δ ^ 2))
      Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    have h0 := (tendsto_const_nhds (x := 4 * maxLocalInfoVariance P_U W_V / δ ^ 2)).mul hinv
    rw [mul_zero] at h0
    exact h0.congr fun n ↦ by rw [div_mul_div_comm, mul_one, mul_comm (δ ^ 2)]
  have hadd := ht1.add ht2; rwa [add_zero] at hadd

/-- **Local Channel Synthesis Lemma (Section III, Lemma 2; Cuff 2013, Corollary VII.6)**:
for any sequence of conditioning words `w : ∀ n : ℕ, Fin (n + 1) → W` on a finite conditioning
alphabet `W`, rate `R`, slack `0 < γ`, and codebook sizes `M : ℕ → ℕ` (`hM : ∀ n, NeZero (M n)`)
eventually satisfying $2^{(n+1) R} / 2 \le M_n$ and
$I_{\widetilde{P}_{w^{(n+1)}}}(U; V \mid W) + \gamma \le R$,
$$\lim_{n \to \infty}
  \mathbb{E}_{\mathcal{C}^{(n+1)}}[d_{\mathrm{TV}}(P_{V^{n+1} \mid W^{n+1} = w^{(n+1)}},
    \mathbf{Q}_{V^{n+1} \mid W^{n+1} = w^{(n+1)}})] = 0.$$ -/
theorem tendsto_localSynthesisExpectedTV_zero [Finite W] (P_U : W → PMF U)
    (W_V : W → DiscreteChannel U V) (w : ∀ n : ℕ, Fin (n + 1) → W) {R γ : ℝ} (hγ : 0 < γ)
    (M : ℕ → ℕ) (hM : ∀ n, NeZero (M n))
    (hM_ge : ∀ᶠ n in Filter.atTop, (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * R) / 2 ≤ (M n : ℝ))
    (hR : ∀ᶠ n in Filter.atTop, empiricalCondMutualInfo P_U W_V (w n) + γ ≤ R) :
    Filter.Tendsto
      (fun n ↦ @localSynthesisExpectedTV U V W _ _ (n + 1) (M n) (hM n) P_U W_V (w n))
      Filter.atTop (nhds 0) := by
  let _ : Fintype W := Fintype.ofFinite W
  refine squeeze_zero' ?_ ?_ (tendsto_synthesis_upper_bound_zero P_U W_V hγ)
  · exact Eventually.of_forall fun n ↦
      @localSynthesisExpectedTV_nonneg U V W _ _ (n + 1) (M n) (hM n) P_U W_V (w n)
  · filter_upwards [hM_ge, hR] with n hMn hRn
    let _ : NeZero (M n) := hM n
    exact localSynthesisExpectedTV_le_of_rate (Nat.succ_pos n) P_U W_V (w n) hγ hRn hMn

/-- **Local Channel Synthesis Lemma (Lemma 2, literal `[2^{nR}]` size)**:
specializes `tendsto_localSynthesisExpectedTV_zero` to codebook size
$M_n = \lfloor 2^{(n+1) R} \rfloor$ without an external codebook-size sequence. -/
theorem tendsto_localSynthesisExpectedTV_floor_zero [Finite W] (P_U : W → PMF U)
    (W_V : W → DiscreteChannel U V) (w : ∀ n : ℕ, Fin (n + 1) → W) {R γ : ℝ} (hγ : 0 < γ)
    (hR : ∀ᶠ n in Filter.atTop, empiricalCondMutualInfo P_U W_V (w n) + γ ≤ R) :
    have hR_pos : 0 < R := by
      obtain ⟨n₀, hn₀⟩ := hR.exists
      linarith [empiricalCondMutualInfo_nonneg P_U W_V (w n₀)]
    have hM : ∀ n : ℕ, NeZero (Nat.floor ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * R))) := fun n ↦
      ⟨Nat.ne_of_gt (Nat.floor_pos.mpr (Real.one_le_rpow (by norm_num) (by positivity)))⟩
    Filter.Tendsto
      (fun n ↦ @localSynthesisExpectedTV U V W _ _ (n + 1)
        (Nat.floor ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * R))) (hM n) P_U W_V (w n))
      Filter.atTop (nhds 0) := by
  intro hR_pos hM
  refine tendsto_localSynthesisExpectedTV_zero P_U W_V w hγ
    (fun n ↦ Nat.floor ((2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * R))) hM ?_ hR
  refine Eventually.of_forall fun n ↦ ?_
  set x : ℝ := (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * R)
  have hx1 : 1 ≤ x := Real.one_le_rpow (by norm_num) (by positivity)
  by_cases hx2 : x < 2
  · have hfl : (1 : ℝ) ≤ (Nat.floor x : ℝ) := by exact_mod_cast Nat.floor_pos.mpr hx1
    linarith
  · push Not at hx2
    have hsub : x - 1 < (Nat.floor x : ℝ) := Nat.sub_one_lt_floor x
    linarith

variable [Fintype W]

/-- **Non-asymptotic i.i.d.\ side-information averaged local channel synthesis bound**: if
$I(U; V \mid W) + \gamma \le R$ with $0 < \gamma$ and $2^{n R} / 2 \le M$, then averaging
`localSynthesisExpectedTV P_U W_V w` over $w \sim P_W^{\otimes n}$ satisfies
$$\mathbb{E}_{W^n \sim P_W^{\otimes n}}\!
    \left[\mathbb{E}_{\mathcal{C}^{(n)}}
      [d_{\mathrm{TV}}(P_{V^n \mid W^n}, \mathbf{Q}_{V^n \mid W^n})]\right]
  \le \frac{1}{2}\sqrt{2 \cdot 2^{-n \gamma / 4}}
    + \frac{16 V_{\max} + 4 \mathrm{Var}_{P_W}(I(U; V \mid W = \cdot))}{n \gamma^2}.$$ -/
theorem expect_localSynthesisExpectedTV_le_of_rate {n M : ℕ} [NeZero M] (hn : 0 < n)
    (P_W : PMF W) (P_U : W → PMF U) (W_V : W → DiscreteChannel U V) {R γ : ℝ} (hγ : 0 < γ)
    (hR : avgCondMutualInfo P_W P_U W_V + γ ≤ R)
    (hM : (2 : ℝ) ^ ((n : ℝ) * R) / 2 ≤ (M : ℝ)) :
    (∑ w : Fin n → W,
      (PMF.pi (fun _ : Fin n ↦ P_W) w).toReal * localSynthesisExpectedTV (M := M) P_U W_V w) ≤
      2⁻¹ * Real.sqrt (2 * (2 : ℝ) ^ (-(n : ℝ) * ((γ / 2) / 2))) +
        4 * maxLocalInfoVariance P_U W_V / ((n : ℝ) * (γ / 2) ^ 2) +
        4 * condMutualInfoVariance P_W P_U W_V / ((n : ℝ) * γ ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hγ2 : 0 < γ / 2 := half_pos hγ
  have hnγ2_pos : 0 < (n : ℝ) * (γ / 2) := mul_pos hn_pos hγ2
  set B₁ : ℝ := 2⁻¹ * Real.sqrt (2 * (2 : ℝ) ^ (-(n : ℝ) * ((γ / 2) / 2))) +
    4 * maxLocalInfoVariance P_U W_V / ((n : ℝ) * (γ / 2) ^ 2)
  have hB₁_nn : 0 ≤ B₁ := add_nonneg
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    (div_nonneg (mul_nonneg (by norm_num) (maxLocalInfoVariance_nonneg P_U W_V))
      (mul_nonneg hn_pos.le (sq_nonneg _)))
  let g : W → ℝ := fun w₀ ↦ channelMutualInfo (P_U w₀) (W_V w₀) - avgCondMutualInfo P_W P_U W_V
  have hg_mean : ∑ w₀ : W, (P_W w₀).toReal * g w₀ = 0 := by
    dsimp [g]; simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← avgCondMutualInfo_def, P_W.sum_toReal_eq_one, one_mul, sub_self]
  have hpt : ∀ w : Fin n → W,
      localSynthesisExpectedTV (M := M) P_U W_V w ≤
        B₁ + (∑ i : Fin n, g (w i)) ^ 2 / ((n : ℝ) * (γ / 2)) ^ 2 := fun w ↦ by
    by_cases htyp : empiricalCondMutualInfo P_U W_V w + γ / 2 ≤ R
    · have h1 : localSynthesisExpectedTV (M := M) P_U W_V w ≤ B₁ :=
        localSynthesisExpectedTV_le_of_rate hn P_U W_V w hγ2 htyp hM
      have h2 : 0 ≤ (∑ i : Fin n, g (w i)) ^ 2 / ((n : ℝ) * (γ / 2)) ^ 2 :=
        div_nonneg (sq_nonneg _) (sq_nonneg _)
      linarith
    · have hdiff : (n : ℝ) * (γ / 2) ≤ ∑ i : Fin n, g (w i) := by
        have hgt : R < empiricalCondMutualInfo P_U W_V w + γ / 2 := not_le.mp htyp
        have hI : γ / 2 < empiricalCondMutualInfo P_U W_V w - avgCondMutualInfo P_W P_U W_V := by
          linarith
        have hmul := mul_lt_mul_of_pos_left hI hn_pos
        rw [mul_sub, mul_empiricalCondMutualInfo hn P_U W_V w] at hmul
        have hsum_g : (∑ i : Fin n, g (w i)) =
            (∑ i : Fin n, channelMutualInfo (P_U (w i)) (W_V (w i))) -
              (n : ℝ) * avgCondMutualInfo P_W P_U W_V := by
          dsimp [g]
          simp [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
        linarith
      have h1 : 1 ≤ (∑ i : Fin n, g (w i)) ^ 2 / ((n : ℝ) * (γ / 2)) ^ 2 :=
        (le_div_iff₀ (sq_pos_of_pos hnγ2_pos)).mpr
          (by nlinarith [mul_self_le_mul_self hnγ2_pos.le hdiff])
      have htv1 := localSynthesisExpectedTV_le_one (M := M) P_U W_V w
      linarith
  have hvar_w : (∑ w : Fin n → W,
      (PMF.pi (fun _ : Fin n ↦ P_W) w).toReal * (∑ i : Fin n, g (w i)) ^ 2) =
      (n : ℝ) * condMutualInfoVariance P_W P_U W_V := by
    rw [sum_pi_centered_sq_family (fun _ : Fin n ↦ P_W) (g := fun _ ↦ g) (fun _ ↦ hg_mean)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      condMutualInfoVariance_def, g]
  calc ∑ w : Fin n → W,
        (PMF.pi (fun _ : Fin n ↦ P_W) w).toReal * localSynthesisExpectedTV (M := M) P_U W_V w
      ≤ ∑ w : Fin n → W,
          (PMF.pi (fun _ : Fin n ↦ P_W) w).toReal *
            (B₁ + (∑ i : Fin n, g (w i)) ^ 2 / ((n : ℝ) * (γ / 2)) ^ 2) :=
        Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (hpt w) ENNReal.toReal_nonneg
    _ = B₁ + ((n : ℝ) * condMutualInfoVariance P_W P_U W_V) / ((n : ℝ) * (γ / 2)) ^ 2 := by
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
          (PMF.pi (fun _ : Fin n ↦ P_W)).sum_toReal_eq_one, one_mul, mul_div_assoc',
          ← Finset.sum_div, hvar_w]
    _ = B₁ + 4 * condMutualInfoVariance P_W P_U W_V / ((n : ℝ) * γ ^ 2) := by
        congr 1; field_simp [hn_pos.ne', hγ.ne']; ring

/-- **I.i.d.\ side-information averaged local channel synthesis theorem**: if the side information
$W^{n+1} \sim P_W^{\otimes (n+1)}$ is drawn i.i.d.\ from `P_W : PMF W`,
$I(U; V \mid W) + \gamma \le R$ with $0 < \gamma$, and the codebook sizes `M : ℕ → ℕ`
(`hM : ∀ n, NeZero (M n)`) eventually satisfy $2^{(n+1) R} / 2 \le M_n$, then
$$\lim_{n \to \infty}
  \mathbb{E}_{W^{n+1} \sim P_W^{\otimes (n+1)}}\!
    \left[\mathbb{E}_{\mathcal{C}^{(n+1)}}[d_{\mathrm{TV}}(P_{V^{n+1} \mid W^{n+1}},
      \mathbf{Q}_{V^{n+1} \mid W^{n+1}})]\right] = 0.$$ -/
theorem tendsto_expect_localSynthesisExpectedTV_zero (P_W : PMF W) (P_U : W → PMF U)
    (W_V : W → DiscreteChannel U V) {R γ : ℝ} (hγ : 0 < γ)
    (hR : avgCondMutualInfo P_W P_U W_V + γ ≤ R) (M : ℕ → ℕ) (hM : ∀ n, NeZero (M n))
    (hM_ge : ∀ᶠ n in Filter.atTop, (2 : ℝ) ^ (((n + 1 : ℕ) : ℝ) * R) / 2 ≤ (M n : ℝ)) :
    Filter.Tendsto
      (fun n : ℕ ↦ ∑ w : Fin (n + 1) → W,
        (PMF.pi (fun _ : Fin (n + 1) ↦ P_W) w).toReal *
          @localSynthesisExpectedTV U V W _ _ (n + 1) (M n) (hM n) P_U W_V w)
      Filter.atTop (nhds 0) := by
  have ht1 := tendsto_synthesis_upper_bound_zero P_U W_V (half_pos hγ)
  have ht2 : Filter.Tendsto
      (fun n : ℕ ↦ 4 * condMutualInfoVariance P_W P_U W_V / (((n + 1 : ℕ) : ℝ) * γ ^ 2))
      Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
    have h0 := (tendsto_const_nhds (x := 4 * condMutualInfoVariance P_W P_U W_V / γ ^ 2)).mul hinv
    rw [mul_zero] at h0
    exact h0.congr fun n ↦ by rw [div_mul_div_comm, mul_one, mul_comm (γ ^ 2)]
  have hrhs : Filter.Tendsto
      (fun n : ℕ ↦
        (2⁻¹ * Real.sqrt (2 * (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ) * ((γ / 2) / 2))) +
          4 * maxLocalInfoVariance P_U W_V / (((n + 1 : ℕ) : ℝ) * (γ / 2) ^ 2)) +
        4 * condMutualInfoVariance P_W P_U W_V / (((n + 1 : ℕ) : ℝ) * γ ^ 2))
      Filter.atTop (nhds 0) := by
    have hadd := ht1.add ht2; rwa [add_zero] at hadd
  refine squeeze_zero' ?_ ?_ hrhs
  · exact Eventually.of_forall fun n ↦ Finset.sum_nonneg fun w _ ↦
      mul_nonneg ENNReal.toReal_nonneg
        (@localSynthesisExpectedTV_nonneg U V W _ _ (n + 1) (M n) (hM n) P_U W_V w)
  · filter_upwards [hM_ge] with n hMn
    let _ : NeZero (M n) := hM n
    exact expect_localSynthesisExpectedTV_le_of_rate (Nat.succ_pos n) P_W P_U W_V hγ hR hMn

end AsymptoticSynthesis

end Papers.arxiv_2305_09318
end
