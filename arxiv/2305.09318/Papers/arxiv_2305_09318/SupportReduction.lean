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

public import Papers.arxiv_2305_09318.EmpiricalConcentrate

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Carathéodory Support Reduction and Simplex Compactness for Auxiliary Channels

Provides a Carathéodory cardinality bound for auxiliary variables in the conditional
rate-distortion-perception strong-perception converse (`exists_auxChannels_card_le`) and a
compactness subsequence extraction theorem on the fixed-cardinality channel-pair simplex
(`exists_limit_auxChannels_of_seq`). Together with the quantitative product-TV dichotomy
`pmfTVDist_le_of_pmfTVDist_pi_le`, these allow Theorem 2.2 and Theorem 2.4 of `arXiv:2305.09318v1`
to hold when $(Y^n, Z^n)$ are jointly i.i.d. with an
arbitrary $n$-dependent single-letter law $P_{Y_1, Z_1}^{(n)}$.

## Main declarations

- `Papers.arxiv_2305_09318.exists_auxChannels_card_le`:
  reduces any finite auxiliary alphabet `U` to `Fin (2 * |X| * |Z| + 4)` while preserving
  $I(X; U \mid Z)$, $I(Y; U \mid Z)$, $\mathbb{E}[D(X, Y)]$, and $P_Y$.
- `Papers.arxiv_2305_09318.exists_limit_auxChannels_of_seq`:
  extracts a limiting auxiliary channel pair `(W_U', W_Y')` on `Fin (k + 1)` preserving rate and
  distortion upper bounds and enforcing $P_{Y'} = P_X$ when $d_{\mathrm{TV}}(P_X, P_{Y_m}) \to 0$.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal Topology
open Filter InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2305_09318

section SupportReduction
variable {X Z U : Type*}

private lemma negMulLog_sum_scale {ι : Type*} [Fintype ι] (a : ℝ) (p : ι → ℝ)
    (hp : ∑ i : ι, p i = 1) :
    (∑ i : ι, Real.negMulLog (a * p i)) = Real.negMulLog a + a * ∑ i : ι, Real.negMulLog (p i) := by
  simp_rw [Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hp,
    one_mul]

private lemma pmfEntropyBase_two_eq_sum_negMulLog {α : Type*} [Fintype α] (P : PMF α) :
    pmfEntropyBase 2 P = (∑ a : α, Real.negMulLog (P a).toReal) / Real.log 2 := by
  rw [pmfEntropyBase_def]
  norm_num

private lemma toReal_channelJointPMF_apply {α β : Type*} (P : PMF α) (W : α → PMF β)
    (a : α) (b : β) :
    (channelJointPMF P W (a, b)).toReal = (P a).toReal * (W a b).toReal := by
  rw [channelJointPMF_apply, ENNReal.toReal_mul]

private lemma toReal_map_uz_apply [Fintype X] [Finite Z] [Finite U]
    (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U) (u : U) (z : Z) :
    (((channelJointPMF P_XZ W_U).map fun xzu ↦ (xzu.2, xzu.1.2)) (u, z)).toReal =
      ∑ x : X, (P_XZ (x, z)).toReal * (W_U (x, z) u).toReal := by
  classical
  let _ : Fintype Z := Fintype.ofFinite Z
  let _ : Fintype U := Fintype.ofFinite U
  have hmap : ((channelJointPMF P_XZ W_U).map fun xzu ↦ (xzu.2, xzu.1.2)) (u, z) =
      ∑ x : X, P_XZ (x, z) * W_U (x, z) u := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single z]
    · rw [Finset.sum_eq_single u]
      · simp [channelJointPMF_apply]
      · intro u' _ hu'; simp [Ne.symm hu']
      · intro hu; exact False.elim (hu (Finset.mem_univ u))
    · intro z' _ hz'
      exact Finset.sum_eq_zero fun u' _ ↦ by simp [Ne.symm hz']
    · intro hz; exact False.elim (hz (Finset.mem_univ z))
  rw [hmap, ENNReal.toReal_sum fun x _ ↦
    ENNReal.mul_ne_top (P_XZ.apply_ne_top _) ((W_U _).apply_ne_top _)]
  exact Finset.sum_congr rfl fun x _ ↦ ENNReal.toReal_mul

private lemma toReal_auxInducedChannel_apply [Fintype U]
    (W_U : X × Z → PMF U) (W_Y : U × Z → PMF X) (xz : X × Z) (y : X) :
    (auxInducedChannel W_U W_Y xz y).toReal =
      ∑ u : U, (W_U xz u).toReal * (W_Y (u, xz.2) y).toReal := by
  rw [auxInducedChannel_def, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun u _ ↦
      ENNReal.mul_ne_top ((W_U xz).apply_ne_top u) ((W_Y (u, xz.2)).apply_ne_top y)]
  exact Finset.sum_congr rfl fun u _ ↦ ENNReal.toReal_mul

private lemma toReal_map_yz_of_aux [Fintype X] [Finite Z] [Fintype U]
    (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U) (W_Y : U × Z → PMF X) (y : X) (z : Z) :
    (((channelJointPMF ((channelJointPMF P_XZ W_U).map fun xzu ↦ (xzu.2, xzu.1.2)) W_Y).map
        fun uzy ↦ (uzy.2, uzy.1.2)) (y, z)).toReal =
      ∑ u : U,
        (∑ x : X, (P_XZ (x, z)).toReal * (W_U (x, z) u).toReal) * (W_Y (u, z) y).toReal := by
  classical
  let _ : Fintype Z := Fintype.ofFinite Z
  set P_UZ := (channelJointPMF P_XZ W_U).map fun xzu ↦ (xzu.2, xzu.1.2)
  have hmap : ((channelJointPMF P_UZ W_Y).map fun uzy ↦ (uzy.2, uzy.1.2)) (y, z) =
      ∑ u : U, P_UZ (u, z) * W_Y (u, z) y := by
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.sum_eq_single z]
    · rw [Finset.sum_eq_single y]
      · simp [channelJointPMF_apply]
      · intro y' _ hy'; simp [Ne.symm hy']
      · intro hy; exact False.elim (hy (Finset.mem_univ y))
    · intro z' _ hz'
      exact Finset.sum_eq_zero fun y' _ ↦ by simp [Ne.symm hz']
    · intro hz; exact False.elim (hz (Finset.mem_univ z))
  rw [hmap, ENNReal.toReal_sum fun u _ ↦
    ENNReal.mul_ne_top (P_UZ.apply_ne_top _) ((W_Y _).apply_ne_top _)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [ENNReal.toReal_mul, toReal_map_uz_apply]

private lemma toReal_singleLetterOutputPMF_aux [Finite X] [Fintype Z] {V : Type*} [Finite V]
    (P_XZ : PMF (X × Z)) (WU : X × Z → PMF V) (WY : V × Z → PMF X) (y : X) :
    (singleLetterOutputPMF P_XZ (auxInducedChannel WU WY) y).toReal =
      ∑ z : Z, (((channelJointPMF ((channelJointPMF P_XZ WU).map fun xzu ↦ (xzu.2, xzu.1.2))
        WY).map fun uzy ↦ (uzy.2, uzy.1.2)) (y, z)).toReal := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype V := Fintype.ofFinite V
  rw [singleLetterOutputPMF_def, toReal_channelOutputPMF_apply, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [toReal_map_yz_of_aux]
  simp_rw [toReal_auxInducedChannel_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring

private lemma map_snd_uz_eq_map_snd (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U) :
    ((channelJointPMF P_XZ W_U).map fun xzu ↦ (xzu.2, xzu.1.2)).map Prod.snd =
      P_XZ.map Prod.snd := by
  rw [PMF.map_comp]
  have hcomp : (Prod.snd ∘ fun xzu : (X × Z) × U ↦ (xzu.2, xzu.1.2)) =
      Prod.snd ∘ Prod.fst := rfl
  rw [hcomp, ← PMF.map_comp, map_fst_channelJointPMF]

private lemma entropy_cond_decomp [Fintype X] [Fintype Z] [Fintype U]
    (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U) :
    let pU : U → ℝ := fun u ↦ ∑ xz : X × Z, (P_XZ xz).toReal * (W_U xz u).toReal
    let S : Finset U := Finset.univ.filter fun u ↦ 0 < pU u
    let pXZ_u : U → X × Z → ℝ := fun u xz ↦ (P_XZ xz).toReal * (W_U xz u).toReal / pU u
    let pZ_u : U → Z → ℝ := fun u z ↦ ∑ x : X, pXZ_u u (x, z)
    pmfEntropyBase 2 (channelJointPMF P_XZ W_U) -
      pmfEntropyBase 2 ((channelJointPMF P_XZ W_U).map fun xzu ↦ (xzu.2, xzu.1.2)) =
    (∑ u ∈ S, pU u *
      ((∑ xz : X × Z, Real.negMulLog (pXZ_u u xz)) - ∑ z : Z, Real.negMulLog (pZ_u u z))) /
      Real.log 2 := by
  intro pU S pXZ_u pZ_u
  rw [pmfEntropyBase_two_eq_sum_negMulLog, pmfEntropyBase_two_eq_sum_negMulLog, ← sub_div]
  congr 1
  have hpU_nn : ∀ u, 0 ≤ pU u := fun u ↦
    Finset.sum_nonneg fun xz _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hzero_xz : ∀ u, pU u = 0 → ∀ xz, (P_XZ xz).toReal * (W_U xz u).toReal = 0 := fun u hu xz ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun xz' _ ↦
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).mp hu xz (Finset.mem_univ xz)
  have h1 : (∑ xzu : (X × Z) × U, Real.negMulLog (channelJointPMF P_XZ W_U xzu).toReal) =
      ∑ u ∈ S, ∑ xz : X × Z, Real.negMulLog (pU u * pXZ_u u xz) := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine (Finset.sum_subset (show S ⊆ Finset.univ from Finset.filter_subset _ _) ?_).symm.trans ?_
    · intro u _ huS
      have hu0 : pU u = 0 := le_antisymm (not_lt.mp fun hlt ↦ huS (Finset.mem_filter.mpr
        ⟨Finset.mem_univ u, hlt⟩)) (hpU_nn u)
      exact Finset.sum_eq_zero fun xz _ ↦ by
        rw [toReal_channelJointPMF_apply, hzero_xz u hu0 xz, Real.negMulLog_zero]
    · refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun xz _ ↦ ?_
      have hpos : 0 < pU u := (Finset.mem_filter.mp hu).2
      rw [toReal_channelJointPMF_apply]
      dsimp [pXZ_u]
      rw [mul_div_cancel₀ _ hpos.ne']
  have h2 : (∑ uz : U × Z,
        Real.negMulLog (((channelJointPMF P_XZ W_U).map fun xzu ↦ (xzu.2, xzu.1.2)) uz).toReal) =
      ∑ u ∈ S, ∑ z : Z, Real.negMulLog (pU u * pZ_u u z) := by
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_subset (show S ⊆ Finset.univ from Finset.filter_subset _ _) ?_).symm.trans ?_
    · intro u _ huS
      have hu0 : pU u = 0 := le_antisymm (not_lt.mp fun hlt ↦ huS (Finset.mem_filter.mpr
        ⟨Finset.mem_univ u, hlt⟩)) (hpU_nn u)
      exact Finset.sum_eq_zero fun z _ ↦ by
        rw [toReal_map_uz_apply]
        have hsum0 : ∑ x : X, (P_XZ (x, z)).toReal * (W_U (x, z) u).toReal = 0 :=
          Finset.sum_eq_zero fun x _ ↦ hzero_xz u hu0 (x, z)
        rw [hsum0, Real.negMulLog_zero]
    · refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun z _ ↦ ?_
      have hpos : 0 < pU u := (Finset.mem_filter.mp hu).2
      rw [toReal_map_uz_apply]
      dsimp [pZ_u, pXZ_u]
      rw [Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [mul_div_cancel₀ _ hpos.ne']
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hpos : 0 < pU u := (Finset.mem_filter.mp hu).2
  have hsum_xz : ∑ xz : X × Z, pXZ_u u xz = 1 := by
    dsimp [pXZ_u]; rw [← Finset.sum_div]; exact div_self hpos.ne'
  have hsum_z : ∑ z : Z, pZ_u u z = 1 := by
    dsimp [pZ_u]; rw [Finset.sum_comm, ← Fintype.sum_prod_type]; exact hsum_xz
  rw [negMulLog_sum_scale _ _ hsum_xz, negMulLog_sum_scale _ _ hsum_z]
  ring

private lemma entropy_aux_cond_decomp [Fintype X] [Fintype Z] [Fintype U]
    (P_XZ : PMF (X × Z)) (W_U : X × Z → PMF U) (W_Y : U × Z → PMF X) :
    let pU : U → ℝ := fun u ↦ ∑ xz : X × Z, (P_XZ xz).toReal * (W_U xz u).toReal
    let S : Finset U := Finset.univ.filter fun u ↦ 0 < pU u
    let pXZ_u : U → X × Z → ℝ := fun u xz ↦ (P_XZ xz).toReal * (W_U xz u).toReal / pU u
    let pZ_u : U → Z → ℝ := fun u z ↦ ∑ x : X, pXZ_u u (x, z)
    let pYZ_u : U → X × Z → ℝ := fun u yz ↦ pZ_u u yz.2 * (W_Y (u, yz.2) yz.1).toReal
    let P_UZ := (channelJointPMF P_XZ W_U).map fun xzu ↦ (xzu.2, xzu.1.2)
    pmfEntropyBase 2 (channelJointPMF P_UZ W_Y) - pmfEntropyBase 2 P_UZ =
    (∑ u ∈ S, pU u *
      ((∑ yz : X × Z, Real.negMulLog (pYZ_u u yz)) - ∑ z : Z, Real.negMulLog (pZ_u u z))) /
      Real.log 2 := by
  intro pU S pXZ_u pZ_u pYZ_u P_UZ
  rw [pmfEntropyBase_two_eq_sum_negMulLog, pmfEntropyBase_two_eq_sum_negMulLog, ← sub_div]
  congr 1
  have hpU_nn : ∀ u, 0 ≤ pU u := fun u ↦
    Finset.sum_nonneg fun xz _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hzero_xz : ∀ u, pU u = 0 → ∀ xz, (P_XZ xz).toReal * (W_U xz u).toReal = 0 := fun u hu xz ↦
    (Finset.sum_eq_zero_iff_of_nonneg fun xz' _ ↦
      mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).mp hu xz (Finset.mem_univ xz)
  have h1 : (∑ uzy : (U × Z) × X, Real.negMulLog (channelJointPMF P_UZ W_Y uzy).toReal) =
      ∑ u ∈ S, ∑ yz : X × Z, Real.negMulLog (pU u * pYZ_u u yz) := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hcomm : (∑ u : U, ∑ z : Z, ∑ y : X,
        Real.negMulLog (channelJointPMF P_UZ W_Y ((u, z), y)).toReal) =
        ∑ u : U, ∑ yz : X × Z,
          Real.negMulLog (channelJointPMF P_UZ W_Y ((u, yz.2), yz.1)).toReal :=
      Finset.sum_congr rfl fun u _ ↦ by rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [hcomm]
    refine (Finset.sum_subset (show S ⊆ Finset.univ from Finset.filter_subset _ _) ?_).symm.trans ?_
    · intro u _ huS
      have hu0 : pU u = 0 := le_antisymm (not_lt.mp fun hlt ↦ huS (Finset.mem_filter.mpr
        ⟨Finset.mem_univ u, hlt⟩)) (hpU_nn u)
      exact Finset.sum_eq_zero fun yz _ ↦ by
        rw [toReal_channelJointPMF_apply, toReal_map_uz_apply]
        have hsum0 : ∑ x : X, (P_XZ (x, yz.2)).toReal * (W_U (x, yz.2) u).toReal = 0 :=
          Finset.sum_eq_zero fun x _ ↦ hzero_xz u hu0 (x, yz.2)
        rw [hsum0, zero_mul, Real.negMulLog_zero]
    · refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun yz _ ↦ ?_
      have hpos : 0 < pU u := (Finset.mem_filter.mp hu).2
      rw [toReal_channelJointPMF_apply, toReal_map_uz_apply]
      dsimp [pYZ_u, pZ_u, pXZ_u]
      congr 1
      rw [← mul_assoc, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun x _ ↦ (mul_div_cancel₀ _ hpos.ne').symm
  have h2 : (∑ uz : U × Z, Real.negMulLog (P_UZ uz).toReal) =
      ∑ u ∈ S, ∑ z : Z, Real.negMulLog (pU u * pZ_u u z) := by
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_subset (show S ⊆ Finset.univ from Finset.filter_subset _ _) ?_).symm.trans ?_
    · intro u _ huS
      have hu0 : pU u = 0 := le_antisymm (not_lt.mp fun hlt ↦ huS (Finset.mem_filter.mpr
        ⟨Finset.mem_univ u, hlt⟩)) (hpU_nn u)
      exact Finset.sum_eq_zero fun z _ ↦ by
        rw [toReal_map_uz_apply]
        have hsum0 : ∑ x : X, (P_XZ (x, z)).toReal * (W_U (x, z) u).toReal = 0 :=
          Finset.sum_eq_zero fun x _ ↦ hzero_xz u hu0 (x, z)
        rw [hsum0, Real.negMulLog_zero]
    · refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun z _ ↦ ?_
      have hpos : 0 < pU u := (Finset.mem_filter.mp hu).2
      rw [toReal_map_uz_apply]
      dsimp [pZ_u, pXZ_u]
      rw [Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun x _ ↦ (mul_div_cancel₀ _ hpos.ne').symm
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hpos : 0 < pU u := (Finset.mem_filter.mp hu).2
  have hsum_xz : ∑ xz : X × Z, pXZ_u u xz = 1 := by
    dsimp [pXZ_u]; rw [← Finset.sum_div]; exact div_self hpos.ne'
  have hsum_z : ∑ z : Z, pZ_u u z = 1 := by
    dsimp [pZ_u]; rw [Finset.sum_comm, ← Fintype.sum_prod_type]; exact hsum_xz
  have hsum_yz : ∑ yz : X × Z, pYZ_u u yz = 1 := by
    dsimp [pYZ_u]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hinner : ∀ z : Z, (∑ y : X, pZ_u u z * (W_Y (u, z) y).toReal) = pZ_u u z := fun z ↦ by
      rw [← Finset.mul_sum, (W_Y (u, z)).sum_toReal_eq_one, mul_one]
    simp_rw [hinner]; exact hsum_z
  rw [negMulLog_sum_scale _ _ hsum_yz, negMulLog_sum_scale _ _ hsum_z]
  ring

/-- **Carathéodory support reduction for auxiliary channels**: for any finite auxiliary alphabet
`U` and Markov chain $X \perp Y \mid (U, Z)$ induced by `(W_U, W_Y)`, there exist channels
`W_U' : X × Z → PMF (Fin (2 * |X| * |Z| + 4))` and `W_Y' : Fin (2 * |X| * |Z| + 4) × Z → PMF X`
preserving $I(X; U \mid Z)$, $I(Y; U \mid Z)$, $\mathbb{E}[D(X, Y)]$, and $P_Y$ identically. -/
theorem exists_auxChannels_card_le [Fintype X] [Fintype Z] [Fintype U]
    (P_XZ : PMF (X × Z)) (D : X → X → ℝ)
    (W_U : X × Z → PMF U) (W_Y : U × Z → PMF X) :
    let K : ℕ := 2 * Fintype.card X * Fintype.card Z + 3
    ∃ (W_U' : X × Z → PMF (Fin (K + 1))) (W_Y' : Fin (K + 1) × Z → PMF X),
      singleLetterCondMutualInfo P_XZ W_U' = singleLetterCondMutualInfo P_XZ W_U ∧
      auxOutputCondMutualInfo P_XZ W_U' W_Y' = auxOutputCondMutualInfo P_XZ W_U W_Y ∧
      singleLetterDistortion P_XZ D (auxInducedChannel W_U' W_Y') =
        singleLetterDistortion P_XZ D (auxInducedChannel W_U W_Y) ∧
      singleLetterOutputPMF P_XZ (auxInducedChannel W_U' W_Y') =
        singleLetterOutputPMF P_XZ (auxInducedChannel W_U W_Y) := by
  classical
  intro K
  let pU : U → ℝ := fun u ↦ ∑ xz : X × Z, (P_XZ xz).toReal * (W_U xz u).toReal
  have hpU_nn : ∀ u, 0 ≤ pU u := fun u ↦
    Finset.sum_nonneg fun xz _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hpU_sum : ∑ u : U, pU u = 1 := by
    dsimp [pU]; rw [Finset.sum_comm]
    have hrow : ∀ xz : X × Z, (∑ u : U, (P_XZ xz).toReal * (W_U xz u).toReal) =
        (P_XZ xz).toReal := fun xz ↦ by
      rw [← Finset.mul_sum, (W_U xz).sum_toReal_eq_one, mul_one]
    simp_rw [hrow]; exact P_XZ.sum_toReal_eq_one
  let S : Finset U := Finset.univ.filter fun u ↦ 0 < pU u
  have hpU_sum_S : ∑ u ∈ S, pU u = 1 := by
    rw [Finset.sum_subset (Finset.filter_subset _ _)]
    · exact hpU_sum
    · intro u _ huS
      exact le_antisymm (not_lt.mp fun hlt ↦ huS (Finset.mem_filter.mpr
        ⟨Finset.mem_univ u, hlt⟩)) (hpU_nn u)
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hpU_sum_S
    norm_num at hpU_sum_S
  let pXZ_u : U → X × Z → ℝ := fun u xz ↦ (P_XZ xz).toReal * (W_U xz u).toReal / pU u
  let pZ_u : U → Z → ℝ := fun u z ↦ ∑ x : X, pXZ_u u (x, z)
  let pYZ_u : U → X × Z → ℝ := fun u yz ↦ pZ_u u yz.2 * (W_Y (u, yz.2) yz.1).toReal
  let ι₀ := (X × Z) ⊕ (X × Z) ⊕ Fin 3
  let E := ι₀ → ℝ
  let Φ : U → E := fun u e ↦ match e with
    | Sum.inl xz => pXZ_u u xz
    | Sum.inr (Sum.inl yz) => pYZ_u u yz
    | Sum.inr (Sum.inr ⟨0, _⟩) =>
        (∑ xz : X × Z, Real.negMulLog (pXZ_u u xz)) - ∑ z : Z, Real.negMulLog (pZ_u u z)
    | Sum.inr (Sum.inr ⟨1, _⟩) =>
        (∑ yz : X × Z, Real.negMulLog (pYZ_u u yz)) - ∑ z : Z, Real.negMulLog (pZ_u u z)
    | Sum.inr (Sum.inr ⟨2, _⟩) =>
        ∑ xz : X × Z, ∑ y : X, pXZ_u u xz * (W_Y (u, xz.2) y).toReal * D xz.1 y
  let v : E := ∑ u ∈ S, pU u • Φ u
  have hv_mem : v ∈ convexHull ℝ (Φ '' (S : Set U)) := by
    refine mem_convexHull_of_exists_fintype (ι := {u : U // u ∈ S})
      (fun u ↦ pU u.1) (fun u ↦ Φ u.1)
      (fun u ↦ hpU_nn u.1) ?_ (fun u ↦ ⟨u.1, u.2, rfl⟩) ?_
    · rw [Finset.univ_eq_attach, Finset.sum_attach S pU]; exact hpU_sum_S
    · rw [Finset.univ_eq_attach, Finset.sum_attach S (fun u ↦ pU u • Φ u)]
  obtain ⟨ι, _, z, w, hz_sub, hz_aff, hw_pos, hw_sum, hw_v⟩ :=
    eq_pos_convex_span_of_mem_convexHull hv_mem
  have hcard_le : Fintype.card ι ≤ K + 1 := by
    have h1 := hz_aff.card_le_finrank_succ
    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤ Module.finrank ℝ E :=
      Submodule.finrank_le _
    have h3 : Module.finrank ℝ E = K := by
      dsimp [E, ι₀, K]
      rw [Module.finrank_pi, Fintype.card_sum, Fintype.card_sum, Fintype.card_prod,
        Fintype.card_fin]
      ring
    have h12 : Fintype.card ι ≤ Module.finrank ℝ E + 1 := h1.trans (Nat.add_le_add_right h2 1)
    rwa [h3] at h12
  have hu_ex : ∀ i : ι, ∃ u ∈ S, Φ u = z i := fun i ↦ hz_sub ⟨i, rfl⟩
  choose u_of hu_of_mem hu_of_eq using hu_ex
  obtain ⟨u₀, hu₀_mem⟩ := hS_ne
  let eι : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let q : Fin (K + 1) → ℝ := fun j ↦
    if hj : j.1 < Fintype.card ι then w (eι.symm ⟨j.1, hj⟩) else 0
  let u_fn : Fin (K + 1) → U := fun j ↦
    if hj : j.1 < Fintype.card ι then u_of (eι.symm ⟨j.1, hj⟩) else u₀
  have hq_nn : ∀ j, 0 ≤ q j := fun j ↦ by
    dsimp [q]; split_ifs with hj
    · exact (hw_pos _).le
    · exact le_rfl
  have hu_fn_mem : ∀ j, u_fn j ∈ S := fun j ↦ by
    dsimp [u_fn]; split_ifs with hj
    · exact hu_of_mem _
    · exact hu₀_mem
  have hq_sum : ∑ j : Fin (K + 1), q j = 1 := by
    have hsum_cast : (∑ j : Fin (K + 1), q j) =
        ∑ k : Fin (Fintype.card ι), w (eι.symm k) := by
      refine (Finset.sum_subset (s₁ := Finset.univ.filter fun j : Fin (K + 1) ↦
          j.1 < Fintype.card ι) (Finset.subset_univ _) fun j _ hj ↦ ?_).symm.trans ?_
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        dsimp [q]; simp [hj]
      · refine Finset.sum_bij (fun (j : Fin (K + 1)) (hj : j ∈ _) ↦
            ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun j₁ _ j₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun k _ ↦ ⟨⟨k.1, lt_of_lt_of_le k.isLt hcard_le⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩)
          (fun j hj ↦ by
            have hlt : j.1 < Fintype.card ι := (Finset.mem_filter.mp hj).2
            dsimp [q]; simp [hlt])
    rw [hsum_cast, eι.symm.sum_comp w, hw_sum]
  have hq_v : ∑ j : Fin (K + 1), q j • Φ (u_fn j) = v := by
    have hsum_cast : (∑ j : Fin (K + 1), q j • Φ (u_fn j)) =
        ∑ k : Fin (Fintype.card ι), w (eι.symm k) • z (eι.symm k) := by
      refine (Finset.sum_subset (s₁ := Finset.univ.filter fun j : Fin (K + 1) ↦
          j.1 < Fintype.card ι) (Finset.subset_univ _) fun j _ hj ↦ ?_).symm.trans ?_
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        dsimp [q]; simp [hj]
      · refine Finset.sum_bij (fun (j : Fin (K + 1)) (hj : j ∈ _) ↦
            ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun j₁ _ j₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun k _ ↦ ⟨⟨k.1, lt_of_lt_of_le k.isLt hcard_le⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, rfl⟩)
          (fun j hj ↦ by
            have hlt : j.1 < Fintype.card ι := (Finset.mem_filter.mp hj).2
            dsimp [q, u_fn]; simp [hlt, hu_of_eq])
    rw [hsum_cast, eι.symm.sum_comp (fun i ↦ w i • z i), hw_v]
  have hq_coord : ∀ e : ι₀, (∑ j : Fin (K + 1), q j * Φ (u_fn j) e) =
      ∑ u ∈ S, pU u * Φ u e := fun e ↦ by
    calc (∑ j : Fin (K + 1), q j * Φ (u_fn j) e)
        = (∑ j : Fin (K + 1), fun e' : ι₀ ↦ q j * Φ (u_fn j) e') e :=
          (Finset.sum_apply e Finset.univ (fun j e' ↦ q j * Φ (u_fn j) e')).symm
      _ = (∑ u ∈ S, fun e' : ι₀ ↦ pU u * Φ u e') e := congrFun hq_v e
      _ = ∑ u ∈ S, pU u * Φ u e := Finset.sum_apply e S (fun u e' ↦ pU u * Φ u e')
  have hpXZ_nn : ∀ u ∈ S, ∀ xz, 0 ≤ pXZ_u u xz := fun u hu xz ↦
    div_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (Finset.mem_filter.mp hu).2.le
  have hsum_q_pXZ : ∀ xz : X × Z,
      (∑ j : Fin (K + 1), q j * pXZ_u (u_fn j) xz) = (P_XZ xz).toReal := fun xz ↦ by
    have h := hq_coord (Sum.inl xz)
    dsimp [Φ] at h
    rw [h]
    have hS_eq : (∑ u ∈ S, pU u * pXZ_u u xz) =
        ∑ u : U, (P_XZ xz).toReal * (W_U xz u).toReal := by
      refine (Finset.sum_congr rfl fun u hu ↦ ?_).trans
        (Finset.sum_subset (show S ⊆ Finset.univ from Finset.filter_subset _ _) fun u _ huS ↦ ?_)
      · have hpos : 0 < pU u := (Finset.mem_filter.mp hu).2
        dsimp [pXZ_u]; exact mul_div_cancel₀ _ hpos.ne'
      · have hu0 : pU u = 0 := le_antisymm (not_lt.mp fun hlt ↦ huS (Finset.mem_filter.mpr
          ⟨Finset.mem_univ u, hlt⟩)) (hpU_nn u)
        exact (Finset.sum_eq_zero_iff_of_nonneg fun xz' _ ↦
          mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).mp hu0 xz (Finset.mem_univ xz)
    rw [hS_eq, ← Finset.mul_sum, (W_U xz).sum_toReal_eq_one, mul_one]
  let W_U' : X × Z → PMF (Fin (K + 1)) := fun xz ↦
    if hpos : 0 < (P_XZ xz).toReal then
      PMF.ofFintype (fun j ↦ ENNReal.ofReal (q j * pXZ_u (u_fn j) xz / (P_XZ xz).toReal)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦
            div_nonneg (mul_nonneg (hq_nn j) (hpXZ_nn _ (hu_fn_mem j) xz)) hpos.le,
          ← Finset.sum_div, hsum_q_pXZ xz, div_self hpos.ne', ENNReal.ofReal_one])
    else PMF.pure 0
  let W_Y' : Fin (K + 1) × Z → PMF X := fun jz ↦ W_Y (u_fn jz.1, jz.2)
  have hjoint' : ∀ (xz : X × Z) (j : Fin (K + 1)),
      (P_XZ xz).toReal * (W_U' xz j).toReal = q j * pXZ_u (u_fn j) xz := fun xz j ↦ by
    dsimp [W_U']
    split_ifs with hpos
    · rw [PMF.ofFintype_apply,
        ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (hq_nn j) (hpXZ_nn _ (hu_fn_mem j) xz))
          hpos.le),
        mul_div_cancel₀ _ hpos.ne']
    · have h0 : (P_XZ xz).toReal = 0 := le_antisymm (not_lt.mp hpos) ENNReal.toReal_nonneg
      rw [h0, zero_mul]
      have hsum0 : ∑ j' : Fin (K + 1), q j' * pXZ_u (u_fn j') xz = 0 := by
        rw [hsum_q_pXZ xz, h0]
      exact ((Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
        mul_nonneg (hq_nn j') (hpXZ_nn _ (hu_fn_mem j') xz)).mp hsum0 j (Finset.mem_univ j)).symm
  have hpU'_eq : ∀ j : Fin (K + 1),
      (∑ xz : X × Z, (P_XZ xz).toReal * (W_U' xz j).toReal) = q j := fun j ↦ by
    simp_rw [hjoint', ← Finset.mul_sum]
    have hsum1 : ∑ xz : X × Z, pXZ_u (u_fn j) xz = 1 := by
      dsimp [pXZ_u]; rw [← Finset.sum_div]
      exact div_self (Finset.mem_filter.mp (hu_fn_mem j)).2.ne'
    rw [hsum1, mul_one]
  have hpZ'_eq : ∀ (j : Fin (K + 1)) (z : Z),
      (∑ x : X, (P_XZ (x, z)).toReal * (W_U' (x, z) j).toReal) = q j * pZ_u (u_fn j) z :=
    fun j z ↦ by simp_rw [hjoint', ← Finset.mul_sum]; rfl
  have hS_yz_eq : ∀ yz : X × Z,
      (∑ u ∈ S, pU u * pYZ_u u yz) =
        ∑ u : U, (∑ x : X, (P_XZ (x, yz.2)).toReal * (W_U (x, yz.2) u).toReal) *
          (W_Y (u, yz.2) yz.1).toReal := fun yz ↦ by
    refine (Finset.sum_congr rfl fun u hu ↦ ?_).trans
      (Finset.sum_subset (show S ⊆ Finset.univ from Finset.filter_subset _ _) fun u _ huS ↦ ?_)
    · have hpos : 0 < pU u := (Finset.mem_filter.mp hu).2
      dsimp [pYZ_u, pZ_u, pXZ_u]
      rw [← mul_assoc, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun x _ ↦ mul_div_cancel₀ _ hpos.ne'
    · have hu0 : pU u = 0 := le_antisymm (not_lt.mp fun hlt ↦ huS (Finset.mem_filter.mpr
        ⟨Finset.mem_univ u, hlt⟩)) (hpU_nn u)
      have hsum0 : ∑ x : X, (P_XZ (x, yz.2)).toReal * (W_U (x, yz.2) u).toReal = 0 :=
        Finset.sum_eq_zero fun x _ ↦
          (Finset.sum_eq_zero_iff_of_nonneg fun xz' _ ↦
            mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).mp hu0 (x, yz.2)
            (Finset.mem_univ _)
      rw [hsum0, zero_mul]
  have hPYZ_eq : ∀ yz : X × Z,
      (((channelJointPMF ((channelJointPMF P_XZ W_U').map fun xzu ↦ (xzu.2, xzu.1.2)) W_Y').map
          fun uzy ↦ (uzy.2, uzy.1.2)) yz).toReal =
      (((channelJointPMF ((channelJointPMF P_XZ W_U).map fun xzu ↦ (xzu.2, xzu.1.2)) W_Y).map
          fun uzy ↦ (uzy.2, uzy.1.2)) yz).toReal := fun ⟨y, z⟩ ↦ by
    rw [toReal_map_yz_of_aux, toReal_map_yz_of_aux]
    simp_rw [hpZ'_eq, mul_assoc]
    change (∑ j : Fin (K + 1), q j * pYZ_u (u_fn j) (y, z)) = _
    have h := hq_coord (Sum.inr (Sum.inl (y, z)))
    dsimp [Φ] at h
    rw [h, hS_yz_eq]
  refine ⟨W_U', W_Y', ?_, ?_, ?_, ?_⟩
  · have hd1 := entropy_cond_decomp P_XZ W_U
    have hd2 := entropy_cond_decomp P_XZ W_U'
    have hdiff_eq :
        pmfEntropyBase 2 (channelJointPMF P_XZ W_U') -
          pmfEntropyBase 2 ((channelJointPMF P_XZ W_U').map fun xzu ↦ (xzu.2, xzu.1.2)) =
        pmfEntropyBase 2 (channelJointPMF P_XZ W_U) -
          pmfEntropyBase 2 ((channelJointPMF P_XZ W_U).map fun xzu ↦ (xzu.2, xzu.1.2)) := by
      rw [hd1, hd2]
      congr 1
      have hLHS :
          (∑ j ∈ Finset.univ.filter fun j : Fin (K + 1) ↦ 0 < q j,
            q j * ((∑ xz : X × Z, Real.negMulLog (q j * pXZ_u (u_fn j) xz / q j)) -
              ∑ z : Z, Real.negMulLog (∑ x : X, q j * pXZ_u (u_fn j) (x, z) / q j))) =
          ∑ j : Fin (K + 1), q j * Φ (u_fn j) (Sum.inr (Sum.inr 0)) := by
        refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans
          (Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_)
        · have hpos : 0 < q j := (Finset.mem_filter.mp hj).2
          dsimp [Φ, pZ_u]
          congr 1
          have hdiv : ∀ xz, q j * pXZ_u (u_fn j) xz / q j = pXZ_u (u_fn j) xz := fun xz ↦
            mul_div_cancel_left₀ _ hpos.ne'
          simp_rw [hdiv]
        · have hq0 : q j = 0 := le_antisymm (not_lt.mp fun hlt ↦ hj (Finset.mem_filter.mpr
            ⟨Finset.mem_univ j, hlt⟩)) (hq_nn j)
          rw [hq0, zero_mul]
      have hLHS' :
          (∑ j ∈ Finset.univ.filter fun j : Fin (K + 1) ↦
              0 < ∑ xz : X × Z, (P_XZ xz).toReal * (W_U' xz j).toReal,
            (∑ xz : X × Z, (P_XZ xz).toReal * (W_U' xz j).toReal) *
              ((∑ xz : X × Z, Real.negMulLog ((P_XZ xz).toReal * (W_U' xz j).toReal /
                  ∑ xz' : X × Z, (P_XZ xz').toReal * (W_U' xz' j).toReal)) -
                ∑ z : Z, Real.negMulLog (∑ x : X, (P_XZ (x, z)).toReal * (W_U' (x, z) j).toReal /
                  ∑ xz' : X × Z, (P_XZ xz').toReal * (W_U' xz' j).toReal))) =
          ∑ j : Fin (K + 1), q j * Φ (u_fn j) (Sum.inr (Sum.inr 0)) := by
        simp_rw [hpU'_eq]
        simp_rw [hjoint']
        exact hLHS
      rw [hLHS', hq_coord (Sum.inr (Sum.inr 0))]
    rw [singleLetterCondMutualInfo_def, singleLetterCondMutualInfo_def]
    linarith
  · have hd1 := entropy_aux_cond_decomp P_XZ W_U W_Y
    have hd2 := entropy_aux_cond_decomp P_XZ W_U' W_Y'
    have hdiff_eq :
        pmfEntropyBase 2
            (channelJointPMF ((channelJointPMF P_XZ W_U').map fun xzu ↦ (xzu.2, xzu.1.2)) W_Y') -
          pmfEntropyBase 2 ((channelJointPMF P_XZ W_U').map fun xzu ↦ (xzu.2, xzu.1.2)) =
        pmfEntropyBase 2
            (channelJointPMF ((channelJointPMF P_XZ W_U).map fun xzu ↦ (xzu.2, xzu.1.2)) W_Y) -
          pmfEntropyBase 2 ((channelJointPMF P_XZ W_U).map fun xzu ↦ (xzu.2, xzu.1.2)) := by
      rw [hd1, hd2]
      congr 1
      have hLHS :
          (∑ j ∈ Finset.univ.filter fun j : Fin (K + 1) ↦ 0 < q j,
            q j * ((∑ yz : X × Z,
                Real.negMulLog ((∑ x : X, q j * pXZ_u (u_fn j) (x, yz.2) / q j) *
                  (W_Y' (j, yz.2) yz.1).toReal)) -
              ∑ z : Z, Real.negMulLog (∑ x : X, q j * pXZ_u (u_fn j) (x, z) / q j))) =
          ∑ j : Fin (K + 1), q j * Φ (u_fn j) (Sum.inr (Sum.inr 1)) := by
        refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans
          (Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_)
        · have hpos : 0 < q j := (Finset.mem_filter.mp hj).2
          dsimp [Φ, W_Y', pYZ_u, pZ_u]
          congr 1
          have hdiv : ∀ xz, q j * pXZ_u (u_fn j) xz / q j = pXZ_u (u_fn j) xz := fun xz ↦
            mul_div_cancel_left₀ _ hpos.ne'
          simp_rw [hdiv]
        · have hq0 : q j = 0 := le_antisymm (not_lt.mp fun hlt ↦ hj (Finset.mem_filter.mpr
            ⟨Finset.mem_univ j, hlt⟩)) (hq_nn j)
          rw [hq0, zero_mul]
      have hLHS' :
          (∑ j ∈ Finset.univ.filter fun j : Fin (K + 1) ↦
              0 < ∑ xz : X × Z, (P_XZ xz).toReal * (W_U' xz j).toReal,
            (∑ xz : X × Z, (P_XZ xz).toReal * (W_U' xz j).toReal) *
              ((∑ yz : X × Z,
                  Real.negMulLog ((∑ x : X, (P_XZ (x, yz.2)).toReal * (W_U' (x, yz.2) j).toReal /
                      ∑ xz' : X × Z, (P_XZ xz').toReal * (W_U' xz' j).toReal) *
                    (W_Y' (j, yz.2) yz.1).toReal)) -
                ∑ z : Z, Real.negMulLog (∑ x : X, (P_XZ (x, z)).toReal * (W_U' (x, z) j).toReal /
                  ∑ xz' : X × Z, (P_XZ xz').toReal * (W_U' xz' j).toReal))) =
          ∑ j : Fin (K + 1), q j * Φ (u_fn j) (Sum.inr (Sum.inr 1)) := by
        simp_rw [hpU'_eq]
        simp_rw [hjoint']
        exact hLHS
      rw [hLHS', hq_coord (Sum.inr (Sum.inr 1))]
    have hHYZ_eq :
        pmfEntropyBase 2
          ((channelJointPMF ((channelJointPMF P_XZ W_U').map fun xzu ↦ (xzu.2, xzu.1.2)) W_Y').map
            fun uzy ↦ (uzy.2, uzy.1.2)) =
        pmfEntropyBase 2
          ((channelJointPMF ((channelJointPMF P_XZ W_U).map fun xzu ↦ (xzu.2, xzu.1.2)) W_Y).map
            fun uzy ↦ (uzy.2, uzy.1.2)) := by
      rw [pmfEntropyBase_two_eq_sum_negMulLog, pmfEntropyBase_two_eq_sum_negMulLog]
      congr 1; exact Finset.sum_congr rfl fun yz _ ↦ by rw [hPYZ_eq yz]
    rw [auxOutputCondMutualInfo_def, auxOutputCondMutualInfo_def,
      singleLetterCondMutualInfo_def, singleLetterCondMutualInfo_def,
      map_snd_uz_eq_map_snd, map_snd_uz_eq_map_snd, hHYZ_eq]
    linarith
  · rw [singleLetterDistortion_def, singleLetterDistortion_def]
    have hLHS :
        (∑ xz : X × Z, ∑ y : X, (P_XZ xz).toReal * (auxInducedChannel W_U' W_Y' xz y).toReal *
            D xz.1 y) =
        ∑ j : Fin (K + 1), q j * Φ (u_fn j) (Sum.inr (Sum.inr 2)) := by
      simp_rw [toReal_auxInducedChannel_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      trans (∑ y : X, ∑ j : Fin (K + 1), ∑ xz : X × Z,
          (P_XZ xz).toReal * ((W_U' xz j).toReal * (W_Y' (j, xz.2) y).toReal) * D xz.1 y)
      · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      dsimp [Φ, W_Y']
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun xz _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      have hj := hjoint' xz j
      calc (P_XZ xz).toReal * ((W_U' xz j).toReal * (W_Y (u_fn j, xz.2) y).toReal) * D xz.1 y
          = ((P_XZ xz).toReal * (W_U' xz j).toReal) * (W_Y (u_fn j, xz.2) y).toReal * D xz.1 y := by
            ring
        _ = (q j * pXZ_u (u_fn j) xz) * (W_Y (u_fn j, xz.2) y).toReal * D xz.1 y := by rw [hj]
        _ = q j * (pXZ_u (u_fn j) xz * (W_Y (u_fn j, xz.2) y).toReal * D xz.1 y) := by ring
    have hRHS :
        (∑ xz : X × Z, ∑ y : X, (P_XZ xz).toReal * (auxInducedChannel W_U W_Y xz y).toReal *
            D xz.1 y) =
        ∑ u ∈ S, pU u * Φ u (Sum.inr (Sum.inr 2)) := by
      simp_rw [toReal_auxInducedChannel_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      trans (∑ y : X, ∑ u : U, ∑ xz : X × Z,
          (P_XZ xz).toReal * ((W_U xz u).toReal * (W_Y (u, xz.2) y).toReal) * D xz.1 y)
      · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [Finset.sum_comm]
      refine (Finset.sum_subset (show S ⊆ Finset.univ from Finset.filter_subset _ _)
        ?_).symm.trans ?_
      · intro u _ huS
        have hu0 : pU u = 0 := le_antisymm (not_lt.mp fun hlt ↦ huS (Finset.mem_filter.mpr
          ⟨Finset.mem_univ u, hlt⟩)) (hpU_nn u)
        exact Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun xz _ ↦ by
          have hz0 : (P_XZ xz).toReal * (W_U xz u).toReal = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun xz' _ ↦
              mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg).mp hu0 xz (Finset.mem_univ _)
          calc (P_XZ xz).toReal * ((W_U xz u).toReal * (W_Y (u, xz.2) y).toReal) * D xz.1 y
              = ((P_XZ xz).toReal * (W_U xz u).toReal) * (W_Y (u, xz.2) y).toReal * D xz.1 y := by
                ring
            _ = 0 := by rw [hz0]; ring
      · refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hpos : 0 < pU u := (Finset.mem_filter.mp hu).2
        rw [Finset.sum_comm]
        dsimp [Φ, pXZ_u]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun xz _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hcancel : pU u * ((P_XZ xz).toReal * (W_U xz u).toReal / pU u) =
            (P_XZ xz).toReal * (W_U xz u).toReal := mul_div_cancel₀ _ hpos.ne'
        calc (P_XZ xz).toReal * ((W_U xz u).toReal * (W_Y (u, xz.2) y).toReal) * D xz.1 y
            = ((P_XZ xz).toReal * (W_U xz u).toReal) * (W_Y (u, xz.2) y).toReal * D xz.1 y := by
              ring
          _ = (pU u * ((P_XZ xz).toReal * (W_U xz u).toReal / pU u)) *
                (W_Y (u, xz.2) y).toReal * D xz.1 y := by congr 2; exact hcancel.symm
          _ = pU u * ((P_XZ xz).toReal * (W_U xz u).toReal / pU u *
                (W_Y (u, xz.2) y).toReal * D xz.1 y) := by ring
    rw [hLHS, hRHS, hq_coord (Sum.inr (Sum.inr 2))]
  · ext y
    have heq : (singleLetterOutputPMF P_XZ (auxInducedChannel W_U' W_Y') y).toReal =
        (singleLetterOutputPMF P_XZ (auxInducedChannel W_U W_Y) y).toReal := by
      rw [toReal_singleLetterOutputPMF_aux P_XZ W_U' W_Y',
        toReal_singleLetterOutputPMF_aux P_XZ W_U W_Y]
      exact Finset.sum_congr rfl fun z _ ↦ hPYZ_eq (y, z)
    exact (ENNReal.toReal_eq_toReal_iff'
      ((singleLetterOutputPMF P_XZ (auxInducedChannel W_U' W_Y')).apply_ne_top y)
      ((singleLetterOutputPMF P_XZ (auxInducedChannel W_U W_Y)).apply_ne_top y)).mp heq

private lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    (g : ι → α → ℝ) (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous fun x ↦ ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- **Compactness extraction for fixed-cardinality auxiliary channel pairs**: given a sequence of
auxiliary channel pairs `(W_U m, W_Y m)` on a fixed alphabet `Fin (k + 1)` satisfying uniform
rate and distortion bounds and $d_{\mathrm{TV}}(P_X, P_{Y_m}) \to 0$, there exists a limiting
channel pair `(W_U', W_Y')` on `Fin (k + 1)` satisfying the same bounds and exact marginal match
$P_{Y'} = P_X$. -/
theorem exists_limit_auxChannels_of_seq [Fintype X] [Fintype Z] {k : ℕ}
    (P_XZ : PMF (X × Z)) (D : X → X → ℝ) {A B C : ℝ}
    (W_U : ℕ → X × Z → PMF (Fin (k + 1))) (W_Y : ℕ → Fin (k + 1) × Z → PMF X)
    (hI_U : ∀ m, singleLetterCondMutualInfo P_XZ (W_U m) ≤ A)
    (hI_Y : ∀ m, auxOutputCondMutualInfo P_XZ (W_U m) (W_Y m) ≤ B)
    (hΔ : ∀ m, singleLetterDistortion P_XZ D (auxInducedChannel (W_U m) (W_Y m)) ≤ C)
    (hTV : Filter.Tendsto
      (fun m ↦ pmfTVDist (P_XZ.map Prod.fst)
        (singleLetterOutputPMF P_XZ (auxInducedChannel (W_U m) (W_Y m))))
      Filter.atTop (nhds 0)) :
    ∃ (W_U' : X × Z → PMF (Fin (k + 1))) (W_Y' : Fin (k + 1) × Z → PMF X),
      singleLetterCondMutualInfo P_XZ W_U' ≤ A ∧
      auxOutputCondMutualInfo P_XZ W_U' W_Y' ≤ B ∧
      singleLetterDistortion P_XZ D (auxInducedChannel W_U' W_Y') ≤ C ∧
      singleLetterOutputPMF P_XZ (auxInducedChannel W_U' W_Y') = P_XZ.map Prod.fst := by
  let KU : Set ((X × Z) × Fin (k + 1) → ℝ) :=
    {w | (∀ xzu, 0 ≤ w xzu) ∧ (∀ xz, ∑ u : Fin (k + 1), w (xz, u) = 1)}
  let KY : Set ((Fin (k + 1) × Z) × X → ℝ) :=
    {w | (∀ uzy, 0 ≤ w uzy) ∧ (∀ uz, ∑ y : X, w (uz, y) = 1)}
  have hKU_closed : IsClosed KU := by
    have heq : KU =
        (⋂ xzu : (X × Z) × Fin (k + 1), {w : (X × Z) × Fin (k + 1) → ℝ | 0 ≤ w xzu}) ∩
        (⋂ xz : X × Z, {w : (X × Z) × Fin (k + 1) → ℝ | ∑ u : Fin (k + 1), w (xz, u) = 1}) := by
      ext w; simp [KU]
    rw [heq]
    exact (isClosed_iInter fun xzu ↦ isClosed_le continuous_const (continuous_apply xzu)).inter
      (isClosed_iInter fun xz ↦ isClosed_eq (by fun_prop) continuous_const)
  have hKY_closed : IsClosed KY := by
    have heq : KY =
        (⋂ uzy : (Fin (k + 1) × Z) × X, {w : (Fin (k + 1) × Z) × X → ℝ | 0 ≤ w uzy}) ∩
        (⋂ uz : Fin (k + 1) × Z, {w : (Fin (k + 1) × Z) × X → ℝ | ∑ y : X, w (uz, y) = 1}) := by
      ext w; simp [KY]
    rw [heq]
    exact (isClosed_iInter fun uzy ↦ isClosed_le continuous_const (continuous_apply uzy)).inter
      (isClosed_iInter fun uz ↦ isClosed_eq (by fun_prop) continuous_const)
  have hKU_comp : IsCompact KU :=
    (isCompact_Icc (a := (0 : (X × Z) × Fin (k + 1) → ℝ)) (b := 1)).of_isClosed_subset hKU_closed
      fun w ⟨hw0, hw1⟩ ↦ ⟨hw0, fun ⟨xz, u⟩ ↦ (Finset.single_le_sum (fun u' _ ↦ hw0 (xz, u'))
        (Finset.mem_univ u)).trans_eq (hw1 xz)⟩
  have hKY_comp : IsCompact KY :=
    (isCompact_Icc (a := (0 : (Fin (k + 1) × Z) × X → ℝ)) (b := 1)).of_isClosed_subset hKY_closed
      fun w ⟨hw0, hw1⟩ ↦ ⟨hw0, fun ⟨uz, y⟩ ↦ (Finset.single_le_sum (fun y' _ ↦ hw0 (uz, y'))
        (Finset.mem_univ y)).trans_eq (hw1 uz)⟩
  let seq : ℕ → (((X × Z) × Fin (k + 1) → ℝ) × ((Fin (k + 1) × Z) × X → ℝ)) :=
    fun m ↦ (fun xzu ↦ (W_U m xzu.1 xzu.2).toReal, fun uzy ↦ (W_Y m uzy.1 uzy.2).toReal)
  have hseq_mem : ∀ m, seq m ∈ KU ×ˢ KY := fun m ↦
    ⟨⟨fun _ ↦ ENNReal.toReal_nonneg, fun xz ↦ (W_U m xz).sum_toReal_eq_one⟩,
      ⟨fun _ ↦ ENNReal.toReal_nonneg, fun uz ↦ (W_Y m uz).sum_toReal_eq_one⟩⟩
  obtain ⟨⟨wULim, wYLim⟩, ⟨hwULim, hwYLim⟩, φ, hφ_mono, hφ_tendsto⟩ :=
    (hKU_comp.prod hKY_comp).tendsto_subseq hseq_mem
  let W_U' : X × Z → PMF (Fin (k + 1)) := fun xz ↦
    PMF.ofFintype (fun u ↦ ENNReal.ofReal (wULim (xz, u))) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun u _ ↦ hwULim.1 (xz, u), hwULim.2 xz,
        ENNReal.ofReal_one])
  let W_Y' : Fin (k + 1) × Z → PMF X := fun uz ↦
    PMF.ofFintype (fun y ↦ ENNReal.ofReal (wYLim (uz, y))) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hwYLim.1 (uz, y), hwYLim.2 uz,
        ENNReal.ofReal_one])
  have hWU'_toReal : (fun xzu : (X × Z) × Fin (k + 1) ↦ (W_U' xzu.1 xzu.2).toReal) = wULim :=
    funext fun ⟨xz, u⟩ ↦ ENNReal.toReal_ofReal (hwULim.1 (xz, u))
  have hWY'_toReal : (fun uzy : (Fin (k + 1) × Z) × X ↦ (W_Y' uzy.1 uzy.2).toReal) = wYLim :=
    funext fun ⟨uz, y⟩ ↦ ENNReal.toReal_ofReal (hwYLim.1 (uz, y))
  let fIU : (((X × Z) × Fin (k + 1) → ℝ) × ((Fin (k + 1) × Z) × X → ℝ)) → ℝ := fun p ↦
    pmfEntropyBase 2 P_XZ +
      (∑ uz : Fin (k + 1) × Z,
        Real.negMulLog (∑ x : X, (P_XZ (x, uz.2)).toReal * p.1 ((x, uz.2), uz.1))) / Real.log 2 -
      pmfEntropyBase 2 (P_XZ.map Prod.snd) -
      (∑ xzu : (X × Z) × Fin (k + 1), Real.negMulLog ((P_XZ xzu.1).toReal * p.1 xzu)) / Real.log 2
  let fIY : (((X × Z) × Fin (k + 1) → ℝ) × ((Fin (k + 1) × Z) × X → ℝ)) → ℝ := fun p ↦
    (∑ uz : Fin (k + 1) × Z,
        Real.negMulLog (∑ x : X, (P_XZ (x, uz.2)).toReal * p.1 ((x, uz.2), uz.1))) / Real.log 2 +
      (∑ yz : X × Z,
        Real.negMulLog (∑ u : Fin (k + 1),
          (∑ x : X, (P_XZ (x, yz.2)).toReal * p.1 ((x, yz.2), u)) * p.2 ((u, yz.2), yz.1))) /
        Real.log 2 -
      pmfEntropyBase 2 (P_XZ.map Prod.snd) -
      (∑ uzy : (Fin (k + 1) × Z) × X,
        Real.negMulLog ((∑ x : X, (P_XZ (x, uzy.1.2)).toReal * p.1 ((x, uzy.1.2), uzy.1.1)) *
          p.2 uzy)) / Real.log 2
  let fΔ : (((X × Z) × Fin (k + 1) → ℝ) × ((Fin (k + 1) × Z) × X → ℝ)) → ℝ := fun p ↦
    ∑ xz : X × Z, ∑ y : X,
      (P_XZ xz).toReal * (∑ u : Fin (k + 1), p.1 (xz, u) * p.2 ((u, xz.2), y)) * D xz.1 y
  let fTV : (((X × Z) × Fin (k + 1) → ℝ) × ((Fin (k + 1) × Z) × X → ℝ)) → ℝ := fun p ↦
    2⁻¹ * ∑ y : X, |(P_XZ.map Prod.fst y).toReal -
      ∑ xz : X × Z, (P_XZ xz).toReal * (∑ u : Fin (k + 1), p.1 (xz, u) * p.2 ((u, xz.2), y))|
  have hfIU_cont : Continuous fIU := by
    unfold fIU
    have hc1 : Continuous fun p :
        (((X × Z) × Fin (k + 1) → ℝ) × ((Fin (k + 1) × Z) × X → ℝ)) ↦
        ∑ uz : Fin (k + 1) × Z,
          Real.negMulLog (∑ x : X, (P_XZ (x, uz.2)).toReal * p.1 ((x, uz.2), uz.1)) := by
      refine continuous_finset_sum_real _ _ fun uz _ ↦
        Real.continuous_negMulLog.comp (by fun_prop)
    have hc2 : Continuous fun p :
        (((X × Z) × Fin (k + 1) → ℝ) × ((Fin (k + 1) × Z) × X → ℝ)) ↦
        ∑ xzu : (X × Z) × Fin (k + 1), Real.negMulLog ((P_XZ xzu.1).toReal * p.1 xzu) := by
      refine continuous_finset_sum_real _ _ fun xzu _ ↦
        Real.continuous_negMulLog.comp (by fun_prop)
    exact ((continuous_const.add (hc1.div_const _)).sub continuous_const).sub (hc2.div_const _)
  have hfIY_cont : Continuous fIY := by
    unfold fIY
    have hc1 : Continuous fun p :
        (((X × Z) × Fin (k + 1) → ℝ) × ((Fin (k + 1) × Z) × X → ℝ)) ↦
        ∑ uz : Fin (k + 1) × Z,
          Real.negMulLog (∑ x : X, (P_XZ (x, uz.2)).toReal * p.1 ((x, uz.2), uz.1)) := by
      refine continuous_finset_sum_real _ _ fun uz _ ↦
        Real.continuous_negMulLog.comp (by fun_prop)
    have hc2 : Continuous fun p :
        (((X × Z) × Fin (k + 1) → ℝ) × ((Fin (k + 1) × Z) × X → ℝ)) ↦
        ∑ yz : X × Z, Real.negMulLog (∑ u : Fin (k + 1),
          (∑ x : X, (P_XZ (x, yz.2)).toReal * p.1 ((x, yz.2), u)) * p.2 ((u, yz.2), yz.1)) := by
      refine continuous_finset_sum_real _ _ fun yz _ ↦
        Real.continuous_negMulLog.comp (by fun_prop)
    have hc3 : Continuous fun p :
        (((X × Z) × Fin (k + 1) → ℝ) × ((Fin (k + 1) × Z) × X → ℝ)) ↦
        ∑ uzy : (Fin (k + 1) × Z) × X,
          Real.negMulLog
            ((∑ x : X, (P_XZ (x, uzy.1.2)).toReal * p.1 ((x, uzy.1.2), uzy.1.1)) *
              p.2 uzy) := by
      refine continuous_finset_sum_real _ _ fun uzy _ ↦
        Real.continuous_negMulLog.comp (by fun_prop)
    exact (((hc1.div_const _).add (hc2.div_const _)).sub continuous_const).sub (hc3.div_const _)
  have hfΔ_cont : Continuous fΔ := by unfold fΔ; fun_prop
  have hfTV_cont : Continuous fTV := by unfold fTV; fun_prop
  have hfIU_eq : ∀ (WU : X × Z → PMF (Fin (k + 1))) (WY : Fin (k + 1) × Z → PMF X),
      fIU (fun xzu ↦ (WU xzu.1 xzu.2).toReal,
        fun uzy ↦ (WY uzy.1 uzy.2).toReal) = singleLetterCondMutualInfo P_XZ WU := fun WU WY ↦ by
    rw [singleLetterCondMutualInfo_def]
    dsimp only [fIU]
    congr 1
    · congr 1
      congr 1
      rw [pmfEntropyBase_two_eq_sum_negMulLog]
      congr 1; exact Finset.sum_congr rfl fun uz _ ↦ by rw [toReal_map_uz_apply]
    · rw [pmfEntropyBase_two_eq_sum_negMulLog]
      congr 1; exact Finset.sum_congr rfl fun xzu _ ↦ by rw [toReal_channelJointPMF_apply]
  have hfIY_eq : ∀ (WU : X × Z → PMF (Fin (k + 1))) (WY : Fin (k + 1) × Z → PMF X),
      fIY (fun xzu ↦ (WU xzu.1 xzu.2).toReal,
        fun uzy ↦ (WY uzy.1 uzy.2).toReal) = auxOutputCondMutualInfo P_XZ WU WY := fun WU WY ↦ by
    rw [auxOutputCondMutualInfo_def, singleLetterCondMutualInfo_def, map_snd_uz_eq_map_snd]
    dsimp only [fIY]
    congr 1
    · congr 1
      congr 1
      · rw [pmfEntropyBase_two_eq_sum_negMulLog]
        congr 1; exact Finset.sum_congr rfl fun uz _ ↦ by rw [toReal_map_uz_apply]
      · rw [pmfEntropyBase_two_eq_sum_negMulLog]
        congr 1; exact Finset.sum_congr rfl fun yz _ ↦ by rw [toReal_map_yz_of_aux]
    · rw [pmfEntropyBase_two_eq_sum_negMulLog]
      congr 1; exact Finset.sum_congr rfl fun uzy _ ↦ by
        rw [toReal_channelJointPMF_apply, toReal_map_uz_apply]
  have hfΔ_eq : ∀ (WU : X × Z → PMF (Fin (k + 1))) (WY : Fin (k + 1) × Z → PMF X),
      fΔ (fun xzu ↦ (WU xzu.1 xzu.2).toReal, fun uzy ↦ (WY uzy.1 uzy.2).toReal) =
        singleLetterDistortion P_XZ D (auxInducedChannel WU WY) := fun WU WY ↦ by
    rw [singleLetterDistortion_def]
    dsimp only [fΔ]
    exact Finset.sum_congr rfl fun xz _ ↦ Finset.sum_congr rfl fun y _ ↦ by
      rw [toReal_auxInducedChannel_apply]
  have hfTV_eq : ∀ (WU : X × Z → PMF (Fin (k + 1))) (WY : Fin (k + 1) × Z → PMF X),
      fTV (fun xzu ↦ (WU xzu.1 xzu.2).toReal, fun uzy ↦ (WY uzy.1 uzy.2).toReal) =
        pmfTVDist (P_XZ.map Prod.fst) (singleLetterOutputPMF P_XZ (auxInducedChannel WU WY)) :=
    fun WU WY ↦ by
      rw [pmfTVDist_eq_half_sum_abs]
      dsimp only [fTV]
      congr 1; refine Finset.sum_congr rfl fun y _ ↦ ?_
      congr 2
      rw [singleLetterOutputPMF_def, toReal_channelOutputPMF_apply]
      exact Finset.sum_congr rfl fun xz _ ↦ by rw [toReal_auxInducedChannel_apply]
  refine ⟨W_U', W_Y', ?_, ?_, ?_, ?_⟩
  · have hlim := le_of_tendsto ((hfIU_cont.tendsto (wULim, wYLim)).comp hφ_tendsto)
      (Eventually.of_forall fun m ↦ by dsimp [seq]; rw [hfIU_eq]; exact hI_U (φ m))
    rwa [← hWU'_toReal, ← hWY'_toReal, hfIU_eq] at hlim
  · have hlim := le_of_tendsto ((hfIY_cont.tendsto (wULim, wYLim)).comp hφ_tendsto)
      (Eventually.of_forall fun m ↦ by dsimp [seq]; rw [hfIY_eq]; exact hI_Y (φ m))
    rwa [← hWU'_toReal, ← hWY'_toReal, hfIY_eq] at hlim
  · have hlim := le_of_tendsto ((hfΔ_cont.tendsto (wULim, wYLim)).comp hφ_tendsto)
      (Eventually.of_forall fun m ↦ by dsimp [seq]; rw [hfΔ_eq]; exact hΔ (φ m))
    rwa [← hWU'_toReal, ← hWY'_toReal, hfΔ_eq] at hlim
  · have ht1 : Tendsto (fun m ↦ fTV (seq (φ m))) atTop (nhds (fTV (wULim, wYLim))) :=
      ((hfTV_cont.tendsto (wULim, wYLim)).comp hφ_tendsto)
    have ht2 : Tendsto (fun m ↦ fTV (seq (φ m))) atTop (nhds 0) :=
      (hTV.comp hφ_mono.tendsto_atTop).congr fun m ↦ (hfTV_eq (W_U (φ m)) (W_Y (φ m))).symm
    have h0 : fTV (wULim, wYLim) = 0 := tendsto_nhds_unique ht1 ht2
    rw [← hWU'_toReal, ← hWY'_toReal, hfTV_eq, pmfTVDist_eq_zero_iff] at h0
    exact h0.symm

end SupportReduction

end Papers.arxiv_2305_09318
end
