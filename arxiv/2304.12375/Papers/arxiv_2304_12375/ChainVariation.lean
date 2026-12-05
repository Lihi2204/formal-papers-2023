module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena E. Berdysheva, Nira Dyn, Elza Farkhi,
   Alona Mokhov, "The pointwise limit of metric integral operators approximating set-valued
   functions", arXiv:2304.12375, https://arxiv.org/abs/2304.12375. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_12375.VariationAndModuli

import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Chain Function Variation Bounds and Metric Selection Regularity

This module establishes the variation bounds for piecewise-constant chain functions on subintervals
and the regularity inheritance theorems for metric selections from Section 2.3 and Appendix A of
Berdysheva, Dyn, Farkhi, and Mokhov:

- Variation bounds for piecewise-constant chain functions $c_{\chi, \phi}$ on subintervals
  (`eVariationOn_chainFunc_Icc_le`, `lemma_var_chain_right`, `lemma_var_chain_left`).
- Inheritance of total variation and supremum norm by metric selections
  (`result_metrSel_inheritVariation`).
- Domination of the local modulus of continuity of a metric selection $s \in \mathcal{S}(F)$ by
  that of the cumulative variation function $v_F$ (`result_locModuli_le_varFunc`).

## Main declarations

- `Papers.«arxiv-2304.12375».eVariationOn_chainFunc_Icc_le`,
  `Papers.«arxiv-2304.12375».lemma_var_chain_right`,
  `Papers.«arxiv-2304.12375».lemma_var_chain_left`
- `Papers.«arxiv-2304.12375».result_metrSel_inheritVariation`,
  `Papers.«arxiv-2304.12375».result_locModuli_le_varFunc`

## Source correspondence

- `main.tex` (`arXiv:2304.12375`):
  - Result (`\label{Result_MetrSel_InheritVariation}`): `result_metrSel_inheritVariation`
  - Result (`\label{Result_LocModuli_s<=LocModuli_v_F}`): `result_locModuli_le_varFunc`
  - Lemma (`\label{Lemma_Var(chain)}`): `lemma_var_chain_right`, `lemma_var_chain_left`
-/

public section

noncomputable section

open Filter Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2304_12375

/-! ### Variation Bounds for Chain Functions -/

section ChainVariation

variable {E : Type*} [NormedAddCommGroup E]

/-- On each elementary subinterval $[x_m, x_{m+1}]$, the piecewise-constant chain function
$c_{\chi, \phi}$ has extended variation bounded by $\mathrm{edist}(\phi(m+1), \phi(m))$. -/
private lemma eVariationOn_chainFunc_step {a b : ℝ} (chi : Partition a b)
    (phi : Fin (chi.n + 1) → E) (m : Fin chi.n) :
    eVariationOn (chainFunc chi phi) (Icc (chi.pts m.castSucc) (chi.pts m.succ)) ≤
      edist (phi m.succ) (phi m.castSucc) := by
  by_cases hsame : phi m.castSucc = phi m.succ
  · have hconst :
        ((chainFunc chi phi) '' Icc (chi.pts m.castSucc) (chi.pts m.succ)).Subsingleton := by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      have hv : ∀ z ∈ Icc (chi.pts m.castSucc) (chi.pts m.succ),
          chainFunc chi phi z = phi m.castSucc := by
        intro z hz
        rcases lt_or_eq_of_le hz.2 with hlt | heq
        · exact chainFunc_of_mem_Ico chi phi m ⟨hz.1, hlt⟩
        · rw [heq, chainFunc_pts, ← hsame]
      rw [hv x hx, hv y hy]
    rw [eVariationOn.constant_on hconst]
    exact zero_le
  apply iSup_le
  rintro ⟨k, u, hu_mono, hu_mem⟩
  have hval : ∀ i, chainFunc chi phi (u i) = phi m.castSucc ∨
      chainFunc chi phi (u i) = phi m.succ := by
    intro i
    rcases lt_or_eq_of_le (hu_mem i).2 with hlt | heq
    · left; exact chainFunc_of_mem_Ico chi phi m ⟨(hu_mem i).1, hlt⟩
    · right; rw [heq, chainFunc_pts]
  have hmono_right : ∀ i j, i ≤ j → chainFunc chi phi (u i) = phi m.succ →
      chainFunc chi phi (u j) = phi m.succ := by
    intro i j hij hi
    have hle : chi.pts m.succ ≤ u i := by
      by_contra hlt
      have heq1 : chainFunc chi phi (u i) = phi m.castSucc :=
        chainFunc_of_mem_Ico chi phi m ⟨(hu_mem i).1, lt_of_not_ge hlt⟩
      exact hsame (heq1.symm.trans hi)
    rw [le_antisymm (hu_mem j).2 (hle.trans (hu_mono hij)), chainFunc_pts]
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ]
      rcases hval k with hk0 | hk1
      · rcases hval (k + 1) with hk10 | hk11
        · rw [hk0, hk10, edist_self, add_zero]
          exact ih
        · rw [hk0, hk11]
          have hzero : ∀ i ∈ Finset.range k,
              edist (chainFunc chi phi (u (i + 1))) (chainFunc chi phi (u i)) = 0 := by
            intro i hi
            have hi_lt : i < k := Finset.mem_range.mp hi
            have hi1 : chainFunc chi phi (u (i + 1)) = phi m.castSucc := by
              rcases hval (i + 1) with h | h
              · exact h
              · exact absurd (hk0.symm.trans (hmono_right (i + 1) k (by omega) h)) hsame
            have hi0 : chainFunc chi phi (u i) = phi m.castSucc := by
              rcases hval i with h | h
              · exact h
              · exact absurd (hk0.symm.trans (hmono_right i k (by omega) h)) hsame
            rw [hi1, hi0, edist_self]
          rw [Finset.sum_eq_zero hzero, zero_add]
      · have hk11 : chainFunc chi phi (u (k + 1)) = phi m.succ :=
          hmono_right k (k + 1) (Nat.le_succ k) hk1
        rw [hk1, hk11, edist_self, add_zero]
        exact ih

/-- Extended variation of a chain function $c_{\chi, \phi}$ between two grid nodes $x_j \le x_k$
is bounded by the extended variation of $F$ on $[x_j, x_k]$. -/
theorem eVariationOn_chainFunc_Icc_le {F : ℝ → NonemptyCompacts E} {a b : ℝ}
    (chi : Partition a b) {phi : Fin (chi.n + 1) → E}
    (hchain : isMetricChain (fun i ↦ F (chi.pts i)) phi)
    {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ chi.n) :
    eVariationOn (chainFunc chi phi)
        (Icc (chi.pts ⟨j, Nat.lt_succ_of_le (hjk.trans hk)⟩)
             (chi.pts ⟨k, Nat.lt_succ_of_le hk⟩)) ≤
      eVariationOn F
        (Icc (chi.pts ⟨j, Nat.lt_succ_of_le (hjk.trans hk)⟩)
             (chi.pts ⟨k, Nat.lt_succ_of_le hk⟩)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  induction d with
  | zero =>
      simp [eVariationOn.subsingleton]
  | succ d ih =>
      set p0 := chi.pts ⟨j, Nat.lt_succ_of_le (by omega)⟩
      let p1 := chi.pts ⟨j + d, Nat.lt_succ_of_le (by omega)⟩
      set p2 := chi.pts ⟨j + (d + 1), Nat.lt_succ_of_le hk⟩
      have hp01 : p0 ≤ p1 := chi.strictMono.monotone (Fin.mk_le_mk.mpr (by omega))
      have hp12 : p1 ≤ p2 := chi.strictMono.monotone (Fin.mk_le_mk.mpr (by omega))
      have hsplit_c : eVariationOn (chainFunc chi phi) (Icc p0 p2) =
          eVariationOn (chainFunc chi phi) (Icc p0 p1) +
            eVariationOn (chainFunc chi phi) (Icc p1 p2) := by
        simpa using
          (eVariationOn.Icc_add_Icc (s := univ) (chainFunc chi phi) hp01 hp12 trivial).symm
      have hsplit_F : eVariationOn F (Icc p0 p2) =
          eVariationOn F (Icc p0 p1) + eVariationOn F (Icc p1 p2) := by
        simpa using (eVariationOn.Icc_add_Icc (s := univ) F hp01 hp12 trivial).symm
      rw [hsplit_c, hsplit_F]
      refine add_le_add (ih (by omega) (by omega)) ?_
      let m : Fin chi.n := ⟨j + d, by omega⟩
      have hm_step : eVariationOn (chainFunc chi phi) (Icc p1 p2) ≤
          edist (phi m.succ) (phi m.castSucc) :=
        eVariationOn_chainFunc_step chi phi m
      have hp_pair := (isMetricChain_iff.mp hchain).2 m
      have hdist_le : dist (phi m.succ) (phi m.castSucc) ≤
          dist (F (chi.pts m.succ)) (F (chi.pts m.castSucc)) := by
        rw [dist_comm (phi m.succ), dist_comm (F (chi.pts m.succ)),
          TopologicalSpace.NonemptyCompacts.dist_eq]
        exact dist_le_hausdorffDist_of_mem_metricPairs hp_pair
      have hedist_le : edist (phi m.succ) (phi m.castSucc) ≤
          edist (F p2) (F p1) := by
        rw [edist_dist, edist_dist]
        exact ENNReal.ofReal_le_ofReal hdist_le
      exact hm_step.trans (hedist_le.trans
        (eVariationOn.edist_le F ⟨hp12, le_rfl⟩ ⟨le_rfl, hp12⟩))

/-- Core right-tail variation bound for a chain function: for $x_j \le \beta \le b$,
$V_{x_j}^\beta(c_{\chi, \phi}) \le v_F(\beta) - v_F(x_j)$. -/
lemma totalVar_chainFunc_right_le {F : ℝ → NonemptyCompacts E} {a b : ℝ}
    (hFb : BoundedVariationOn F (Icc a b)) (chi : Partition a b) {phi : Fin (chi.n + 1) → E}
    (hchain : isMetricChain (fun i ↦ F (chi.pts i)) phi)
    {j : Fin (chi.n + 1)} {beta : ℝ} (hjbeta : chi.pts j ≤ beta) (hbeta : beta ≤ b) :
    totalVar (chainFunc chi phi) (chi.pts j) beta ≤
      varFunc F a b beta - varFunc F a b (chi.pts j) := by
  have hj_ge_a : a ≤ chi.pts j := by
    have h0 := chi.strictMono.monotone (Fin.zero_le j)
    rwa [chi.left_eq] at h0
  have hset_ne : (Finset.univ.filter fun m : Fin (chi.n + 1) ↦ chi.pts m ≤ beta).Nonempty :=
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjbeta⟩⟩
  let imax := (Finset.univ.filter fun m : Fin (chi.n + 1) ↦ chi.pts m ≤ beta).max' hset_ne
  have himax_le : chi.pts imax ≤ beta :=
    (Finset.mem_filter.mp (Finset.max'_mem _ hset_ne)).2
  have hj_le_imax : j ≤ imax :=
    Finset.le_max' _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjbeta⟩)
  have hc_const : eVariationOn (chainFunc chi phi) (Icc (chi.pts imax) beta) = 0 := by
    apply eVariationOn.constant_on
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hv : ∀ z ∈ Icc (chi.pts imax) beta, chainFunc chi phi z = phi imax := by
      intro z hz
      rcases eq_or_lt_of_le himax_le with heq | hlt
      · rw [le_antisymm (hz.2.trans_eq heq.symm) hz.1, chainFunc_pts]
      · have himax_lt_last : imax < Fin.last chi.n := by
          by_contra hge
          have heq_last : imax = Fin.last chi.n := le_antisymm (Fin.le_last _) (not_lt.mp hge)
          rw [heq_last, chi.right_eq] at hlt
          linarith
        let idx : Fin chi.n := ⟨imax.1, Fin.lt_def.mp himax_lt_last⟩
        have hz_lt_succ : z < chi.pts idx.succ := by
          by_contra hge
          have hmem : idx.succ ∈ Finset.univ.filter fun m : Fin (chi.n + 1) ↦ chi.pts m ≤ beta :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (not_lt.mp hge).trans hz.2⟩
          have hle_max := Finset.le_max' _ idx.succ hmem
          have : idx.succ.1 ≤ imax.1 := Fin.le_iff_val_le_val.mp hle_max
          dsimp [idx] at this; omega
        exact chainFunc_of_mem_Ico chi phi idx ⟨hz.1, hz_lt_succ⟩
    rw [hv x hx, hv y hy]
  have hsplit_c : eVariationOn (chainFunc chi phi) (Icc (chi.pts j) beta) =
      eVariationOn (chainFunc chi phi) (Icc (chi.pts j) (chi.pts imax)) +
        eVariationOn (chainFunc chi phi) (Icc (chi.pts imax) beta) := by
    simpa using (eVariationOn.Icc_add_Icc (s := univ) (chainFunc chi phi)
      (chi.strictMono.monotone hj_le_imax) himax_le trivial).symm
  rw [totalVar_def, hsplit_c, hc_const, add_zero,
    varFunc_sub_eq_totalVar hFb hj_ge_a hjbeta hbeta, totalVar_def]
  exact ENNReal.toReal_mono (hFb.mono (Icc_subset_Icc hj_ge_a hbeta))
    ((eVariationOn_chainFunc_Icc_le chi hchain (Fin.le_iff_val_le_val.mp hj_le_imax)
      (Nat.le_of_lt_succ imax.2)).trans
      (eVariationOn.mono F (Icc_subset_Icc le_rfl himax_le)))

/-- Core left-tail variation bound for a chain function: for $a \le \alpha < x_j \le b$, there is a
grid node $x_r \le \alpha$ with $\alpha - \lvert \chi \rvert < x_r$ such that
$V_\alpha^{x_j}(c_{\chi, \phi}) \le v_F(x_j) - v_F(x_r)$. -/
lemma exists_grid_left_bound {F : ℝ → NonemptyCompacts E} {a b : ℝ}
    (hFb : BoundedVariationOn F (Icc a b)) (chi : Partition a b) {phi : Fin (chi.n + 1) → E}
    (hchain : isMetricChain (fun i ↦ F (chi.pts i)) phi)
    {j : Fin (chi.n + 1)} {alpha : ℝ} (halpha : a ≤ alpha) (halt : alpha < chi.pts j) :
    ∃ r : Fin (chi.n + 1),
      a ≤ chi.pts r ∧ chi.pts r ≤ alpha ∧ alpha - mesh chi < chi.pts r ∧
      totalVar (chainFunc chi phi) alpha (chi.pts j) ≤
        varFunc F a b (chi.pts j) - varFunc F a b (chi.pts r) := by
  have hj_le_b : chi.pts j ≤ b := by
    have h1 := chi.strictMono.monotone (Fin.le_last j)
    rwa [chi.right_eq] at h1
  have hset_ne : (Finset.univ.filter fun m : Fin (chi.n + 1) ↦ chi.pts m ≤ alpha).Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by rw [chi.left_eq]; exact halpha⟩⟩
  let r := (Finset.univ.filter fun m : Fin (chi.n + 1) ↦ chi.pts m ≤ alpha).max' hset_ne
  have hr_le : chi.pts r ≤ alpha :=
    (Finset.mem_filter.mp (Finset.max'_mem _ hset_ne)).2
  have hr_ge_a : a ≤ chi.pts r := by
    have h0 := chi.strictMono.monotone (Fin.zero_le r)
    rwa [chi.left_eq] at h0
  have hr_lt_j : r < j := by
    by_contra hge
    linarith [chi.strictMono.monotone (not_lt.mp hge), hr_le, halt]
  let idx : Fin chi.n := ⟨r.1, Fin.lt_def.mp (hr_lt_j.trans_le (Fin.le_last j))⟩
  have halpha_lt_succ : alpha < chi.pts idx.succ := by
    by_contra hge
    have hmem : idx.succ ∈ Finset.univ.filter fun m : Fin (chi.n + 1) ↦ chi.pts m ≤ alpha :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hge⟩
    have hle_max := Finset.le_max' _ idx.succ hmem
    have : idx.succ.1 ≤ r.1 := Fin.le_iff_val_le_val.mp hle_max
    dsimp [idx] at this; omega
  have hmesh_ge : chi.pts idx.succ - chi.pts r ≤ mesh chi :=
    Finset.le_sup' (fun i : Fin chi.n ↦ chi.pts i.succ - chi.pts i.castSucc) (Finset.mem_univ idx)
  have hc_const : eVariationOn (chainFunc chi phi) (Icc (chi.pts r) alpha) = 0 := by
    apply eVariationOn.constant_on
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hv : ∀ z ∈ Icc (chi.pts r) alpha, chainFunc chi phi z = phi r := fun z hz ↦
      chainFunc_of_mem_Ico chi phi idx ⟨hz.1, hz.2.trans_lt halpha_lt_succ⟩
    rw [hv x hx, hv y hy]
  refine ⟨r, hr_ge_a, hr_le, by linarith, ?_⟩
  have hsplit : eVariationOn (chainFunc chi phi) (Icc (chi.pts r) (chi.pts j)) =
      eVariationOn (chainFunc chi phi) (Icc (chi.pts r) alpha) +
        eVariationOn (chainFunc chi phi) (Icc alpha (chi.pts j)) := by
    simpa using
      (eVariationOn.Icc_add_Icc (s := univ) (chainFunc chi phi) hr_le halt.le trivial).symm
  rw [hc_const, zero_add] at hsplit
  rw [totalVar_def, ← hsplit, varFunc_sub_eq_totalVar hFb hr_ge_a (hr_le.trans halt.le) hj_le_b,
    totalVar_def]
  exact ENNReal.toReal_mono (hFb.mono (Icc_subset_Icc hr_ge_a hj_le_b))
    ((eVariationOn_chainFunc_Icc_le chi hchain (Fin.le_iff_val_le_val.mp hr_lt_j.le)
      (Nat.le_of_lt_succ j.2)).trans
      (eVariationOn.mono F (Icc_subset_Icc le_rfl le_rfl)))

/-- Right subinterval variation bound for a chain function (`Lemma_Var(chain)` (i)):
if $a \le \alpha < x_j \le \beta \le b$ with $x_j = \chi.\mathrm{pts}\, j$, then
$V_{x_j}^\beta(c_{\chi, \phi}) \le \varpi^+(v_F, \alpha, \beta - \alpha)$. -/
theorem lemma_var_chain_right {F : ℝ → NonemptyCompacts E} {a b : ℝ} (hF : IsInClassF F a b)
    (chi : Partition a b) {phi : Fin (chi.n + 1) → E}
    (hchain : isMetricChain (fun i ↦ F (chi.pts i)) phi)
    {j : Fin (chi.n + 1)} {alpha beta : ℝ}
    (halpha : a ≤ alpha) (halt : alpha < chi.pts j)
    (hjbeta : chi.pts j ≤ beta) (hbeta : beta ≤ b) :
    totalVar (chainFunc chi phi) (chi.pts j) beta ≤
      rightQuasiMod (varFunc F a b) a b alpha (beta - alpha) := by
  have hab : a ≤ b := hF.1.le
  have hFb : BoundedVariationOn F (Icc a b) := hF.2.1
  have hv_bv : BoundedVariationOn (varFunc F a b) (Icc a b) := boundedVariationOn_varFunc hFb hab
  have hvar_c_le := totalVar_chainFunc_right_le hFb chi hchain hjbeta hbeta
  have hv_alpha_le : rightLimOn (varFunc F a b) alpha ≤ varFunc F a b (chi.pts j) := by
    have hlim := tendsto_rightLimOn hv_bv ⟨halpha, halt.trans_le (hjbeta.trans hbeta)⟩
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT halt] with t ht
    have h0 := chi.strictMono.monotone (Fin.zero_le j)
    rw [chi.left_eq] at h0
    exact varFunc_monotoneOn hFb hab
      ⟨halpha.trans ht.1.le, ht.2.le.trans (hjbeta.trans hbeta)⟩
      ⟨h0, hjbeta.trans hbeta⟩ ht.2.le
  have hbeta_mem : beta ∈ Ioc alpha (alpha + (beta - alpha)) ∩ Icc a b :=
    ⟨⟨halt.trans_le hjbeta, by linarith⟩, ⟨halpha.trans (halt.le.trans hjbeta), hbeta⟩⟩
  have hbdd_q : BddAbove {d : ℝ | ∃ x ∈ Ioc alpha (alpha + (beta - alpha)) ∩ Icc a b,
      dist (rightLimOn (varFunc F a b) alpha) (varFunc F a b x) = d} := by
    refine ⟨|rightLimOn (varFunc F a b) alpha| + totalVar F a b, ?_⟩
    rintro _ ⟨x, hxmem, rfl⟩
    have hv_nonneg : 0 ≤ varFunc F a b x := by
      rw [varFunc_def, variationOnFromTo.eq_of_le _ _ hxmem.2.1]
      exact ENNReal.toReal_nonneg
    have hv_le : varFunc F a b x ≤ totalVar F a b := by
      rw [varFunc_def, totalVar_def, variationOnFromTo.eq_of_le _ _ hxmem.2.1]
      exact ENNReal.toReal_mono hFb (eVariationOn.mono _ inter_subset_left)
    rw [Real.dist_eq]
    calc
      |rightLimOn (varFunc F a b) alpha - varFunc F a b x| ≤
          |rightLimOn (varFunc F a b) alpha| + |varFunc F a b x| := abs_sub _ _
      _ ≤ |rightLimOn (varFunc F a b) alpha| + totalVar F a b := by
        rw [abs_of_nonneg hv_nonneg]; linarith
  have hdist_le : varFunc F a b beta - varFunc F a b (chi.pts j) ≤
      dist (rightLimOn (varFunc F a b) alpha) (varFunc F a b beta) := by
    rw [Real.dist_eq, abs_sub_comm]
    exact (sub_le_sub_left hv_alpha_le _).trans (le_abs_self _)
  exact hvar_c_le.trans (hdist_le.trans (le_csSup hbdd_q ⟨beta, hbeta_mem, rfl⟩))

/-- Left subinterval variation bound for a chain function (`Lemma_Var(chain)` (ii)):
if $a \le \alpha \le x_j < \beta \le b$ with $x_j = \chi.\mathrm{pts}\, j$, then
$V_\alpha^{x_j}(c_{\chi, \phi}) \le \varpi^-(v_F, \beta, \beta - \alpha + \lvert \chi \rvert)$. -/
theorem lemma_var_chain_left {F : ℝ → NonemptyCompacts E} {a b : ℝ} (hF : IsInClassF F a b)
    (chi : Partition a b) {phi : Fin (chi.n + 1) → E}
    (hchain : isMetricChain (fun i ↦ F (chi.pts i)) phi)
    {j : Fin (chi.n + 1)} {alpha beta : ℝ}
    (halpha : a ≤ alpha) (halphaj : alpha ≤ chi.pts j)
    (hjbeta : chi.pts j < beta) (hbeta : beta ≤ b) :
    totalVar (chainFunc chi phi) alpha (chi.pts j) ≤
      leftQuasiMod (varFunc F a b) a b beta (beta - alpha + mesh chi) := by
  have hab : a ≤ b := hF.1.le
  have hFb : BoundedVariationOn F (Icc a b) := hF.2.1
  have hv_bv : BoundedVariationOn (varFunc F a b) (Icc a b) := boundedVariationOn_varFunc hFb hab
  have hbdd_q : BddAbove {d : ℝ | ∃ x ∈ Ico (beta - (beta - alpha + mesh chi)) beta ∩ Icc a b,
      dist (leftLimOn (varFunc F a b) beta) (varFunc F a b x) = d} := by
    refine ⟨|leftLimOn (varFunc F a b) beta| + totalVar F a b, ?_⟩
    rintro _ ⟨x, hxmem, rfl⟩
    have hv_nonneg : 0 ≤ varFunc F a b x := by
      rw [varFunc_def, variationOnFromTo.eq_of_le _ _ hxmem.2.1]
      exact ENNReal.toReal_nonneg
    have hv_le : varFunc F a b x ≤ totalVar F a b := by
      rw [varFunc_def, totalVar_def, variationOnFromTo.eq_of_le _ _ hxmem.2.1]
      exact ENNReal.toReal_mono hFb (eVariationOn.mono _ inter_subset_left)
    rw [Real.dist_eq]
    calc
      |leftLimOn (varFunc F a b) beta - varFunc F a b x| ≤
          |leftLimOn (varFunc F a b) beta| + |varFunc F a b x| := abs_sub _ _
      _ ≤ |leftLimOn (varFunc F a b) beta| + totalVar F a b := by
        rw [abs_of_nonneg hv_nonneg]; linarith
  have hbeta_Ioc : beta ∈ Ioc a b := ⟨lt_of_le_of_lt (halpha.trans halphaj) hjbeta, hbeta⟩
  have hv_le_beta : varFunc F a b (chi.pts j) ≤ leftLimOn (varFunc F a b) beta := by
    have hlim := tendsto_leftLimOn hv_bv hbeta_Ioc
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT hjbeta] with t ht
    have h0 := chi.strictMono.monotone (Fin.zero_le j)
    rw [chi.left_eq] at h0
    exact varFunc_monotoneOn hFb hab
      ⟨h0, hjbeta.le.trans hbeta⟩
      ⟨halpha.trans (halphaj.trans ht.1.le), ht.2.le.trans hbeta⟩ ht.1.le
  rcases eq_or_lt_of_le halphaj with heq | halt
  · rw [← heq, totalVar_def, eVariationOn.subsingleton _ (Set.subsingleton_Icc_of_ge le_rfl),
      ENNReal.toReal_zero]
    have hmesh_nonneg : 0 ≤ mesh chi :=
      le_trans (sub_nonneg.mpr (chi.strictMono.monotone (Fin.castSucc_le_succ _)))
        (Finset.le_sup' (fun i : Fin chi.n ↦ chi.pts i.succ - chi.pts i.castSucc)
          (Finset.mem_univ ⟨0, chi.n_pos⟩))
    have hxj_mem : alpha ∈ Ico (beta - (beta - alpha + mesh chi)) beta ∩ Icc a b :=
      ⟨⟨by linarith, heq ▸ hjbeta⟩, ⟨halpha, (heq ▸ hjbeta).le.trans hbeta⟩⟩
    exact dist_nonneg.trans (le_csSup hbdd_q ⟨alpha, hxj_mem, rfl⟩)
  · obtain ⟨r, hr_ge_a, hr_le, hr_gt, hvar_c_le⟩ :=
      exists_grid_left_bound hFb chi hchain halpha halt
    have hr_mem : chi.pts r ∈ Ico (beta - (beta - alpha + mesh chi)) beta ∩ Icc a b :=
      ⟨⟨by linarith, hr_le.trans_lt (halt.trans hjbeta)⟩, ⟨hr_ge_a, hr_le.trans (halt.le.trans
        (hjbeta.le.trans hbeta))⟩⟩
    have hdist_le : varFunc F a b (chi.pts j) - varFunc F a b (chi.pts r) ≤
        dist (leftLimOn (varFunc F a b) beta) (varFunc F a b (chi.pts r)) := by
      rw [Real.dist_eq]
      exact (sub_le_sub_right hv_le_beta _).trans (le_abs_self _)
    exact hvar_c_le.trans (hdist_le.trans (le_csSup hbdd_q ⟨chi.pts r, hr_mem, rfl⟩))

end ChainVariation

/-! ### Inheritance of Variation, Supremum Norm, and Local Moduli by Metric Selections -/

section SelectionRegularity

variable {E : Type*} [NormedAddCommGroup E]

/-- Inheritance of variation and supremum norm by metric selections
(`Result_MetrSel_InheritVariation`): if $F \in \mathcal{F}[a, b]$ and $s \in \mathcal{S}(F)$, then
$s \in \mathrm{BV}[a, b]$, $V_a^b(s) \le V_a^b(F)$, and $\|s\|_\infty \le \|F\|_\infty$. -/
theorem result_metrSel_inheritVariation {F : ℝ → NonemptyCompacts E} {a b : ℝ}
    (hF : IsInClassF F a b) {s : ℝ → E} (hs : IsMetricSelection F a b s) :
    BoundedVariationOn s (Icc a b) ∧ totalVar s a b ≤ totalVar F a b ∧
      sSup {r : ℝ | ∃ x ∈ Icc a b, ‖s x‖ = r} ≤ svfSupNorm F a b := by
  obtain ⟨hsel, chi, phi, hchain, -, hconv⟩ := isMetricSelection_iff.mp hs
  have hevar_le : eVariationOn s (Icc a b) ≤ eVariationOn F (Icc a b) := by
    refine (TauCeti.eVariationOn_le_liminf_of_eventually_le
      (u := fun _ ↦ eVariationOn F (Icc a b)) ?_ hconv).trans_eq
      (liminf_const (eVariationOn F (Icc a b)))
    refine Eventually.of_forall fun k ↦ ?_
    have h0 := (chi k).left_eq
    have hn := (chi k).right_eq
    have hstep := eVariationOn_chainFunc_Icc_le (chi k) (hchain k) (Nat.zero_le (chi k).n) le_rfl
    change eVariationOn (chainFunc (chi k) (phi k))
        (Icc ((chi k).pts 0) ((chi k).pts (Fin.last (chi k).n))) ≤
      eVariationOn F (Icc ((chi k).pts 0) ((chi k).pts (Fin.last (chi k).n))) at hstep
    rwa [h0, hn] at hstep
  have hbv_s : BoundedVariationOn s (Icc a b) := ne_top_of_le_ne_top hF.2.1 hevar_le
  have htvar_le : totalVar s a b ≤ totalVar F a b := by
    rw [totalVar_def, totalVar_def]
    exact ENNReal.toReal_mono hF.2.1 hevar_le
  have hsup_le : sSup {r : ℝ | ∃ x ∈ Icc a b, ‖s x‖ = r} ≤ svfSupNorm F a b := by
    rw [svfSupNorm_def]
    let z0 : NonemptyCompacts E := ⟨⟨{0}, isCompact_singleton⟩, singleton_nonempty 0⟩
    have hbdd_F : BddAbove {r : ℝ | ∃ x ∈ Icc a b, setNorm (F x) = r} := by
      refine ⟨setNorm (F a) + totalVar F a b, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      rw [setNorm_def, setNorm_def]
      change Metric.hausdorffDist (F x : Set E) (z0 : Set E) ≤
        Metric.hausdorffDist (F a : Set E) (z0 : Set E) + totalVar F a b
      rw [← TopologicalSpace.NonemptyCompacts.dist_eq, ← TopologicalSpace.NonemptyCompacts.dist_eq]
      have htri : dist (F x) z0 ≤ dist (F x) (F a) + dist (F a) z0 := dist_triangle _ _ _
      have hdist_Fa : dist (F x) (F a) ≤ totalVar F a b := by
        rw [dist_comm, totalVar_def, dist_edist]
        exact ENNReal.toReal_mono hF.2.1 (eVariationOn.edist_le F ⟨le_rfl, hF.1.le⟩ hx)
      linarith
    refine csSup_le ⟨‖s a‖, a, ⟨le_rfl, hF.1.le⟩, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    have hnorm_le : ‖s x‖ ≤ setNorm (F x) := by
      rw [setNorm_def]
      have hsx_mem : s x ∈ (F x : Set E) := (isSelection_iff.mp hsel) x hx
      have hfin : Metric.hausdorffEDist (F x : Set E) {0} ≠ ⊤ :=
        Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
          (F x).nonempty (singleton_nonempty 0) (F x).isCompact.isBounded
          isCompact_singleton.isBounded
      calc
        ‖s x‖ = dist (s x) 0 := (dist_zero_right _).symm
        _ = Metric.infDist (s x) {0} := Metric.infDist_singleton.symm
        _ ≤ Metric.hausdorffDist (F x : Set E) {0} :=
          Metric.infDist_le_hausdorffDist_of_mem hsx_mem hfin
    exact hnorm_le.trans (le_csSup hbdd_F ⟨x, hx, rfl⟩)
  exact ⟨hbv_s, htvar_le, hsup_le⟩

/-- Domination of the local modulus of continuity of a metric selection $s \in \mathcal{S}(F)$ by
that of the cumulative variation function $v_F$ (`Result_LocModuli_s<=LocModuli_v_F`):
$\omega(s, x^*, \delta) \le \omega(v_F, x^*, 2\delta)$ for all $x^* \in [a, b]$ and $\delta > 0$. -/
theorem result_locModuli_le_varFunc {F : ℝ → NonemptyCompacts E} {a b xstar delta : ℝ}
    (hF : IsInClassF F a b) {s : ℝ → E} (hs : IsMetricSelection F a b s)
    (hxstar : xstar ∈ Icc a b) (hdelta : 0 < delta) :
    localMod s a b xstar delta ≤ localMod (varFunc F a b) a b xstar (2 * delta) := by
  have hab : a ≤ b := hF.1.le
  have hFb : BoundedVariationOn F (Icc a b) := hF.2.1
  have hv_bv : BoundedVariationOn (varFunc F a b) (Icc a b) := boundedVariationOn_varFunc hFb hab
  have hne_s : {d : ℝ | ∃ x1 ∈ Icc (xstar - delta / 2) (xstar + delta / 2) ∩ Icc a b,
      ∃ x2 ∈ Icc (xstar - delta / 2) (xstar + delta / 2) ∩ Icc a b,
        dist (s x1) (s x2) = d}.Nonempty :=
    ⟨0, xstar, ⟨⟨by linarith, by linarith⟩, hxstar⟩,
      xstar, ⟨⟨by linarith, by linarith⟩, hxstar⟩, dist_self _⟩
  have hbdd_v : BddAbove {d : ℝ |
      ∃ x1 ∈ Icc (xstar - (2 * delta) / 2) (xstar + (2 * delta) / 2) ∩ Icc a b,
      ∃ x2 ∈ Icc (xstar - (2 * delta) / 2) (xstar + (2 * delta) / 2) ∩ Icc a b,
        dist (varFunc F a b x1) (varFunc F a b x2) = d} := by
    refine ⟨totalVar F a b, ?_⟩
    rintro _ ⟨x1, hx1, x2, hx2, rfl⟩
    rw [varFunc_def, varFunc_def, totalVar_def, Real.dist_eq,
      variationOnFromTo.sub_right hFb.locallyBoundedVariationOn ⟨le_rfl, hab⟩ hx1.2 hx2.2]
    exact variationOnFromTo.abs_le_eVariationOn hFb
  have h2d : 2 * delta / 2 = delta := by ring
  have h0_le : 0 ≤ localMod (varFunc F a b) a b xstar (2 * delta) := by
    rw [localMod_def]
    exact dist_nonneg.trans (le_csSup hbdd_v
      ⟨xstar, ⟨⟨by linarith [h2d], by linarith [h2d]⟩, hxstar⟩,
        xstar, ⟨⟨by linarith [h2d], by linarith [h2d]⟩, hxstar⟩, rfl⟩)
  refine csSup_le hne_s ?_
  rintro _ ⟨x1, hx1, x2, hx2, rfl⟩
  wlog hx12 : x1 ≤ x2 generalizing x1 x2 hx1 hx2
  · rw [dist_comm]
    exact this x2 hx2 x1 hx1 (le_of_not_ge hx12)
  rcases eq_or_lt_of_le hx12 with rfl | hlt12
  · simpa only [dist_self] using h0_le
  obtain ⟨-, chi, phi, hchain, hmesh, hconv⟩ := isMetricSelection_iff.mp hs
  refine le_of_forall_pos_le_add fun eps heps ↦ ?_
  have hev_mesh : ∀ᶠ k in atTop, mesh (chi k) < min (delta / 2) (x2 - x1) := by
    filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp hmesh
      (min (delta / 2) (x2 - x1)) (lt_min (by positivity) (sub_pos.mpr hlt12)))] with k hk
    have hmesh_nonneg : 0 ≤ mesh (chi k) :=
      le_trans (sub_nonneg.mpr ((chi k).strictMono.monotone (Fin.castSucc_le_succ _)))
        (Finset.le_sup' (fun i : Fin (chi k).n ↦ (chi k).pts i.succ - (chi k).pts i.castSucc)
          (Finset.mem_univ ⟨0, (chi k).n_pos⟩))
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hmesh_nonneg] at hk
  have hev_x1 : ∀ᶠ k in atTop, dist (chainFunc (chi k) (phi k) x1) (s x1) < eps / 2 :=
    eventually_atTop.mpr (Metric.tendsto_atTop.mp (hconv x1 hx1.2) (eps / 2) (by positivity))
  have hev_x2 : ∀ᶠ k in atTop, dist (chainFunc (chi k) (phi k) x2) (s x2) < eps / 2 :=
    eventually_atTop.mpr (Metric.tendsto_atTop.mp (hconv x2 hx2.2) (eps / 2) (by positivity))
  obtain ⟨k, hk_mesh, hk_x1, hk_x2⟩ := (hev_mesh.and (hev_x1.and hev_x2)).exists
  have hk_mesh_delta : mesh (chi k) < delta / 2 := lt_of_lt_of_le hk_mesh (min_le_left _ _)
  have hk_mesh_diff : mesh (chi k) < x2 - x1 := lt_of_lt_of_le hk_mesh (min_le_right _ _)
  let ck := chainFunc (chi k) (phi k)
  have hck_bv : BoundedVariationOn ck (Icc a b) := by
    have h0 := (chi k).left_eq
    have hn := (chi k).right_eq
    have hstep := eVariationOn_chainFunc_Icc_le (chi k) (hchain k) (Nat.zero_le (chi k).n) le_rfl
    change eVariationOn ck (Icc ((chi k).pts 0) ((chi k).pts (Fin.last (chi k).n))) ≤
      eVariationOn F (Icc ((chi k).pts 0) ((chi k).pts (Fin.last (chi k).n))) at hstep
    rw [h0, hn] at hstep
    exact ne_top_of_le_ne_top hFb hstep
  have hset_ge : (Finset.univ.filter fun m : Fin ((chi k).n + 1) ↦ x1 ≤ (chi k).pts m).Nonempty :=
    ⟨Fin.last (chi k).n, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (chi k).right_eq.symm ▸ (hx12.trans hx2.2.2)⟩⟩
  let j := (Finset.univ.filter fun m : Fin ((chi k).n + 1) ↦ x1 ≤ (chi k).pts m).min' hset_ge
  have hx1_le_xj : x1 ≤ (chi k).pts j :=
    (Finset.mem_filter.mp (Finset.min'_mem _ hset_ge)).2
  have hxj_le_x2 : (chi k).pts j ≤ x2 := by
    rcases eq_or_ne j 0 with hj0 | hj_ne
    · rw [hj0, (chi k).left_eq]
      exact hx2.2.1
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.val_ne_of_ne hj_ne)
      let idx : Fin (chi k).n := ⟨m, by omega⟩
      have hidx_succ : idx.succ = j := Fin.ext hm.symm
      have hcast_lt : (chi k).pts idx.castSucc < x1 := by
        by_contra hge
        have hmem : idx.castSucc ∈ Finset.univ.filter
            fun q : Fin ((chi k).n + 1) ↦ x1 ≤ (chi k).pts q :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hge⟩
        have hmin := Finset.min'_le _ idx.castSucc hmem
        have : j.1 ≤ idx.castSucc.1 := Fin.le_iff_val_le_val.mp hmin
        dsimp [idx] at this; omega
      have hmesh_idx : (chi k).pts idx.succ - (chi k).pts idx.castSucc ≤ mesh (chi k) :=
        Finset.le_sup' (fun i : Fin (chi k).n ↦ (chi k).pts i.succ - (chi k).pts i.castSucc)
          (Finset.mem_univ idx)
      rw [← hidx_succ]
      linarith
  have hright_bound : dist (ck ((chi k).pts j)) (ck x2) ≤
      varFunc F a b x2 - varFunc F a b ((chi k).pts j) := by
    have h1 : dist (ck ((chi k).pts j)) (ck x2) ≤ totalVar ck ((chi k).pts j) x2 := by
      rw [totalVar_def, dist_edist]
      exact ENNReal.toReal_mono (hck_bv.mono (Icc_subset_Icc (hx1.2.1.trans hx1_le_xj) hx2.2.2))
        (eVariationOn.edist_le ck ⟨le_rfl, hxj_le_x2⟩ ⟨hxj_le_x2, le_rfl⟩)
    exact h1.trans (totalVar_chainFunc_right_le hFb (chi k) (hchain k) hxj_le_x2 hx2.2.2)
  have hleft_bound : ∃ r : Fin ((chi k).n + 1),
      a ≤ (chi k).pts r ∧ (chi k).pts r ≤ x1 ∧ x1 - mesh (chi k) < (chi k).pts r ∧
      dist (ck x1) (ck ((chi k).pts j)) ≤
        varFunc F a b ((chi k).pts j) - varFunc F a b ((chi k).pts r) := by
    rcases eq_or_lt_of_le hx1_le_xj with heq | hlt_xj
    · refine ⟨j, hx1.2.1.trans hx1_le_xj, heq.ge, ?_, ?_⟩
      · have hmesh_pos : 0 < mesh (chi k) :=
          lt_of_lt_of_le (sub_pos.mpr ((chi k).strictMono (Fin.castSucc_lt_succ)))
            (Finset.le_sup' (fun i : Fin (chi k).n ↦ (chi k).pts i.succ - (chi k).pts i.castSucc)
              (Finset.mem_univ ⟨0, (chi k).n_pos⟩))
        linarith
      · rw [heq, dist_self, sub_self]
    · obtain ⟨r, hr_ge_a, hr_le, hr_gt, hvar_l⟩ :=
        exists_grid_left_bound hFb (chi k) (hchain k) hx1.2.1 hlt_xj
      refine ⟨r, hr_ge_a, hr_le, hr_gt, ?_⟩
      have h1 : dist (ck x1) (ck ((chi k).pts j)) ≤ totalVar ck x1 ((chi k).pts j) := by
        rw [totalVar_def, dist_edist]
        exact ENNReal.toReal_mono (hck_bv.mono (Icc_subset_Icc hx1.2.1 (hxj_le_x2.trans hx2.2.2)))
          (eVariationOn.edist_le ck ⟨le_rfl, hlt_xj.le⟩ ⟨hlt_xj.le, le_rfl⟩)
      exact h1.trans hvar_l
  obtain ⟨r, hr_ge_a, hr_le, hr_gt, hleft_le⟩ := hleft_bound
  have hr_mem : (chi k).pts r ∈
      Icc (xstar - (2 * delta) / 2) (xstar + (2 * delta) / 2) ∩ Icc a b :=
    ⟨⟨by linarith [hx1.1.1], by linarith [hx1.1.2]⟩,
      ⟨hr_ge_a, hr_le.trans (hx12.trans hx2.2.2)⟩⟩
  have hx2_mem : x2 ∈
      Icc (xstar - (2 * delta) / 2) (xstar + (2 * delta) / 2) ∩ Icc a b :=
    ⟨⟨by linarith [hx2.1.1], by linarith [hx2.1.2]⟩, hx2.2⟩
  have hv_tele : varFunc F a b x2 - varFunc F a b ((chi k).pts r) ≤
      localMod (varFunc F a b) a b xstar (2 * delta) := by
    have hdist_v : varFunc F a b x2 - varFunc F a b ((chi k).pts r) =
        dist (varFunc F a b ((chi k).pts r)) (varFunc F a b x2) := by
      rw [Real.dist_eq, abs_sub_comm]
      exact (abs_of_nonneg (sub_nonneg.mpr
        (varFunc_monotoneOn hFb hab hr_mem.2 hx2.2 (hr_le.trans hx12)))).symm
    rw [hdist_v]
    exact le_csSup hbdd_v ⟨(chi k).pts r, hr_mem, x2, hx2_mem, rfl⟩
  have htri1 : dist (s x1) (s x2) ≤
      dist (s x1) (ck x1) + (dist (ck x1) (ck ((chi k).pts j)) +
        (dist (ck ((chi k).pts j)) (ck x2) + dist (ck x2) (s x2))) :=
    (dist_triangle _ _ _).trans (add_le_add le_rfl
      ((dist_triangle _ _ _).trans (add_le_add le_rfl (dist_triangle _ _ _))))
  rw [dist_comm (s x1) (ck x1)] at htri1
  linarith

end SelectionRegularity

end Papers.arxiv_2304_12375
