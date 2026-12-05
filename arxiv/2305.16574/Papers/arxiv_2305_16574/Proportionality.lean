module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulio Camillo, Víctor H. Cervantes,
   "Measures of contextuality in cyclic systems and the negative probabilities measure CNT3",
   arXiv:2305.16574 (v1), https://arxiv.org/abs/2305.16574v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16574.Consistification
public import Papers.arxiv_2305_16574.PyramidReduction

/-!
# Proportionality Between $\mathrm{CNT}_3$ and $\mathrm{CNTF}$ in Cyclic Systems

Single-negative-component `CNT3` optimal quasi-couplings (Lemma 2.1), construction of equidistant
`CNTF` optimal defective couplings at distance $n\,\mathrm{CNT}_3$ via the guarded `y`-to-`z`
reduction (Lemma 2.2), identity $\Vert \mathbf{y}^* - \mathbf{z}^* \Vert_1 = \mathrm{CNTF} +
\mathrm{CNT}_3$ (Lemma 2.3), main proportionality theorem $\mathrm{CNTF}(\mathcal{R}_n) =
(n - 1)\,\mathrm{CNT}_3(\mathcal{R}_n)$ (Theorem 2.1), non-invariance of $\mathrm{CNT}_3$
under consistification (Corollary 2.1), and noncontextuality characterizations for optimal solutions
of Section 1.2 and Section 2 of Giulio Camillo and Víctor H. Cervantes, *"Measures of contextuality
in cyclic systems and the negative probabilities measure CNT3"* (`arXiv:2305.16574v1`,
`main.tex`) under standard Lean axioms.

## Main declarations

- **Single-negative optima (Lemma 2.1)**: `IsSingleNegative`, `isSingleNegative_iff`,
  `exists_cnt3Optimal_single_neg`.
- **Equidistant `CNTF` optima and exact formula (Lemma 2.2)**:
  `IsContextual.cntf_eq_maxOddViolation`, `cntf_eq_max_zero`, `exists_cntfOptimal_of_single_neg`.
- **$\ell_1$-distance identity and proportionality (Lemma 2.3, Theorem 2.1)**:
  `l1Dist_eq_cntf_add_cnt3`, `cntf_eq_sub_one_mul_cnt3`.
- **Consistification non-invariance and optimality criteria (Corollary 2.1, Section 1.2)**:
  `cnt3_consistify`, `IsContextual.cnt3_consistify_lt`, `cnt3_consistify_ne_of_isContextual`,
  `isNoncontextual_iff_cntf_eq_zero`, `IsCNT3Optimal.nonneg_iff_isNoncontextual`,
  `IsCNTFOptimal.sum_eq_one_iff_isNoncontextual`.

## Source correspondence

- Section 1.2 (`main.tex:589-590`, `main.tex:617-618`): optimal solutions yield true probability
  measures if and only if the system is noncontextual.
- Section 2 (`\label{lem:single_neg}`,
  Theorem 2.1, and Corollary 2.1, `main.tex:693-988`).

## Formalization Notes

None beyond the Section 2 reduction fixes documented in `PyramidReduction.lean`
(`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2305_16574

open scoped BigOperators Matrix

section MainResults

/-- A quasi-coupling `y` has a single negative component if there exists `v` with `y v < 0` and
`0 ≤ y s` for all `s ≠ v`. -/
def IsSingleNegative {n : ℕ} (y : CyclicState n → ℝ) : Prop :=
  ∃ v : CyclicState n, y v < 0 ∧ ∀ s : CyclicState n, s ≠ v → 0 ≤ y s

/-- Unfolding characterization of `IsSingleNegative`. -/
@[simp]
lemma isSingleNegative_iff {n : ℕ} (y : CyclicState n → ℝ) :
    IsSingleNegative y ↔ ∃ v : CyclicState n, y v < 0 ∧ ∀ s : CyclicState n, s ≠ v → 0 ≤ y s := by
  exact Iff.rfl

/-- Every contextual cyclic system `R` admits an optimal `CNT3` quasi-coupling `y` with a single
negative component. -/
theorem exists_cnt3Optimal_single_neg {n : ℕ} [NeZero n] {R : CyclicSystem n}
    (hc : IsContextual R) :
    ∃ y : CyclicState n → ℝ, IsCNT3Optimal R y ∧ IsSingleNegative y := by
  obtain ⟨F, ⟨hF, hFmax⟩, _⟩ := hc.existsUnique_maxOddViolation
  obtain ⟨v, _, hv_card, _⟩ :=
    exists_state_compl_singleton_badEdges (mem_oddSubsets.mp hF) 0 false
  obtain ⟨w, hw_nn, hw_v, _, _, hy_opt⟩ :=
    exists_w_single_neg_of_card_badEdges hc hF hFmax v hv_card
  have hcnt_pos : 0 < cnt3 R := hc.cnt3_pos
  refine ⟨fun s ↦ w s - if s = v then cnt3 R / 2 else 0, hy_opt, v, ?_, fun s hs ↦ ?_⟩
  · simp [hw_v]; linarith
  · simp [hs, hw_nn s]

private lemma single_missing_edge_of_card {n : ℕ} [NeZero n] {S : Finset (ZMod (2 * n))}
    (hcard : S.card = 2 * n - 1) :
    ∃ e₀ : ZMod (2 * n), S = Finset.univ \ {e₀} := by
  have hc : (Finset.univ \ S).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, ZMod.card, hcard]
    have := NeZero.pos n; omega
  obtain ⟨e₀, he₀⟩ := Finset.card_eq_one.mp hc
  refine ⟨e₀, Finset.ext fun e ↦ ?_⟩
  have hmem : e ∈ Finset.univ \ S ↔ e = e₀ := by rw [he₀, Finset.mem_singleton]
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton] at hmem ⊢
  tauto

private lemma cntf_and_equidistant_z_core {n : ℕ} [NeZero n] {R : CyclicSystem n}
    (hc : IsContextual R) {y : CyclicState n → ℝ} (hy : IsCNT3Optimal R y)
    (hneg : IsSingleNegative y) :
    cntf R = maxOddViolation R ∧
      ∃ z : CyclicState n → ℝ,
        IsCNTFOptimal R z ∧ (∀ s : CyclicState n, z s ≤ |y s|) ∧
          l1Dist y z = (n : ℝ) * cnt3 R := by
  obtain ⟨hy_qc, hl1⟩ := (isCNT3Optimal_iff R y).mp hy
  obtain ⟨v, hyv, hy_nn⟩ := (isSingleNegative_iff y).mp hneg
  have hcnt_pos : 0 < cnt3 R := hc.cnt3_pos
  let α : ℝ := cnt3 R / 2
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hy_v_eq : y v = -α := by
    have hsum_neg : ∑ s : CyclicState n, max (-y s) 0 = -y v := by
      have hterm : ∀ s : CyclicState n, max (-y s) 0 = if s = v then -y v else 0 := fun s ↦ by
        by_cases hs : s = v
        · subst hs; simp [max_eq_left (by linarith : 0 ≤ -y s)]
        · simp [hs, max_eq_right (neg_nonpos.mpr (hy_nn s hs))]
      simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have h2 := hy_qc.l1Norm_sub_one_eq_two_mul_neg
    rw [hl1, hsum_neg] at h2
    dsimp [α]; linarith
  let w : CyclicState n → ℝ := fun s ↦ if s = v then 0 else y s
  have hw_nn : ∀ s, 0 ≤ w s := fun s ↦ by
    dsimp [w]; split_ifs with hs
    · exact le_rfl
    · exact hy_nn s hs
  have hw_v : w v = 0 := ite_eq_left rfl
  have hw_sum : ∑ s, w s = 1 + α := by
    have hwy : ∀ s, w s = y s + if s = v then α else 0 := fun s ↦ by
      by_cases hs : s = v
      · subst hs; simp [w, hy_v_eq]
      · simp [w, hs]
    simp only [hwy, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      hy_qc.sum_eq_one]
  have hw_full : fullIncidenceMatrix n *ᵥ w = shiftedProbVec R v := by
    have hwy : w = y + fun s ↦ if s = v then α else 0 := by
      funext s; by_cases hs : s = v
      · subst hs; simp [w, hy_v_eq]
      · simp [w, hs]
    ext r
    rw [hwy, Matrix.mulVec_add, Pi.add_apply, (isCNT3QuasiCoupling_iff R y).mp hy_qc]
    simp only [Matrix.mulVec, dotProduct, fullIncidenceMatrix_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [shiftedProbVec_apply]
    dsimp [α]; split_ifs <;> ring
  have hw_hyp : w ∈ activeAffineHyperplane R v := mem_activeAffineHyperplane.mpr ⟨hw_sum, hw_full⟩
  obtain ⟨F, ⟨hF, hFmax⟩, _⟩ := hc.existsUnique_maxOddViolation
  have hF_odd : Odd F.card := mem_oddSubsets.mp hF
  have hv_card : (badEdges F v).card = 2 * n - 1 :=
    cnt3Optimal_badEdges_of_neg hc hF hFmax hy hyv
  obtain ⟨e₀, he₀⟩ := single_missing_edge_of_card hv_card
  let t : ℕ → CyclicState n := fun k ↦
    stateWithSingleBadEdge F (e₀ + (k : ZMod (2 * n)))
      (v (cycleVertex (e₀ + (k : ZMod (2 * n)))))
  have ht_spec : ∀ k : ℕ, badEdges F (t k) = {e₀ + (k : ZMod (2 * n))} ∧
      t k (cycleVertex (e₀ + (k : ZMod (2 * n)))) =
        v (cycleVertex (e₀ + (k : ZMod (2 * n)))) :=
    fun k ↦ badEdges_stateWithSingleBadEdge hF_odd _ _
  have ht_inj : ∀ k₁ ∈ Finset.Icc 1 (2 * n - 1), ∀ k₂ ∈ Finset.Icc 1 (2 * n - 1),
      k₁ ≠ k₂ → t k₁ ≠ t k₂ := fun k₁ hk₁ k₂ hk₂ hne ↦ by
    rw [Finset.mem_Icc] at hk₁ hk₂
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact singleBadEdge_ne_of_lt hlt hk₂.2 (ht_spec k₁).1 (ht_spec k₂).1
    · exact (singleBadEdge_ne_of_lt hlt hk₁.2 (ht_spec k₂).1 (ht_spec k₁).1).symm
  have ht_ne_v : ∀ k ∈ Finset.Icc 1 (2 * n - 1), t k ≠ v := fun k _ ↦
    singleBadEdge_ne_compl R.two_le he₀ (ht_spec k).1
  have ht_wt : ∀ k ∈ Finset.Icc 1 (2 * n - 1), α ≤ w (t k) := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    let ek : ZMod (2 * n) := e₀ + (k : ZMod (2 * n))
    let rk : FullRow n := cycleEdgeRow ek (v (cycleVertex ek)) (v (cycleVertex (ek + 1)))
    have hrk_v : rk.holds v := by rw [cycleEdgeRow_holds]; exact ⟨rfl, rfl⟩
    have hrk_w : (fullIncidenceMatrix n *ᵥ w) rk = R.fullProbVec rk + α := by
      simpa [shiftedProbVec_apply, hrk_v, α] using congrFun hw_full rk
    have hw_only : ∀ s : CyclicState n, s ≠ t k → rk.holds s → w s = 0 := by
      intro s hs_ne hs_hold
      by_contra hws
      have hws_pos : 0 < w s := lt_of_le_of_ne (hw_nn s) (Ne.symm hws)
      have hsv : s ≠ v := by rintro rfl; exact hws hw_v
      have hys_pos : 0 < y s := by simpa [w, hsv] using hws_pos
      have hs_bad1 : (badEdges F s).card = 1 :=
        cnt3Optimal_badEdges_of_pos hc hF hFmax hy hys_pos
      rw [cycleEdgeRow_holds] at hs_hold
      have hek_mem_v : ek ∈ badEdges F v := by
        rw [he₀, Finset.mem_sdiff, Finset.mem_singleton]
        refine ⟨Finset.mem_univ _, ?_⟩
        intro h
        have h0 : (k : ZMod (2 * n)) = 0 := by linear_combination h
        have hv0 := congrArg ZMod.val h0
        rw [ZMod.val_natCast_of_lt (by have := NeZero.pos n; omega), ZMod.val_zero] at hv0
        omega
      have hek_mem_s : ek ∈ badEdges F s := by
        rw [mem_badEdges, hs_hold.1, hs_hold.2]
        exact mem_badEdges.mp hek_mem_v
      have hs_bad_eq : badEdges F s = {ek} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨hek_mem_s, fun e he ↦ by
          obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hs_bad1
          rw [hu, Finset.mem_singleton] at he hek_mem_s
          exact he.trans hek_mem_s.symm⟩
      have huniq := (unique_state_singleton_badEdges hF_odd ek (v (cycleVertex ek))).unique
        ⟨hs_bad_eq, hs_hold.1⟩ (ht_spec k)
      exact hs_ne huniq
    have hsum_rk : (fullIncidenceMatrix n *ᵥ w) rk = w (t k) := by
      simp only [Matrix.mulVec, dotProduct, fullIncidenceMatrix_apply]
      rw [Finset.sum_eq_single (t k)]
      · have htk_hold : rk.holds (t k) := by
          rw [cycleEdgeRow_holds]
          have hsucc := singleBadEdge_apply_succ_eq hk.1 hk.2 he₀ (ht_spec k).1 (ht_spec k).2
          exact ⟨(ht_spec k).2, hsucc⟩
        simp [htk_hold]
      · intro s _ hs_ne
        split_ifs with hs_hold
        · rw [hw_only s hs_ne hs_hold, one_mul]
        · exact zero_mul _
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    have hprob_nn : 0 ≤ R.fullProbVec rk := fullProbVec_nonneg R rk
    linarith
  let xStar : CyclicState n → ℝ := fun s ↦
    ∑ k ∈ Finset.Icc 1 (2 * n - 1), if s = t k then α else 0
  have hx_nn : ∀ s, 0 ≤ xStar s := fun s ↦ Finset.sum_nonneg fun k _ ↦ by
    split_ifs <;> [exact le_of_lt hα_pos; exact le_rfl]
  have hx_at_tk : ∀ k ∈ Finset.Icc 1 (2 * n - 1), xStar (t k) = α := fun k hk ↦ by
    dsimp [xStar]
    rw [Finset.sum_eq_single k (fun k' hk' hne ↦ ite_eq_right (ht_inj k hk k' hk' hne.symm))
      (fun hnot ↦ False.elim (hnot hk)), ite_eq_left rfl]
  have hx_not_range : ∀ s, (∀ k ∈ Finset.Icc 1 (2 * n - 1), s ≠ t k) → xStar s = 0 :=
    fun s hs ↦ Finset.sum_eq_zero fun k hk ↦ ite_eq_right (hs k hk)
  have hx_le_w : ∀ s, xStar s ≤ w s := fun s ↦ by
    by_cases hmem : ∃ k ∈ Finset.Icc 1 (2 * n - 1), s = t k
    · obtain ⟨k, hk, rfl⟩ := hmem
      rw [hx_at_tk k hk]; exact ht_wt k hk
    · push Not at hmem
      rw [hx_not_range s hmem]; exact hw_nn s
  have hxv : xStar v = 0 := hx_not_range v fun k hk ↦ (ht_ne_v k hk).symm
  have hx_sum : ∑ s, xStar s = (2 * (n : ℝ) - 1) * α := by
    rw [Finset.sum_comm]
    have hinner : ∀ k ∈ Finset.Icc 1 (2 * n - 1),
        (∑ s : CyclicState n, if s = t k then α else 0) = α := fun k _ ↦ by simp
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Nat.card_Icc,
      show 2 * n - 1 + 1 - 1 = 2 * n - 1 by omega, nsmul_eq_mul]
    rw [Nat.cast_sub (by have := NeZero.pos n; omega)]; push_cast; ring
  have hx_cov : ∀ e : ZMod (2 * n), α ≤ (fullIncidenceMatrix n *ᵥ xStar)
      (cycleEdgeRow e (v (cycleVertex e)) (v (cycleVertex (e + 1)))) := by
    intro e
    have hmul_ge : ∀ k ∈ Finset.Icc 1 (2 * n - 1),
        (cycleEdgeRow e (v (cycleVertex e)) (v (cycleVertex (e + 1)))).holds (t k) →
        α ≤ (fullIncidenceMatrix n *ᵥ xStar)
          (cycleEdgeRow e (v (cycleVertex e)) (v (cycleVertex (e + 1)))) := fun k hk hhold ↦ by
      have hterm : α = fullIncidenceMatrix n
          (cycleEdgeRow e (v (cycleVertex e)) (v (cycleVertex (e + 1)))) (t k) * xStar (t k) := by
        simp [hhold, hx_at_tk k hk]
      rw [hterm, Matrix.mulVec, dotProduct]
      exact Finset.single_le_sum (fun s _ ↦ mul_nonneg (by simp; split_ifs <;> norm_num) (hx_nn s))
        (Finset.mem_univ (t k))
    by_cases he : e = e₀
    · subst he
      have hk1 : (1 : ℕ) ∈ Finset.Icc 1 (2 * n - 1) := by
        rw [Finset.mem_Icc]; have := R.two_le; omega
      have hodd1 : (t 1 (cycleVertex e) = v (cycleVertex e) ∧
          t 1 (cycleVertex (e + 1)) = v (cycleVertex (e + 1))) :=
        (singleBadEdge_eq_on_base_iff_odd (k := 1) le_rfl (by have := R.two_le; omega)
          he₀ (ht_spec 1).1 (ht_spec 1).2).mpr odd_one
      exact hmul_ge 1 hk1 ((cycleEdgeRow_holds _ _ _ _).mpr hodd1)
    · let k := (e - e₀).val
      have hk_pos : 1 ≤ k := by
        by_contra h0
        have hk0 : (e - e₀).val = 0 := by omega
        exact he (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp hk0))
      have hk_le : k ≤ 2 * n - 1 := by
        have := ZMod.val_lt (e - e₀); omega
      have he_eq : e₀ + (k : ZMod (2 * n)) = e := by simp [k]
      have hk_mem : k ∈ Finset.Icc 1 (2 * n - 1) := Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩
      have hhold : (cycleEdgeRow e (v (cycleVertex e)) (v (cycleVertex (e + 1)))).holds (t k) := by
        rw [cycleEdgeRow_holds]
        have h1 := (ht_spec k).2
        have h2 := singleBadEdge_apply_succ_eq hk_pos hk_le he₀ (ht_spec k).1 (ht_spec k).2
        rw [he_eq] at h1 h2
        exact ⟨h1, h2⟩
      exact hmul_ge k hk_mem hhold
  have hshort : IsYToZShortFeasible R v w xStar := by
    rw [isYToZShortFeasible_iff]
    refine ⟨fun r hr ↦ ?_, hx_nn, hxv⟩
    rw [mem_activeJointRows] at hr
    obtain ⟨p, rfl⟩ := hr
    obtain ⟨e, he_eq⟩ := activeJointRow_eq_cycleEdgeRow v p
    rw [he_eq]
    have hhold : (cycleEdgeRow e (v (cycleVertex e)) (v (cycleVertex (e + 1)))).holds v := by
      rw [cycleEdgeRow_holds]; exact ⟨rfl, rfl⟩
    have hw_r : (fullIncidenceMatrix n *ᵥ w)
        (cycleEdgeRow e (v (cycleVertex e)) (v (cycleVertex (e + 1)))) =
        R.fullProbVec (cycleEdgeRow e (v (cycleVertex e)) (v (cycleVertex (e + 1)))) + α := by
      simpa [shiftedProbVec_apply, hhold, α] using
        congrFun hw_full (cycleEdgeRow e (v (cycleVertex e)) (v (cycleVertex (e + 1))))
    rw [Matrix.mulVec_sub, Pi.sub_apply, hw_r]
    linarith [hx_cov e]
  let z := w - xStar
  have hz_feas : IsCNTFFeasible R z :=
    ((isYToZGuardedFeasible_iff_cntfFeasible_le hw_hyp xStar).mp
      ((isYToZGuardedFeasible_iff R v w xStar).mpr
        ⟨(isYToZFullFeasible_iff_short hw_hyp xStar).mpr hshort, hx_le_w⟩)).1
  have hz_sum : 1 - ∑ s, z s = maxOddViolation R := by
    have hz_eq : ∑ s, z s = ∑ s, w s - ∑ s, xStar s := by
      simp [z, Finset.sum_sub_distrib]
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast R.two_le
    have hmax : maxOddViolation R = ((n : ℝ) - 1) * cnt3 R := by
      rw [hc.cnt3_eq_maxOddViolation_div]
      field_simp [ne_of_gt (by linarith : (0 : ℝ) < (n : ℝ) - 1)]
    rw [hz_eq, hw_sum, hx_sum, hmax]
    dsimp [α]; ring
  have hcntf_eq : cntf R = maxOddViolation R :=
    le_antisymm (hz_sum ▸ hz_feas.one_sub_sum_ge_cntf) (maxOddViolation_le_cntf R)
  have hz_opt : IsCNTFOptimal R z :=
    (isCNTFOptimal_iff R z).mpr ⟨hz_feas, hz_sum.trans hcntf_eq.symm⟩
  have hz_le_abs : ∀ s, z s ≤ |y s| := fun s ↦ by
    by_cases hs : s = v
    · subst hs; simp only [z, Pi.sub_apply, hw_v, hxv, sub_zero]; exact abs_nonneg _
    · have hys : y s = w s := by simp [w, hs]
      have hx0 := hx_nn s
      simp only [z, Pi.sub_apply, ← hys]
      exact le_trans (by linarith) (le_abs_self (y s))
  have hl1_dist : l1Dist y z = (n : ℝ) * cnt3 R := by
    rw [l1Dist_apply]
    have hpt : ∀ s, |y s - z s| = xStar s + if s = v then α else 0 := fun s ↦ by
      by_cases hs : s = v
      · subst hs; simp only [z, Pi.sub_apply, hw_v, hxv, sub_zero, hy_v_eq, ↓reduceIte, zero_add]
        rw [abs_neg, abs_of_pos hα_pos]
      · have hys : y s = w s := by simp [w, hs]
        simp only [z, Pi.sub_apply, hys, sub_sub_cancel, ite_eq_right hs, add_zero]
        exact abs_of_nonneg (hx_nn s)
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      hx_sum]
    dsimp [α]; ring
  exact ⟨hcntf_eq, z, hz_opt, hz_le_abs, hl1_dist⟩

/-- Exact formula `cntf R = maxOddViolation R` for every contextual cyclic system `R`. -/
theorem IsContextual.cntf_eq_maxOddViolation {n : ℕ} [NeZero n] {R : CyclicSystem n}
    (hc : IsContextual R) : cntf R = maxOddViolation R := by
  obtain ⟨y, hy, hneg⟩ := exists_cnt3Optimal_single_neg hc
  exact (cntf_and_equidistant_z_core hc hy hneg).1

/-- Exact formula `cntf R = max 0 (maxOddViolation R)` across all cyclic systems `R`. -/
theorem cntf_eq_max_zero {n : ℕ} [NeZero n] (R : CyclicSystem n) :
    cntf R = max 0 (maxOddViolation R) := by
  by_cases hnc : IsNoncontextual R
  · rw [hnc.cntf_eq_zero, max_eq_left ((isNoncontextual_iff_maxOddViolation_nonpos R).mp hnc)]
  · have hc : IsContextual R := (isContextual_iff R).mpr hnc
    rw [hc.cntf_eq_maxOddViolation,
      max_eq_right (le_of_lt ((isContextual_iff_maxOddViolation_pos R).mp hc))]

/-- Given any contextual cyclic system `R` and any single-negative `CNT3`-optimal quasi-coupling
`y`, there exists a `CNTF`-optimal defective coupling `z` satisfying `z s ≤ |y s|` everywhere and
`l1Dist y z = n * cnt3 R`. -/
theorem exists_cntfOptimal_of_single_neg {n : ℕ} [NeZero n] {R : CyclicSystem n}
    (hc : IsContextual R) {y : CyclicState n → ℝ} (hy : IsCNT3Optimal R y)
    (hneg : IsSingleNegative y) :
    ∃ z : CyclicState n → ℝ,
      IsCNTFOptimal R z ∧ (∀ s : CyclicState n, z s ≤ |y s|) ∧ l1Dist y z = (n : ℝ) * cnt3 R :=
  (cntf_and_equidistant_z_core hc hy hneg).2

/-- For any single-negative `CNT3`-optimal quasi-coupling `y` and any `CNTF`-optimal defective
coupling `z` satisfying `z s ≤ |y s|` everywhere, `l1Dist y z = cntf R + cnt3 R`. -/
theorem l1Dist_eq_cntf_add_cnt3 {n : ℕ} [NeZero n] {R : CyclicSystem n}
    {y z : CyclicState n → ℝ} (hy : IsCNT3Optimal R y) (hneg : IsSingleNegative y)
    (hz : IsCNTFOptimal R z) (hle : ∀ s : CyclicState n, z s ≤ |y s|) :
    l1Dist y z = cntf R + cnt3 R := by
  obtain ⟨v, hyv, hy_nn⟩ := (isSingleNegative_iff y).mp hneg
  obtain ⟨hy_qc, hl1⟩ := (isCNT3Optimal_iff R y).mp hy
  obtain ⟨hz_feas, hsum_z⟩ := (isCNTFOptimal_iff R z).mp hz
  have hc : IsContextual R := by
    rw [isContextual_iff]; intro hnc
    have hcnt0 := hnc.cnt3_eq_zero
    have hy_l1 : l1Norm y - 1 = 0 := hl1.trans hcnt0
    rw [hy_qc.l1Norm_sub_one_eq_two_mul_neg] at hy_l1
    have hm_nn : ∀ s, 0 ≤ max (-y s) 0 := fun _ ↦ le_max_right _ _
    have hv_le := Finset.single_le_sum (fun s _ ↦ hm_nn s) (Finset.mem_univ v)
    have hv_pos : 0 < max (-y v) 0 := lt_max_of_lt_left (by linarith)
    linarith
  obtain ⟨F, ⟨hF, hFmax⟩, _⟩ := hc.existsUnique_maxOddViolation
  have hv_card : (badEdges F v).card = 2 * n - 1 :=
    cnt3Optimal_badEdges_of_neg hc hF hFmax hy hyv
  have hzv : z v = 0 := by
    have hz_nn := ((isCNTFFeasible_iff R z).mp hz_feas).2 v
    by_contra hne
    have hz_pos : 0 < z v := lt_of_le_of_ne hz_nn (Ne.symm hne)
    have hbad1 := cntfOptimal_badEdges_of_pos hz (mem_oddSubsets.mp hF)
      (hc.cntf_eq_maxOddViolation.trans hFmax.symm) hz_pos
    have h2le := R.two_le
    omega
  have hpt : ∀ s : CyclicState n, |y s - z s| + z s = |y s| := fun s ↦ by
    by_cases hs : s = v
    · subst hs; simp [hzv]
    · have hys : 0 ≤ y s := hy_nn s hs
      have hzs : 0 ≤ z s := ((isCNTFFeasible_iff R z).mp hz_feas).2 s
      have hle_y : z s ≤ y s := by simpa [abs_of_nonneg hys] using hle s
      rw [abs_of_nonneg (sub_nonneg.mpr hle_y), abs_of_nonneg hys]
      ring
  have hsum : l1Dist y z + ∑ s, z s = l1Norm y := by
    rw [l1Dist_apply, l1Norm_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ hpt s
  linarith

/-- Main proportionality relation between `CNTF` and `CNT3`: for every rank-`n` cyclic system `R`,
`cntf R = (n - 1) * cnt3 R`. -/
theorem cntf_eq_sub_one_mul_cnt3 {n : ℕ} [NeZero n] (R : CyclicSystem n) :
    cntf R = ((n : ℝ) - 1) * cnt3 R := by
  by_cases hnc : IsNoncontextual R
  · rw [hnc.cntf_eq_zero, hnc.cnt3_eq_zero, mul_zero]
  · have hc : IsContextual R := (isContextual_iff R).mpr hnc
    obtain ⟨y, hy, hneg⟩ := exists_cnt3Optimal_single_neg hc
    obtain ⟨z, hz, hle, hdist⟩ := exists_cntfOptimal_of_single_neg hc hy hneg
    have hadd := l1Dist_eq_cntf_add_cnt3 hy hneg hz hle
    linarith

/-- Under consistification `R ↦ R.consistify`, `cnt3 R.consistify = ((n - 1) / (2 * n - 1)) *
cnt3 R`. -/
theorem cnt3_consistify {n : ℕ} [NeZero n] (R : CyclicSystem n) :
    cnt3 R.consistify = (((n : ℝ) - 1) / (2 * (n : ℝ) - 1)) * cnt3 R := by
  have h1 := cntf_eq_sub_one_mul_cnt3 R.consistify
  have h2 := cntf_consistify_eq R
  have h3 := cntf_eq_sub_one_mul_cnt3 R
  have hcast : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
  rw [hcast] at h1
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast R.two_le
  have hden : 2 * (n : ℝ) - 1 ≠ 0 := by linarith
  have hmul : (2 * (n : ℝ) - 1) * cnt3 R.consistify = ((n : ℝ) - 1) * cnt3 R := by linarith
  calc cnt3 R.consistify
    _ = ((2 * (n : ℝ) - 1) * cnt3 R.consistify) / (2 * (n : ℝ) - 1) := by field_simp [hden]
    _ = (((n : ℝ) - 1) * cnt3 R) / (2 * (n : ℝ) - 1) := by rw [hmul]
    _ = (((n : ℝ) - 1) / (2 * (n : ℝ) - 1)) * cnt3 R := by ring

/-- For every contextual cyclic system `R`, `cnt3 R.consistify < cnt3 R`. -/
theorem IsContextual.cnt3_consistify_lt {n : ℕ} [NeZero n] {R : CyclicSystem n}
    (hc : IsContextual R) : cnt3 R.consistify < cnt3 R := by
  rw [cnt3_consistify]
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast R.two_le
  have hlt1 : ((n : ℝ) - 1) / (2 * (n : ℝ) - 1) < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  exact mul_lt_of_lt_one_left hc.cnt3_pos hlt1

/-- `cnt3` is not invariant under consistification on any contextual cyclic system `R`. -/
theorem cnt3_consistify_ne_of_isContextual {n : ℕ} [NeZero n] {R : CyclicSystem n}
    (hc : IsContextual R) : cnt3 R.consistify ≠ cnt3 R :=
  ne_of_lt hc.cnt3_consistify_lt

/-- A cyclic system `R` is noncontextual if and only if `cntf R = 0`. -/
theorem isNoncontextual_iff_cntf_eq_zero {n : ℕ} [NeZero n] (R : CyclicSystem n) :
    IsNoncontextual R ↔ cntf R = 0 := by
  rw [isNoncontextual_iff_cnt3_eq_zero, cntf_eq_sub_one_mul_cnt3]
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast R.two_le
  have hne : (n : ℝ) - 1 ≠ 0 := by linarith
  simp [hne]

/-- Any optimal solution `y` of the `CNT3` linear program defines a nonnegative probability
distribution on `CyclicState n` if and only if `R` is noncontextual. -/
theorem IsCNT3Optimal.nonneg_iff_isNoncontextual {n : ℕ} [NeZero n] {R : CyclicSystem n}
    {y : CyclicState n → ℝ} (hy : IsCNT3Optimal R y) :
    (∀ s, 0 ≤ y s) ↔ IsNoncontextual R := by
  obtain ⟨hy_qc, hl1⟩ := (isCNT3Optimal_iff R y).mp hy
  constructor
  · intro hnn
    exact (isNoncontextual_iff R).mpr ⟨y, hnn, (isCNT3QuasiCoupling_iff R y).mp hy_qc⟩
  · intro hnc s
    have hsum0 : ∑ u : CyclicState n, max (-y u) 0 = 0 := by
      have h2 := hy_qc.l1Norm_sub_one_eq_two_mul_neg
      rw [hl1, hnc.cnt3_eq_zero] at h2
      linarith
    have hle : max (-y s) 0 ≤ ∑ u : CyclicState n, max (-y u) 0 :=
      Finset.single_le_sum (f := fun u : CyclicState n ↦ max (-y u) 0)
        (fun u _ ↦ le_max_right (-y u) 0) (Finset.mem_univ s)
    have hneg_le : -y s ≤ 0 := (le_max_left (-y s) 0).trans (hle.trans_eq hsum0)
    linarith

/-- Any optimal solution `z` of the `CNTF` linear program has total probability mass `1` (defining
a true probability distribution) if and only if `R` is noncontextual. -/
theorem IsCNTFOptimal.sum_eq_one_iff_isNoncontextual {n : ℕ} [NeZero n] {R : CyclicSystem n}
    {z : CyclicState n → ℝ} (hz : IsCNTFOptimal R z) :
    ∑ s, z s = 1 ↔ IsNoncontextual R := by
  obtain ⟨_, hsum⟩ := (isCNTFOptimal_iff R z).mp hz
  rw [isNoncontextual_iff_cntf_eq_zero]
  constructor
  · intro h1; linarith
  · intro h0; linarith

end MainResults

end Papers.arxiv_2305_16574
