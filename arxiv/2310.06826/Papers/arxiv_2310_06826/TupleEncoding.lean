module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Endre Csóka, András Pongrácz, "Finding
   cliques and dense subgraphs using edge queries", arXiv:2310.06826,
   https://arxiv.org/abs/2310.06826, DOI: https://doi.org/10.1016/j.disc.2026.115226. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_06826.Defs
public import Papers.arxiv_2310_06826.QueryTreeTilt

import Papers.arxiv_2310_06826.CriticalEdges
import Papers.arxiv_2310_06826.EntropyAndDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Set.Card

/-!
# Adaptive Tuple Encoding and Impossibility Inequalities (`arXiv:2310.06826`)

Critical-edge minimax attainment, good-tuple union-bound reductions, and asymptotic
impossibility inequalities proving Proposition 11 and Proposition 12 under standard Lean axioms
for Endre Csóka and András Pongrácz,
*Finding cliques and dense subgraphs using edge queries*
(`ECs_AP_cliques.tex`, `arXiv:2310.06826`, DOI:
`10.1016/j.disc.2026.115226`).

## Main declarations

- `Papers.arxiv_2310_06826.exists_matching_critical_le_of_gammaAt_lt`:
  existence of a size-`M` matching with critical-edge count at most `γ' * (2M).choose 2` whenever
  `gammaAt ℓ M < γ'`.
- `Papers.arxiv_2310_06826.achievesClique_of_le`,
  `Papers.arxiv_2310_06826.achievesDense_of_le`:
  downward closure of `AchievesClique` and `AchievesDense` in `α`.
- `Papers.arxiv_2310_06826.prop_ineqcl`,
  `Papers.arxiv_2310_06826.prop_ineqde`,
  `Papers.arxiv_2310_06826.prop_ineqcl_alphaStar`,
  `Papers.arxiv_2310_06826.prop_ineqde_alphaStar`:
  adaptive impossibility inequalities for cliques and dense subgraphs, together with their
  `alphaStarClique` / `alphaStarDense` forms.

## Source correspondence

- Section 3, Proposition `\label{prop:ineqcl}`, lines 767–819:
  `prop_ineqcl`, `prop_ineqcl_alphaStar`.
- Section 4, Proposition `\label{prop:ineqde}`, lines 862–916:
  `prop_ineqde`, `prop_ineqde_alphaStar`.
-/

public section

namespace Papers.arxiv_2310_06826

open MeasureTheory ProbabilityTheory SimpleGraph Filter

/-! ### Critical-Edge Minimax Attainment and Tuple Extraction -/

private theorem minCriticalRatio_le_half {M N : ℕ} (hMN : 2 * M ≤ N) (lam : VertexPair N → ℕ) :
    minCriticalRatio M N lam ≤ 1 / 2 := by
  obtain ⟨μ, hμ, hcard, _, _, hcrit⟩ := exists_matching_no_outward_critical_card_le hMN lam
  have hbdd : BddBelow (criticalRatio M N lam ''
      {μ : (⊤ : SimpleGraph (Fin N)).Subgraph | μ.IsMatching ∧ μ.edgeSet.ncard = M}) :=
    ⟨0, by rintro _ ⟨_, _, rfl⟩; rw [criticalRatio_apply]; positivity⟩
  rw [minCriticalRatio_def]
  refine (csInf_le_of_le hbdd ⟨μ, ⟨hμ, hcard⟩, rfl⟩ le_rfl).trans ?_
  rw [criticalRatio_apply]
  rcases eq_or_ne M 0 with rfl | hM0
  · simp
  · rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))]
    have h2 : 2 * {e : VertexPair N | IsCriticalEdge lam μ e}.ncard ≤ (2 * M).choose 2 := by
      have := Nat.div_mul_le_self ((2 * M).choose 2 - M) 2; omega
    have h2r : (2 : ℝ) * ({e : VertexPair N | IsCriticalEdge lam μ e}.ncard : ℝ) ≤
        (((2 * M).choose 2 : ℕ) : ℝ) := by exact_mod_cast h2
    linarith

private theorem maxMinCriticalRatio_le_half (ℓ : ℕ∞) {M N : ℕ} (hMN : 2 * M ≤ N) :
    maxMinCriticalRatio ℓ M N ≤ 1 / 2 := by
  rw [maxMinCriticalRatio_def]
  set S := minCriticalRatio M N '' {lam : VertexPair N → ℕ | ∀ e, (lam e : ℕ∞) < ℓ}
  rcases S.eq_empty_or_nonempty with hE | hNe
  · rw [hE, Real.sSup_empty]; norm_num
  · exact csSup_le hNe (by rintro _ ⟨lam, _, rfl⟩; exact minCriticalRatio_le_half hMN lam)

/-- Whenever `gammaAt ℓ M < γ'`, every `ℓ`-edge-labeled `K_N` (`2 * M ≤ N`) admits a size-`M`
matching with at most `γ' * (2M).choose 2` critical edges. -/
theorem exists_matching_critical_le_of_gammaAt_lt {ℓ : ℕ∞} {M N : ℕ}
    (hMN : 2 * M ≤ N) {γ' : ℝ} (hγ' : gammaAt ℓ M < γ') (lam : VertexPair N → ℕ)
    (hlam : ∀ e, (lam e : ℕ∞) < ℓ) :
    ∃ μ : (⊤ : SimpleGraph (Fin N)).Subgraph, μ.IsMatching ∧ μ.edgeSet.ncard = M ∧
      ({e : VertexPair N | IsCriticalEdge lam μ e}.ncard : ℝ) ≤
        γ' * (((2 * M).choose 2 : ℕ) : ℝ) := by
  have hbddN : BddAbove (maxMinCriticalRatio ℓ M '' {N' : ℕ | 2 * M ≤ N'}) :=
    ⟨1 / 2, by rintro _ ⟨N', hN', rfl⟩; exact maxMinCriticalRatio_le_half ℓ hN'⟩
  have hmax_le : maxMinCriticalRatio ℓ M N ≤ gammaAt ℓ M :=
    (gammaAt_def ℓ M).symm ▸ le_csSup hbddN (Set.mem_image_of_mem _ hMN)
  have hbddLam : BddAbove (minCriticalRatio M N ''
      {lam : VertexPair N → ℕ | ∀ e, (lam e : ℕ∞) < ℓ}) :=
    ⟨1 / 2, by rintro _ ⟨lam', _, rfl⟩; exact minCriticalRatio_le_half hMN lam'⟩
  have hmin_le : minCriticalRatio M N lam ≤ maxMinCriticalRatio ℓ M N :=
    (maxMinCriticalRatio_def ℓ M N).symm ▸ le_csSup hbddLam ⟨lam, hlam, rfl⟩
  let S_μ : Set ((⊤ : SimpleGraph (Fin N)).Subgraph) := {μ | μ.IsMatching ∧ μ.edgeSet.ncard = M}
  have hne : (criticalRatio M N lam '' S_μ).Nonempty :=
    let ⟨μ₀, hμ₀⟩ := exists_isMatching_card_eq hMN; ⟨_, ⟨μ₀, hμ₀, rfl⟩⟩
  obtain ⟨μ, ⟨hμ, hcard⟩, hEq⟩ :=
    (minCriticalRatio_def M N lam).symm ▸ ((Set.toFinite S_μ).image _).isCompact.sInf_mem hne
  refine ⟨μ, hμ, hcard, ?_⟩
  have hcr_le : criticalRatio M N lam μ ≤ γ' :=
    hEq.le.trans (hmin_le.trans (hmax_le.trans hγ'.le))
  rw [criticalRatio_apply] at hcr_le
  rcases eq_or_ne M 0 with rfl | hM0
  · have hcrit0 : {e : VertexPair N | IsCriticalEdge lam μ e} = ∅ := by
      ext e; simp only [Set.mem_empty_iff_false, iff_false]
      intro hc; rcases (isCriticalEdge_iff lam μ e).mp hc with ⟨m', hm', _, _⟩
      have h0 : μ.edgeSet = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp hcard
      rw [h0] at hm'; exact hm'
    rw [hcrit0, Set.ncard_empty, Nat.cast_zero]; simp
  · exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))).mp hcr_le

private theorem exists_goodTupleFor_of_uncovers {n r N M : ℕ}
    {P : SimpleGraph (Fin n) → Finset (Fin n) → Prop} {ℓ : ℕ∞} {γ' : ℝ}
    (alg : RoundQueryAlg n r) (hr : (r : ℕ∞) ≤ ℓ) (Q : ℕ) (hQ : ∀ G', alg.totalQueries G' ≤ Q)
    (hMN : 2 * M ≤ N) (hγ' : gammaAt ℓ M < γ') {G : SimpleGraph (Fin n)} {T : Finset (Fin n)}
    (hT : T.card = N) (hunc : alg.Uncovers G T) (hP : P G T) :
    ∃ (s : Fin M → Fin Q) (w : Fin (N - 2 * M) → Fin n),
      IsGoodTupleFor P N M ⌊γ' * (((2 * M).choose 2 : ℕ) : ℝ)⌋₊ alg
        (fun j ↦ (s j).val) w G := by
  classical
  let eT : Fin N ≃ ↥(T : Set (Fin n)) := (T.equivFinOfCardEq hT).symm
  have hlam : ∀ x : VertexPair N, (firstQueryRound alg G (liftPair eT x) : ℕ∞) < ℓ := fun x ↦
    lt_of_lt_of_le
      (Nat.cast_lt.mpr (firstQueryRound_lt alg G (liftPair_mem_queriedPairs eT hunc x))) hr
  obtain ⟨μ, hμ, hcard, hcrit⟩ := exists_matching_critical_le_of_gammaAt_lt hMN hγ' _ hlam
  let Mset : Finset (VertexPair N) := Finset.univ.filter fun e ↦ (e : Sym2 (Fin N)) ∈ μ.edgeSet
  have hMcard : Mset.card = M := by
    rw [← Set.ncard_coe_finset]
    convert (ncard_vertexPair_mem_edgeSet μ).trans hcard using 2; ext e; simp [Mset]
  let m : Fin M ≃ {e : VertexPair N | (e : Sym2 (Fin N)) ∈ μ.edgeSet} :=
    (Mset.equivFinOfCardEq hMcard).symm.trans
      { toFun := fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩
        invFun := fun x ↦ ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let s : Fin M → Fin Q := fun j ↦ ⟨firstQueryIdx alg G (liftPair eT (m j).1),
    lt_of_lt_of_le (firstQueryIdx_lt_totalQueries alg G
      (liftPair_mem_queriedPairs eT hunc (m j).1)) (hQ G)⟩
  let R : Finset (Fin n) := T.filter fun v ↦ ∃ hv : v ∈ T, eT.symm ⟨v, hv⟩ ∉ μ.verts
  have hRcard : R.card = N - 2 * M := by
    let R_N : Finset (Fin N) := Finset.univ.filter fun x ↦ x ∉ μ.verts
    have hRRN : R.card = R_N.card := Finset.card_bij
      (fun v hv ↦ eT.symm ⟨v, (Finset.mem_filter.mp hv).1⟩)
      (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2.2⟩)
      (fun _ _ _ _ heq ↦ congrArg Subtype.val (eT.symm.injective heq))
      (fun x hx ↦ ⟨(eT x).1, Finset.mem_filter.mpr
        ⟨(eT x).2, (eT x).2, by simpa using (Finset.mem_filter.mp hx).2⟩, by simp⟩)
    have hverts : (Finset.univ.filter fun x : Fin N ↦ x ∈ μ.verts).card = 2 * M := by
      rw [← Set.ncard_coe_finset]
      convert (ncard_verts_of_isMatching hμ).trans (by rw [hcard]) using 2; ext x; simp
    have hsplit : R_N.card + (Finset.univ.filter fun x : Fin N ↦ x ∈ μ.verts).card = N := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2)]
      convert Finset.card_fin N using 2
      ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    omega
  let w : Fin (N - 2 * M) → Fin n := fun i ↦ ((R.equivFinOfCardEq hRcard).symm i).1
  refine ⟨s, w, (isGoodTupleFor_iff P N M ⌊γ' * (((2 * M).choose 2 : ℕ) : ℝ)⌋₊ alg
    (fun j ↦ (s j).val) w G).mpr
    ⟨T, eT, μ, m, hunc, hP, hμ, hcard, fun v ↦ ?_, fun _ ↦ rfl, Nat.le_floor hcrit⟩⟩
  simp only [Finset.mem_image, Finset.mem_univ, true_and, w]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (Finset.mem_filter.mp ((R.equivFinOfCardEq hRcard).symm i).2).2,
    fun hv ↦ ⟨(R.equivFinOfCardEq hRcard) ⟨v, Finset.mem_filter.mpr ⟨hv.1, hv⟩⟩, by simp⟩⟩

/-! ### Asymptotic Helpers, Downward Closure, and Main Propositions -/

/-- Downward closure of `AchievesClique` in the size coefficient `α`. -/
theorem achievesClique_of_le {δ α α' : ℝ} {ℓ : ℕ∞} (h : α' ≤ α)
    (hach : AchievesClique δ ℓ α) : AchievesClique δ ℓ α' := by
  rw [achievesClique_iff] at hach ⊢; rcases hach with ⟨alg, hbud, hprob⟩
  refine ⟨alg, hbud, tendsto_of_tendsto_of_tendsto_of_le_of_le' hprob tendsto_const_nhds
    (eventually_atTop.mpr ⟨1, fun n hn ↦ measureReal_mono (fun G ⟨hunc, hcl, hs⟩ ↦
      ⟨hunc, hcl, (mul_le_mul_of_nonneg_right h
        (Real.logb_nonneg (by norm_num) (by exact_mod_cast hn))).trans hs⟩)
      (measure_ne_top _ _)⟩) (Eventually.of_forall fun _ ↦ measureReal_le_one)⟩

/-- Downward closure of `AchievesDense` in the size coefficient `α`. -/
theorem achievesDense_of_le {δ η α α' : ℝ} {ℓ : ℕ∞} (h : α' ≤ α)
    (hach : AchievesDense δ ℓ η α) : AchievesDense δ ℓ η α' := by
  rw [achievesDense_iff] at hach ⊢; rcases hach with ⟨alg, hbud, hprob⟩
  refine ⟨alg, hbud, tendsto_of_tendsto_of_tendsto_of_le_of_le' hprob tendsto_const_nhds
    (eventually_atTop.mpr ⟨1, fun n hn ↦ measureReal_mono (fun G ⟨hunc, hc2, hd, hs⟩ ↦
      ⟨hunc, hc2, hd, (mul_le_mul_of_nonneg_right h
        (Real.logb_nonneg (by norm_num) (by exact_mod_cast hn))).trans hs⟩)
      (measure_ne_top _ _)⟩) (Eventually.of_forall fun _ ↦ measureReal_le_one)⟩

private theorem uncovers_subset {n r : ℕ} {alg : RoundQueryAlg n r} {G : SimpleGraph (Fin n)}
    {S T : Finset (Fin n)} (hTS : T ⊆ S) (hunc : alg.Uncovers G S) : alg.Uncovers G T := by
  rw [RoundQueryAlg.uncovers_iff] at hunc ⊢
  exact fun u hu v hv huv ↦ hunc u (hTS hu) v (hTS hv) huv

private theorem tendsto_logb_two_nat :
    Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) atTop atTop :=
  (Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop

private theorem tendsto_logb_sq_atTop :
    Tendsto (fun n : ℕ ↦ (Real.logb 2 (n : ℝ)) ^ 2) atTop atTop :=
  (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_logb_two_nat

private theorem tendsto_ceil_mul_div_log (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ ↦ (⌈c * Real.logb 2 (n : ℝ)⌉₊ : ℝ) / Real.logb 2 (n : ℝ))
      atTop (nhds c) := by
  have hinv : Tendsto (fun n : ℕ ↦ c + 1 / Real.logb 2 (n : ℝ)) atTop (nhds (c + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_logb_two_nat)
  rw [add_zero] at hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv ?_ ?_ <;>
    filter_upwards [tendsto_logb_two_nat.eventually_ge_atTop 1] with n hn
  · exact (le_div_iff₀ (by linarith)).mpr (Nat.le_ceil _)
  · have hlog : 0 < Real.logb 2 (n : ℝ) := by linarith
    rw [div_le_iff₀ hlog, add_mul, div_mul_cancel₀ _ hlog.ne']
    exact (Nat.ceil_lt_add_one (mul_nonneg hc hlog.le)).le

private theorem tendsto_floor_mul_div_log (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ ↦ (⌊c * Real.logb 2 (n : ℝ)⌋₊ : ℝ) / Real.logb 2 (n : ℝ))
      atTop (nhds c) := by
  have hinv : Tendsto (fun n : ℕ ↦ c - 1 / Real.logb 2 (n : ℝ)) atTop (nhds (c - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_logb_two_nat)
  rw [sub_zero] at hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv tendsto_const_nhds ?_ ?_ <;>
    filter_upwards [tendsto_logb_two_nat.eventually_ge_atTop 1] with n hn
  · have hlog : 0 < Real.logb 2 (n : ℝ) := by linarith
    have hlt := Nat.lt_floor_add_one (c * Real.logb 2 (n : ℝ))
    rw [le_div_iff₀ hlog, sub_mul, div_mul_cancel₀ _ hlog.ne']; linarith
  · exact (div_le_iff₀ (by linarith)).mpr (Nat.floor_le (mul_nonneg hc (by linarith)))

private theorem tendsto_choose_two_div_sq {f : ℕ → ℕ} {c : ℝ}
    (hf : Tendsto (fun n ↦ (f n : ℝ) / Real.logb 2 (n : ℝ)) atTop (nhds c)) :
    Tendsto (fun n ↦ ((f n).choose 2 : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2)
      atTop (nhds (c ^ 2 / 2)) := by
  have hlim : Tendsto (fun n ↦ ((f n : ℝ) / Real.logb 2 (n : ℝ)) *
      ((f n : ℝ) / Real.logb 2 (n : ℝ) - 1 / Real.logb 2 (n : ℝ)) / 2)
      atTop (nhds (c * (c - 0) / 2)) :=
    (hf.mul (hf.sub (tendsto_const_nhds.div_atTop tendsto_logb_two_nat))).div_const 2
  rw [sub_zero, ← sq] at hlim
  refine hlim.congr' ?_
  filter_upwards [tendsto_logb_two_nat.eventually_ge_atTop 1] with n hn
  have hlog : Real.logb 2 (n : ℝ) ≠ 0 := by linarith
  rw [Nat.cast_choose_two]; field_simp

private theorem tendsto_floor_mul_div_sq {g : ℕ → ℕ} {d L_g : ℝ} (hd : 0 ≤ d)
    (hg : Tendsto (fun n ↦ (g n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2) atTop (nhds L_g)) :
    Tendsto (fun n ↦ (⌊d * (g n : ℝ)⌋₊ : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2)
      atTop (nhds (d * L_g)) := by
  have hlo : Tendsto (fun n : ℕ ↦
      d * ((g n : ℝ) / (Real.logb 2 (n : ℝ)) ^ 2) - 1 / (Real.logb 2 (n : ℝ)) ^ 2)
      atTop (nhds (d * L_g - 0)) :=
    (tendsto_const_nhds.mul hg).sub (tendsto_const_nhds.div_atTop tendsto_logb_sq_atTop)
  rw [sub_zero] at hlo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo (tendsto_const_nhds.mul hg) ?_ ?_ <;>
    filter_upwards [tendsto_logb_two_nat.eventually_ge_atTop 1] with n hn
  · have hlog2 : 0 < (Real.logb 2 (n : ℝ)) ^ 2 := by positivity
    have hlt := Nat.lt_floor_add_one (d * (g n : ℝ))
    rw [le_div_iff₀ hlog2, sub_mul, mul_assoc, div_mul_cancel₀ _ hlog2.ne',
      div_mul_cancel₀ _ hlog2.ne']; linarith
  · have hlog2 : 0 < (Real.logb 2 (n : ℝ)) ^ 2 := by positivity
    rw [div_le_iff₀ hlog2, mul_div_assoc', div_mul_cancel₀ _ hlog2.ne']
    exact Nat.floor_le (by positivity)

private theorem tendsto_floor_crit_div_sq {m γ' : ℝ} (hm : 0 ≤ m) (hγ : 0 ≤ γ') :
    Tendsto (fun n : ℕ ↦
        (⌊γ' * (((2 * ⌊m * Real.logb 2 (n : ℝ)⌋₊).choose 2 : ℕ) : ℝ)⌋₊ : ℝ) /
          (Real.logb 2 (n : ℝ)) ^ 2) atTop (nhds (2 * γ' * m ^ 2)) := by
  have h2M : Tendsto (fun n : ℕ ↦ ((2 * ⌊m * Real.logb 2 (n : ℝ)⌋₊ : ℕ) : ℝ) /
      Real.logb 2 (n : ℝ)) atTop (nhds (2 * m)) := by
    simpa [Nat.cast_mul, mul_div_assoc] using
      (tendsto_const_nhds (x := (2 : ℝ))).mul (tendsto_floor_mul_div_log m hm)
  simpa [show γ' * ((2 * m) ^ 2 / 2) = 2 * γ' * m ^ 2 by ring] using
    tendsto_floor_mul_div_sq hγ (tendsto_choose_two_div_sq h2M)

private theorem tuple_card_rpow_le (δ : ℝ) {n N M : ℕ} (hn : 1 ≤ n) (hMN : 2 * M ≤ N) :
    ((⌊(n : ℝ) ^ δ⌋₊ : ℝ) ^ M * (n : ℝ) ^ (N - 2 * M)) ≤
      (2 : ℝ) ^ (((N : ℝ) + (δ - 2) * (M : ℝ)) * Real.logb 2 (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hpow : ((⌊(n : ℝ) ^ δ⌋₊ : ℝ) ^ M * (n : ℝ) ^ (N - 2 * M)) ≤
      ((n : ℝ) ^ δ) ^ M * (n : ℝ) ^ (N - 2 * M) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity)) M)
      (by positivity)
  refine hpow.trans_eq ?_
  have h2n : (n : ℝ) = (2 : ℝ) ^ Real.logb 2 (n : ℝ) :=
    (Real.rpow_logb (by norm_num) (by norm_num) hn_pos).symm
  conv_lhs => rw [h2n]
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num),
    ← Real.rpow_add (by norm_num), Nat.cast_sub hMN]
  congr 1; push_cast; ring

private theorem eventually_gammaAt_floor_lt {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) {m γ' : ℝ}
    (hm : 0 < m) (hγ' : gamma ℓ < γ') :
    ∀ᶠ n : ℕ in atTop, gammaAt ℓ ⌊m * Real.logb 2 (n : ℝ)⌋₊ < γ' := by
  have hlim : limsup (gammaAt ℓ) atTop < γ' := by rwa [← gamma_of_one_le hℓ]
  rcases eventually_atTop.mp (eventually_lt_of_limsup_lt hlim (isBoundedUnder_le_gammaAt ℓ)) with
    ⟨M₀, hM₀⟩
  exact (tendsto_logb_two_nat.eventually_ge_atTop ((M₀ : ℝ) / m)).mono fun n hn ↦
    hM₀ _ (Nat.le_floor ((div_le_iff₀' hm).mp hn))

private theorem two_mul_floor_le_ceil {α m x : ℝ} (hx : 0 ≤ x) (hm0 : 0 ≤ m)
    (hm2 : m ≤ α / 2) : 2 * ⌊m * x⌋₊ ≤ ⌈α * x⌉₊ := by
  rw [← Nat.cast_le (α := ℝ)]; push_cast
  calc 2 * (⌊m * x⌋₊ : ℝ) ≤ 2 * (m * x) :=
        mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg hm0 hx)) (by norm_num)
    _ ≤ α * x := by nlinarith
    _ ≤ (⌈α * x⌉₊ : ℝ) := Nat.le_ceil _

private theorem goodTuple_union_contradiction {n r N M : ℕ} (C_max : ℕ) (δ : ℝ) {B E Δ : ℝ}
    (hn : 1 ≤ n) (hMN : 2 * M ≤ N) (alg : RoundQueryAlg n r)
    (P : SimpleGraph (Fin n) → Finset (Fin n) → Prop) (evt : Set (SimpleGraph (Fin n)))
    (hsub : evt ⊆ ⋃ p ∈ (Finset.univ :
        Finset ((Fin M → Fin ⌊(n : ℝ) ^ δ⌋₊) × (Fin (N - 2 * M) → Fin n))),
      {G : SimpleGraph (Fin n) | IsGoodTupleFor P N M C_max alg (fun j ↦ (p.1 j).val) p.2 G})
    (hsingle : ∀ (s : Fin M → ℕ) (w : Fin (N - 2 * M) → Fin n),
      (erdosRenyiHalf n).real
        {G : SimpleGraph (Fin n) | IsGoodTupleFor P N M C_max alg s w G} ≤ (2 : ℝ) ^ (-B))
    (hE_eq : (((N : ℝ) + (δ - 2) * (M : ℝ)) * Real.logb 2 (n : ℝ)) + (-B) =
      E * (Real.logb 2 (n : ℝ)) ^ 2)
    (hEn : E ≤ -(Δ / 4)) :
    (erdosRenyiHalf n).real evt ≤ (2 : ℝ) ^ (-(Δ / 4) * (Real.logb 2 (n : ℝ)) ^ 2) := by
  let Tset : Finset ((Fin M → Fin ⌊(n : ℝ) ^ δ⌋₊) × (Fin (N - 2 * M) → Fin n)) := Finset.univ
  have hunion := (measureReal_mono hsub (measure_ne_top (erdosRenyiHalf n) _)).trans
    (measureReal_biUnion_finset_le Tset _)
  have hterm : ∑ p ∈ Tset, (erdosRenyiHalf n).real
        {G | IsGoodTupleFor P N M C_max alg (fun j ↦ (p.1 j).val) p.2 G} ≤
      ((⌊(n : ℝ) ^ δ⌋₊ : ℝ) ^ M * (n : ℝ) ^ (N - 2 * M)) * (2 : ℝ) ^ (-B) := by
    refine (Finset.sum_le_sum fun p _ ↦ hsingle (fun j ↦ (p.1 j).val) p.2).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_pow]
  have hcomb : ((⌊(n : ℝ) ^ δ⌋₊ : ℝ) ^ M * (n : ℝ) ^ (N - 2 * M)) * (2 : ℝ) ^ (-B) ≤
      (2 : ℝ) ^ (E * (Real.logb 2 (n : ℝ)) ^ 2) := by
    refine (mul_le_mul_of_nonneg_right (tuple_card_rpow_le δ hn hMN) (by positivity)).trans_eq ?_
    rw [← Real.rpow_add (by norm_num), hE_eq]
  exact hunion.trans (hterm.trans (hcomb.trans (Real.rpow_le_rpow_of_exponent_le
    (by norm_num) (mul_le_mul_of_nonneg_right hEn (sq_nonneg _)))))

private theorem absurd_prob_tendsto_one_le_rpow {evt : ∀ n, Set (SimpleGraph (Fin n))} {Δ : ℝ}
    (hΔ : 0 < Δ) (hprob : Tendsto (fun n ↦ (erdosRenyiHalf n).real (evt n)) atTop (nhds 1))
    (hle : ∀ᶠ n in atTop,
      (erdosRenyiHalf n).real (evt n) ≤ (2 : ℝ) ^ (-(Δ / 4) * (Real.logb 2 (n : ℝ)) ^ 2)) :
    False := by
  have hzero : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(Δ / 4) * (Real.logb 2 (n : ℝ)) ^ 2))
      atTop (nhds 0) :=
    (tendsto_rpow_atBot_of_base_gt_one 2 (by norm_num)).comp
      (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_logb_sq_atTop)
  have hprob_zero : Tendsto (fun n ↦ (erdosRenyiHalf n).real (evt n)) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) hle
  exact absurd (tendsto_nhds_unique hprob hprob_zero) (by norm_num)

/-- Proposition 11: Adaptive impossibility inequality for cliques in
`G(n, 1 / 2)` (proved for arbitrary `δ : ℝ`, including `δ ∈ [1, 2]`). -/
theorem prop_ineqcl {δ α m : ℝ} {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) (hach : AchievesClique δ ℓ α)
    (hm : m ∈ Set.Icc 0 (α / 2)) :
    α ^ 2 / 2 - α - 2 * gamma ℓ * m ^ 2 + (2 - δ) * m ≤ 0 := by
  rcases eq_or_lt_of_le hm.1 with rfl | hm_pos
  · have hα₀ : 0 ≤ α := by linarith [hm.2]
    have hα₂ : α ≤ 2 := achievesClique_le_two hach; nlinarith
  · have hα_pos : 0 < α := by linarith [hm.2]
    by_contra hlt; push Not at hlt
    set Δ : ℝ := α ^ 2 / 2 - α - 2 * gamma ℓ * m ^ 2 + (2 - δ) * m
    let ε : ℝ := Δ / (4 * m ^ 2 + 1)
    have hε : 0 < ε := div_pos hlt (by positivity)
    have h2εm : 2 * ε * m ^ 2 < Δ / 2 := by
      have : 2 * m ^ 2 / (4 * m ^ 2 + 1) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      have : 2 * ε * m ^ 2 = Δ * (2 * m ^ 2 / (4 * m ^ 2 + 1)) := by dsimp only [ε]; ring
      nlinarith
    rcases (achievesClique_iff δ ℓ α).mp hach with ⟨alg, hbud, hprob⟩
    let L : ℕ → ℝ := fun n ↦ Real.logb 2 (n : ℝ)
    let N : ℕ → ℕ := fun n ↦ ⌈α * L n⌉₊
    let M : ℕ → ℕ := fun n ↦ ⌊m * L n⌋₊
    let C_max : ℕ → ℕ := fun n ↦ ⌊(gamma ℓ + ε) * (((2 * M n).choose 2 : ℕ) : ℝ)⌋₊
    let E_exp : ℕ → ℝ := fun n ↦ ((N n : ℝ) / L n + (δ - 2) * ((M n : ℝ) / L n)) -
      (((N n).choose 2 : ℝ) - (C_max n : ℝ)) / (L n) ^ 2
    have hE_lim : Tendsto E_exp atTop
        (nhds ((α + (δ - 2) * m) - (α ^ 2 / 2 - (gamma ℓ + ε) * ((2 * m) ^ 2 / 2)))) := by
      have hN_lim := tendsto_ceil_mul_div_log α hα_pos.le
      have hM_lim := tendsto_floor_mul_div_log m hm_pos.le
      have hC_lim := tendsto_floor_crit_div_sq (γ' := gamma ℓ + ε) hm_pos.le
        (by linarith [gamma_nonneg ℓ])
      simpa only [E_exp, sub_div, show 2 * (gamma ℓ + ε) * m ^ 2 =
        (gamma ℓ + ε) * ((2 * m) ^ 2 / 2) by ring] using
        (hN_lim.add (tendsto_const_nhds.mul hM_lim)).sub
          ((tendsto_choose_two_div_sq hN_lim).sub hC_lim)
    have hE_neg : ∀ᶠ n in atTop, E_exp n ≤ -(Δ / 4) := by
      have : (α + (δ - 2) * m) - (α ^ 2 / 2 - (gamma ℓ + ε) * ((2 * m) ^ 2 / 2)) =
          -Δ + 2 * ε * m ^ 2 := by dsimp only [Δ]; ring
      exact (hE_lim.eventually (Iio_mem_nhds (by linarith))).mono fun _ hn ↦ hn.le
    refine absurd_prob_tendsto_one_le_rpow hlt hprob ?_
    filter_upwards [eventually_ge_atTop 1,
      tendsto_logb_two_nat.eventually_ge_atTop (max 1 (2 / α)), hbud,
      eventually_gammaAt_floor_lt hℓ hm_pos (lt_add_of_pos_right (gamma ℓ) hε), hE_neg] with
      n hn1 hlog ⟨hround, hq⟩ hgam hEn
    have hL1 : 1 ≤ L n := le_trans (le_max_left _ _) hlog
    have hMN : 2 * M n ≤ N n := two_mul_floor_le_ceil (by linarith) hm_pos.le hm.2
    refine goodTuple_union_contradiction (C_max n) δ hn1 hMN (alg n).2
      (fun G T ↦ G.IsClique (T : Set (Fin n))) _ (fun G ⟨hunc, hcl, hsize⟩ ↦ ?_)
      (fun s w ↦ erdosRenyiHalf_real_goodTuple_clique_le (alg n).2 s w) ?_ hEn
    · obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (Nat.ceil_le.mpr hsize)
      obtain ⟨s, w, hgood⟩ := exists_goodTupleFor_of_uncovers
        (P := fun G T ↦ G.IsClique (T : Set (Fin n))) (alg n).2 hround ⌊(n : ℝ) ^ δ⌋₊
        (fun G' ↦ Nat.le_floor (hq G')) hMN hgam hTcard (uncovers_subset hTsub hunc)
        (hcl.subset (Finset.coe_subset.mpr hTsub))
      exact Set.mem_biUnion (Finset.mem_univ (s, w)) hgood
    · have hL_ne : L n ≠ 0 := by linarith
      dsimp only [E_exp]; field_simp; ring

private theorem sub_two_mul_gamma_pos {γ₀ α m : ℝ} (hγ₁ : γ₀ ≤ 1 / 2)
    (hα : 0 < α) (hm₀ : 0 ≤ m) (hm₁ : m ≤ α / 2) : 0 < α ^ 2 / 2 - 2 * γ₀ * m ^ 2 := by
  have : m ^ 2 ≤ α ^ 2 / 4 := by nlinarith
  have : 2 * γ₀ * m ^ 2 ≤ α ^ 2 / 4 := by nlinarith
  nlinarith [sq_pos_of_pos hα]

private theorem denseRatio_mem_Ioo {γ₀ η α m : ℝ} (hγ₁ : γ₀ ≤ 1 / 2) (hη₀ : 3 / 4 < η)
    (hη₁ : η < 1) (hα : 0 < α) (hm₀ : 0 ≤ m) (hm₁ : m ≤ α / 2) :
    denseRatio γ₀ η α m ∈ Set.Ioo (1 / 2 : ℝ) 1 := by
  have hm2 : m ^ 2 ≤ α ^ 2 / 4 := by nlinarith
  have hden_ge : α ^ 2 / 4 ≤ α ^ 2 / 2 - 2 * γ₀ * m ^ 2 := by nlinarith
  have hden_pos := sub_two_mul_gamma_pos hγ₁ hα hm₀ hm₁
  rw [show denseRatio γ₀ η α m = 1 - (1 - η) * (α ^ 2 / 2) / (α ^ 2 / 2 - 2 * γ₀ * m ^ 2) by
    rw [denseRatio_def, one_sub_div hden_pos.ne']; congr 1; ring]
  have hdiv : (1 - η) * (α ^ 2 / 2) / (α ^ 2 / 2 - 2 * γ₀ * m ^ 2) ≤
      (1 - η) * (α ^ 2 / 2) / (α ^ 2 / 4) :=
    div_le_div_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hη₁.le) (by positivity))
      (by positivity) hden_ge
  have h2 : (1 - η) * (α ^ 2 / 2) / (α ^ 2 / 4) = 2 * (1 - η) := by
    have : α ^ 2 ≠ 0 := (sq_pos_of_pos hα).ne'; field_simp; ring
  have hpos : 0 < (1 - η) * (α ^ 2 / 2) / (α ^ 2 / 2 - 2 * γ₀ * m ^ 2) :=
    div_pos (mul_pos (sub_pos.mpr hη₁) (by positivity)) hden_pos
  exact ⟨by linarith, by linarith⟩

/-- Proposition 12: Adaptive impossibility inequality for dense subgraphs
(`η ∈ (3 / 4, 1]`) in `G(n, 1 / 2)` (proved for arbitrary `δ : ℝ`, including `δ ∈ [1, 2]`). -/
theorem prop_ineqde {δ η α m : ℝ} {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ) (hη : η ∈ Set.Ioc (3 / 4) 1)
    (hach : AchievesDense δ ℓ η α) (hm : m ∈ Set.Icc 0 (α / 2)) :
    (α ^ 2 / 2 - 2 * gamma ℓ * m ^ 2) * (1 - binEntropyTwo (denseRatio (gamma ℓ) η α m)) -
      α + (2 - δ) * m ≤ 0 := by
  rcases eq_or_lt_of_le hη.2 with rfl | hη_lt
  · rcases eq_or_lt_of_le (show 0 ≤ α by linarith [hm.1, hm.2]) with rfl | hα_pos
    · have : m = 0 := le_antisymm (by linarith [hm.2]) hm.1; subst this; simp
    · have hcl := prop_ineqcl hℓ ((achievesDense_one_iff_achievesClique hα_pos).mp hach) hm
      have hden_ne := (sub_two_mul_gamma_pos (gamma_le_half ℓ) hα_pos hm.1 hm.2).ne'
      rw [show denseRatio (gamma ℓ) 1 α m = 1 by rw [denseRatio_def, one_mul, div_self hden_ne],
        binEntropyTwo_one, sub_zero, mul_one]
      linarith
  · rcases eq_or_lt_of_le hm.1 with rfl | hm_pos
    · rcases eq_or_lt_of_le (show 0 ≤ α by linarith [hm.2]) with rfl | hα_pos
      · simp
      · have hrat : denseRatio (gamma ℓ) η α 0 = η := by
          have : α ^ 2 / 2 ≠ 0 := by positivity
          rw [denseRatio_def]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
            mul_zero, sub_zero]; field_simp
        have hmul : α * (1 - binEntropyTwo η) ≤ 2 :=
          (le_div_iff₀ (sub_pos.mpr (binEntropyTwo_lt_one (by linarith [hη.1])))).mp
            (achievesDense_le_two_div (by linarith [hη.1]) hη.2 hach)
        rw [hrat]; nlinarith
    · have hα_pos : 0 < α := by linarith [hm.2]
      by_contra hlt; push Not at hlt
      set Δ : ℝ := (α ^ 2 / 2 - 2 * gamma ℓ * m ^ 2) *
        (1 - binEntropyTwo (denseRatio (gamma ℓ) η α m)) - α + (2 - δ) * m
      let F : ℝ → ℝ := fun γ₀ ↦ (α ^ 2 / 2 - 2 * γ₀ * m ^ 2) *
        (1 - binEntropyTwo (denseRatio γ₀ η α m)) - α + (2 - δ) * m
      have hpos0 := sub_two_mul_gamma_pos (gamma_le_half ℓ) hα_pos hm.1 hm.2
      have hcont_rat : ContinuousAt (fun γ₀ ↦ denseRatio γ₀ η α m) (gamma ℓ) := by
        simp only [denseRatio_def]; exact ContinuousAt.div (by fun_prop) (by fun_prop) hpos0.ne'
      have hcont_F : ContinuousAt F (gamma ℓ) :=
        ((ContinuousAt.sub continuousAt_const (by fun_prop)).mul
          (continuousAt_const.sub (continuous_binEntropyTwo.continuousAt.comp hcont_rat))).sub
          continuousAt_const |>.add continuousAt_const
      have hrat0 := denseRatio_mem_Ioo (gamma_le_half ℓ) hη.1 hη_lt hα_pos hm.1 hm.2
      have hcont_den : ContinuousAt (fun γ₀ ↦ α ^ 2 / 2 - 2 * γ₀ * m ^ 2) (gamma ℓ) := by fun_prop
      have hopen : ∀ᶠ γ₀ in nhds (gamma ℓ), Δ / 2 < F γ₀ ∧
          0 < α ^ 2 / 2 - 2 * γ₀ * m ^ 2 ∧ denseRatio γ₀ η α m ∈ Set.Ioo (1 / 2 : ℝ) 1 :=
        (hcont_F.tendsto.eventually (Ioi_mem_nhds (by linarith : Δ / 2 < F (gamma ℓ)))).and
          ((hcont_den.tendsto.eventually (Ioi_mem_nhds hpos0)).and
            (hcont_rat.tendsto.eventually (isOpen_Ioo.mem_nhds hrat0)))
      rcases Metric.eventually_nhds_iff.mp hopen with ⟨r₀, hr₀, hr₀_spec⟩
      let ε : ℝ := r₀ / 2; have hε : 0 < ε := half_pos hr₀
      have hspec := hr₀_spec (y := gamma ℓ + ε) (by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε]; dsimp only [ε]; linarith [hr₀])
      set γ' : ℝ := gamma ℓ + ε
      rcases (achievesDense_iff δ ℓ η α).mp hach with ⟨alg, hbud, hprob⟩
      let L : ℕ → ℝ := fun n ↦ Real.logb 2 (n : ℝ)
      let N : ℕ → ℕ := fun n ↦ ⌈α * L n⌉₊
      let M : ℕ → ℕ := fun n ↦ ⌊m * L n⌋₊
      let C_max : ℕ → ℕ := fun n ↦ ⌊γ' * (((2 * M n).choose 2 : ℕ) : ℝ)⌋₊
      let L_edge : ℕ → ℕ := fun n ↦ ⌊(1 - η) * ((N n).choose 2 : ℝ)⌋₊
      let D_min : ℕ → ℕ := fun n ↦ (N n).choose 2 - C_max n
      let q_n : ℕ → ℝ := fun n ↦ 1 - (L_edge n : ℝ) / (D_min n : ℝ)
      have hN_lim := tendsto_ceil_mul_div_log α hα_pos.le
      have hM_lim := tendsto_floor_mul_div_log m hm_pos.le
      have hN2_lim := tendsto_choose_two_div_sq hN_lim
      have hC_lim := tendsto_floor_crit_div_sq (γ' := γ') hm_pos.le (by linarith [gamma_nonneg ℓ])
      have hL_edge_lim := tendsto_floor_mul_div_sq (sub_nonneg.mpr hη.2) hN2_lim
      have hC_lt_N2 : ∀ᶠ n in atTop, C_max n ≤ (N n).choose 2 := by
        filter_upwards [(hN2_lim.sub hC_lim).eventually (Ioi_mem_nhds hspec.2.1),
          tendsto_logb_two_nat.eventually_ge_atTop 1] with n hpos _
        have hlog2 : 0 < (L n) ^ 2 := by positivity
        rw [← sub_div, div_pos_iff_of_pos_right hlog2] at hpos
        exact_mod_cast (show (C_max n : ℝ) ≤ ((N n).choose 2 : ℝ) by linarith)
      have hD_lim : Tendsto (fun n ↦ (D_min n : ℝ) / (L n) ^ 2) atTop
          (nhds (α ^ 2 / 2 - 2 * γ' * m ^ 2)) :=
        (hN2_lim.sub hC_lim).congr'
          (hC_lt_N2.mono fun n hn ↦ by dsimp only [D_min]; rw [Nat.cast_sub hn, sub_div])
      have hq_lim : Tendsto q_n atTop (nhds (denseRatio γ' η α m)) := by
        have heq_rat : 1 - ((1 - η) * (α ^ 2 / 2)) / (α ^ 2 / 2 - 2 * γ' * m ^ 2) =
            denseRatio γ' η α m := by
          rw [denseRatio_def, one_sub_div hspec.2.1.ne']; congr 1; ring
        rw [← heq_rat]
        refine (tendsto_const_nhds.sub (hL_edge_lim.div hD_lim hspec.2.1.ne')).congr' ?_
        filter_upwards [tendsto_logb_two_nat.eventually_ge_atTop 1] with n hn
        have hlog2 : (L n) ^ 2 ≠ 0 := by positivity
        change 1 - ((L_edge n : ℝ) / (L n) ^ 2) / ((D_min n : ℝ) / (L n) ^ 2) = q_n n
        rw [div_div_div_cancel_right₀ hlog2]
      let E_exp : ℕ → ℝ := fun n ↦ ((N n : ℝ) / L n + (δ - 2) * ((M n : ℝ) / L n)) -
        ((D_min n : ℝ) / (L n) ^ 2) * (1 - binEntropyTwo (q_n n))
      have hE_neg : ∀ᶠ n in atTop, E_exp n ≤ -(Δ / 4) := by
        have h1 := (hN_lim.add ((tendsto_const_nhds (x := δ - 2)).mul hM_lim)).sub
          (hD_lim.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub
            (continuous_binEntropyTwo.continuousAt.tendsto.comp hq_lim)))
        have heq : (α + (δ - 2) * m) -
            (α ^ 2 / 2 - 2 * γ' * m ^ 2) * (1 - binEntropyTwo (denseRatio γ' η α m)) =
            -F γ' := by dsimp only [F]; ring
        rw [heq] at h1
        exact (h1.eventually (Iio_mem_nhds (by linarith [hspec.1]))).mono fun _ hn ↦ hn.le
      have hL_pos_ev : ∀ᶠ n in atTop, 0 < L_edge n := by
        filter_upwards [hL_edge_lim.eventually
            (Ioi_mem_nhds (mul_pos (sub_pos.mpr hη_lt) (by positivity))),
          tendsto_logb_two_nat.eventually_ge_atTop 1] with n hn _
        have hlog2 : 0 < (L n) ^ 2 := by positivity
        rw [div_pos_iff_of_pos_right hlog2] at hn; exact_mod_cast hn
      refine absurd_prob_tendsto_one_le_rpow hlt hprob ?_
      filter_upwards [eventually_ge_atTop 1,
        tendsto_logb_two_nat.eventually_ge_atTop (max 1 (2 / α)), hbud,
        eventually_gammaAt_floor_lt hℓ hm_pos (lt_add_of_pos_right (gamma ℓ) hε),
        hL_pos_ev, hq_lim.eventually (isOpen_Ioo.mem_nhds hspec.2.2), hE_neg] with
        n hn1 hlog ⟨hround, hq⟩ hgam hLpos hqIoo hEn
      have hL1 : 1 ≤ L n := le_trans (le_max_left _ _) hlog
      have h2α : 2 ≤ α * L n := (div_le_iff₀' hα_pos).mp (le_trans (le_max_right _ _) hlog)
      have hMN : 2 * M n ≤ N n := two_mul_floor_le_ceil (by linarith) hm_pos.le hm.2
      have hN2 : 2 ≤ N n := by exact_mod_cast le_trans h2α (Nat.le_ceil _)
      have hD_pos : 0 < D_min n := by
        by_contra hD0; have hDeq : D_min n = 0 := Nat.eq_zero_of_not_pos hD0
        have : q_n n = 1 := by simp [q_n, hDeq]
        linarith [hqIoo.2]
      have hLD : 2 * L_edge n < D_min n := by
        have hDr : (0 : ℝ) < (D_min n : ℝ) := Nat.cast_pos.mpr hD_pos
        have := (div_lt_iff₀ hDr).mp (by
          linarith [hqIoo.1] : (L_edge n : ℝ) / (D_min n : ℝ) < 1 / 2)
        exact_mod_cast (by linarith : 2 * (L_edge n : ℝ) < (D_min n : ℝ))
      refine goodTuple_union_contradiction (C_max n) δ hn1 hMN (alg n).2
        (fun G T ↦ η ≤ inducedEdgeDensity G T) _ (fun G ⟨hunc, _, hdens, hsize⟩ ↦ ?_)
        (fun s w ↦ erdosRenyiHalf_real_goodTuple_dense_le (alg n).2 s w hN2 hLpos hLD)
        ?_ hEn
      · obtain ⟨T, hTsub, hTcard, hTdens⟩ := exists_subset_card_eq_inducedEdgeDensity_ge G
          ((alg n).2.output G) hN2 (Nat.ceil_le.mpr hsize) hdens
        obtain ⟨s, w, hgood⟩ := exists_goodTupleFor_of_uncovers
          (P := fun G T ↦ η ≤ inducedEdgeDensity G T) (alg n).2 hround ⌊(n : ℝ) ^ δ⌋₊
          (fun G' ↦ Nat.le_floor (hq G')) hMN hgam hTcard (uncovers_subset hTsub hunc) hTdens
        exact Set.mem_biUnion (Finset.mem_univ (s, w)) hgood
      · have hL_ne : L n ≠ 0 := by linarith
        dsimp only [E_exp]; field_simp; ring

private theorem approx_seq_spec {αs m : ℝ} (hα : 0 < αs) (hm₀ : 0 ≤ m) (hm₂ : m ≤ αs / 2) :
    (∀ k : ℕ, (1 - 1 / ((k : ℝ) + 2)) * αs < αs) ∧
      (∀ k : ℕ, min m ((1 - 1 / ((k : ℝ) + 2)) * αs / 2) ∈
        Set.Icc 0 ((1 - 1 / ((k : ℝ) + 2)) * αs / 2)) ∧
      Tendsto (fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 2)) * αs) atTop (nhds αs) ∧
      Tendsto (fun k : ℕ ↦ min m ((1 - 1 / ((k : ℝ) + 2)) * αs / 2)) atTop (nhds m) := by
  have hlt : ∀ k : ℕ, (1 - 1 / ((k : ℝ) + 2)) * αs < αs := fun k ↦ by
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    nlinarith
  have hmem : ∀ k : ℕ, min m ((1 - 1 / ((k : ℝ) + 2)) * αs / 2) ∈
      Set.Icc 0 ((1 - 1 / ((k : ℝ) + 2)) * αs / 2) := fun k ↦ by
    have hnn : 0 ≤ (1 - 1 / ((k : ℝ) + 2)) * αs := mul_nonneg (by
      have := div_le_one_of_le₀ (by linarith : (1 : ℝ) ≤ (k : ℝ) + 2) (by positivity)
      linarith) hα.le
    exact ⟨le_min hm₀ (by linarith), min_le_right _ _⟩
  have hα_lim : Tendsto (fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 2)) * αs) atTop (nhds αs) := by
    have h1 : Tendsto (fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 2)) * αs) atTop (nhds ((1 - 0) * αs)) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))).mul
        tendsto_const_nhds
    simpa only [sub_zero, one_mul] using h1
  exact ⟨hlt, hmem, hα_lim,
    by simpa only [min_eq_left hm₂] using (tendsto_const_nhds (x := m)).min (hα_lim.div_const 2)⟩

/-- `alphaStarClique` satisfies the Proposition 11 inequality on `[0, alphaStarClique δ ℓ / 2]`
(for arbitrary `δ : ℝ`, including `δ ∈ [1, 2]`). -/
theorem prop_ineqcl_alphaStar {δ m : ℝ} {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ)
    (hm : m ∈ Set.Icc 0 (alphaStarClique δ ℓ / 2)) :
    alphaStarClique δ ℓ ^ 2 / 2 - alphaStarClique δ ℓ - 2 * gamma ℓ * m ^ 2 +
      (2 - δ) * m ≤ 0 := by
  let αs := alphaStarClique δ ℓ
  rcases eq_or_lt_of_le (show 0 ≤ αs by linarith [hm.1, hm.2]) with hα0 | hα_pos
  · have hm0 : m = 0 := le_antisymm (by linarith [hm.2, hα0]) hm.1
    change αs ^ 2 / 2 - αs - 2 * gamma ℓ * m ^ 2 + (2 - δ) * m ≤ 0
    rw [← hα0, hm0]; norm_num
  · obtain ⟨hlt, hmem, hα_lim, hm_lim⟩ := approx_seq_spec hα_pos hm.1 hm.2
    have hach : ∀ k : ℕ, AchievesClique δ ℓ ((1 - 1 / ((k : ℝ) + 2)) * αs) := fun k ↦ by
      have hlt_k : (1 - 1 / ((k : ℝ) + 2)) * αs < sSup {α | AchievesClique δ ℓ α} := by
        simpa only [αs, alphaStarClique_def] using hlt k
      obtain ⟨α', hα'm, hα'g⟩ := exists_lt_of_lt_csSup
        (s := {α | AchievesClique δ ℓ α}) ⟨0, achievesClique_zero δ ℓ⟩ hlt_k
      exact achievesClique_of_le hα'g.le hα'm
    have hF_lim := (((hα_lim.pow 2).div_const 2).sub hα_lim).sub
      ((tendsto_const_nhds (x := 2 * gamma ℓ)).mul (hm_lim.pow 2)) |>.add
      ((tendsto_const_nhds (x := 2 - δ)).mul hm_lim)
    exact le_of_tendsto hF_lim (Eventually.of_forall fun k ↦ prop_ineqcl hℓ (hach k) (hmem k))

/-- `alphaStarDense` satisfies the Proposition 12 inequality on `[0, alphaStarDense δ ℓ η / 2]`
(for arbitrary `δ : ℝ`, including `δ ∈ [1, 2]`). -/
theorem prop_ineqde_alphaStar {δ η m : ℝ} {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ)
    (hη : η ∈ Set.Ioc (3 / 4) 1) (hm : m ∈ Set.Icc 0 (alphaStarDense δ ℓ η / 2)) :
    (alphaStarDense δ ℓ η ^ 2 / 2 - 2 * gamma ℓ * m ^ 2) *
        (1 - binEntropyTwo (denseRatio (gamma ℓ) η (alphaStarDense δ ℓ η) m)) -
      alphaStarDense δ ℓ η + (2 - δ) * m ≤ 0 := by
  let αs := alphaStarDense δ ℓ η
  rcases eq_or_lt_of_le (show 0 ≤ αs by linarith [hm.1, hm.2]) with hα0 | hα_pos
  · have hm0 : m = 0 := le_antisymm (by linarith [hm.2, hα0]) hm.1
    change (αs ^ 2 / 2 - 2 * gamma ℓ * m ^ 2) *
        (1 - binEntropyTwo (denseRatio (gamma ℓ) η αs m)) - αs + (2 - δ) * m ≤ 0
    rw [← hα0, hm0]; simp
  · have hS_ne : ({α : ℝ | AchievesDense δ ℓ η α}).Nonempty := by
      by_contra hemp
      have : αs = 0 := by
        dsimp only [αs]
        rw [alphaStarDense_def, Set.not_nonempty_iff_eq_empty.mp hemp, Real.sSup_empty]
      linarith
    obtain ⟨hlt, hmem, hα_lim, hm_lim⟩ := approx_seq_spec hα_pos hm.1 hm.2
    have hach : ∀ k : ℕ, AchievesDense δ ℓ η ((1 - 1 / ((k : ℝ) + 2)) * αs) := fun k ↦ by
      have hlt_k : (1 - 1 / ((k : ℝ) + 2)) * αs < sSup {α | AchievesDense δ ℓ η α} := by
        simpa only [αs, alphaStarDense_def] using hlt k
      obtain ⟨α', hα'm, hα'g⟩ := exists_lt_of_lt_csSup hS_ne hlt_k
      exact achievesDense_of_le hα'g.le hα'm
    have hden_ne := (sub_two_mul_gamma_pos (gamma_le_half ℓ) hα_pos hm.1 hm.2).ne'
    have hrat_lim : Tendsto (fun k : ℕ ↦
        denseRatio (gamma ℓ) η ((1 - 1 / ((k : ℝ) + 2)) * αs)
          (min m (((1 - 1 / ((k : ℝ) + 2)) * αs) / 2))) atTop
        (nhds (denseRatio (gamma ℓ) η αs m)) := by
      simp only [denseRatio_def]
      exact Tendsto.div ((((tendsto_const_nhds (x := η)).mul (hα_lim.pow 2)).div_const 2).sub
          ((tendsto_const_nhds (x := 2 * gamma ℓ)).mul (hm_lim.pow 2)))
        (((hα_lim.pow 2).div_const 2).sub
          ((tendsto_const_nhds (x := 2 * gamma ℓ)).mul (hm_lim.pow 2))) hden_ne
    have hF_lim := ((((hα_lim.pow 2).div_const 2).sub
        ((tendsto_const_nhds (x := 2 * gamma ℓ)).mul (hm_lim.pow 2))).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub
        (continuous_binEntropyTwo.continuousAt.tendsto.comp hrat_lim))).sub
      hα_lim |>.add ((tendsto_const_nhds (x := 2 - δ)).mul hm_lim)
    exact le_of_tendsto hF_lim (Eventually.of_forall fun k ↦ prop_ineqde hℓ hη (hach k) (hmem k))

end Papers.arxiv_2310_06826
