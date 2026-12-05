module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Caio Alves, Rodrigo Ribeiro, and Rémy Sanchis,
"Clustering and Cliques in P.A random graphs with edge insertion", arXiv:2307.03732 (v1),
https://arxiv.org/abs/2307.03732. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv-2307.03732/README.md.
-/

public import Papers.arxiv_2307_03732.KaramataAppendix
public import Papers.arxiv_2307_03732.Model
public import Papers.arxiv_2307_03732.MultigraphObservables

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Counterexample Disproofs and Intended-Domain Non-Vacuity Witnesses

Formalizes counterexample disproofs for the four literal constant-dependence and small-$t$
probability-bound discrepancies in Alves, Ribeiro, and Sanchis (*Clustering and Cliques in P.A
random graphs with edge insertion*, `arXiv:2307.03732v1`), together with intended-domain joint
non-vacuity and positive-probability realization witnesses under standard Lean axioms:

1. **Plateau looped-tree observables**: for $f_M(s) = \min(1, \sqrt{M / s})$ ($M \ge 3$),
   `paGraph f_M M ω` is almost surely a looped tree with `simpleEdgeCount = M - 1`,
   `multigraphCliqueNum = 2`, `multigraphTriangleNum = 0`, and `multigraphGlobalClustering = 0`,
   yielding $\mathbb{E}[|E(\widehat{G}_M(f_M))|] = M - 1$.
2. **Universal $t = 3$ zero clustering**: for every `f` and `ω`, `paGraph f 3 ω` has at most `2`
   simple edges, hence `0` triangles and `0` global clustering.
3. **Literal disproofs**:
   - Theorem 8 (`triangles.tex:5-8`, `\label{thm:edgesghat}`): $C$ cannot depend on
     $(\gamma, \delta)$ alone for all `IsRVEdgeStep f γ` and $t \ge 1$ (`γ = 1/2`, `δ = 1/4`).
   - Theorem 2 (`intro.tex:98-101`, `\label{thm:clique}`): $c_1, c_2, c_3$ cannot depend on
     $\delta$ (nor $(\gamma, \delta)$) alone for all `f` and $t \ge 2$ (`γ = 1/2`, `δ = 1/2`).
   - Theorem 3 (`intro.tex:134-137`, `\label{thm:clustering}`): universal failure of numerator `1`
     at $t = 3$ for all `IsRVEdgeStep f γ`, plus $f$-independence failure even with arbitrary
     $c_3 > 0$ and large $t$.
   - Corollary 1.3 (`intro.tex:157-160`, `\label{cor:inverserel}`): universal failure of numerator
     `1` at $t = 3$ and $f$-independence failure.
4. **Intended-domain non-vacuity**: joint witnesses for `γ = 0` (`isRVEdgeStep_inv_log`), `γ = 1/2`
   (`isRVEdgeStep_shifted_rpow` and plateau `isRVEdgeStep_min_one_sqrt_div`), `δ ∈ (0, 1)`, and
   positive-probability triangle and looped-tree realizations on `paGraph` at $t = 4$.

## Main declarations

- `Papers.«arxiv-2307.03732».ae_looped_tree_observables_min_one_sqrt_div`
- `Papers.«arxiv-2307.03732».multigraphTriangleNum_paGraph_three_eq_zero`
- `Papers.«arxiv-2307.03732».multigraphGlobalClustering_paGraph_three_eq_zero`
- `Papers.«arxiv-2307.03732».not_exists_const_indep_f_simpleEdgeCount_le`
- `Papers.«arxiv-2307.03732».not_exists_const_indep_f_clique_concentration`
- `Papers.«arxiv-2307.03732».not_forall_clustering_numerator_one_at_three`
- `Papers.«arxiv-2307.03732».not_exists_const_indep_f_clustering_concentration`
- `Papers.«arxiv-2307.03732».not_forall_inverseRel_numerator_one_at_three`
- `Papers.«arxiv-2307.03732».not_exists_const_indep_f_inverseRel_concentration`
- `Papers.«arxiv-2307.03732».nonvacuity_isRVEdgeStep_witnesses`

## Source correspondence

Corresponds to `{intro,triangles}.tex` (`arXiv:2307.03732v1`):
`\label{thm:edgesghat}` (`triangles.tex:5-8`), `\label{thm:clique}` (`intro.tex:98-101`),
`\label{thm:clustering}` (`intro.tex:134-137`), and `\label{cor:inverserel}` (`intro.tex:157-160`).

## Formalization notes

Documents literal constant-dependence and $t = 3$ numerator-`1` discrepancies in Theorems 2, 3, 8
and Corollary 1.3 of `arXiv:2307.03732v1`. See
`Papers/arxiv-2307.03732/README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2307_03732

open Filter Graph MeasureTheory ProbabilityTheory Set
open scoped ENNReal Graph MeasureTheory ProbabilityTheory Sym2 Topology

/-! ### 1. Almost-Sure Looped-Tree Evaluation on Plateau Witnesses -/

private lemma ae_coinU_le_one (s : ℕ) : ∀ᵐ ω ∂paMeasure, coinU s ω ≤ 1 := by
  rw [ae_iff, show {ω : PASample | ¬ coinU s ω ≤ 1} = coinU s ⁻¹' Ioi (1 : ℝ) by ext; simp]
  rw [← Measure.map_apply (measurable_coinU s) measurableSet_Ioi, (hasLaw_coinU s).map_eq,
    unitUniform_def, Measure.restrict_apply measurableSet_Ioi]
  have hemp : Ioi (1 : ℝ) ∩ Icc (0 : ℝ) 1 = ∅ :=
    eq_empty_of_forall_notMem fun _ ⟨h1, _, h2⟩ ↦ not_lt_of_ge h2 (mem_Ioi.mp h1)
  rw [hemp, measure_empty]

/-- For the plateau witness $f_M(s) = \min(1, \sqrt{M / s})$ ($M \ge 3$), `paGraph f_M M ω` is
almost surely a looped tree with `simpleEdgeCount = M - 1`, `multigraphCliqueNum = 2`,
`multigraphTriangleNum = 0`, and `multigraphGlobalClustering = 0`, so
$\mathbb{E}[|E(\widehat{G}_M(f_M))|] = M - 1$. -/
theorem ae_looped_tree_observables_min_one_sqrt_div (M : ℕ) (hM : 3 ≤ M) :
    let f : ℝ → ℝ := fun s ↦ if 0 < s then min 1 (Real.sqrt ((M : ℝ) / s)) else 1
    (∀ᵐ ω ∂paMeasure,
      simpleEdgeCount (paGraph f M ω) = M - 1 ∧
        multigraphCliqueNum (paGraph f M ω) = 2 ∧
        multigraphTriangleNum (paGraph f M ω) = 0 ∧
        multigraphGlobalClustering (paGraph f M ω) = 0) ∧
      ∫ ω, (simpleEdgeCount (paGraph f M ω) : ℝ) ∂paMeasure = (M : ℝ) - 1 := by
  dsimp only
  let f : ℝ → ℝ := fun s ↦ if 0 < s then min 1 (Real.sqrt ((M : ℝ) / s)) else 1
  have hplat := (isRVEdgeStep_min_one_sqrt_div M (by omega)).2
  have hae_coin : ∀ᵐ ω ∂paMeasure, ∀ s ∈ Finset.Icc 2 M, coinU s ω ≤ 1 :=
    (ae_all_iff.mpr ae_coinU_le_one).mono fun ω h s _ ↦ h s
  have hae_obs : ∀ᵐ ω ∂paMeasure,
      simpleEdgeCount (paGraph f M ω) = M - 1 ∧
        multigraphCliqueNum (paGraph f M ω) = 2 ∧
        multigraphTriangleNum (paGraph f M ω) = 0 ∧
        multigraphGlobalClustering (paGraph f M ω) = 0 := by
    filter_upwards [hae_coin] with ω hcoin
    have hV_eq : V(paGraph f M ω) = ↑(Finset.Icc 1 M) := by
      rw [vertexSet_paGraph]; ext x
      simp only [mem_union, mem_singleton_iff, mem_ofPred_eq, Finset.mem_coe, Finset.mem_Icc]
      refine ⟨fun hx ↦ hx.elim (fun h ↦ h ▸ ⟨le_rfl, by omega⟩) (fun h ↦ ⟨by omega, h.2.1⟩),
        fun ⟨hx1, hxM⟩ ↦ (eq_or_lt_of_le hx1).elim (fun h ↦ Or.inl h.symm) fun hxgt ↦ ?_⟩
      have hf_eq : f (x : ℝ) = 1 :=
        hplat (x : ℝ) ⟨by exact_mod_cast (by omega : 0 < x), by exact_mod_cast hxM⟩
      exact Or.inr ⟨hxgt, hxM, hf_eq ▸ hcoin x (Finset.mem_Icc.mpr ⟨hxgt, hxM⟩)⟩
    have hE_eq : E(paGraph f M ω) = ↑(Finset.Icc 1 M) := by
      rw [edgeSet_paGraph, max_eq_right (by omega : 1 ≤ M)]
    have hV_card : V(paGraph f M ω).ncard = M := by
      rw [hV_eq, Set.ncard_coe_finset, Nat.card_Icc]; omega
    have hE_card : E(paGraph f M ω).ncard = M := by
      rw [hE_eq, Set.ncard_coe_finset, Nat.card_Icc]; omega
    obtain ⟨hsec, _, hcliq, htri, _, hgcc⟩ := looped_tree_observables
      (connected_paGraph f M ω) (finite_vertexSet_paGraph f M ω) (finite_edgeSet_paGraph f M ω)
      hV_card hE_card hM ⟨1, 1, isLoopAt_one_paGraph f M ω⟩
    exact ⟨hsec, hcliq, htri, hgcc⟩
  refine ⟨hae_obs, ?_⟩
  have hint_ae : (fun ω : PASample ↦ (simpleEdgeCount (paGraph f M ω) : ℝ)) =ᵐ[paMeasure]
      fun _ ↦ ((M - 1 : ℕ) : ℝ) :=
    hae_obs.mono fun ω hω ↦ by dsimp only; rw [hω.1]
  rw [integral_congr_ae hint_ae, integral_const, probReal_univ, one_smul,
    Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]

/-! ### 2. Universal `t = 3` Zero-Triangle and Zero-Clustering Lemmas -/

private lemma simpleEdgeCount_paGraph_three_le_two (f : ℝ → ℝ) (ω : PASample) :
    simpleEdgeCount (paGraph f 3 ω) ≤ 2 := by
  classical
  let G := paGraph f 3 ω
  have hE_eq : E(G) = ↑(Finset.Icc 1 3) := by
    rw [edgeSet_paGraph, max_eq_right (by omega : 1 ≤ 3)]
  have hloop : G.IsLoopAt 1 1 := isLoopAt_one_paGraph f 3 ω
  have hE'_card : (E(G) \ {1}).ncard = 2 := by
    rw [Set.ncard_sdiff_singleton_of_mem hloop.edge_mem, hE_eq, Set.ncard_coe_finset,
      Nat.card_Icc]
  have hadj : ∀ p : G.toSimpleGraph.edgeSet, G.toSimpleGraph.Adj p.1.out.1 p.1.out.2 := fun p ↦
    G.toSimpleGraph.mem_edgeSet.mp (by rw [Sym2.mk_fst_out_snd_out]; exact p.2)
  let edgeLift : G.toSimpleGraph.edgeSet → ℕ := fun p ↦ Classical.choose (hadj p).2
  have hspec : ∀ p : G.toSimpleGraph.edgeSet, G.IsLink (edgeLift p) p.1.out.1.1 p.1.out.2.1 :=
    fun p ↦ Classical.choose_spec (hadj p).2
  have hmem : ∀ p ∈ (Set.univ : Set G.toSimpleGraph.edgeSet), edgeLift p ∈ E(G) \ {1} := by
    intro p _
    refine ⟨(hspec p).edge_mem, fun heq ↦ ?_⟩
    rcases hloop.eq_and_eq_or_eq_and_eq (heq ▸ hspec p) with ⟨hx, hy⟩ | ⟨hx, hy⟩
    exacts [(hadj p).1 (Subtype.ext (hx.symm.trans hy)),
      (hadj p).1 (Subtype.ext (hy.symm.trans hx))]
  have hinj : Set.InjOn edgeLift Set.univ := fun p₁ _ p₂ _ heq ↦ Subtype.ext <| by
    rw [← Sym2.mk_fst_out_snd_out p₁.1, ← Sym2.mk_fst_out_snd_out p₂.1, Sym2.eq_iff]
    rcases (hspec p₁).eq_and_eq_or_eq_and_eq (heq ▸ hspec p₂) with ⟨hx, hy⟩ | ⟨hx, hy⟩
    exacts [Or.inl ⟨Subtype.ext hx, Subtype.ext hy⟩, Or.inr ⟨Subtype.ext hx, Subtype.ext hy⟩]
  have hle : G.toSimpleGraph.edgeSet.ncard ≤ (E(G) \ {1}).ncard := by
    rw [← Nat.card_coe_set_eq, ← Set.ncard_univ]
    exact Set.ncard_le_ncard_of_injOn edgeLift hmem hinj (finite_edgeSet_paGraph f 3 ω).sdiff
  rw [simpleEdgeCount_def]
  exact hle.trans_eq hE'_card

/-- For every edge-step function `f` and sample `ω`, `paGraph f 3 ω` contains no triangles. -/
theorem multigraphTriangleNum_paGraph_three_eq_zero (f : ℝ → ℝ) (ω : PASample) :
    multigraphTriangleNum (paGraph f 3 ω) = 0 := by
  classical
  let G := paGraph f 3 ω
  let _ : Fintype V(G) := (finite_vertexSet_paGraph f 3 ω).fintype
  have hsec := simpleEdgeCount_paGraph_three_le_two f ω
  by_contra hne
  have hpos : 0 < (G.toSimpleGraph.cliqueFinset 3).card := by
    rw [← triangleNum_eq_card_cliqueFinset, ← multigraphTriangleNum_eq_triangleNum]
    exact Nat.pos_of_ne_zero hne
  obtain ⟨S, hS⟩ := Finset.card_pos.mp hpos
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ :=
    SimpleGraph.is3Clique_iff.mp (SimpleGraph.mem_cliqueFinset_iff.mp hS)
  let T : Finset (Sym2 V(G)) := {s(a, b), s(b, c), s(c, a)}
  have hT_card : T.card = 3 := by
    have h12 : s(a, b) ≠ s(b, c) := fun h ↦
      (Sym2.eq_iff.mp h).elim (fun ⟨h1, _⟩ ↦ hab.ne h1) fun ⟨h1, _⟩ ↦ hac.ne h1
    have h13 : s(a, b) ≠ s(c, a) := fun h ↦
      (Sym2.eq_iff.mp h).elim (fun ⟨h1, _⟩ ↦ hac.ne h1) fun ⟨_, h2⟩ ↦ hbc.ne h2
    have h23 : s(b, c) ≠ s(c, a) := fun h ↦
      (Sym2.eq_iff.mp h).elim (fun ⟨h1, _⟩ ↦ hbc.ne h1) fun ⟨h1, _⟩ ↦ hab.ne h1.symm
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  have hT_sub : (T : Set (Sym2 V(G))) ⊆ G.toSimpleGraph.edgeSet := fun e he ↦ by
    simp only [T, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl
    · exact G.toSimpleGraph.mem_edgeSet.mpr hab
    · exact G.toSimpleGraph.mem_edgeSet.mpr hbc
    · exact G.toSimpleGraph.mem_edgeSet.mpr hac.symm
  have h3_le : 3 ≤ simpleEdgeCount G := by
    rw [← hT_card, simpleEdgeCount_def, ← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard hT_sub (Set.toFinite _)
  change 3 ≤ simpleEdgeCount (paGraph f 3 ω) at h3_le
  omega

/-- For every edge-step function `f` and sample `ω`, `paGraph f 3 ω` has zero global clustering
coefficient. -/
theorem multigraphGlobalClustering_paGraph_three_eq_zero (f : ℝ → ℝ) (ω : PASample) :
    multigraphGlobalClustering (paGraph f 3 ω) = 0 := by
  rw [multigraphGlobalClustering_eq_three_mul_div,
    multigraphTriangleNum_paGraph_three_eq_zero, Nat.cast_zero, mul_zero, zero_div]

private lemma one_le_multigraphCliqueNum_paGraph_three (f : ℝ → ℝ) (ω : PASample) :
    1 ≤ multigraphCliqueNum (paGraph f 3 ω) := by
  classical
  have h1 : 1 ∈ V(paGraph f 3 ω) := by rw [vertexSet_paGraph]; exact Or.inl rfl
  let _ : Finite V(paGraph f 3 ω) := (finite_vertexSet_paGraph f 3 ω).to_subtype
  have hcl : (paGraph f 3 ω).toSimpleGraph.IsClique ({⟨1, h1⟩} : Finset V(paGraph f 3 ω)) := by
    simp
  rw [multigraphCliqueNum_def]
  exact (Finset.card_singleton (⟨1, h1⟩ : V(paGraph f 3 ω))).symm.trans_le hcl.card_le_cliqueNum

private lemma zero_lt_one_sub_inv_log_three : 0 < 1 - 1 / Real.log (3 : ℝ) := by
  have hexp3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hlog3 : 1 < Real.log (3 : ℝ) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hexp3
  have hinv : 1 / Real.log (3 : ℝ) < 1 := (div_lt_one (zero_lt_one.trans hlog3)).mpr hlog3
  linarith

private lemma zero_lt_one_sub_div_log {c : ℝ} {M : ℕ} (hM : 2 ≤ M)
    (hexp : Real.exp c < (M : ℝ)) : 0 < 1 - c / Real.log (M : ℝ) := by
  have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < M))
  have hc_lt : c < Real.log (M : ℝ) := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos c) hexp
  linarith [(div_lt_one hlogM_pos).mpr hc_lt]

private lemma paMeasure_real_eq_zero_of_ae_notMem {S : Set PASample}
    (h : ∀ᵐ ω ∂paMeasure, ω ∉ S) : paMeasure.real S = 0 := by
  have hnull : paMeasure S = 0 := by
    simpa only [show {ω : PASample | ¬ ω ∉ S} = S by ext; simp] using ae_iff.mp h
  rw [measureReal_def, hnull, ENNReal.toReal_zero]

private lemma exp_lt_of_ceil_add_one_le {c : ℝ} {K M : ℕ} (hKM : K ≤ M)
    (hK : ⌈Real.exp c⌉₊ + 1 ≤ K) : Real.exp c < (M : ℝ) := by
  have hle : ((⌈Real.exp c⌉₊ + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hKM_R : (K : ℝ) ≤ (M : ℝ) := by exact_mod_cast hKM
  have hceil := Nat.le_ceil (Real.exp c)
  push_cast at hle
  linarith

/-! ### 3. Literal Counterexample Disproofs (Theorems 8, 2, 3 and Corollary 1.3) -/

/-- Strengthened Theorem 8 literal disproof (`triangles.tex:5-8`, `\label{thm:edgesghat}`):
at $\gamma = 1 / 2$ and $\delta = 1 / 4$, no constant $C > 0$ and start time $t_0$ independent of
$f$ can bound $\mathbb{E}[|E(\widehat{G}_t(f))|] \le C\, t^{1 - \gamma + \delta}$ for all
`IsRVEdgeStep f (1 / 2)` and $t \ge \max(1, t_0)$. -/
theorem not_exists_const_indep_f_simpleEdgeCount_le_from :
    ¬ ∃ C > (0 : ℝ), ∃ t₀ : ℕ, ∀ (f : ℝ → ℝ), IsRVEdgeStep f (1 / 2) → ∀ t : ℕ,
      max 1 t₀ ≤ t →
        ∫ ω, (simpleEdgeCount (paGraph f t ω) : ℝ) ∂paMeasure ≤
          C * (t : ℝ) ^ (1 - (1 / 2 : ℝ) + 1 / 4) := by
  rintro ⟨C, _, t₀, hbound⟩
  let K : ℕ := max 2 (max t₀ (⌈2 * C⌉₊ + 1))
  let M : ℕ := K ^ 4
  have hK2 : 2 ≤ K := le_max_left _ _
  have hKM : K ≤ M := Nat.le_self_pow (by norm_num) K
  have hM16 : 16 ≤ M := by
    have : 2 ^ 4 ≤ K ^ 4 := Nat.pow_le_pow_left hK2 4
    simpa [M] using this
  have hM_max : max 1 t₀ ≤ M :=
    max_le (by omega) (((le_max_left _ _).trans (le_max_right _ _)).trans hKM)
  have hKC : 2 * C ≤ (K : ℝ) := (Nat.le_ceil (2 * C)).trans (by
    exact_mod_cast le_trans (Nat.le_succ _) ((le_max_right _ _).trans (le_max_right _ _)))
  let f : ℝ → ℝ := fun s ↦ if 0 < s then min 1 (Real.sqrt ((M : ℝ) / s)) else 1
  have hf : IsRVEdgeStep f (1 / 2) := (isRVEdgeStep_min_one_sqrt_div M (by omega)).1
  have hint : ∫ ω, (simpleEdgeCount (paGraph f M ω) : ℝ) ∂paMeasure = (M : ℝ) - 1 :=
    (ae_looped_tree_observables_min_one_sqrt_div M (by omega)).2
  have hle := hbound f hf M hM_max
  rw [hint] at hle
  have hpow : (M : ℝ) ^ (1 - (1 / 2 : ℝ) + 1 / 4) = (K : ℝ) ^ 3 := by
    have hMcast : (M : ℝ) = (K : ℝ) ^ ((4 : ℕ) : ℝ) := by
      dsimp only [M]; rw [Nat.cast_pow, Real.rpow_natCast]
    rw [hMcast, show (1 - (1 / 2 : ℝ) + 1 / 4 : ℝ) = 3 / 4 by norm_num,
      ← Real.rpow_mul (Nat.cast_nonneg K), show ((4 : ℕ) : ℝ) * (3 / 4 : ℝ) = ((3 : ℕ) : ℝ) by
        norm_num,
      Real.rpow_natCast]
  have hM_eq : (M : ℝ) = (K : ℝ) * (K : ℝ) ^ 3 := by dsimp only [M]; push_cast; ring
  have hCK : C * (K : ℝ) ^ 3 ≤ (M : ℝ) / 2 := by
    rw [hM_eq]; nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) K) 3]
  have hM_real : (16 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM16
  linarith [hpow ▸ hle]

/-- Theorem 8 literal disproof (`triangles.tex:5-8`, `\label{thm:edgesghat}`): at $\gamma = 1 / 2$
and $\delta = 1 / 4$, no constant $C > 0$ independent of $f$ satisfies
$\mathbb{E}[|E(\widehat{G}_t(f))|] \le C\, t^{1 - \gamma + \delta}$ for all
`IsRVEdgeStep f (1 / 2)` and all $t \ge 1$. -/
theorem not_exists_const_indep_f_simpleEdgeCount_le :
    ¬ ∃ C > (0 : ℝ), ∀ (f : ℝ → ℝ), IsRVEdgeStep f (1 / 2) → ∀ t : ℕ, 1 ≤ t →
      ∫ ω, (simpleEdgeCount (paGraph f t ω) : ℝ) ∂paMeasure ≤
        C * (t : ℝ) ^ (1 - (1 / 2 : ℝ) + 1 / 4) :=
  fun ⟨C, hC, h⟩ ↦ not_exists_const_indep_f_simpleEdgeCount_le_from
    ⟨C, hC, 1, fun f hf t ht ↦ h f hf t ((le_max_left 1 1).trans ht)⟩

/-- Strengthened Theorem 2 literal disproof (`intro.tex:98-101`, `\label{thm:clique}`): at
$\gamma = 1 / 2$ and $\delta = 1 / 2$, no constants $c_1, c_2, c_3 > 0$ and start time $t_0$
independent of $f$ satisfy the Theorem 2 clique-number concentration bound for all
`IsRVEdgeStep f (1 / 2)` and $t \ge \max(2, t_0)$. -/
theorem not_exists_const_indep_f_clique_concentration_from :
    ¬ ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∃ c₃ > (0 : ℝ), ∃ t₀ : ℕ,
      ∀ (f : ℝ → ℝ), IsRVEdgeStep f (1 / 2) → ∀ t : ℕ, max 2 t₀ ≤ t →
        1 - c₃ / Real.log (t : ℝ) ≤ paMeasure.real {ω : PASample |
          c₁ * (t : ℝ) ^ ((1 - (1 / 2 : ℝ)) * (1 - (1 / 2 : ℝ)) / 2) ≤
            (multigraphCliqueNum (paGraph f t ω) : ℝ) ∧
          (multigraphCliqueNum (paGraph f t ω) : ℝ) ≤
            c₂ * (t : ℝ) ^ ((1 - (1 / 2 : ℝ)) * (1 + (1 / 2 : ℝ)) / 2)} := by
  rintro ⟨c₁, hc₁, c₂, _, c₃, _, t₀, hbound⟩
  let K : ℕ := max 2 (max t₀ (max (⌈2 / c₁⌉₊ + 1) (⌈Real.exp c₃⌉₊ + 1)))
  let M : ℕ := K ^ 8
  have hK2 : 2 ≤ K := le_max_left _ _
  have hKM : K ≤ M := Nat.le_self_pow (by norm_num) K
  have hM3 : 3 ≤ M := by
    have : 2 ^ 8 ≤ K ^ 8 := Nat.pow_le_pow_left hK2 8
    dsimp only [M]; omega
  have hM_max : max 2 t₀ ≤ M :=
    max_le (by omega) (((le_max_left _ _).trans (le_max_right _ _)).trans hKM)
  have hc₁K : 2 < c₁ * (K : ℝ) := by
    have hle : ((⌈2 / c₁⌉₊ + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have h1 : 2 / c₁ < (K : ℝ) := by
      have hceil := Nat.le_ceil (2 / c₁)
      push_cast at hle; linarith
    exact (div_lt_iff₀ hc₁).mp h1 |>.trans_eq (mul_comm _ _)
  have hexp_M : Real.exp c₃ < (M : ℝ) := exp_lt_of_ceil_add_one_le hKM
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hrhs_pos := zero_lt_one_sub_div_log (by omega : 2 ≤ M) hexp_M
  let f : ℝ → ℝ := fun s ↦ if 0 < s then min 1 (Real.sqrt ((M : ℝ) / s)) else 1
  have hf : IsRVEdgeStep f (1 / 2) := (isRVEdgeStep_min_one_sqrt_div M (by omega)).1
  have hae := (ae_looped_tree_observables_min_one_sqrt_div M hM3).1
  have hpow : (M : ℝ) ^ ((1 - (1 / 2 : ℝ)) * (1 - (1 / 2 : ℝ)) / 2) = (K : ℝ) := by
    have hMcast : (M : ℝ) = (K : ℝ) ^ ((8 : ℕ) : ℝ) := by
      dsimp only [M]; rw [Nat.cast_pow, Real.rpow_natCast]
    rw [hMcast, show (1 - (1 / 2 : ℝ)) * (1 - (1 / 2 : ℝ)) / 2 = (1 / 8 : ℝ) by norm_num,
      ← Real.rpow_mul (Nat.cast_nonneg K), show ((8 : ℕ) : ℝ) * (1 / 8 : ℝ) = 1 by norm_num,
      Real.rpow_one]
  have hprob0 : paMeasure.real {ω : PASample |
      c₁ * (M : ℝ) ^ ((1 - (1 / 2 : ℝ)) * (1 - (1 / 2 : ℝ)) / 2) ≤
        (multigraphCliqueNum (paGraph f M ω) : ℝ) ∧
      (multigraphCliqueNum (paGraph f M ω) : ℝ) ≤
        c₂ * (M : ℝ) ^ ((1 - (1 / 2 : ℝ)) * (1 + (1 / 2 : ℝ)) / 2)} = 0 := by
    refine paMeasure_real_eq_zero_of_ae_notMem (hae.mono fun ω hω hmem ↦ ?_)
    simp only [mem_ofPred_eq] at hmem
    dsimp only [f] at hmem
    rw [hω.2.1, Nat.cast_ofNat, hpow] at hmem
    linarith [hmem.1]
  linarith [hbound f hf M hM_max]

/-- Theorem 2 literal disproof (`intro.tex:98-101`, `\label{thm:clique}`): at $\gamma = 1 / 2$
and $\delta = 1 / 2$, no constants $c_1, c_2, c_3 > 0$ independent of $f$ satisfy the Theorem 2
clique-number concentration bound for all `IsRVEdgeStep f (1 / 2)` and all $t \ge 2$. -/
theorem not_exists_const_indep_f_clique_concentration :
    ¬ ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∃ c₃ > (0 : ℝ),
      ∀ (f : ℝ → ℝ), IsRVEdgeStep f (1 / 2) → ∀ t : ℕ, 2 ≤ t →
        1 - c₃ / Real.log (t : ℝ) ≤ paMeasure.real {ω : PASample |
          c₁ * (t : ℝ) ^ ((1 - (1 / 2 : ℝ)) * (1 - (1 / 2 : ℝ)) / 2) ≤
            (multigraphCliqueNum (paGraph f t ω) : ℝ) ∧
          (multigraphCliqueNum (paGraph f t ω) : ℝ) ≤
            c₂ * (t : ℝ) ^ ((1 - (1 / 2 : ℝ)) * (1 + (1 / 2 : ℝ)) / 2)} :=
  fun ⟨c₁, hc₁, c₂, hc₂, c₃, hc₃, h⟩ ↦ not_exists_const_indep_f_clique_concentration_from
    ⟨c₁, hc₁, c₂, hc₂, c₃, hc₃, 2, fun f hf t ht ↦ h f hf t ((le_max_left 2 2).trans ht)⟩

/-- Theorem 3 literal disproof, part (a) (`intro.tex:134-137`, `\label{thm:clustering}`):
for every `f`, `γ`, `δ`, `c₁ > 0`, and `c₂`, at $t = 3$ the global clustering event has probability
`0 < 1 - 1 / Real.log 3`, refuting the literal numerator-`1` statement even with $f$-dependent
constants. -/
theorem not_forall_clustering_numerator_one_at_three :
    (∀ (f : ℝ → ℝ) (γ δ c₁ c₂ : ℝ), 0 < c₁ →
      paMeasure.real {ω : PASample |
        c₁ * (3 : ℝ) ^ (-(1 - γ) * (1 + δ) / 2) ≤
          multigraphGlobalClustering (paGraph f 3 ω) ∧
        multigraphGlobalClustering (paGraph f 3 ω) ≤
          c₂ * (3 : ℝ) ^ (-(1 - γ) * (1 - δ) / 2)} = 0) ∧
    0 < 1 - 1 / Real.log (3 : ℝ) ∧
    ¬ ∀ (f : ℝ → ℝ) (γ : ℝ), IsRVEdgeStep f γ → γ ∈ Ico (0 : ℝ) 1 →
      ∀ δ ∈ Ioo (0 : ℝ) 1, ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ t : ℕ, 2 ≤ t →
        1 - 1 / Real.log (t : ℝ) ≤ paMeasure.real {ω : PASample |
          c₁ * (t : ℝ) ^ (-(1 - γ) * (1 + δ) / 2) ≤
            multigraphGlobalClustering (paGraph f t ω) ∧
          multigraphGlobalClustering (paGraph f t ω) ≤
            c₂ * (t : ℝ) ^ (-(1 - γ) * (1 - δ) / 2)} := by
  have huniv : ∀ (f : ℝ → ℝ) (γ δ c₁ c₂ : ℝ), 0 < c₁ →
      paMeasure.real {ω : PASample |
        c₁ * (3 : ℝ) ^ (-(1 - γ) * (1 + δ) / 2) ≤
          multigraphGlobalClustering (paGraph f 3 ω) ∧
        multigraphGlobalClustering (paGraph f 3 ω) ≤
          c₂ * (3 : ℝ) ^ (-(1 - γ) * (1 - δ) / 2)} = 0 := fun f γ δ c₁ _ hc₁ ↦ by
    refine paMeasure_real_eq_zero_of_ae_notMem (Eventually.of_forall fun ω hmem ↦ ?_)
    simp only [mem_ofPred_eq] at hmem
    rw [multigraphGlobalClustering_paGraph_three_eq_zero] at hmem
    have hpos : 0 < c₁ * (3 : ℝ) ^ (-(1 - γ) * (1 + δ) / 2) :=
      mul_pos hc₁ (Real.rpow_pos_of_pos (by norm_num) _)
    linarith [hmem.1]
  refine ⟨huniv, zero_lt_one_sub_inv_log_three, fun h ↦ ?_⟩
  let f : ℝ → ℝ := fun s ↦ (max s 0 + 1) ^ (-(1 / 2 : ℝ))
  have hf : IsRVEdgeStep f (1 / 2) := isRVEdgeStep_shifted_rpow (by norm_num) le_rfl
  obtain ⟨c₁, hc₁, c₂, _, hbound⟩ := h f (1 / 2) hf (by norm_num) (1 / 2) (by norm_num)
  have h3 := hbound 3 (by omega)
  push_cast at h3
  rw [huniv f (1 / 2) (1 / 2) c₁ c₂ hc₁] at h3
  linarith [zero_lt_one_sub_inv_log_three]

/-- Strengthened Theorem 3 literal disproof, part (b) (`intro.tex:134-137`,
`\label{thm:clustering}`): even allowing an arbitrary $c_3 > 0$ and start time $t_0$ independent of
$f$, no constants $(c_1, c_2, c_3, t_0)$ independent of $f$ work at $\gamma = 1 / 2$ and
$\delta = 1 / 2$. -/
theorem not_exists_const_indep_f_clustering_concentration_from :
    ¬ ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∃ c₃ > (0 : ℝ), ∃ t₀ : ℕ,
      ∀ (f : ℝ → ℝ), IsRVEdgeStep f (1 / 2) → ∀ t : ℕ, max 2 t₀ ≤ t →
        1 - c₃ / Real.log (t : ℝ) ≤ paMeasure.real {ω : PASample |
          c₁ * (t : ℝ) ^ (-(1 - (1 / 2 : ℝ)) * (1 + (1 / 2 : ℝ)) / 2) ≤
            multigraphGlobalClustering (paGraph f t ω) ∧
          multigraphGlobalClustering (paGraph f t ω) ≤
            c₂ * (t : ℝ) ^ (-(1 - (1 / 2 : ℝ)) * (1 - (1 / 2 : ℝ)) / 2)} := by
  rintro ⟨c₁, hc₁, c₂, _, c₃, _, t₀, hbound⟩
  let M : ℕ := max 3 (max t₀ (⌈Real.exp c₃⌉₊ + 1))
  have hM3 : 3 ≤ M := le_max_left _ _
  have hM_max : max 2 t₀ ≤ M :=
    max_le (by omega) ((le_max_left _ _).trans (le_max_right _ _))
  have hexp_M : Real.exp c₃ < (M : ℝ) :=
    exp_lt_of_ceil_add_one_le le_rfl ((le_max_right _ _).trans (le_max_right _ _))
  have hrhs_pos := zero_lt_one_sub_div_log (by omega : 2 ≤ M) hexp_M
  let f : ℝ → ℝ := fun s ↦ if 0 < s then min 1 (Real.sqrt ((M : ℝ) / s)) else 1
  have hf : IsRVEdgeStep f (1 / 2) := (isRVEdgeStep_min_one_sqrt_div M (by omega)).1
  have hae := (ae_looped_tree_observables_min_one_sqrt_div M hM3).1
  have hprob0 : paMeasure.real {ω : PASample |
      c₁ * (M : ℝ) ^ (-(1 - (1 / 2 : ℝ)) * (1 + (1 / 2 : ℝ)) / 2) ≤
        multigraphGlobalClustering (paGraph f M ω) ∧
      multigraphGlobalClustering (paGraph f M ω) ≤
        c₂ * (M : ℝ) ^ (-(1 - (1 / 2 : ℝ)) * (1 - (1 / 2 : ℝ)) / 2)} = 0 := by
    refine paMeasure_real_eq_zero_of_ae_notMem (hae.mono fun ω hω hmem ↦ ?_)
    simp only [mem_ofPred_eq] at hmem
    dsimp only [f] at hmem
    rw [hω.2.2.2] at hmem
    have hpos : 0 < c₁ * (M : ℝ) ^ (-(1 - (1 / 2 : ℝ)) * (1 + (1 / 2 : ℝ)) / 2) :=
      mul_pos hc₁ (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < M)) _)
    linarith [hmem.1]
  linarith [hbound f hf M hM_max]

/-- Theorem 3 literal disproof, part (b) (`intro.tex:134-137`, `\label{thm:clustering}`):
even allowing an arbitrary $c_3 > 0$, no constants $(c_1, c_2, c_3)$ independent of $f$ satisfy
the Theorem 3 clustering concentration bound for all `IsRVEdgeStep f (1 / 2)` and all $t \ge 2$. -/
theorem not_exists_const_indep_f_clustering_concentration :
    ¬ ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∃ c₃ > (0 : ℝ),
      ∀ (f : ℝ → ℝ), IsRVEdgeStep f (1 / 2) → ∀ t : ℕ, 2 ≤ t →
        1 - c₃ / Real.log (t : ℝ) ≤ paMeasure.real {ω : PASample |
          c₁ * (t : ℝ) ^ (-(1 - (1 / 2 : ℝ)) * (1 + (1 / 2 : ℝ)) / 2) ≤
            multigraphGlobalClustering (paGraph f t ω) ∧
          multigraphGlobalClustering (paGraph f t ω) ≤
            c₂ * (t : ℝ) ^ (-(1 - (1 / 2 : ℝ)) * (1 - (1 / 2 : ℝ)) / 2)} :=
  fun ⟨c₁, hc₁, c₂, hc₂, c₃, hc₃, h⟩ ↦ not_exists_const_indep_f_clustering_concentration_from
    ⟨c₁, hc₁, c₂, hc₂, c₃, hc₃, 2, fun f hf t ht ↦ h f hf t ((le_max_left 2 2).trans ht)⟩

/-- Corollary 1.3 literal disproof, part (a) (`intro.tex:157-160`, `\label{cor:inverserel}`):
for every `f`, `δ`, `c₁ > 0`, and `c₂`, at $t = 3$ the inverse-relation event has probability
`0 < 1 - 1 / Real.log 3`, refuting the literal numerator-`1` statement even with $f$-dependent
constants. -/
theorem not_forall_inverseRel_numerator_one_at_three :
    (∀ (f : ℝ → ℝ) (δ c₁ c₂ : ℝ), 0 < c₁ →
      paMeasure.real {ω : PASample |
        c₁ / (multigraphCliqueNum (paGraph f 3 ω) : ℝ) ^ (1 + δ) ≤
          multigraphGlobalClustering (paGraph f 3 ω) ∧
        multigraphGlobalClustering (paGraph f 3 ω) ≤
          c₂ / (multigraphCliqueNum (paGraph f 3 ω) : ℝ) ^ (1 - δ)} = 0) ∧
    0 < 1 - 1 / Real.log (3 : ℝ) ∧
    ¬ ∀ (f : ℝ → ℝ) (γ : ℝ), IsRVEdgeStep f γ → γ ∈ Ico (0 : ℝ) 1 →
      ∀ δ ∈ Ioo (0 : ℝ) 1, ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ t : ℕ, 2 ≤ t →
        1 - 1 / Real.log (t : ℝ) ≤ paMeasure.real {ω : PASample |
          c₁ / (multigraphCliqueNum (paGraph f t ω) : ℝ) ^ (1 + δ) ≤
            multigraphGlobalClustering (paGraph f t ω) ∧
          multigraphGlobalClustering (paGraph f t ω) ≤
            c₂ / (multigraphCliqueNum (paGraph f t ω) : ℝ) ^ (1 - δ)} := by
  have huniv : ∀ (f : ℝ → ℝ) (δ c₁ c₂ : ℝ), 0 < c₁ →
      paMeasure.real {ω : PASample |
        c₁ / (multigraphCliqueNum (paGraph f 3 ω) : ℝ) ^ (1 + δ) ≤
          multigraphGlobalClustering (paGraph f 3 ω) ∧
        multigraphGlobalClustering (paGraph f 3 ω) ≤
          c₂ / (multigraphCliqueNum (paGraph f 3 ω) : ℝ) ^ (1 - δ)} = 0 := fun f δ c₁ _ hc₁ ↦ by
    refine paMeasure_real_eq_zero_of_ae_notMem (Eventually.of_forall fun ω hmem ↦ ?_)
    simp only [mem_ofPred_eq] at hmem
    rw [multigraphGlobalClustering_paGraph_three_eq_zero] at hmem
    have hcliq : (0 : ℝ) < (multigraphCliqueNum (paGraph f 3 ω) : ℝ) := by
      exact_mod_cast one_le_multigraphCliqueNum_paGraph_three f ω
    have hpos : 0 < c₁ / (multigraphCliqueNum (paGraph f 3 ω) : ℝ) ^ (1 + δ) :=
      div_pos hc₁ (Real.rpow_pos_of_pos hcliq _)
    linarith [hmem.1]
  refine ⟨huniv, zero_lt_one_sub_inv_log_three, fun h ↦ ?_⟩
  let f : ℝ → ℝ := fun s ↦ (max s 0 + 1) ^ (-(1 / 2 : ℝ))
  have hf : IsRVEdgeStep f (1 / 2) := isRVEdgeStep_shifted_rpow (by norm_num) le_rfl
  obtain ⟨c₁, hc₁, c₂, _, hbound⟩ := h f (1 / 2) hf (by norm_num) (1 / 2) (by norm_num)
  have h3 := hbound 3 (by omega)
  push_cast at h3
  rw [huniv f (1 / 2) c₁ c₂ hc₁] at h3
  linarith [zero_lt_one_sub_inv_log_three]

/-- Strengthened Corollary 1.3 literal disproof, part (b) (`intro.tex:157-160`,
`\label{cor:inverserel}`): even allowing an arbitrary $c_3 > 0$ and start time $t_0$ independent of
$f$, no constants $(c_1, c_2, c_3, t_0)$ independent of $f$ work at $\gamma = 1 / 2$ and
$\delta = 1 / 2$. -/
theorem not_exists_const_indep_f_inverseRel_concentration_from :
    ¬ ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∃ c₃ > (0 : ℝ), ∃ t₀ : ℕ,
      ∀ (f : ℝ → ℝ), IsRVEdgeStep f (1 / 2) → ∀ t : ℕ, max 2 t₀ ≤ t →
        1 - c₃ / Real.log (t : ℝ) ≤ paMeasure.real {ω : PASample |
          c₁ / (multigraphCliqueNum (paGraph f t ω) : ℝ) ^ (1 + (1 / 2 : ℝ)) ≤
            multigraphGlobalClustering (paGraph f t ω) ∧
          multigraphGlobalClustering (paGraph f t ω) ≤
            c₂ / (multigraphCliqueNum (paGraph f t ω) : ℝ) ^ (1 - (1 / 2 : ℝ))} := by
  rintro ⟨c₁, hc₁, c₂, _, c₃, _, t₀, hbound⟩
  let M : ℕ := max 3 (max t₀ (⌈Real.exp c₃⌉₊ + 1))
  have hM3 : 3 ≤ M := le_max_left _ _
  have hM_max : max 2 t₀ ≤ M :=
    max_le (by omega) ((le_max_left _ _).trans (le_max_right _ _))
  have hexp_M : Real.exp c₃ < (M : ℝ) :=
    exp_lt_of_ceil_add_one_le le_rfl ((le_max_right _ _).trans (le_max_right _ _))
  have hrhs_pos := zero_lt_one_sub_div_log (by omega : 2 ≤ M) hexp_M
  let f : ℝ → ℝ := fun s ↦ if 0 < s then min 1 (Real.sqrt ((M : ℝ) / s)) else 1
  have hf : IsRVEdgeStep f (1 / 2) := (isRVEdgeStep_min_one_sqrt_div M (by omega)).1
  have hae := (ae_looped_tree_observables_min_one_sqrt_div M hM3).1
  have hprob0 : paMeasure.real {ω : PASample |
      c₁ / (multigraphCliqueNum (paGraph f M ω) : ℝ) ^ (1 + (1 / 2 : ℝ)) ≤
        multigraphGlobalClustering (paGraph f M ω) ∧
      multigraphGlobalClustering (paGraph f M ω) ≤
        c₂ / (multigraphCliqueNum (paGraph f M ω) : ℝ) ^ (1 - (1 / 2 : ℝ))} = 0 := by
    refine paMeasure_real_eq_zero_of_ae_notMem (hae.mono fun ω hω hmem ↦ ?_)
    simp only [mem_ofPred_eq] at hmem
    dsimp only [f] at hmem
    rw [hω.2.1, hω.2.2.2, Nat.cast_ofNat] at hmem
    have hpos : 0 < c₁ / (2 : ℝ) ^ (1 + (1 / 2 : ℝ)) :=
      div_pos hc₁ (Real.rpow_pos_of_pos (by norm_num) _)
    linarith [hmem.1]
  linarith [hbound f hf M hM_max]

/-- Corollary 1.3 literal disproof, part (b) (`intro.tex:157-160`, `\label{cor:inverserel}`):
even allowing an arbitrary $c_3 > 0$, no constants $(c_1, c_2, c_3)$ independent of $f$ satisfy
the Corollary 1.3 inverse-relation bound for all `IsRVEdgeStep f (1 / 2)` and all $t \ge 2$. -/
theorem not_exists_const_indep_f_inverseRel_concentration :
    ¬ ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∃ c₃ > (0 : ℝ),
      ∀ (f : ℝ → ℝ), IsRVEdgeStep f (1 / 2) → ∀ t : ℕ, 2 ≤ t →
        1 - c₃ / Real.log (t : ℝ) ≤ paMeasure.real {ω : PASample |
          c₁ / (multigraphCliqueNum (paGraph f t ω) : ℝ) ^ (1 + (1 / 2 : ℝ)) ≤
            multigraphGlobalClustering (paGraph f t ω) ∧
          multigraphGlobalClustering (paGraph f t ω) ≤
            c₂ / (multigraphCliqueNum (paGraph f t ω) : ℝ) ^ (1 - (1 / 2 : ℝ))} :=
  fun ⟨c₁, hc₁, c₂, hc₂, c₃, hc₃, h⟩ ↦ not_exists_const_indep_f_inverseRel_concentration_from
    ⟨c₁, hc₁, c₂, hc₂, c₃, hc₃, 2, fun f hf t ht ↦ h f hf t ((le_max_left 2 2).trans ht)⟩

/-! ### 4. Intended-Domain Non-Vacuity and Positive-Probability Triangle Witnesses -/

private lemma paMeasure_coord_preimage (s : ℕ) (i : Fin 3) {T : Set ℝ} (hT : MeasurableSet T) :
    paMeasure ((fun ω : PASample ↦ ω s i) ⁻¹' T) = unitUniform T := by
  fin_cases i
  · rw [← (hasLaw_coinU s).map_eq, Measure.map_apply (measurable_coinU s) hT]; rfl
  · rw [← (hasLaw_attachW s).map_eq, Measure.map_apply (measurable_attachW s) hT]; rfl
  · rw [← (hasLaw_labelV s).map_eq, Measure.map_apply (measurable_labelV s) hT]; rfl

private lemma paMeasure_real_coord_box_pos (S : Finset (ℕ × Fin 3)) (a b : ℕ × Fin 3 → ℝ)
    (ha : ∀ p ∈ S, 0 ≤ a p) (hab : ∀ p ∈ S, a p < b p) (hb : ∀ p ∈ S, b p ≤ 1) :
    0 < paMeasure.real (⋂ p ∈ S, (fun ω : PASample ↦ ω p.1 p.2) ⁻¹' Ico (a p) (b p)) := by
  have hmeas : ∀ p ∈ S, MeasurableSet (Ico (a p) (b p)) := fun _ _ ↦ measurableSet_Ico
  have heq : paMeasure (⋂ p ∈ S, (fun ω : PASample ↦ ω p.1 p.2) ⁻¹' Ico (a p) (b p)) =
      ∏ p ∈ S, unitUniform (Ico (a p) (b p)) := by
    rw [iIndepFun_paMeasure_coord.measure_inter_preimage_eq_mul S hmeas]
    exact Finset.prod_congr rfl fun p hp ↦ paMeasure_coord_preimage p.1 p.2 (hmeas p hp)
  have hprod_pos : 0 < ∏ p ∈ S, unitUniform.real (Ico (a p) (b p)) := by
    refine Finset.prod_pos fun p hp ↦ ?_
    rw [unitUniform_real_Ico (ha p hp) (hab p hp).le (hb p hp)]
    linarith [hab p hp]
  rw [measureReal_def, heq, ENNReal.toReal_prod]
  simpa [measureReal_def] using hprod_pos

private noncomputable def triGraph4 : Graph ℕ ℕ :=
  addLink (addLink (addLink initialPAGraph 2 1 2) 3 1 3) 4 2 3

private lemma triGraph4_observables :
    3 ≤ multigraphCliqueNum triGraph4 ∧ 1 ≤ multigraphTriangleNum triGraph4 ∧
      0 < multigraphGlobalClustering triGraph4 := by
  classical
  let G₂ := addLink initialPAGraph 2 1 2
  let G₃ := addLink G₂ 3 1 3
  have he₂ : (2 : ℕ) ∉ E(initialPAGraph) := by simp
  have he₃ : (3 : ℕ) ∉ E(G₂) := by rw [edgeSet_addLink he₂]; simp
  have he₄ : (4 : ℕ) ∉ E(G₃) := by rw [edgeSet_addLink he₃, edgeSet_addLink he₂]; simp
  have hV₂ : V(G₂) = {1, 2} := by rw [vertexSet_addLink he₂]; ext; simp; tauto
  have hV₃ : V(G₃) = {1, 2, 3} := by rw [vertexSet_addLink he₃, hV₂]; ext; simp; tauto
  have hV₄ : V(triGraph4) = {1, 2, 3} := by
    change V(addLink G₃ 4 2 3) = {1, 2, 3}; rw [vertexSet_addLink he₄, hV₃]; ext; simp
  have hV₄_fin : V(triGraph4).Finite := by
    rw [hV₄]; exact ((Set.finite_singleton 3).insert 2).insert 1
  have h1 : 1 ∈ V(triGraph4) := by rw [hV₄]; simp
  have h2 : 2 ∈ V(triGraph4) := by rw [hV₄]; simp
  have h3 : 3 ∈ V(triGraph4) := by rw [hV₄]; simp
  have hle₂₃ : G₂ ≤ G₃ := le_addLink G₂ 3 1 3
  have hle₃₄ : G₃ ≤ triGraph4 := le_addLink G₃ 4 2 3
  have h12 : triGraph4.Adj 1 2 :=
    ⟨2, hle₃₄.isLink_mono (hle₂₃.isLink_mono ((isLink_addLink he₂ 1 2).mpr (Or.inl ⟨rfl, rfl⟩)))⟩
  have h13 : triGraph4.Adj 1 3 :=
    ⟨3, hle₃₄.isLink_mono ((isLink_addLink he₃ 1 3).mpr (Or.inl ⟨rfl, rfl⟩))⟩
  have h23 : triGraph4.Adj 2 3 := ⟨4, (isLink_addLink he₄ 2 3).mpr (Or.inl ⟨rfl, rfl⟩)⟩
  let v₁ : V(triGraph4) := ⟨1, h1⟩; let v₂ : V(triGraph4) := ⟨2, h2⟩
  let v₃ : V(triGraph4) := ⟨3, h3⟩
  have h12' : triGraph4.toSimpleGraph.Adj v₁ v₂ := ⟨by simp [v₁, v₂], h12⟩
  have h13' : triGraph4.toSimpleGraph.Adj v₁ v₃ := ⟨by simp [v₁, v₃], h13⟩
  have h23' : triGraph4.toSimpleGraph.Adj v₂ v₃ := ⟨by simp [v₂, v₃], h23⟩
  let S : Finset V(triGraph4) := {v₁, v₂, v₃}
  have hS_cl : triGraph4.toSimpleGraph.IsClique S := by
    rw [Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton]
    intro x hx y hy hxy; simp only [mem_insert_iff, mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hxy | exact h12' | exact h12'.symm
      | exact h13' | exact h13'.symm | exact h23' | exact h23'.symm
  have hS_card : S.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [v₁, v₂, v₃]),
      Finset.card_insert_of_notMem (by simp [v₂, v₃]), Finset.card_singleton]
  let _ : Fintype V(triGraph4) := hV₄_fin.fintype
  have hcliq : 3 ≤ multigraphCliqueNum triGraph4 := by
    rw [multigraphCliqueNum_def]; exact hS_card ▸ hS_cl.card_le_cliqueNum
  have htri : 1 ≤ multigraphTriangleNum triGraph4 := by
    simpa using (Nat.choose_le_choose 3 hcliq).trans
      (choose_three_multigraphCliqueNum_le_multigraphTriangleNum hV₄_fin)
  have hdeg1 : 2 ≤ triGraph4.toSimpleGraph.degree v₁ := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : ({v₂, v₃} : Finset V(triGraph4)) ⊆ triGraph4.toSimpleGraph.neighborFinset v₁ := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [SimpleGraph.mem_neighborFinset]; rcases hx with rfl | rfl; exacts [h12', h13']
    exact (Finset.card_pair (by simp [v₂, v₃])).symm.trans_le (Finset.card_le_card hsub)
  have hch : 1 ≤ multigraphCherryNum triGraph4 := by
    simpa using (Nat.choose_le_choose 2 hdeg1).trans
      (choose_two_toSimpleGraph_degree_le_multigraphCherryNum hV₄_fin v₁)
  have hgcc : 0 < multigraphGlobalClustering triGraph4 := by
    rw [multigraphGlobalClustering_eq_three_mul_div]
    exact div_pos (mul_pos (by norm_num) (by exact_mod_cast htri)) (by exact_mod_cast hch)
  exact ⟨hcliq, htri, hgcc⟩

private lemma pos_paMeasure_real_tri_and_tree_four {f : ℝ → ℝ}
    (hf2 : 0 < f 2) (hf2_le : f 2 ≤ 1) (hf3 : 0 < f 3) (hf3_le : f 3 ≤ 1)
    (hf4 : 0 < f 4) (hf4_lt : f 4 < 1) :
    0 < paMeasure.real {ω : PASample |
      3 ≤ multigraphCliqueNum (paGraph f 4 ω) ∧
        1 ≤ multigraphTriangleNum (paGraph f 4 ω) ∧
        0 < multigraphGlobalClustering (paGraph f 4 ω)} ∧
    0 < paMeasure.real {ω : PASample |
      multigraphCliqueNum (paGraph f 4 ω) = 2 ∧
        multigraphTriangleNum (paGraph f 4 ω) = 0 ∧
        multigraphGlobalClustering (paGraph f 4 ω) = 0} := by
  let S_tri : Finset (ℕ × Fin 3) := {(2, 0), (3, 0), (3, 1), (4, 0), (4, 1), (4, 2)}
  let a_tri : ℕ × Fin 3 → ℝ
    | (4, 0) => (1 + f 4) / 2 | (4, 1) => 4 / 6 | (4, 2) => 5 / 6 | _ => 0
  let b_tri : ℕ × Fin 3 → ℝ
    | (2, 0) => f 2 | (3, 0) => f 3 | (3, 1) => 3 / 4 | (4, 1) => 5 / 6 | _ => 1
  have hbox_tri : 0 < paMeasure.real
      (⋂ p ∈ S_tri, (fun ω : PASample ↦ ω p.1 p.2) ⁻¹' Ico (a_tri p) (b_tri p)) := by
    refine paMeasure_real_coord_box_pos S_tri a_tri b_tri ?_ ?_ ?_ <;>
      · intro p hp; simp only [S_tri, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [a_tri, b_tri] <;> linarith
  have hsub_tri :
      (⋂ p ∈ S_tri, (fun ω : PASample ↦ ω p.1 p.2) ⁻¹' Ico (a_tri p) (b_tri p)) ⊆
        {ω : PASample |
          3 ≤ multigraphCliqueNum (paGraph f 4 ω) ∧
          1 ≤ multigraphTriangleNum (paGraph f 4 ω) ∧
          0 < multigraphGlobalClustering (paGraph f 4 ω)} := by
    intro ω hω
    simp only [mem_iInter, mem_preimage, S_tri, Finset.mem_insert, Finset.mem_singleton,
      forall_eq_or_imp, forall_eq, a_tri, b_tri, mem_Ico] at hω
    obtain ⟨hc2, hc3, hw3, hc4, hw4, hv4⟩ := hω
    change 0 ≤ coinU 2 ω ∧ coinU 2 ω < f 2 at hc2
    change 0 ≤ coinU 3 ω ∧ coinU 3 ω < f 3 at hc3
    change 0 ≤ attachW 3 ω ∧ attachW 3 ω < 3 / 4 at hw3
    change (1 + f 4) / 2 ≤ coinU 4 ω ∧ coinU 4 ω < 1 at hc4
    change 4 / 6 ≤ attachW 4 ω ∧ attachW 4 ω < 5 / 6 at hw4
    change 5 / 6 ≤ labelV 4 ω ∧ labelV 4 ω < 1 at hv4
    let G₂ := addLink initialPAGraph 2 1 2
    have he₂ : (2 : ℕ) ∉ E(initialPAGraph) := by simp
    have hD1 : 0 < cumDegree initialPAGraph (1 + 1) := by
      have := cumDegree_paGraph f 1 ω; rw [paGraph_one, max_eq_right le_rfl] at this; omega
    have hs1 : sampleByDegree initialPAGraph 1 (attachW 2 ω) = 1 := by
      have := sampleByDegree_mem_Icc hD1 (attachW 2 ω); omega
    have h2 : paGraph f 2 ω = G₂ := by
      rw [paGraph_succ f (by omega : 1 ≤ 1) ω, paGraph_one]
      dsimp only
      have hle2 : coinU 2 ω ≤ f (((2 : ℕ) : ℝ)) := by
        rw [Nat.cast_ofNat]; exact hc2.2.le
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hle2 h, hs1]
    have hG₂_deg1 : G₂.degree 1 = 3 := by
      rw [degree_addLink (by simp) he₂ 1 2 1, degree_initialPAGraph_one]
      norm_num
    have hG₂_deg2 : G₂.degree 2 = 1 := by
      rw [degree_addLink (by simp) he₂ 1 2 2, initialPAGraph.degree_eq_zero_of_notMem (by simp)]
      norm_num
    have hG₂_cum2 : cumDegree G₂ 2 = 3 := by
      rw [cumDegree_succ le_rfl, cumDegree_one, hG₂_deg1]
    have hG₂_cum3 : cumDegree G₂ 3 = 4 := by
      rw [cumDegree_succ (by omega : 1 ≤ 2), hG₂_cum2, hG₂_deg2]
    have hs2 : sampleByDegree G₂ 2 (attachW 3 ω) = 1 := by
      have hD2 : 0 < cumDegree G₂ (2 + 1) := by rw [hG₂_cum3]; decide
      refine (sampleByDegree_eq_iff_mem_Ico hD2 ⟨hw3.1, by linarith⟩
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).mpr ?_
      rw [cumDegree_one, hG₂_cum2, hG₂_cum3]
      exact ⟨by linarith [hw3.1], by linarith [hw3.2]⟩
    let G₃ := addLink G₂ 3 1 3
    have h3 : paGraph f 3 ω = G₃ := by
      rw [paGraph_succ f (by omega : 1 ≤ 2) ω, h2]
      dsimp only
      have hle3 : coinU 3 ω ≤ f (((3 : ℕ) : ℝ)) := by
        rw [Nat.cast_ofNat]; exact hc3.2.le
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hle3 h, hs2]
    have he₃ : (3 : ℕ) ∉ E(G₂) := by rw [edgeSet_addLink he₂]; simp
    have hE₂_fin : E(G₂).Finite := by
      rw [edgeSet_addLink he₂]; exact (Set.finite_singleton 1).insert 2
    have hG₃_deg1 : G₃.degree 1 = 4 := by
      rw [degree_addLink hE₂_fin he₃ 1 3 1, hG₂_deg1]
      norm_num
    have hG₃_deg2 : G₃.degree 2 = 1 := by
      rw [degree_addLink hE₂_fin he₃ 1 3 2, hG₂_deg2]; decide
    have hG₃_deg3 : G₃.degree 3 = 1 := by
      have h3V : 3 ∉ V(G₂) := by rw [vertexSet_addLink he₂]; simp
      rw [degree_addLink hE₂_fin he₃ 1 3 3, G₂.degree_eq_zero_of_notMem h3V]; decide
    have hG₃_cum2 : cumDegree G₃ 2 = 4 := by
      rw [cumDegree_succ le_rfl, cumDegree_one, hG₃_deg1]
    have hG₃_cum3 : cumDegree G₃ 3 = 5 := by
      rw [cumDegree_succ (by omega : 1 ≤ 2), hG₃_cum2, hG₃_deg2]
    have hG₃_cum4 : cumDegree G₃ 4 = 6 := by
      rw [cumDegree_succ (by omega : 1 ≤ 3), hG₃_cum3, hG₃_deg3]
    have hD3 : 0 < cumDegree G₃ (3 + 1) := by rw [hG₃_cum4]; decide
    have hs3_w : sampleByDegree G₃ 3 (attachW 4 ω) = 2 := by
      refine (sampleByDegree_eq_iff_mem_Ico hD3 ⟨by linarith, by linarith⟩
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).mpr ?_
      rw [hG₃_cum2, hG₃_cum3, hG₃_cum4]
      exact ⟨by linarith [hw4.1], by linarith [hw4.2]⟩
    have hs3_v : sampleByDegree G₃ 3 (labelV 4 ω) = 3 := by
      refine (sampleByDegree_eq_iff_mem_Ico hD3 ⟨by linarith, by linarith⟩
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).mpr ?_
      rw [hG₃_cum3, hG₃_cum4]
      exact ⟨by linarith [hv4.1], by linarith [hv4.2]⟩
    have h4 : paGraph f 4 ω = triGraph4 := by
      rw [paGraph_succ f (by omega : 1 ≤ 3) ω, h3]
      dsimp only
      have hnot4 : ¬ coinU 4 ω ≤ f (((4 : ℕ) : ℝ)) := by norm_num; linarith
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot4, hs3_w, hs3_v]; rfl
    change 3 ≤ multigraphCliqueNum (paGraph f 4 ω) ∧
      1 ≤ multigraphTriangleNum (paGraph f 4 ω) ∧ 0 < multigraphGlobalClustering (paGraph f 4 ω)
    rw [h4]
    exact triGraph4_observables
  let S_tree : Finset (ℕ × Fin 3) := {(2, 0), (3, 0), (4, 0)}
  let b_tree : ℕ × Fin 3 → ℝ | (2, 0) => f 2 | (3, 0) => f 3 | _ => f 4
  have hbox_tree : 0 < paMeasure.real
      (⋂ p ∈ S_tree, (fun ω : PASample ↦ ω p.1 p.2) ⁻¹' Ico (0 : ℝ) (b_tree p)) := by
    refine paMeasure_real_coord_box_pos S_tree (fun _ ↦ 0) b_tree (fun _ _ ↦ le_rfl) ?_ ?_ <;>
      · intro p hp; simp only [S_tree, Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl <;> simp only [b_tree] <;> linarith
  have hsub_tree :
      (⋂ p ∈ S_tree, (fun ω : PASample ↦ ω p.1 p.2) ⁻¹' Ico (0 : ℝ) (b_tree p)) ⊆
        {ω : PASample |
          multigraphCliqueNum (paGraph f 4 ω) = 2 ∧
          multigraphTriangleNum (paGraph f 4 ω) = 0 ∧
          multigraphGlobalClustering (paGraph f 4 ω) = 0} := by
    intro ω hω
    simp only [mem_iInter, mem_preimage, S_tree, Finset.mem_insert, Finset.mem_singleton,
      forall_eq_or_imp, forall_eq, b_tree, mem_Ico] at hω
    obtain ⟨hc2, hc3, hc4⟩ := hω
    have hV_eq : V(paGraph f 4 ω) = ↑(Finset.Icc 1 4) := by
      rw [vertexSet_paGraph]; ext x
      simp only [mem_union, mem_singleton_iff, mem_ofPred_eq, Finset.mem_coe, Finset.mem_Icc]
      refine ⟨fun hx ↦ hx.elim (fun h ↦ h ▸ ⟨le_rfl, by omega⟩) (fun h ↦ ⟨by omega, h.2.1⟩),
        fun ⟨hx1, hx4⟩ ↦ ?_⟩
      have hx_cases : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
      rcases hx_cases with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr ⟨by omega, by omega, by rw [coinU_def]; exact_mod_cast hc2.2.le⟩
      · exact Or.inr ⟨by omega, by omega, by rw [coinU_def]; exact_mod_cast hc3.2.le⟩
      · exact Or.inr ⟨by omega, by omega, by rw [coinU_def]; exact_mod_cast hc4.2.le⟩
    have hE_eq : E(paGraph f 4 ω) = ↑(Finset.Icc 1 4) := by
      rw [edgeSet_paGraph, max_eq_right (by omega : 1 ≤ 4)]
    have hV_card : V(paGraph f 4 ω).ncard = 4 := by
      rw [hV_eq, Set.ncard_coe_finset, Nat.card_Icc]
    have hE_card : E(paGraph f 4 ω).ncard = 4 := by
      rw [hE_eq, Set.ncard_coe_finset, Nat.card_Icc]
    obtain ⟨_, _, hcliq, htri, _, hgcc⟩ := looped_tree_observables
      (connected_paGraph f 4 ω) (finite_vertexSet_paGraph f 4 ω) (finite_edgeSet_paGraph f 4 ω)
      hV_card hE_card (by omega) ⟨1, 1, isLoopAt_one_paGraph f 4 ω⟩
    exact ⟨hcliq, htri, hgcc⟩
  exact ⟨hbox_tri.trans_le (measureReal_mono hsub_tri),
    hbox_tree.trans_le (measureReal_mono hsub_tree)⟩

/-- Intended-domain joint non-vacuity and positive-probability realization witnesses across
`γ = 0` (`isRVEdgeStep_inv_log`), `γ = 1 / 2` (`isRVEdgeStep_shifted_rpow` and plateau witness
`isRVEdgeStep_min_one_sqrt_div`), `δ ∈ (0, 1)`, and `paGraph` at `t = 4`. -/
theorem nonvacuity_isRVEdgeStep_witnesses :
    let f₀ : ℝ → ℝ := fun s ↦ (Real.log (max s 0 + Real.exp 1))⁻¹
    let f₁ : ℝ → ℝ := fun s ↦ (max s 0 + 1) ^ (-(1 / 2 : ℝ))
    let f₄ : ℝ → ℝ := fun s ↦ if 0 < s then min 1 (Real.sqrt ((4 : ℝ) / s)) else 1
    IsRVEdgeStep f₀ 0 ∧ (0 : ℝ) ∈ Ico 0 1 ∧
      IsRVEdgeStep f₁ (1 / 2) ∧ (1 / 2 : ℝ) ∈ Ico 0 1 ∧
      IsRVEdgeStep f₄ (1 / 2) ∧ (1 / 2 : ℝ) ∈ Ioo 0 1 ∧ (1 / 4 : ℝ) ∈ Ioo 0 1 ∧
      0 < paMeasure.real {ω : PASample |
        3 ≤ multigraphCliqueNum (paGraph f₀ 4 ω) ∧
        1 ≤ multigraphTriangleNum (paGraph f₀ 4 ω) ∧
        0 < multigraphGlobalClustering (paGraph f₀ 4 ω)} ∧
      0 < paMeasure.real {ω : PASample |
        multigraphCliqueNum (paGraph f₀ 4 ω) = 2 ∧
        multigraphTriangleNum (paGraph f₀ 4 ω) = 0 ∧
        multigraphGlobalClustering (paGraph f₀ 4 ω) = 0} ∧
      0 < paMeasure.real {ω : PASample |
        3 ≤ multigraphCliqueNum (paGraph f₁ 4 ω) ∧
        1 ≤ multigraphTriangleNum (paGraph f₁ 4 ω) ∧
        0 < multigraphGlobalClustering (paGraph f₁ 4 ω)} ∧
      0 < paMeasure.real {ω : PASample |
        multigraphCliqueNum (paGraph f₁ 4 ω) = 2 ∧
        multigraphTriangleNum (paGraph f₁ 4 ω) = 0 ∧
        multigraphGlobalClustering (paGraph f₁ 4 ω) = 0} ∧
      (∀ᵐ ω ∂paMeasure,
        multigraphCliqueNum (paGraph f₄ 4 ω) = 2 ∧
        multigraphTriangleNum (paGraph f₄ 4 ω) = 0 ∧
        multigraphGlobalClustering (paGraph f₄ 4 ω) = 0) := by
  dsimp only
  let f₀ : ℝ → ℝ := fun s ↦ (Real.log (max s 0 + Real.exp 1))⁻¹
  let f₁ : ℝ → ℝ := fun s ↦ (max s 0 + 1) ^ (-(1 / 2 : ℝ))
  let f₄ : ℝ → ℝ := fun s ↦ if 0 < s then min 1 (Real.sqrt ((4 : ℝ) / s)) else 1
  have hf₀ : IsRVEdgeStep f₀ 0 := isRVEdgeStep_inv_log
  have hf₁ : IsRVEdgeStep f₁ (1 / 2) := isRVEdgeStep_shifted_rpow (by norm_num) le_rfl
  have hf₄ : IsRVEdgeStep f₄ (1 / 2) := (isRVEdgeStep_min_one_sqrt_div 4 (by omega)).1
  have hf₀_4 : f₀ 4 < 1 := by
    have hlog : 1 < Real.log (max (4 : ℝ) 0 + Real.exp 1) := by
      rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 4)]
      nth_rw 1 [← Real.log_exp 1]
      exact Real.log_lt_log (Real.exp_pos 1) (by linarith)
    exact inv_lt_one_of_one_lt₀ hlog
  have hf₁_4 : f₁ 4 < 1 := by
    dsimp only [f₁]
    rw [max_eq_left (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hobs₀ := pos_paMeasure_real_tri_and_tree_four
    (hf₀.2.1 2 (by norm_num)) (hf₀.1.1.le_one (by norm_num))
    (hf₀.2.1 3 (by norm_num)) (hf₀.1.1.le_one (by norm_num))
    (hf₀.2.1 4 (by norm_num)) hf₀_4
  have hobs₁ := pos_paMeasure_real_tri_and_tree_four
    (hf₁.2.1 2 (by norm_num)) (hf₁.1.1.le_one (by norm_num))
    (hf₁.2.1 3 (by norm_num)) (hf₁.1.1.le_one (by norm_num))
    (hf₁.2.1 4 (by norm_num)) hf₁_4
  have hae₄ : ∀ᵐ ω ∂paMeasure,
      multigraphCliqueNum (paGraph f₄ 4 ω) = 2 ∧
      multigraphTriangleNum (paGraph f₄ 4 ω) = 0 ∧
      multigraphGlobalClustering (paGraph f₄ 4 ω) = 0 :=
    (ae_looped_tree_observables_min_one_sqrt_div 4 (by omega)).1.mono
      fun _ hω ↦ ⟨hω.2.1, hω.2.2.1, hω.2.2.2⟩
  exact ⟨hf₀, by norm_num, hf₁, by norm_num, hf₄, by norm_num, by norm_num,
    hobs₀.1, hobs₀.2, hobs₁.1, hobs₁.2, hae₄⟩

end Papers.arxiv_2307_03732
