module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikash Bhattacharjya, Hermie Monterde,
   Hiranmoy Pal, "Quantum walks on blow-up graphs", arXiv:2308.13887 (v1),
   https://arxiv.org/abs/2308.13887. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_13887.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# Strong Cospectrality in Blow-Up Graphs

This module formalizes Section 4 of Bikash Bhattacharjya, Hermie Monterde, and Hiranmoy Pal,
*Quantum walks on blow-up graphs* (`arXiv:2308.13887v1`), under standard Lean axioms.

## Main declarations

- **Theorem 2**:
  `Papers.arxiv_2308_13887.not_areStronglyCospectral_blowUp_of_three_le`,
  `Papers.arxiv_2308_13887.areStronglyCospectral_blowUp_two_iff`,
  `Papers.arxiv_2308_13887.areStronglyCospectral_blowUp_two_eq`.
- **Corollary 1**:
  `Papers.arxiv_2308_13887.areStronglyCospectral_blowUp_two_of_zero_notMem_roots`.
- **Examples 1–2**:
  `Papers.arxiv_2308_13887.areStronglyCospectral_blowUp_two_of_det_ne_zero`,
  `Papers.arxiv_2308_13887.det_adjMatrix_ne_zero_of_isTree_of_isPerfectMatching`,
  `Papers.arxiv_2308_13887.areStronglyCospectral_blowUp_two_of_isTree_of_isPerfectMatching`,
  `Papers.arxiv_2308_13887.det_adjMatrix_pathGraph_two_mul_ne_zero`,
  `Papers.arxiv_2308_13887.areStronglyCospectral_blowUp_two_pathGraph_two_mul`,
  `Papers.arxiv_2308_13887.areStronglyCospectral_blowUp_two_pathGraph_odd_iff`.

## Source correspondence

Corresponds to `arXiv_Version_2.tex` (`arXiv:2308.13887v1`):
- Section 4:
  `not_areStronglyCospectral_blowUp_of_three_le`, `areStronglyCospectral_blowUp_two_iff`,
  `areStronglyCospectral_blowUp_two_eq`, `areStronglyCospectral_blowUp_two_of_zero_notMem_roots`,
  `areStronglyCospectral_blowUp_two_of_det_ne_zero`,
  `det_adjMatrix_ne_zero_of_isTree_of_isPerfectMatching`,
  `areStronglyCospectral_blowUp_two_of_isTree_of_isPerfectMatching`,
  `det_adjMatrix_pathGraph_two_mul_ne_zero`,
  `areStronglyCospectral_blowUp_two_pathGraph_two_mul`,
  `areStronglyCospectral_blowUp_two_pathGraph_odd_iff`.
-/

public section

open Filter SimpleGraph
open scoped Matrix Kronecker Topology

namespace Papers.arxiv_2308_13887

/-! ### Strong Cospectrality in Blow-Up Graphs (Section 4) -/

section StrongCospectrality

private def blowUpSwapIso {V : Type*} [DecidableEq V] (n : ℕ) (G : SimpleGraph V)
    (l m : ZMod n) (u : V) : blowUp n G ≃g blowUp n G where
  toEquiv := Equiv.swap (l, u) (m, u)
  map_rel_iff' {x y} := by
    have hsnd : ∀ z : ZMod n × V, (Equiv.swap (l, u) (m, u) z).2 = z.2 := by
      intro z
      by_cases h1 : z = (l, u)
      · subst h1; simp
      · by_cases h2 : z = (m, u)
        · subst h2; simp
        · simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
    simp only [blowUp_adj, hsnd]

private lemma not_areStronglyCospectral_blowUp_same_fiber {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} [NeZero n] (hn : 3 ≤ n) (G : SimpleGraph V) [DecidableRel G.Adj]
    {l m : ZMod n} (hlm : l ≠ m) (u : V) :
    ¬ (blowUp n G).AreStronglyCospectral (l, u) (m, u) := by
  intro hsc
  have hcard_lt : ({l, m} : Finset (ZMod n)).card < (Finset.univ : Finset (ZMod n)).card := by
    rw [Finset.card_pair hlm, Finset.card_univ, ZMod.card]
    omega
  obtain ⟨k, _, hk_notMem⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk_notMem
  rcases hk_notMem with ⟨hkl, hkm⟩
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h0 := ((blowUp n G).areStronglyCospectral_def (l, u) (m, u)).mp hsc 0
  have hp0 : (blowUp n G).spectralProj 0 =
      1 - ((1 : ℝ) / n) • (allOnesZMod n ℝ ⊗ₖ (1 - G.spectralProj 0)) :=
    spectralProj_blowUp_zero G
  rcases h0 with heq | hneg
  · have hll := congrFun heq (l, u)
    have hneq : ((l, u) : ZMod n × V) ≠ (m, u) := fun h ↦ hlm (congrArg Prod.fst h)
    simp only [Matrix.mulVec_single_one, Matrix.col_apply, hp0, Matrix.sub_apply,
      Matrix.one_apply_eq, Matrix.one_apply_ne hneq, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      allOnesZMod_apply, one_mul, smul_eq_mul] at hll
    linarith
  · have hkl_eq := congrFun hneg (k, u)
    have hneq1 : ((k, u) : ZMod n × V) ≠ (l, u) := fun h ↦ hkl (congrArg Prod.fst h)
    have hneq2 : ((k, u) : ZMod n × V) ≠ (m, u) := fun h ↦ hkm (congrArg Prod.fst h)
    simp only [Pi.neg_apply, Matrix.mulVec_single_one, Matrix.col_apply, hp0, Matrix.sub_apply,
      Matrix.one_apply_eq, Matrix.one_apply_ne hneq1, Matrix.one_apply_ne hneq2, Matrix.smul_apply,
      Matrix.kroneckerMap_apply, allOnesZMod_apply, one_mul, smul_eq_mul] at hkl_eq
    have hproj1 : G.spectralProj 0 u u = 1 := by
      have hmul0 : (1 / (n : ℝ)) * (1 - G.spectralProj 0 u u) = 0 := by linarith
      have hsub0 : 1 - G.spectralProj 0 u u = 0 :=
        (mul_eq_zero.mp hmul0).resolve_left (by positivity)
      linarith
    have hll := congrFun hneg (l, u)
    have hneq3 : ((l, u) : ZMod n × V) ≠ (m, u) := fun h ↦ hlm (congrArg Prod.fst h)
    simp only [Pi.neg_apply, Matrix.mulVec_single_one, Matrix.col_apply, hp0, Matrix.sub_apply,
      Matrix.one_apply_eq, Matrix.one_apply_ne hneq3, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      allOnesZMod_apply, smul_eq_mul, hproj1, sub_self, mul_zero] at hll
    linarith

/-- **Theorem 2, Part 1**: For `n ≥ 3`, `blowUp n G` contains no pair of distinct
strongly cospectral vertices. -/
theorem not_areStronglyCospectral_blowUp_of_three_le {V : Type*} [Fintype V] [DecidableEq V]
    {n : ℕ} [NeZero n] (hn : 3 ≤ n) (G : SimpleGraph V) [DecidableRel G.Adj]
    {p q : ZMod n × V} (hpq : p ≠ q) :
    ¬ (blowUp n G).AreStronglyCospectral p q := by
  intro hsc
  by_cases hp2 : p.2 = q.2
  · have hp1 : p.1 ≠ q.1 := fun h ↦ hpq (Prod.ext h hp2)
    have hp_eq : p = (p.1, q.2) := Prod.ext rfl hp2
    have hq_eq : q = (q.1, q.2) := rfl
    rw [hp_eq, hq_eq] at hsc
    exact not_areStronglyCospectral_blowUp_same_fiber hn G hp1 q.2 hsc
  · have : Fact (1 < n) := ⟨by omega⟩
    let m' : ZMod n := q.1 + 1
    have hqm' : q.1 ≠ m' := fun h ↦ one_ne_zero (α := ZMod n)
      (by simpa [m'] using congrArg (fun x : ZMod n ↦ x - q.1) h)
    let e := blowUpSwapIso n G q.1 m' q.2
    have hpa : p ≠ q := fun h ↦ hp2 (congrArg Prod.snd h)
    have hpb : p ≠ (m', q.2) := fun h ↦ hp2 (by simpa using congrArg Prod.snd h)
    have hep : e p = p := Equiv.swap_apply_of_ne_of_ne hpa hpb
    have heq : e q = (m', q.2) := Equiv.swap_apply_left _ _
    have hsc' : (blowUp n G).AreStronglyCospectral p (m', q.2) := by
      rw [← hep, ← heq]
      exact (e.areStronglyCospectral_iff p q).mpr hsc
    exact not_areStronglyCospectral_blowUp_same_fiber hn G hqm' q.2 (hsc.symm.trans hsc')

/-- **Theorem 2, Part 2 (iff)**: For `n = 2`, `(0, u)` and `(1, u)` are strongly
cospectral in `blowUp 2 G` if and only if `0 ∉ G.eigenvalueSupport u`. -/
theorem areStronglyCospectral_blowUp_two_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (blowUp 2 G).AreStronglyCospectral (0, u) (1, u) ↔ 0 ∉ G.eigenvalueSupport u := by
  have hp0 : (blowUp 2 G).spectralProj 0 =
      1 - ((1 : ℝ) / 2) • (allOnesZMod 2 ℝ ⊗ₖ (1 - G.spectralProj 0)) :=
    spectralProj_blowUp_zero G
  have h01 : ((0, u) : ZMod 2 × V) ≠ (1, u) := fun h ↦ by cases h
  rw [G.mem_eigenvalueSupport_iff, not_not, (blowUp 2 G).areStronglyCospectral_def]
  constructor
  · intro hsc
    rcases hsc 0 with heq | hneg
    · have h0 := congrFun heq (0, u)
      simp only [Matrix.mulVec_single_one, Matrix.col_apply, hp0, Matrix.sub_apply,
        Matrix.one_apply_eq, Matrix.one_apply_ne h01, Matrix.smul_apply, Matrix.kroneckerMap_apply,
        allOnesZMod_apply, one_mul, smul_eq_mul] at h0
      linarith
    · ext w
      have hw := congrFun hneg (0, w)
      have hne0 : ((0, w) : ZMod 2 × V) ≠ (1, u) := fun h ↦ by cases h
      simp only [Pi.neg_apply, Matrix.mulVec_single_one, Matrix.col_apply, hp0,
        Matrix.sub_apply, Matrix.one_apply, Matrix.one_apply_ne hne0, Matrix.smul_apply,
        Matrix.kroneckerMap_apply, allOnesZMod_apply, one_mul, smul_eq_mul, Prod.mk.injEq,
        true_and] at hw
      simp only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply]
      linarith
  · intro hcol0 μ
    by_cases hμ0 : μ = 0
    · subst hμ0
      right
      ext ⟨l, w⟩
      have hwu : G.spectralProj 0 w u = 0 := by simpa using congrFun hcol0 w
      have hl : l = 0 ∨ l = 1 := by fin_cases l <;> tauto
      rcases hl with rfl | rfl
      · by_cases hwu_eq : w = u
        · subst hwu_eq
          simp only [Pi.neg_apply, Matrix.mulVec_single_one, Matrix.col_apply, hp0,
            Matrix.sub_apply, Matrix.one_apply_eq, Matrix.one_apply_ne h01, Matrix.smul_apply,
            Matrix.kroneckerMap_apply, allOnesZMod_apply, one_mul, smul_eq_mul, hwu, sub_zero]
          norm_num
        · have hne0 : ((0, w) : ZMod 2 × V) ≠ (0, u) :=
            fun h ↦ hwu_eq (congrArg Prod.snd h)
          have hne1 : ((0, w) : ZMod 2 × V) ≠ (1, u) :=
            fun h ↦ hwu_eq (congrArg Prod.snd h)
          simp only [Pi.neg_apply, Matrix.mulVec_single_one, Matrix.col_apply, hp0,
            Matrix.sub_apply, Matrix.one_apply_ne hne0, Matrix.one_apply_ne hne1,
            Matrix.one_apply_ne hwu_eq, Matrix.smul_apply, Matrix.kroneckerMap_apply,
            allOnesZMod_apply, one_mul, smul_eq_mul, hwu, sub_zero]
          norm_num
      · by_cases hwu_eq : w = u
        · subst hwu_eq
          have h10 : ((1, w) : ZMod 2 × V) ≠ (0, w) := fun h ↦ by cases h
          simp only [Pi.neg_apply, Matrix.mulVec_single_one, Matrix.col_apply, hp0,
            Matrix.sub_apply, Matrix.one_apply_eq, Matrix.one_apply_ne h10, Matrix.smul_apply,
            Matrix.kroneckerMap_apply, allOnesZMod_apply, one_mul, smul_eq_mul, hwu, sub_zero]
          norm_num
        · have hne0 : ((1, w) : ZMod 2 × V) ≠ (0, u) :=
            fun h ↦ hwu_eq (congrArg Prod.snd h)
          have hne1 : ((1, w) : ZMod 2 × V) ≠ (1, u) :=
            fun h ↦ hwu_eq (congrArg Prod.snd h)
          simp only [Pi.neg_apply, Matrix.mulVec_single_one, Matrix.col_apply, hp0,
            Matrix.sub_apply, Matrix.one_apply_ne hne0, Matrix.one_apply_ne hne1,
            Matrix.one_apply_ne hwu_eq, Matrix.smul_apply, Matrix.kroneckerMap_apply,
            allOnesZMod_apply, one_mul, smul_eq_mul, hwu, sub_zero]
          norm_num
    · left
      by_cases hmem : μ / 2 ∈ ((G.adjMatrix ℝ).charpoly).roots.toFinset
      · have hμ_eq : μ = ((2 : ℕ) : ℝ) * (μ / 2) := by norm_num; ring
        have hhalf0 : μ / 2 ≠ 0 := div_ne_zero hμ0 two_ne_zero
        rw [hμ_eq, spectralProj_blowUp_mul_of_ne_zero (n := 2) G hhalf0]
        ext ⟨l, w⟩
        simp [Matrix.col_apply]
      · rw [spectralProj_blowUp_eq_zero G hμ0 hmem, Matrix.zero_mulVec, Matrix.zero_mulVec]

/-- **Theorem 2, Part 2 (uniqueness)**: In `blowUp 2 G`, `(0, u)` cannot be
strongly cospectral to any vertex other than `(0, u)` and `(1, u)`. -/
theorem areStronglyCospectral_blowUp_two_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) {q : ZMod 2 × V}
    (hsc : (blowUp 2 G).AreStronglyCospectral (0, u) q) (hq : q ≠ (0, u)) :
    q = (1, u) := by
  by_contra hq1
  have hqu : q.2 ≠ u := by
    intro h2
    rcases q with ⟨l, v⟩
    dsimp at h2; subst h2
    fin_cases l
    · exact hq rfl
    · exact hq1 rfl
  let e := blowUpSwapIso 2 G 0 1 u
  have he0 : e (0, u) = (1, u) := Equiv.swap_apply_left (0, u) (1, u)
  have heq : e q = q := Equiv.swap_apply_of_ne_of_ne
    (fun h ↦ hqu (congrArg Prod.snd h)) (fun h ↦ hqu (congrArg Prod.snd h))
  have hsc1 : (blowUp 2 G).AreStronglyCospectral (1, u) q := by
    rw [← he0, ← heq]
    exact (e.areStronglyCospectral_iff (0, u) q).mpr hsc
  have h0_notMem : (0 : ℝ) ∉ G.eigenvalueSupport u :=
    (areStronglyCospectral_blowUp_two_iff G u).mp (hsc.trans hsc1.symm)
  have hdiag0 : G.spectralProj 0 u u = 0 :=
    (G.spectralProj_mulVec_single_eq_zero_iff 0 u).mp
      (not_not.mp ((G.mem_eigenvalueSupport_iff u 0).not.mp h0_notMem))
  have hoq0 : G.spectralProj 0 u q.2 = 0 :=
    G.spectralProj_apply_eq_zero_of_notMem_eigenvalueSupport_left h0_notMem q.2
  have hp0 : (blowUp 2 G).spectralProj 0 =
      1 - ((1 : ℝ) / 2) • (allOnesZMod 2 ℝ ⊗ₖ (1 - G.spectralProj 0)) :=
    spectralProj_blowUp_zero G
  have h0q : ((0, u) : ZMod 2 × V) ≠ q := fun h ↦ hq h.symm
  rcases ((blowUp 2 G).areStronglyCospectral_def (0, u) q).mp hsc 0 with heq0 | hneg0
  · have h0_eval := congrFun heq0 (0, u)
    simp only [Matrix.mulVec_single_one, Matrix.col_apply, hp0, Matrix.sub_apply,
      Matrix.one_apply_eq, Matrix.one_apply_ne h0q, Matrix.one_apply_ne hqu.symm,
      Matrix.smul_apply, Matrix.kroneckerMap_apply, allOnesZMod_apply, one_mul, smul_eq_mul,
      hdiag0, hoq0] at h0_eval
    linarith
  · have h0_eval := congrFun hneg0 (0, u)
    simp only [Pi.neg_apply, Matrix.mulVec_single_one, Matrix.col_apply, hp0, Matrix.sub_apply,
      Matrix.one_apply_eq, Matrix.one_apply_ne h0q, Matrix.one_apply_ne hqu.symm,
      Matrix.smul_apply, Matrix.kroneckerMap_apply, allOnesZMod_apply, one_mul, smul_eq_mul,
      hdiag0, hoq0] at h0_eval
    linarith

/-- **Corollary 1**: If `0` is not an eigenvalue of `G`, then for every vertex
`u` of `G`, `(0, u)` and `(1, u)` are strongly cospectral in `blowUp 2 G` and are strongly
cospectral to no other vertex. -/
theorem areStronglyCospectral_blowUp_two_of_zero_notMem_roots {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h0 : (0 : ℝ) ∉ ((G.adjMatrix ℝ).charpoly).roots.toFinset) (u : V) :
    (blowUp 2 G).AreStronglyCospectral (0, u) (1, u) ∧
      ∀ q, (blowUp 2 G).AreStronglyCospectral (0, u) q → q = (0, u) ∨ q = (1, u) := by
  have hsupp : (0 : ℝ) ∉ G.eigenvalueSupport u :=
    fun hmem ↦ h0 (G.eigenvalueSupport_subset_roots u hmem)
  refine ⟨(areStronglyCospectral_blowUp_two_iff G u).mpr hsupp, fun q hsc ↦ ?_⟩
  by_cases hq : q = (0, u)
  · exact Or.inl hq
  · exact Or.inr (areStronglyCospectral_blowUp_two_eq G u hsc hq)

/-- **Example 1, general invertible case**: If `(G.adjMatrix ℝ).det ≠ 0`, then
`0` is not an eigenvalue of `G`, so `(0, u)` and `(1, u)` are uniquely strongly cospectral in
`blowUp 2 G` for every `u`. -/
theorem areStronglyCospectral_blowUp_two_of_det_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdet : (G.adjMatrix ℝ).det ≠ 0) (u : V) :
    (blowUp 2 G).AreStronglyCospectral (0, u) (1, u) ∧
      ∀ q, (blowUp 2 G).AreStronglyCospectral (0, u) q → q = (0, u) ∨ q = (1, u) := by
  refine areStronglyCospectral_blowUp_two_of_zero_notMem_roots G (fun hmem ↦ hdet ?_) u
  rw [← G.eval_zero_signedAdjCharpoly ℝ, G.signedAdjCharpoly_real_eq_prod]
  rw [Multiset.mem_toFinset, G.roots_charpoly_adjMatrix_real, Multiset.mem_map] at hmem
  obtain ⟨i, _, hi⟩ := hmem
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private def seqWalk {V : Type*} {G : SimpleGraph V} (f : ℕ → V)
    (hf : ∀ k, G.Adj (f k) (f (k + 1))) (i : ℕ) :
    ∀ n : ℕ, G.Walk (f i) (f (i + n))
  | 0 => .nil
  | n + 1 =>
    .cons (hf i) ((seqWalk f hf (i + 1) n).copy rfl (congrArg f (Nat.add_right_comm i 1 n)))

private lemma seqWalk_length {V : Type*} {G : SimpleGraph V} (f : ℕ → V)
    (hf : ∀ k, G.Adj (f k) (f (k + 1))) (i n : ℕ) :
    (seqWalk f hf i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp [seqWalk, Walk.length_cons, Walk.length_copy, ih]

private lemma seqWalk_support {V : Type*} {G : SimpleGraph V} (f : ℕ → V)
    (hf : ∀ k, G.Adj (f k) (f (k + 1))) (i n : ℕ) :
    (seqWalk f hf i n).support = (List.range (n + 1)).map (fun k ↦ f (i + k)) := by
  induction n generalizing i with
  | zero => simp [seqWalk]
  | succ n ih =>
    rw [seqWalk, Walk.support_cons, Walk.support_copy, ih (i + 1)]
    conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Nat.add_zero, Function.comp_def]
    congr 1
    exact List.map_congr_left fun k _ ↦ congrArg f (by omega)

private lemma seqWalk_isPath {V : Type*} {G : SimpleGraph V} (f : ℕ → V)
    (hf : ∀ k, G.Adj (f k) (f (k + 1))) (i n : ℕ)
    (hneq : ∀ a b, a < b → b ≤ n → f (i + a) ≠ f (i + b)) :
    (seqWalk f hf i n).IsPath := by
  refine Walk.IsPath.mk' ?_
  rw [seqWalk_support, List.nodup_map_iff_inj_on List.nodup_range]
  intro a ha b hb hab
  simp only [List.mem_range] at ha hb
  by_contra hne
  rcases lt_trichotomy a b with h | rfl | h
  · exact hneq a b h (by omega) hab
  · exact hne rfl
  · exact hneq b a h (by omega) hab.symm

private lemma false_of_isAcyclic_seq {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    (f : ℕ → V) (hf : ∀ k, G.Adj (f k) (f (k + 1))) {i d : ℕ} (hd : 3 ≤ d)
    (hi : f i = f (i + d)) (hmin : ∀ d' r, 0 < d' → d' < d → f r ≠ f (r + d')) :
    False := by
  let n : ℕ := d - 1
  have hn : 2 ≤ n := by omega
  have hadj_step : G.Adj (f (i + n)) (f (i + d)) := by
    simpa [show i + d = i + n + 1 by omega] using hf (i + n)
  have hadj : G.Adj (f i) (f (i + n)) := (hi ▸ hadj_step).symm
  let p₁ : G.Path (f i) (f (i + n)) :=
    ⟨Walk.cons hadj .nil, Walk.IsPath.mk' (by simp [G.ne_of_adj hadj])⟩
  let p₂ : G.Path (f i) (f (i + n)) :=
    ⟨seqWalk f hf i n, seqWalk_isPath f hf i n fun a b hab hb heq ↦
      hmin (b - a) (i + a) (by omega) (by omega)
        (by rw [show i + a + (b - a) = i + b by omega]; exact heq)⟩
  have heq : p₁ = p₂ := hG.subsingleton_path (f i) (f (i + n)) |>.elim p₁ p₂
  have hlen : p₁.1.length = p₂.1.length := congrArg (fun p : G.Path _ _ ↦ p.1.length) heq
  rw [seqWalk_length] at hlen
  change 1 = n at hlen
  omega

private lemma perm_involutive_of_isAcyclic_adj {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) (σ : Equiv.Perm V) (hσ : ∀ v, G.Adj v (σ v)) (v : V) :
    σ (σ v) = v := by
  classical
  by_contra hneq
  let f : ℕ → V := fun n ↦ (σ ^ n) v
  have hf : ∀ k, G.Adj (f k) (f (k + 1)) := fun k ↦ by
    change G.Adj ((σ ^ k) v) ((σ ^ (k + 1)) v)
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact hσ ((σ ^ k) v)
  obtain ⟨a, b, hab, hfab⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hex : ∃ d : ℕ, 0 < d ∧ (σ ^ d) v = v := by
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · refine ⟨b - a, by omega, (σ ^ a).injective ?_⟩
      change (σ ^ a) ((σ ^ (b - a)) v) = (σ ^ a) v
      rw [← Equiv.Perm.mul_apply, ← pow_add, show a + (b - a) = b by omega]
      exact hfab.symm
    · refine ⟨a - b, by omega, (σ ^ b).injective ?_⟩
      change (σ ^ b) ((σ ^ (a - b)) v) = (σ ^ b) v
      rw [← Equiv.Perm.mul_apply, ← pow_add, show b + (a - b) = a by omega]
      exact hfab
  let d := Nat.find hex
  have hd_spec : 0 < d ∧ (σ ^ d) v = v := Nat.find_spec hex
  have hd1 : d ≠ 1 := by
    intro h1
    have hσv : σ v = v := by simpa [h1] using hd_spec.2
    exact G.ne_of_adj (hσ v) hσv.symm
  have hd2 : d ≠ 2 := by
    intro h2
    have hσ2v : σ (σ v) = v := by simpa [h2, pow_two] using hd_spec.2
    exact hneq hσ2v
  have hd3 : 3 ≤ d := by omega
  refine false_of_isAcyclic_seq hG f hf (i := 0) hd3 ?_ fun d' r hd'_pos hd'_lt heq ↦ ?_
  · simpa [f] using hd_spec.2.symm
  · refine Nat.find_min hex hd'_lt ⟨hd'_pos, (σ ^ r).injective ?_⟩
    change (σ ^ r) ((σ ^ d') v) = (σ ^ r) v
    rw [← Equiv.Perm.mul_apply, ← pow_add]
    exact heq.symm

private lemma perm_eq_matching_of_isAcyclic {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) {M : G.Subgraph}
    {σM σ : Equiv.Perm V} (hσM : ∀ v, M.Adj v (σM v)) (hσM_inv : ∀ v, σM (σM v) = v)
    (hσ : ∀ v, G.Adj (σ v) v) :
    σ = σM := by
  classical
  have hσ_symm : ∀ v, G.Adj v (σ v) := fun v ↦ (hσ v).symm
  have hσ_inv : ∀ v, σ (σ v) = v := perm_involutive_of_isAcyclic_adj hG σ hσ_symm
  by_contra hne
  have hv0 : ∃ v₀ : V, σ v₀ ≠ σM v₀ := by
    by_contra hall
    push Not at hall
    exact hne (Equiv.ext hall)
  obtain ⟨v₀, hv₀⟩ := hv0
  let alt : ℕ → V := Nat.rec v₀ fun n prev ↦ if Even n then σ prev else σM prev
  have halt_step (n : ℕ) : alt (n + 1) = if Even n then σ (alt n) else σM (alt n) := rfl
  have hdiff : ∀ n : ℕ, σ (alt n) ≠ σM (alt n) := by
    intro n
    induction n with
    | zero => exact hv₀
    | succ n ih =>
      rw [halt_step]
      split_ifs with hev
      · intro heq
        rw [hσ_inv] at heq
        have h1 := congrArg σM heq
        rw [hσM_inv] at h1
        exact ih h1.symm
      · intro heq
        rw [hσM_inv] at heq
        have h1 := congrArg σ heq
        rw [hσ_inv] at h1
        exact ih h1.symm
  have hadj : ∀ k : ℕ, G.Adj (alt k) (alt (k + 1)) := by
    intro k
    rw [halt_step]
    split_ifs
    · exact hσ_symm (alt k)
    · exact M.adj_sub (hσM (alt k))
  have hno2 : ∀ n : ℕ, alt (n + 2) ≠ alt n := by
    intro n
    rw [halt_step (n + 1), halt_step n]
    by_cases hev : Even n
    · have hodd : ¬ Even (n + 1) := by rwa [Nat.even_add_one, not_not]
      simp only [hev, ↓reduceIte, hodd]
      intro heq
      have h1 := congrArg σM heq
      rw [hσM_inv] at h1
      exact hdiff n h1
    · have hev1 : Even (n + 1) := Nat.even_add_one.mpr hev
      simp only [hev, ↓reduceIte, hev1]
      intro heq
      have h1 := congrArg σ heq
      rw [hσ_inv] at h1
      exact hdiff n h1.symm
  obtain ⟨a, b, hab, hfab⟩ := Finite.exists_ne_map_eq_of_infinite alt
  have hex : ∃ d : ℕ, 0 < d ∧ ∃ r : ℕ, alt r = alt (r + d) := by
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · exact ⟨b - a, by omega, a, by rw [show a + (b - a) = b by omega]; exact hfab⟩
    · exact ⟨a - b, by omega, b, by rw [show b + (a - b) = a by omega]; exact hfab.symm⟩
  let : DecidablePred (fun n ↦ 0 < n ∧ ∃ r : ℕ, alt r = alt (r + n)) := Classical.decPred _
  let d := Nat.find hex
  have hd_spec : 0 < d ∧ ∃ r : ℕ, alt r = alt (r + d) := Nat.find_spec hex
  obtain ⟨r, hr⟩ := hd_spec.2
  have hd1 : d ≠ 1 := by
    intro h1
    rw [h1] at hr
    exact G.ne_of_adj (hadj r) hr
  have hd2 : d ≠ 2 := by
    intro h2
    rw [h2] at hr
    exact hno2 r hr.symm
  exact false_of_isAcyclic_seq hG alt hadj (by omega) hr fun d' r' hd'_pos hd'_lt heq ↦
    Nat.find_min hex hd'_lt ⟨hd'_pos, r', heq⟩

/-- **Example 1**: Every finite tree `T` possessing a perfect matching `M` has
nonzero adjacency determinant over `ℝ` (in fact `±1`). -/
theorem det_adjMatrix_ne_zero_of_isTree_of_isPerfectMatching {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {M : T.Subgraph}
    (hM : M.IsPerfectMatching) :
    (T.adjMatrix ℝ).det ≠ 0 := by
  classical
  have hex : ∀ v : V, ∃! w : V, M.Adj v w := Subgraph.isPerfectMatching_iff.mp hM
  let m : V → V := fun v ↦ (hex v).choose
  have hm_adj : ∀ v, M.Adj v (m v) := fun v ↦ (hex v).choose_spec.1
  have hm_uniq : ∀ v w, M.Adj v w → w = m v := fun v w hw ↦ (hex v).choose_spec.2 w hw
  have hm_inv : Function.Involutive m := fun v ↦ (hm_uniq (m v) v (hm_adj v).symm).symm
  let σM : Equiv.Perm V := hm_inv.toPerm m
  have hσM_adj : ∀ v, M.Adj v (σM v) := hm_adj
  have hσM_inv : ∀ v, σM (σM v) = v := hm_inv
  have hprod_eq (σ : Equiv.Perm V) :
      ∏ i : V, (T.adjMatrix ℝ) (σ i) i = if σ = σM then (1 : ℝ) else 0 := by
    split_ifs with hσ_eq
    · subst hσ_eq
      refine Finset.prod_eq_one fun i _ ↦ ?_
      have hadj : T.Adj (σM i) i := (M.adj_sub (hσM_adj i)).symm
      simp [adjMatrix_apply, hadj]
    · obtain ⟨i, hi⟩ : ∃ i : V, ¬ T.Adj (σ i) i := by
        by_contra hall
        push Not at hall
        exact hσ_eq (perm_eq_matching_of_isAcyclic hT.isAcyclic hσM_adj hσM_inv hall)
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [adjMatrix_apply, hi]
  rw [Matrix.det_apply, Finset.sum_eq_single σM]
  · rw [hprod_eq σM]
    simp only [↓reduceIte]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σM) with h | h <;> simp [h]
  · intro σ _ hne
    rw [hprod_eq σ]
    simp [hne]
  · simp

/-- **Example 1**: For any finite tree `T` with a perfect matching `M`,
every vertex `(0, u)` pairs up uniquely with `(1, u)` to exhibit strong cospectrality in
`blowUp 2 T`. -/
theorem areStronglyCospectral_blowUp_two_of_isTree_of_isPerfectMatching {V : Type*} [Fintype V]
    [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {M : T.Subgraph}
    (hM : M.IsPerfectMatching) (u : V) :
    (blowUp 2 T).AreStronglyCospectral (0, u) (1, u) ∧
      ∀ q, (blowUp 2 T).AreStronglyCospectral (0, u) q → q = (0, u) ∨ q = (1, u) :=
  areStronglyCospectral_blowUp_two_of_det_ne_zero T
    (det_adjMatrix_ne_zero_of_isTree_of_isPerfectMatching hT hM) u

/-- The adjacency determinant of `pathGraph (2 * m)` over `ℝ` is `(-1 : ℝ) ^ m` and hence
nonzero for every `m`. -/
theorem det_adjMatrix_pathGraph_two_mul_ne_zero (m : ℕ) :
    ((pathGraph (2 * m)).adjMatrix ℝ).det ≠ 0 := by
  have hdet : ∀ k : ℕ, ((pathGraph (2 * k)).adjMatrix ℝ).det = (-1 : ℝ) ^ k := by
    intro k
    induction k with
    | zero =>
      rw [mul_zero, ← eval_zero_signedAdjCharpoly, signedAdjCharpoly_pathGraph_zero]
      simp
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, ← eval_zero_signedAdjCharpoly,
        signedAdjCharpoly_pathGraph_add_two]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_X,
        neg_zero, zero_mul, zero_sub, eval_zero_signedAdjCharpoly, ih, pow_succ']
      ring
  rw [hdet]
  exact pow_ne_zero m (by norm_num)

/-- **Example 1, even paths `P_{2m}`**: In `blowUp 2 (pathGraph (2 * m))`, every
vertex `(0, u)` pairs up uniquely with `(1, u)` to exhibit strong cospectrality. -/
theorem areStronglyCospectral_blowUp_two_pathGraph_two_mul (m : ℕ) (u : Fin (2 * m)) :
    (blowUp 2 (pathGraph (2 * m))).AreStronglyCospectral (0, u) (1, u) ∧
      ∀ q, (blowUp 2 (pathGraph (2 * m))).AreStronglyCospectral (0, u) q →
        q = (0, u) ∨ q = (1, u) :=
  areStronglyCospectral_blowUp_two_of_det_ne_zero (pathGraph (2 * m))
    (det_adjMatrix_pathGraph_two_mul_ne_zero m) u

private def oddPathZeroEigvec (m : ℕ) (i : Fin (2 * m + 1)) : ℝ :=
  if Even i.val then (-1 : ℝ) ^ (i.val / 2) else 0

private lemma oddPathZeroEigvec_ne_zero (m : ℕ) : oddPathZeroEigvec m ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp [oddPathZeroEigvec] at h0

private lemma adjMatrix_pathGraph_mulVec_oddPathZeroEigvec (m : ℕ) :
    (pathGraph (2 * m + 1)).adjMatrix ℝ *ᵥ oddPathZeroEigvec m =
      (0 : ℝ) • oddPathZeroEigvec m := by
  ext ⟨iv, hiv⟩
  rw [zero_smul, Pi.zero_apply, Matrix.mulVec, dotProduct]
  have hterm (j : Fin (2 * m + 1)) :
      (pathGraph (2 * m + 1)).adjMatrix ℝ ⟨iv, hiv⟩ j * oddPathZeroEigvec m j =
        if (iv + 1 = j.val ∨ j.val + 1 = iv) then oddPathZeroEigvec m j else 0 := by
    by_cases hadj : (pathGraph (2 * m + 1)).Adj ⟨iv, hiv⟩ j
    · have hiff : iv + 1 = j.val ∨ j.val + 1 = iv := by
        simpa [pathGraph_adj] using hadj
      simp [adjMatrix_apply, hadj, hiff]
    · have hiff : ¬ (iv + 1 = j.val ∨ j.val + 1 = iv) := by
        simpa [pathGraph_adj] using hadj
      simp [adjMatrix_apply, hadj, hiff]
  simp_rw [hterm]
  rcases Nat.even_or_odd iv with ⟨r, hr⟩ | ⟨r, hr⟩
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with hnbr
    · have hodd : ¬ Even j.val := by rintro ⟨k, hk⟩; omega
      simp [oddPathZeroEigvec, hodd]
    · rfl
  · have hlt1 : 2 * r < 2 * m + 1 := by omega
    have hlt2 : 2 * r + 2 < 2 * m + 1 := by omega
    let j1 : Fin (2 * m + 1) := ⟨2 * r, hlt1⟩
    let j2 : Fin (2 * m + 1) := ⟨2 * r + 2, hlt2⟩
    have hj12 : j1 ≠ j2 := by intro h; have := congrArg Fin.val h; dsimp [j1, j2] at this; omega
    have hsum_pair :
        (∑ j : Fin (2 * m + 1),
          if (iv + 1 = j.val ∨ j.val + 1 = iv) then oddPathZeroEigvec m j else 0) =
        oddPathZeroEigvec m j1 + oddPathZeroEigvec m j2 := by
      rw [← Finset.sum_subset (Finset.subset_univ ({j1, j2} : Finset (Fin (2 * m + 1))))]
      · rw [Finset.sum_pair hj12]
        have h1 : iv + 1 = j1.val ∨ j1.val + 1 = iv := Or.inr (by dsimp [j1]; omega)
        have h2 : iv + 1 = j2.val ∨ j2.val + 1 = iv := Or.inl (by dsimp [j2]; omega)
        simp [h1, h2]
      · rintro ⟨jv, hjv⟩ _ hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or] at hnot
        have hno : ¬ (iv + 1 = jv ∨ jv + 1 = iv) := by
          dsimp [j1, j2] at hnot; omega
        simp [hno]
    rw [hsum_pair]
    have he1 : Even j1.val := ⟨r, by dsimp [j1]; omega⟩
    have he2 : Even j2.val := ⟨r + 1, by dsimp [j2]; omega⟩
    simp only [oddPathZeroEigvec, he1, he2, ↓reduceIte, j1, j2,
      show 2 * r / 2 = r by omega, show (2 * r + 2) / 2 = r + 1 by omega, pow_succ']
    ring

private lemma count_zero_roots_charpoly_pathGraph_odd (m : ℕ) :
    (((pathGraph (2 * m + 1)).adjMatrix ℝ).charpoly).roots.count 0 = 1 := by
  rw [roots_charpoly_adjMatrix_real, Multiset.count_map]
  let im : Fin (2 * m + 1) := ⟨m, by omega⟩
  have him_val : pathAdjEigenvalue (2 * m + 1) im = 0 := by
    rw [pathAdjEigenvalue_apply]
    have harg : (((im.val : ℝ) + 1) * Real.pi / ((2 * m + 1 : ℕ) + 1 : ℝ)) = Real.pi / 2 := by
      dsimp [im]
      push_cast
      have hne : (2 * (m : ℝ) + 1 + 1) ≠ 0 := by positivity
      field_simp [hne]
      ring
    rw [harg, Real.cos_pi_div_two, mul_zero]
  have hfilter : Finset.univ.val.filter
      (fun i : Fin (Fintype.card (Fin (2 * m + 1))) ↦
        (0 : ℝ) = (pathGraph (2 * m + 1)).adjEigenvalues i) =
      {finCongr (Fintype.card_fin (2 * m + 1)).symm im} := by
    change (Finset.univ.filter (fun i : Fin (Fintype.card (Fin (2 * m + 1))) ↦
      (0 : ℝ) = (pathGraph (2 * m + 1)).adjEigenvalues i)).val =
      ({finCongr (Fintype.card_fin (2 * m + 1)).symm im} :
        Finset (Fin (Fintype.card (Fin (2 * m + 1))))).val
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    let i' : Fin (2 * m + 1) := finCongr (Fintype.card_fin (2 * m + 1)) i
    have hi_eq := adjEigenvalues_pathGraph_eq_pathAdjEigenvalue (2 * m + 1) i'
    have hcast : Fin.cast (Fintype.card_fin (2 * m + 1)).symm i' = i := Fin.ext rfl
    rw [hcast] at hi_eq
    rw [eq_comm, hi_eq, ← him_val, (pathAdjEigenvalue_strictAnti (2 * m + 1)).injective.eq_iff]
    exact ⟨fun h ↦ by rw [← h]; exact Fin.ext rfl,
      fun h ↦ by dsimp [i']; rw [h]; exact Fin.ext rfl⟩
  rw [hfilter, Multiset.card_singleton]

/-- **Example 2**: For `G = pathGraph (2 * m + 1)` (0-indexed vertices
`0, ..., 2m`, so 0-indexed `Odd u.val` corresponds to 1-indexed even vertices),
`(0, u)` and `(1, u)` are strongly cospectral in `blowUp 2 (pathGraph (2 * m + 1))` if and only
if `Odd u.val`. -/
theorem areStronglyCospectral_blowUp_two_pathGraph_odd_iff (m : ℕ) (u : Fin (2 * m + 1)) :
    (blowUp 2 (pathGraph (2 * m + 1))).AreStronglyCospectral (0, u) (1, u) ↔ Odd u.val := by
  rw [areStronglyCospectral_blowUp_two_iff,
    (pathGraph (2 * m + 1)).mem_eigenvalueSupport_iff_spectralProj_diag_ne_zero]
  rw [spectralProj_apply_of_count_roots_eq_one (pathGraph (2 * m + 1))
    (count_zero_roots_charpoly_pathGraph_odd m) (oddPathZeroEigvec_ne_zero m)
    (adjMatrix_pathGraph_mulVec_oddPathZeroEigvec m) u u]
  have hdot_pos : 0 < oddPathZeroEigvec m ⬝ᵥ oddPathZeroEigvec m := by
    have h0 : oddPathZeroEigvec m 0 ≠ 0 := by simp [oddPathZeroEigvec]
    have hle : (oddPathZeroEigvec m 0) ^ 2 ≤ oddPathZeroEigvec m ⬝ᵥ oddPathZeroEigvec m := by
      rw [dotProduct]
      simpa [sq] using Finset.single_le_sum
        (f := fun j : Fin (2 * m + 1) ↦ oddPathZeroEigvec m j * oddPathZeroEigvec m j)
        (fun j _ ↦ mul_self_nonneg _) (Finset.mem_univ (0 : Fin (2 * m + 1)))
    nlinarith [sq_pos_of_ne_zero h0]
  rw [not_not, div_eq_zero_iff, mul_self_eq_zero]
  simp only [ne_of_gt hdot_pos, or_false, oddPathZeroEigvec]
  split_ifs with hev
  · simp [pow_ne_zero (u.val / 2) (by norm_num : (-1 : ℝ) ≠ 0), Nat.not_odd_iff_even.mpr hev]
  · simp [Nat.not_even_iff_odd.mp hev]

end StrongCospectrality

end Papers.arxiv_2308_13887
