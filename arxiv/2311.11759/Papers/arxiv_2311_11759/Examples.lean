module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong-Min Shin, Won-Yong Shin, "Unveiling
   the Unseen Potential of Graph Learning through MLPs: Effective Graph Learners Using
   Propagation-Embracing MLPs", arXiv:2311.11759 (v1), https://arxiv.org/abs/2311.11759v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_11759.GraphSignalDenoising
public import Papers.arxiv_2311_11759.SelfCorrection
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.ZMod.Basic

/-!
# Concrete Graph Witnesses and Boundary Counterexamples

Explicit finite simple-graph constructions verifying joint non-vacuity of all main theorems and
recording compiling genuine-carrier boundary counterexamples for `README.md#formalization-notes` of
Yong-Min Shin and
Won-Yong Shin, *Unveiling the Unseen Potential of Graph Learning through MLPs: Effective Graph
Learners Using Propagation-Embracing MLPs* (`arXiv:2311.11759v1`), proved under standard Lean
axioms.

## Main declarations

- `exists_k3_gsd_strict_smoothing`: explicit `K₃` witness for Theorem 1 where `ppnpProp G γ S ≠
  S` and `ppnpProp G γ S`
  strictly lowers `gsdObjective` below the unsmoothed signal `S`.
- `Papers.arxiv_2311_11759.circulantBlockGraph`, `Papers.arxiv_2311_11759.blockLabel`,
  `Papers.arxiv_2311_11759.isUniformHomophilousGraph_circulantBlockGraph`,
  `Papers.arxiv_2311_11759.connected_circulantBlockGraph`: parameterized circulant-block family
  on `Fin K × ZMod m` producing connected `d`-regular `K`-class uniform homophilous graphs.
- `Papers.arxiv_2311_11759.exists_connected_single_error_self_correction`: connected `4`-regular
  `3`-class witness (`9` vertices, `h = 1 / 2`) jointly satisfying all hypotheses of Corollary 3
  and flipping an initially misclassified vertex to the true class.
- `Papers.arxiv_2311_11759.exists_connected_imperfect_teacher_self_correction`: connected
  `12`-regular `2`-class witness (`28` vertices, `h = 3 / 4`, `p = 9 / 10`, `ε = 1 / 3`) jointly
  satisfying `HasGroupPredictionDecomposition`, global error count `ε * (|V| - 1)`, and Theorem 2.
- `Papers.arxiv_2311_11759.counterexample_corollary3_left_endpoint`,
  `Papers.arxiv_2311_11759.counterexample_theorem2_left_endpoint`,
  `Papers.arxiv_2311_11759.counterexample_eq10_beyond_approx_bound`: compiling genuine-graph
  counterexamples documented in `README.md#formalization-notes`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2311.11759v1`):
- Section 6.2, Theorem 1:
  `exists_k3_gsd_strict_smoothing`.
- Section 7, Theorem 2 (`\label{theorem:smoothingcorrectionwitherror}`, Equation (9)
  `\label{equation:smoothingcorrectionwitherror}`) and Equation (10):
  `exists_connected_imperfect_teacher_self_correction`,
  `counterexample_theorem2_left_endpoint`, `counterexample_eq10_beyond_approx_bound`.
- Appendix B, Corollary 3:
  `exists_connected_single_error_self_correction`, `counterexample_corollary3_left_endpoint`.

## Formalization Notes

Provides the compiling genuine-carrier counterexamples cited in `README.md#formalization-notes`.
-/

public section

noncomputable section

open Finset Matrix

namespace Papers.arxiv_2311_11759

/-! ### 1. Non-Degenerate `K₃` Witness for Graph Signal Denoising (Theorem 1) -/

/-- Explicit `K₃` witness with `γ = 1 / 2` and a non-constant 2-channel vertex signal `S` such
that `ppnpProp` nontrivializes (`ppnpProp G γ S ≠ S`), strictly lowers `gsdObjective` below `S`,
and uniquely minimizes `gsdObjective`. -/
theorem exists_k3_gsd_strict_smoothing :
    ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj) (γ : ℝ)
      (S : Matrix (Fin 3) (Fin 2) ℝ),
      0 < γ ∧ γ < 1 ∧
      ppnpProp G γ S ≠ S ∧
      gsdObjective G γ S (ppnpProp G γ S) < gsdObjective G γ S S ∧
      ∀ F : Matrix (Fin 3) (Fin 2) ℝ,
        gsdObjective G γ S (ppnpProp G γ S) ≤ gsdObjective G γ S F := by
  let G : SimpleGraph (Fin 3) := ⊤
  let S : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i c ↦ if i = 0 ∧ c = 0 then 1 else 0
  have hγ₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hγ₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have hne : ppnpProp G (1 / 2) S ≠ S := by
    intro heq
    have hsys := gsdSystemMatrix_mul_ppnpProp G hγ₀.le hγ₁ S
    rw [heq] at hsys
    have h00 := congr_fun (congr_fun hsys 0) 0
    have hdeg0 : G.degree 0 = 2 := by decide
    have hdeg1 : G.degree 1 = 2 := by decide
    have hdeg2 : G.degree 2 = 2 := by decide
    have hadj01 : G.Adj 0 1 := by decide
    have hadj02 : G.Adj 0 2 := by decide
    have hlap00 : G.normLapMatrix 0 0 = 1 :=
      G.normLapMatrix_apply_self_of_degree_pos (by omega)
    have hS0 : S 0 0 = 1 := rfl
    have hS1 : S 1 0 = 0 := rfl
    have hS2 : S 2 0 = 0 := rfl
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_three, hlap00, hS0, hS1, hS2] at h00
    norm_num at h00
  refine ⟨G, inferInstance, 1 / 2, S, hγ₀, hγ₁, hne,
    gsdObjective_lt_of_ne G hγ₀.le hγ₁ S S hne.symm,
    ppnpProp_minimizes_gsdObjective G hγ₀.le hγ₁ S⟩

/-! ### 2. Circulant-Block Regular Homophilous Graph Family on `Fin K × ZMod m` -/

/-- Block projection `(c, i) ↦ c` assigning each vertex of `Fin K × ZMod m` its ground-truth class
in `Fin K`. -/
@[expose]
def blockLabel {K m : ℕ} (v : Fin K × ZMod m) : Fin K :=
  v.1

@[simp]
theorem blockLabel_apply {K m : ℕ} (c : Fin K) (i : ZMod m) :
    blockLabel (c, i) = c := by
  rfl

/-- Parameterized simple graph on `Fin K × ZMod m` connecting `(c₁, i₁)` and `(c₂, i₂)` via a
loopless negation-invariant intra-class difference set `S_same` when `c₁ = c₂` and a
negation-invariant inter-class difference set `S_diff` when `c₁ ≠ c₂`. -/
@[expose]
def circulantBlockGraph (K m : ℕ) (S_same S_diff : Finset (ZMod m))
    (h0 : (0 : ZMod m) ∉ S_same)
    (hsym_same : ∀ x ∈ S_same, -x ∈ S_same)
    (hsym_diff : ∀ x ∈ S_diff, -x ∈ S_diff) : SimpleGraph (Fin K × ZMod m) where
  Adj u v := if u.1 = v.1 then v.2 - u.2 ∈ S_same else v.2 - u.2 ∈ S_diff
  symm := ⟨fun u v h ↦ by
    by_cases hc : u.1 = v.1
    · simp only [hc, ↓reduceIte] at h
      simp only [hc.symm, ↓reduceIte, show u.2 - v.2 = -(v.2 - u.2) by ring]
      exact hsym_same _ h
    · simp only [hc, ↓reduceIte] at h
      simp only [Ne.symm hc, ↓reduceIte, show u.2 - v.2 = -(v.2 - u.2) by ring]
      exact hsym_diff _ h⟩
  loopless := ⟨fun u ↦ by simp [h0]⟩

/-- Decidable adjacency relation on `circulantBlockGraph`. -/
instance instDecidableRelCirculantBlockGraph (K m : ℕ)
    (S_same S_diff : Finset (ZMod m)) (h0 : (0 : ZMod m) ∉ S_same)
    (hsym_same : ∀ x ∈ S_same, -x ∈ S_same) (hsym_diff : ∀ x ∈ S_diff, -x ∈ S_diff) :
    DecidableRel (circulantBlockGraph K m S_same S_diff h0 hsym_same hsym_diff).Adj :=
  fun u v ↦ by
    dsimp [circulantBlockGraph]
    infer_instance

private lemma neighborFinset_filter_block_eq_map (K m : ℕ) [NeZero m]
    (S_same S_diff : Finset (ZMod m)) (h0 : (0 : ZMod m) ∉ S_same)
    (hsym_same : ∀ x ∈ S_same, -x ∈ S_same) (hsym_diff : ∀ x ∈ S_diff, -x ∈ S_diff)
    (v : Fin K × ZMod m) (c : Fin K) :
    ((circulantBlockGraph K m S_same S_diff h0 hsym_same hsym_diff).neighborFinset v).filter
        (fun u ↦ u.1 = c) =
      (if v.1 = c then S_same else S_diff).map
        ⟨fun d ↦ (c, v.2 + d), fun _ _ h ↦ add_left_cancel (Prod.mk.inj h).2⟩ := by
  ext ⟨c', j⟩
  rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_map]
  constructor
  · rintro ⟨hadj, hc⟩
    dsimp only at hc
    rw [hc] at hadj ⊢
    refine ⟨j - v.2, ?_, Prod.ext rfl (add_sub_cancel _ _)⟩
    dsimp [circulantBlockGraph] at hadj
    split_ifs at hadj ⊢ <;> exact hadj
  · rintro ⟨d, hd, hEq⟩
    have h1 : c = c' := congr_arg Prod.fst hEq
    have h2 : v.2 + d = j := congr_arg Prod.snd hEq
    rw [← h1, ← h2]
    refine ⟨?_, rfl⟩
    dsimp [circulantBlockGraph]
    simp only [add_sub_cancel_left]
    split_ifs at hd ⊢ <;> exact hd

private lemma card_neighborFinset_filter_block (K m : ℕ) [NeZero m]
    (S_same S_diff : Finset (ZMod m)) (h0 : (0 : ZMod m) ∉ S_same)
    (hsym_same : ∀ x ∈ S_same, -x ∈ S_same) (hsym_diff : ∀ x ∈ S_diff, -x ∈ S_diff)
    (v : Fin K × ZMod m) (c : Fin K) :
    (((circulantBlockGraph K m S_same S_diff h0 hsym_same hsym_diff).neighborFinset v).filter
        (fun u ↦ u.1 = c)).card =
      if v.1 = c then S_same.card else S_diff.card := by
  rw [neighborFinset_filter_block_eq_map, Finset.card_map]
  split_ifs <;> rfl

/-- `circulantBlockGraph` is `d`-regular of degree `S_same.card + (K - 1) * S_diff.card`. -/
theorem isRegularOfDegree_circulantBlockGraph {K m : ℕ} [NeZero m]
    (S_same S_diff : Finset (ZMod m)) (h0 : (0 : ZMod m) ∉ S_same)
    (hsym_same : ∀ x ∈ S_same, -x ∈ S_same) (hsym_diff : ∀ x ∈ S_diff, -x ∈ S_diff) :
    (circulantBlockGraph K m S_same S_diff h0 hsym_same hsym_diff).IsRegularOfDegree
      (S_same.card + (K - 1) * S_diff.card) := by
  intro v
  rw [← (circulantBlockGraph K m S_same S_diff h0 hsym_same
      hsym_diff).card_neighborFinset_eq_degree,
    Finset.card_eq_sum_ones,
    ← Finset.sum_fiberwise_of_maps_to (g := fun u : Fin K × ZMod m ↦ u.1)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ ↦ (1 : ℕ))]
  simp only [Finset.sum_const, smul_eq_mul, mul_one,
    card_neighborFinset_filter_block K m S_same S_diff h0 hsym_same hsym_diff v]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v.1)]
  simp only [↓reduceIte]
  have herase : ∑ c ∈ Finset.univ.erase v.1, (if v.1 = c then S_same.card else S_diff.card) =
      (K - 1) * S_diff.card := by
    rw [Finset.sum_eq_card_nsmul (b := S_diff.card)
        (fun c hc ↦ by simp [(Finset.mem_erase.mp hc).1.symm]),
      Finset.card_erase_of_mem (Finset.mem_univ v.1), Finset.card_fin, smul_eq_mul]
  rw [herase]

/-- Whenever `2 ≤ K` and `0 < d` for `d = S_same.card + (K - 1) * S_diff.card`,
`circulantBlockGraph` satisfies `IsUniformHomophilousGraph` with homophily `S_same.card / d`. -/
theorem isUniformHomophilousGraph_circulantBlockGraph {K m : ℕ} [NeZero m] (hK : 2 ≤ K)
    (S_same S_diff : Finset (ZMod m)) (h0 : (0 : ZMod m) ∉ S_same)
    (hsym_same : ∀ x ∈ S_same, -x ∈ S_same) (hsym_diff : ∀ x ∈ S_diff, -x ∈ S_diff)
    (hd : 0 < S_same.card + (K - 1) * S_diff.card) :
    IsUniformHomophilousGraph
      (circulantBlockGraph K m S_same S_diff h0 hsym_same hsym_diff)
      (S_same.card + (K - 1) * S_diff.card)
      blockLabel
      ((S_same.card : ℝ) / ((S_same.card + (K - 1) * S_diff.card : ℕ) : ℝ)) := by
  let d := S_same.card + (K - 1) * S_diff.card
  let G := circulantBlockGraph K m S_same S_diff h0 hsym_same hsym_diff
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  have hK' : (2 : ℝ) ≤ K := Nat.ofNat_le_cast.mpr hK
  have hK1_ne : (K : ℝ) - 1 ≠ 0 := by linarith
  rw [isUniformHomophilousGraph_def]
  refine ⟨hd, isRegularOfDegree_circulantBlockGraph S_same S_diff h0 hsym_same hsym_diff,
    by simpa using hK, fun v c ↦ ?_⟩
  have hcard : ∑ u ∈ G.neighborFinset v, (if blockLabel u = c then (1 : ℝ) else 0) =
      (((G.neighborFinset v).filter (fun u ↦ u.1 = c)).card : ℝ) := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    rfl
  rw [hcard, card_neighborFinset_filter_block, blockLabel]
  simp only [Fintype.card_fin]
  split_ifs
  · exact (div_mul_cancel₀ _ hd_ne).symm
  · have hd_cast : (d : ℝ) = (S_same.card : ℝ) + ((K : ℝ) - 1) * (S_diff.card : ℝ) := by
      dsimp [d]
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    field_simp [hd_ne, hK1_ne]
    rw [hd_cast]
    ring

/-- Whenever `1 ∈ S_same`, `S_diff` is nonempty, and `1 ≤ K`, `circulantBlockGraph` is connected. -/
theorem connected_circulantBlockGraph {K m : ℕ} [NeZero m] (hK : 1 ≤ K)
    (S_same S_diff : Finset (ZMod m)) (h0 : (0 : ZMod m) ∉ S_same)
    (hsym_same : ∀ x ∈ S_same, -x ∈ S_same) (hsym_diff : ∀ x ∈ S_diff, -x ∈ S_diff)
    (h1 : (1 : ZMod m) ∈ S_same) (hdiff : S_diff.Nonempty) :
    (circulantBlockGraph K m S_same S_diff h0 hsym_same hsym_diff).Connected := by
  let G := circulantBlockGraph K m S_same S_diff h0 hsym_same hsym_diff
  let c0 : Fin K := ⟨0, hK⟩
  have hreach_same : ∀ (c : Fin K) (i : ZMod m), G.Reachable (c, (0 : ZMod m)) (c, i) := by
    intro c i
    have hnat : ∀ n : ℕ, G.Reachable (c, (0 : ZMod m)) (c, (n : ZMod m)) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        refine ih.trans (SimpleGraph.Adj.reachable ?_)
        change if c = c then ((n + 1 : ℕ) : ZMod m) - (n : ZMod m) ∈ S_same else _
        simpa using h1
    simpa [ZMod.natCast_zmod_val] using hnat i.val
  have hreach_all : ∀ v : Fin K × ZMod m, G.Reachable (c0, (0 : ZMod m)) v := by
    rintro ⟨c, i⟩
    by_cases hc : c = c0
    · subst hc
      exact hreach_same c0 i
    · obtain ⟨x₀, hx₀⟩ := hdiff
      have hadj : G.Adj (c0, (0 : ZMod m)) (c, x₀) := by
        change if c0 = c then _ else x₀ - 0 ∈ S_diff
        simpa [Ne.symm hc] using hx₀
      exact (SimpleGraph.Adj.reachable hadj).trans
        ((hreach_same c x₀).symm.trans (hreach_same c i))
  have : Nonempty (Fin K × ZMod m) := ⟨(c0, 0)⟩
  exact ⟨fun u v ↦ (hreach_all u).symm.trans (hreach_all v)⟩

/-! ### 3. Connected `4`-Regular `3`-Class Rook Graph: Corollary 3 Witness & Left-Endpoint Tie -/

/-- Connected `4`-regular `3`-class rook graph `K₃ □ K₃` on `Fin 3 × ZMod 3` (`9` vertices,
homophily `h = 1 / 2`). -/
@[expose]
def rookHomophilousGraph : SimpleGraph (Fin 3 × ZMod 3) :=
  circulantBlockGraph 3 3 {1, 2} {0} (by decide) (by decide) (by decide)

/-- Decidable adjacency relation on `rookHomophilousGraph`. -/
instance instDecidableRelRookHomophilousGraph : DecidableRel rookHomophilousGraph.Adj :=
  instDecidableRelCirculantBlockGraph 3 3 {1, 2} {0} (by decide) (by decide) (by decide)

/-- `rookHomophilousGraph` is connected and satisfies `IsUniformHomophilousGraph` with `d = 4` and
`h = 1 / 2`. -/
theorem isUniformHomophilousGraph_rook :
    rookHomophilousGraph.Connected ∧
      IsUniformHomophilousGraph rookHomophilousGraph 4 blockLabel (1 / 2) := by
  have hconn : rookHomophilousGraph.Connected :=
    connected_circulantBlockGraph (by decide) {1, 2} {0} (by decide)
      (by decide) (by decide) (by decide) ⟨0, by decide⟩
  have hunif := isUniformHomophilousGraph_circulantBlockGraph (K := 3) (m := 3) (by decide)
    ({1, 2} : Finset (ZMod 3)) ({0} : Finset (ZMod 3)) (by decide) (by decide) (by decide)
    (by show 0 < ({1, 2} : Finset (ZMod 3)).card + (3 - 1) * ({0} : Finset (ZMod 3)).card; decide)
  have hcard_same : ({1, 2} : Finset (ZMod 3)).card = 2 := by decide
  have hd_eq : ({1, 2} : Finset (ZMod 3)).card + (3 - 1) * ({0} : Finset (ZMod 3)).card = 4 := by
    decide
  have hh_eq : ((({1, 2} : Finset (ZMod 3)).card : ℝ) /
      ((({1, 2} : Finset (ZMod 3)).card + (3 - 1) * ({0} : Finset (ZMod 3)).card : ℕ) : ℝ)) =
      1 / 2 := by
    rw [hd_eq, hcard_same]
    norm_num
  rw [hh_eq, hd_eq] at hunif
  exact ⟨hconn, hunif⟩

/-- Joint single-error self-correction witness on the connected `4`-regular `3`-class graph
`rookHomophilousGraph` (`h = 1 / 2`, `p = 3 / 4`, `γ = 3 / 4`, `q = 1 / 6`): the target vertex
`(0, 0)` is initially misclassified (`¬ IsCorrectedAt P (0, 0) 0`) and becomes strictly corrected
after one P&D step (`IsCorrectedAt (pdStep rookHomophilousGraph γ P) (0, 0) 0`). -/
theorem exists_connected_single_error_self_correction :
    ∃ (G : SimpleGraph (Fin 3 × ZMod 3)) (_ : DecidableRel G.Adj)
      (γ h p q : ℝ) (P : Matrix (Fin 3 × ZMod 3) (Fin 3) ℝ),
      G.Connected ∧
      0 < γ ∧ γ < 1 ∧ 1 / (Fintype.card (Fin 3) : ℝ) < h ∧ h < 1 ∧
      1 / (Fintype.card (Fin 3) : ℝ) < p ∧ p < 1 ∧
      0 < q ∧ q < 1 / (Fintype.card (Fin 3) : ℝ) ∧
      IsUniformHomophilousGraph G 4 blockLabel h ∧
      (∀ u : Fin 3 × ZMod 3, u ≠ (0, 0) → P u = uniformSoftLabelMatrix blockLabel p u) ∧
      q ∈ Set.Icc (max 0 (1 / (Fintype.card (Fin 3) : ℝ) -
        γ / (1 - γ) * selfCorrectionApproxConst (Fintype.card (Fin 3)) h p))
        (1 / (Fintype.card (Fin 3) : ℝ)) ∧
      ¬ IsCorrectedAt P (0, 0) 0 ∧
      IsCorrectedAt (pdStep G γ P) (0, 0) 0 := by
  rcases isUniformHomophilousGraph_rook with ⟨hconn, hunif⟩
  let P : Matrix (Fin 3 × ZMod 3) (Fin 3) ℝ :=
    expectedImperfectSoftLabelMatrix blockLabel (3 / 4) 0 (0, 0) (1 / 6)
  have hother : ∀ u : Fin 3 × ZMod 3, u ≠ (0, 0) →
      P u = uniformSoftLabelMatrix blockLabel (3 / 4) u := by
    intro u hu
    ext c
    simp only [P, expectedImperfectSoftLabelMatrix_apply, hu, ↓reduceIte,
      uniformSoftLabelMatrix_apply, Fintype.card_fin]
    split_ifs <;> norm_num
  have hP0 : P (0, 0) 0 = 1 / 6 := by simp [P]
  have hPne : ∀ c : Fin 3, c ≠ 0 → P (0, 0) c = (1 - 1 / 6) / ((Fintype.card (Fin 3) : ℝ) - 1) := by
    intro c hc
    simp [P, hc.symm]
  have hq_mem : (1 / 6 : ℝ) ∈ Set.Icc
      (max 0 (1 / (Fintype.card (Fin 3) : ℝ) -
        (3 / 4) / (1 - 3 / 4) * selfCorrectionApproxConst (Fintype.card (Fin 3)) (1 / 2) (3 / 4)))
      (1 / (Fintype.card (Fin 3) : ℝ)) := by
    rw [Fintype.card_fin, selfCorrectionApproxConst_def]
    constructor <;> norm_num
  have ht := isImperfectTeacherAt_of_single_error (c₀ := (0 : Fin 3))
    (blockLabel_apply (0 : Fin 3) (0 : ZMod 3)) hunif hP0 hPne hother
  have hnot_init : ¬ IsCorrectedAt P (0, 0) 0 := by
    rw [isCorrectedAt_init_iff ht, Fintype.card_fin]
    norm_num
  have hcorr : IsCorrectedAt (pdStep rookHomophilousGraph (3 / 4) P) (0, 0) 0 :=
    self_correction_single_error (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [Fintype.card_fin]; norm_num) (by norm_num)
      (blockLabel_apply (0 : Fin 3) (0 : ZMod 3)) hunif hP0 hPne hother hq_mem
      (Or.inl ⟨by norm_num, by norm_num⟩)
  exact ⟨rookHomophilousGraph, inferInstance, 3 / 4, 1 / 2, 3 / 4, 1 / 6, P, hconn,
    by norm_num, by norm_num, by rw [Fintype.card_fin]; norm_num, by norm_num,
    by rw [Fintype.card_fin]; norm_num, by norm_num, by norm_num,
    by rw [Fintype.card_fin]; norm_num, hunif, hother, hq_mem, hnot_init, hcorr⟩

/-- Single-error left-endpoint tie counterexample: on the connected `4`-regular `3`-class graph
`rookHomophilousGraph` (`h = 1 / 2`, `p = 1`, `γ = 1 / 2`), choosing `q = 1 / 6 ∈ (0, 1 / 3)` at
the left endpoint of `[max(0, 1 / |Y| - γ / (1 - γ) * C), 1 / |Y|]` produces an exact
post-propagation tie (`¬ IsCorrectedAt (pdStep G γ P) (0, 0) 0`). -/
theorem counterexample_corollary3_left_endpoint :
    ∃ (G : SimpleGraph (Fin 3 × ZMod 3)) (_ : DecidableRel G.Adj)
      (γ h p q : ℝ) (P : Matrix (Fin 3 × ZMod 3) (Fin 3) ℝ),
      G.Connected ∧
      0 < γ ∧ γ < 1 ∧ 1 / (Fintype.card (Fin 3) : ℝ) < h ∧ h < 1 ∧
      1 / (Fintype.card (Fin 3) : ℝ) < p ∧ p ≤ 1 ∧
      0 < q ∧ q < 1 / (Fintype.card (Fin 3) : ℝ) ∧
      IsUniformHomophilousGraph G 4 blockLabel h ∧
      P (0, 0) 0 = q ∧
      (∀ c : Fin 3, c ≠ 0 → P (0, 0) c = (1 - q) / ((Fintype.card (Fin 3) : ℝ) - 1)) ∧
      (∀ u : Fin 3 × ZMod 3, u ≠ (0, 0) → P u = uniformSoftLabelMatrix blockLabel p u) ∧
      q ∈ Set.Icc (max 0 (1 / (Fintype.card (Fin 3) : ℝ) -
        γ / (1 - γ) * selfCorrectionApproxConst (Fintype.card (Fin 3)) h p))
        (1 / (Fintype.card (Fin 3) : ℝ)) ∧
      ¬ IsCorrectedAt (pdStep G γ P) (0, 0) 0 := by
  rcases isUniformHomophilousGraph_rook with ⟨hconn, hunif⟩
  let P : Matrix (Fin 3 × ZMod 3) (Fin 3) ℝ :=
    expectedImperfectSoftLabelMatrix blockLabel 1 0 (0, 0) (1 / 6)
  have hother : ∀ u : Fin 3 × ZMod 3, u ≠ (0, 0) →
      P u = uniformSoftLabelMatrix blockLabel 1 u := by
    intro u hu
    ext c
    simp only [P, expectedImperfectSoftLabelMatrix_apply, hu, ↓reduceIte,
      uniformSoftLabelMatrix_apply, Fintype.card_fin]
    split_ifs <;> norm_num
  have hP0 : P (0, 0) 0 = 1 / 6 := by simp [P]
  have hPne : ∀ c : Fin 3, c ≠ 0 → P (0, 0) c = (1 - 1 / 6) / ((Fintype.card (Fin 3) : ℝ) - 1) := by
    intro c hc
    simp [P, hc.symm]
  have hq_mem : (1 / 6 : ℝ) ∈ Set.Icc
      (max 0 (1 / (Fintype.card (Fin 3) : ℝ) -
        (1 / 2) / (1 - 1 / 2) * selfCorrectionApproxConst (Fintype.card (Fin 3)) (1 / 2) 1))
      (1 / (Fintype.card (Fin 3) : ℝ)) := by
    rw [Fintype.card_fin, selfCorrectionApproxConst_def]
    constructor <;> norm_num
  have ht := isImperfectTeacherAt_of_single_error (c₀ := (0 : Fin 3))
    (blockLabel_apply (0 : Fin 3) (0 : ZMod 3)) hunif hP0 hPne hother
  have hnot_corr : ¬ IsCorrectedAt (pdStep rookHomophilousGraph (1 / 2) P) (0, 0) 0 := by
    rw [isCorrectedAt_pdStep_iff_exact (γ := 1 / 2) (by norm_num) ht, Fintype.card_fin,
      selfCorrectionExactConst_def]
    norm_num
  exact ⟨rookHomophilousGraph, inferInstance, 1 / 2, 1 / 2, 1, 1 / 6, P, hconn,
    by norm_num, by norm_num, by rw [Fintype.card_fin]; norm_num, by norm_num,
    by rw [Fintype.card_fin]; norm_num, le_rfl, by norm_num,
    by rw [Fintype.card_fin]; norm_num, hunif, hP0, hPne, hother, hq_mem, hnot_corr⟩

/-! ### 4. Imperfect-Teacher Joint Witness, Left-Endpoint Counterexample, and Error-Bound Witness -/

private lemma neighborFinset_eq_univ_filter {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.neighborFinset v = Finset.univ.filter (fun u ↦ G.Adj v u) := by
  ext u
  simp [SimpleGraph.mem_neighborFinset]

private def same9 : Finset (ZMod 14) := {1, 13, 2, 12, 3, 11, 4, 10, 7}
private def diff3 : Finset (ZMod 14) := {0, 1, 13}
private def diff6 : Finset (ZMod 14) := {1, 13, 2, 12, 3, 11}

private lemma same9_zero_not_mem : (0 : ZMod 14) ∉ same9 := by decide
private lemma same9_sym : ∀ x ∈ same9, -x ∈ same9 := by decide
private lemma diff3_sym : ∀ x ∈ diff3, -x ∈ diff3 := by decide
private lemma diff6_sym : ∀ x ∈ diff6, -x ∈ diff6 := by decide

private def graph12Reg : SimpleGraph (Fin 2 × ZMod 14) :=
  circulantBlockGraph 2 14 same9 diff3 same9_zero_not_mem same9_sym diff3_sym

private instance instDecidableRelGraph12Reg : DecidableRel graph12Reg.Adj :=
  instDecidableRelCirculantBlockGraph 2 14 same9 diff3 same9_zero_not_mem same9_sym diff3_sym

private def wrongSet12 : Finset (Fin 2 × ZMod 14) :=
  {(0, 1), (0, 13), (0, 7), (1, 0), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4)}

private def yHat12 (u : Fin 2 × ZMod 14) : Fin 2 :=
  if u ∈ wrongSet12 then 1 - u.1 else u.1

/-- Joint imperfect-teacher self-correction witness on a connected `12`-regular `2`-class graph
(`28` vertices, `h = 3 / 4`, `p = 9 / 10`, `ε = 1 / 3`, `γ = 4 / 5`, `q = 19 / 40`): satisfies
`HasGroupPredictionDecomposition`, has `ε * (|V| - 1) = 9` wrong teacher predictions outside
`(0, 0)`, has positive threshold `9 / 20 ∈ (0, 1 / 2)`, starts misclassified
(`¬ IsCorrectedAt P (0, 0) 0`), and becomes corrected after one step of P&D propagation. -/
theorem exists_connected_imperfect_teacher_self_correction :
    ∃ (G : SimpleGraph (Fin 2 × ZMod 14)) (_ : DecidableRel G.Adj)
      (γ h p ε q : ℝ) (yHat : Fin 2 × ZMod 14 → Fin 2)
      (P : Matrix (Fin 2 × ZMod 14) (Fin 2) ℝ),
      G.Connected ∧
      0 < γ ∧ γ < 1 ∧ 1 / (Fintype.card (Fin 2) : ℝ) < h ∧ h < 1 ∧
      1 / (Fintype.card (Fin 2) : ℝ) < p ∧ p < 1 ∧
      0 < ε ∧ ε < maxErrorTolerance (Fintype.card (Fin 2)) h ∧
      0 < 1 / (Fintype.card (Fin 2) : ℝ) -
        γ / (1 - γ) * (selfCorrectionApproxConst (Fintype.card (Fin 2)) h p -
          selfCorrectionErrorShift (Fintype.card (Fin 2)) h p ε) ∧
      q ∈ Set.Icc (max 0 (1 / (Fintype.card (Fin 2) : ℝ) -
        γ / (1 - γ) * (selfCorrectionApproxConst (Fintype.card (Fin 2)) h p -
          selfCorrectionErrorShift (Fintype.card (Fin 2)) h p ε)))
        (1 / (Fintype.card (Fin 2) : ℝ)) ∧
      (((Finset.univ.erase (0, 0)).filter (fun u ↦ yHat u ≠ blockLabel u)).card : ℝ) =
        ε * ((Fintype.card (Fin 2 × ZMod 14) : ℝ) - 1) ∧
      HasGroupPredictionDecomposition G 12 blockLabel h p ε (0, 0) 0 q P ∧
      ¬ IsCorrectedAt P (0, 0) 0 ∧
      IsCorrectedAt (pdStep G γ P) (0, 0) 0 := by
  have hconn : graph12Reg.Connected :=
    connected_circulantBlockGraph (by decide) same9 diff3 same9_zero_not_mem same9_sym diff3_sym
      (by decide) ⟨0, by decide⟩
  have hunif0 := isUniformHomophilousGraph_circulantBlockGraph (K := 2) (m := 14) (by decide)
    same9 diff3 same9_zero_not_mem same9_sym diff3_sym
    (by show 0 < same9.card + (2 - 1) * diff3.card; decide)
  have hd_eq : same9.card + (2 - 1) * diff3.card = 12 := by decide
  have hh_eq : ((same9.card : ℝ) / ((same9.card + (2 - 1) * diff3.card : ℕ) : ℝ)) = 3 / 4 := by
    have hs : same9.card = 9 := by decide
    rw [hd_eq, hs]
    norm_num
  rw [hh_eq, hd_eq] at hunif0
  let P : Matrix (Fin 2 × ZMod 14) (Fin 2) ℝ :=
    Matrix.of fun u c ↦
      if u = (0, 0) then
        (if c = 0 then 19 / 40 else (1 - 19 / 40) / ((Fintype.card (Fin 2) : ℝ) - 1))
      else if yHat12 u = c then 9 / 10 else (1 - 9 / 10) / ((Fintype.card (Fin 2) : ℝ) - 1)
  have hg : HasGroupPredictionDecomposition graph12Reg 12 blockLabel (3 / 4) (9 / 10) (1 / 3)
      (0, 0) 0 (19 / 40) P := by
    rw [hasGroupPredictionDecomposition_def]
    refine ⟨rfl, hunif0, by simp [P], fun c hc ↦ by simp [P, hc], yHat12, ?_, ?_⟩
    · intro u hu c
      have hne : u ≠ (0, 0) :=
        (graph12Reg.ne_of_adj ((graph12Reg.mem_neighborFinset _ _).mp hu)).symm
      simp [P, hne]
    · intro c c'
      rw [neighborFinset_eq_univ_filter]
      fin_cases c <;> fin_cases c' <;> simp only [Fin.zero_eta, Fin.mk_one]
      · have h1 : ((Finset.univ.filter (fun u ↦ graph12Reg.Adj (0, 0) u)).filter
            (fun u ↦ blockLabel u = 0 ∧ yHat12 u = 0)).card = 6 := by decide
        have h2 : ((Finset.univ.filter (fun u ↦ graph12Reg.Adj (0, 0) u)).filter
            (fun u ↦ blockLabel u = 0)).card = 9 := by decide
        rw [h1, h2, Fintype.card_fin]
        norm_num
      · have h1 : ((Finset.univ.filter (fun u ↦ graph12Reg.Adj (0, 0) u)).filter
            (fun u ↦ blockLabel u = 0 ∧ yHat12 u = 1)).card = 3 := by decide
        have h2 : ((Finset.univ.filter (fun u ↦ graph12Reg.Adj (0, 0) u)).filter
            (fun u ↦ blockLabel u = 0)).card = 9 := by decide
        rw [h1, h2, Fintype.card_fin]
        norm_num
      · have h1 : ((Finset.univ.filter (fun u ↦ graph12Reg.Adj (0, 0) u)).filter
            (fun u ↦ blockLabel u = 1 ∧ yHat12 u = 0)).card = 1 := by decide
        have h2 : ((Finset.univ.filter (fun u ↦ graph12Reg.Adj (0, 0) u)).filter
            (fun u ↦ blockLabel u = 1)).card = 3 := by decide
        rw [h1, h2, Fintype.card_fin]
        norm_num
      · have h1 : ((Finset.univ.filter (fun u ↦ graph12Reg.Adj (0, 0) u)).filter
            (fun u ↦ blockLabel u = 1 ∧ yHat12 u = 1)).card = 2 := by decide
        have h2 : ((Finset.univ.filter (fun u ↦ graph12Reg.Adj (0, 0) u)).filter
            (fun u ↦ blockLabel u = 1)).card = 3 := by decide
        rw [h1, h2, Fintype.card_fin]
        norm_num
  have hglob : (((Finset.univ.erase ((0 : Fin 2), (0 : ZMod 14))).filter
      (fun u ↦ yHat12 u ≠ blockLabel u)).card : ℝ) =
      (1 / 3 : ℝ) * ((Fintype.card (Fin 2 × ZMod 14) : ℝ) - 1) := by
    have hc1 : ((Finset.univ.erase ((0 : Fin 2), (0 : ZMod 14))).filter
        (fun u ↦ yHat12 u ≠ blockLabel u)).card = 9 := by decide
    have hc2 : Fintype.card (Fin 2 × ZMod 14) = 28 := by decide
    rw [hc1, hc2]
    norm_num
  have hq_mem : (19 / 40 : ℝ) ∈ Set.Icc
      (max 0 (1 / (Fintype.card (Fin 2) : ℝ) -
        (4 / 5) / (1 - 4 / 5) * (selfCorrectionApproxConst (Fintype.card (Fin 2)) (3 / 4) (9 / 10) -
          selfCorrectionErrorShift (Fintype.card (Fin 2)) (3 / 4) (9 / 10) (1 / 3))))
      (1 / (Fintype.card (Fin 2) : ℝ)) := by
    rw [Fintype.card_fin, selfCorrectionErrorShift_def, selfCorrectionApproxConst_def]
    constructor <;> norm_num
  have hnot_init : ¬ IsCorrectedAt P (0, 0) 0 := by
    rw [isCorrectedAt_init_iff hg.toIsImperfectTeacherAt, Fintype.card_fin]
    norm_num
  have hcorr : IsCorrectedAt (pdStep graph12Reg (4 / 5) P) (0, 0) 0 :=
    self_correction_with_error (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [Fintype.card_fin]; norm_num) (by norm_num) (by norm_num) (by norm_num)
      hg hq_mem (Or.inl (by norm_num))
  refine ⟨graph12Reg, inferInstance, 4 / 5, 3 / 4, 9 / 10, 1 / 3, 19 / 40, yHat12, P, hconn,
    by norm_num, by norm_num, by rw [Fintype.card_fin]; norm_num, by norm_num,
    by rw [Fintype.card_fin]; norm_num, by norm_num, by norm_num,
    by rw [Fintype.card_fin, maxErrorTolerance_def]; norm_num,
    by rw [Fintype.card_fin, selfCorrectionErrorShift_def, selfCorrectionApproxConst_def]; norm_num,
    hq_mem, hglob, hg, hnot_init, hcorr⟩

private def same3ZMod8 : Finset (ZMod 8) := {1, 7, 4}
private lemma same3ZMod8_zero : (0 : ZMod 8) ∉ same3ZMod8 := by decide
private lemma same3ZMod8_sym : ∀ x ∈ same3ZMod8, -x ∈ same3ZMod8 := by decide
private lemma emptyZMod8_sym : ∀ x ∈ (∅ : Finset (ZMod 8)), -x ∈ (∅ : Finset (ZMod 8)) := by decide

private def graph3RegH1 : SimpleGraph (Fin 2 × ZMod 8) :=
  circulantBlockGraph 2 8 same3ZMod8 ∅ same3ZMod8_zero same3ZMod8_sym emptyZMod8_sym

private instance instDecidableRelGraph3RegH1 : DecidableRel graph3RegH1.Adj :=
  instDecidableRelCirculantBlockGraph 2 8 same3ZMod8 ∅ same3ZMod8_zero same3ZMod8_sym emptyZMod8_sym

private def wrongSetH1 : Finset (Fin 2 × ZMod 8) :=
  {(0, 4), (0, 2), (0, 3), (1, 0), (1, 1)}

private def yHatH1 (u : Fin 2 × ZMod 8) : Fin 2 :=
  if u ∈ wrongSetH1 then 1 - u.1 else u.1

/-- Imperfect-teacher left-endpoint tie counterexample: on a `3`-regular `2`-class graph (`16`
vertices, `h = 1`, `p = 1`, `ε = 1 / 3 < maxErrorTolerance 2 1 = 1 / 2`, `γ = 1 / 2`) with
`5 = ε * (|V| - 1)` incorrect teacher predictions outside `(0, 0)`, choosing
`q = 1 / 3 ∈ (0, 1 / 2)` at the left endpoint of
`[max(0, 1 / |Y| - γ / (1 - γ) * (C - b(ε))), 1 / |Y|]` produces an exact post-propagation tie
(`¬ IsCorrectedAt (pdStep G γ P) (0, 0) 0`). -/
theorem counterexample_theorem2_left_endpoint :
    ∃ (G : SimpleGraph (Fin 2 × ZMod 8)) (_ : DecidableRel G.Adj)
      (γ h p ε q : ℝ) (yHat : Fin 2 × ZMod 8 → Fin 2)
      (P : Matrix (Fin 2 × ZMod 8) (Fin 2) ℝ),
      0 < γ ∧ γ < 1 ∧ 1 / (Fintype.card (Fin 2) : ℝ) < h ∧ h ≤ 1 ∧
      1 / (Fintype.card (Fin 2) : ℝ) < p ∧ p ≤ 1 ∧
      0 < ε ∧ ε < maxErrorTolerance (Fintype.card (Fin 2)) h ∧ ε < 1 ∧
      0 < q ∧ q < 1 / (Fintype.card (Fin 2) : ℝ) ∧
      (((Finset.univ.erase (0, 0)).filter (fun u ↦ yHat u ≠ blockLabel u)).card : ℝ) =
        ε * ((Fintype.card (Fin 2 × ZMod 8) : ℝ) - 1) ∧
      HasGroupPredictionDecomposition G 3 blockLabel h p ε (0, 0) 0 q P ∧
      q ∈ Set.Icc (max 0 (1 / (Fintype.card (Fin 2) : ℝ) -
        γ / (1 - γ) * (selfCorrectionApproxConst (Fintype.card (Fin 2)) h p -
          selfCorrectionErrorShift (Fintype.card (Fin 2)) h p ε)))
        (1 / (Fintype.card (Fin 2) : ℝ)) ∧
      ¬ IsCorrectedAt (pdStep G γ P) (0, 0) 0 := by
  have hunif0 := isUniformHomophilousGraph_circulantBlockGraph (K := 2) (m := 8) (by decide)
    same3ZMod8 ∅ same3ZMod8_zero same3ZMod8_sym emptyZMod8_sym
    (by show 0 < same3ZMod8.card + (2 - 1) * (∅ : Finset (ZMod 8)).card; decide)
  have hd_eq : same3ZMod8.card + (2 - 1) * (∅ : Finset (ZMod 8)).card = 3 := by decide
  have hh_eq : ((same3ZMod8.card : ℝ) /
      ((same3ZMod8.card + (2 - 1) * (∅ : Finset (ZMod 8)).card : ℕ) : ℝ)) = 1 := by
    have hs : same3ZMod8.card = 3 := by decide
    rw [hd_eq, hs]
    norm_num
  rw [hh_eq, hd_eq] at hunif0
  let P : Matrix (Fin 2 × ZMod 8) (Fin 2) ℝ :=
    Matrix.of fun u c ↦
      if u = (0, 0) then
        (if c = 0 then 1 / 3 else (1 - 1 / 3) / ((Fintype.card (Fin 2) : ℝ) - 1))
      else if yHatH1 u = c then 1 else 0
  have hg : HasGroupPredictionDecomposition graph3RegH1 3 blockLabel 1 1 (1 / 3)
      (0, 0) 0 (1 / 3) P := by
    rw [hasGroupPredictionDecomposition_def]
    refine ⟨rfl, hunif0, by simp [P], fun c hc ↦ by simp [P, hc], yHatH1, ?_, ?_⟩
    · intro u hu c
      have hne : u ≠ (0, 0) :=
        (graph3RegH1.ne_of_adj ((graph3RegH1.mem_neighborFinset _ _).mp hu)).symm
      simp only [P, Matrix.of_apply, hne, ↓reduceIte, Fintype.card_fin]
      split_ifs <;> norm_num
    · intro c c'
      rw [neighborFinset_eq_univ_filter]
      fin_cases c <;> fin_cases c' <;> simp only [Fin.zero_eta, Fin.mk_one]
      · have h1 : ((Finset.univ.filter (fun u ↦ graph3RegH1.Adj (0, 0) u)).filter
            (fun u ↦ blockLabel u = 0 ∧ yHatH1 u = 0)).card = 2 := by decide
        have h2 : ((Finset.univ.filter (fun u ↦ graph3RegH1.Adj (0, 0) u)).filter
            (fun u ↦ blockLabel u = 0)).card = 3 := by decide
        rw [h1, h2, Fintype.card_fin]; norm_num
      · have h1 : ((Finset.univ.filter (fun u ↦ graph3RegH1.Adj (0, 0) u)).filter
            (fun u ↦ blockLabel u = 0 ∧ yHatH1 u = 1)).card = 1 := by decide
        have h2 : ((Finset.univ.filter (fun u ↦ graph3RegH1.Adj (0, 0) u)).filter
            (fun u ↦ blockLabel u = 0)).card = 3 := by decide
        rw [h1, h2, Fintype.card_fin]; norm_num
      · have h1 : ((Finset.univ.filter (fun u ↦ graph3RegH1.Adj (0, 0) u)).filter
            (fun u ↦ blockLabel u = 1 ∧ yHatH1 u = 0)).card = 0 := by decide
        have h2 : ((Finset.univ.filter (fun u ↦ graph3RegH1.Adj (0, 0) u)).filter
            (fun u ↦ blockLabel u = 1)).card = 0 := by decide
        rw [h1, h2, Fintype.card_fin]; norm_num
      · have h1 : ((Finset.univ.filter (fun u ↦ graph3RegH1.Adj (0, 0) u)).filter
            (fun u ↦ blockLabel u = 1 ∧ yHatH1 u = 1)).card = 0 := by decide
        have h2 : ((Finset.univ.filter (fun u ↦ graph3RegH1.Adj (0, 0) u)).filter
            (fun u ↦ blockLabel u = 1)).card = 0 := by decide
        rw [h1, h2, Fintype.card_fin]; norm_num
  have hglob : (((Finset.univ.erase ((0 : Fin 2), (0 : ZMod 8))).filter
      (fun u ↦ yHatH1 u ≠ blockLabel u)).card : ℝ) =
      (1 / 3 : ℝ) * ((Fintype.card (Fin 2 × ZMod 8) : ℝ) - 1) := by
    have hc1 : ((Finset.univ.erase ((0 : Fin 2), (0 : ZMod 8))).filter
        (fun u ↦ yHatH1 u ≠ blockLabel u)).card = 5 := by decide
    have hc2 : Fintype.card (Fin 2 × ZMod 8) = 16 := by decide
    rw [hc1, hc2]; norm_num
  have hq_mem : (1 / 3 : ℝ) ∈ Set.Icc
      (max 0 (1 / (Fintype.card (Fin 2) : ℝ) -
        (1 / 2) / (1 - 1 / 2) * (selfCorrectionApproxConst (Fintype.card (Fin 2)) 1 1 -
          selfCorrectionErrorShift (Fintype.card (Fin 2)) 1 1 (1 / 3))))
      (1 / (Fintype.card (Fin 2) : ℝ)) := by
    rw [Fintype.card_fin, selfCorrectionErrorShift_def, selfCorrectionApproxConst_def]
    constructor <;> norm_num
  have hnot_corr : ¬ IsCorrectedAt (pdStep graph3RegH1 (1 / 2) P) (0, 0) 0 := by
    rw [isCorrectedAt_pdStep_iff_exact (by norm_num) hg.toIsImperfectTeacherAt,
      Fintype.card_fin, selfCorrectionExactConst_def]
    norm_num
  exact ⟨graph3RegH1, inferInstance, 1 / 2, 1, 1, 1 / 3, 1 / 3, yHatH1, P,
    by norm_num, by norm_num, by rw [Fintype.card_fin]; norm_num, le_rfl,
    by rw [Fintype.card_fin]; norm_num, le_rfl, by norm_num,
    by rw [Fintype.card_fin, maxErrorTolerance_def]; norm_num, by norm_num, by norm_num,
    by rw [Fintype.card_fin]; norm_num, hglob, hg, hq_mem, hnot_corr⟩

private def graph15Reg : SimpleGraph (Fin 2 × ZMod 14) :=
  circulantBlockGraph 2 14 same9 diff6 same9_zero_not_mem same9_sym diff6_sym

private instance instDecidableRelGraph15Reg : DecidableRel graph15Reg.Adj :=
  instDecidableRelCirculantBlockGraph 2 14 same9 diff6 same9_zero_not_mem same9_sym diff6_sym

private def wrongSet15 : Finset (Fin 2 × ZMod 14) :=
  {(0, 1), (0, 13), (0, 7), (1, 1), (1, 13), (0, 5), (0, 6), (1, 0), (1, 4)}

private def yHat15 (u : Fin 2 × ZMod 14) : Fin 2 :=
  if u ∈ wrongSet15 then 1 - u.1 else u.1

/-- Witness that exact one-step P&D self-correction persists above `maxErrorTolerance`: on the
connected `15`-regular `2`-class graph `graph15Reg` (`28` vertices, `h = 3 / 5 ∈ (1 / 2, 1)`,
`p = 9 / 10`, `ε = 1 / 3`, `γ = 1 / 2`, `q = 99 / 200 ∈ (0, 1 / 2)`), the error rate `ε = 1 / 3`
strictly exceeds `maxErrorTolerance 2 (3 / 5) = 1 / 4`, yet one step of P&D propagation strictly
corrects the initially misclassified vertex `(0, 0)`. -/
theorem counterexample_eq10_beyond_approx_bound :
    ∃ (G : SimpleGraph (Fin 2 × ZMod 14)) (_ : DecidableRel G.Adj)
      (γ h p ε q : ℝ) (yHat : Fin 2 × ZMod 14 → Fin 2)
      (P : Matrix (Fin 2 × ZMod 14) (Fin 2) ℝ),
      G.Connected ∧
      0 < γ ∧ γ < 1 ∧ 1 / (Fintype.card (Fin 2) : ℝ) < h ∧ h < 1 ∧
      1 / (Fintype.card (Fin 2) : ℝ) < p ∧ p < 1 ∧
      0 < ε ∧ ε < 1 ∧ maxErrorTolerance (Fintype.card (Fin 2)) h < ε ∧
      0 < q ∧ q < 1 / (Fintype.card (Fin 2) : ℝ) ∧
      (((Finset.univ.erase (0, 0)).filter (fun u ↦ yHat u ≠ blockLabel u)).card : ℝ) =
        ε * ((Fintype.card (Fin 2 × ZMod 14) : ℝ) - 1) ∧
      HasGroupPredictionDecomposition G 15 blockLabel h p ε (0, 0) 0 q P ∧
      ¬ IsCorrectedAt P (0, 0) 0 ∧
      IsCorrectedAt (pdStep G γ P) (0, 0) 0 := by
  have hconn : graph15Reg.Connected :=
    connected_circulantBlockGraph (by decide) same9 diff6 same9_zero_not_mem same9_sym diff6_sym
      (by decide) ⟨1, by decide⟩
  have hunif0 := isUniformHomophilousGraph_circulantBlockGraph (K := 2) (m := 14) (by decide)
    same9 diff6 same9_zero_not_mem same9_sym diff6_sym
    (by show 0 < same9.card + (2 - 1) * diff6.card; decide)
  have hd_eq : same9.card + (2 - 1) * diff6.card = 15 := by decide
  have hh_eq : ((same9.card : ℝ) / ((same9.card + (2 - 1) * diff6.card : ℕ) : ℝ)) = 3 / 5 := by
    have hs : same9.card = 9 := by decide
    rw [hd_eq, hs]; norm_num
  rw [hh_eq, hd_eq] at hunif0
  let P : Matrix (Fin 2 × ZMod 14) (Fin 2) ℝ :=
    Matrix.of fun u c ↦
      if u = (0, 0) then
        (if c = 0 then 99 / 200 else (1 - 99 / 200) / ((Fintype.card (Fin 2) : ℝ) - 1))
      else if yHat15 u = c then 9 / 10 else (1 - 9 / 10) / ((Fintype.card (Fin 2) : ℝ) - 1)
  have hg : HasGroupPredictionDecomposition graph15Reg 15 blockLabel (3 / 5) (9 / 10) (1 / 3)
      (0, 0) 0 (99 / 200) P := by
    rw [hasGroupPredictionDecomposition_def]
    refine ⟨rfl, hunif0, by simp [P], fun c hc ↦ by simp [P, hc], yHat15, ?_, ?_⟩
    · intro u hu c
      have hne : u ≠ (0, 0) :=
        (graph15Reg.ne_of_adj ((graph15Reg.mem_neighborFinset _ _).mp hu)).symm
      simp [P, hne]
    · intro c c'
      rw [neighborFinset_eq_univ_filter]
      fin_cases c <;> fin_cases c' <;> simp only [Fin.zero_eta, Fin.mk_one]
      · have h1 : ((Finset.univ.filter (fun u ↦ graph15Reg.Adj (0, 0) u)).filter
            (fun u ↦ blockLabel u = 0 ∧ yHat15 u = 0)).card = 6 := by decide
        have h2 : ((Finset.univ.filter (fun u ↦ graph15Reg.Adj (0, 0) u)).filter
            (fun u ↦ blockLabel u = 0)).card = 9 := by decide
        rw [h1, h2, Fintype.card_fin]; norm_num
      · have h1 : ((Finset.univ.filter (fun u ↦ graph15Reg.Adj (0, 0) u)).filter
            (fun u ↦ blockLabel u = 0 ∧ yHat15 u = 1)).card = 3 := by decide
        have h2 : ((Finset.univ.filter (fun u ↦ graph15Reg.Adj (0, 0) u)).filter
            (fun u ↦ blockLabel u = 0)).card = 9 := by decide
        rw [h1, h2, Fintype.card_fin]; norm_num
      · have h1 : ((Finset.univ.filter (fun u ↦ graph15Reg.Adj (0, 0) u)).filter
            (fun u ↦ blockLabel u = 1 ∧ yHat15 u = 0)).card = 2 := by decide
        have h2 : ((Finset.univ.filter (fun u ↦ graph15Reg.Adj (0, 0) u)).filter
            (fun u ↦ blockLabel u = 1)).card = 6 := by decide
        rw [h1, h2, Fintype.card_fin]; norm_num
      · have h1 : ((Finset.univ.filter (fun u ↦ graph15Reg.Adj (0, 0) u)).filter
            (fun u ↦ blockLabel u = 1 ∧ yHat15 u = 1)).card = 4 := by decide
        have h2 : ((Finset.univ.filter (fun u ↦ graph15Reg.Adj (0, 0) u)).filter
            (fun u ↦ blockLabel u = 1)).card = 6 := by decide
        rw [h1, h2, Fintype.card_fin]; norm_num
  have hglob : (((Finset.univ.erase ((0 : Fin 2), (0 : ZMod 14))).filter
      (fun u ↦ yHat15 u ≠ blockLabel u)).card : ℝ) =
      (1 / 3 : ℝ) * ((Fintype.card (Fin 2 × ZMod 14) : ℝ) - 1) := by
    have hc1 : ((Finset.univ.erase ((0 : Fin 2), (0 : ZMod 14))).filter
        (fun u ↦ yHat15 u ≠ blockLabel u)).card = 9 := by decide
    have hc2 : Fintype.card (Fin 2 × ZMod 14) = 28 := by decide
    rw [hc1, hc2]; norm_num
  have hnot_init : ¬ IsCorrectedAt P (0, 0) 0 := by
    rw [isCorrectedAt_init_iff hg.toIsImperfectTeacherAt, Fintype.card_fin]
    norm_num
  have hcorr : IsCorrectedAt (pdStep graph15Reg (1 / 2) P) (0, 0) 0 := by
    rw [isCorrectedAt_pdStep_iff_exact (by norm_num) hg.toIsImperfectTeacherAt,
      Fintype.card_fin, selfCorrectionExactConst_def]
    norm_num
  refine ⟨graph15Reg, inferInstance, 1 / 2, 3 / 5, 9 / 10, 1 / 3, 99 / 200, yHat15, P, hconn,
    by norm_num, by norm_num, by rw [Fintype.card_fin]; norm_num, by norm_num,
    by rw [Fintype.card_fin]; norm_num, by norm_num, by norm_num, by norm_num,
    by rw [Fintype.card_fin, maxErrorTolerance_def]; norm_num,
    by norm_num, by rw [Fintype.card_fin]; norm_num, hglob, hg, hnot_init, hcorr⟩

end Papers.arxiv_2311_11759
