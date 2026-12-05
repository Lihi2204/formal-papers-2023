module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Arag\~ao, Maur\'icio Collares,
   Gabriel Dahia, Jo\~ao Pedro Marciano, "The diameter of randomly twisted hypercubes",
   arXiv:2306.01728 (v2), https://arxiv.org/abs/2306.01728v2 (DOI:
   https://doi.org/10.1016/j.ejc.2024.104078). Original paper copyright (c) 2023-2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_01728.Deterministic

import Mathlib.Tactic.Positivity

/-!
# Closed Metric Ball Bounds and Deterministic Diameter Bounds for Twisted Hypercubes

Deterministic metric ball and diameter bounds for twisted hypercubes
`Papers.arxiv_2306_01728.IsTwistedHypercube`, establishing: the lower bound on closed metric
balls, the deterministic volume-growth diameter lower bound, the
deterministic quasirandomness-to-diameter upper bound, and an unconditional non-degenerate
joint-hypothesis witness for the quasirandomness event.

## Main declarations

* **Closed metric ball lower bound**:
  `Papers.arxiv_2306_01728.flipSeq`,
  `Papers.arxiv_2306_01728.flipSeq_def`,
  `Papers.arxiv_2306_01728.flipSeq_nil`,
  `Papers.arxiv_2306_01728.flipSeq_cons`,
  `Papers.arxiv_2306_01728.IsTwistedHypercube.ncard_metricBall_ge_choose`.
* **Deterministic volume-growth lower bound**:
  `Papers.arxiv_2306_01728.IsTwistedHypercube.ncard_metricSphere_le_pow`,
  `Papers.arxiv_2306_01728.IsTwistedHypercube.ncard_metricBall_le_two_mul_pow`,
  `Papers.arxiv_2306_01728.IsTwistedHypercube.sub_one_div_logb_le_diam`.
* **Deterministic quasirandomness upper bound and non-vacuity witness**:
  `Papers.arxiv_2306_01728.IsTwistedHypercube.diam_le_of_forall_mem_quasirandomEvent`,
  `Papers.arxiv_2306_01728.exists_nontrivial_quasirandomEvent_witness`.

## Source correspondence

* `arXiv:2306.01728v2` (`main.tex`, Section 1 & Section 2):
  * Lemma `\label{lem:balls}` (Section 2, lines 192–211):
    `Papers.arxiv_2306_01728.flipSeq`,
    `Papers.arxiv_2306_01728.IsTwistedHypercube.ncard_metricBall_ge_choose`.
  * Deterministic lower bound in the proof of `\label{thm:diam}` (Section 1, line 93; Section 2,
    line 245): `Papers.arxiv_2306_01728.IsTwistedHypercube.ncard_metricBall_le_two_mul_pow`,
    `Papers.arxiv_2306_01728.IsTwistedHypercube.sub_one_div_logb_le_diam`.
  * Deterministic upper bound assuming $E = \bigwedge_{k=n_0}^n E_{k, t}$ (Section 1,
    lines 131–137; Section 2, lines 250–269):
    `Papers.arxiv_2306_01728.IsTwistedHypercube.diam_le_of_forall_mem_quasirandomEvent`.
-/

public section

namespace Papers.arxiv_2306_01728

open Finset Function SimpleGraph

/-! ### 5. Lower bound on closed metric balls -/

section BallLowerBound

/-- Iterated application of `flipPartner G` along a list of coordinates `l : List (Fin n)`. -/
noncomputable def flipSeq {n : ℕ} (G : SimpleGraph (Fin n → Bool)) (v : Fin n → Bool) :
    List (Fin n) → Fin n → Bool
  | [] => v
  | a :: l => flipSeq G (flipPartner G a v) l

/-- Definitional expansion of `Papers.arxiv_2306_01728.flipSeq`. -/
theorem flipSeq_def {n : ℕ} (G : SimpleGraph (Fin n → Bool)) (v : Fin n → Bool)
    (l : List (Fin n)) :
    flipSeq G v l = match l with
      | [] => v
      | a :: l' => flipSeq G (flipPartner G a v) l' := by
  cases l <;> rfl

/-- Evaluation of `Papers.arxiv_2306_01728.flipSeq` on the empty list. -/
@[simp] theorem flipSeq_nil {n : ℕ} (G : SimpleGraph (Fin n → Bool)) (v : Fin n → Bool) :
    flipSeq G v [] = v := (rfl)

/-- Evaluation of `Papers.arxiv_2306_01728.flipSeq` on a non-empty list `a :: l`. -/
@[simp] theorem flipSeq_cons {n : ℕ} (G : SimpleGraph (Fin n → Bool)) (v : Fin n → Bool)
    (a : Fin n) (l : List (Fin n)) :
    flipSeq G v (a :: l) = flipSeq G (flipPartner G a v) l := (rfl)

private theorem IsTwistedHypercube.edist_flipSeq_le {n : ℕ} {G : SimpleGraph (Fin n → Bool)}
    (hG : IsTwistedHypercube G) (v : Fin n → Bool) (l : List (Fin n)) :
    G.edist v (flipSeq G v l) ≤ l.length := by
  induction l generalizing v with
  | nil => simp
  | cons a l ih =>
    have hadj : G.edist v (flipPartner G a v) ≤ 1 :=
      (edist_eq_one_iff_adj.mpr (adj_flipPartner hG a v)).le
    calc G.edist v (flipSeq G v (a :: l))
        = G.edist v (flipSeq G (flipPartner G a v) l) := rfl
      _ ≤ G.edist v (flipPartner G a v) + G.edist (flipPartner G a v)
          (flipSeq G (flipPartner G a v) l) := G.edist_triangle
      _ ≤ 1 + (l.length : ℕ∞) := add_le_add hadj (ih (flipPartner G a v))
      _ = ((a :: l).length : ℕ∞) := by
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_comm]

private theorem IsTwistedHypercube.flipSeq_apply_of_forall_lt {n : ℕ}
    {G : SimpleGraph (Fin n → Bool)} (hG : IsTwistedHypercube G) {a j : Fin n}
    (haj : a ≤ j) {l : List (Fin n)} (hl : ∀ b ∈ l, b < a) (u : Fin n → Bool) :
    flipSeq G u l j = u j := by
  induction l generalizing u with
  | nil => rfl
  | cons b l ih =>
    have hba : b < a := hl b (List.mem_cons_self)
    have hbj : b < j := lt_of_lt_of_le hba haj
    have hlt : ∀ c ∈ l, c < a := fun c hc ↦ hl c (List.mem_cons_of_mem b hc)
    rw [flipSeq_cons, ih hlt (flipPartner G b u), flipPartner_of_lt hG hbj u]

private theorem IsTwistedHypercube.maxDiffCoord_flipSeq_cons {n : ℕ}
    {G : SimpleGraph (Fin n → Bool)} (hG : IsTwistedHypercube G) (v : Fin n → Bool)
    {a : Fin n} {l : List (Fin n)} (hl : ∀ b ∈ l, b < a) :
    maxDiffCoord v (flipSeq G v (a :: l)) = a.1 + 1 := by
  rw [maxDiffCoord_eq_succ_iff]
  refine ⟨?_, fun j hj ↦ ?_⟩
  · rw [flipSeq_cons,
      IsTwistedHypercube.flipSeq_apply_of_forall_lt hG le_rfl hl (flipPartner G a v),
      flipPartner_self hG]
    exact (Bool.not_ne_self (v a)).symm
  · rw [flipSeq_cons,
      IsTwistedHypercube.flipSeq_apply_of_forall_lt hG hj.le hl (flipPartner G a v),
      flipPartner_of_lt hG hj v]

private theorem IsTwistedHypercube.flipSeq_inj_of_pairwise {n : ℕ}
    {G : SimpleGraph (Fin n → Bool)} (hG : IsTwistedHypercube G) {v : Fin n → Bool}
    {l₁ l₂ : List (Fin n)} (hl₁ : l₁.Pairwise (· > ·)) (hl₂ : l₂.Pairwise (· > ·))
    (heq : flipSeq G v l₁ = flipSeq G v l₂) : l₁ = l₂ := by
  induction l₁ generalizing v l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons a₂ l₂ =>
      exfalso
      have ha₂ : ∀ b ∈ l₂, b < a₂ := fun _ hb ↦ List.rel_of_pairwise_cons hl₂ hb
      have hmax := IsTwistedHypercube.maxDiffCoord_flipSeq_cons hG v ha₂
      rw [← heq, flipSeq_nil, maxDiffCoord_self] at hmax
      omega
  | cons a₁ l₁ ih =>
    cases l₂ with
    | nil =>
      exfalso
      have ha₁ : ∀ b ∈ l₁, b < a₁ := fun _ hb ↦ List.rel_of_pairwise_cons hl₁ hb
      have hmax := IsTwistedHypercube.maxDiffCoord_flipSeq_cons hG v ha₁
      rw [heq, flipSeq_nil, maxDiffCoord_self] at hmax
      omega
    | cons a₂ l₂ =>
      have ha₁ : ∀ b ∈ l₁, b < a₁ := fun _ hb ↦ List.rel_of_pairwise_cons hl₁ hb
      have ha₂ : ∀ b ∈ l₂, b < a₂ := fun _ hb ↦ List.rel_of_pairwise_cons hl₂ hb
      have hmax₁ := IsTwistedHypercube.maxDiffCoord_flipSeq_cons hG v ha₁
      have hmax₂ := IsTwistedHypercube.maxDiffCoord_flipSeq_cons hG v ha₂
      have hsucc : a₁.1 + 1 = a₂.1 + 1 := hmax₁.symm.trans (by rw [heq, hmax₂])
      have ha : a₁ = a₂ := Fin.ext (by omega)
      subst ha
      rw [flipSeq_cons, flipSeq_cons] at heq
      have htail := ih (List.pairwise_cons.mp hl₁).2 (List.pairwise_cons.mp hl₂).2 heq
      rw [htail]

/-- Every closed metric ball of radius `t` in an `n`-dimensional twisted hypercube contains at least
`Nat.choose (n + 1) t` vertices. -/
theorem IsTwistedHypercube.ncard_metricBall_ge_choose {n t : ℕ}
    {G : SimpleGraph (Fin n → Bool)} (hG : IsTwistedHypercube G) (v : Fin n → Bool) :
    Nat.choose (n + 1) t ≤ (G.metricBall v t).ncard := by
  classical
  let f : {s : Finset (Fin n) // s.card ≤ t} → {w : Fin n → Bool // w ∈ G.metricBall v t} :=
    fun s ↦ ⟨flipSeq G v (s.1.sort (· ≥ ·)), by
      rw [mem_metricBall_iff]
      refine (IsTwistedHypercube.edist_flipSeq_le hG v (s.1.sort (· ≥ ·))).trans ?_
      rw [Finset.length_sort]
      exact Nat.cast_le.mpr s.2⟩
  have hfinj : Function.Injective f := by
    rintro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ heq
    have hval : flipSeq G v (s₁.sort (· ≥ ·)) = flipSeq G v (s₂.sort (· ≥ ·)) :=
      congrArg Subtype.val heq
    have hsort : s₁.sort (· ≥ ·) = s₂.sort (· ≥ ·) :=
      IsTwistedHypercube.flipSeq_inj_of_pairwise hG
        (s₁.sortedGT_sort).pairwise (s₂.sortedGT_sort).pairwise hval
    have hs : s₁ = s₂ := by
      rw [← s₁.sort_toFinset (· ≥ ·), hsort, s₂.sort_toFinset (· ≥ ·)]
    exact Subtype.ext hs
  have hle_card : Fintype.card {s : Finset (Fin n) // s.card ≤ t} ≤
      Fintype.card {w : Fin n → Bool // w ∈ G.metricBall v t} :=
    Fintype.card_le_of_injective f hfinj
  have hball_eq : Fintype.card {w : Fin n → Bool // w ∈ G.metricBall v t} =
      (G.metricBall v t).ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hchoose_le : Nat.choose (n + 1) t ≤ Fintype.card {s : Finset (Fin n) // s.card ≤ t} := by
    rw [Fintype.card_subtype]
    rcases t with _ | k
    · simp only [Nat.choose_zero_right, Nat.le_zero, Finset.card_eq_zero]
      exact Finset.one_le_card.mpr ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    · let A : Finset (Finset (Fin n)) := Finset.powersetCard k Finset.univ
      let B : Finset (Finset (Fin n)) := Finset.powersetCard (k + 1) Finset.univ
      have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun s hsA hsB ↦ by
        have hA := (Finset.mem_powersetCard.mp hsA).2
        have hB := (Finset.mem_powersetCard.mp hsB).2
        omega
      have hsub : A ∪ B ⊆ Finset.univ.filter fun s : Finset (Fin n) ↦ s.card ≤ k + 1 := by
        intro s hs
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rcases Finset.mem_union.mp hs with hsA | hsB
        · exact ((Finset.mem_powersetCard.mp hsA).2).le.trans (Nat.le_succ k)
        · exact ((Finset.mem_powersetCard.mp hsB).2).le
      calc Nat.choose (n + 1) (k + 1)
          = Nat.choose n k + Nat.choose n (k + 1) := Nat.choose_succ_succ n k
        _ = A.card + B.card := by
            simp [A, B, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        _ = (A ∪ B).card := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ (Finset.univ.filter fun s : Finset (Fin n) ↦ s.card ≤ k + 1).card :=
            Finset.card_le_card hsub
  exact hchoose_le.trans (hle_card.trans_eq hball_eq)

end BallLowerBound

/-! ### 6. Deterministic volume-growth diameter lower bound -/

section LowerBound

private lemma metricSphere_succ_subset {V : Type*} (G : SimpleGraph V) (x : V) (r : ℕ) :
    G.metricSphere x (r + 1) ⊆ ⋃ u ∈ G.metricSphere x r, G.neighborSet u := by
  intro y hy
  rw [mem_metricSphere_iff] at hy
  have hyb : y ∈ G.metricBall x (r + 1) := by rw [mem_metricBall_iff, hy]
  obtain ⟨p, hp⟩ := mem_metricBall_iff_exists_walk.mp hyb
  have hp_len : p.length = r + 1 := by
    have hle : ((r + 1 : ℕ) : ℕ∞) ≤ p.length := hy ▸ p.edist_le
    exact le_antisymm hp (Nat.cast_le.mp hle)
  have hnp : ¬ p.Nil := by
    intro hnil
    rw [Walk.length_eq_zero_iff.mpr hnil] at hp_len
    omega
  have hdrop_len : p.dropLast.length = r := by
    have hdl := Walk.length_dropLast p
    omega
  have hadj : G.Adj p.penultimate y := p.adj_penultimate hnp
  have hu_le : G.edist x p.penultimate ≤ r := by
    exact (p.dropLast.edist_le).trans_eq (by rw [hdrop_len])
  have hu_ge : (r : ℕ∞) ≤ G.edist x p.penultimate := by
    have hadj_e : G.edist p.penultimate y ≤ 1 := (edist_eq_one_iff_adj.mpr hadj).le
    have htri : ((r + 1 : ℕ) : ℕ∞) ≤ G.edist x p.penultimate + 1 := by
      calc ((r + 1 : ℕ) : ℕ∞) = G.edist x y := hy.symm
        _ ≤ G.edist x p.penultimate + G.edist p.penultimate y := G.edist_triangle
        _ ≤ G.edist x p.penultimate + 1 := add_le_add_right hadj_e _
    rcases eq_or_ne (G.edist x p.penultimate) ⊤ with htop | hne
    · rw [htop]; exact le_top
    · obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne
      rw [← hk] at htri ⊢
      have hle_nat : r + 1 ≤ k + 1 := by
        exact_mod_cast htri
      exact Nat.cast_le.mpr (by omega)
  exact Set.mem_biUnion (show p.penultimate ∈ G.metricSphere x r from le_antisymm hu_le hu_ge) hadj

/-- Every metric sphere of radius `r` in an `n`-dimensional twisted hypercube has at most `n ^ r`
vertices. -/
theorem IsTwistedHypercube.ncard_metricSphere_le_pow {n : ℕ} {G : SimpleGraph (Fin n → Bool)}
    (hG : IsTwistedHypercube G) (v : Fin n → Bool) (r : ℕ) :
    (G.metricSphere v r).ncard ≤ n ^ r := by
  classical
  induction r with
  | zero => simp
  | succ r ih =>
    have hfin := (Set.toFinite (G.metricSphere v r))
    have hsub : G.metricSphere v (r + 1) ⊆
        (hfin.toFinset.biUnion fun u ↦ G.neighborFinset u : Finset (Fin n → Bool)) := by
      intro y hy
      rcases Set.mem_iUnion₂.mp (metricSphere_succ_subset G v r hy) with ⟨u, hu, huy⟩
      exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
        ⟨u, hfin.mem_toFinset.mpr hu, (G.mem_neighborFinset u y).mpr huy⟩)
    have hcard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at hcard
    have hfin_eq : hfin.toFinset.card = (G.metricSphere v r).ncard := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    calc (G.metricSphere v (r + 1)).ncard
        ≤ (hfin.toFinset.biUnion fun u ↦ G.neighborFinset u).card := hcard
      _ ≤ ∑ u ∈ hfin.toFinset, (G.neighborFinset u).card := Finset.card_biUnion_le
      _ = ∑ u ∈ hfin.toFinset, G.degree u := by
          simp_rw [card_neighborFinset_eq_degree]
      _ = ∑ _u ∈ hfin.toFinset, n := Finset.sum_congr rfl fun u _ ↦
          IsTwistedHypercube.degree_eq hG u
      _ = (G.metricSphere v r).ncard * n := by
          rw [Finset.sum_const, smul_eq_mul, hfin_eq]
      _ ≤ n ^ r * n := Nat.mul_le_mul_right n ih
      _ = n ^ (r + 1) := (pow_succ n r).symm

private lemma sum_range_succ_add_one_le {n : ℕ} (hn : 2 ≤ n) (d : ℕ) :
    (∑ r ∈ Finset.range (d + 1), n ^ r) + 1 ≤ 2 * n ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ]
    have hmul : 2 * n ^ d ≤ n * n ^ d := Nat.mul_le_mul_right (n ^ d) hn
    calc (∑ r ∈ Finset.range (d + 1), n ^ r + n ^ (d + 1)) + 1
        = (∑ r ∈ Finset.range (d + 1), n ^ r + 1) + n ^ (d + 1) := by ring
      _ ≤ 2 * n ^ d + n ^ (d + 1) := Nat.add_le_add_right ih _
      _ ≤ n * n ^ d + n ^ (d + 1) := Nat.add_le_add_right hmul _
      _ = 2 * n ^ (d + 1) := by rw [← pow_succ', two_mul]

/-- Every closed metric ball of radius `d` in an `n`-dimensional twisted hypercube (`1 ≤ n`) has
at most `2 * n ^ d` vertices. -/
theorem IsTwistedHypercube.ncard_metricBall_le_two_mul_pow {n : ℕ} (hn : 1 ≤ n)
    {G : SimpleGraph (Fin n → Bool)} (hG : IsTwistedHypercube G) (v : Fin n → Bool) (d : ℕ) :
    (G.metricBall v d).ncard ≤ 2 * n ^ d := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hle : (G.metricBall v d).ncard ≤ (Set.univ : Set (Fin 1 → Bool)).ncard :=
      Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin] at hle
    simpa using hle
  · have hn2' : 2 ≤ n := hn2
    have hcov : G.metricBall v d ⊆ ⋃ r ∈ Finset.range (d + 1), G.metricSphere v r := by
      intro y hy
      rw [mem_metricBall_iff] at hy
      have hne : G.edist v y ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top d) hy
      have hdist : G.dist v y ≤ d := ENat.toNat_le_of_le_natCast hy
      refine Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hdist)) ?_
      rw [mem_metricSphere_iff, SimpleGraph.dist, ENat.natCast_toNat hne]
    have hncard_biUnion :
        (⋃ r ∈ Finset.range (d + 1), G.metricSphere v r).ncard ≤
          ∑ r ∈ Finset.range (d + 1), (G.metricSphere v r).ncard := by
      induction (Finset.range (d + 1)) using Finset.induction with
      | empty => simp
      | @insert r s hrs ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert hrs]
        exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
    calc (G.metricBall v d).ncard
        ≤ (⋃ r ∈ Finset.range (d + 1), G.metricSphere v r).ncard :=
          Set.ncard_le_ncard hcov (Set.toFinite _)
      _ ≤ ∑ r ∈ Finset.range (d + 1), (G.metricSphere v r).ncard := hncard_biUnion
      _ ≤ ∑ r ∈ Finset.range (d + 1), n ^ r :=
          Finset.sum_le_sum fun r _ ↦ IsTwistedHypercube.ncard_metricSphere_le_pow hG v r
      _ ≤ 2 * n ^ d := (Nat.le_succ _).trans (sum_range_succ_add_one_le hn2' d)

/-- Deterministic volume-growth diameter lower bound: for `n ≥ 2`, every `n`-dimensional twisted
hypercube satisfies `((n : ℝ) - 1) / Real.logb 2 n ≤ (G.diam : ℝ)`. -/
theorem IsTwistedHypercube.sub_one_div_logb_le_diam {n : ℕ} (hn : 2 ≤ n)
    {G : SimpleGraph (Fin n → Bool)} (hG : IsTwistedHypercube G) :
    ((n : ℝ) - 1) / Real.logb 2 n ≤ (G.diam : ℝ) := by
  let v : Fin n → Bool := fun _ ↦ false
  have hball_univ : G.metricBall v G.diam = Set.univ := by
    ext w
    simp only [mem_metricBall_iff, Set.mem_univ, iff_true]
    exact edist_le_ediam.trans_eq
      (natCast_diam_eq_ediam_iff.mpr (IsTwistedHypercube.ediam_ne_top hG)).symm
  have hcard : 2 ^ n = (G.metricBall v G.diam).ncard := by
    rw [hball_univ, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have hpow : 2 ^ n ≤ 2 * n ^ G.diam :=
    hcard ▸
      IsTwistedHypercube.ncard_metricBall_le_two_mul_pow (by omega : 1 ≤ n) hG v G.diam
  have hpow_pred : 2 ^ (n - 1) ≤ n ^ G.diam := by
    have hsplit : 2 ^ n = 2 * 2 ^ (n - 1) := by
      have hn1 : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hn1, pow_succ']
    omega
  have hpow_real : (2 : ℝ) ^ (n - 1) ≤ (n : ℝ) ^ G.diam := by
    exact_mod_cast hpow_pred
  have hlog : Real.logb 2 ((2 : ℝ) ^ (n - 1)) ≤ Real.logb 2 ((n : ℝ) ^ G.diam) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow_real
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Real.logb_pow] at hlog
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [hcast] at hlog
  have hlog_pos : 0 < Real.logb 2 n :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
  exact (div_le_iff₀ hlog_pos).mpr hlog

end LowerBound

/-! ### 7. Deterministic quasirandomness-to-diameter upper bound -/

section UpperBound

/-- Deterministic quasirandomness-to-diameter upper bound: if `2 ≤ n₀ ≤ n`, `3 ≤ t`, and `G` is
an `n`-dimensional twisted hypercube belonging to `quasirandomEvent n k t` for every
`k ∈ Finset.Icc n₀ n`, then
`(G.diam : ℝ) ≤ (n₀ : ℝ) + ((t : ℝ) + 1) / ((t : ℝ) - 2) * ((n : ℝ) / Real.logb 2 n₀)`. -/
theorem IsTwistedHypercube.diam_le_of_forall_mem_quasirandomEvent {n n₀ t : ℕ}
    (hn₀ : 2 ≤ n₀) (hn : n₀ ≤ n) (ht : 3 ≤ t) {G : SimpleGraph (Fin n → Bool)}
    (hG : IsTwistedHypercube G)
    (hE : ∀ k ∈ Finset.Icc n₀ n, G ∈ quasirandomEvent n k t) :
    (G.diam : ℝ) ≤ (n₀ : ℝ) + ((t : ℝ) + 1) / ((t : ℝ) - 2) * ((n : ℝ) / Real.logb 2 n₀) := by
  let L₀ : ℝ := Real.logb 2 n₀
  have hL₀_pos : 0 < L₀ := Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n₀))
  have ht2_pos : 0 < (t : ℝ) - 2 := by
    have ht3 : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    linarith
  let c : ℝ := ((t : ℝ) + 1) / (((t : ℝ) - 2) * L₀)
  have hc_pos : 0 < c := by positivity
  have hc_mul : c * (((t : ℝ) - 2) * L₀) = (t : ℝ) + 1 := by
    have hne : ((t : ℝ) - 2) * L₀ ≠ 0 := (mul_pos ht2_pos hL₀_pos).ne'
    simp only [c, div_mul_cancel₀ _ hne]
  have hstrong : ∀ m : ℕ, m ≤ n → ∀ u v : Fin n → Bool, maxDiffCoord u v = m →
      (G.dist u v : ℝ) ≤ if m < n₀ then (m : ℝ) else (n₀ : ℝ) + c * (m : ℝ) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hmn u v hm
      by_cases hm_lt : m < n₀
      · simp only [hm_lt, ↓reduceIte]
        have hdist : G.dist u v ≤ m := hm ▸ IsTwistedHypercube.dist_le_maxDiffCoord hG u v
        exact_mod_cast hdist
      · simp only [hm_lt, ↓reduceIte]
        have hm_ge : n₀ ≤ m := Nat.le_of_not_lt hm_lt
        have hm_mem : m ∈ Finset.Icc n₀ n := Finset.mem_Icc.mpr ⟨hm_ge, hmn⟩
        have hk0 : 0 < m := by omega
        obtain ⟨w, hw_edist, hw_alpha⟩ :=
          (mem_quasirandomEvent_iff_of_pos_le hk0 hmn).mp (hE m hm_mem) u v hm
        let k : Fin n := ⟨m - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hk0 Nat.zero_lt_one) hmn⟩
        let u' : Fin n → Bool := flipPartner G k w.1
        have hw_edist' : G.edist u w.1 ≤ (t : ℕ∞) := by
          let hhom : G.induce (subcubeVerts (m - 1) u) →g G :=
            (SimpleGraph.Embedding.induce (subcubeVerts (m - 1) u)).toHom
          exact (hhom.edist_le ⟨u, self_mem_subcubeVerts (m - 1) u⟩ w).trans hw_edist
        have hu'_edist : G.edist u u' ≤ ((t + 1 : ℕ) : ℕ∞) := by
          have hadj : G.edist w.1 u' ≤ 1 :=
            (edist_eq_one_iff_adj.mpr (adj_flipPartner hG k w.1)).le
          calc G.edist u u' ≤ G.edist u w.1 + G.edist w.1 u' := G.edist_triangle
            _ ≤ (t : ℕ∞) + 1 := add_le_add hw_edist' hadj
            _ = ((t + 1 : ℕ) : ℕ∞) := by push_cast; ring
        have hu'_dist : (G.dist u u' : ℝ) ≤ (t : ℝ) + 1 := by
          have hle : G.dist u u' ≤ t + 1 := ENat.toNat_le_of_le_natCast hu'_edist
          exact_mod_cast hle
        let m' : ℕ := maxDiffCoord u' v
        have hm_log : L₀ ≤ Real.logb 2 m :=
          Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (by omega : 0 < n₀))
            (by exact_mod_cast hm_ge)
        have hstep_dec : (m' : ℝ) ≤ (m : ℝ) - ((t : ℝ) - 2) * L₀ := by
          have h1 : ((t : ℝ) - 2) * L₀ ≤ ((t : ℝ) - 2) * Real.logb 2 m :=
            mul_le_mul_of_nonneg_left hm_log ht2_pos.le
          have hw_alpha' : (m' : ℝ) ≤ (m : ℝ) - ((t : ℝ) - 2) * Real.logb 2 m := hw_alpha
          linarith
        have hm'_lt : m' < m := by
          have hpos_dec : 0 < ((t : ℝ) - 2) * L₀ := mul_pos ht2_pos hL₀_pos
          have hm'_real : (m' : ℝ) < (m : ℝ) := by linarith
          exact Nat.cast_lt.mp hm'_real
        have hm'_le_n : m' ≤ n := hm'_lt.le.trans hmn
        have hc_step : (t : ℝ) + 1 ≤ c * ((m : ℝ) - (m' : ℝ)) := by
          have hdiff : ((t : ℝ) - 2) * L₀ ≤ (m : ℝ) - (m' : ℝ) := by linarith
          calc (t : ℝ) + 1 = c * (((t : ℝ) - 2) * L₀) := hc_mul.symm
            _ ≤ c * ((m : ℝ) - (m' : ℝ)) := mul_le_mul_of_nonneg_left hdiff hc_pos.le
        have htri : (G.dist u v : ℝ) ≤ (G.dist u u' : ℝ) + (G.dist u' v : ℝ) := by
          exact_mod_cast
            (PaperLib.SimpleGraph.IsTwistedHypercube.connected hG).dist_triangle
              (u := u) (v := u') (w := v)
        have ih_m' := ih m' hm'_lt hm'_le_n u' v rfl
        by_cases hm'_lt_n₀ : m' < n₀
        · simp only [hm'_lt_n₀, ↓reduceIte] at ih_m'
          have hm'_nonneg : (0 : ℝ) ≤ (m' : ℝ) := Nat.cast_nonneg m'
          have hm'_le_n₀ : (m' : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hm'_lt_n₀.le
          have hcm : (t : ℝ) + 1 ≤ c * (m : ℝ) := by
            calc (t : ℝ) + 1 ≤ c * ((m : ℝ) - (m' : ℝ)) := hc_step
              _ ≤ c * (m : ℝ) := mul_le_mul_of_nonneg_left (by linarith) hc_pos.le
          linarith
        · simp only [hm'_lt_n₀, ↓reduceIte] at ih_m'
          nlinarith
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  let m : ℕ := maxDiffCoord u v
  have hm_le_n : m ≤ n := maxDiffCoord_le u v
  have huv_bound := hstrong m hm_le_n u v rfl
  have hcr : c * (n : ℝ) = ((t : ℝ) + 1) / ((t : ℝ) - 2) * ((n : ℝ) / Real.logb 2 n₀) := by
    have hL₀_ne : Real.logb 2 n₀ ≠ 0 := hL₀_pos.ne'
    have ht2_ne : (t : ℝ) - 2 ≠ 0 := ht2_pos.ne'
    simp only [c, L₀]
    field_simp
  rw [huv] at huv_bound
  rw [← hcr]
  by_cases hm_lt : m < n₀
  · simp only [hm_lt, ↓reduceIte] at huv_bound
    have hm_le_n₀ : (m : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hm_lt.le
    have hcn_pos : 0 < c * (n : ℝ) :=
      mul_pos hc_pos (by exact_mod_cast lt_of_lt_of_le (by omega : 0 < n₀) hn)
    linarith
  · simp only [hm_lt, ↓reduceIte] at huv_bound
    have hm_le_n_real : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm_le_n
    nlinarith

/-- Unconditional non-degenerate joint-hypothesis witness for
`Papers.arxiv_2306_01728.IsTwistedHypercube.diam_le_of_forall_mem_quasirandomEvent`,
realized by the $2$-dimensional hypercube $Q_2$ with `n = 2`, `n₀ = 2`, and `t = 3`. -/
theorem exists_nontrivial_quasirandomEvent_witness :
    ∃ (n n₀ t : ℕ) (G : SimpleGraph (Fin n → Bool)),
      2 ≤ n ∧ 2 ≤ n₀ ∧ n₀ ≤ n ∧ 3 ≤ t ∧ G ≠ ⊥ ∧ G ≠ ⊤ ∧
        IsTwistedHypercube G ∧ ∀ k ∈ Finset.Icc n₀ n, G ∈ quasirandomEvent n k t := by
  refine ⟨2, 2, 3, hypercubeGraph 2, le_rfl, le_rfl, le_rfl, le_rfl, ?_, ?_,
    PaperLib.SimpleGraph.isTwistedHypercube_hypercubeGraph 2, ?_⟩
  · exact mt hypercubeGraph_eq_bot_iff.mp (by decide)
  · intro htop
    have hadj : (hypercubeGraph 2).Adj (fun _ ↦ false) (fun _ ↦ true) := by
      rw [htop]
      exact fun h ↦ Bool.false_ne_true (congrFun h 0)
    rw [hypercubeGraph_adj] at hadj
    obtain ⟨i, _, heq⟩ := hadj
    fin_cases i
    · exact Bool.false_ne_true (heq 1 (by decide))
    · exact Bool.false_ne_true (heq 0 (by decide))
  · intro k hk
    have hk2 : k = 2 := by
      simp only [Finset.mem_Icc] at hk
      omega
    subst hk2
    rw [mem_quasirandomEvent_iff_of_pos_le (by decide : 0 < 2) le_rfl]
    intro u v huv
    let w₀ : Fin 2 → Bool := fun i ↦ if i = 0 then v 0 else u 1
    have hw₀_mem : w₀ ∈ subcubeVerts 1 u := by
      rw [mem_subcubeVerts_iff_maxDiffCoord_le, maxDiffCoord_le_iff]
      intro j hj
      fin_cases j
      · simp at hj
      · rfl
    have hflip : flipPartner (hypercubeGraph 2) ⟨1, by decide⟩ w₀ = v := by
      refine (flipPartner_eq_iff (PaperLib.SimpleGraph.isTwistedHypercube_hypercubeGraph 2)
        ⟨1, by decide⟩ w₀ v).mpr ⟨?_, ?_, ?_⟩
      · rw [hypercubeGraph_adj]
        have hu1 : u ⟨1, by decide⟩ ≠ v ⟨1, by decide⟩ := ne_of_succ_val_eq_maxDiffCoord huv.symm
        refine ⟨⟨1, by decide⟩, hu1, fun j hj ↦ ?_⟩
        fin_cases j
        · rfl
        · exact (hj rfl).elim
      · have hu1 : u ⟨1, by decide⟩ ≠ v ⟨1, by decide⟩ := ne_of_succ_val_eq_maxDiffCoord huv.symm
        cases hu : u 1 <;> cases hv : v 1 <;> simp_all [w₀]
      · intro j hj
        fin_cases j <;> simp at hj
    refine ⟨⟨w₀, hw₀_mem⟩, ?_, ?_⟩
    · by_cases h0 : w₀ 0 = u 0
      · have hwu : w₀ = u := by
          ext j
          fin_cases j
          · exact h0
          · rfl
        have hsub_eq : (⟨w₀, hw₀_mem⟩ : subcubeVerts 1 u) = ⟨u, self_mem_subcubeVerts 1 u⟩ :=
          Subtype.ext hwu
        rw [hsub_eq, SimpleGraph.edist_self]
        exact zero_le
      · have hadj_uw : (hypercubeGraph 2).Adj u w₀ := by
          rw [hypercubeGraph_adj]
          refine ⟨0, Ne.symm h0, fun j hj ↦ ?_⟩
          fin_cases j
          · exact (hj rfl).elim
          · rfl
        have hadj_ind : ((hypercubeGraph 2).induce (subcubeVerts 1 u)).Adj
            ⟨u, self_mem_subcubeVerts 1 u⟩ ⟨w₀, hw₀_mem⟩ := hadj_uw
        exact (edist_eq_one_iff_adj.mpr hadj_ind).le.trans (by norm_num)
    · rw [hflip, maxDiffCoord_self, Nat.cast_zero, Nat.cast_ofNat,
        Real.logb_self_eq_one (by norm_num)]
      norm_num

end UpperBound

end Papers.arxiv_2306_01728
