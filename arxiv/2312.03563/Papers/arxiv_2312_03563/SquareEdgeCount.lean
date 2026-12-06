module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Frieze, Aditya Raut, "A note on the
   chromatic number of the square of a sparse random graph", arXiv:2312.03563,
   https://arxiv.org/abs/2312.03563. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03563.Defs
public import Papers.arxiv_2312_03563.MaxDegree

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.DegreeExtremum
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import PaperLib.Probability.Combinatorics.SetBernoulli.SecondMoment

/-!
# Global and Small-Set Square-Edge Density Bounds (Lemma 6, Equations (2) and (3))

This module formalizes the global edge-count bound for $G^2$ (Lemma 6), the
large-set extremal square-edge density bound (Equation (2)), and the small-set $G$-edge
density bounds (Equation (3) and the sublinear edge-density regimes for Lemma 8) in
$G_{n, c / n}$ in Lean with standard axioms.

## Main declarations

- `holdsWhp_totalEdgeCount_graphSquare_lt`: Lemma 6, showing that w.h.p.
  $e(G^2) < c(c + 1) n$ via Chebyshev's inequality applied separately to $2 e(G)$ and the
  $2$-path count $\sum_v \binom{d_G(v)}{2}$.
- `holdsWhp_maxSquareEdgesOfCard_le_of_lem3`: direct Lemma 6 corollary $\nu_s \le
  10 k_0 c^2 (c + 1) s$ for $s \ge s_0$.
- `holdsWhp_maxSquareEdgesOfCard_le`: Equation (2), showing w.h.p. $\nu_s \le 10 k_0 c^3 s$ for
  all $s \ge s_0$ from the $2$-path bound of Lemma 6 combined with the small-set $G$-edge bound
  below $(c + 1) n / (10 c^2 k_0)$.
- `holdsWhp_inducedEdgeCount_le_half_eps_maxDeg`: Equation (3), showing w.h.p.
  $e_G(S) \le \frac{\varepsilon \Delta}{2} |S|$ for all $|S| \le s_0$.
- `holdsWhp_inducedEdgeCount_le_two_mul_c`, `holdsWhp_inducedEdgeCount_le_one_add_half_c`,
  `holdsWhp_inducedEdgeCount_le_five_fourths`:
  small-set $G$-edge density bounds $e_G(S) \le 2 c |S|$ (for $c \ge 1$),
  $e_G(S) \le (1 + c / 2) |S|$ (for $0 < c \le 1$), and $e_G(S) \le \frac{5}{4}|S|$ (for $c > 0$)
  on $|S| \le s_0$.

## Source correspondence

Corresponds to `main.tex`:
- Section 2 (Lemma 6, Equations (2)–(3), lines 480–501):
  `holdsWhp_totalEdgeCount_graphSquare_lt`, `holdsWhp_maxSquareEdgesOfCard_le`,
  `holdsWhp_maxSquareEdgesOfCard_le_of_lem3`, `holdsWhp_inducedEdgeCount_le_half_eps_maxDeg`.
- Section 3.3 (Lemma 6 proof, lines 658–677): `holdsWhp_totalEdgeCount_graphSquare_lt`.
- Section 3.5 (Lemma 8 small-set $G$-edge bound, lines 742–746):
  `holdsWhp_inducedEdgeCount_le_two_mul_c`, `holdsWhp_inducedEdgeCount_le_one_add_half_c`.
-/

public section

namespace Papers.arxiv_2312_03563

open Filter MeasureTheory Measure ProbabilityTheory Real SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory Topology

/-! ### 1. Elementary Binomial, Factorial, and Probability Helpers -/

private lemma one_add_inv_pow_le_exp {k : ℕ} (hk : 0 < k) :
    (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ k ≤ Real.exp 1 := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h1 : 1 + 1 / (k : ℝ) ≤ Real.exp (1 / (k : ℝ)) := by
    simpa [add_comm] using Real.add_one_le_exp (1 / (k : ℝ))
  rw [show ((k + 1 : ℕ) : ℝ) / (k : ℝ) = 1 + 1 / (k : ℝ) by push_cast; field_simp [hkpos.ne']]
  calc (1 + 1 / (k : ℝ)) ^ k
      ≤ (Real.exp (1 / (k : ℝ))) ^ k := pow_le_pow_left₀ (by positivity) h1 k
    _ = Real.exp 1 := by rw [← Real.exp_nat_mul, mul_one_div_cancel hkpos.ne']

private lemma pow_div_exp_le_factorial (k : ℕ) :
    ((k : ℝ) / Real.exp 1) ^ k ≤ (Nat.factorial k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp [inv_le_one_iff₀, Real.one_le_exp zero_le_one]
    · have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
      have hpow := one_add_inv_pow_le_exp (Nat.pos_of_ne_zero hk)
      have heq : (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ k =
          (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) / Real.exp 1) ^ k := by
        rw [← mul_pow]; congr 1; field_simp [hkpos.ne']
      have hmul : (((k + 1 : ℕ) : ℝ) / Real.exp 1) ^ (k + 1) ≤
          ((k + 1 : ℕ) : ℝ) * ((k : ℝ) / Real.exp 1) ^ k := by
        rw [pow_succ, mul_comm _ (((k + 1 : ℕ) : ℝ) / Real.exp 1), heq]
        calc (((k + 1 : ℕ) : ℝ) / Real.exp 1) *
              ((((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ k * ((k : ℝ) / Real.exp 1) ^ k)
            ≤ (((k + 1 : ℕ) : ℝ) / Real.exp 1) * (Real.exp 1 * ((k : ℝ) / Real.exp 1) ^ k) := by
              gcongr
          _ = ((k + 1 : ℕ) : ℝ) * ((k : ℝ) / Real.exp 1) ^ k := by
              rw [← mul_assoc, div_mul_cancel₀ _ (Real.exp_pos 1).ne']
      rw [Nat.factorial_succ, Nat.cast_mul]
      exact hmul.trans (mul_le_mul_of_nonneg_left ih (by positivity))

private lemma choose_le_mul_exp_div_pow (m k : ℕ) :
    (m.choose k : ℝ) ≤ ((m : ℝ) * Real.exp 1 / (k : ℝ)) ^ k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have h1 : (m.choose k : ℝ) ≤ (m : ℝ) ^ k / (Nat.factorial k : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))]
      exact_mod_cast (by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow m k : m.choose k * Nat.factorial k ≤ m ^ k)
    refine h1.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_div_exp_le_factorial k)).trans_eq ?_)
    rw [div_pow, div_pow, mul_pow]; field_simp [hkpos.ne', (Real.exp_pos 1).ne']

private lemma sum_Icc_pow_le_two_mul {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) (a b : ℕ) :
    ∑ s ∈ Finset.Icc a b, r ^ s ≤ 2 * r ^ a := by
  by_cases hab : a ≤ b
  · have hgeom : ∀ N : ℕ, ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j ≤ 2 := fun N ↦ by
      have heq : ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j = 2 - 2 * (1 / 2 : ℝ) ^ N := by
        induction N with
        | zero => simp
        | succ N ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N]
    calc ∑ s ∈ Finset.Icc a b, r ^ s
        ≤ ∑ s ∈ Finset.Ico a (b + 1), r ^ s := Finset.sum_le_sum_of_subset_of_nonneg
            (fun s hs ↦ Finset.mem_Ico.mpr
              ⟨(Finset.mem_Icc.mp hs).1, Nat.lt_succ_of_le (Finset.mem_Icc.mp hs).2⟩)
            (fun _ _ _ ↦ pow_nonneg hr0 _)
      _ = r ^ a * ∑ j ∈ Finset.range (b + 1 - a), r ^ j := by
          rw [Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ pow_add r a j
      _ ≤ r ^ a * ∑ j ∈ Finset.range (b + 1 - a), (1 / 2 : ℝ) ^ j := by gcongr
      _ ≤ r ^ a * 2 := mul_le_mul_of_nonneg_left (hgeom _) (pow_nonneg hr0 a)
      _ = 2 * r ^ a := mul_comm _ _
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    exact mul_nonneg (by norm_num) (pow_nonneg hr0 a)

private lemma binomialRandom_real_forall_edge {V : Type*} [Countable V] (p : unitInterval)
    (E : Finset (Sym2 V)) (hD : ∀ e ∈ E, ¬e.IsDiag) :
    (G(V, p)).real {G : SimpleGraph V | ∀ e ∈ E, e ∈ G.edgeSet} = (p : ℝ) ^ E.card := by
  let H : SimpleGraph V := SimpleGraph.fromEdgeSet (E : Set (Sym2 V))
  have hE : H.edgeSet = (E : Set (Sym2 V)) := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    exact (Set.disjoint_left.mpr fun e he ↦ hD e (Finset.mem_coe.mp he)).sdiff_eq_left
  have hset : {G : SimpleGraph V | ∀ e ∈ E, e ∈ G.edgeSet} = {G : SimpleGraph V | H ≤ G} := by
    ext G; simp only [Set.mem_ofPred_eq, ← SimpleGraph.edgeSet_subset_edgeSet, hE,
      Set.subset_def, Finset.mem_coe]
  rw [hset, SimpleGraph.binomialRandom_real_le p (hE ▸ E.finite_toSet), hE, Set.ncard_coe_finset]

private lemma probReal_ge_le_variance_div_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ)
    {m δ : ℝ} (hδ : 0 < δ) (hm : ∫ ω, X ω ∂μ ≤ m) :
    μ.real {ω | m + δ ≤ X ω} ≤ Var[X; μ] / δ ^ 2 := by
  have hsub : {ω | m + δ ≤ X ω} ⊆ {ω | δ ≤ |X ω - ∫ x, X x ∂μ|} := fun ω hω ↦
    le_trans (by linarith [show m + δ ≤ X ω from hω, show ∫ x, X x ∂μ ≤ m from hm] :
      δ ≤ X ω - ∫ x, X x ∂μ) (le_abs_self _)
  have hreal : μ.real {ω | δ ≤ |X ω - ∫ x, X x ∂μ|} ≤ Var[X; μ] / δ ^ 2 := by
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (meas_ge_le_variance_div_sq hX hδ)).trans_eq
      (ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _)))
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans hreal

private lemma card_unorderedPairs_le_choose_two {V : Type*} [DecidableEq V] (A : Finset V) :
    (A.offDiag.image fun p ↦ s(p.1, p.2)).card ≤ A.card.choose 2 := by
  have h2 : 2 * (A.offDiag.image fun p ↦ s(p.1, p.2)).card ≤ A.offDiag.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p : V × V ↦ s(p.1, p.2))
      (t := A.offDiag.image fun p ↦ s(p.1, p.2)) (fun _ hp ↦ Finset.mem_image_of_mem _ hp),
      mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun e he ↦ ?_
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp he; rw [Finset.mem_offDiag] at hab
    have hsub : {(a, b), (b, a)} ⊆ A.offDiag.filter (fun p ↦ s(p.1, p.2) = s(a, b)) := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr hab, rfl⟩
      · obtain rfl := Finset.mem_singleton.mp hx'
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_offDiag.mpr ⟨hab.2.1, hab.1, hab.2.2.symm⟩, Sym2.eq_swap⟩
    have hne : (a, b) ≠ (b, a) := fun h ↦ hab.2.2 (Prod.ext_iff.mp h).1
    exact (by simp [Finset.card_pair hne] : 2 ≤ ({(a, b), (b, a)} : Finset (V × V)).card).trans
      (Finset.card_le_card hsub)
  rw [Finset.offDiag_card] at h2; rw [Nat.choose_two_right]
  generalize A.card = k at h2 ⊢
  rcases k with _ | m
  · simp at h2; simp [h2]
  · have hd : 2 ∣ (m + 1) * m := by simpa [mul_comm] using (Nat.even_mul_succ_self m).two_dvd
    have := Nat.div_mul_cancel hd
    have hmul : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
    rw [Nat.add_sub_cancel]; omega

/-! ### 2. Induced-Edge Tail and Master Union-Bound Engine -/

private lemma sum_probReal_inducedEdgeCount_ge_le {c : ℝ} (hc : 0 < c) {n s : ℕ}
    (hn : 0 < n) (hp : (sparseProb c n : ℝ) = c / (n : ℝ)) {α : ℝ} (hα : 0 < α) (hs : 1 ≤ s) :
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        (sparseGnp c n).real
          {G : SimpleGraph (Fin n) | (⌊α * (s : ℝ)⌋₊ + 1) ≤ inducedEdgeCount G S} ≤
      ((n : ℝ) * Real.exp 1 / (s : ℝ)) ^ s *
        ((s : ℝ) * Real.exp 1 * c / (2 * α * (n : ℝ))) ^ (⌊α * (s : ℝ)⌋₊ + 1) := by
  classical
  set t : ℕ := ⌊α * (s : ℝ)⌋₊ + 1
  have hspos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have ht_gt : α * (s : ℝ) < (t : ℝ) := by dsimp only [t]; push_cast; exact Nat.lt_floor_add_one _
  have hchoose_s2 : ((s.choose 2 : ℕ) : ℝ) ≤ (s : ℝ) ^ 2 / 2 := by
    have hnat : 2 * s.choose 2 ≤ s ^ 2 := by
      rw [Nat.choose_two_right, sq]; have := Nat.mul_le_mul_left s (Nat.sub_le s 1); omega
    linarith [show (2 * s.choose 2 : ℝ) ≤ (s : ℝ) ^ 2 by exact_mod_cast hnat]
  have hterm : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
      (sparseGnp c n).real {G : SimpleGraph (Fin n) | t ≤ inducedEdgeCount G S} ≤
        ((s : ℝ) * Real.exp 1 * c / (2 * α * (n : ℝ))) ^ t := fun S hS ↦ by
    have hSc : S.card = s := (Finset.mem_powersetCard.mp hS).2
    let E_S : Finset (Sym2 (Fin n)) := S.offDiag.image fun p ↦ s(p.1, p.2)
    have hE_diag : ∀ e ∈ E_S, ¬e.IsDiag := fun e he hdg ↦ by
      obtain ⟨p, hp', rfl⟩ := Finset.mem_image.mp he
      exact (Finset.mem_offDiag.mp hp').2.2 (Sym2.mk_isDiag_iff.mp hdg)
    have hE_card : E_S.card ≤ s.choose 2 := hSc ▸ card_unorderedPairs_le_choose_two S
    have hcov : {G : SimpleGraph (Fin n) | t ≤ inducedEdgeCount G S} ⊆
        ⋃ F ∈ E_S.powersetCard t, {G : SimpleGraph (Fin n) | ∀ e ∈ F, e ∈ G.edgeSet} := by
      intro G hG; rw [Set.mem_ofPred_eq, inducedEdgeCount_eq_card_edgeFinset] at hG
      have hsub : ((G.induce (S : Set (Fin n))).edgeFinset.image (Sym2.map Subtype.val)) ⊆
          E_S.filter (fun e ↦ e ∈ G.edgeSet) := by
        intro e he; obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he
        induction e₀ using Sym2.ind with | _ a b =>
        rw [mem_edgeFinset, mem_edgeSet] at he₀; change G.Adj a.1 b.1 at he₀
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
          ⟨(a.1, b.1), Finset.mem_offDiag.mpr ⟨a.2, b.2, G.ne_of_adj he₀⟩, rfl⟩, he₀⟩
      have hcard_filt : t ≤ (E_S.filter (fun e ↦ e ∈ G.edgeSet)).card := by
        refine hG.trans ?_
        rw [← Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
        exact Finset.card_le_card hsub
      obtain ⟨F, hFsub, hFcard⟩ := Finset.exists_subset_card_eq hcard_filt
      exact Set.mem_biUnion (Finset.mem_powersetCard.mpr
        ⟨fun e he ↦ (Finset.mem_filter.mp (hFsub he)).1, hFcard⟩)
        fun e he ↦ (Finset.mem_filter.mp (hFsub he)).2
    have hprob_S : (sparseGnp c n).real {G | t ≤ inducedEdgeCount G S} ≤
        ((s.choose 2).choose t : ℝ) * (c / (n : ℝ)) ^ t := by
      calc (sparseGnp c n).real {G | t ≤ inducedEdgeCount G S}
          ≤ (sparseGnp c n).real (⋃ F ∈ E_S.powersetCard t, {G | ∀ e ∈ F, e ∈ G.edgeSet}) :=
            measureReal_mono hcov (measure_ne_top _ _)
        _ ≤ ∑ F ∈ E_S.powersetCard t, (sparseGnp c n).real {G | ∀ e ∈ F, e ∈ G.edgeSet} :=
            measureReal_biUnion_finset_le _ _
        _ = (E_S.card.choose t : ℝ) * (c / (n : ℝ)) ^ t := by
            have h1 : ∀ F ∈ E_S.powersetCard t,
                (sparseGnp c n).real {G | ∀ e ∈ F, e ∈ G.edgeSet} = (c / (n : ℝ)) ^ t :=
              fun F hF ↦ by
                rw [sparseGnp_def, binomialRandom_real_forall_edge (sparseProb c n) F
                  (fun e he ↦ hE_diag e ((Finset.mem_powersetCard.mp hF).1 he)),
                  (Finset.mem_powersetCard.mp hF).2, hp]
            rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
        _ ≤ ((s.choose 2).choose t : ℝ) * (c / (n : ℝ)) ^ t := by gcongr
    have h1 : ((s.choose 2).choose t : ℝ) ≤ ((s : ℝ) ^ 2 / 2 * Real.exp 1 / (t : ℝ)) ^ t :=
      (choose_le_mul_exp_div_pow (s.choose 2) t).trans (by gcongr)
    have h2 : (s : ℝ) ^ 2 / 2 * Real.exp 1 / (t : ℝ) * (c / (n : ℝ)) ≤
        (s : ℝ) * Real.exp 1 * c / (2 * α * (n : ℝ)) := by
      have hdiv : (s : ℝ) ^ 2 / 2 * Real.exp 1 / (t : ℝ) ≤
          (s : ℝ) ^ 2 / 2 * Real.exp 1 / (α * (s : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hα hspos) ht_gt.le
      refine (mul_le_mul_of_nonneg_right hdiv (by positivity)).trans_eq ?_
      field_simp [hspos.ne', hα.ne', hnpos.ne']
    calc (sparseGnp c n).real {G | t ≤ inducedEdgeCount G S}
        ≤ ((s.choose 2).choose t : ℝ) * (c / (n : ℝ)) ^ t := hprob_S
      _ ≤ ((s : ℝ) ^ 2 / 2 * Real.exp 1 / (t : ℝ)) ^ t * (c / (n : ℝ)) ^ t := by gcongr
      _ = ((s : ℝ) ^ 2 / 2 * Real.exp 1 / (t : ℝ) * (c / (n : ℝ))) ^ t := (mul_pow _ _ _).symm
      _ ≤ ((s : ℝ) * Real.exp 1 * c / (2 * α * (n : ℝ))) ^ t := by gcongr
  calc ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
        (sparseGnp c n).real {G | t ≤ inducedEdgeCount G S}
      ≤ (n.choose s : ℝ) * ((s : ℝ) * Real.exp 1 * c / (2 * α * (n : ℝ))) ^ t :=
        (Finset.sum_le_sum hterm).trans_eq (by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul])
    _ ≤ ((n : ℝ) * Real.exp 1 / (s : ℝ)) ^ s *
          ((s : ℝ) * Real.exp 1 * c / (2 * α * (n : ℝ))) ^ t := by
        gcongr; exact choose_le_mul_exp_div_pow n s

private lemma holdsWhp_inducedEdgeCount_le_of_union {c : ℝ} (hc : 0 < c)
    (B α q : ℕ → ℝ) (hq_lim : Tendsto q atTop (nhds 0))
    (hq_nn : ∀ᶠ n : ℕ in atTop, 0 ≤ q n)
    (hB_nn : ∀ᶠ n : ℕ in atTop, 0 ≤ B n) (hα_pos : ∀ᶠ n : ℕ in atTop, 0 < α n)
    (hsmall : ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, s ≤ 3 → (s.choose 2 : ℝ) ≤ α n * (s : ℝ))
    (hterm : ∀ᶠ n : ℕ in atTop, ∀ s ∈ Finset.Icc 4 ⌊B n⌋₊,
      ((n : ℝ) * Real.exp 1 / (s : ℝ)) ^ s *
        ((s : ℝ) * Real.exp 1 * c / (2 * α n * (n : ℝ))) ^ (⌊α n * (s : ℝ)⌋₊ + 1) ≤
        (q n) ^ s) :
    HoldsWhp c (fun n G ↦ ∀ S : Finset (Fin n), (S.card : ℝ) ≤ B n →
      (inducedEdgeCount G S : ℝ) ≤ α n * (S.card : ℝ)) := by
  rw [holdsWhp_iff_tendsto_compl_zero]
  have hbound : ∀ᶠ n : ℕ in atTop,
      (sparseGnp c n).real {G : SimpleGraph (Fin n) | ¬ (∀ S : Finset (Fin n),
          (S.card : ℝ) ≤ B n → (inducedEdgeCount G S : ℝ) ≤ α n * (S.card : ℝ))} ≤
        2 * (q n) ^ 4 := by
    have hq_half := (tendsto_order.mp hq_lim).2 (1 / 2 : ℝ) (by norm_num)
    filter_upwards [eventually_sparseProb_coe_eq hc, eventually_ge_atTop (1 : ℕ), hB_nn,
      hα_pos, hsmall, hterm, hq_half, hq_nn] with n hp hn1 hBn hαn hsm htm hq12 hqnn
    have hcov : {G : SimpleGraph (Fin n) | ¬ (∀ S : Finset (Fin n),
          (S.card : ℝ) ≤ B n → (inducedEdgeCount G S : ℝ) ≤ α n * (S.card : ℝ))} ⊆
        ⋃ s ∈ Finset.Icc 4 ⌊B n⌋₊,
          ⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
            {G : SimpleGraph (Fin n) | (⌊α n * (s : ℝ)⌋₊ + 1) ≤ inducedEdgeCount G S} := by
      intro G hG; rw [Set.mem_ofPred_eq, not_forall] at hG
      obtain ⟨S, hS⟩ := hG; rw [not_imp, not_le] at hS
      have hs_ge4 : 4 ≤ S.card := by
        by_contra hlt
        have hdet : inducedEdgeCount G S ≤ S.card.choose 2 := by
          classical
          rw [inducedEdgeCount_eq_card_edgeFinset]
          simpa [Fintype.card_coe] using
            (G.induce (S : Set (Fin n))).card_edgeFinset_le_card_choose_two
        have hle := (Nat.cast_le (α := ℝ).mpr hdet).trans (hsm S.card (by omega))
        linarith [hS.2]
      refine Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hs_ge4, Nat.le_floor hS.1⟩)
        (Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, rfl⟩) ?_)
      rw [Set.mem_ofPred_eq, ← Nat.cast_le (α := ℝ)]
      have hlt_fl : (⌊α n * (S.card : ℝ)⌋₊ : ℝ) < (inducedEdgeCount G S : ℝ) :=
        lt_of_le_of_lt (Nat.floor_le (mul_nonneg hαn.le (Nat.cast_nonneg _))) hS.2
      exact Nat.cast_le.mpr (Nat.succ_le_of_lt (Nat.cast_lt.mp hlt_fl))
    calc (sparseGnp c n).real {G | ¬ (∀ S : Finset (Fin n),
          (S.card : ℝ) ≤ B n → (inducedEdgeCount G S : ℝ) ≤ α n * (S.card : ℝ))}
        ≤ (sparseGnp c n).real (⋃ s ∈ Finset.Icc 4 ⌊B n⌋₊,
            ⋃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
              {G | (⌊α n * (s : ℝ)⌋₊ + 1) ≤ inducedEdgeCount G S}) :=
          measureReal_mono hcov (measure_ne_top _ _)
      _ ≤ ∑ s ∈ Finset.Icc 4 ⌊B n⌋₊, ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
            (sparseGnp c n).real {G | (⌊α n * (s : ℝ)⌋₊ + 1) ≤ inducedEdgeCount G S} :=
          (measureReal_biUnion_finset_le _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ measureReal_biUnion_finset_le _ _)
      _ ≤ ∑ s ∈ Finset.Icc 4 ⌊B n⌋₊, (q n) ^ s := Finset.sum_le_sum fun s hs ↦
            (sum_probReal_inducedEdgeCount_ge_le hc hn1 hp hαn
              (by have := (Finset.mem_Icc.mp hs).1; omega)).trans (htm s hs)
      _ ≤ 2 * (q n) ^ 4 := sum_Icc_pow_le_two_mul hqnn hq12.le 4 ⌊B n⌋₊
  have hlim : Tendsto (fun n : ℕ ↦ 2 * (q n) ^ 4) atTop (nhds 0) := by
    have hmul : Tendsto (fun n : ℕ ↦ 2 * (q n) ^ 4) atTop (nhds (2 * 0 ^ 4)) :=
      tendsto_const_nhds.mul (hq_lim.pow 4)
    simpa using hmul
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound hlim

private lemma holdsWhp_inducedEdgeCount_le_const_mul {c α : ℝ} (hc : 0 < c) (hα : 2 ≤ α)
    (B : ℕ → ℝ) (hB_nn : ∀ᶠ n : ℕ in atTop, 0 ≤ B n)
    (hB_ratio : Tendsto (fun n : ℕ ↦ B n / (n : ℝ)) atTop (nhds 0)) :
    HoldsWhp c (fun n G ↦ ∀ S : Finset (Fin n), (S.card : ℝ) ≤ B n →
      (inducedEdgeCount G S : ℝ) ≤ α * (S.card : ℝ)) := by
  let r : ℕ → ℝ := fun n ↦ (Real.exp 1 ^ 3 * c ^ 2 / (4 * α ^ 2)) * (B n / (n : ℝ))
  have hr_lim : Tendsto r atTop (nhds 0) := by
    have hmul := (tendsto_const_nhds (x := Real.exp 1 ^ 3 * c ^ 2 / (4 * α ^ 2))).mul hB_ratio
    rw [mul_zero] at hmul; exact hmul
  have hr_nn : ∀ᶠ n : ℕ in atTop, 0 ≤ r n :=
    hB_nn.mono fun n hBn ↦ by dsimp only [r]; positivity
  have hsm : ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, s ≤ 3 → (s.choose 2 : ℝ) ≤ α * (s : ℝ) :=
    Eventually.of_forall fun _ s hs ↦ by
      nlinarith [show (s.choose 2 : ℝ) ≤ 2 * (s : ℝ) by
        exact_mod_cast (by interval_cases s <;> decide : s.choose 2 ≤ 2 * s)]
  have htm : ∀ᶠ n : ℕ in atTop, ∀ s ∈ Finset.Icc 4 ⌊B n⌋₊,
      ((n : ℝ) * Real.exp 1 / (s : ℝ)) ^ s *
        ((s : ℝ) * Real.exp 1 * c / (2 * α * (n : ℝ))) ^ (⌊α * (s : ℝ)⌋₊ + 1) ≤ (r n) ^ s := by
    have hb1 : ∀ᶠ n : ℕ in atTop, (B n / (n : ℝ)) * (Real.exp 1 * c / (2 * α)) ≤ 1 := by
      have h0 := hB_ratio.mul (tendsto_const_nhds (x := Real.exp 1 * c / (2 * α)))
      rw [zero_mul] at h0
      exact ((tendsto_order.mp h0).2 1 one_pos).mono fun _ h ↦ h.le
    filter_upwards [eventually_ge_atTop (1 : ℕ), hB_nn, hb1] with n hn1 hBn hb s hs
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hspos : (0 : ℝ) < (s : ℝ) :=
      Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hs).1; omega)
    have hsr : (s : ℝ) / (n : ℝ) ≤ B n / (n : ℝ) :=
      div_le_div_of_nonneg_right
        ((Nat.cast_le.mpr (Finset.mem_Icc.mp hs).2).trans (Nat.floor_le hBn)) hn_pos.le
    have hbase : (s : ℝ) * Real.exp 1 * c / (2 * α * (n : ℝ)) ≤ 1 := by
      calc (s : ℝ) * Real.exp 1 * c / (2 * α * (n : ℝ))
          = ((s : ℝ) / (n : ℝ)) * (Real.exp 1 * c / (2 * α)) := by ring
        _ ≤ (B n / (n : ℝ)) * (Real.exp 1 * c / (2 * α)) := by gcongr
        _ ≤ 1 := hb
    have h2s : 2 * s ≤ ⌊α * (s : ℝ)⌋₊ + 1 := by
      have hlt : ((2 * s : ℕ) : ℝ) < ((⌊α * (s : ℝ)⌋₊ + 1 : ℕ) : ℝ) := by
        push_cast; exact (by nlinarith : (2 : ℝ) * (s : ℝ) ≤ α * (s : ℝ)).trans_lt
          (Nat.lt_floor_add_one _)
      exact Nat.le_of_lt (Nat.cast_lt.mp hlt)
    calc _ ≤ ((n : ℝ) * Real.exp 1 / (s : ℝ)) ^ s *
            ((s : ℝ) * Real.exp 1 * c / (2 * α * (n : ℝ))) ^ (2 * s) :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (by positivity) hbase h2s) (by positivity)
      _ = (Real.exp 1 ^ 3 * c ^ 2 / (4 * α ^ 2) * ((s : ℝ) / (n : ℝ))) ^ s := by
          rw [pow_mul, ← mul_pow]; congr 1
          field_simp [hspos.ne', hn_pos.ne', (by linarith : α ≠ 0)]; ring
      _ ≤ (r n) ^ s := pow_le_pow_left₀ (by positivity) (by dsimp only [r]; gcongr) s
  exact holdsWhp_inducedEdgeCount_le_of_union hc B (fun _ ↦ α) r hr_lim hr_nn hB_nn
    (Eventually.of_forall fun _ ↦ by linarith) hsm htm

/-! ### 3. Global Square-Edge Bound: Lemma 6 -/

private lemma sum_deg_choose_two_eq_weight_sub {n : ℕ} (G : SimpleGraph (Fin n)) :
    totalEdgeCount (graphSquare G) ≤
      2 * totalEdgeCount G + ∑ v : Fin n, (deg G v).choose 2 := by
  refine (totalEdgeCount_graphSquare_le_sum_deg_weight G).trans_eq ?_
  have hterm : ∀ d : ℕ, d * (d + 1) / 2 = d + d.choose 2 := fun d ↦ by
    have hd : 2 ∣ d * (d + 1) := (Nat.even_mul_succ_self d).two_dvd
    rcases d with _ | m
    · simp
    · have hm : 2 ∣ (m + 1) * m := by simpa [mul_comm] using (Nat.even_mul_succ_self m).two_dvd
      rw [Nat.choose_two_right, Nat.add_sub_cancel_right]
      have h1 := Nat.div_mul_cancel hd; have h2 := Nat.div_mul_cancel hm
      have h3 : (m + 1) * (m + 1 + 1) = 2 * (m + 1) + (m + 1) * m := by ring
      omega
  have hhand : ∑ v : Fin n, deg G v = 2 * totalEdgeCount G := by
    rw [← inducedEdgeCount_univ G, two_mul_inducedEdgeCount_eq_sum_degIn]
    exact Finset.sum_congr rfl fun v _ ↦ (degIn_univ G v).symm
  simp_rw [hterm, Finset.sum_add_distrib, hhand]

private lemma totalEdgeCount_eq_sum_indicator {n : ℕ} (G : SimpleGraph (Fin n)) :
    (totalEdgeCount G : ℝ) =
      ∑ p ∈ (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2),
        ({H : SimpleGraph (Fin n) | H.Adj p.1 p.2} : Set (SimpleGraph (Fin n))).indicator
          (1 : SimpleGraph (Fin n) → ℝ) G := by
  classical
  let E_idx : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 < p.2
  rw [totalEdgeCount_eq_card_edgeFinset]
  have hind : ∑ p ∈ E_idx,
      ({H : SimpleGraph (Fin n) | H.Adj p.1 p.2} : Set (SimpleGraph (Fin n))).indicator
        (1 : SimpleGraph (Fin n) → ℝ) G = ((E_idx.filter fun p ↦ G.Adj p.1 p.2).card : ℝ) := by
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hind]; congr 1; symm
  refine Finset.card_bij (fun p _ ↦ s(p.1, p.2))
    (fun p hp ↦ mem_edgeFinset.mpr (Finset.mem_filter.mp hp).2) (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
    (fun e he ↦ ?_)
  · have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2
    rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Prod.ext ha hb
    · exact absurd (h1.trans (hb ▸ h2)) (by rw [ha]; exact lt_irrefl _)
  · induction e using Sym2.ind with | _ a b =>
    rw [mem_edgeFinset, mem_edgeSet] at he
    rcases lt_or_gt_of_ne (G.ne_of_adj he) with hlt | hgt
    · exact ⟨(a, b), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, he⟩, rfl⟩
    · exact ⟨(b, a), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, he.symm⟩, Sym2.eq_swap⟩

private lemma holdsWhp_two_mul_totalEdgeCount_lt {c : ℝ} (hc : 0 < c) :
    HoldsWhp c (fun n G ↦ 2 * (totalEdgeCount G : ℝ) < (c + c ^ 2 / 4) * (n : ℝ)) := by
  rw [holdsWhp_iff_tendsto_compl_zero]
  have hbound : ∀ᶠ n : ℕ in atTop,
      (sparseGnp c n).real {G : SimpleGraph (Fin n) |
          ¬ (2 * (totalEdgeCount G : ℝ) < (c + c ^ 2 / 4) * (n : ℝ))} ≤
        32 / (c ^ 3 * (n : ℝ)) := by
    filter_upwards [eventually_sparseProb_coe_eq hc, eventually_ge_atTop (1 : ℕ)] with n hp hn1
    classical
    let E_idx : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.1 < p.2
    let A : Fin n × Fin n → Set (SimpleGraph (Fin n)) := fun p ↦ {G | G.Adj p.1 p.2}
    let X : SimpleGraph (Fin n) → ℝ :=
      fun G ↦ ∑ p ∈ E_idx, (A p).indicator (1 : SimpleGraph (Fin n) → ℝ) G
    have hA_meas : ∀ p ∈ E_idx, MeasurableSet (A p) := fun _ _ ↦ (Set.toFinite _).measurableSet
    have hX_Lp : MemLp X 2 (sparseGnp c n) := memLp_finsetSum E_idx fun p hp' ↦
      (memLp_const (μ := sparseGnp c n) (p := 2) (1 : ℝ)).indicator
        (hA_meas p hp').nullMeasurableSet
    have hE_card : 2 * E_idx.card ≤ n * n := by
      let E_rev : Finset (Fin n × Fin n) := Finset.univ.filter fun p ↦ p.2 < p.1
      have hdisj : Disjoint E_idx E_rev := Finset.disjoint_left.mpr fun p h1 h2 ↦
        lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hle : E_idx.card ≤ E_rev.card := Finset.card_le_card_of_injOn Prod.swap
        (fun p hp' ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp').2⟩)
        (fun _ _ _ _ h ↦ Prod.swap_injective h)
      have huniv : (E_idx ∪ E_rev).card ≤ (Finset.univ : Finset (Fin n × Fin n)).card :=
        Finset.card_le_univ _
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin] at huniv; omega
    have hprob1 : ∀ p ∈ E_idx, (sparseGnp c n).real (A p) = c / (n : ℝ) := fun p hp' ↦ by
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp').2
      have heq : A p = {G | ∀ e ∈ ({s(p.1, p.2)} : Finset _), e ∈ G.edgeSet} := by ext G; simp [A]
      rw [heq, sparseGnp_def, binomialRandom_real_forall_edge (sparseProb c n) {s(p.1, p.2)}
        (by simp [hlt.ne]), Finset.card_singleton, pow_one, hp]
    have hprob2 : ∀ p ∈ E_idx, ∀ q ∈ E_idx, q ≠ p →
        (sparseGnp c n).real (A p ∩ A q) =
          (sparseGnp c n).real (A p) * (sparseGnp c n).real (A q) := by
      intro p hp' q hq' hne
      have hp_lt := (Finset.mem_filter.mp hp').2; have hq_lt := (Finset.mem_filter.mp hq').2
      have hsne : s(p.1, p.2) ≠ s(q.1, q.2) := fun heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hne (Prod.ext h1.symm h2.symm)
        · exact absurd (hp_lt.trans (h2 ▸ hq_lt)) (by rw [h1]; exact lt_irrefl _)
      have hinter : A p ∩ A q =
          {G | ∀ e ∈ ({s(p.1, p.2), s(q.1, q.2)} : Finset _), e ∈ G.edgeSet} := by
        ext G; simp [A]
      rw [hinter, hprob1 p hp', hprob1 q hq', sparseGnp_def,
        binomialRandom_real_forall_edge (sparseProb c n) {s(p.1, p.2), s(q.1, q.2)}
          (by simp [hp_lt.ne, hq_lt.ne]), Finset.card_pair hsne, hp, sq]
    have hEX_eq : ∫ G, X G ∂sparseGnp c n = ∑ p ∈ E_idx, (sparseGnp c n).real (A p) := by
      dsimp only [X]; rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
      exact Finset.sum_congr rfl fun p hp' ↦ integral_indicator_one (hA_meas p hp')
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hEX : ∫ G, X G ∂sparseGnp c n ≤ c * (n : ℝ) / 2 := by
      rw [hEX_eq, Finset.sum_congr rfl hprob1, Finset.sum_const, nsmul_eq_mul]
      have hcr : (E_idx.card : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
        have hnat : (2 * E_idx.card : ℝ) ≤ (n * n : ℝ) := by exact_mod_cast hE_card
        linarith
      calc (E_idx.card : ℝ) * (c / (n : ℝ)) ≤ ((n : ℝ) ^ 2 / 2) * (c / (n : ℝ)) := by gcongr
        _ = c * (n : ℝ) / 2 := by field_simp [hn_pos.ne']
    have hvarX : Var[X; sparseGnp c n] ≤ c * (n : ℝ) / 2 := by
      refine (variance_sum_indicator_one_le (P := sparseGnp c n) E_idx hA_meas).trans
        ((add_le_add (hEX_eq ▸ hEX) ?_).trans_eq (add_zero _))
      refine Finset.sum_nonpos fun p hp' ↦ ?_
      have hle : ∀ q ∈ E_idx.filter (· ≠ p), (sparseGnp c n).real (A p ∩ A q) -
          (sparseGnp c n).real (A p) * (sparseGnp c n).real (A q) ≤ 0 := fun q hq' ↦ by
        rw [Finset.mem_filter] at hq'; rw [hprob2 p hp' q hq'.1 hq'.2, sub_self]
      convert Finset.sum_nonpos hle
    have hsub : {G : SimpleGraph (Fin n) |
          ¬ (2 * (totalEdgeCount G : ℝ) < (c + c ^ 2 / 4) * (n : ℝ))} ⊆
        {G : SimpleGraph (Fin n) | c * (n : ℝ) / 2 + c ^ 2 * (n : ℝ) / 8 ≤ X G} := fun G hG ↦ by
      rw [Set.mem_ofPred_eq, not_lt] at hG
      rw [Set.mem_ofPred_eq]; dsimp only [X]; rw [← totalEdgeCount_eq_sum_indicator G]; linarith
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((probReal_ge_le_variance_div_sq hX_Lp (by positivity) hEX).trans ?_)
    calc Var[X; sparseGnp c n] / (c ^ 2 * (n : ℝ) / 8) ^ 2
        ≤ (c * (n : ℝ) / 2) / (c ^ 2 * (n : ℝ) / 8) ^ 2 := by gcongr
      _ = 32 / (c ^ 3 * (n : ℝ)) := by field_simp [hc.ne', hn_pos.ne']; ring
  have hlim : Tendsto (fun n : ℕ ↦ 32 / (c ^ 3 * (n : ℝ))) atTop (nhds 0) :=
    ((tendsto_const_nhds (x := (32 : ℝ) / c ^ 3)).div_atTop tendsto_natCast_atTop_atTop).congr
      fun _ ↦ by ring
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound hlim

private lemma sum_deg_choose_two_eq_indicator {n : ℕ} (G : SimpleGraph (Fin n)) :
    (∑ v : Fin n, ((deg G v).choose 2 : ℝ)) =
      ∑ t ∈ ((Finset.univ : Finset (Fin n)).biUnion fun v ↦
          ((Finset.univ.erase v).powersetCard 2).image fun P ↦ (v, P)),
        ({H : SimpleGraph (Fin n) | ∀ u ∈ t.2, H.Adj t.1 u} :
          Set (SimpleGraph (Fin n))).indicator (1 : SimpleGraph (Fin n) → ℝ) G := by
  classical
  let W_idx : Finset (Fin n × Finset (Fin n)) :=
    (Finset.univ : Finset (Fin n)).biUnion fun v ↦
      ((Finset.univ.erase v).powersetCard 2).image fun P ↦ (v, P)
  have hind : ∑ t ∈ W_idx,
      ({H : SimpleGraph (Fin n) | ∀ u ∈ t.2, H.Adj t.1 u} :
        Set (SimpleGraph (Fin n))).indicator (1 : SimpleGraph (Fin n) → ℝ) G =
      ((W_idx.filter fun t ↦ ∀ u ∈ t.2, G.Adj t.1 u).card : ℝ) := by
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, ← Finset.sum_filter,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hind, ← Nat.cast_sum]; congr 1; symm
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
    (t := (Finset.univ : Finset (Fin n))) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [deg_eq_degree, ← G.card_neighborFinset_eq_degree v,
    ← Finset.card_powersetCard (s := G.neighborFinset v) 2]
  symm
  refine Finset.card_bij (fun P _ ↦ (v, P)) (fun P hP ↦ ?_)
    (fun _ _ _ _ h ↦ (Prod.ext_iff.mp h).2) (fun t ht ↦ ?_)
  · obtain ⟨hPsub, hPcard⟩ := Finset.mem_powersetCard.mp hP
    have hPv : P ⊆ Finset.univ.erase v := fun u hu ↦
      Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset v u).mp (hPsub hu))).symm,
        Finset.mem_univ _⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr
      ⟨v, Finset.mem_univ _, Finset.mem_image.mpr
        ⟨P, Finset.mem_powersetCard.mpr ⟨hPv, hPcard⟩, rfl⟩⟩,
      fun u hu ↦ (G.mem_neighborFinset v u).mp (hPsub hu)⟩, rfl⟩
  · obtain ⟨ht1, htv⟩ := Finset.mem_filter.mp ht
    obtain ⟨htW, hadj⟩ := Finset.mem_filter.mp ht1
    obtain ⟨w, _, hwP⟩ := Finset.mem_biUnion.mp htW
    obtain ⟨P, hP, hPt⟩ := Finset.mem_image.mp hwP
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hPt
    exact ⟨t.2, Finset.mem_powersetCard.mpr
      ⟨fun u hu ↦ (G.mem_neighborFinset v u).mpr (htv ▸ hadj u hu),
        (Finset.mem_powersetCard.mp hP).2⟩, Prod.ext htv.symm rfl⟩

private lemma wedgeEdges_injOn {n : ℕ} :
    Set.InjOn (fun t : Fin n × Finset (Fin n) ↦ t.2.image fun u ↦ s(t.1, u))
      {t : Fin n × Finset (Fin n) | t.2.card = 2 ∧ t.1 ∉ t.2} := by
  rintro ⟨v₁, P₁⟩ ⟨hP₁, hv₁⟩ ⟨v₂, P₂⟩ ⟨hP₂, hv₂⟩ heq
  dsimp only at heq hP₁ hP₂ hv₁ hv₂
  have hv_eq : v₁ = v₂ := by
    by_contra hne
    have hsub : P₁ ⊆ {v₂} := fun u hu ↦ by
      have hm : s(v₁, u) ∈ P₂.image (fun w ↦ s(v₂, w)) := by
        rw [← heq]; exact Finset.mem_image_of_mem _ hu
      obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hm
      have hvw : v₁ = w := (Sym2.mem_iff.mp (hw ▸ Sym2.mem_mk_left v₁ u)).resolve_left hne
      have huv : u = v₂ ∨ u = v₁ := Sym2.mem_iff.mp (hw ▸ Sym2.mem_mk_right v₁ u) |>.imp
        (fun h ↦ h) (fun h ↦ h.trans hvw.symm)
      exact Finset.mem_singleton.mpr (huv.resolve_right fun h ↦ hv₁ (h ▸ hu))
    have hle := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton v₂)
    omega
  subst hv_eq
  have hsub : ∀ {A B : Finset (Fin n)}, v₁ ∉ A →
      A.image (fun u ↦ s(v₁, u)) = B.image (fun u ↦ s(v₁, u)) → A ⊆ B := by
    intro A B hvA hAB u hu
    have hm : s(v₁, u) ∈ B.image (fun w ↦ s(v₁, w)) := by
      rw [← hAB]; exact Finset.mem_image_of_mem _ hu
    obtain ⟨w, hw, hew⟩ := Finset.mem_image.mp hm
    have huw : u = v₁ ∨ u = w := Sym2.mem_iff.mp (hew ▸ Sym2.mem_mk_right v₁ u)
    exact (huw.resolve_left fun h ↦ hvA (h ▸ hu)) ▸ hw
  exact Prod.ext rfl (Finset.Subset.antisymm (hsub hv₁ heq) (hsub hv₂ heq.symm))

private lemma holdsWhp_sum_deg_choose_two_lt {c : ℝ} (hc : 0 < c) :
    HoldsWhp c (fun n G ↦
      (∑ v : Fin n, ((deg G v).choose 2 : ℝ)) < (3 / 4) * c ^ 2 * (n : ℝ)) := by
  rw [holdsWhp_iff_tendsto_compl_zero]
  have hbound : ∀ᶠ n : ℕ in atTop,
      (sparseGnp c n).real {G : SimpleGraph (Fin n) |
          ¬ ((∑ v : Fin n, ((deg G v).choose 2 : ℝ)) < (3 / 4) * c ^ 2 * (n : ℝ))} ≤
        (c ^ 2 / 2 + 9 / 2 * c ^ 3) / (c ^ 4 / 16 * (n : ℝ)) := by
    filter_upwards [eventually_sparseProb_coe_eq hc, eventually_ge_atTop (1 : ℕ)] with n hp hn1
    classical
    let W_idx : Finset (Fin n × Finset (Fin n)) :=
      (Finset.univ : Finset (Fin n)).biUnion fun v ↦
        ((Finset.univ.erase v).powersetCard 2).image fun P ↦ (v, P)
    let edgesOf : Fin n × Finset (Fin n) → Finset (Sym2 (Fin n)) :=
      fun t ↦ t.2.image fun u ↦ s(t.1, u)
    let B : Fin n × Finset (Fin n) → Set (SimpleGraph (Fin n)) :=
      fun t ↦ {G | ∀ u ∈ t.2, G.Adj t.1 u}
    let P2 : SimpleGraph (Fin n) → ℝ :=
      fun G ↦ ∑ t ∈ W_idx, (B t).indicator (1 : SimpleGraph (Fin n) → ℝ) G
    have hB_meas : ∀ t ∈ W_idx, MeasurableSet (B t) := fun _ _ ↦ (Set.toFinite _).measurableSet
    have hP2_Lp : MemLp P2 2 (sparseGnp c n) := memLp_finsetSum W_idx fun t ht ↦
      (memLp_const (μ := sparseGnp c n) (p := 2) (1 : ℝ)).indicator
        (hB_meas t ht).nullMeasurableSet
    have hW_prop : ∀ t ∈ W_idx, t.2.card = 2 ∧ t.1 ∉ t.2 := fun t ht ↦ by
      obtain ⟨w, _, hw⟩ := Finset.mem_biUnion.mp ht
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hw
      exact ⟨(Finset.mem_powersetCard.mp hP).2,
        fun h ↦ (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hP).1 h)).1 rfl⟩
    have hW_card : 2 * W_idx.card ≤ n ^ 3 := by
      have hc1 : W_idx.card ≤ n * (n - 1).choose 2 := by
        refine Finset.card_biUnion_le.trans ?_
        calc ∑ v : Fin n, (((Finset.univ.erase v).powersetCard 2).image fun P ↦ (v, P)).card
            ≤ ∑ v : Fin n, ((Finset.univ.erase v).powersetCard 2).card :=
              Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
          _ = n * (n - 1).choose 2 := by
              simp [Finset.card_powersetCard, Finset.card_erase_of_mem, Finset.sum_const]
      have hc2 : 2 * (n - 1).choose 2 ≤ n ^ 2 := by
        rw [Nat.choose_two_right, sq]
        have h1 : (n - 1) * (n - 1 - 1) ≤ n * n :=
          Nat.mul_le_mul (Nat.sub_le n 1) ((Nat.sub_le (n - 1) 1).trans (Nat.sub_le n 1))
        omega
      calc 2 * W_idx.card ≤ 2 * (n * (n - 1).choose 2) := Nat.mul_le_mul_left 2 hc1
        _ = n * (2 * (n - 1).choose 2) := by ring
        _ ≤ n * n ^ 2 := Nat.mul_le_mul_left n hc2
        _ = n ^ 3 := by ring
    have hB_diag : ∀ t ∈ W_idx, ∀ e ∈ edgesOf t, ¬e.IsDiag := fun t ht e he hdg ↦ by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
      exact (hW_prop t ht).2 ((Sym2.mk_isDiag_iff.mp hdg) ▸ hu)
    have hB_card : ∀ t ∈ W_idx, (edgesOf t).card = 2 := fun t ht ↦ by
      rw [Finset.card_image_of_injOn (fun u₁ hu₁ u₂ _ heq ↦
        (Sym2.mem_iff.mp (by rw [← heq]; exact Sym2.mem_mk_right t.1 u₁)).resolve_left
          fun h : u₁ = t.1 ↦ (hW_prop t ht).2 (h ▸ hu₁)), (hW_prop t ht).1]
    have hB_eq : ∀ t, B t = {G : SimpleGraph (Fin n) | ∀ e ∈ edgesOf t, e ∈ G.edgeSet} :=
      fun t ↦ by ext G; simp [B, edgesOf]
    have hprob1 : ∀ t ∈ W_idx, (sparseGnp c n).real (B t) = (c / (n : ℝ)) ^ 2 := fun t ht ↦ by
      rw [hB_eq t, sparseGnp_def, binomialRandom_real_forall_edge (sparseProb c n) (edgesOf t)
        (hB_diag t ht), hB_card t ht, hp]
    have hEP2_eq : ∫ G, P2 G ∂sparseGnp c n = ∑ t ∈ W_idx, (sparseGnp c n).real (B t) := by
      dsimp only [P2]; rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
      exact Finset.sum_congr rfl fun t ht ↦ integral_indicator_one (hB_meas t ht)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hWr : (W_idx.card : ℝ) ≤ (n : ℝ) ^ 3 / 2 := by
      have hnat : (2 * W_idx.card : ℝ) ≤ ((n ^ 3 : ℕ) : ℝ) := by exact_mod_cast hW_card
      push_cast at hnat; linarith
    have hEP2 : ∫ G, P2 G ∂sparseGnp c n ≤ c ^ 2 * (n : ℝ) / 2 := by
      rw [hEP2_eq, Finset.sum_congr rfl hprob1, Finset.sum_const, nsmul_eq_mul]
      calc (W_idx.card : ℝ) * (c / (n : ℝ)) ^ 2
          ≤ ((n : ℝ) ^ 3 / 2) * (c / (n : ℝ)) ^ 2 := by gcongr
        _ = c ^ 2 * (n : ℝ) / 2 := by field_simp [hn_pos.ne']
    let nearWedges (t₁ : Fin n × Finset (Fin n)) : Finset (Fin n × Finset (Fin n)) :=
      (insert t₁.1 t₁.2).biUnion fun a ↦ (insert t₁.1 t₁.2).biUnion fun b ↦
        Finset.univ.image fun z ↦ (a, {b, z})
    have hnear_card : ∀ t₁ ∈ W_idx, (nearWedges t₁).card ≤ 9 * n := fun t₁ ht₁ ↦ by
      have h3 : (insert t₁.1 t₁.2).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (by rw [(hW_prop t₁ ht₁).1])
      refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun a _ ↦
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun b _ ↦
          Finset.card_image_le.trans_eq (Finset.card_fin n))).trans ?_)
      simp only [Finset.sum_const, smul_eq_mul]
      exact (Nat.mul_le_mul h3 (Nat.mul_le_mul_right n h3)).trans_eq (by ring)
    have hnear_mem : ∀ t₁ t₂, t₂ ∈ W_idx → ¬ Disjoint (edgesOf t₁) (edgesOf t₂) →
        t₂ ∈ nearWedges t₁ := fun t₁ t₂ ht₂ hnd ↦ by
      obtain ⟨e, he1, he2⟩ := Finset.not_disjoint_iff.mp hnd
      obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp he1
      obtain ⟨b, hb, hbe⟩ := Finset.mem_image.mp he2
      have hV₁ : ∀ {x : Fin n}, x ∈ s(t₁.1, u₁) → x ∈ insert t₁.1 t₁.2 := fun hx ↦ by
        rcases Sym2.mem_iff.mp hx with rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem hu₁
      have h1_card : (t₂.2.erase b).card = 1 := by
        rw [Finset.card_erase_of_mem hb, (hW_prop t₂ ht₂).1]
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1_card
      have ht₂_eq : t₂.2 = {b, z} := by
        ext x; constructor
        · intro hx; by_cases hxb : x = b
          · exact Finset.mem_insert.mpr (Or.inl hxb)
          · exact Finset.mem_insert.mpr (Or.inr (hz ▸ Finset.mem_erase.mpr ⟨hxb, hx⟩))
        · intro hx; rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hb
          · rw [Finset.mem_singleton.mp hx']
            exact (Finset.mem_erase.mp (hz ▸ Finset.mem_singleton_self z)).2
      exact Finset.mem_biUnion.mpr ⟨t₂.1, hV₁ (hbe ▸ Sym2.mem_mk_left _ _),
        Finset.mem_biUnion.mpr ⟨b, hV₁ (hbe ▸ Sym2.mem_mk_right _ _),
          Finset.mem_image.mpr ⟨z, Finset.mem_univ _, Prod.ext rfl ht₂_eq.symm⟩⟩⟩
    have hcov_term : ∀ t₁ ∈ W_idx, ∀ t₂ ∈ W_idx, t₂ ≠ t₁ →
        (sparseGnp c n).real (B t₁ ∩ B t₂) -
          (sparseGnp c n).real (B t₁) * (sparseGnp c n).real (B t₂) ≤
          if t₂ ∈ nearWedges t₁ then (c / (n : ℝ)) ^ 3 else 0 := by
      intro t₁ ht₁ t₂ ht₂ hne
      have hinter : B t₁ ∩ B t₂ =
          {G : SimpleGraph (Fin n) | ∀ e ∈ edgesOf t₁ ∪ edgesOf t₂, e ∈ G.edgeSet} := by
        ext G; simp [B, edgesOf, or_imp, forall_and]
      rw [hinter, sparseGnp_def, binomialRandom_real_forall_edge (sparseProb c n)
          (edgesOf t₁ ∪ edgesOf t₂) (fun e he ↦ (Finset.mem_union.mp he).elim
            (hB_diag t₁ ht₁ e) (hB_diag t₂ ht₂ e)),
        ← sparseGnp_def, hprob1 t₁ ht₁, hprob1 t₂ ht₂]
      by_cases hdisj : Disjoint (edgesOf t₁) (edgesOf t₂)
      · rw [Finset.card_union_of_disjoint hdisj, hB_card t₁ ht₁, hB_card t₂ ht₂, hp]
        rw [show (c / (n : ℝ)) ^ (2 + 2) - (c / (n : ℝ)) ^ 2 * (c / (n : ℝ)) ^ 2 = 0 by ring]
        split_ifs <;> positivity
      · have hm : t₂ ∈ nearWedges t₁ := hnear_mem t₁ t₂ ht₂ hdisj
        split_ifs
        have h3 : 3 ≤ (edgesOf t₁ ∪ edgesOf t₂).card := by
          by_contra hlt; have hle2 : (edgesOf t₁ ∪ edgesOf t₂).card ≤ 2 := by omega
          exact hne (wedgeEdges_injOn (hW_prop t₂ ht₂) (hW_prop t₁ ht₁)
            ((Finset.eq_of_subset_of_card_le Finset.subset_union_right
              (by rw [hB_card t₂ ht₂]; exact hle2)).trans
              (Finset.eq_of_subset_of_card_le Finset.subset_union_left
                (by rw [hB_card t₁ ht₁]; exact hle2)).symm))
        have hpow := pow_le_pow_of_le_one (sparseProb c n).2.1 (sparseProb c n).2.2 h3
        rw [hp] at hpow ⊢
        linarith [show 0 ≤ (c / (n : ℝ)) ^ 2 * (c / (n : ℝ)) ^ 2 by positivity]
    have hvarP2 : Var[P2; sparseGnp c n] ≤ c ^ 2 * (n : ℝ) / 2 + 9 / 2 * c ^ 3 * (n : ℝ) := by
      have hvar_le : Var[P2; sparseGnp c n] ≤ (∑ t ∈ W_idx, (sparseGnp c n).real (B t)) +
          ∑ t₁ ∈ W_idx, ∑ t₂ ∈ W_idx with t₂ ≠ t₁, ((sparseGnp c n).real (B t₁ ∩ B t₂) -
            (sparseGnp c n).real (B t₁) * (sparseGnp c n).real (B t₂)) := by
        convert variance_sum_indicator_one_le (P := sparseGnp c n) W_idx hB_meas
      refine hvar_le.trans (add_le_add (hEP2_eq ▸ hEP2) ((Finset.sum_le_sum
        (g := fun _ ↦ (9 * (n : ℝ)) * (c / (n : ℝ)) ^ 3) fun t₁ ht₁ ↦ ?_).trans ?_))
      · calc ∑ t₂ ∈ W_idx with t₂ ≠ t₁, ((sparseGnp c n).real (B t₁ ∩ B t₂) -
                (sparseGnp c n).real (B t₁) * (sparseGnp c n).real (B t₂))
            ≤ ∑ t₂ ∈ W_idx with t₂ ≠ t₁,
                (if t₂ ∈ nearWedges t₁ then (c / (n : ℝ)) ^ 3 else 0) :=
              Finset.sum_le_sum fun t₂ ht₂ ↦
                hcov_term t₁ ht₁ t₂ (Finset.mem_filter.mp ht₂).1 (Finset.mem_filter.mp ht₂).2
          _ = ∑ _t₂ ∈ (W_idx.filter (· ≠ t₁)).filter (· ∈ nearWedges t₁),
                (c / (n : ℝ)) ^ 3 := by rw [← Finset.sum_filter]
          _ ≤ ∑ _t₂ ∈ nearWedges t₁, (c / (n : ℝ)) ^ 3 := Finset.sum_le_sum_of_subset_of_nonneg
              (fun _ hx ↦ (Finset.mem_filter.mp hx).2) (fun _ _ _ ↦ by positivity)
          _ ≤ (9 * (n : ℝ)) * (c / (n : ℝ)) ^ 3 := by
              rw [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right
                (by exact_mod_cast hnear_card t₁ ht₁) (by positivity)
      · rw [Finset.sum_const, nsmul_eq_mul]
        calc (W_idx.card : ℝ) * (9 * (n : ℝ) * (c / (n : ℝ)) ^ 3)
            ≤ ((n : ℝ) ^ 3 / 2) * (9 * (n : ℝ) * (c / (n : ℝ)) ^ 3) := by gcongr
          _ = 9 / 2 * c ^ 3 * (n : ℝ) := by field_simp [hn_pos.ne']
    have hsub : {G : SimpleGraph (Fin n) | ¬ ((∑ v : Fin n, ((deg G v).choose 2 : ℝ)) <
          (3 / 4) * c ^ 2 * (n : ℝ))} ⊆
        {G | c ^ 2 * (n : ℝ) / 2 + c ^ 2 * (n : ℝ) / 4 ≤ P2 G} := fun G hG ↦ by
        rw [Set.mem_ofPred_eq, not_lt] at hG; rw [Set.mem_ofPred_eq]
        dsimp only [P2]; rw [← sum_deg_choose_two_eq_indicator G]; linarith
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans
      ((probReal_ge_le_variance_div_sq hP2_Lp (by positivity) hEP2).trans ?_)
    calc Var[P2; sparseGnp c n] / (c ^ 2 * (n : ℝ) / 4) ^ 2
        ≤ (c ^ 2 * (n : ℝ) / 2 + 9 / 2 * c ^ 3 * (n : ℝ)) / (c ^ 2 * (n : ℝ) / 4) ^ 2 := by gcongr
      _ = (c ^ 2 / 2 + 9 / 2 * c ^ 3) / (c ^ 4 / 16 * (n : ℝ)) := by
          field_simp [hc.ne', hn_pos.ne']; ring
  have hlim : Tendsto (fun n : ℕ ↦ (c ^ 2 / 2 + 9 / 2 * c ^ 3) / (c ^ 4 / 16 * (n : ℝ)))
      atTop (nhds 0) :=
    ((tendsto_const_nhds (x := (c ^ 2 / 2 + 9 / 2 * c ^ 3) / (c ^ 4 / 16))).div_atTop
      tendsto_natCast_atTop_atTop).congr fun _ ↦ by ring
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) hbound hlim

/-- **Lemma 6**: w.h.p. the square graph $G^2$ of $G_{n, c/n}$ has strictly fewer
than $c(c + 1)n$ edges. -/
theorem holdsWhp_totalEdgeCount_graphSquare_lt {c : ℝ} (hc : 0 < c) :
    HoldsWhp c (fun n G ↦ (totalEdgeCount (graphSquare G) : ℝ) < c * (c + 1) * (n : ℝ)) := by
  refine ((holdsWhp_two_mul_totalEdgeCount_lt hc).and (holdsWhp_sum_deg_choose_two_lt hc)).mono
    fun n G ⟨h1, h2⟩ ↦ ?_
  linarith [show (totalEdgeCount (graphSquare G) : ℝ) ≤
    2 * (totalEdgeCount G : ℝ) + ∑ v : Fin n, ((deg G v).choose 2 : ℝ) by
    exact_mod_cast sum_deg_choose_two_eq_weight_sub G]

/-! ### 4. Large-Set Extremal Square-Edge Bound (Equation (2)) -/

/-- Direct Lemma 6 corollary: w.h.p. $\nu_s(G) \le 10 k_0 c^2 (c + 1) s$ for all $s \ge s_0$. -/
theorem holdsWhp_maxSquareEdgesOfCard_le_of_lem3 {c : ℝ} (hc : 0 < c) :
    HoldsWhp c (fun n G ↦ ∀ s : ℕ, sZeroThreshold c n ≤ (s : ℝ) →
      (maxSquareEdgesOfCard G s : ℝ) ≤ 10 * kZeroParam n * c ^ 2 * (c + 1) * (s : ℝ)) := by
  refine (holdsWhp_totalEdgeCount_graphSquare_lt hc).mono_eventually ?_
  filter_upwards [eventually_epsParam_pos] with n heps G htot s hs
  have hk0 : 0 < kZeroParam n := by rw [kZeroParam_def]; positivity
  have hn_le : (n : ℝ) ≤ 10 * c * kZeroParam n * (s : ℝ) := by
    rw [sZeroThreshold_def] at hs
    exact ((div_le_iff₀ (by positivity : 0 < 10 * c * kZeroParam n)).mp hs).trans_eq (by ring)
  calc (maxSquareEdgesOfCard G s : ℝ) ≤ (totalEdgeCount (graphSquare G) : ℝ) := by
        exact_mod_cast maxSquareEdgesOfCard_le_iff.mpr fun S _ ↦
          inducedEdgeCount_le_totalEdgeCount (graphSquare G) S
    _ ≤ c * (c + 1) * (n : ℝ) := htot.le
    _ ≤ c * (c + 1) * (10 * c * kZeroParam n * (s : ℝ)) := by gcongr
    _ = 10 * kZeroParam n * c ^ 2 * (c + 1) * (s : ℝ) := by ring

private lemma tendsto_kZeroParam_atTop : Tendsto kZeroParam atTop atTop := by
  have hinv : Tendsto (fun n : ℕ ↦ (thetaParam n)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_thetaParam_zero eventually_thetaParam_pos)
  refine (hinv.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).congr' ?_
  filter_upwards [eventually_thetaParam_pos] with n hth
  rw [kZeroParam_def, epsParam_sq hth.le, div_eq_mul_inv]

private lemma inducedEdgeCount_graphSquare_le_add_sum_choose_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset V) :
    inducedEdgeCount (graphSquare G) S ≤
      inducedEdgeCount G S + ∑ v : V, (degIn G S v).choose 2 := by
  classical
  have hmap_inj : Function.Injective (Sym2.map (Subtype.val : S → V)) :=
    Sym2.map.injective Subtype.val_injective
  let E2 := ((graphSquare G).induce (S : Set V)).edgeFinset.image (Sym2.map Subtype.val)
  let E1 := (G.induce (S : Set V)).edgeFinset.image (Sym2.map Subtype.val)
  let pairsOf : V → Finset (Sym2 V) := fun v ↦
    ((S.filter fun u ↦ G.Adj v u).offDiag).image fun p ↦ s(p.1, p.2)
  have hcov : E2 ⊆ E1 ∪ Finset.univ.biUnion pairsOf := fun e he ↦ by
    obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he
    induction e₀ using Sym2.ind with | _ a b =>
    rw [mem_edgeFinset, mem_edgeSet] at he₀; change (graphSquare G).Adj a.1 b.1 at he₀
    obtain ⟨hne, hadj | ⟨v, hva, hvb⟩⟩ := graphSquare_adj.mp he₀
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s(a, b), mem_edgeFinset.mpr hadj, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v,
        Finset.mem_image.mpr ⟨(a.1, b.1), Finset.mem_offDiag.mpr
          ⟨Finset.mem_filter.mpr ⟨a.2, hva.symm⟩, Finset.mem_filter.mpr ⟨b.2, hvb⟩, hne⟩, rfl⟩⟩)
  have hpairs : ∀ v : V, (pairsOf v).card ≤ (degIn G S v).choose 2 := fun v ↦ by
    have hdeg : degIn G S v = (S.filter fun u ↦ G.Adj v u).card := by
      rw [degIn_eq_ncard_inter, ← Set.ncard_coe_finset]; congr 1; ext u; simp [and_comm]
    rw [hdeg]; exact card_unorderedPairs_le_choose_two _
  rw [inducedEdgeCount_eq_card_edgeFinset, ← Finset.card_image_of_injective _ hmap_inj,
    inducedEdgeCount_eq_card_edgeFinset, ← Finset.card_image_of_injective _ hmap_inj]
  exact (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun v _ ↦ hpairs v)) _))

/-- **Equation (2)**: w.h.p. for all $s \ge s_0 = n / (10 c k_0)$,
$\nu_s(G) \le 10 k_0 c^3 s$. -/
theorem holdsWhp_maxSquareEdgesOfCard_le {c : ℝ} (hc : 0 < c) :
    HoldsWhp c (fun n G ↦ ∀ s : ℕ, sZeroThreshold c n ≤ (s : ℝ) →
      (maxSquareEdgesOfCard G s : ℝ) ≤ 10 * kZeroParam n * c ^ 3 * (s : ℝ)) := by
  let M : ℕ → ℝ := fun n ↦ ((c + 1) / (10 * c ^ 2 * kZeroParam n)) * (n : ℝ)
  have hM_nn : ∀ᶠ n : ℕ in atTop, 0 ≤ M n := Eventually.of_forall fun n ↦ by
    dsimp only [M]; rw [kZeroParam_def]; positivity
  have hk_inv : Tendsto (fun n : ℕ ↦ (kZeroParam n)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_kZeroParam_atTop
  have hM_rat : Tendsto (fun n : ℕ ↦ M n / (n : ℝ)) atTop (nhds 0) := by
    have h0 := hk_inv.const_mul ((c + 1) / (10 * c ^ 2))
    rw [mul_zero] at h0
    refine h0.congr' ?_; filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
    have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    dsimp only [M]; field_simp [hnpos.ne']
  have hedg_whp : HoldsWhp c (fun n G ↦ ∀ S : Finset (Fin n),
      (S.card : ℝ) ≤ M n → (inducedEdgeCount G S : ℝ) ≤ 2 * (S.card : ℝ)) :=
    holdsWhp_inducedEdgeCount_le_const_mul hc le_rfl M hM_nn hM_rat
  have hall := ((holdsWhp_totalEdgeCount_graphSquare_lt hc).and
    (holdsWhp_sum_deg_choose_two_lt hc)).and hedg_whp
  refine hall.mono_eventually ?_
  have hk_big : ∀ᶠ n : ℕ in atTop, 2 * ((c + 1) / (10 * c ^ 2 * kZeroParam n)) ≤ c ^ 2 / 4 := by
    have h0 := hk_inv.const_mul (2 * ((c + 1) / (10 * c ^ 2)))
    rw [mul_zero] at h0
    filter_upwards [(tendsto_order.mp h0).2 (c ^ 2 / 4) (by positivity),
      eventually_epsParam_pos] with n hn _
    have hk0 : 0 < kZeroParam n := by rw [kZeroParam_def]; positivity
    refine le_trans ?_ hn.le; rw [div_eq_mul_inv, mul_inv]; ring_nf; exact le_rfl
  filter_upwards [eventually_epsParam_pos, hk_big] with n _ hkb G ⟨⟨htot, hsum⟩, hedg⟩ s hs
  have hk0 : 0 < kZeroParam n := by rw [kZeroParam_def]; positivity
  by_cases hM : M n ≤ (s : ℝ)
  · have hn_le : c * (c + 1) * (n : ℝ) ≤ 10 * kZeroParam n * c ^ 3 * (s : ℝ) :=
      calc c * (c + 1) * (n : ℝ) = 10 * kZeroParam n * c ^ 3 * M n := by
            dsimp only [M]; field_simp [hc.ne', hk0.ne']
        _ ≤ 10 * kZeroParam n * c ^ 3 * (s : ℝ) := by gcongr
    have hmax_le : (maxSquareEdgesOfCard G s : ℝ) ≤ (totalEdgeCount (graphSquare G) : ℝ) := by
      exact_mod_cast maxSquareEdgesOfCard_le_iff.mpr fun S _ ↦
        inducedEdgeCount_le_totalEdgeCount (graphSquare G) S
    exact hmax_le.trans (htot.le.trans hn_le)
  · have hMlt : (s : ℝ) < M n := lt_of_not_ge hM
    rw [maxSquareEdgesOfCard_def]
    have hsup : (Finset.powersetCard s Finset.univ).sup (inducedEdgeCount (graphSquare G)) ≤
        Nat.floor (10 * kZeroParam n * c ^ 3 * (s : ℝ)) := by
      refine Finset.sup_le fun S hS ↦ Nat.le_floor ?_
      have hSM : (S.card : ℝ) ≤ M n := (Finset.mem_powersetCard.mp hS).2 ▸ hMlt.le
      have hsq : (inducedEdgeCount (graphSquare G) S : ℝ) ≤
          (inducedEdgeCount G S : ℝ) + ∑ v : Fin n, ((deg G v).choose 2 : ℝ) := by
        have h1 : (inducedEdgeCount (graphSquare G) S : ℝ) ≤
            (inducedEdgeCount G S : ℝ) + ∑ v : Fin n, ((degIn G S v).choose 2 : ℝ) := by
          exact_mod_cast inducedEdgeCount_graphSquare_le_add_sum_choose_two G S
        exact h1.trans (add_le_add le_rfl (Finset.sum_le_sum fun v _ ↦
          Nat.cast_le.mpr (Nat.choose_le_choose 2 (degIn_le_deg G S v))))
      have hedg_r : (inducedEdgeCount G S : ℝ) ≤ c ^ 2 / 4 * (n : ℝ) :=
        calc (inducedEdgeCount G S : ℝ) ≤ 2 * (S.card : ℝ) := hedg S hSM
          _ ≤ 2 * M n := by gcongr
          _ = (2 * ((c + 1) / (10 * c ^ 2 * kZeroParam n))) * (n : ℝ) := by dsimp only [M]; ring
          _ ≤ (c ^ 2 / 4) * (n : ℝ) := by gcongr
      have hn_le : (n : ℝ) ≤ 10 * c * kZeroParam n * (s : ℝ) := by
        rw [sZeroThreshold_def] at hs
        exact ((div_le_iff₀ (by positivity : 0 < 10 * c * kZeroParam n)).mp hs).trans_eq (by ring)
      calc (inducedEdgeCount (graphSquare G) S : ℝ)
          ≤ c ^ 2 / 4 * (n : ℝ) + 3 / 4 * c ^ 2 * (n : ℝ) := by linarith
        _ = c ^ 2 * (n : ℝ) := by ring
        _ ≤ c ^ 2 * (10 * c * kZeroParam n * (s : ℝ)) := by gcongr
        _ = 10 * kZeroParam n * c ^ 3 * (s : ℝ) := by ring
    exact (Nat.cast_le.mpr hsup).trans (Nat.floor_le (by positivity))

/-! ### 5. Small-Set Edge-Density Bounds (Equation (3) and Lemma 8 Regimes) -/

private lemma tendsto_log_div_log_log_sq_atTop :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ^ 2) atTop atTop := by
  have h2 : Tendsto (fun x : ℝ ↦ Real.log x ^ 2 / x) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have hinv : Tendsto (fun x : ℝ ↦ x / Real.log x ^ 2) atTop atTop := by
    refine Tendsto.congr' (f₁ := fun x : ℝ ↦ (Real.log x ^ 2 / x)⁻¹)
      (by filter_upwards [eventually_gt_atTop (1 : ℝ)] with x _; rw [inv_div]) ?_
    refine tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h2 ?_)
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_pos (sq_pos_of_pos (Real.log_pos hx)) (zero_lt_one.trans hx)
  exact hinv.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private lemma eventually_eps_mul_fkLower_bounds :
    ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (Real.log (n : ℝ)) ∧
      4 / Real.log (Real.log (n : ℝ)) ≤ (epsParam n) ^ 2 ∧
      Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ^ 2 ≤
        epsParam n * friezeKaronskiLower n := by
  have hrat : ∀ᶠ n : ℕ in atTop,
      3 * Real.log (Real.log (Real.log (n : ℝ))) / Real.log (Real.log (n : ℝ)) ≤ 1 / 2 := by
    filter_upwards [(tendsto_order.mp tendsto_thetaParam_zero).2 (2 / 3 : ℝ) (by norm_num)] with
      n hn
    rw [thetaParam_def] at hn
    linarith [show 3 * Real.log (Real.log (Real.log (n : ℝ))) / Real.log (Real.log (n : ℝ)) =
      (3 / 4) * (4 * Real.log (Real.log (Real.log (n : ℝ))) / Real.log (Real.log (n : ℝ))) by
      ring]
  filter_upwards [eventually_ge_atTop (2 : ℕ), tendsto_log_log_atTop.eventually_ge_atTop 1,
    tendsto_log_log_log_atTop.eventually_ge_atTop 1, hrat, eventually_thetaParam_pos] with
    n hn2 hll1 hlll1 hr hth
  set L := Real.log (n : ℝ); set ℓ := Real.log L; set ℓ₃ := Real.log ℓ
  have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast hn2)
  have heps2 : 4 / ℓ ≤ (epsParam n) ^ 2 := by
    rw [epsParam_sq hth.le, thetaParam_def]
    calc 4 / ℓ = 4 * 1 / ℓ := by ring
      _ ≤ 4 * ℓ₃ / ℓ := by gcongr
  have heps_nn : 0 ≤ epsParam n := epsParam_def n ▸ Real.sqrt_nonneg _
  have heps_lb : 2 / ℓ ≤ epsParam n := by
    have h1 : (2 / ℓ) ^ 2 ≤ (epsParam n) ^ 2 := by
      calc (2 / ℓ) ^ 2 = 4 / ℓ ^ 2 := by ring
        _ ≤ 4 / ℓ := div_le_div_of_nonneg_left (by norm_num) (by linarith) (by nlinarith)
        _ ≤ (epsParam n) ^ 2 := heps2
    exact le_of_sq_le_sq h1 heps_nn
  have hF_lb : L / (2 * ℓ) ≤ friezeKaronskiLower n := by
    rw [friezeKaronskiLower_def]
    calc L / (2 * ℓ) = (L / ℓ) * (1 / 2) := by ring
      _ ≤ (L / ℓ) * (1 - 3 * ℓ₃ / ℓ) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hL_pos.le (by linarith))
  refine ⟨hll1, heps2, ?_⟩
  calc L / ℓ ^ 2 = (2 / ℓ) * (L / (2 * ℓ)) := by field_simp [(by linarith : ℓ ≠ 0)]
    _ ≤ epsParam n * friezeKaronskiLower n :=
        mul_le_mul heps_lb hF_lb (by positivity) heps_nn

private lemma tendsto_epsParam_mul_friezeKaronskiLower_atTop :
    Tendsto (fun n : ℕ ↦ epsParam n * friezeKaronskiLower n) atTop atTop :=
  tendsto_atTop_mono' _ (eventually_eps_mul_fkLower_bounds.mono fun _ h ↦ h.2.2)
    tendsto_log_div_log_log_sq_atTop

private lemma mem_Icc_sZeroThreshold_div_n_le {c : ℝ} (hc : 0 < c) {n s : ℕ}
    (hn1 : 1 ≤ n) (heps : 0 < epsParam n) (hs : s ∈ Finset.Icc 4 ⌊sZeroThreshold c n⌋₊) :
    (s : ℝ) / (n : ℝ) ≤ (epsParam n) ^ 2 / (20 * c) := by
  have hss0 : (s : ℝ) ≤ sZeroThreshold c n :=
    (Nat.cast_le.mpr (Finset.mem_Icc.mp hs).2).trans (Nat.floor_le (by
      rw [sZeroThreshold_eq_mul_epsParam_sq heps.ne']; positivity))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  rw [sZeroThreshold_eq_mul_epsParam_sq heps.ne'] at hss0
  exact (div_le_div_of_nonneg_right hss0 hn_pos.le).trans_eq (by field_simp [hn_pos.ne', hc.ne'])

/-- **Equation (3)**: w.h.p. every vertex subset $S$ with $|S| \le s_0$ satisfies
$e_G(S) \le \frac{\varepsilon(n) \Delta(G)}{2} |S|$. -/
theorem holdsWhp_inducedEdgeCount_le_half_eps_maxDeg {c : ℝ} (hc : 0 < c) :
    HoldsWhp c (fun n G ↦ ∀ S : Finset (Fin n), (S.card : ℝ) ≤ sZeroThreshold c n →
      (inducedEdgeCount G S : ℝ) ≤ (epsParam n * (maxDeg G : ℝ) / 2) * (S.card : ℝ)) := by
  let μ : ℕ → ℝ := fun n ↦ epsParam n * friezeKaronskiLower n / 2
  have hμ_atTop : Tendsto μ atTop atTop :=
    tendsto_epsParam_mul_friezeKaronskiLower_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2)
  let m : ℕ → ℕ := fun n ↦ ⌊μ n⌋₊
  let q : ℕ → ℝ := fun n ↦ (20 * c * Real.exp 1 / (epsParam n) ^ 2) * Real.exp (-(m n : ℝ))
  have hq_lim : Tendsto q atTop (nhds 0) := by
    have h3 : Tendsto (fun x : ℝ ↦ Real.log x ^ 3 / x) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero
    have hrat3 : Tendsto (fun n : ℕ ↦
        Real.log (Real.log (n : ℝ)) ^ 3 / Real.log (n : ℝ)) atTop (nhds 0) :=
      h3.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hbound_q : ∀ᶠ n : ℕ in atTop, q n ≤ (5 * c * Real.exp 1 ^ 2) *
        Real.exp (-(Real.log (n : ℝ) / (4 * Real.log (Real.log (n : ℝ)) ^ 2))) := by
      filter_upwards [eventually_ge_atTop (2 : ℕ), eventually_eps_mul_fkLower_bounds,
        (tendsto_order.mp hrat3).2 (1 / 4 : ℝ) (by norm_num), eventually_thetaParam_pos] with
        n hn2 ⟨hll1, heps2, hμ_raw⟩ hr3 hth
      set L := Real.log (n : ℝ); set ℓ := Real.log L
      have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast hn2)
      have hinv_eps : 20 * c * Real.exp 1 / (epsParam n) ^ 2 ≤ 5 * c * Real.exp 1 * ℓ := by
        rw [div_le_iff₀ (by linarith [epsParam_sq hth.le])]
        calc 20 * c * Real.exp 1 = (5 * c * Real.exp 1 * ℓ) * (4 / ℓ) := by
              field_simp [(by linarith : ℓ ≠ 0)]; ring
          _ ≤ (5 * c * Real.exp 1 * ℓ) * (epsParam n) ^ 2 := by gcongr
      have hμ_lb : L / (2 * ℓ ^ 2) ≤ μ n := by
        dsimp only [μ]; rw [show L / (2 * ℓ ^ 2) = (L / ℓ ^ 2) / 2 by ring]; gcongr
      have hm_lb : L / (2 * ℓ ^ 2) - 1 ≤ (m n : ℝ) := by linarith [Nat.sub_one_lt_floor (μ n)]
      have hlog_ℓ : Real.log ℓ ≤ L / (4 * ℓ ^ 2) := by
        calc Real.log ℓ ≤ ℓ := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
          _ ≤ L / (4 * ℓ ^ 2) := by
              rw [le_div_iff₀ (by positivity)]
              linarith [show ℓ * (4 * ℓ ^ 2) = 4 * ℓ ^ 3 by ring,
                ((div_lt_iff₀ hL_pos).mp hr3).le]
      have hexp_m : Real.exp (-(m n : ℝ)) ≤ Real.exp 1 * Real.exp (-(L / (2 * ℓ ^ 2))) := by
        rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
      have hℓ_eq : ℓ = Real.exp (Real.log ℓ) := (Real.exp_log (by linarith)).symm
      have hhalf : L / (2 * ℓ ^ 2) = 2 * (L / (4 * ℓ ^ 2)) := by ring
      calc q n ≤ (5 * c * Real.exp 1 * ℓ) * (Real.exp 1 * Real.exp (-(L / (2 * ℓ ^ 2)))) :=
            mul_le_mul hinv_eps hexp_m (Real.exp_pos _).le (by positivity)
        _ = (5 * c * Real.exp 1 ^ 2) *
              (Real.exp (Real.log ℓ) * Real.exp (-(L / (2 * ℓ ^ 2)))) := by
            rw [← hℓ_eq]; ring
        _ = (5 * c * Real.exp 1 ^ 2) * Real.exp (Real.log ℓ - L / (2 * ℓ ^ 2)) := by
            rw [← Real.exp_add, sub_eq_add_neg]
        _ ≤ (5 * c * Real.exp 1 ^ 2) * Real.exp (-(L / (4 * ℓ ^ 2))) := by gcongr; linarith
    have h0 : Tendsto (fun n : ℕ ↦ (5 * c * Real.exp 1 ^ 2) *
        Real.exp (-(Real.log (n : ℝ) / (4 * Real.log (Real.log (n : ℝ)) ^ 2))))
        atTop (nhds 0) := by
      have hdiv4 : Tendsto (fun n : ℕ ↦
          Real.log (n : ℝ) / (4 * Real.log (Real.log (n : ℝ)) ^ 2)) atTop atTop :=
        (tendsto_log_div_log_log_sq_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4)).congr
          fun _ ↦ by ring
      have hmul : Tendsto (fun n : ℕ ↦ (5 * c * Real.exp 1 ^ 2) *
          Real.exp (-(Real.log (n : ℝ) / (4 * Real.log (Real.log (n : ℝ)) ^ 2))))
          atTop (nhds ((5 * c * Real.exp 1 ^ 2) * 0)) :=
        tendsto_const_nhds.mul
          (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atBot_iff.mpr hdiv4))
      rwa [mul_zero] at hmul
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ by dsimp only [q]; positivity) hbound_q h0
  have hB_nn : ∀ᶠ n : ℕ in atTop, 0 ≤ sZeroThreshold c n := eventually_epsParam_pos.mono
    fun n heps ↦ by rw [sZeroThreshold_eq_mul_epsParam_sq heps.ne']; positivity
  have hsm : ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, s ≤ 3 → (s.choose 2 : ℝ) ≤ μ n * (s : ℝ) := by
    filter_upwards [hμ_atTop.eventually_ge_atTop 1] with n hμ1 s hs
    nlinarith [show (s.choose 2 : ℝ) ≤ (s : ℝ) by
      exact_mod_cast (by interval_cases s <;> decide : s.choose 2 ≤ s)]
  have htm : ∀ᶠ n : ℕ in atTop, ∀ s ∈ Finset.Icc 4 ⌊sZeroThreshold c n⌋₊,
      ((n : ℝ) * Real.exp 1 / (s : ℝ)) ^ s *
        ((s : ℝ) * Real.exp 1 * c / (2 * μ n * (n : ℝ))) ^ (⌊μ n * (s : ℝ)⌋₊ + 1) ≤
        (q n) ^ s := by
    have heps_F : Tendsto (fun n : ℕ ↦
        Real.exp 1 * epsParam n / (20 * friezeKaronskiLower n)) atTop (nhds 0) := by
      have hmul := (tendsto_const_nhds (x := Real.exp 1 / 20)).mul (tendsto_epsParam_zero.mul
        (tendsto_inv_atTop_zero.comp tendsto_friezeKaronskiLower_atTop))
      rw [zero_mul, mul_zero] at hmul
      exact hmul.congr fun _ ↦ by
        dsimp only [Function.comp_apply]; simp only [div_eq_mul_inv, mul_inv]; ring
    have hbe : ∀ᶠ n : ℕ in atTop,
        Real.exp 1 * epsParam n / (20 * friezeKaronskiLower n) ≤ Real.exp (-1) :=
      ((tendsto_order.mp heps_F).2 (Real.exp (-1)) (Real.exp_pos _)).mono fun _ h ↦ h.le
    filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_epsParam_pos,
      eventually_friezeKaronskiLower_pos, hμ_atTop.eventually_ge_atTop 2, hbe] with
      n hn1 heps hF hμ2 hbe_n s hs
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hspos : (0 : ℝ) < (s : ℝ) :=
      Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hs).1; omega)
    have hs_n : (s : ℝ) / (n : ℝ) ≤ (epsParam n) ^ 2 / (20 * c) :=
      mem_Icc_sZeroThreshold_div_n_le hc hn1 heps hs
    have hm2 : 2 ≤ m n := Nat.le_floor hμ2
    have hms_le : m n * s ≤ ⌊μ n * (s : ℝ)⌋₊ + 1 := by
      have hlt : ((m n * s : ℕ) : ℝ) < ((⌊μ n * (s : ℝ)⌋₊ + 1 : ℕ) : ℝ) := by
        push_cast
        exact (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity))
          (Nat.cast_nonneg s)).trans_lt (Nat.lt_floor_add_one _)
      exact Nat.le_of_lt (Nat.cast_lt.mp hlt)
    have hbase_e : (s : ℝ) * Real.exp 1 * c / (2 * μ n * (n : ℝ)) ≤ Real.exp (-1) :=
      calc (s : ℝ) * Real.exp 1 * c / (2 * μ n * (n : ℝ))
          = ((s : ℝ) / (n : ℝ)) * (Real.exp 1 * c / (2 * μ n)) := by ring
        _ ≤ ((epsParam n) ^ 2 / (20 * c)) * (Real.exp 1 * c / (2 * μ n)) := by gcongr
        _ = Real.exp 1 * epsParam n / (20 * friezeKaronskiLower n) := by
            dsimp only [μ]; field_simp [hc.ne', heps.ne', hF.ne']
        _ ≤ Real.exp (-1) := hbe_n
    have hbase1 : (s : ℝ) * Real.exp 1 * c / (2 * μ n * (n : ℝ)) ≤ 1 :=
      hbase_e.trans (Real.exp_le_one_iff.mpr (by norm_num))
    set k : ℕ := m n - 1
    have hmk : m n = k + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ m n)).symm
    calc ((n : ℝ) * Real.exp 1 / (s : ℝ)) ^ s *
          ((s : ℝ) * Real.exp 1 * c / (2 * μ n * (n : ℝ))) ^ (⌊μ n * (s : ℝ)⌋₊ + 1)
        ≤ ((n : ℝ) * Real.exp 1 / (s : ℝ)) ^ s *
            ((s : ℝ) * Real.exp 1 * c / (2 * μ n * (n : ℝ))) ^ (m n * s) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) hbase1 hms_le)
            (by positivity)
      _ = (Real.exp 1 * (Real.exp 1 * c / (2 * μ n)) ^ (m n) * ((s : ℝ) / (n : ℝ)) ^ k) ^ s := by
          rw [pow_mul, ← mul_pow]; congr 1
          have h1 : (s : ℝ) * Real.exp 1 * c / (2 * μ n * (n : ℝ)) =
              (Real.exp 1 * c / (2 * μ n)) * ((s : ℝ) / (n : ℝ)) := by ring
          have h2 : ((n : ℝ) * Real.exp 1 / (s : ℝ)) * ((s : ℝ) / (n : ℝ)) = Real.exp 1 := by
            field_simp [hspos.ne', hn_pos.ne']
          rw [h1, mul_pow, hmk, pow_succ, pow_succ]
          calc ((n : ℝ) * Real.exp 1 / (s : ℝ)) *
                  (((Real.exp 1 * c / (2 * μ n)) ^ k * (Real.exp 1 * c / (2 * μ n))) *
                    (((s : ℝ) / (n : ℝ)) ^ k * ((s : ℝ) / (n : ℝ))))
              = (((n : ℝ) * Real.exp 1 / (s : ℝ)) * ((s : ℝ) / (n : ℝ))) *
                  (((Real.exp 1 * c / (2 * μ n)) ^ k * (Real.exp 1 * c / (2 * μ n))) *
                    ((s : ℝ) / (n : ℝ)) ^ k) := by ring
            _ = _ := by rw [h2]; ring
      _ ≤ (Real.exp 1 * (Real.exp 1 * c / (2 * μ n)) ^ (m n) *
            ((epsParam n) ^ 2 / (20 * c)) ^ k) ^ s := by gcongr
      _ = ((20 * c * Real.exp 1 / (epsParam n) ^ 2) *
            (Real.exp 1 * epsParam n / (20 * friezeKaronskiLower n)) ^ (m n)) ^ s := by
          congr 1
          have halg : Real.exp 1 * epsParam n / (20 * friezeKaronskiLower n) =
              (Real.exp 1 * c / (2 * μ n)) * ((epsParam n) ^ 2 / (20 * c)) := by
            dsimp only [μ]; field_simp [hc.ne', heps.ne', hF.ne']
          have hcancel : (20 * c * Real.exp 1 / (epsParam n) ^ 2) *
              ((epsParam n) ^ 2 / (20 * c)) = Real.exp 1 := by
            field_simp [hc.ne', heps.ne']
          rw [halg, mul_pow, hmk, pow_succ, pow_succ]
          calc Real.exp 1 * ((Real.exp 1 * c / (2 * μ n)) ^ k *
                  (Real.exp 1 * c / (2 * μ n))) * ((epsParam n) ^ 2 / (20 * c)) ^ k
              = ((20 * c * Real.exp 1 / (epsParam n) ^ 2) * ((epsParam n) ^ 2 / (20 * c))) *
                  (((Real.exp 1 * c / (2 * μ n)) ^ k * (Real.exp 1 * c / (2 * μ n))) *
                    ((epsParam n) ^ 2 / (20 * c)) ^ k) := by rw [hcancel]; ring
            _ = _ := by ring
      _ ≤ (q n) ^ s := by
          refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ (by positivity)) s
          calc (Real.exp 1 * epsParam n / (20 * friezeKaronskiLower n)) ^ (m n)
              ≤ (Real.exp (-1)) ^ (m n) := pow_le_pow_left₀ (by positivity) hbe_n (m n)
            _ = Real.exp (-(m n : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hlow := holdsWhp_inducedEdgeCount_le_of_union hc (sZeroThreshold c) μ q hq_lim
    (Eventually.of_forall fun _ ↦ by dsimp only [q]; positivity) hB_nn
    (hμ_atTop.eventually_gt_atTop 0) hsm htm
  refine (hlow.and (holdsWhp_lower_le_maxDeg hc)).mono_eventually ?_
  filter_upwards [eventually_epsParam_pos] with n heps G ⟨hS, hmax⟩ S hSc
  refine (hS S hSc).trans (mul_le_mul_of_nonneg_right (by dsimp only [μ]; gcongr)
    (Nat.cast_nonneg _))

/-- **Small-set edge density (`1 ≤ c`)**: w.h.p. every subset $S$ with $|S| \le s_0$ satisfies
$e_G(S) \le 2 c |S|$. -/
theorem holdsWhp_inducedEdgeCount_le_two_mul_c {c : ℝ} (hc : 1 ≤ c) :
    HoldsWhp c (fun n G ↦ ∀ S : Finset (Fin n), (S.card : ℝ) ≤ sZeroThreshold c n →
      (inducedEdgeCount G S : ℝ) ≤ 2 * c * (S.card : ℝ)) := by
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hB_nn : ∀ᶠ n : ℕ in atTop, 0 ≤ sZeroThreshold c n := eventually_epsParam_pos.mono
    fun n heps ↦ by rw [sZeroThreshold_eq_mul_epsParam_sq heps.ne']; positivity
  have hB_rat : Tendsto (fun n : ℕ ↦ sZeroThreshold c n / (n : ℝ)) atTop (nhds 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 / (20 * c)) * (epsParam n) ^ 2) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := 1 / (20 * c))).mul (tendsto_epsParam_zero.pow 2)
    refine h0.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_epsParam_pos] with n hn1 heps
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    rw [sZeroThreshold_eq_mul_epsParam_sq heps.ne']; field_simp [hn_pos.ne', hc0.ne']
  exact holdsWhp_inducedEdgeCount_le_const_mul hc0 (by linarith) (sZeroThreshold c) hB_nn hB_rat

/-- **Small-set edge density (`0 < c ≤ 1`)**: w.h.p. every subset $S$ with $|S| \le s_0$ satisfies
$e_G(S) \le (1 + c / 2) |S|$. -/
theorem holdsWhp_inducedEdgeCount_le_one_add_half_c {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) :
    HoldsWhp c (fun n G ↦ ∀ S : Finset (Fin n), (S.card : ℝ) ≤ sZeroThreshold c n →
      (inducedEdgeCount G S : ℝ) ≤ (1 + c / 2) * (S.card : ℝ)) := by
  let b : ℕ → ℝ := fun n ↦ (Real.exp 1 / 40) * (epsParam n) ^ 2
  let q : ℕ → ℝ := fun n ↦ (Real.exp 1 ^ 2 / 2) * (b n) ^ (c / 2)
  have hb_lim : Tendsto b atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := Real.exp 1 / 40)).mul (tendsto_epsParam_zero.pow 2)
  have hq_lim : Tendsto q atTop (nhds 0) := by
    have hrpow : Tendsto (fun x : ℝ ↦ x ^ (c / 2)) (nhds 0) (nhds ((0 : ℝ) ^ (c / 2))) :=
      (Real.continuousAt_rpow_const 0 (c / 2) (Or.inr (by positivity))).tendsto
    rw [Real.zero_rpow (by positivity)] at hrpow
    simpa using (tendsto_const_nhds (x := Real.exp 1 ^ 2 / 2)).mul (hrpow.comp hb_lim)
  have hB_nn : ∀ᶠ n : ℕ in atTop, 0 ≤ sZeroThreshold c n := eventually_epsParam_pos.mono
    fun n heps ↦ by rw [sZeroThreshold_eq_mul_epsParam_sq heps.ne']; positivity
  have hsm : ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, s ≤ 3 → (s.choose 2 : ℝ) ≤ (1 + c / 2) * (s : ℝ) :=
    Eventually.of_forall fun _ s hs ↦ by
      nlinarith [show (s.choose 2 : ℝ) ≤ (s : ℝ) by
        exact_mod_cast (by interval_cases s <;> decide : s.choose 2 ≤ s)]
  have htm : ∀ᶠ n : ℕ in atTop, ∀ s ∈ Finset.Icc 4 ⌊sZeroThreshold c n⌋₊,
      ((n : ℝ) * Real.exp 1 / (s : ℝ)) ^ s *
        ((s : ℝ) * Real.exp 1 * c / (2 * (1 + c / 2) * (n : ℝ))) ^
          (⌊(1 + c / 2) * (s : ℝ)⌋₊ + 1) ≤ (q n) ^ s := by
    have hb1 : ∀ᶠ n : ℕ in atTop, b n ≤ 1 :=
      ((tendsto_order.mp hb_lim).2 1 one_pos).mono fun _ h ↦ h.le
    filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_epsParam_pos, hb1] with
      n hn1 heps hb1_le s hs
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hspos : (0 : ℝ) < (s : ℝ) :=
      Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hs).1; omega)
    have hs_n : (s : ℝ) / (n : ℝ) ≤ (epsParam n) ^ 2 / (20 * c) :=
      mem_Icc_sZeroThreshold_div_n_le hc0 hn1 heps hs
    set x : ℝ := (s : ℝ) * Real.exp 1 * c / (2 * (1 + c / 2) * (n : ℝ))
    have hx_pos : 0 < x := by dsimp only [x]; positivity
    have hx_le_b : x ≤ b n :=
      calc x ≤ (s : ℝ) * Real.exp 1 * c / (2 * 1 * (n : ℝ)) := by dsimp only [x]; gcongr; linarith
        _ = ((s : ℝ) / (n : ℝ)) * Real.exp 1 * c / 2 := by ring
        _ ≤ ((epsParam n) ^ 2 / (20 * c)) * Real.exp 1 * c / 2 := by gcongr
        _ = b n := by dsimp only [b]; field_simp [hc0.ne']; ring
    have hrpow_x :
        x ^ (⌊(1 + c / 2) * (s : ℝ)⌋₊ + 1) ≤ x ^ (s : ℝ) * x ^ ((c / 2) * (s : ℝ)) := by
      rw [← Real.rpow_natCast x _, ← Real.rpow_add hx_pos]
      exact Real.rpow_le_rpow_of_exponent_ge hx_pos (hx_le_b.trans hb1_le)
        (by push_cast; linarith [Nat.lt_floor_add_one ((1 + c / 2) * (s : ℝ))])
    have hxs : x ^ (s : ℝ) ≤ ((s : ℝ) * Real.exp 1 / (2 * (n : ℝ))) ^ s := by
      rw [Real.rpow_natCast]; refine pow_le_pow_left₀ hx_pos.le ?_ s
      calc x ≤ (s : ℝ) * Real.exp 1 * 1 / (2 * 1 * (n : ℝ)) := by dsimp only [x]; gcongr; linarith
        _ = (s : ℝ) * Real.exp 1 / (2 * (n : ℝ)) := by ring
    have hxc : x ^ ((c / 2) * (s : ℝ)) ≤ ((b n) ^ (c / 2)) ^ s := by
      rw [Real.rpow_mul hx_pos.le, Real.rpow_natCast]
      exact pow_le_pow_left₀ (by positivity)
        (Real.rpow_le_rpow hx_pos.le hx_le_b (by positivity)) s
    calc ((n : ℝ) * Real.exp 1 / (s : ℝ)) ^ s * x ^ (⌊(1 + c / 2) * (s : ℝ)⌋₊ + 1)
        ≤ ((n : ℝ) * Real.exp 1 / (s : ℝ)) ^ s * (x ^ (s : ℝ) * x ^ ((c / 2) * (s : ℝ))) :=
          mul_le_mul_of_nonneg_left hrpow_x (by positivity)
      _ ≤ ((n : ℝ) * Real.exp 1 / (s : ℝ)) ^ s *
            (((s : ℝ) * Real.exp 1 / (2 * (n : ℝ))) ^ s * ((b n) ^ (c / 2)) ^ s) := by gcongr
      _ = (q n) ^ s := by
          rw [← mul_pow, ← mul_pow]; congr 1
          dsimp only [q]; field_simp [hspos.ne', hn_pos.ne']
  exact holdsWhp_inducedEdgeCount_le_of_union hc0 (sZeroThreshold c) (fun _ ↦ 1 + c / 2) q
    hq_lim (Eventually.of_forall fun _ ↦ by dsimp only [q]; positivity)
    hB_nn (Eventually.of_forall fun _ ↦ by positivity) hsm htm

/-- **Small-set edge density (`c > 0`, `5 / 4` bound)**: w.h.p. every subset $S$ with
$|S| \le s_0$ satisfies $e_G(S) \le \frac{5}{4} |S|$. -/
theorem holdsWhp_inducedEdgeCount_le_five_fourths {c : ℝ} (hc : 0 < c) :
    HoldsWhp c (fun n G ↦ ∀ S : Finset (Fin n), (S.card : ℝ) ≤ sZeroThreshold c n →
      (inducedEdgeCount G S : ℝ) ≤ (5 / 4 : ℝ) * (S.card : ℝ)) := by
  let b : ℕ → ℝ := fun n ↦ (Real.exp 1 / 50) * (epsParam n) ^ 2
  let q : ℕ → ℝ := fun n ↦ (2 * Real.exp 1 ^ 2 * c / 5) * (b n) ^ ((1 : ℝ) / 4)
  have hb_lim : Tendsto b atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := Real.exp 1 / 50)).mul (tendsto_epsParam_zero.pow 2)
  have hq_lim : Tendsto q atTop (nhds 0) := by
    have hrpow : Tendsto (fun x : ℝ ↦ x ^ ((1 : ℝ) / 4)) (nhds 0)
        (nhds ((0 : ℝ) ^ ((1 : ℝ) / 4))) :=
      (Real.continuousAt_rpow_const 0 ((1 : ℝ) / 4) (Or.inr (by norm_num))).tendsto
    rw [Real.zero_rpow (by norm_num)] at hrpow
    simpa only [q, Function.comp_apply, mul_zero] using
      (tendsto_const_nhds (x := 2 * Real.exp 1 ^ 2 * c / 5)).mul (hrpow.comp hb_lim)
  have hB_nn : ∀ᶠ n : ℕ in atTop, 0 ≤ sZeroThreshold c n := eventually_epsParam_pos.mono
    fun n heps ↦ by rw [sZeroThreshold_eq_mul_epsParam_sq heps.ne']; positivity
  have hsm : ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, s ≤ 3 → (s.choose 2 : ℝ) ≤ (5 / 4 : ℝ) * (s : ℝ) :=
    Eventually.of_forall fun _ s hs ↦ by
      have hnat : s.choose 2 ≤ s := by interval_cases s <;> decide
      have hreal : (s.choose 2 : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hnat
      linarith
  have htm : ∀ᶠ n : ℕ in atTop, ∀ s ∈ Finset.Icc 4 ⌊sZeroThreshold c n⌋₊,
      ((n : ℝ) * Real.exp 1 / (s : ℝ)) ^ s *
        ((s : ℝ) * Real.exp 1 * c / (2 * (5 / 4 : ℝ) * (n : ℝ))) ^
          (⌊(5 / 4 : ℝ) * (s : ℝ)⌋₊ + 1) ≤ (q n) ^ s := by
    have hb1 : ∀ᶠ n : ℕ in atTop, b n ≤ 1 :=
      ((tendsto_order.mp hb_lim).2 1 one_pos).mono fun _ h ↦ h.le
    filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_epsParam_pos, hb1] with
      n hn1 heps hb1_le s hs
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hspos : (0 : ℝ) < (s : ℝ) :=
      Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hs).1; omega)
    have hs_n : (s : ℝ) / (n : ℝ) ≤ (epsParam n) ^ 2 / (20 * c) :=
      mem_Icc_sZeroThreshold_div_n_le hc hn1 heps hs
    set x : ℝ := (s : ℝ) * Real.exp 1 * c / (2 * (5 / 4 : ℝ) * (n : ℝ))
    have hx_pos : 0 < x := by dsimp only [x]; positivity
    have hx_le_b : x ≤ b n :=
      calc x = ((s : ℝ) / (n : ℝ)) * Real.exp 1 * c / (5 / 2) := by dsimp only [x]; ring
        _ ≤ ((epsParam n) ^ 2 / (20 * c)) * Real.exp 1 * c / (5 / 2) := by gcongr
        _ = b n := by dsimp only [b]; field_simp [hc.ne']; ring
    have hrpow_x :
        x ^ (⌊(5 / 4 : ℝ) * (s : ℝ)⌋₊ + 1) ≤ x ^ (s : ℝ) * x ^ ((1 / 4 : ℝ) * (s : ℝ)) := by
      rw [← Real.rpow_natCast x _, ← Real.rpow_add hx_pos]
      exact Real.rpow_le_rpow_of_exponent_ge hx_pos (hx_le_b.trans hb1_le)
        (by push_cast; linarith [Nat.lt_floor_add_one ((5 / 4 : ℝ) * (s : ℝ))])
    have hxc : x ^ ((1 / 4 : ℝ) * (s : ℝ)) ≤ ((b n) ^ ((1 : ℝ) / 4)) ^ s := by
      rw [Real.rpow_mul hx_pos.le, Real.rpow_natCast]
      exact pow_le_pow_left₀ (by positivity)
        (Real.rpow_le_rpow hx_pos.le hx_le_b (by positivity)) s
    calc ((n : ℝ) * Real.exp 1 / (s : ℝ)) ^ s * x ^ (⌊(5 / 4 : ℝ) * (s : ℝ)⌋₊ + 1)
        ≤ ((n : ℝ) * Real.exp 1 / (s : ℝ)) ^ s *
            (x ^ (s : ℝ) * x ^ ((1 / 4 : ℝ) * (s : ℝ))) :=
          mul_le_mul_of_nonneg_left hrpow_x (by positivity)
      _ ≤ ((n : ℝ) * Real.exp 1 / (s : ℝ)) ^ s *
            (x ^ (s : ℝ) * ((b n) ^ ((1 : ℝ) / 4)) ^ s) := by gcongr
      _ = (q n) ^ s := by
          rw [Real.rpow_natCast, ← mul_pow, ← mul_pow]; congr 1
          dsimp only [q, x]; field_simp [hspos.ne', hn_pos.ne']; ring
  exact holdsWhp_inducedEdgeCount_le_of_union hc (sZeroThreshold c) (fun _ ↦ 5 / 4) q
    hq_lim (Eventually.of_forall fun _ ↦ by dsimp only [q]; positivity)
    hB_nn (Eventually.of_forall fun _ ↦ by positivity) hsm htm

end Papers.arxiv_2312_03563
