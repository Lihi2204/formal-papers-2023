module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Y. Takahashi, F. A. Muntaner-Batle, and R. Ichishima, "Some new results concerning the valences
of (super) edge-magic graphs", arXiv:2306.15986 (v1), https://arxiv.org/abs/2306.15986v1. Original
paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2306_15986/README.md. -/

public import Papers.arxiv_2306_15986.StarsSuper

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Set.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Perfect Edge-Magic Deficiency of Stars, Valence Families, and $C_3$ Separation

Formalization under standard Lean axioms of:
- the final theorem of Section 3 ($\mu_p(K_{1, n}) < +\infty$, together with the exact edge-magic
  interval $\lambda_{K_{1, n} \cup lK_1} = [2n + 4, 4n + 3l + 2]$ and explicit high- and
  low-valence edge-magic families);
- the Section 1 observation that $(K_{1, 2}, K_{1, 3}, \dots)$ is both an $\mathfrak{F}^2$-family
  and an $\mathfrak{E}^3$-family;
- the Section 4 separation of perfect super edge-magic deficiency $\mu_p^s(G)$ from strong perfect
  super edge-magic deficiency $\widetilde{\mu}_p^s(G)$ on $C_3$ vs. $C_3 \sqcup K_1$,
from Y. Takahashi, F. A. Muntaner-Batle, and R. Ichishima, *Some new results concerning the
valences of (super) edge-magic graphs* (`arXiv:2306.15986v1`).

## Main declarations

- **Exact edge-magic interval & finiteness of $\mu_p(K_{1, n})$**:
  `Papers.arxiv_2306_15986.high_valence_edgeMagicLabeling_starUnion`,
  `Papers.arxiv_2306_15986.low_valence_edgeMagicLabeling_starUnion`,
  `Papers.arxiv_2306_15986.edgeMagicInterval_starUnion_eq_Icc`,
  `Papers.arxiv_2306_15986.counterexample_starUnion_one_one_max_valence`,
  `Papers.arxiv_2306_15986.isPerfectEdgeMagic_starUnion_of_le`,
  `Papers.arxiv_2306_15986.perfectEdgeMagicDeficiency_star_le`,
  `Papers.arxiv_2306_15986.perfectEdgeMagicDeficiency_star_lt_top`.
- **Star $\mathfrak{F}^2$-family and $\mathfrak{E}^3$-family**:
  `Papers.arxiv_2306_15986.edgeMagicValences_star_eq`,
  `Papers.arxiv_2306_15986.star_isSuperEdgeMagicValenceFamily_two`,
  `Papers.arxiv_2306_15986.star_isEdgeMagicValenceFamily_three`.
- **Separation of $\mu_p^s$ and $\widetilde{\mu}_p^s$ on $C_3$**:
  `Papers.arxiv_2306_15986.cycleThree_perfectSuperEdgeMagic`,
  `Papers.arxiv_2306_15986.cycleThree_union_isolated_not_perfectSuperEdgeMagic`,
  `Papers.arxiv_2306_15986.exists_perfectSuperEdgeMagic_lt_strong`.

## Source correspondence

Corresponds to `valence_6_28_2023-arxiv.tex` (`arXiv:2306.15986v1`):
- Section 1 (lines 206–208): $(K_{1, 2}, K_{1, 3}, \dots)$ is an $\mathfrak{F}^2$-family and an
  $\mathfrak{E}^3$-family.
- Section 3 (lines 722–781, Figure 6): finiteness of the perfect edge-magic deficiency of stars
  $\mu_p(K_{1, n}) < +\infty$.
- Section 4 (lines 793–818, Figure 7): $C_3$ vs. $C_3 \cup K_1$ witness showing
  $\mu_p^s(C_3) = 0$ while $C_3 \cup K_1$ is not perfect super edge-magic, motivating strong
  perfect super edge-magic deficiency $\widetilde{\mu}_p^s(G)$.

## Formalization Notes

The theorem statement $\mu_p(K_{1, n}) < +\infty$ (Section 3, lines 722–727) is mathematically
true for every $n \ge 1$ and is proved unconditionally in
`perfectEdgeMagicDeficiency_star_lt_top` (indeed $\mu_p(K_{1, n}) \le n - 1$). Inside the paper's
proof, lines 746–752 write $\mathrm{val}_{\max}(G) = 3n + 3l + 3$ (the super edge-magic maximum
rather than the total edge-magic maximum $4n + 3l + 2$) and claim that super edge-magic labelings
cover $[2n + 4, 3n + 3l + 3]$ (whereas $\min I_G = 2n + l + 4$). For example, on
$K_{1, 1} \cup K_1$ ($n = 1, l = 1$), $\lambda_G = [6, 9]$ whereas $I_G = \sigma_G = [7, 9]$
(`counterexample_starUnion_one_one_max_valence`). Taking the edge-magic complements
$\overline{f_k}$ of the paper's explicit family $f_0, \dots, f_l$ covers $[2n + 4, 2n + l + 4]$,
bridging $\lambda_G = [2n + 4, 4n + 3l + 2]$ for every $l \ge n - 1$. See
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2306_15986

open SimpleGraph

/-! ### 1. Exact Edge-Magic Interval $\lambda_{K_{1, n} \cup lK_1} = [2n + 4, 4n + 3l + 2]$ -/

section StarEdgeMagicInterval

private def starEdgeMap (n l : ℕ) (i : Fin n) : (starUnion n l).edgeSet :=
  ⟨s(.inl (.inl ()), .inl (.inr i)),
    (starUnion_adj_iff (n := n) (l := l)).mpr (Or.inl ⟨i, rfl, rfl⟩)⟩

private noncomputable def starEdgeEquiv (n l : ℕ) : Fin n ≃ (starUnion n l).edgeSet :=
  Equiv.ofBijective (starEdgeMap n l) <| by
    refine ⟨fun i j h ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
    · have hv : s((.inl (.inl ()) : (Unit ⊕ Fin n) ⊕ Fin l), .inl (.inr i)) =
          s(.inl (.inl ()), .inl (.inr j)) := congrArg Subtype.val h
      rcases Sym2.eq_iff.mp hv with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact Sum.inr_injective (Sum.inl_injective h2)
      · nomatch h1
    · induction e using Sym2.ind with | _ u v =>
        rcases starUnion_adj_iff.mp he with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
        · exact ⟨i, rfl⟩
        · exact ⟨i, Subtype.ext Sym2.eq_swap⟩

@[simp]
private lemma starEdgeEquiv_apply_val {n l : ℕ} (i : Fin n) :
    (starEdgeEquiv n l i).1 = s(.inl (.inl ()), .inl (.inr i)) := rfl

/-- Explicit high-valence family $f_k$ ($0 \le k \le l$) on `starUnion n l`: for `1 ≤ n` and
`k ≤ l`, `starUnion n l` admits an edge-magic labeling of valence `4 * n + 3 * l + 2 - k`. -/
theorem high_valence_edgeMagicLabeling_starUnion {n l k : ℕ} (hn : 1 ≤ n) (hk : k ≤ l) :
    ∃ f : ((Unit ⊕ Fin n) ⊕ Fin l) ⊕ (starUnion n l).edgeSet → ℕ,
      (starUnion n l).IsEdgeMagicLabeling f (4 * n + 3 * l + 2 - k) := by
  classical
  let edgeBlock : Finset ℕ := Finset.Icc (l + 1 - k) (n + l - k)
  have hsub_eb : edgeBlock ⊆ Finset.Icc 1 (n + l) := by
    intro x hx; rw [Finset.mem_Icc] at hx ⊢; omega
  let remIso : Finset ℕ := Finset.Icc 1 (n + l) \ edgeBlock
  have hrem_card : remIso.card = l := by
    rw [Finset.card_sdiff_of_subset hsub_eb, Nat.card_Icc, Nat.card_Icc]; omega
  let isoRem : Fin l ≃ {x // x ∈ remIso} := (Finset.equivFinOfCardEq hrem_card).symm
  let eE := starEdgeEquiv n l
  let f : ((Unit ⊕ Fin n) ⊕ Fin l) ⊕ (starUnion n l).edgeSet → ℕ :=
    Sum.elim
      (Sum.elim (Sum.elim (fun _ ↦ 2 * n + l + 1) (fun i ↦ n + l + 1 + i.val))
        (fun j ↦ (isoRem j).val))
      (fun e ↦ n + l - k - (eE.symm e).val)
  refine ⟨f, isEdgeMagicLabeling_iff.mpr ⟨?_, fun u v huv ↦ ?_⟩⟩
  · rw [card_starUnion, ncard_edgeSet_starUnion]
    have htot_eq : n + l + 1 + n = 2 * n + l + 1 := by omega
    rw [htot_eq]
    refine ⟨?_, ?_, fun y ⟨hy1, hy2⟩ ↦ ?_⟩
    · rintro (((⟨⟩ | i) | j) | e) _
      · change 2 * n + l + 1 ∈ Set.Icc 1 (2 * n + l + 1); rw [Set.mem_Icc]; omega
      · have := i.isLt
        change n + l + 1 + i.val ∈ Set.Icc 1 (2 * n + l + 1); rw [Set.mem_Icc]; omega
      · have hj := (isoRem j).property
        rw [Finset.mem_sdiff, Finset.mem_Icc] at hj
        change (isoRem j).val ∈ Set.Icc 1 (2 * n + l + 1); rw [Set.mem_Icc]; omega
      · have he := (eE.symm e).isLt
        change n + l - k - (eE.symm e).val ∈ Set.Icc 1 (2 * n + l + 1); rw [Set.mem_Icc]; omega
    · rintro (((⟨⟩ | i₁) | j₁) | e₁) _ (((⟨⟩ | i₂) | j₂) | e₂) _ hxy
      · rfl
      · have := i₂.isLt; change 2 * n + l + 1 = n + l + 1 + i₂.val at hxy; omega
      · have hj := (isoRem j₂).property; rw [Finset.mem_sdiff, Finset.mem_Icc] at hj
        change 2 * n + l + 1 = (isoRem j₂).val at hxy; omega
      · change 2 * n + l + 1 = n + l - k - (eE.symm e₂).val at hxy; omega
      · have := i₁.isLt; change n + l + 1 + i₁.val = 2 * n + l + 1 at hxy; omega
      · change n + l + 1 + i₁.val = n + l + 1 + i₂.val at hxy
        exact congrArg (Sum.inl ∘ Sum.inl ∘ Sum.inr) (Fin.ext (by omega))
      · have hj := (isoRem j₂).property; rw [Finset.mem_sdiff, Finset.mem_Icc] at hj
        change n + l + 1 + i₁.val = (isoRem j₂).val at hxy; omega
      · change n + l + 1 + i₁.val = n + l - k - (eE.symm e₂).val at hxy; omega
      · have hj := (isoRem j₁).property; rw [Finset.mem_sdiff, Finset.mem_Icc] at hj
        change (isoRem j₁).val = 2 * n + l + 1 at hxy; omega
      · have hj := (isoRem j₁).property; rw [Finset.mem_sdiff, Finset.mem_Icc] at hj
        change (isoRem j₁).val = n + l + 1 + i₂.val at hxy; omega
      · exact congrArg (Sum.inl ∘ Sum.inr) (isoRem.injective (Subtype.ext hxy))
      · exfalso
        have hj := (isoRem j₁).property
        rw [Finset.mem_sdiff, Finset.mem_Icc] at hj
        have he := (eE.symm e₂).isLt
        change (isoRem j₁).val = n + l - k - (eE.symm e₂).val at hxy
        exact hj.2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      · change n + l - k - (eE.symm e₁).val = 2 * n + l + 1 at hxy; omega
      · change n + l - k - (eE.symm e₁).val = n + l + 1 + i₂.val at hxy; omega
      · exfalso
        have hj := (isoRem j₂).property
        rw [Finset.mem_sdiff, Finset.mem_Icc] at hj
        have he := (eE.symm e₁).isLt
        change n + l - k - (eE.symm e₁).val = (isoRem j₂).val at hxy
        exact hj.2 (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      · have he1 := (eE.symm e₁).isLt; have he2 := (eE.symm e₂).isLt
        change n + l - k - (eE.symm e₁).val = n + l - k - (eE.symm e₂).val at hxy
        exact congrArg Sum.inr (eE.symm.injective (Fin.ext (by omega)))
    · by_cases hy_top : y = 2 * n + l + 1
      · exact ⟨.inl (.inl (.inl ())), trivial, hy_top.symm⟩
      · by_cases hy_leaf : n + l + 1 ≤ y
        · refine ⟨.inl (.inl (.inr ⟨y - (n + l + 1), by omega⟩)), trivial, ?_⟩
          change n + l + 1 + (y - (n + l + 1)) = y; omega
        · by_cases hy_eb : y ∈ edgeBlock
          · rw [Finset.mem_Icc] at hy_eb
            let idx : Fin n := ⟨n + l - k - y, by omega⟩
            refine ⟨.inr (eE idx), trivial, ?_⟩
            change n + l - k - (eE.symm (eE idx)).val = y
            rw [eE.symm_apply_apply]; dsimp [idx]; omega
          · have hy_rem : y ∈ remIso := by
              rw [Finset.mem_sdiff, Finset.mem_Icc]
              exact ⟨⟨hy1, by omega⟩, hy_eb⟩
            refine ⟨.inl (.inr (isoRem.symm ⟨y, hy_rem⟩)), trivial, ?_⟩
            change (isoRem (isoRem.symm ⟨y, hy_rem⟩)).val = y
            rw [isoRem.apply_symm_apply]
  · rcases starUnion_adj_iff.mp huv with ⟨i, rfl, rfl⟩ | ⟨i, rfl, rfl⟩
    · have he_eq : (⟨s(.inl (.inl ()), .inl (.inr i)), huv⟩ : (starUnion n l).edgeSet) = eE i :=
        Subtype.ext (by simp [eE])
      have hi := i.isLt
      change (2 * n + l + 1) + (n + l + 1 + i.val) +
        (n + l - k - (eE.symm ⟨s(.inl (.inl ()), .inl (.inr i)), huv⟩).val) =
        4 * n + 3 * l + 2 - k
      rw [he_eq, eE.symm_apply_apply]; omega
    · have he_eq : (⟨s(.inl (.inr i), .inl (.inl ())), huv⟩ : (starUnion n l).edgeSet) = eE i :=
        Subtype.ext (by simp [eE, Sym2.eq_swap])
      have hi := i.isLt
      change (n + l + 1 + i.val) + (2 * n + l + 1) +
        (n + l - k - (eE.symm ⟨s(.inl (.inr i), .inl (.inl ())), huv⟩).val) =
        4 * n + 3 * l + 2 - k
      rw [he_eq, eE.symm_apply_apply]; omega

/-- Complementary low-valence family $\overline{f_k}$ ($0 \le k \le l$) on `starUnion n l`: for
`1 ≤ n` and `k ≤ l`, `starUnion n l` admits an edge-magic labeling of valence `2 * n + 4 + k`. -/
theorem low_valence_edgeMagicLabeling_starUnion {n l k : ℕ} (hn : 1 ≤ n) (hk : k ≤ l) :
    ∃ f : ((Unit ⊕ Fin n) ⊕ Fin l) ⊕ (starUnion n l).edgeSet → ℕ,
      (starUnion n l).IsEdgeMagicLabeling f (2 * n + 4 + k) := by
  have hne := nonempty_edgeSet_starUnion hn l
  obtain ⟨f, hf⟩ := high_valence_edgeMagicLabeling_starUnion hn hk
  have hfc := hf.compl hne
  rw [card_starUnion, ncard_edgeSet_starUnion] at hfc
  refine ⟨(starUnion n l).complEdgeMagicLabeling f, ?_⟩
  convert hfc using 1; omega

/-- Exact edge-magic interval of $K_{1, n} \cup lK_1$: for `1 ≤ n`,
$\lambda_{K_{1, n} \cup lK_1} = [2n + 4, 4n + 3l + 2]$. -/
theorem edgeMagicInterval_starUnion_eq_Icc {n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    (starUnion n l).edgeMagicInterval = Set.Icc (2 * n + 4) (4 * n + 3 * l + 2) := by
  let G := starUnion n l
  have hne := nonempty_edgeSet_starUnion hn l
  obtain ⟨f_lo, hf_lo⟩ := low_valence_edgeMagicLabeling_starUnion (l := l) (k := 0) hn
    (Nat.zero_le l)
  obtain ⟨f_hi, hf_hi⟩ := high_valence_edgeMagicLabeling_starUnion (l := l) (k := 0) hn
    (Nat.zero_le l)
  rw [Nat.add_zero] at hf_lo
  rw [Nat.sub_zero] at hf_hi
  have hlo_mem : 2 * n + 4 ∈ G.edgeMagicInterval := hf_lo.valence_mem_interval hne
  have hhi_mem : 4 * n + 3 * l + 2 ∈ G.edgeMagicInterval := hf_hi.valence_mem_interval hne
  refine Set.Subset.antisymm ?_ fun k ⟨hk1, hk2⟩ ↦ ?_
  · have hcand_lo : ∀ r ∈ G.edgeMagicValenceCandidates, (2 * n + 4 : ℚ) ≤ r := by
      intro r hr
      rcases (G.mem_edgeMagicValenceCandidates_iff r).mp hr with ⟨-, g, hg, rfl⟩
      classical
      have : Fintype G.edgeSet := Fintype.ofFinite _
      rw [ncard_edgeSet_starUnion, G.edgeLabelSum_eq_sum]
      have hdeg_sum : ∑ u : (Unit ⊕ Fin n) ⊕ Fin l, (G.neighborSet u).ncard * g (.inl u) =
          n * g (.inl (.inl (.inl ()))) + ∑ i : Fin n, g (.inl (.inl (.inr i))) := by
        have hunit : (default : Unit) = () := rfl
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, hunit,
          degree_center_starUnion]
        have hl : ∑ i : Fin n, (G.neighborSet (.inl (.inr i))).ncard * g (.inl (.inl (.inr i))) =
            ∑ i : Fin n, g (.inl (.inl (.inr i))) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [degree_leaf_starUnion, one_mul]
        have hz : ∑ j : Fin l, (G.neighborSet (.inr j)).ncard * g (.inl (.inr j)) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by rw [degree_isolated_starUnion, zero_mul]
        rw [hl, hz, add_zero]
      let emb : (Unit ⊕ Fin n) ⊕ G.edgeSet → ((Unit ⊕ Fin n) ⊕ Fin l) ⊕ G.edgeSet :=
        Sum.elim (fun x ↦ .inl (.inl x)) Sum.inr
      have hemb_inj : Function.Injective emb := by
        rintro (x₁ | e₁) (x₂ | e₂) h
        · exact congrArg Sum.inl (Sum.inl_injective (Sum.inl_injective h))
        · nomatch h
        · nomatch h
        · exact congrArg Sum.inr (Sum.inr_injective h)
      have h_inj : Function.Injective (fun z ↦ g (emb z)) :=
        fun z₁ z₂ h ↦ hemb_inj (hg.injOn trivial trivial h)
      have hcard_e : Fintype.card G.edgeSet = n := by
        rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ncard_edgeSet_starUnion]
      have hlow : ∀ T : Finset ℕ, (∀ y ∈ T, 1 ≤ y) → T.card * (T.card + 1) ≤ 2 * ∑ y ∈ T, y := by
        intro T; refine Finset.induction_on_max T (by simp) ?_
        intro a s hmax ih hs_all
        have ha_not : a ∉ s := fun hm ↦ lt_irrefl a (hmax a hm)
        have hs_pos : ∀ y ∈ s, 1 ≤ y := fun y hy ↦ hs_all y (Finset.mem_insert_of_mem hy)
        have hih := ih hs_pos
        have hcard_le : s.card ≤ a - 1 :=
          (Finset.card_le_card (s := s) (t := Finset.Icc 1 (a - 1)) fun y hy ↦ by
            have := hmax y hy; have := hs_pos y hy; rw [Finset.mem_Icc]; omega).trans
            (by rw [Nat.card_Icc]; omega)
        have ha1 : 1 ≤ a := hs_all a (Finset.mem_insert_self a s)
        have hcard_a : s.card + 1 ≤ a := by omega
        rw [Finset.card_insert_of_notMem ha_not, Finset.sum_insert ha_not]; nlinarith
      have hb := hlow (Finset.univ.image fun z ↦ g (emb z)) (fun y hy ↦ by
        obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hy
        exact (hg.mapsTo (x := emb z) trivial).1)
      rw [Finset.card_image_of_injective _ h_inj, Finset.card_univ, Fintype.card_sum,
        Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, hcard_e,
        Finset.sum_image fun _ _ _ _ h ↦ h_inj h] at hb
      have hunit : (default : Unit) = () := rfl
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, hunit] at hb
      have hc1 : 1 ≤ g (.inl (.inl (.inl ()))) :=
        (hg.mapsTo (x := .inl (.inl (.inl ()))) trivial).1
      have hnum_lo : n * (2 * n + 4) ≤
          ∑ u : (Unit ⊕ Fin n) ⊕ Fin l, (G.neighborSet u).ncard * g (.inl u) +
            ∑ e : G.edgeSet, g (.inr e) := by
        rw [hdeg_sum]
        dsimp [emb] at hb
        nlinarith
      have hn_pos : (0 : ℚ) < n := by exact_mod_cast hn
      rw [le_div_iff₀ hn_pos]
      have hq : ((n * (2 * n + 4) : ℕ) : ℚ) ≤
          ((∑ u : (Unit ⊕ Fin n) ⊕ Fin l, (G.neighborSet u).ncard * g (.inl u) +
            ∑ e : G.edgeSet, g (.inr e) : ℕ) : ℚ) := Nat.cast_le.mpr hnum_lo
      push_cast at hq ⊢; linarith
    intro k hk
    obtain ⟨⟨r₁, hr₁, h₁⟩, ⟨r₂, hr₂, h₂⟩⟩ := (G.mem_edgeMagicInterval_iff k).mp hk
    have hk_lo : 2 * n + 4 ≤ k := by
      have hq : (2 * n + 4 : ℚ) ≤ k := (hcand_lo r₁ hr₁).trans h₁
      exact_mod_cast hq
    have hr₂_refl := G.sub_mem_edgeMagicValenceCandidates hr₂
    rw [card_starUnion, ncard_edgeSet_starUnion] at hr₂_refl
    have hrefl_lo := hcand_lo _ hr₂_refl
    have hk_hi_q : (k : ℚ) ≤ 4 * n + 3 * l + 2 := by
      push_cast at hrefl_lo ⊢; linarith
    exact ⟨hk_lo, by exact_mod_cast hk_hi_q⟩
  · obtain ⟨⟨r₁, hr₁, h₁⟩, -⟩ := (G.mem_edgeMagicInterval_iff _).mp hlo_mem
    obtain ⟨-, ⟨r₂, hr₂, h₂⟩⟩ := (G.mem_edgeMagicInterval_iff _).mp hhi_mem
    exact (G.mem_edgeMagicInterval_iff k).mpr
      ⟨⟨r₁, hr₁, h₁.trans (Nat.cast_le.mpr hk1)⟩, ⟨r₂, hr₂, (Nat.cast_le.mpr hk2).trans h₂⟩⟩

/-- Concrete witness separating the super edge-magic interval $I_G$ from the total edge-magic
interval $\lambda_G$ on `starUnion 1 1` and `starUnion 2 1`: `starUnion 1 1` ($K_{1, 1} \cup K_1$)
is perfect super edge-magic with $I_G = \sigma_G = [7, 9]$ whereas $\lambda_G = [6, 9]$
(`6 ∉ \sigma_G`), and `starUnion 2 1` ($K_{1, 2} \cup K_1$) has $\lambda_G = [8, 13]$ exceeding
$3 \cdot 2 + 3 \cdot 1 + 3 = 12$. -/
theorem counterexample_starUnion_one_one_max_valence :
    (starUnion 1 1).IsPerfectSuperEdgeMagic ∧
    (starUnion 1 1).superEdgeMagicValences = Set.Icc 7 9 ∧
    (starUnion 1 1).edgeMagicInterval = Set.Icc 6 9 ∧
    6 ∉ (starUnion 1 1).superEdgeMagicValences ∧
    (starUnion 2 1).edgeMagicInterval = Set.Icc 8 13 ∧
    13 ∉ Set.Icc (2 * 2 + 4) (3 * 2 + 3 * 1 + 3) := by
  have hp11 : (starUnion 1 1).IsPerfectSuperEdgeMagic :=
    (isPerfectSuperEdgeMagic_starUnion_iff le_rfl 1).mpr (by omega)
  have hI11 := superEdgeMagicInterval_starUnion_eq_Icc (n := 1) le_rfl 1
  have hsig11 : (starUnion 1 1).superEdgeMagicValences = Set.Icc 7 9 :=
    hp11.valences_eq_interval.trans hI11
  have hlam11 := edgeMagicInterval_starUnion_eq_Icc (n := 1) le_rfl 1
  have hlam21 := edgeMagicInterval_starUnion_eq_Icc (n := 2) (by omega) 1
  refine ⟨hp11, hsig11, hlam11, ?_, hlam21, by decide⟩
  rw [hsig11]; decide

/-- For every `1 ≤ n` and every `l ≥ n - 1`, `starUnion n l` ($K_{1, n} \cup lK_1$) is perfect
edge-magic: every valence in $\lambda_{K_{1, n} \cup lK_1} = [2n + 4, 4n + 3l + 2]$ is realized by
combining the complementary low-valence family $[2n + 4, 2n + l + 4]$, the super edge-magic
valences $[2n + l + 4, 3n + 3l + 3]$, and the high-valence family $[4n + 2l + 2, 4n + 3l + 2]$. -/
theorem isPerfectEdgeMagic_starUnion_of_le {n l : ℕ} (hn : 1 ≤ n) (hl : n - 1 ≤ l) :
    (starUnion n l).IsPerfectEdgeMagic := by
  let G := starUnion n l
  have hne := nonempty_edgeSet_starUnion hn l
  obtain ⟨f₀, hf₀⟩ := low_valence_edgeMagicLabeling_starUnion (l := l) (k := 0) hn
    (Nat.zero_le l)
  refine (G.isPerfectEdgeMagic_iff_forall_mem_interval).mpr
    ⟨hne, G.isEdgeMagic_iff.mpr ⟨f₀, _, hf₀⟩, ?_⟩
  rw [edgeMagicInterval_starUnion_eq_Icc hn l]
  intro val ⟨hlo, hhi⟩
  by_cases h1 : val ≤ 2 * n + l + 4
  · obtain ⟨f, hf⟩ := low_valence_edgeMagicLabeling_starUnion (n := n) (l := l)
      (k := val - (2 * n + 4)) hn (by omega)
    exact ⟨f, by convert hf using 1; omega⟩
  · by_cases h2 : val ≤ 3 * n + 3 * l + 3
    · have hp_sem : G.IsPerfectSuperEdgeMagic :=
        (isPerfectSuperEdgeMagic_starUnion_iff hn l).mpr (by omega)
      have hmem_I : val ∈ G.superEdgeMagicInterval := by
        rw [superEdgeMagicInterval_starUnion_eq_Icc hn l, Set.mem_Icc]
        omega
      rw [← hp_sem.valences_eq_interval] at hmem_I
      obtain ⟨-, f, hf⟩ := (G.mem_superEdgeMagicValences_iff val).mp hmem_I
      exact ⟨f, hf.toIsEdgeMagicLabeling⟩
    · obtain ⟨f, hf⟩ := high_valence_edgeMagicLabeling_starUnion (n := n) (l := l)
        (k := 4 * n + 3 * l + 2 - val) hn (by omega)
      exact ⟨f, by convert hf using 1; omega⟩

/-- Upper bound $\mu_p(K_{1, n}) \le n - 1$ for every `1 ≤ n`. -/
theorem perfectEdgeMagicDeficiency_star_le {n : ℕ} (hn : 1 ≤ n) :
    perfectEdgeMagicDeficiency (completeBipartiteGraph Unit (Fin n)) ≤ (n - 1 : ℕ) :=
  perfectEdgeMagicDeficiency_le_of_isPerfectEdgeMagic
    (isPerfectEdgeMagic_starUnion_of_le hn le_rfl)

/-- Finiteness of the perfect edge-magic deficiency of stars: for every positive integer `n`,
$\mu_p(K_{1, n}) < +\infty$. -/
theorem perfectEdgeMagicDeficiency_star_lt_top {n : ℕ} (hn : 1 ≤ n) :
    perfectEdgeMagicDeficiency (completeBipartiteGraph Unit (Fin n)) < ⊤ :=
  lt_of_le_of_lt (perfectEdgeMagicDeficiency_star_le hn) (ENat.natCast_lt_top (n - 1))

end StarEdgeMagicInterval

/-! ### 2. Star Valence Families $(K_{1, 2}, K_{1, 3}, \dots)$ -/

section StarValenceFamilies

private def starUnionZeroIso (n : ℕ) :
    starUnion n 0 ≃g completeBipartiteGraph Unit (Fin n) where
  toEquiv := Equiv.sumEmpty (Unit ⊕ Fin n) (Fin 0)
  map_rel_iff' := by
    rintro (u | j) (v | j')
    · exact Iff.rfl
    · exact Fin.elim0 j'
    · exact Fin.elim0 j
    · exact Fin.elim0 j

private lemma sum_Icc_one_eq_mul (m : ℕ) :
    2 * ∑ i ∈ Finset.Icc 1 m, i = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m' ih =>
    have hsplit : Finset.Icc 1 (m' + 1) = insert (m' + 1) (Finset.Icc 1 m') := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m' + 1 ∉ Finset.Icc 1 m' := by simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnot, mul_add, ih]; ring

/-- For `1 ≤ n`, the realized edge-magic valence set of the star $K_{1, n}$ is
`{2 * n + 4, 3 * n + 3, 4 * n + 2}`. -/
theorem edgeMagicValences_star_eq {n : ℕ} (hn : 1 ≤ n) :
    (completeBipartiteGraph Unit (Fin n)).edgeMagicValences =
      {2 * n + 4, 3 * n + 3, 4 * n + 2} := by
  rw [← (starUnionZeroIso n).edgeMagicValences_eq]
  let G := starUnion n 0
  have hne := nonempty_edgeSet_starUnion hn 0
  obtain ⟨f_lo, hf_lo⟩ := low_valence_edgeMagicLabeling_starUnion (n := n) (l := 0) (k := 0) hn
    le_rfl
  obtain ⟨f_hi, hf_hi⟩ := high_valence_edgeMagicLabeling_starUnion (n := n) (l := 0) (k := 0) hn
    le_rfl
  rw [Nat.add_zero] at hf_lo
  have hf_hi' : G.IsEdgeMagicLabeling f_hi (4 * n + 2) := hf_hi
  have hmid_sem : 3 * n + 3 ∈ G.superEdgeMagicValences := by
    rw [superEdgeMagicValences_starUnion_eq_union hn 0]
    exact Or.inr (Set.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hmid_em : 3 * n + 3 ∈ G.edgeMagicValences :=
    G.superEdgeMagicValences_subset_edgeMagicValences hmid_sem
  ext k
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hk ↦ ?_, ?_⟩
  · obtain ⟨hkI, f, hf⟩ := (G.mem_edgeMagicValences_iff k).mp hk
    rw [edgeMagicInterval_starUnion_eq_Icc hn 0, Set.mem_Icc] at hkI
    classical
    have : Fintype G.edgeSet := Fintype.ofFinite _
    have hid := hf.ncard_edgeSet_mul_valence_eq
    rw [ncard_edgeSet_starUnion, G.edgeLabelSum_eq_sum] at hid
    have hdeg_sum : ∑ u : (Unit ⊕ Fin n) ⊕ Fin 0, (G.neighborSet u).ncard * f (.inl u) =
        (n - 1) * f (.inl (.inl (.inl ()))) + ∑ u : (Unit ⊕ Fin n) ⊕ Fin 0, f (.inl u) := by
      have hunit : (default : Unit) = () := rfl
      have hl : ∑ i : Fin n, (G.neighborSet (.inl (.inr i))).ncard * f (.inl (.inl (.inr i))) =
          ∑ i : Fin n, f (.inl (.inl (.inr i))) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [degree_leaf_starUnion, one_mul]
      have hz1 : ∑ j : Fin 0, (G.neighborSet (.inr j)).ncard * f (.inl (.inr j)) = 0 := by simp
      have hz2 : ∑ j : Fin 0, f (.inl (.inr j)) = 0 := by simp
      have lhs_eq : ∑ u : (Unit ⊕ Fin n) ⊕ Fin 0, (G.neighborSet u).ncard * f (.inl u) =
          n * f (.inl (.inl (.inl ()))) + ∑ i : Fin n, f (.inl (.inl (.inr i))) := by
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit), hunit,
          degree_center_starUnion, hl, hz1, add_zero]
      have rhs_eq : ∑ u : (Unit ⊕ Fin n) ⊕ Fin 0, f (.inl u) =
          f (.inl (.inl (.inl ()))) + ∑ i : Fin n, f (.inl (.inl (.inr i))) := by
        rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit), hunit,
          hz2, add_zero]
      rw [lhs_eq, rhs_eq]
      have : n * f (.inl (.inl (.inl ()))) =
          (n - 1) * f (.inl (.inl (.inl ()))) + f (.inl (.inl (.inl ()))) := by
        have := Nat.sub_add_cancel hn
        calc n * f (.inl (.inl (.inl ())))
            = (n - 1 + 1) * f (.inl (.inl (.inl ()))) := by rw [this]
          _ = (n - 1) * f (.inl (.inl (.inl ()))) + f (.inl (.inl (.inl ()))) := by ring
      omega
    have hall : ∑ u : (Unit ⊕ Fin n) ⊕ Fin 0, f (.inl u) + ∑ e : G.edgeSet, f (.inr e) =
        ∑ i ∈ Finset.Icc 1 (2 * n + 1), i := by
      rw [← Fintype.sum_sum_type]
      refine Finset.sum_bij (fun x _ ↦ f x) (fun x _ ↦ ?_) (fun _ _ _ _ h ↦ hf.injective h)
        (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
      · have hm := hf.bijOn.mapsTo (x := x) trivial
        rw [card_starUnion, ncard_edgeSet_starUnion, Set.mem_Icc] at hm
        exact Finset.mem_Icc.mpr ⟨hm.1, by omega⟩
      · obtain ⟨x, _, hx⟩ := hf.surjOn
          (by rw [card_starUnion, ncard_edgeSet_starUnion]; exact ⟨(Finset.mem_Icc.mp hy).1,
            by have := (Finset.mem_Icc.mp hy).2; omega⟩)
        exact ⟨x, Finset.mem_univ x, hx⟩
    have hsum_val : ∑ i ∈ Finset.Icc 1 (2 * n + 1), i = (2 * n + 1) * (n + 1) := by
      have h2 := sum_Icc_one_eq_mul (2 * n + 1)
      have hprod : (2 * n + 1) * (2 * n + 1 + 1) = 2 * ((2 * n + 1) * (n + 1)) := by ring
      omega
    set c := f (.inl (.inl (.inl ())))
    have hc1 : 1 ≤ c := hf.one_le (.inl (.inl (.inl ())))
    have hc2 : c ≤ 2 * n + 1 := by
      have hm := hf.le_card_add_ncard (.inl (.inl (.inl ())))
      rw [card_starUnion, ncard_edgeSet_starUnion] at hm; omega
    have heq_mul : n * k = (n - 1) * c + (2 * n + 1) * (n + 1) := by
      rw [hdeg_sum] at hid; omega
    have hnc : (n - 1) * c + c = n * c := by
      have hsub := Nat.sub_add_cancel hn
      calc (n - 1) * c + c = (n - 1 + 1) * c := by ring
        _ = n * c := by rw [hsub]
    have hlin : n * k + c = n * (2 * n + 3 + c) + 1 := by
      calc n * k + c = (n - 1) * c + (2 * n + 1) * (n + 1) + c := by rw [heq_mul]
        _ = ((n - 1) * c + c) + (2 * n + 1) * (n + 1) := by ring
        _ = n * c + (2 * n + 1) * (n + 1) := by rw [hnc]
        _ = n * (2 * n + 3 + c) + 1 := by ring
    have hk_le : k ≤ 2 * n + 3 + c :=
      Nat.le_of_mul_le_mul_left (by omega : n * k ≤ n * (2 * n + 3 + c)) (by omega)
    let q := 2 * n + 3 + c - k
    have hk_add : k + q = 2 * n + 3 + c := Nat.add_sub_of_le hk_le
    have hmq : n * q + 1 = c := by
      have hmul : n * (2 * n + 3 + c) = n * k + n * q := by rw [← hk_add, mul_add]
      omega
    have hq_le : q ≤ 2 :=
      Nat.le_of_mul_le_mul_left (by omega : n * q ≤ n * 2) (by omega)
    interval_cases q <;> [exact Or.inl (by omega); exact Or.inr (Or.inl (by omega));
      exact Or.inr (Or.inr (by omega))]
  · rintro (rfl | rfl | rfl)
    · exact hf_lo.valence_mem_valences hne
    · exact hmid_em
    · exact hf_hi'.valence_mem_valences hne

/-- The star sequence $n \mapsto K_{1, n + 2}$ (`completeBipartiteGraph Unit (Fin (n + 2))`) is an
$\mathfrak{F}^2$-family: each $K_{1, n + 2}$ admits exactly $2$ super edge-magic valences and
$|I_{K_{1, n + 2}}| = n + 2 \to +\infty$. -/
theorem star_isSuperEdgeMagicValenceFamily_two :
    IsSuperEdgeMagicValenceFamily (fun n ↦ completeBipartiteGraph Unit (Fin (n + 2))) 2 := by
  refine isSuperEdgeMagicValenceFamily_iff.mpr ⟨fun n ↦ ?_, fun n ↦ ?_, ?_⟩
  · exact ⟨s(.inl (), .inr ⟨0, by omega⟩), by simp [completeBipartiteGraph]⟩
  · rw [← (starUnionZeroIso (n + 2)).superEdgeMagicValences_eq,
      superEdgeMagicValences_starUnion_eq_union (by omega) 0]
    have hset : Set.Icc (2 * (n + 2) + 0 + 4) (2 * (n + 2) + 3 * 0 + 4) ∪
        Set.Icc (3 * (n + 2) + 0 + 3) (3 * (n + 2) + 3 * 0 + 3) =
        ({2 * n + 8, 3 * n + 9} : Set ℕ) := by
      ext x; simp only [Set.mem_union, Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
    rw [hset, Set.ncard_pair (by omega)]
  · have hcard : (fun n ↦ (completeBipartiteGraph Unit (Fin (n + 2))).superEdgeMagicInterval.ncard)
        = fun n ↦ n + 2 := by
      funext n
      rw [← (starUnionZeroIso (n + 2)).superEdgeMagicInterval_eq,
        superEdgeMagicInterval_starUnion_eq_Icc (by omega) 0, Set.ncard_Icc_nat]
      omega
    rw [hcard]
    exact Filter.tendsto_add_atTop_nat 2

/-- The star sequence $n \mapsto K_{1, n + 2}$ (`completeBipartiteGraph Unit (Fin (n + 2))`) is an
$\mathfrak{E}^3$-family: each $K_{1, n + 2}$ admits exactly $3$ edge-magic valences and
$|\lambda_{K_{1, n + 2}}| = 2n + 3 \to +\infty$. -/
theorem star_isEdgeMagicValenceFamily_three :
    IsEdgeMagicValenceFamily (fun n ↦ completeBipartiteGraph Unit (Fin (n + 2))) 3 := by
  refine isEdgeMagicValenceFamily_iff.mpr ⟨fun n ↦ ?_, fun n ↦ ?_, ?_⟩
  · exact ⟨s(.inl (), .inr ⟨0, by omega⟩), by simp [completeBipartiteGraph]⟩
  · rw [edgeMagicValences_star_eq (by omega)]
    rw [Set.ncard_insert_of_notMem, Set.ncard_pair (by omega)]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
  · have hcard : (fun n ↦ (completeBipartiteGraph Unit (Fin (n + 2))).edgeMagicInterval.ncard) =
        fun n ↦ 2 * n + 3 := by
      funext n
      rw [← (starUnionZeroIso (n + 2)).edgeMagicInterval_eq,
        edgeMagicInterval_starUnion_eq_Icc (by omega) 0, Set.ncard_Icc_nat]
      omega
    rw [hcard]
    exact Filter.tendsto_atTop_mono (fun n ↦ by omega : ∀ n, n ≤ 2 * n + 3) Filter.tendsto_id

end StarValenceFamilies

/-! ### 3. $C_3$ vs. $C_3 \sqcup K_1$ and Strong Perfect Super Edge-Magic Deficiency -/

section CycleThreeSeparation

private lemma bijOn_of_inj_mapsTo {α : Type*} [Fintype α] {m : ℕ} (hcard : Fintype.card α = m)
    {h : α → ℕ} (hinj : Function.Injective h) (hmem : ∀ x, h x ∈ Set.Icc 1 m) :
    Set.BijOn h Set.univ (Set.Icc 1 m) := by
  have hmaps : Set.MapsTo h Set.univ (Set.Icc 1 m) := fun x _ ↦ hmem x
  have hinjOn : Set.InjOn h Set.univ := Set.injOn_univ.mpr hinj
  have hc : (Set.Icc 1 m).ncard ≤ (h '' Set.univ).ncard := by
    rw [hinjOn.ncard_image, Set.ncard_univ, Nat.card_eq_fintype_card, hcard, Set.ncard_Icc_nat]
    omega
  exact ⟨hmaps, hinjOn,
    (Set.eq_of_subset_of_ncard_le hmaps.image_subset hc (Set.finite_Icc _ _)).symm.subset⟩

/-- The 3-cycle `cycleGraph 3` has super edge-magic interval `[9, 9]`, is perfect super
edge-magic, and satisfies $\mu_p^s(C_3) = 0$. -/
theorem cycleThree_perfectSuperEdgeMagic :
    (cycleGraph 3).superEdgeMagicInterval = Set.Icc 9 9 ∧
    (cycleGraph 3).IsPerfectSuperEdgeMagic ∧
    perfectSuperEdgeMagicDeficiency (cycleGraph 3) = 0 := by
  rw [cycleGraph_three_eq_top]
  obtain ⟨-, hI, -, -, -, hpsem, -, -, -⟩ := top_fin3_edgeMagic_witness
  have hI9 : ({9} : Set ℕ) = Set.Icc 9 9 := by ext x; simp
  exact ⟨hI.trans hI9, hpsem, perfectSuperEdgeMagicDeficiency_eq_zero_iff.mpr hpsem⟩

private lemma top_fin3_sum_bot_fin1_not_perfect :
    let H : SimpleGraph (Fin 3 ⊕ Fin 1) := (⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin 1))
    H.superEdgeMagicInterval = Set.Icc 10 12 ∧
    H.superEdgeMagicValences = {10, 12} ∧
    11 ∉ H.superEdgeMagicValences ∧
    ¬ H.IsPerfectSuperEdgeMagic ∧
    (2 : ℕ∞) ≤ strongPerfectSuperEdgeMagicDeficiency (⊤ : SimpleGraph (Fin 3)) := by
  intro H
  let C3 : SimpleGraph (Fin 3) := ⊤
  have hne : H.edgeSet.Nonempty := ⟨s(.inl 0, .inl 1), by simp [H]⟩
  have hq : H.edgeSet.ncard = 3 := by
    have : IsEmpty (⊥ : SimpleGraph (Fin 1)).edgeSet :=
      ⟨fun ⟨e, he⟩ ↦ by induction e using Sym2.ind with | _ _ _ => exact he⟩
    have hc : H.edgeSet.ncard = C3.edgeSet.ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact Nat.card_congr (edgeSetSumEquiv.trans (Equiv.sumEmpty _ _))
    have hce := Set.ncard_coe_finset C3.edgeFinset
    rw [coe_edgeFinset] at hce
    rw [hc, hce]; decide
  have hdeg_inl : ∀ u : Fin 3, (H.neighborSet (.inl u)).ncard = 2 := fun u ↦ by
    have heq : H.neighborSet (.inl u) = Sum.inl '' C3.neighborSet u := by
      ext x; cases x with
      | inl v => simp [H, C3, eq_comm]
      | inr i => simp [H]
    rw [heq, Set.ncard_image_of_injective _ Sum.inl_injective, C3.ncard_neighborSet]
    fin_cases u <;> decide
  have hdeg_inr : ∀ i : Fin 1, (H.neighborSet (.inr i)).ncard = 0 := fun i ↦ by
    have : H.neighborSet (.inr i) = ∅ := by ext x; cases x <;> simp [H]
    rw [this, Set.ncard_empty]
  have hsum_e : ∑ i ∈ Finset.Icc (Fintype.card (Fin 3 ⊕ Fin 1) + 1)
      (Fintype.card (Fin 3 ⊕ Fin 1) + H.edgeSet.ncard), i = 18 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hq]; decide
  have hS_bounds : ∀ r ∈ H.superEdgeMagicValenceCandidates, (10 : ℚ) ≤ r ∧ r ≤ 12 := by
    intro r hr
    rcases (H.mem_superEdgeMagicValenceCandidates_iff r).mp hr with ⟨-, g, hg, rfl⟩
    have hinj : ∀ a b : Fin 3, a ≠ b → g (.inl a) ≠ g (.inl b) := fun a b hab h ↦
      hab (Sum.inl_injective (hg.injOn trivial trivial h))
    obtain ⟨h0a, h0b⟩ := hg.mapsTo (x := .inl (0 : Fin 3)) trivial
    obtain ⟨h1a, h1b⟩ := hg.mapsTo (x := .inl (1 : Fin 3)) trivial
    obtain ⟨h2a, h2b⟩ := hg.mapsTo (x := .inl (2 : Fin 3)) trivial
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h0b h1b h2b
    have h01 := hinj 0 1 (by decide)
    have h02 := hinj 0 2 (by decide)
    have h12 := hinj 1 2 (by decide)
    have hsum_v : ∑ u : Fin 3 ⊕ Fin 1, (H.neighborSet u).ncard * g u =
        2 * (g (.inl 0) + g (.inl 1) + g (.inl 2)) := by
      rw [Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_one,
        hdeg_inl 0, hdeg_inl 1, hdeg_inl 2, hdeg_inr 0]
      ring
    rw [hsum_v, hsum_e, hq]
    have hlo : 6 ≤ g (.inl 0) + g (.inl 1) + g (.inl 2) := by omega
    have hhi : g (.inl 0) + g (.inl 1) + g (.inl 2) ≤ 9 := by omega
    constructor <;> [exact (le_div_iff₀ (by norm_num)).mpr (by exact_mod_cast (by omega : 30 ≤ _));
      exact (div_le_iff₀ (by norm_num)).mpr (by exact_mod_cast (by omega : _ ≤ 36))]
  let g10 : Fin 3 ⊕ Fin 1 → ℕ := Sum.elim (fun i ↦ i.val + 1) (fun _ ↦ 4)
  have hg10 : Set.BijOn g10 Set.univ (Set.Icc 1 (Fintype.card (Fin 3 ⊕ Fin 1))) := by
    refine bijOn_of_inj_mapsTo rfl ?_ ?_
    · rintro (i | j) (i' | j') h
      · apply congrArg Sum.inl; dsimp [g10] at h; exact Fin.ext (by omega)
      · dsimp [g10] at h; have := i.isLt; omega
      · dsimp [g10] at h; have := i'.isLt; omega
      · exact congrArg Sum.inr (Subsingleton.elim j j')
    · rintro (i | j) <;>
        (rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; first
          | (fin_cases i <;> decide) | (fin_cases j; decide))
  have hsums10 : H.inducedEdgeSums g10 = Set.Icc 3 (3 + H.edgeSet.ncard - 1) := by
    rw [hq]; ext s; simp only [mem_inducedEdgeSums_iff, Set.mem_Icc]
    refine ⟨?_, fun ⟨hs1, hs2⟩ ↦ ?_⟩
    · rintro ⟨a, b, hab, rfl⟩
      rcases a with i | j <;> rcases b with i' | j'
      · have hij : i ≠ i' := by simpa [H, C3] using hab
        fin_cases i <;> fin_cases i' <;> first | exact (hij rfl).elim | (dsimp [g10]; omega)
      all_goals simp [H] at hab
    · interval_cases s
      · exact ⟨.inl 0, .inl 1, by simp [H], rfl⟩
      · exact ⟨.inl 0, .inl 2, by simp [H], rfl⟩
      · exact ⟨.inl 1, .inl 2, by simp [H], rfl⟩
  obtain ⟨F10, ⟨-, hF10⟩, -⟩ :=
    H.exists_isSuperEdgeMagicLabeling_of_inducedEdgeSums_eq_Icc hne hg10 hsums10
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hq] at hF10
  have hF12 := hF10.compl hne
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hq] at hF12
  have h10S : (10 : ℚ) ∈ H.superEdgeMagicValenceCandidates := hF10.valence_mem_candidates hne
  have h12S : (12 : ℚ) ∈ H.superEdgeMagicValenceCandidates := hF12.valence_mem_candidates hne
  have hI : H.superEdgeMagicInterval = Set.Icc 10 12 := by
    ext k; simp only [mem_superEdgeMagicInterval_iff, Set.mem_Icc]
    constructor
    · rintro ⟨⟨r₁, hr₁, h₁⟩, ⟨r₂, hr₂, h₂⟩⟩
      exact ⟨by exact_mod_cast (hS_bounds r₁ hr₁).1.trans h₁,
        by exact_mod_cast h₂.trans (hS_bounds r₂ hr₂).2⟩
    · rintro ⟨hk1, hk2⟩
      exact ⟨⟨10, h10S, by exact_mod_cast hk1⟩, ⟨12, h12S, by exact_mod_cast hk2⟩⟩
  have h11_not : 11 ∉ H.superEdgeMagicValences := by
    intro h11
    rcases (H.mem_superEdgeMagicValences_iff 11).mp h11 with ⟨-, f, hf⟩
    have hid := hf.ncard_edgeSet_mul_valence_eq
    rw [hsum_e, hq, Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_one,
      hdeg_inl 0, hdeg_inl 1, hdeg_inl 2, hdeg_inr 0] at hid
    have hsum7 : f (.inl (.inl 0)) + f (.inl (.inl 1)) + f (.inl (.inl 2)) = 7 := by omega
    have htot_v : f (.inl (.inl 0)) + f (.inl (.inl 1)) + f (.inl (.inl 2)) +
        f (.inl (.inr 0)) = 10 := by
      have hfin : ∑ x : Fin 3 ⊕ Fin 1, f (.inl x) = ∑ i ∈ Finset.Icc 1 4, i := by
        refine Finset.sum_bij (fun x _ ↦ f (.inl x)) (fun x _ ↦ ?_) (fun x₁ _ x₂ _ h ↦ ?_)
          (fun y hy ↦ ?_) (fun _ _ ↦ rfl)
        · exact Finset.mem_Icc.mpr (hf.bijOn_vertex.mapsTo (x := x) trivial)
        · exact hf.bijOn_vertex.injOn trivial trivial h
        · obtain ⟨x, _, hx⟩ := hf.bijOn_vertex.2.2 (Finset.mem_Icc.mp hy)
          exact ⟨x, Finset.mem_univ x, hx⟩
      rw [Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_one] at hfin
      have h10 : ∑ i ∈ Finset.Icc 1 4, i = 10 := by decide
      omega
    have hinr3 : f (.inl (.inr 0)) = 3 := by omega
    have hsums := hf.inducedEdgeSums_eq_Icc hne
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hq] at hsums
    have h4 : 4 ∈ H.inducedEdgeSums (f ∘ .inl) := hsums ▸ (show 4 ∈ Set.Icc 4 6 by decide)
    obtain ⟨a, b, hab, hsum4⟩ := (H.mem_inducedEdgeSums_iff _ 4).mp h4
    rcases a with u | i <;> rcases b with v | j
    · have huv : u ≠ v := by simpa [H, C3] using hab
      have hnu : f (.inl (.inl u)) ≠ 3 := fun h ↦
        Sum.inl_ne_inr (hf.bijOn_vertex.injOn trivial trivial (h.trans hinr3.symm))
      have hnv : f (.inl (.inl v)) ≠ 3 := fun h ↦
        Sum.inl_ne_inr (hf.bijOn_vertex.injOn trivial trivial (h.trans hinr3.symm))
      have hu1 := hf.one_le_vertex (.inl u)
      have hv1 := hf.one_le_vertex (.inl v)
      have hne_f : f (.inl (.inl u)) ≠ f (.inl (.inl v)) := fun h ↦
        huv (Sum.inl_injective (hf.bijOn_vertex.injOn trivial trivial h))
      change f (.inl (.inl u)) + f (.inl (.inl v)) = 4 at hsum4
      omega
    all_goals simp [H] at hab
  have hsig : H.superEdgeMagicValences = {10, 12} := by
    ext k; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hk ↦ ?_, ?_⟩
    · have hkI := H.superEdgeMagicValences_subset_superEdgeMagicInterval hk
      rw [hI, Set.mem_Icc] at hkI
      rcases hkI with ⟨hk1, hk2⟩
      interval_cases k
      · exact Or.inl rfl
      · exact (h11_not hk).elim
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact hF10.valence_mem_valences hne
      · exact hF12.valence_mem_valences hne
  have hnot_perf : ¬ H.IsPerfectSuperEdgeMagic := fun hp ↦
    h11_not (hp.valences_eq_interval ▸ (by rw [hI]; decide))
  have h2_le : (2 : ℕ∞) ≤ strongPerfectSuperEdgeMagicDeficiency C3 := by
    refine le_strongPerfectSuperEdgeMagicDeficiency_iff.mpr fun t ht ↦ ?_
    by_contra hlt
    have : t < 2 := Nat.cast_lt.mp (not_le.mp hlt)
    exact hnot_perf (ht 1 (by omega))
  exact ⟨hI, hsig, h11_not, hnot_perf, h2_le⟩

/-- The disjoint union `cycleGraph 3 ⊕g ⊥_{Fin 1}` ($C_3 \sqcup K_1$) has super edge-magic
interval `[10, 12]`, realized super edge-magic valence set `{10, 12}` omitting `11`, and is not
perfect super edge-magic, so $\mu_p^s(C_3) = 0 < 2 \le \widetilde{\mu}_p^s(C_3)$. -/
theorem cycleThree_union_isolated_not_perfectSuperEdgeMagic :
    let H : SimpleGraph (Fin 3 ⊕ Fin 1) := cycleGraph 3 ⊕g (⊥ : SimpleGraph (Fin 1))
    H.superEdgeMagicInterval = Set.Icc 10 12 ∧
    H.superEdgeMagicValences = {10, 12} ∧
    11 ∉ H.superEdgeMagicValences ∧
    ¬ H.IsPerfectSuperEdgeMagic ∧
    perfectSuperEdgeMagicDeficiency (cycleGraph 3) <
      strongPerfectSuperEdgeMagicDeficiency (cycleGraph 3) ∧
    (2 : ℕ∞) ≤ strongPerfectSuperEdgeMagicDeficiency (cycleGraph 3) := by
  intro H
  have hH : H = (⊤ : SimpleGraph (Fin 3)) ⊕g (⊥ : SimpleGraph (Fin 1)) := by
    dsimp [H]; rw [cycleGraph_three_eq_top]
  obtain ⟨hI, hsig, h11, hnot, h2⟩ := top_fin3_sum_bot_fin1_not_perfect
  have h0 : perfectSuperEdgeMagicDeficiency (cycleGraph 3) = 0 :=
    cycleThree_perfectSuperEdgeMagic.2.2
  have h2' : (2 : ℕ∞) ≤ strongPerfectSuperEdgeMagicDeficiency (cycleGraph 3) := by
    rwa [cycleGraph_three_eq_top]
  have hlt : perfectSuperEdgeMagicDeficiency (cycleGraph 3) <
      strongPerfectSuperEdgeMagicDeficiency (cycleGraph 3) := by
    rw [h0]; exact lt_of_lt_of_le (by decide : (0 : ℕ∞) < 2) h2'
  exact ⟨hH ▸ hI, hH ▸ hsig, hH ▸ h11, hH ▸ hnot, hlt, h2'⟩

/-- Adjoining isolated vertices does not preserve perfect super edge-magicness in general: there
exists a finite simple graph $G$ (`cycleGraph 3`) with $\mu_p^s(G) = 0$ such that $G \sqcup K_1$
is not perfect super edge-magic and $\mu_p^s(G) < \widetilde{\mu}_p^s(G)$. -/
theorem exists_perfectSuperEdgeMagic_lt_strong :
    ∃ G : SimpleGraph (Fin 3),
      G.IsPerfectSuperEdgeMagic ∧
      perfectSuperEdgeMagicDeficiency G = 0 ∧
      ¬ (G ⊕g (⊥ : SimpleGraph (Fin 1))).IsPerfectSuperEdgeMagic ∧
      perfectSuperEdgeMagicDeficiency G < strongPerfectSuperEdgeMagicDeficiency G := by
  refine ⟨cycleGraph 3, cycleThree_perfectSuperEdgeMagic.2.1,
    cycleThree_perfectSuperEdgeMagic.2.2, ?_, ?_⟩
  · exact cycleThree_union_isolated_not_perfectSuperEdgeMagic.2.2.2.1
  · exact cycleThree_union_isolated_not_perfectSuperEdgeMagic.2.2.2.2.1

end CycleThreeSeparation

end Papers.arxiv_2306_15986
