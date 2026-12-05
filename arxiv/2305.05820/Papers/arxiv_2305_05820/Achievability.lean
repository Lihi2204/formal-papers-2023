module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kel Levick, Ilan Shomorony, "Fundamental
   Limits of Multiple Sequence Reconstruction from Substrings", arXiv:2305.05820 (v1),
   https://arxiv.org/abs/2305.05820v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05820.SharedSubpaths

/-!
# Section IV.C — Union Bound over $\mathcal{E}_c$ and Achievability of Theorem 1

This module completes the formalization of Section IV (`main.tex` lines 646–671) of Kel Levick
and Ilan Shomorony, *Fundamental Limits of Multiple Sequence Reconstruction from Substrings*
(`arXiv:2305.05820v1`):

1. **Partner-coordinate counting and disjointness of start-node windows**:
   `card_filter_eq_partner_of_notMem`, `sourceProb_forall_mem_eq_partner_le`, `kmerCoordWindow`,
   and `disjoint_kmerCoordWindow_of_mem_sharedSubpathStarts`.
2. **Union bound over $\mathcal{E}_c$, Stirling factor, and Inner Bound of Theorem 1** (`main.tex`
   lines 646–671): `errorEventAtDistance`,
   `sourceProb_errorEventAtDistance_inter_compl_events_le_choose`,
   `sourceProb_errorEventAtDistance_inter_compl_events_le`, `errata_choose_four_two_gt_div_pow`,
   `sourceProb_errorEvent_inter_compl_events_le`,
   `tendsto_sourceProb_errorEvent_inter_compl_events_zero`, `isFeasiblePair_of_max_lt`, and
   `mem_feasibilityRegion_of_max_lt`.

## Main declarations

- `Papers.arxiv_2305_05820.card_filter_eq_partner_of_notMem`,
  `Papers.arxiv_2305_05820.sourceProb_forall_mem_eq_partner_le`
- `Papers.arxiv_2305_05820.kmerCoordWindow`,
  `Papers.arxiv_2305_05820.disjoint_kmerCoordWindow_of_mem_sharedSubpathStarts`
- `Papers.arxiv_2305_05820.windowPairSet`, `Papers.arxiv_2305_05820.IsDisjointWindowPairFamily`,
  `Papers.arxiv_2305_05820.sourceProb_forall_mem_windowPairFamily_le`
- `Papers.arxiv_2305_05820.errorEventAtDistance`,
  `Papers.arxiv_2305_05820.sourceProb_errorEventAtDistance_inter_compl_events_le_choose`,
  `Papers.arxiv_2305_05820.sourceProb_errorEventAtDistance_inter_compl_events_le`,
  `Papers.arxiv_2305_05820.errata_choose_four_two_gt_div_pow`
- `Papers.arxiv_2305_05820.sourceProb_errorEvent_inter_compl_events_le`,
  `Papers.arxiv_2305_05820.tendsto_sourceProb_errorEvent_inter_compl_events_zero`,
  `Papers.arxiv_2305_05820.isFeasiblePair_of_max_lt`,
  `Papers.arxiv_2305_05820.mem_feasibilityRegion_of_max_lt`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2305.05820v1`), Section IV
(lines 646–671) and Theorem 1 inner bound (lines 365–371, specifically line 368).

## Formalization Notes

`errata_choose_four_two_gt_div_pow` documents `README.md#formalization-notes` §2 (`main.tex` line
656): the bound
$\binom{m}{c} \le (m/c)^c$ omits the Stirling factor $e^c$ (at $m = 4, c = 2$, $6 > 4$).
-/

public section

namespace Papers.arxiv_2305_05820

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

/-! ### 1. Partner-coordinate counting and disjointness of start-node windows -/

/-- For any finite coordinate type `ι`, subset `I : Finset ι`, and partner map `φ : ι → ι` mapping
`I` into `Iᶜ` (`∀ p ∈ I, φ p ∉ I`), the number of Boolean assignments `f : ι → Bool` satisfying
`f p = f (φ p)` for all `p ∈ I` is `2 ^ (Fintype.card ι - I.card)`. -/
theorem card_filter_eq_partner_of_notMem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (I : Finset ι) (φ : ι → ι) (hφ : ∀ p ∈ I, φ p ∉ I) :
    (Finset.univ.filter fun f : ι → Bool ↦ ∀ p ∈ I, f p = f (φ p)).card =
      2 ^ (Fintype.card ι - I.card) := by
  let e : {f : ι → Bool // ∀ p ∈ I, f p = f (φ p)} ≃ ({p : ι // p ∉ I} → Bool) :=
    { toFun := fun f q ↦ f.1 q.1
      invFun := fun g ↦
        ⟨fun p ↦ if hp : p ∈ I then g ⟨φ p, hφ p hp⟩ else g ⟨p, hp⟩,
          fun p hp ↦ by simp [hp, hφ p hp]⟩
      left_inv := fun ⟨f, hf⟩ ↦ by
        ext p; dsimp; split_ifs with hp
        · exact (hf p hp).symm
        · rfl
      right_inv := fun g ↦ by ext ⟨q, hq⟩; simp [hq] }
  have hcard := Fintype.card_congr e
  rw [Fintype.card_of_subtype (Finset.univ.filter fun f : ι → Bool ↦ ∀ p ∈ I, f p = f (φ p))
    (by simp), Fintype.card_fun, Fintype.card_bool, Fintype.card_subtype_compl,
    Fintype.card_coe] at hcard
  exact hcard

/-- Bound on `sourceProb m n` for an event implying coordinate equalities `X p.1 p.2 =
X (φ p).1 (φ p).2` across a coordinate subset `I : Finset (Fin m × Fin n)` with partner map
`φ : Fin m × Fin n → Fin m × Fin n` satisfying `∀ p ∈ I, φ p ∉ I`. -/
theorem sourceProb_forall_mem_eq_partner_le {m n : ℕ} (I : Finset (Fin m × Fin n))
    (φ : Fin m × Fin n → Fin m × Fin n) (hφ : ∀ p ∈ I, φ p ∉ I) :
    sourceProb m n {X : SeqEnsemble m n | ∀ p ∈ I, X p.1 p.2 = X (φ p).1 (φ p).2} ≤
      ((2 : ℝ)⁻¹) ^ I.card := by
  classical
  rw [sourceProb_eq_card_div]; simp only [Set.mem_ofPred_eq]
  let ev : SeqEnsemble m n ≃ (Fin m × Fin n → Bool) := (Equiv.curry _ _ _).symm
  have hcard : (Finset.univ.filter fun X : SeqEnsemble m n ↦
      ∀ p ∈ I, X p.1 p.2 = X (φ p).1 (φ p).2).card = 2 ^ (m * n - I.card) := by
    have hbij : (Finset.univ.filter fun X : SeqEnsemble m n ↦
        ∀ p ∈ I, X p.1 p.2 = X (φ p).1 (φ p).2).card =
        (Finset.univ.filter fun f : Fin m × Fin n → Bool ↦ ∀ p ∈ I, f p = f (φ p)).card := by
      refine Finset.card_bij (fun X _ ↦ ev X) ?_ ?_ ?_
      · intro X hX; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX ⊢; exact hX
      · intro X₁ _ X₂ _ h; exact ev.injective h
      · intro f hf; refine ⟨ev.symm f, ?_, ev.apply_symm_apply f⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢; exact hf
    rw [hbij, card_filter_eq_partner_of_notMem I φ hφ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
  have hI_le : I.card ≤ m * n := by
    simpa [Fintype.card_prod, Fintype.card_fin] using Finset.card_le_univ I
  rw [hcard]; push_cast
  have hpow : (2 : ℝ) ^ (m * n) = (2 : ℝ) ^ (m * n - I.card) * (2 : ℝ) ^ I.card := by
    rw [← pow_add, Nat.sub_add_cancel hI_le]
  rw [hpow, inv_pow]
  have hpos : (2 : ℝ) ^ (m * n - I.card) ≠ 0 := by positivity
  exact le_of_eq (by field_simp [hpos])

/-- The $k$-coordinate window `{(i, a), (i, a + 1), ..., (i, a + k - 1)}` of sequence `i` starting
at `a`. -/
def kmerCoordWindow {m n : ℕ} (k : ℕ) (i : Fin m) (a : Fin (n + 1 - k)) :
    Finset (Fin m × Fin n) :=
  Finset.univ.filter fun p : Fin m × Fin n ↦
    p.1 = i ∧ a.val ≤ p.2.val ∧ p.2.val < a.val + k

@[simp, grind =]
theorem mem_kmerCoordWindow {m n k : ℕ} {i : Fin m} {a : Fin (n + 1 - k)} {p : Fin m × Fin n} :
    p ∈ kmerCoordWindow k i a ↔ p.1 = i ∧ a.val ≤ p.2.val ∧ p.2.val < a.val + k := by
  simp [kmerCoordWindow]

/-- When $k \le n$, every $k$-coordinate window `kmerCoordWindow k i a` has cardinality $k$. -/
theorem card_kmerCoordWindow {m n k : ℕ} (hkn : k ≤ n) (i : Fin m) (a : Fin (n + 1 - k)) :
    (kmerCoordWindow k i a).card = k := by
  have heq : kmerCoordWindow k i a =
      (Finset.univ : Finset (Fin k)).image fun t : Fin k ↦ (i, ⟨a.val + t.val, by omega⟩) := by
    ext ⟨j, r⟩
    simp only [mem_kmerCoordWindow, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
    refine ⟨fun ⟨hj, h1, h2⟩ ↦ ⟨⟨r.val - a.val, by omega⟩, hj.symm, by ext; dsimp; omega⟩, ?_⟩
    rintro ⟨t, rfl, hr⟩
    have hr' : a.val + t.val = r.val := congr_arg Fin.val hr
    exact ⟨rfl, by omega, by omega⟩
  rw [heq, Finset.card_image_of_injective _ (fun t₁ t₂ h ↦ by
    ext; have hv := congr_arg (fun p : Fin m × Fin n ↦ p.2.val) h; dsimp at hv; omega),
    Finset.card_fin]

private lemma exists_other_mem_diffIndexFinset_of_mem_diffSharedNodes {m n k : ℕ} (hkn : k ≤ n)
    {X X' : SeqEnsemble m n} (hA : X ∉ eventA m n k) (hC : X ∉ eventC m n k)
    {i : Fin m} {a : Fin (n + 1 - k)} (hshared : kmerAt k (X i) a ∈ diffSharedNodes k X X') :
    ∃ j ∈ diffIndexFinset X X', ∃ c : Fin (n + 1 - k),
      i ≠ j ∧ kmerAt k (X i) a = kmerAt k (X j) c := by
  rcases exists_two_mem_diffIndexFinset_of_mem_diffSharedNodes hkn hA hC hshared with
    ⟨i₁, i₂, a₁, a₂, hi₁, hi₂, hi12, h1, h2⟩
  by_cases hi : i = i₁
  · subst hi; exact ⟨i₂, hi₂, a₂, hi12, h2.symm⟩
  · exact ⟨i₁, hi₁, a₁, hi, h1.symm⟩

private lemma not_overlap_of_mem_sharedSubpathStarts {m n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {X X' : SeqEnsemble m n} (hA : X ∉ eventA m n k) (hB : X ∉ eventB m n k)
    (hC : X ∉ eventC m n k) {i : Fin m} (hi : i ∈ diffIndexFinset X X')
    {a b : Fin (n + 1 - k)} (hab : a.val < b.val) (hbk : b.val < a.val + k)
    (ha_start : kmerAt k (X i) a ∈ sharedSubpathStarts k X X')
    (hb_start : kmerAt k (X i) b ∈ sharedSubpathStarts k X X') : False := by
  obtain ⟨j, hj, c, hij, h1⟩ := exists_other_mem_diffIndexFinset_of_mem_diffSharedNodes hkn hA hC
    (sharedSubpathStarts_subset_diffSharedNodes X X' ha_start)
  obtain ⟨l, hl, d, hil, h2⟩ := exists_other_mem_diffIndexFinset_of_mem_diffSharedNodes hkn hA hC
    (sharedSubpathStarts_subset_diffSharedNodes X X' hb_start)
  have hnotB : ¬ (j ≠ l ∨ (j = l ∧ (d.val : ℤ) - (c.val : ℤ) ≠ (b.val : ℤ) - (a.val : ℤ))) :=
    fun hcond ↦ hB (mem_eventB.mpr
      ⟨i, j, l, a, b, c, d, hij, hil, h1, h2, by omega, by omega, hcond⟩)
  push Not at hnotB; obtain ⟨rfl, hdiff⟩ := hnotB
  have hd_eq : (d.val : ℤ) - (c.val : ℤ) = (b.val : ℤ) - (a.val : ℤ) := hdiff rfl
  have hprev : kmerAt k (X i) ⟨b.val - 1, by omega⟩ = kmerAt k (X j) ⟨d.val - 1, by omega⟩ := by
    ext r; simp only [kmerAt_apply]
    by_cases hr : r.val = 0
    · have ht0 := congr_fun h1 ⟨b.val - 1 - a.val, by omega⟩; simp only [kmerAt_apply] at ht0
      have hidx_i : (⟨b.val - 1 + r.val, by omega⟩ : Fin n) =
          ⟨a.val + (b.val - 1 - a.val), by omega⟩ := by ext; dsimp; omega
      have hidx_j : (⟨d.val - 1 + r.val, by omega⟩ : Fin n) =
          ⟨c.val + (b.val - 1 - a.val), by omega⟩ := by ext; dsimp; omega
      rw [hidx_i, hidx_j]; exact ht0
    · have ht1 := congr_fun h2 ⟨r.val - 1, by omega⟩; simp only [kmerAt_apply] at ht1
      have hidx_i : (⟨b.val - 1 + r.val, by omega⟩ : Fin n) =
          ⟨b.val + (r.val - 1), by omega⟩ := by ext; dsimp; omega
      have hidx_j : (⟨d.val - 1 + r.val, by omega⟩ : Fin n) =
          ⟨d.val + (r.val - 1), by omega⟩ := by ext; dsimp; omega
      rw [hidx_i, hidx_j]; exact ht1
  exact not_mem_sharedSubpathStarts_of_prev_kmerAt_eq hk2 hkn hA hB hC hi hj hij b d (by omega)
    (by omega) hprev hb_start

/-- Under $2 \le k \le n$ and $\mathcal{X} \notin \mathcal{A} \cup \mathcal{B} \cup \mathcal{C}$,
any two distinct occurrences $(i_1, a_1) \ne (i_2, a_2)$ in `diffIndexFinset X X'` of start nodes in
`sharedSubpathStarts k X X'` have disjoint $k$-coordinate windows. -/
theorem disjoint_kmerCoordWindow_of_mem_sharedSubpathStarts {m n k : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ n) {X X' : SeqEnsemble m n}
    (hA : X ∉ eventA m n k) (hB : X ∉ eventB m n k) (hC : X ∉ eventC m n k)
    {p₁ p₂ : Fin m × Fin (n + 1 - k)}
    (hp₁_mem : p₁.1 ∈ diffIndexFinset X X') (hp₂_mem : p₂.1 ∈ diffIndexFinset X X')
    (hp₁_start : kmerAt k (X p₁.1) p₁.2 ∈ sharedSubpathStarts k X X')
    (hp₂_start : kmerAt k (X p₂.1) p₂.2 ∈ sharedSubpathStarts k X X')
    (hne : p₁ ≠ p₂) :
    Disjoint (kmerCoordWindow k p₁.1 p₁.2) (kmerCoordWindow k p₂.1 p₂.2) := by
  rw [Finset.disjoint_left]; intro q hq₁ hq₂
  rw [mem_kmerCoordWindow] at hq₁ hq₂
  have hi : p₁.1 = p₂.1 := hq₁.1.symm.trans hq₂.1
  have ha_ne : p₁.2 ≠ p₂.2 := fun ha ↦ hne (Prod.ext hi ha)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne ha_ne) with hlt | hgt
  · exact not_overlap_of_mem_sharedSubpathStarts hk2 hkn hA hB hC hp₁_mem hlt (by omega)
      hp₁_start (hi ▸ hp₂_start)
  · exact not_overlap_of_mem_sharedSubpathStarts hk2 hkn hA hB hC hp₂_mem hgt (by omega)
      hp₂_start (hi ▸ hp₁_start)

/-! ### 3. Union bound over $\mathcal{E}_c$ and Stirling binomial bound -/

/-- Candidate window pairs $((i, a), (j, b))$ inside a subset $S \subseteq \mathrm{Fin}\ m$. -/
def windowPairSet {m : ℕ} (n k : ℕ) (S : Finset (Fin m)) :
    Finset ((Fin m × Fin (n + 1 - k)) × (Fin m × Fin (n + 1 - k))) :=
  (S ×ˢ (Finset.univ : Finset (Fin (n + 1 - k)))) ×ˢ
    (S ×ˢ (Finset.univ : Finset (Fin (n + 1 - k))))

/-- Cardinality of `windowPairSet n k S`. -/
@[simp]
theorem card_windowPairSet {m : ℕ} (n k : ℕ) (S : Finset (Fin m)) :
    (windowPairSet n k S).card = S.card ^ 2 * (n + 1 - k) ^ 2 := by
  simp only [windowPairSet, Finset.card_product, Finset.card_univ, Fintype.card_fin]; ring

/-- A family $W$ of window pairs has pairwise disjoint left $k$-windows that are also disjoint from
all right $k$-windows in $W$. -/
def IsDisjointWindowPairFamily {m n : ℕ} (k : ℕ)
    (W : Finset ((Fin m × Fin (n + 1 - k)) × (Fin m × Fin (n + 1 - k)))) : Prop :=
  (∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ →
    Disjoint (kmerCoordWindow k w₁.1.1 w₁.1.2) (kmerCoordWindow k w₂.1.1 w₂.1.2)) ∧
  (∀ w₁ ∈ W, ∀ w₂ ∈ W,
    Disjoint (kmerCoordWindow k w₁.1.1 w₁.1.2) (kmerCoordWindow k w₂.2.1 w₂.2.2))

/-- Equivalence unfolding `IsDisjointWindowPairFamily k W`. -/
@[simp, grind =]
theorem isDisjointWindowPairFamily_iff {m n : ℕ} {k : ℕ}
    {W : Finset ((Fin m × Fin (n + 1 - k)) × (Fin m × Fin (n + 1 - k)))} :
    IsDisjointWindowPairFamily k W ↔
      (∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ →
        Disjoint (kmerCoordWindow k w₁.1.1 w₁.1.2) (kmerCoordWindow k w₂.1.1 w₂.1.2)) ∧
      (∀ w₁ ∈ W, ∀ w₂ ∈ W,
        Disjoint (kmerCoordWindow k w₁.1.1 w₁.1.2) (kmerCoordWindow k w₂.2.1 w₂.2.2)) :=
  Iff.rfl

/-- For any family $W$ of window pairs satisfying `IsDisjointWindowPairFamily k W` ($k \le n$), the
probability that $\mathbf{x}_{i_r}(a_r) = \mathbf{x}_{j_r}(b_r)$ for all $((i_r, a_r), (j_r, b_r))
\in W$ is at most $2^{-k |W|}$. -/
theorem sourceProb_forall_mem_windowPairFamily_le {m n k : ℕ} (hkn : k ≤ n)
    {W : Finset ((Fin m × Fin (n + 1 - k)) × (Fin m × Fin (n + 1 - k)))}
    (hW : IsDisjointWindowPairFamily k W) :
    sourceProb m n
        {X : SeqEnsemble m n | ∀ w ∈ W, kmerAt k (X w.1.1) w.1.2 = kmerAt k (X w.2.1) w.2.2} ≤
      ((2 : ℝ) ^ k)⁻¹ ^ W.card := by
  classical
  let I : Finset (Fin m × Fin n) := W.biUnion fun w ↦ kmerCoordWindow k w.1.1 w.1.2
  have hI_card : I.card = W.card * k := by
    rw [Finset.card_biUnion (fun w₁ hw₁ w₂ hw₂ hne ↦ hW.1 w₁ hw₁ w₂ hw₂ hne)]
    simp_rw [card_kmerCoordWindow hkn, Finset.sum_const, smul_eq_mul]
  let partnerCoord (w : (Fin m × Fin (n + 1 - k)) × (Fin m × Fin (n + 1 - k)))
      (p : Fin m × Fin n) : Fin m × Fin n :=
    (w.2.1, ⟨(w.2.2.val + (p.2.val - w.1.2.val)) % n,
      Nat.mod_lt _ (Nat.zero_lt_of_lt p.2.isLt)⟩)
  let φ : Fin m × Fin n → Fin m × Fin n := fun p ↦
    if hp : p ∈ I then partnerCoord (Classical.choose (Finset.mem_biUnion.mp hp)) p else p
  have hφ_notMem : ∀ p ∈ I, φ p ∉ I := by
    intro p hp
    set w := Classical.choose (Finset.mem_biUnion.mp hp)
    have hw : w ∈ W ∧ p ∈ kmerCoordWindow k w.1.1 w.1.2 :=
      Classical.choose_spec (Finset.mem_biUnion.mp hp)
    have hp_mem := mem_kmerCoordWindow.mp hw.2
    have hlt_n : w.2.2.val + (p.2.val - w.1.2.val) < n := by have := w.2.2.isLt; omega
    have hφ_mem : φ p ∈ kmerCoordWindow k w.2.1 w.2.2 := by
      have hφ_eq : φ p = partnerCoord w p := dite_eq_left_of_eq_true (eq_true hp)
      rw [hφ_eq, mem_kmerCoordWindow]; dsimp only [partnerCoord]
      rw [Nat.mod_eq_of_lt hlt_n]; exact ⟨rfl, by omega, by omega⟩
    rw [Finset.mem_biUnion]; push Not
    intro w₁ hw₁; exact Finset.disjoint_right.mp (hW.2 w₁ hw₁ w hw.1) hφ_mem
  have hsub :
      {X : SeqEnsemble m n | ∀ w ∈ W, kmerAt k (X w.1.1) w.1.2 = kmerAt k (X w.2.1) w.2.2} ⊆
      {X : SeqEnsemble m n | ∀ p ∈ I, X p.1 p.2 = X (φ p).1 (φ p).2} := by
    intro X hX p hp
    set w := Classical.choose (Finset.mem_biUnion.mp hp)
    have hw : w ∈ W ∧ p ∈ kmerCoordWindow k w.1.1 w.1.2 :=
      Classical.choose_spec (Finset.mem_biUnion.mp hp)
    have hp_mem := mem_kmerCoordWindow.mp hw.2
    have hlt_n : w.2.2.val + (p.2.val - w.1.2.val) < n := by have := w.2.2.isLt; omega
    have hbit := congr_fun (hX w hw.1) ⟨p.2.val - w.1.2.val, by omega⟩
    simp only [kmerAt_apply] at hbit
    have hφ_eq : φ p = partnerCoord w p := dite_eq_left_of_eq_true (eq_true hp)
    rw [hφ_eq]; dsimp only [partnerCoord]
    have hp_idx : (⟨w.1.2.val + (p.2.val - w.1.2.val), by omega⟩ : Fin n) = p.2 := by
      ext; dsimp; omega
    have hq_idx :
        (⟨(w.2.2.val + (p.2.val - w.1.2.val)) % n,
          Nat.mod_lt _ (Nat.zero_lt_of_lt p.2.isLt)⟩ : Fin n) =
        ⟨w.2.2.val + (p.2.val - w.1.2.val), hlt_n⟩ := by
      ext; exact Nat.mod_eq_of_lt hlt_n
    rw [hp_mem.1, hq_idx, ← hbit]; congr 1; exact hp_idx.symm
  calc sourceProb m n
        {X : SeqEnsemble m n | ∀ w ∈ W, kmerAt k (X w.1.1) w.1.2 = kmerAt k (X w.2.1) w.2.2}
      ≤ sourceProb m n {X : SeqEnsemble m n | ∀ p ∈ I, X p.1 p.2 = X (φ p).1 (φ p).2} :=
        sourceProb_mono hsub
    _ ≤ ((2 : ℝ)⁻¹) ^ I.card := sourceProb_forall_mem_eq_partner_le I φ hφ_notMem
    _ = ((2 : ℝ) ^ k)⁻¹ ^ W.card := by rw [hI_card, mul_comm, pow_mul, inv_pow]

/-- The sub-event $\mathcal{E}_c := \mathcal{E} \cap \{|\tilde{\mathcal{X}} - \mathcal{X}| = c\}$
(`main.tex` lines 579–582 and 646): $\mathcal{X} \in \mathcal{E}_c$ if $\mathcal{X} \in
\mathcal{E}$ and the minimum set-difference distance $|\mathcal{X} - \tilde{\mathcal{X}}|$ among
incorrect reconstructions $\tilde{\mathcal{X}}$ with $\mathcal{Y}(\tilde{\mathcal{X}}) =
\mathcal{Y}(\mathcal{X})$ equals $c$. -/
def errorEventAtDistance (m n k c : ℕ) : Set (SeqEnsemble m n) :=
  {X : SeqEnsemble m n | X ∈ errorEvent m n k ∧
    ∃ X' : SeqEnsemble m n, spectrum k X' = spectrum k X ∧ ¬ SameUpToRelabeling X X' ∧
      diffDistance X X' = c ∧
      ∀ X'' : SeqEnsemble m n, spectrum k X'' = spectrum k X → ¬ SameUpToRelabeling X X'' →
        c ≤ diffDistance X X''}

/-- Under $2 \le k < n$,
$\mathcal{E} \cap \bar{\mathcal{A}} \cap \bar{\mathcal{B}} \cap \bar{\mathcal{C}} \cap
\bar{\mathcal{D}}$ is covered by $\bigcup_{c=2}^m (\mathcal{E}_c \cap \bar{\mathcal{A}} \cap
\bar{\mathcal{B}} \cap \bar{\mathcal{C}} \cap \bar{\mathcal{D}})$ (`main.tex` lines 646, 659). -/
theorem errorEvent_inter_compl_events_subset_biUnion (m n k : ℕ) (hk2 : 2 ≤ k) (hkn : k < n) :
    errorEvent m n k ∩ (eventA m n k)ᶜ ∩ (eventB m n k)ᶜ ∩ (eventC m n k)ᶜ ∩ (eventD m n k)ᶜ ⊆
      ⋃ c ∈ Finset.Icc 2 m,
        (errorEventAtDistance m n k c ∩ (eventA m n k)ᶜ ∩ (eventB m n k)ᶜ ∩
          (eventC m n k)ᶜ ∩ (eventD m n k)ᶜ) := by
  classical
  rintro X ⟨⟨⟨⟨hE, hA⟩, hB⟩, hC⟩, hD⟩
  have hex : ∃ d : ℕ, ∃ X' : SeqEnsemble m n,
      spectrum k X' = spectrum k X ∧ ¬ SameUpToRelabeling X X' ∧ diffDistance X X' = d := by
    rw [mem_errorEvent, reconstructs_iff] at hE; push Not at hE
    rcases hE with ⟨X', hspec, hnot⟩
    exact ⟨diffDistance X X', X', hspec, hnot, rfl⟩
  let c := Nat.find hex
  obtain ⟨X', hspec, hnot, hdist⟩ := Nat.find_spec hex
  change diffDistance X X' = c at hdist
  have hc_min : ∀ X'' : SeqEnsemble m n,
      spectrum k X'' = spectrum k X → ¬ SameUpToRelabeling X X'' → c ≤ diffDistance X X'' :=
    fun X'' h1 h2 ↦ Nat.find_min' hex ⟨X'', h1, h2, rfl⟩
  have hc_le_m : c ≤ m := by
    rw [← hdist, ← card_diffIndexFinset (by omega) hC]
    simpa using Finset.card_le_univ (diffIndexFinset X X')
  have hc_pos : 1 ≤ c := by
    have hne0 : diffDistance X X' ≠ 0 := fun h0 ↦ hnot ((diffDistance_eq_zero_iff X X').mp h0)
    omega
  have hc_le_starts : c ≤ (sharedSubpathStarts k X X').card := by
    rw [← hdist]; exact lemma_cpaths_starts hk2 hkn hA hB hC hD hspec
  have hstarts_nonempty : (sharedSubpathStarts k X X').Nonempty :=
    Finset.card_pos.mp (by omega)
  rcases hstarts_nonempty with ⟨v, hv⟩
  obtain ⟨i₁, i₂, _, _, hi₁, hi₂, hi12, _, _⟩ :=
    exists_two_mem_diffIndexFinset_of_mem_diffSharedNodes (by omega) hA hC
      (sharedSubpathStarts_subset_diffSharedNodes X X' hv)
  have hc_ge_two : 2 ≤ c := by
    have h1 : 1 < (diffIndexFinset X X').card :=
      Finset.one_lt_card_iff.mpr ⟨i₁, i₂, hi₁, hi₂, hi12⟩
    have h2 : (diffIndexFinset X X').card = c :=
      (card_diffIndexFinset (by omega) hC).trans hdist
    omega
  refine Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hc_ge_two, hc_le_m⟩) ?_
  exact ⟨⟨⟨⟨⟨hE, X', hspec, hnot, hdist, hc_min⟩, hA⟩, hB⟩, hC⟩, hD⟩

/-- Exact binomial union bound on
$\Pr(\mathcal{E}_c \cap \bar{\mathcal{A}} \cap \bar{\mathcal{B}} \cap \bar{\mathcal{C}} \cap
\bar{\mathcal{D}})$ (`main.tex` lines 651–653): for $2 \le k < n$,
$$\Pr(\mathcal{E}_c \cap \bar{\mathcal{A}} \cap \bar{\mathcal{B}} \cap \bar{\mathcal{C}} \cap
\bar{\mathcal{D}}) \le \binom{m}{c} \binom{c^2 (n + 1 - k)^2}{c} 2^{-kc}.$$ -/
theorem sourceProb_errorEventAtDistance_inter_compl_events_le_choose
    (m n k c : ℕ) (hk2 : 2 ≤ k) (hkn : k < n) :
    sourceProb m n
        (errorEventAtDistance m n k c ∩ (eventA m n k)ᶜ ∩ (eventB m n k)ᶜ ∩
          (eventC m n k)ᶜ ∩ (eventD m n k)ᶜ) ≤
      (Nat.choose m c : ℝ) * (Nat.choose (c ^ 2 * (n + 1 - k) ^ 2) c : ℝ) *
        ((2 : ℝ) ^ k)⁻¹ ^ c := by
  classical
  let Sc := (Finset.univ : Finset (Fin m)).powersetCard c
  let Wc (S : Finset (Fin m)) :=
    ((windowPairSet n k S).powersetCard c).filter (IsDisjointWindowPairFamily k)
  let Ew (W : Finset ((Fin m × Fin (n + 1 - k)) × (Fin m × Fin (n + 1 - k)))) :
      Set (SeqEnsemble m n) :=
    {X : SeqEnsemble m n | ∀ w ∈ W, kmerAt k (X w.1.1) w.1.2 = kmerAt k (X w.2.1) w.2.2}
  have hsub :
      errorEventAtDistance m n k c ∩ (eventA m n k)ᶜ ∩ (eventB m n k)ᶜ ∩
        (eventC m n k)ᶜ ∩ (eventD m n k)ᶜ ⊆
      ⋃ S ∈ Sc, ⋃ W ∈ Wc S, Ew W := by
    rintro X ⟨⟨⟨⟨⟨_, X', hspec, _, hdist, _⟩, hA⟩, hB⟩, hC⟩, hD⟩
    let S := diffIndexFinset X X'
    have hS_card : S.card = c := (card_diffIndexFinset (by omega) hC).trans hdist
    have hS_mem : S ∈ Sc := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS_card⟩
    have hc_le : c ≤ (sharedSubpathStarts k X X').card := by
      rw [← hdist]; exact lemma_cpaths_starts hk2 hkn hA hB hC hD hspec
    obtain ⟨V, hV_sub, hV_card⟩ := Finset.exists_subset_card_eq hc_le
    have hex_pair : ∀ v ∈ V, ∃ w ∈ windowPairSet n k S,
        w.1.1 ≠ w.2.1 ∧ kmerAt k (X w.1.1) w.1.2 = v ∧ kmerAt k (X w.2.1) w.2.2 = v := by
      intro v hv
      obtain ⟨i₁, i₂, a₁, a₂, hi₁, hi₂, hi12, h1, h2⟩ :=
        exists_two_mem_diffIndexFinset_of_mem_diffSharedNodes (by omega) hA hC
          (sharedSubpathStarts_subset_diffSharedNodes X X' (hV_sub hv))
      refine ⟨((i₁, a₁), (i₂, a₂)), ?_, hi12, h1, h2⟩
      simp [windowPairSet, S, hi₁, hi₂]
    choose wf hwf_mem hwf_ne hwf_1 hwf_2 using hex_pair
    let W := V.attach.image fun v ↦ wf v.1 v.2
    have hinj : ∀ v₁ v₂ : {v // v ∈ V}, wf v₁.1 v₁.2 = wf v₂.1 v₂.2 → v₁ = v₂ := by
      intro v₁ v₂ h
      ext
      rw [← hwf_1 v₁.1 v₁.2, ← hwf_1 v₂.1 v₂.2, h]
    have hW_card : W.card = c := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, hV_card]
    have hW_sub : W ⊆ windowPairSet n k S := by
      intro w hw; simp only [W, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists] at hw
      rcases hw with ⟨v, hv, rfl⟩; exact hwf_mem v hv
    have hW_disj : IsDisjointWindowPairFamily k W := by
      refine ⟨fun w₁ hw₁ w₂ hw₂ hne ↦ ?_, fun w₁ hw₁ w₂ hw₂ ↦ ?_⟩
      · simp only [W, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hw₁ hw₂
        rcases hw₁ with ⟨v₁, hv₁, rfl⟩; rcases hw₂ with ⟨v₂, hv₂, rfl⟩
        have hv12 : v₁ ≠ v₂ := fun h ↦ hne (by subst h; rfl)
        have hp_ne : (wf v₁ hv₁).1 ≠ (wf v₂ hv₂).1 := fun h ↦
          hv12 ((hwf_1 v₁ hv₁).symm.trans (by rw [h]; exact hwf_1 v₂ hv₂))
        have hm₁ := hwf_mem v₁ hv₁; have hm₂ := hwf_mem v₂ hv₂
        simp only [windowPairSet, Finset.mem_product, Finset.mem_univ, and_true] at hm₁ hm₂
        exact disjoint_kmerCoordWindow_of_mem_sharedSubpathStarts hk2 (by omega) hA hB hC
          hm₁.1 hm₂.1 (by rw [hwf_1 v₁ hv₁]; exact hV_sub hv₁)
          (by rw [hwf_1 v₂ hv₂]; exact hV_sub hv₂) hp_ne
      · simp only [W, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hw₁ hw₂
        rcases hw₁ with ⟨v₁, hv₁, rfl⟩; rcases hw₂ with ⟨v₂, hv₂, rfl⟩
        have hm₁ := hwf_mem v₁ hv₁; have hm₂ := hwf_mem v₂ hv₂
        simp only [windowPairSet, Finset.mem_product, Finset.mem_univ, and_true] at hm₁ hm₂
        have hp_ne : (wf v₁ hv₁).1 ≠ (wf v₂ hv₂).2 := by
          by_cases hv : v₁ = v₂
          · subst hv; exact fun h ↦ hwf_ne v₁ hv₁ (congr_arg Prod.fst h)
          · exact fun h ↦ hv ((hwf_1 v₁ hv₁).symm.trans (by rw [h]; exact hwf_2 v₂ hv₂))
        exact disjoint_kmerCoordWindow_of_mem_sharedSubpathStarts hk2 (by omega) hA hB hC
          hm₁.1 hm₂.2 (by rw [hwf_1 v₁ hv₁]; exact hV_sub hv₁)
          (by rw [hwf_2 v₂ hv₂]; exact hV_sub hv₂) hp_ne
    have hW_mem : W ∈ Wc S := Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨hW_sub, hW_card⟩, hW_disj⟩
    refine Set.mem_biUnion hS_mem (Set.mem_biUnion hW_mem fun w hw ↦ ?_)
    simp only [W, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hw
    rcases hw with ⟨v, hv, rfl⟩
    exact (hwf_1 v hv).trans (hwf_2 v hv).symm
  calc sourceProb m n
        (errorEventAtDistance m n k c ∩ (eventA m n k)ᶜ ∩ (eventB m n k)ᶜ ∩
          (eventC m n k)ᶜ ∩ (eventD m n k)ᶜ)
      ≤ sourceProb m n (⋃ S ∈ Sc, ⋃ W ∈ Wc S, Ew W) := sourceProb_mono hsub
    _ ≤ ∑ S ∈ Sc, sourceProb m n (⋃ W ∈ Wc S, Ew W) := sourceProb_biUnion_le Sc _
    _ ≤ ∑ S ∈ Sc, ∑ W ∈ Wc S, sourceProb m n (Ew W) :=
        Finset.sum_le_sum fun S _ ↦ sourceProb_biUnion_le (Wc S) _
    _ ≤ ∑ S ∈ Sc, ∑ _W ∈ Wc S, ((2 : ℝ) ^ k)⁻¹ ^ c := by
        refine Finset.sum_le_sum fun S _ ↦ Finset.sum_le_sum fun W hW ↦ ?_
        have hW_mem := Finset.mem_filter.mp hW
        have hW_card : W.card = c := (Finset.mem_powersetCard.mp hW_mem.1).2
        rw [← hW_card]
        exact sourceProb_forall_mem_windowPairFamily_le (by omega) hW_mem.2
    _ ≤ ∑ _S ∈ Sc, (Nat.choose (c ^ 2 * (n + 1 - k) ^ 2) c : ℝ) * ((2 : ℝ) ^ k)⁻¹ ^ c := by
        refine Finset.sum_le_sum fun S hS ↦ ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
        have hS_card : S.card = c := (Finset.mem_powersetCard.mp hS).2
        have hle : (Wc S).card ≤ ((windowPairSet n k S).powersetCard c).card :=
          Finset.card_filter_le _ _
        rw [Finset.card_powersetCard, card_windowPairSet, hS_card] at hle
        exact_mod_cast hle
    _ = (Nat.choose m c : ℝ) * (Nat.choose (c ^ 2 * (n + 1 - k) ^ 2) c : ℝ) *
          ((2 : ℝ) ^ k)⁻¹ ^ c := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
          Fintype.card_fin, mul_assoc]

/-- Concrete numerical counterexample showing that the inequality $\binom{m}{c} \le (m/c)^c$ in
`main.tex` line 656 omits the Stirling factor $e^c$: at $m = 4, c = 2$,
$\binom{4}{2} = 6 > (4/2)^2 = 4$. -/
theorem errata_choose_four_two_gt_div_pow :
    ¬ ((Nat.choose 4 2 : ℝ) ≤ ((4 : ℝ) / 2) ^ 2) := by
  have h : Nat.choose 4 2 = 6 := by decide
  rw [h]; norm_num

private lemma pow_add_mul_pow_le_succ_pow (u : ℕ) :
    ∀ c : ℕ, u ^ (c + 1) + (c + 1) * u ^ c ≤ (u + 1) ^ (c + 1)
  | 0 => by simp
  | c + 1 =>
    calc u ^ (c + 2) + (c + 2) * u ^ (c + 1)
        ≤ u ^ (c + 2) + (c + 2) * u ^ (c + 1) + (c + 1) * u ^ c := Nat.le_add_right _ _
      _ = (u + 1) * (u ^ (c + 1) + (c + 1) * u ^ c) := by ring
      _ ≤ (u + 1) * (u + 1) ^ (c + 1) :=
          Nat.mul_le_mul_left (u + 1) (pow_add_mul_pow_le_succ_pow u c)
      _ = (u + 1) ^ (c + 2) := (pow_succ' (u + 1) (c + 1)).symm

private lemma choose_mul_factorial_le_pow :
    ∀ (u c : ℕ), Nat.choose u c * c.factorial ≤ u ^ c
  | _, 0 => by simp
  | 0, c + 1 => by simp
  | u + 1, c + 1 =>
    calc (u + 1).choose (c + 1) * (c + 1).factorial
        = (c + 1) * (u.choose c * c.factorial) + u.choose (c + 1) * (c + 1).factorial := by
          rw [Nat.choose_succ_succ, Nat.factorial_succ]; ring
      _ ≤ (c + 1) * u ^ c + u ^ (c + 1) :=
          Nat.add_le_add (Nat.mul_le_mul_left (c + 1) (choose_mul_factorial_le_pow u c))
            (choose_mul_factorial_le_pow u (c + 1))
      _ = u ^ (c + 1) + (c + 1) * u ^ c := add_comm _ _
      _ ≤ (u + 1) ^ (c + 1) := pow_add_mul_pow_le_succ_pow u c

private lemma pow_self_le_exp_pow_mul_factorial :
    ∀ c : ℕ, (c : ℝ) ^ c ≤ (Real.exp 1) ^ c * (c.factorial : ℝ)
  | 0 => by simp
  | c + 1 => by
    have ih := pow_self_le_exp_pow_mul_factorial c
    by_cases hc : c = 0
    · subst hc; simp
    · have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hc
      have h1 : ((c : ℝ) + 1) / (c : ℝ) ≤ Real.exp (1 / (c : ℝ)) := by
        have hdiv : ((c : ℝ) + 1) / (c : ℝ) = 1 / (c : ℝ) + 1 := by
          rw [add_div, div_self hc_pos.ne', add_comm]
        rw [hdiv]; exact Real.add_one_le_exp (1 / (c : ℝ))
      have h2 : (((c : ℝ) + 1) / (c : ℝ)) ^ c ≤ Real.exp 1 := by
        calc (((c : ℝ) + 1) / (c : ℝ)) ^ c ≤ (Real.exp (1 / (c : ℝ))) ^ c :=
              pow_le_pow_left₀ (by positivity) h1 c
          _ = Real.exp ((c : ℝ) * (1 / (c : ℝ))) := (Real.exp_nat_mul (1 / (c : ℝ)) c).symm
          _ = Real.exp 1 := by congr 1; field_simp
      have h3 : ((c : ℝ) + 1) ^ c ≤ Real.exp 1 * (c : ℝ) ^ c := by
        rwa [div_pow, div_le_iff₀ (by positivity)] at h2
      have h4 : ((c + 1 : ℕ) : ℝ) ^ (c + 1) = ((c : ℝ) + 1) * ((c : ℝ) + 1) ^ c := by
        push_cast; rw [pow_succ']
      have h5 : (Real.exp 1) ^ (c + 1) * ((c + 1).factorial : ℝ) =
          ((c : ℝ) + 1) * (Real.exp 1 * ((Real.exp 1) ^ c * (c.factorial : ℝ))) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [h4, h5]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact h3.trans (mul_le_mul_of_nonneg_left ih (by positivity))

private lemma choose_mul_pow_self_le_exp_mul_pow (u c : ℕ) :
    (Nat.choose u c : ℝ) * (c : ℝ) ^ c ≤ (Real.exp 1 * (u : ℝ)) ^ c := by
  have hfac_pos : (0 : ℝ) < (c.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos c
  have h1 : (Nat.choose u c : ℝ) * (c.factorial : ℝ) ≤ (u : ℝ) ^ c := by
    exact_mod_cast choose_mul_factorial_le_pow u c
  have h2 := pow_self_le_exp_pow_mul_factorial c
  have hmul : ((Nat.choose u c : ℝ) * (c : ℝ) ^ c) * (c.factorial : ℝ) ≤
      (Real.exp 1 * (u : ℝ)) ^ c * (c.factorial : ℝ) := by
    calc ((Nat.choose u c : ℝ) * (c : ℝ) ^ c) * (c.factorial : ℝ)
        = ((Nat.choose u c : ℝ) * (c.factorial : ℝ)) * (c : ℝ) ^ c := by ring
      _ ≤ (u : ℝ) ^ c * ((Real.exp 1) ^ c * (c.factorial : ℝ)) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (Real.exp 1 * (u : ℝ)) ^ c * (c.factorial : ℝ) := by rw [mul_pow]; ring
  exact le_of_mul_le_mul_right hmul hfac_pos

/-- Upper bound on
$\Pr(\mathcal{E}_c \cap \bar{\mathcal{A}} \cap \bar{\mathcal{B}} \cap \bar{\mathcal{C}} \cap
\bar{\mathcal{D}})$ with the explicit Stirling factor $e^{2c}$ (`main.tex` lines 651–656):
for $2 \le k < n$,
$$\Pr(\mathcal{E}_c \cap \bar{\mathcal{A}} \cap \bar{\mathcal{B}} \cap \bar{\mathcal{C}} \cap
\bar{\mathcal{D}}) \le (e^2 m n^2 2^{-k})^c.$$ -/
theorem sourceProb_errorEventAtDistance_inter_compl_events_le
    (m n k c : ℕ) (hk2 : 2 ≤ k) (hkn : k < n) :
    sourceProb m n
        (errorEventAtDistance m n k c ∩ (eventA m n k)ᶜ ∩ (eventB m n k)ᶜ ∩
          (eventC m n k)ᶜ ∩ (eventD m n k)ᶜ) ≤
      ((Real.exp 1) ^ 2 * (m : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ k)⁻¹) ^ c := by
  set d : ℕ := n + 1 - k
  have h1 := choose_mul_pow_self_le_exp_mul_pow m c
  have h2 := choose_mul_pow_self_le_exp_mul_pow (c ^ 2 * d ^ 2) c
  have hc_pos : (0 : ℝ) < (c : ℝ) ^ c * (c : ℝ) ^ c := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · have : (0 : ℝ) < (c : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hc
      positivity
  have hprod :
      ((Nat.choose m c : ℝ) * (Nat.choose (c ^ 2 * d ^ 2) c : ℝ)) *
        ((c : ℝ) ^ c * (c : ℝ) ^ c) ≤
      ((Real.exp 1) ^ 2 * (m : ℝ) * (d : ℝ) ^ 2) ^ c * ((c : ℝ) ^ c * (c : ℝ) ^ c) := by
    calc ((Nat.choose m c : ℝ) * (Nat.choose (c ^ 2 * d ^ 2) c : ℝ)) *
          ((c : ℝ) ^ c * (c : ℝ) ^ c)
        = ((Nat.choose m c : ℝ) * (c : ℝ) ^ c) *
            ((Nat.choose (c ^ 2 * d ^ 2) c : ℝ) * (c : ℝ) ^ c) := by ring
      _ ≤ (Real.exp 1 * (m : ℝ)) ^ c * (Real.exp 1 * ((c ^ 2 * d ^ 2 : ℕ) : ℝ)) ^ c :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = ((Real.exp 1) ^ 2 * (m : ℝ) * (d : ℝ) ^ 2) ^ c * ((c : ℝ) ^ c * (c : ℝ) ^ c) := by
          push_cast; rw [← mul_pow, ← mul_pow, ← mul_pow]; ring
  have hchoose_le :
      (Nat.choose m c : ℝ) * (Nat.choose (c ^ 2 * d ^ 2) c : ℝ) ≤
        ((Real.exp 1) ^ 2 * (m : ℝ) * (n : ℝ) ^ 2) ^ c := by
    refine (le_of_mul_le_mul_right hprod hc_pos).trans (pow_le_pow_left₀ (by positivity) ?_ c)
    have hdn : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by dsimp [d]; omega : d ≤ n)
    gcongr
  calc sourceProb m n
        (errorEventAtDistance m n k c ∩ (eventA m n k)ᶜ ∩ (eventB m n k)ᶜ ∩
          (eventC m n k)ᶜ ∩ (eventD m n k)ᶜ)
      ≤ (Nat.choose m c : ℝ) * (Nat.choose (c ^ 2 * d ^ 2) c : ℝ) * ((2 : ℝ) ^ k)⁻¹ ^ c :=
        sourceProb_errorEventAtDistance_inter_compl_events_le_choose m n k c hk2 hkn
    _ ≤ ((Real.exp 1) ^ 2 * (m : ℝ) * (n : ℝ) ^ 2) ^ c * ((2 : ℝ) ^ k)⁻¹ ^ c :=
        mul_le_mul_of_nonneg_right hchoose_le (by positivity)
    _ = ((Real.exp 1) ^ 2 * (m : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ k)⁻¹) ^ c := by rw [← mul_pow]

/-! ### 4. Sum over $2 \le c \le m$ and Achievability of Theorem 1 -/

/-- Sum over $2 \le c \le m$ bounding
$\Pr(\mathcal{E} \cap \bar{\mathcal{A}} \cap \bar{\mathcal{B}} \cap \bar{\mathcal{C}} \cap
\bar{\mathcal{D}})$ (`main.tex` line 659): for $2 \le k < n$,
$$\Pr(\mathcal{E} \cap \bar{\mathcal{A}} \cap \bar{\mathcal{B}} \cap \bar{\mathcal{C}} \cap
\bar{\mathcal{D}}) \le \sum_{c=2}^m (e^2 m n^2 2^{-k})^c.$$ -/
theorem sourceProb_errorEvent_inter_compl_events_le
    (m n k : ℕ) (hk2 : 2 ≤ k) (hkn : k < n) :
    sourceProb m n
        (errorEvent m n k ∩ (eventA m n k)ᶜ ∩ (eventB m n k)ᶜ ∩
          (eventC m n k)ᶜ ∩ (eventD m n k)ᶜ) ≤
      ∑ c ∈ Finset.Icc 2 m,
        ((Real.exp 1) ^ 2 * (m : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ k)⁻¹) ^ c := by
  calc sourceProb m n
        (errorEvent m n k ∩ (eventA m n k)ᶜ ∩ (eventB m n k)ᶜ ∩
          (eventC m n k)ᶜ ∩ (eventD m n k)ᶜ)
      ≤ sourceProb m n
          (⋃ c ∈ Finset.Icc 2 m,
            (errorEventAtDistance m n k c ∩ (eventA m n k)ᶜ ∩ (eventB m n k)ᶜ ∩
              (eventC m n k)ᶜ ∩ (eventD m n k)ᶜ)) :=
        sourceProb_mono (errorEvent_inter_compl_events_subset_biUnion m n k hk2 hkn)
    _ ≤ ∑ c ∈ Finset.Icc 2 m,
          sourceProb m n
            (errorEventAtDistance m n k c ∩ (eventA m n k)ᶜ ∩ (eventB m n k)ᶜ ∩
              (eventC m n k)ᶜ ∩ (eventD m n k)ᶜ) :=
        sourceProb_biUnion_le (Finset.Icc 2 m) _
    _ ≤ ∑ c ∈ Finset.Icc 2 m,
          ((Real.exp 1) ^ 2 * (m : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ k)⁻¹) ^ c :=
        Finset.sum_le_sum fun c _ ↦
          sourceProb_errorEventAtDistance_inter_compl_events_le m n k c hk2 hkn

private lemma sum_Icc_pow_add_two_mul_pow_le {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) :
    ∀ m : ℕ, (∑ c ∈ Finset.Icc 2 m, q ^ c) + 2 * q ^ (max 2 (m + 1)) ≤ 2 * q ^ 2
  | 0 => by simp
  | 1 => by simp
  | m + 2 => by
    have ih := sum_Icc_pow_add_two_mul_pow_le hq0 hq (m + 1)
    have hmax1 : max 2 (m + 1 + 1) = m + 2 := by omega
    have hmax2 : max 2 (m + 2 + 1) = m + 3 := by omega
    rw [hmax1] at ih; rw [hmax2, Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 2)]
    have hp : 0 ≤ q ^ (m + 2) := pow_nonneg hq0 _
    have hpow : q ^ (m + 3) = q ^ (m + 2) * q := pow_succ q (m + 2)
    nlinarith

private lemma sum_Icc_two_pow_le {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) (m : ℕ) :
    ∑ c ∈ Finset.Icc 2 m, q ^ c ≤ 2 * q ^ 2 := by
  have h := sum_Icc_pow_add_two_mul_pow_le hq0 hq m
  have hp : 0 ≤ 2 * q ^ (max 2 (m + 1)) := by positivity
  linarith

/-- For $\alpha > 0$ and $\beta > \alpha + 2$,
$\Pr(\mathcal{E} \cap \bar{\mathcal{A}} \cap \bar{\mathcal{B}} \cap \bar{\mathcal{C}} \cap
\bar{\mathcal{D}}) \to 0$ as $n \to \infty$ (`main.tex` lines 659–663). -/
theorem tendsto_sourceProb_errorEvent_inter_compl_events_zero {α β : ℝ}
    (hα : 0 < α) (hβ : α + 2 < β) :
    Tendsto
      (fun n : ℕ ↦
        sourceProb (mSeq α n) n
          (errorEvent (mSeq α n) n (kSeq β n) ∩
            (eventA (mSeq α n) n (kSeq β n))ᶜ ∩ (eventB (mSeq α n) n (kSeq β n))ᶜ ∩
            (eventC (mSeq α n) n (kSeq β n))ᶜ ∩ (eventD (mSeq α n) n (kSeq β n))ᶜ))
      atTop (nhds 0) := by
  have hβ_pos : 0 < β := by linarith
  let B (n : ℕ) : ℝ := 2 * (Real.exp 1) ^ 2 * (n : ℝ) ^ (α + 2 - β)
  have hB_tendsto : Tendsto B atTop (nhds 0) := by
    have h := (tendsto_natCast_rpow_neg_zero (by linarith : α + 2 - β < 0)).const_mul
      (2 * (Real.exp 1) ^ 2)
    rwa [mul_zero] at h
  have h2B2_tendsto : Tendsto (fun n : ℕ ↦ 2 * (B n) ^ 2) atTop (nhds 0) := by
    simpa using (hB_tendsto.pow 2).const_mul 2
  have hB_ev : ∀ᶠ n : ℕ in atTop, B n ≤ 1 / 2 :=
    hB_tendsto.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  refine squeeze_zero' (Eventually.of_forall fun n ↦ sourceProb_nonneg _ _ _) ?_ h2B2_tendsto
  filter_upwards [eventually_ge_atTop 1, eventually_two_le_kSeq_and_lt hβ_pos, hB_ev] with
    n hn ⟨hk2, hkn⟩ hB_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set q : ℝ := (Real.exp 1) ^ 2 * (mSeq α n : ℝ) * (n : ℝ) ^ 2 * ((2 : ℝ) ^ (kSeq β n))⁻¹
  have hq0 : 0 ≤ q := by positivity
  have hq_le_B : q ≤ B n := by
    calc q = (Real.exp 1) ^ 2 * ((mSeq α n : ℝ) * (n : ℝ) ^ 2) * ((2 : ℝ) ^ (kSeq β n))⁻¹ := by
          dsimp [q]; ring
      _ ≤ (Real.exp 1) ^ 2 * ((n : ℝ) ^ α * (n : ℝ) ^ 2) * (2 * (n : ℝ) ^ (-β)) := by
          refine mul_le_mul ?_ (two_pow_kSeq_inv_le hn) (by positivity) (by positivity)
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right (mSeq_le_rpow α n) (by positivity)
      _ = B n := by
          dsimp [B]; rw [← Real.rpow_two (n : ℝ)]
          calc (Real.exp 1) ^ 2 * ((n : ℝ) ^ α * (n : ℝ) ^ (2 : ℝ)) * (2 * (n : ℝ) ^ (-β))
              = 2 * (Real.exp 1) ^ 2 *
                  ((n : ℝ) ^ α * (n : ℝ) ^ (2 : ℝ) * (n : ℝ) ^ (-β)) := by ring
            _ = 2 * (Real.exp 1) ^ 2 * (n : ℝ) ^ (α + 2 - β) := by
                rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; ring_nf
  calc sourceProb (mSeq α n) n
        (errorEvent (mSeq α n) n (kSeq β n) ∩
          (eventA (mSeq α n) n (kSeq β n))ᶜ ∩ (eventB (mSeq α n) n (kSeq β n))ᶜ ∩
          (eventC (mSeq α n) n (kSeq β n))ᶜ ∩ (eventD (mSeq α n) n (kSeq β n))ᶜ)
      ≤ ∑ c ∈ Finset.Icc 2 (mSeq α n), q ^ c :=
        sourceProb_errorEvent_inter_compl_events_le _ _ _ hk2 hkn
    _ ≤ 2 * q ^ 2 := sum_Icc_two_pow_le hq0 (hq_le_B.trans hB_le) (mSeq α n)
    _ ≤ 2 * (B n) ^ 2 := by gcongr

/-- Inner bound (achievability) for feasibility (`\label{thm:main}`, `main.tex` lines 365–371,
line 368, and lines 664–671): every pair $(\alpha, \beta) \in \mathbb{R}_+^2$ with $\alpha > 0$
and $\beta > \max(2\alpha + 1, \alpha + 2)$ is feasible (`IsFeasiblePair α β`). -/
theorem isFeasiblePair_of_max_lt {α β : ℝ} (hα : 0 < α)
    (hβ : max (2 * α + 1) (α + 2) < β) : IsFeasiblePair α β := by
  have hβ1 : 2 * α + 1 < β := (le_max_left _ _).trans_lt hβ
  have hβ2 : α + 2 < β := (le_max_right _ _).trans_lt hβ
  have hβ3 : (3 / 2 : ℝ) * α + 3 / 2 < β := by linarith
  rw [isFeasiblePair_iff]
  refine ⟨hα, by linarith, (tendsto_reconstructs_one_iff_tendsto_errorEvent_zero α β).mpr ?_⟩
  have hA := tendsto_sourceProb_eventA_zero hα hβ2
  have hB := tendsto_sourceProb_eventB_zero hα hβ3
  have hC := tendsto_sourceProb_eventC_zero hα hβ1
  have hD := tendsto_sourceProb_eventD_zero hα hβ1
  have hE := tendsto_sourceProb_errorEvent_inter_compl_events_zero hα hβ2
  exact squeeze_zero (fun n ↦ sourceProb_nonneg _ _ _)
    (fun n ↦ sourceProb_errorEvent_le_sum_events (mSeq α n) n (kSeq β n))
    (by simpa using (((hA.add hB).add hC).add hD).add hE)

/-- Set-inclusion form of the achievability bound on $\mathcal{F}$ (`\label{thm:main}`, `main.tex`
line 368, line 669): $\{(\alpha, \beta) \in \mathbb{R}_+^2 : \beta > \max(2\alpha + 1, \alpha + 2)\}
\subseteq \mathcal{F}$. -/
theorem mem_feasibilityRegion_of_max_lt {α β : ℝ} (hα : 0 < α)
    (hβ : max (2 * α + 1) (α + 2) < β) : (α, β) ∈ feasibilityRegion := by
  rw [mem_feasibilityRegion]
  exact isFeasiblePair_of_max_lt hα hβ

end Papers.arxiv_2305_05820
