module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bradshaw, "Fractional colorings of
   partial t-trees with no large clique", arXiv:2302.09028, https://arxiv.org/abs/2302.09028,
   DOI: https://doi.org/10.1016/j.disc.2025.114495. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_09028/README.md.
-/

public import Papers.arxiv_2302_09028.GameEquivalence
import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection

/-!
# Upper Bound on Fractional Chromatic Number of Partial $t$-Trees (`arXiv:2302.09028`)

This module formalizes the red-blue clique color-union bound, Alice's
discrete-interval winning strategy in the online fractional coloring game, and
the resulting upper bound $\chi_f(G) \le t + (\omega - 1)/t$ together with its introductory gap
corollaries from Peter Bradshaw, *Fractional colorings of partial
$t$-trees with no large clique* (`Fractional.tex`,
`arXiv:2302.09028`).

## Main declarations

- **Red-blue clique union bounds**:
  `Papers.arxiv_2302_09028.card_biUnion_le_of_redBlueClique`,
  `Papers.arxiv_2302_09028.card_biUnion_le_t_sq_sub_t_add`,
  `Papers.arxiv_2302_09028.card_biUnion_le_of_cliqueFree`.
- **Alice's online strategy**:
  `Papers.arxiv_2302_09028.aliceHasWinningStrategy_upperBound`.
- **Fractional chromatic number upper bounds and corollaries**:
  `Papers.arxiv_2302_09028.fractionalChromaticNumber_le_upperBound`,
  `Papers.arxiv_2302_09028.fractionalChromaticNumber_le_of_treewidth_eq`,
  `Papers.arxiv_2302_09028.fractionalChromaticNumber_le_of_cliqueNum_le_treewidth`,
  `Papers.arxiv_2302_09028.completeGraph_sub_fractionalChromaticNumber_ge`,
  `Papers.arxiv_2302_09028.fractionalChromaticNumber_lt_of_cliqueNum_le_floor`,
  `Papers.arxiv_2302_09028.completeGraph_sub_fractionalChromaticNumber_gt_of_cliqueNum_le_floor`,
  `Papers.arxiv_2302_09028.fractionalChromaticNumber_cycleGraph_five_eq_upperBound`.

## Source correspondence

Corresponds to `Fractional.tex`:
- `\label{lem:back}` (`card_biUnion_le_of_redBlueClique`, `card_biUnion_le_t_sq_sub_t_add`,
  `card_biUnion_le_of_cliqueFree`)
- `\label{sec:UB}` (`aliceHasWinningStrategy_upperBound`)
- `\label{thm:intro_UB}` and Section 1.3 corollaries (`fractionalChromaticNumber_le_upperBound`,
  `fractionalChromaticNumber_le_of_treewidth_eq`,
  `fractionalChromaticNumber_le_of_cliqueNum_le_treewidth`,
  `completeGraph_sub_fractionalChromaticNumber_ge`,
  `fractionalChromaticNumber_lt_of_cliqueNum_le_floor`,
  `completeGraph_sub_fractionalChromaticNumber_gt_of_cliqueNum_le_floor`)

## Formalization Notes

In Case 2 of the proof of `\label{thm:intro_UB}` (`Fractional.tex`, lines 314–318), the subclique
$K'$ induced by the $\ell$ blue neighbors of $v$ has vertex color sets $\gamma(w)$ of size $t$
rather than $\ell$. Applying the generalized red-blue clique union bound gives
$|\gamma(V(K'))| \le t\ell - \ell + \omega - 1$ rather than $\ell^2 - \ell + \omega - 1$, so at
most $t(t - \ell) + t\ell - \ell + \omega - 1 = t^2 - \ell + \omega - 1$ colors are forbidden in
total, which still leaves at least $(t^2 + \omega - 1) - (t^2 - \ell + \omega - 1) = \ell$ legal
colors available for Alice. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2302_09028

open MeasureTheory

/-! ### 1. Red-Blue Clique Color-Union Bounds -/

section RedBlueCliqueBound

/-- Generalized red-blue clique union bound: if `K` is a clique in `H`, every vertex `v ∈ K` has a
color set `γ v` of cardinality `c`, blue-adjacent vertices in `K` have disjoint color sets,
red-adjacent vertices in `K` (adjacent in `H` and non-adjacent in `B`) share exactly one color,
and `M ⊆ K` is a maximum-cardinality `B`-clique in `K`, then the union of `γ` over `K` has
cardinality at most `M.card * c + (K.card - M.card) * (c - 1)`. -/
theorem card_biUnion_le_of_redBlueClique {V α : Type*} [DecidableEq α]
    {H B : SimpleGraph V} {K M : Finset V} {γ : V → Finset α} {c : ℕ}
    (hK : H.IsClique (K : Set V))
    (hcard : ∀ v ∈ K, (γ v).card = c)
    (hblue : ∀ ⦃u v : V⦄, u ∈ K → v ∈ K → B.Adj u v → Disjoint (γ u) (γ v))
    (hred : ∀ ⦃u v : V⦄, u ∈ K → v ∈ K → H.Adj u v → ¬ B.Adj u v → (γ u ∩ γ v).card = 1)
    (hMK : M ⊆ K)
    (hM : B.IsClique (M : Set V))
    (hmax : ∀ T : Finset V, T ⊆ K → B.IsClique (T : Set V) → T.card ≤ M.card) :
    (K.biUnion γ).card ≤ M.card * c + (K.card - M.card) * (c - 1) := by
  classical
  have hM_card : (M.biUnion γ).card = M.card * c := by
    rw [Finset.card_biUnion fun u hu v hv hne ↦ hblue (hMK hu) (hMK hv) (hM hu hv hne)]
    calc ∑ u ∈ M, (γ u).card = ∑ _u ∈ M, c :=
          Finset.sum_congr rfl fun u hu ↦ hcard u (hMK hu)
      _ = M.card * c := by simp
  have hcov : K.biUnion γ ⊆ M.biUnion γ ∪ (K \ M).biUnion fun v ↦ γ v \ M.biUnion γ := by
    intro x hx
    rw [Finset.mem_union, Finset.mem_biUnion, Finset.mem_biUnion]
    by_cases hxM : ∃ u ∈ M, x ∈ γ u
    · exact Or.inl hxM
    · obtain ⟨v, hvK, hxv⟩ := Finset.mem_biUnion.mp hx
      have hvM : v ∉ M := fun hvM ↦ hxM ⟨v, hvM, hxv⟩
      refine Or.inr ⟨v, Finset.mem_sdiff.mpr ⟨hvK, hvM⟩, ?_⟩
      exact Finset.mem_sdiff.mpr ⟨hxv, by simpa [Finset.mem_biUnion] using hxM⟩
  have hrem : ∀ v ∈ K \ M, (γ v \ M.biUnion γ).card ≤ c - 1 := by
    intro v hv
    obtain ⟨hvK, hvM⟩ := Finset.mem_sdiff.mp hv
    have hnot_cl : ¬ B.IsClique ((insert v M : Finset V) : Set V) := by
      intro hcl
      have hle := hmax (insert v M) (Finset.insert_subset hvK hMK) hcl
      rw [Finset.card_insert_of_notMem hvM] at hle
      omega
    rw [Finset.coe_insert, SimpleGraph.isClique_insert] at hnot_cl
    push Not at hnot_cl
    obtain ⟨u, huM, _, hnotB⟩ := hnot_cl hM
    have huK : u ∈ K := hMK huM
    have hne : v ≠ u := fun h ↦ hvM (h ▸ huM)
    have hadjH : H.Adj v u := hK hvK huK hne
    have hinter : (γ v ∩ γ u).card = 1 := hred hvK huK hadjH hnotB
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hinter
    have ha_mem : a ∈ γ v ∩ M.biUnion γ := by
      have ha' : a ∈ γ v ∩ γ u := ha ▸ Finset.mem_singleton_self a
      obtain ⟨hav, hau⟩ := Finset.mem_inter.mp ha'
      exact Finset.mem_inter.mpr ⟨hav, Finset.mem_biUnion.mpr ⟨u, huM, hau⟩⟩
    have hpos : 1 ≤ (γ v ∩ M.biUnion γ).card := Finset.card_pos.mpr ⟨a, ha_mem⟩
    have hsum := Finset.card_sdiff_add_card_inter (γ v) (M.biUnion γ)
    have hcv : (γ v).card = c := hcard v hvK
    omega
  calc (K.biUnion γ).card
      ≤ (M.biUnion γ ∪ (K \ M).biUnion fun v ↦ γ v \ M.biUnion γ).card :=
        Finset.card_le_card hcov
    _ ≤ (M.biUnion γ).card + ((K \ M).biUnion fun v ↦ γ v \ M.biUnion γ).card :=
        Finset.card_union_le _ _
    _ ≤ M.card * c + ∑ v ∈ K \ M, (γ v \ M.biUnion γ).card := by
        rw [hM_card]; exact Nat.add_le_add_left Finset.card_biUnion_le _
    _ ≤ M.card * c + ∑ _v ∈ K \ M, (c - 1) :=
        Nat.add_le_add_left (Finset.sum_le_sum hrem) _
    _ = M.card * c + (K.card - M.card) * (c - 1) := by
        simp [Finset.card_sdiff_of_subset hMK]

/-- Red-blue `t`-clique union bound: if `K` is a `t`-clique in `H`, every vertex `v ∈ K` is
assigned a set `γ v` of `t` colors with blue-adjacent color sets disjoint and red-adjacent color
sets intersecting in a single color, and the largest `B`-clique `M ⊆ K` has order `ω`, then
`(K.biUnion γ).card ≤ t ^ 2 - t + ω`. -/
theorem card_biUnion_le_t_sq_sub_t_add {V α : Type*} [DecidableEq α]
    {H B : SimpleGraph V} {K M : Finset V} {γ : V → Finset α} {t ω : ℕ}
    (hK : H.IsNClique t K)
    (hcard : ∀ v ∈ K, (γ v).card = t)
    (hblue : ∀ ⦃u v : V⦄, u ∈ K → v ∈ K → B.Adj u v → Disjoint (γ u) (γ v))
    (hred : ∀ ⦃u v : V⦄, u ∈ K → v ∈ K → H.Adj u v → ¬ B.Adj u v → (γ u ∩ γ v).card = 1)
    (hMK : M ⊆ K)
    (hM : B.IsNClique ω M)
    (hmax : ∀ T : Finset V, T ⊆ K → B.IsClique (T : Set V) → T.card ≤ ω) :
    (K.biUnion γ).card ≤ t ^ 2 - t + ω := by
  have hωt : ω ≤ t := by
    rw [← hM.card_eq, ← hK.card_eq]
    exact Finset.card_le_card hMK
  have hle := card_biUnion_le_of_redBlueClique hK.isClique hcard hblue hred hMK hM.isClique
    fun T hTK hTcl ↦ (hmax T hTK hTcl).trans_eq hM.card_eq.symm
  rw [hM.card_eq, hK.card_eq] at hle
  rcases eq_or_ne t 0 with rfl | ht
  · simp_all
  · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht
    have htsq : t ≤ t ^ 2 := by nlinarith
    have harith : ω * t + (t - ω) * (t - 1) = t ^ 2 - t + ω := by
      zify [hωt, ht1, htsq]
      ring
    exact hle.trans_eq harith

/-- Clique-free form of `card_biUnion_le_of_redBlueClique`: if `K` is a clique in `H` whose
vertices receive color sets of cardinality `c` with blue-adjacent sets disjoint and red-adjacent
sets sharing one color, and every `B`-clique contained in `K` has cardinality at most `m`, then
`(K.biUnion γ).card ≤ K.card * (c - 1) + m`. -/
theorem card_biUnion_le_of_cliqueFree {V α : Type*} [DecidableEq α]
    {H B : SimpleGraph V} {K : Finset V} {γ : V → Finset α} {c m : ℕ}
    (hK : H.IsClique (K : Set V))
    (hcard : ∀ v ∈ K, (γ v).card = c)
    (hblue : ∀ ⦃u v : V⦄, u ∈ K → v ∈ K → B.Adj u v → Disjoint (γ u) (γ v))
    (hred : ∀ ⦃u v : V⦄, u ∈ K → v ∈ K → H.Adj u v → ¬ B.Adj u v → (γ u ∩ γ v).card = 1)
    (hmax : ∀ T : Finset V, T ⊆ K → B.IsClique (T : Set V) → T.card ≤ m) :
    (K.biUnion γ).card ≤ K.card * (c - 1) + m := by
  classical
  let cliques : Finset (Finset V) := K.powerset.filter fun T ↦ B.IsClique (T : Set V)
  have hne : cliques.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset K, by simp⟩⟩
  obtain ⟨M, hM_mem, hM_max⟩ := Finset.exists_max_image cliques Finset.card hne
  obtain ⟨hMK_pow, hM_cl⟩ := Finset.mem_filter.mp hM_mem
  have hMK : M ⊆ K := Finset.mem_powerset.mp hMK_pow
  have hMK_card : M.card ≤ K.card := Finset.card_le_card hMK
  have hMm : M.card ≤ m := hmax M hMK hM_cl
  have hle := card_biUnion_le_of_redBlueClique hK hcard hblue hred hMK hM_cl
    fun T hTK hTcl ↦ hM_max T (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hTK, hTcl⟩)
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [Nat.zero_sub, mul_zero, zero_add] at hle ⊢
    exact hle.trans (Nat.zero_le m)
  · have hc1 : 1 ≤ c := Nat.pos_of_ne_zero hc
    have harith : M.card * c + (K.card - M.card) * (c - 1) ≤ K.card * (c - 1) + m := by
      zify [hMK_card, hc1]
      linarith
    exact hle.trans harith

end RedBlueCliqueBound

/-! ### 2. Alice's Discrete-Interval Strategy -/

section DiscreteStrategy

private noncomputable def colorInterval (t c : ℕ) : Set ℝ :=
  Set.Ioo ((c : ℝ) / (t : ℝ)) (((c : ℝ) + 1) / (t : ℝ))

private noncomputable def discreteColorSet (t ω : ℕ) (A : Finset (Fin (t ^ 2 + ω - 1))) :
    Set ℝ :=
  ⋃ c ∈ A, colorInterval t c.1

private lemma disjoint_colorInterval {t c₁ c₂ : ℕ} (ht : 1 ≤ t) (hne : c₁ ≠ c₂) :
    Disjoint (colorInterval t c₁) (colorInterval t c₂) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  simp only [colorInterval, Set.mem_Ioo] at hx₁ hx₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : ((c₁ : ℝ) + 1) / (t : ℝ) ≤ (c₂ : ℝ) / (t : ℝ) := by
      apply div_le_div_of_nonneg_right _ ht_pos.le
      exact_mod_cast (by omega : c₁ + 1 ≤ c₂)
    linarith
  · have hle : ((c₂ : ℝ) + 1) / (t : ℝ) ≤ (c₁ : ℝ) / (t : ℝ) := by
      apply div_le_div_of_nonneg_right _ ht_pos.le
      exact_mod_cast (by omega : c₂ + 1 ≤ c₁)
    linarith

private lemma measurableSet_discreteColorSet {t ω : ℕ} (A : Finset (Fin (t ^ 2 + ω - 1))) :
    MeasurableSet (discreteColorSet t ω A) :=
  A.measurableSet_biUnion fun _ _ ↦ measurableSet_Ioo

private lemma disjoint_discreteColorSet {t ω : ℕ} (ht : 1 ≤ t)
    {A₁ A₂ : Finset (Fin (t ^ 2 + ω - 1))} (hdisj : Disjoint A₁ A₂) :
    Disjoint (discreteColorSet t ω A₁) (discreteColorSet t ω A₂) := by
  refine Set.disjoint_iUnion₂_left.mpr fun c₁ hc₁ ↦
    Set.disjoint_iUnion₂_right.mpr fun c₂ hc₂ ↦ ?_
  have hne : c₁ ≠ c₂ := fun heq ↦ Finset.disjoint_left.mp hdisj hc₁ (heq ▸ hc₂)
  exact disjoint_colorInterval ht (Fin.val_ne_of_ne hne)

private lemma volume_discreteColorSet_eq_one {t ω : ℕ} (ht : 1 ≤ t)
    {A : Finset (Fin (t ^ 2 + ω - 1))} (hcard : A.card = t) :
    volume (discreteColorSet t ω A) = 1 := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hvol_each : ∀ c : Fin (t ^ 2 + ω - 1),
      volume (colorInterval t c.1) = ENNReal.ofReal (1 / (t : ℝ)) := fun c ↦ by
    rw [colorInterval, Real.volume_Ioo]
    congr 1
    ring
  rw [discreteColorSet, measure_biUnion_finset
    (fun c₁ _ c₂ _ hne ↦ disjoint_colorInterval ht (Fin.val_ne_of_ne hne))
    (fun _ _ ↦ measurableSet_Ioo)]
  simp only [hvol_each, Finset.sum_const, hcard, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul ht_pos.le,
    mul_one_div_cancel ht_pos.ne', ENNReal.ofReal_one]

private lemma discreteColorSet_subset {t ω : ℕ} (ht : 1 ≤ t) (hω : 1 ≤ ω)
    (A : Finset (Fin (t ^ 2 + ω - 1))) :
    discreteColorSet t ω A ⊆ Set.Ioo 0 ((t : ℝ) + ((ω : ℝ) - 1) / (t : ℝ)) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  refine Set.iUnion₂_subset fun c _ x hx ↦ ?_
  simp only [colorInterval, Set.mem_Ioo] at hx ⊢
  refine ⟨lt_of_le_of_lt (div_nonneg (Nat.cast_nonneg c.1) ht_pos.le) hx.1, hx.2.trans_le ?_⟩
  have hle_nat : c.1 + 1 ≤ t ^ 2 + ω - 1 := c.isLt
  have hle_real : (c.1 : ℝ) + 1 ≤ (t : ℝ) ^ 2 + (ω : ℝ) - 1 := by
    have h1 : 1 ≤ t ^ 2 + ω := by omega
    zify [h1] at hle_nat
    exact_mod_cast hle_nat
  calc ((c.1 : ℝ) + 1) / (t : ℝ)
      ≤ ((t : ℝ) ^ 2 + (ω : ℝ) - 1) / (t : ℝ) :=
        div_le_div_of_nonneg_right hle_real ht_pos.le
    _ = (t : ℝ) + ((ω : ℝ) - 1) / (t : ℝ) := by
        field_simp [ht_pos.ne']
        ring

private def IsDiscreteRedBlueState (t ω : ℕ) {n : ℕ} (H B : SimpleGraph (Fin n))
    (γ : Fin n → Finset (Fin (t ^ 2 + ω - 1))) : Prop :=
  H.IsTTree t ∧ B ≤ H ∧ B.CliqueFree (ω + 1) ∧
    (∀ u : Fin n, (γ u).card = t) ∧
    (∀ ⦃u v : Fin n⦄, B.Adj u v → Disjoint (γ u) (γ v)) ∧
    ∀ ⦃u v : Fin n⦄, H.Adj u v → ¬ B.Adj u v → (γ u ∩ γ v).card = 1

private lemma isValidGamePosition_of_isDiscreteRedBlueState {t ω i : ℕ} (ht : 1 ≤ t) (hω : 1 ≤ ω)
    {H B : SimpleGraph (Fin (t + i))} {γ : Fin (t + i) → Finset (Fin (t ^ 2 + ω - 1))}
    (h : IsDiscreteRedBlueState t ω H B γ) :
    IsValidGamePosition t ω i (Set.Ioo 0 ((t : ℝ) + ((ω : ℝ) - 1) / (t : ℝ))) H B
      (fun u ↦ discreteColorSet t ω (γ u)) := by
  obtain ⟨hisT, hle, hcf, hcard, hblue, _⟩ := h
  exact (isValidGamePosition_iff _ _ _ _ _ _ _).mpr
    ⟨hisT, hle, hcf,
      fun u ↦ ⟨measurableSet_discreteColorSet (γ u),
        volume_discreteColorSet_eq_one ht (hcard u),
        discreteColorSet_subset ht hω (γ u)⟩,
      fun _ _ hadj ↦ disjoint_discreteColorSet ht (hblue hadj)⟩

private def zeroColor {t ω : ℕ} (hω : 2 ≤ ω) : Fin (t ^ 2 + ω - 1) :=
  ⟨0, by omega⟩

private def initColorEmb {t ω : ℕ} (hω : 2 ≤ ω) (i : Fin t) :
    Fin (t - 1) ↪ Fin (t ^ 2 + ω - 1) where
  toFun r := ⟨1 + i.1 * (t - 1) + r.1, by
    have hr := r.isLt
    have hstep1 : 1 + i.1 * (t - 1) + r.1 ≤ (i.1 + 1) * (t - 1) := by
      rw [add_mul, one_mul]; omega
    have hstep2 : (i.1 + 1) * (t - 1) ≤ t * (t - 1) :=
      Nat.mul_le_mul_right (t - 1) i.isLt
    have hstep3 : t * (t - 1) ≤ t ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul_left t (Nat.sub_le t 1)
    omega⟩
  inj' r₁ r₂ heq := Fin.ext (by
    have hval := congrArg Fin.val heq
    dsimp at hval
    omega)

private lemma initColorEmb_val {t ω : ℕ} (hω : 2 ≤ ω) (i : Fin t) (r : Fin (t - 1)) :
    (initColorEmb hω i r).1 = 1 + i.1 * (t - 1) + r.1 := rfl

private def initDiscreteColoring {t ω : ℕ} (hω : 2 ≤ ω) (i : Fin t) :
    Finset (Fin (t ^ 2 + ω - 1)) :=
  insert (zeroColor hω)
    ((Finset.univ : Finset (Fin (t - 1))).map (initColorEmb hω i))

private lemma isDiscreteRedBlueState_init {t ω : ℕ} (hω : 2 ≤ ω) (hωt : ω ≤ t) :
    IsDiscreteRedBlueState t ω (⊤ : SimpleGraph (Fin t)) (⊥ : SimpleGraph (Fin t))
      (initDiscreteColoring hω) := by
  refine ⟨SimpleGraph.isTTree_top_fin t, bot_le, fun C hC ↦ ?_, fun i ↦ ?_,
    fun _ _ hadj ↦ False.elim hadj, fun i j hadj _ ↦ ?_⟩
  · obtain ⟨hle, _⟩ := SimpleGraph.isNClique_bot_iff.mp hC
    omega
  · have hnot : zeroColor hω ∉
        (Finset.univ : Finset (Fin (t - 1))).map (initColorEmb hω i) := by
      simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists]
      intro r hr
      have hval := congrArg Fin.val hr
      rw [initColorEmb_val] at hval
      simp [zeroColor] at hval
    rw [initDiscreteColoring, Finset.card_insert_of_notMem hnot, Finset.card_map,
      Finset.card_univ, Fintype.card_fin]
    omega
  · have hne : i ≠ j := by rwa [SimpleGraph.top_adj] at hadj
    have heq : initDiscreteColoring hω i ∩ initDiscreteColoring hω j = {zeroColor hω} := by
      ext x
      simp only [initDiscreteColoring, Finset.mem_inter, Finset.mem_insert, Finset.mem_map,
        Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun ⟨hi, hj⟩ ↦ ?_, fun hx ↦ by subst hx; exact ⟨Or.inl rfl, Or.inl rfl⟩⟩
      rcases hi with rfl | ⟨r₁, rfl⟩
      · rfl
      rcases hj with h0 | ⟨r₂, heq_x⟩
      · exact h0
      · exfalso
        have hval := congrArg Fin.val heq_x
        rw [initColorEmb_val, initColorEmb_val] at hval
        have hr₁ := r₁.isLt
        have hr₂ := r₂.isLt
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have hmul : (i.1 + 1) * (t - 1) ≤ j.1 * (t - 1) :=
            Nat.mul_le_mul_right (t - 1) hlt
          rw [add_mul, one_mul] at hmul
          omega
        · have hmul : (j.1 + 1) * (t - 1) ≤ i.1 * (t - 1) :=
            Nat.mul_le_mul_right (t - 1) hgt
          rw [add_mul, one_mul] at hmul
          omega
    rw [heq, Finset.card_singleton]

private lemma exists_red_color_finset {t ω n : ℕ} (hω : 2 ≤ ω)
    {H B : SimpleGraph (Fin n)} {γ : Fin n → Finset (Fin (t ^ 2 + ω - 1))}
    (hstate : IsDiscreteRedBlueState t ω H B γ)
    {K S : Finset (Fin n)} (hK : H.IsNClique t K) (hSK : S ⊆ K) :
    ∃ C_red : Finset (Fin (t ^ 2 + ω - 1)),
      C_red.card = t - S.card ∧
      C_red ⊆ K.biUnion γ ∧
      (∀ u ∈ K \ S, (C_red ∩ γ u).card = 1) ∧
      ∀ w ∈ S, Disjoint C_red (γ w) := by
  classical
  obtain ⟨_, _, _, hcard, hblue, hred⟩ := hstate
  let R : Finset (Fin n) := K \ S
  have hR_card : R.card = t - S.card := by
    rw [Finset.card_sdiff_of_subset hSK, hK.card_eq]
  have hex_c : ∀ u ∈ R, (γ u \ (K.erase u).biUnion γ).Nonempty := by
    intro u huR
    have huK : u ∈ K := (Finset.mem_sdiff.mp huR).1
    have hle_one : ∀ w ∈ K.erase u, (γ u ∩ γ w).card ≤ 1 := by
      intro w hw
      obtain ⟨hne, hwK⟩ := Finset.mem_erase.mp hw
      by_cases hadjB : B.Adj u w
      · rw [Finset.disjoint_iff_inter_eq_empty.mp (hblue hadjB), Finset.card_empty]
        exact Nat.zero_le 1
      · rw [hred (hK.isClique huK hwK hne.symm) hadjB]
    have hinter_card : (γ u ∩ (K.erase u).biUnion γ).card ≤ t - 1 := by
      calc (γ u ∩ (K.erase u).biUnion γ).card
          = ((K.erase u).biUnion fun w ↦ γ u ∩ γ w).card := by rw [Finset.inter_biUnion]
        _ ≤ ∑ w ∈ K.erase u, (γ u ∩ γ w).card := Finset.card_biUnion_le
        _ ≤ ∑ _w ∈ K.erase u, 1 := Finset.sum_le_sum hle_one
        _ = t - 1 := by simp [Finset.card_erase_of_mem huK, hK.card_eq]
    have ht1 : 1 ≤ t := hK.card_eq ▸ Finset.card_pos.mpr ⟨u, huK⟩
    have hsum := Finset.card_sdiff_add_card_inter (γ u) ((K.erase u).biUnion γ)
    have hcu : (γ u).card = t := hcard u
    exact Finset.card_pos.mp (by omega)
  let c : Fin n → Fin (t ^ 2 + ω - 1) := fun u ↦
    if hu : u ∈ R then (hex_c u hu).choose else zeroColor hω
  have hc_mem : ∀ u ∈ R, c u ∈ γ u := fun u hu ↦ by
    have hspec : c u ∈ γ u \ (K.erase u).biUnion γ := by
      simp only [c, hu, ↓reduceDIte]; exact (hex_c u hu).choose_spec
    exact (Finset.mem_sdiff.mp hspec).1
  have hc_notMem : ∀ u ∈ R, ∀ w ∈ K, w ≠ u → c u ∉ γ w := fun u hu w hwK hne hmem ↦ by
    have hspec : c u ∈ γ u \ (K.erase u).biUnion γ := by
      simp only [c, hu, ↓reduceDIte]; exact (hex_c u hu).choose_spec
    exact (Finset.mem_sdiff.mp hspec).2
      (Finset.mem_biUnion.mpr ⟨w, Finset.mem_erase.mpr ⟨hne, hwK⟩, hmem⟩)
  let C_red : Finset (Fin (t ^ 2 + ω - 1)) := R.image c
  have h_inj : Set.InjOn c (R : Set (Fin n)) := fun u₁ hu₁ u₂ hu₂ heq ↦ by
    by_contra hne
    exact hc_notMem u₁ hu₁ u₂ (Finset.sdiff_subset hu₂) (Ne.symm hne) (heq ▸ hc_mem u₂ hu₂)
  refine ⟨C_red, (Finset.card_image_of_injOn h_inj).trans hR_card, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨u, huR, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_biUnion.mpr ⟨u, Finset.sdiff_subset huR, hc_mem u huR⟩
  · intro u hu
    have heq : C_red ∩ γ u = {c u} := by
      ext x
      simp only [C_red, Finset.mem_inter, Finset.mem_image, Finset.mem_singleton]
      refine ⟨fun ⟨⟨u', hu', hxu'⟩, hxu⟩ ↦ ?_, fun hx ↦ hx ▸ ⟨⟨u, hu, rfl⟩, hc_mem u hu⟩⟩
      subst hxu'
      by_cases heq' : u' = u
      · rw [heq']
      · exact False.elim (hc_notMem u' hu' u (Finset.sdiff_subset hu) (Ne.symm heq') hxu)
    rw [heq, Finset.card_singleton]
  · intro w hwS
    rw [Finset.disjoint_left]
    intro x hx hxw
    obtain ⟨u, huR, rfl⟩ := Finset.mem_image.mp hx
    exact hc_notMem u huR w (hSK hwS) (fun h ↦ (Finset.mem_sdiff.mp huR).2 (h ▸ hwS)) hxw

private lemma card_biUnion_clique_add_le {t ω n : ℕ} (hω : 2 ≤ ω) (hωt : ω ≤ t)
    {H B : SimpleGraph (Fin n)} {γ : Fin n → Finset (Fin (t ^ 2 + ω - 1))}
    (hstate : IsDiscreteRedBlueState t ω H B γ)
    {K S : Finset (Fin n)} (hbob : IsLegalBobMove t ω H B K S) :
    (K.biUnion γ).card + S.card ≤ t ^ 2 + ω - 1 := by
  classical
  obtain ⟨_, _, _, hcard, hblue, hred⟩ := hstate
  have ht1 : 1 ≤ t := by omega
  have hK : H.IsNClique t K := hbob.isNClique
  have hSK : S ⊆ K := hbob.subset
  have hcf' : (attachFinCliqueGraph B S).CliqueFree (ω + 1) := hbob.cliqueFree
  let ℓ : ℕ := S.card
  have hℓt : ℓ ≤ t := (Finset.card_le_card hSK).trans_eq hK.card_eq
  by_cases hcase : ℓ ≤ ω - 1
  · have hF_le : (K.biUnion γ).card ≤ t ^ 2 := by
      calc (K.biUnion γ).card ≤ ∑ z ∈ K, (γ z).card := Finset.card_biUnion_le
        _ = ∑ _z ∈ K, t := Finset.sum_congr rfl fun z _ ↦ hcard z
        _ = K.card * t := by simp
        _ = t ^ 2 := by rw [hK.card_eq, sq]
    omega
  · let R : Finset (Fin n) := K \ S
    have hR_card : R.card = t - ℓ := by rw [Finset.card_sdiff_of_subset hSK, hK.card_eq]
    have hK_split : K = R ∪ S := (Finset.sdiff_union_of_subset hSK).symm
    have hR_le : (R.biUnion γ).card ≤ (t - ℓ) * t := by
      calc (R.biUnion γ).card ≤ ∑ u ∈ R, (γ u).card := Finset.card_biUnion_le
        _ = ∑ _u ∈ R, t := Finset.sum_congr rfl fun u _ ↦ hcard u
        _ = (t - ℓ) * t := by simp [hR_card]
    have hS_cf : ∀ T : Finset (Fin n), T ⊆ S → B.IsClique (T : Set (Fin n)) →
        T.card ≤ ω - 1 := by
      intro T hTS hTcl
      by_contra! hgt
      obtain ⟨T', hT'T, hT'card⟩ := Finset.exists_subset_card_eq (by omega : ω ≤ T.card)
      exact (attachFinCliqueGraph_cliqueFree_iff.mp hcf').2 T' (hT'T.trans hTS)
        ⟨hTcl.subset hT'T, hT'card⟩
    have hS_le : (S.biUnion γ).card ≤ ℓ * (t - 1) + (ω - 1) :=
      card_biUnion_le_of_cliqueFree (hK.isClique.subset hSK) (fun v _ ↦ hcard v)
        (fun _ _ _ _ hadj ↦ hblue hadj) (fun _ _ _ _ hH hB ↦ hred hH hB) hS_cf
    have hF_le : (K.biUnion γ).card ≤ (t - ℓ) * t + (ℓ * (t - 1) + (ω - 1)) := by
      calc (K.biUnion γ).card = ((R ∪ S).biUnion γ).card := by rw [← hK_split]
        _ = (R.biUnion γ ∪ S.biUnion γ).card := by rw [Finset.union_biUnion]
        _ ≤ (R.biUnion γ).card + (S.biUnion γ).card := Finset.card_union_le _ _
        _ ≤ (t - ℓ) * t + (ℓ * (t - 1) + (ω - 1)) := Nat.add_le_add hR_le hS_le
    have harith : (t - ℓ) * t + (ℓ * (t - 1) + (ω - 1)) + ℓ = t ^ 2 + ω - 1 := by
      have hω1 : 1 ≤ ω := by omega
      have h1 : 1 ≤ t ^ 2 + ω := by omega
      zify [hℓt, ht1, hω1, h1]
      ring
    omega

private lemma exists_next_discreteColorSet {t ω n : ℕ} (hω : 2 ≤ ω) (hωt : ω ≤ t)
    {H B : SimpleGraph (Fin n)} {γ : Fin n → Finset (Fin (t ^ 2 + ω - 1))}
    (hstate : IsDiscreteRedBlueState t ω H B γ)
    {K S : Finset (Fin n)} (hbob : IsLegalBobMove t ω H B K S) :
    ∃ γ_new : Finset (Fin (t ^ 2 + ω - 1)),
      γ_new.card = t ∧
      (∀ w ∈ S, Disjoint γ_new (γ w)) ∧
      IsDiscreteRedBlueState t ω (attachFinCliqueGraph H K) (attachFinCliqueGraph B S)
        (Fin.snoc γ γ_new) := by
  classical
  have hK : H.IsNClique t K := hbob.isNClique
  have hSK : S ⊆ K := hbob.subset
  have hℓt : S.card ≤ t := (Finset.card_le_card hSK).trans_eq hK.card_eq
  obtain ⟨C_red, hCred_card, hCred_sub_F, hCred_inter_R, hCred_disj_S⟩ :=
    exists_red_color_finset hω hstate hK hSK
  let F : Finset (Fin (t ^ 2 + ω - 1)) := K.biUnion γ
  have hF_bound : F.card + S.card ≤ t ^ 2 + ω - 1 :=
    card_biUnion_clique_add_le hω hωt hstate hbob
  have h_avail : S.card ≤ (Finset.univ \ F).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ F), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨C_extra, hCextra_sub, hCextra_card⟩ := Finset.exists_subset_card_eq h_avail
  have hCextra_disj_F : Disjoint C_extra F :=
    Finset.disjoint_left.mpr fun x hx hxF ↦ (Finset.mem_sdiff.mp (hCextra_sub hx)).2 hxF
  let γ_new : Finset (Fin (t ^ 2 + ω - 1)) := C_red ∪ C_extra
  have hdisj_re : Disjoint C_red C_extra := (hCextra_disj_F.mono_right hCred_sub_F).symm
  have hγ_new_card : γ_new.card = t := by
    rw [Finset.card_union_of_disjoint hdisj_re, hCred_card, hCextra_card]
    omega
  have hγ_new_disj_S : ∀ w ∈ S, Disjoint γ_new (γ w) := fun w hwS ↦
    Finset.disjoint_union_left.mpr ⟨hCred_disj_S w hwS,
      hCextra_disj_F.mono_right (Finset.subset_biUnion_of_mem γ (hSK hwS))⟩
  have hγ_new_inter_R : ∀ u ∈ K \ S, (γ_new ∩ γ u).card = 1 := fun u huR ↦ by
    have hdisj_u : Disjoint C_extra (γ u) :=
      hCextra_disj_F.mono_right (Finset.subset_biUnion_of_mem γ (Finset.sdiff_subset huR))
    rw [Finset.union_inter_distrib_right,
      Finset.disjoint_iff_inter_eq_empty.mp hdisj_u, Finset.union_empty]
    exact hCred_inter_R u huR
  obtain ⟨hisT, hle, _, hcard, hblue, hred⟩ := hstate
  refine ⟨γ_new, hγ_new_card, hγ_new_disj_S,
    isTTree_attachFinCliqueGraph hisT hK,
    attachFinCliqueGraph_mono hle hSK,
    hbob.cliqueFree,
    fun x ↦ ?_,
    fun x y hadjB ↦ ?_,
    fun x y hadjH hnotB ↦ ?_⟩
  · induction x using Fin.lastCases with
    | last => simpa [Fin.snoc_last] using hγ_new_card
    | cast j => simpa [Fin.snoc_castSucc] using hcard j
  · induction x using Fin.lastCases <;> induction y using Fin.lastCases
    · simp at hadjB
    · rename_i y
      simpa [Fin.snoc_last, Fin.snoc_castSucc] using
        hγ_new_disj_S y (attachFinCliqueGraph_adj_last_castSucc.mp hadjB)
    · rename_i x
      simpa [Fin.snoc_last, Fin.snoc_castSucc] using
        (hγ_new_disj_S x (attachFinCliqueGraph_adj_castSucc_last.mp hadjB)).symm
    · rename_i x y
      simpa [Fin.snoc_castSucc] using
        hblue (attachFinCliqueGraph_adj_castSucc_castSucc.mp hadjB)
  · induction x using Fin.lastCases <;> induction y using Fin.lastCases
    · simp at hadjH
    · rename_i y
      have hyK : y ∈ K := attachFinCliqueGraph_adj_last_castSucc.mp hadjH
      have hyS : y ∉ S := fun hyS ↦ hnotB (attachFinCliqueGraph_adj_last_castSucc.mpr hyS)
      simpa [Fin.snoc_last, Fin.snoc_castSucc] using
        hγ_new_inter_R y (Finset.mem_sdiff.mpr ⟨hyK, hyS⟩)
    · rename_i x
      have hxK : x ∈ K := attachFinCliqueGraph_adj_castSucc_last.mp hadjH
      have hxS : x ∉ S := fun hxS ↦ hnotB (attachFinCliqueGraph_adj_castSucc_last.mpr hxS)
      simpa [Fin.snoc_last, Fin.snoc_castSucc, Finset.inter_comm] using
        hγ_new_inter_R x (Finset.mem_sdiff.mpr ⟨hxK, hxS⟩)
    · rename_i x y
      simpa [Fin.snoc_castSucc] using
        hred (attachFinCliqueGraph_adj_castSucc_castSucc.mp hadjH)
          (fun hxy ↦ hnotB (attachFinCliqueGraph_adj_castSucc_castSucc.mpr hxy))

private lemma aliceWinsFrom_of_isDiscreteRedBlueState {t ω : ℕ} (hω : 2 ≤ ω) (hωt : ω ≤ t) :
    ∀ (rem i : ℕ) (H B : SimpleGraph (Fin (t + i)))
      (γ : Fin (t + i) → Finset (Fin (t ^ 2 + ω - 1))),
      IsDiscreteRedBlueState t ω H B γ →
      AliceWinsFrom t ω (Set.Ioo 0 ((t : ℝ) + ((ω : ℝ) - 1) / (t : ℝ))) i rem H B
        (fun u ↦ discreteColorSet t ω (γ u)) := by
  have ht1 : 1 ≤ t := by omega
  have hω1 : 1 ≤ ω := by omega
  intro rem
  induction rem with
  | zero => intro i H B γ _; simp
  | succ rem ih =>
    intro i H B γ hstate
    rw [aliceWinsFrom_succ_iff]
    intro K S hbob
    obtain ⟨γ_new, hcard, hdisj, hnext_state⟩ := exists_next_discreteColorSet hω hωt hstate hbob
    let A : Set ℝ := discreteColorSet t ω γ_new
    have halice : IsLegalAliceResponse
        (Set.Ioo 0 ((t : ℝ) + ((ω : ℝ) - 1) / (t : ℝ)))
        (fun u ↦ discreteColorSet t ω (γ u)) S A :=
      (isLegalAliceResponse_iff _ _ _ _).mpr
        ⟨measurableSet_discreteColorSet γ_new,
          volume_discreteColorSet_eq_one ht1 hcard,
          discreteColorSet_subset ht1 hω1 γ_new,
          fun w hwS ↦ disjoint_discreteColorSet ht1 (hdisj w hwS)⟩
    have hsnoc : Fin.snoc (α := fun _ ↦ Set ℝ) (fun u ↦ discreteColorSet t ω (γ u)) A =
        fun u ↦ discreteColorSet t ω
          (Fin.snoc (α := fun _ ↦ Finset (Fin (t ^ 2 + ω - 1))) γ γ_new u) := by
      funext u
      induction u using Fin.lastCases <;> simp [A, Fin.snoc_last, Fin.snoc_castSucc]
    refine ⟨A, halice, ?_⟩
    rw [hsnoc]
    exact ih (i + 1) (attachFinCliqueGraph H K) (attachFinCliqueGraph B S)
      (Fin.snoc γ γ_new) hnext_state

/-- For `2 ≤ ω ≤ t` and any horizon `N`, Alice has a winning strategy in the `N`-turn online
fractional coloring game for `(ω + 1)`-clique-free partial `t`-trees using the open interval
`Set.Ioo 0 (t + (ω - 1) / t)` of measure `t + (ω - 1) / t`. -/
theorem aliceHasWinningStrategy_upperBound {t ω : ℕ} (hω : 2 ≤ ω) (hωt : ω ≤ t) (N : ℕ) :
    AliceHasWinningStrategy t ω N (Set.Ioo 0 ((t : ℝ) + ((ω : ℝ) - 1) / (t : ℝ))) := by
  have ht1 : 1 ≤ t := by omega
  have hω1 : 1 ≤ ω := by omega
  have hinit := isDiscreteRedBlueState_init hω hωt
  exact (aliceHasWinningStrategy_iff _ _ _ _).mpr
    ⟨fun u ↦ discreteColorSet t ω (initDiscreteColoring hω u),
      isValidGamePosition_of_isDiscreteRedBlueState ht1 hω1 hinit,
      aliceWinsFrom_of_isDiscreteRedBlueState hω hωt N 0 ⊤ ⊥
        (initDiscreteColoring hω) hinit⟩

end DiscreteStrategy

/-! ### 3. Fractional Chromatic Number Upper Bounds and Corollaries -/

section UpperBounds

open SimpleGraph

/-- Every finite graph `G` with `G.treewidth ≤ t` and `G.cliqueNum ≤ ω` (where `1 ≤ t` and
`2 ≤ ω ≤ t`) satisfies `G.fractionalChromaticNumber ≤ t + (ω - 1) / t`. -/
theorem fractionalChromaticNumber_le_upperBound {V : Type*} [Fintype V] (G : SimpleGraph V)
    {t ω : ℕ} (ht : 1 ≤ t) (hω : 2 ≤ ω) (hωt : ω ≤ t)
    (htw : G.treewidth ≤ t) (hcl : G.cliqueNum ≤ ω) :
    G.fractionalChromaticNumber ≤ (t : ℝ) + ((ω : ℝ) - 1) / (t : ℝ) := by
  let k : ℝ := (t : ℝ) + ((ω : ℝ) - 1) / (t : ℝ)
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hω_ge : (2 : ℝ) ≤ (ω : ℝ) := Nat.ofNat_le_cast.mpr hω
  have hk_nonneg : 0 ≤ k := add_nonneg ht_pos.le (div_nonneg (by linarith) ht_pos.le)
  have hC_fin : volume (Set.Ioo 0 k) ≠ ⊤ := by simp [Real.volume_Ioo]
  have hle := fractionalChromaticNumber_le_of_aliceHasWinningStrategy hω htw hcl hC_fin
    fun N _ ↦ aliceHasWinningStrategy_upperBound hω hωt N
  rwa [Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hk_nonneg] at hle

/-- Exact-treewidth form of `fractionalChromaticNumber_le_upperBound`: if `G` has treewidth
`t ≥ 1` and clique number at most `ω` with `2 ≤ ω ≤ t`, then
`G.fractionalChromaticNumber ≤ t + (ω - 1) / t`. -/
theorem fractionalChromaticNumber_le_of_treewidth_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    {t ω : ℕ} (ht : 1 ≤ t) (hω : 2 ≤ ω) (hωt : ω ≤ t)
    (htw : G.treewidth = t) (hcl : G.cliqueNum ≤ ω) :
    G.fractionalChromaticNumber ≤ (t : ℝ) + ((ω : ℝ) - 1) / (t : ℝ) :=
  fractionalChromaticNumber_le_upperBound G ht hω hωt htw.le hcl

/-- Boundary case `ω = t`: every finite graph `G` with `G.treewidth ≤ t` and `G.cliqueNum ≤ t`
(`2 ≤ t`) satisfies `G.fractionalChromaticNumber ≤ t + 1 - 1 / t`. -/
theorem fractionalChromaticNumber_le_of_cliqueNum_le_treewidth {V : Type*} [Fintype V]
    (G : SimpleGraph V) {t : ℕ} (ht : 2 ≤ t)
    (htw : G.treewidth ≤ t) (hcl : G.cliqueNum ≤ t) :
    G.fractionalChromaticNumber ≤ (t : ℝ) + 1 - 1 / (t : ℝ) := by
  have ht1 : 1 ≤ t := by omega
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
  have hle := fractionalChromaticNumber_le_upperBound G ht1 ht le_rfl htw hcl
  have hid : (t : ℝ) + ((t : ℝ) - 1) / (t : ℝ) = (t : ℝ) + 1 - 1 / (t : ℝ) := by
    field_simp [ht_pos.ne']
    ring
  exact hle.trans_eq hid

/-- Gap below the complete graph `K_{t + 1}`: for every finite graph `G` with `G.treewidth ≤ t`
and `G.cliqueNum ≤ ω` (`1 ≤ t`, `2 ≤ ω ≤ t`), the fractional chromatic number of `G` is at least
`(t - ω + 1) / t` below `(⊤ : SimpleGraph (Fin (t + 1))).fractionalChromaticNumber`. -/
theorem completeGraph_sub_fractionalChromaticNumber_ge {V : Type*} [Fintype V] (G : SimpleGraph V)
    {t ω : ℕ} (ht : 1 ≤ t) (hω : 2 ≤ ω) (hωt : ω ≤ t)
    (htw : G.treewidth ≤ t) (hcl : G.cliqueNum ≤ ω) :
    (⊤ : SimpleGraph (Fin (t + 1))).fractionalChromaticNumber - G.fractionalChromaticNumber ≥
      ((t : ℝ) - (ω : ℝ) + 1) / (t : ℝ) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have htop : (⊤ : SimpleGraph (Fin (t + 1))).fractionalChromaticNumber = (t : ℝ) + 1 := by
    rw [SimpleGraph.fractionalChromaticNumber_top, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  have hG := fractionalChromaticNumber_le_upperBound G ht hω hωt htw hcl
  have hid : ((t : ℝ) + 1) - ((t : ℝ) + ((ω : ℝ) - 1) / (t : ℝ)) =
      ((t : ℝ) - (ω : ℝ) + 1) / (t : ℝ) := by
    field_simp [ht_pos.ne']
    ring
  linarith

/-- Linear-gap corollary: when `0 < c < 1 / 2`, `1 ≤ t`, `G.treewidth ≤ t`, and
`G.cliqueNum ≤ ⌊(1 - c) * t⌋₊`, we have `G.fractionalChromaticNumber < t + 1 - c`. -/
theorem fractionalChromaticNumber_lt_of_cliqueNum_le_floor {V : Type*} [Fintype V]
    (G : SimpleGraph V) {t : ℕ} {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1 / 2) (ht : 1 ≤ t)
    (htw : G.treewidth ≤ t) (hcl : G.cliqueNum ≤ ⌊(1 - c) * (t : ℝ)⌋₊) :
    G.fractionalChromaticNumber < (t : ℝ) + 1 - c := by
  let ω : ℕ := ⌊(1 - c) * (t : ℝ)⌋₊
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  by_cases hfloor : 2 ≤ ω
  · have hωt : ω ≤ t := Nat.floor_le_of_le (by nlinarith)
    have hω_le : (ω : ℝ) ≤ (1 - c) * (t : ℝ) :=
      Nat.floor_le (mul_nonneg (by linarith) ht_pos.le)
    have hdiv_lt : ((ω : ℝ) - 1) / (t : ℝ) < 1 - c :=
      (div_lt_iff₀ ht_pos).mpr (by linarith)
    exact (fractionalChromaticNumber_le_upperBound G ht hfloor hωt htw hcl).trans_lt
      (by linarith)
  · classical
    have hclω : G.cliqueNum ≤ ω := hcl
    have hbot : G = ⊥ := by
      ext u v; simp only [SimpleGraph.bot_adj, iff_false]; intro hadj
      have hcard : ({u, v} : Finset V).card = 2 := Finset.card_pair (G.ne_of_adj hadj)
      have hcl2 : G.IsClique (({u, v} : Finset V) : Set V) := by
        simp [SimpleGraph.isClique_iff, Set.Pairwise, hadj, hadj.symm]
      have := hcl2.card_le_cliqueNum
      omega
    have hcol : G.Colorable 1 := ⟨SimpleGraph.Coloring.mk (fun _ ↦ (0 : Fin 1))
      fun hadj ↦ False.elim (by rw [hbot] at hadj; exact hadj)⟩
    have hle1 : G.fractionalChromaticNumber ≤ 1 := by
      simpa using G.fractionalChromaticNumber_le_natCast_of_colorable hcol
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := Nat.one_le_cast.mpr ht
    linarith

/-- Linear-gap corollary relative to `K_{t + 1}`: under the hypotheses of
`fractionalChromaticNumber_lt_of_cliqueNum_le_floor`, the gap
`(⊤ : SimpleGraph (Fin (t + 1))).fractionalChromaticNumber - G.fractionalChromaticNumber` is
strictly greater than `c`. -/
theorem completeGraph_sub_fractionalChromaticNumber_gt_of_cliqueNum_le_floor
    {V : Type*} [Fintype V] (G : SimpleGraph V) {t : ℕ} {c : ℝ}
    (hc0 : 0 < c) (hc1 : c < 1 / 2) (ht : 1 ≤ t)
    (htw : G.treewidth ≤ t) (hcl : G.cliqueNum ≤ ⌊(1 - c) * (t : ℝ)⌋₊) :
    (⊤ : SimpleGraph (Fin (t + 1))).fractionalChromaticNumber -
      G.fractionalChromaticNumber > c := by
  have htop : (⊤ : SimpleGraph (Fin (t + 1))).fractionalChromaticNumber = (t : ℝ) + 1 := by
    rw [SimpleGraph.fractionalChromaticNumber_top, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  have hlt := fractionalChromaticNumber_lt_of_cliqueNum_le_floor G hc0 hc1 ht htw hcl
  linarith

private lemma treewidth_cycleGraph_five : (cycleGraph 5).treewidth = 2 := by
  apply le_antisymm
  · let H₂ : SimpleGraph (Fin 2) := ⊤
    let H₃ : SimpleGraph (Fin 3) := attachFinCliqueGraph H₂ {0, 1}
    let H₄ : SimpleGraph (Fin 4) := attachFinCliqueGraph H₃ {0, 2}
    let H₅ : SimpleGraph (Fin 5) := attachFinCliqueGraph H₄ {0, 3}
    have hH₂ : H₂.IsTTree 2 := SimpleGraph.isTTree_top_fin 2
    have hK₂ : H₂.IsNClique 2 {0, 1} := ⟨by
      rw [Finset.coe_insert, Finset.coe_singleton, SimpleGraph.isClique_pair]; exact fun h ↦ h,
      by decide⟩
    have hH₃ : H₃.IsTTree 2 := isTTree_attachFinCliqueGraph hH₂ hK₂
    have hK₃ : H₃.IsNClique 2 {0, 2} := ⟨by
      rw [Finset.coe_insert, Finset.coe_singleton, SimpleGraph.isClique_pair]
      intro _; change (attachFinCliqueGraph H₂ {0, 1}).Adj (0 : Fin 2).castSucc (Fin.last 2)
      exact attachFinCliqueGraph_adj_castSucc_last.mpr (by decide), by decide⟩
    have hH₄ : H₄.IsTTree 2 := isTTree_attachFinCliqueGraph hH₃ hK₃
    have hK₄ : H₄.IsNClique 2 {0, 3} := ⟨by
      rw [Finset.coe_insert, Finset.coe_singleton, SimpleGraph.isClique_pair]
      intro _; change (attachFinCliqueGraph H₃ {0, 2}).Adj (0 : Fin 3).castSucc (Fin.last 3)
      exact attachFinCliqueGraph_adj_castSucc_last.mpr (by decide), by decide⟩
    have hH₅ : H₅.IsTTree 2 := isTTree_attachFinCliqueGraph hH₄ hK₄
    have hle : cycleGraph 5 ≤ H₅ := by
      have h01 : H₅.Adj 0 1 := by
        change (attachFinCliqueGraph H₄ {0, 3}).Adj
          (0 : Fin 2).castSucc.castSucc.castSucc (1 : Fin 2).castSucc.castSucc.castSucc
        rw [attachFinCliqueGraph_adj_castSucc_castSucc,
          attachFinCliqueGraph_adj_castSucc_castSucc,
          attachFinCliqueGraph_adj_castSucc_castSucc, SimpleGraph.top_adj]
        decide
      have h12 : H₅.Adj 1 2 := by
        change (attachFinCliqueGraph H₄ {0, 3}).Adj
          (1 : Fin 2).castSucc.castSucc.castSucc (Fin.last 2).castSucc.castSucc
        rw [attachFinCliqueGraph_adj_castSucc_castSucc,
          attachFinCliqueGraph_adj_castSucc_castSucc, attachFinCliqueGraph_adj_castSucc_last]
        decide
      have h23 : H₅.Adj 2 3 := by
        change (attachFinCliqueGraph H₄ {0, 3}).Adj
          (2 : Fin 3).castSucc.castSucc (Fin.last 3).castSucc
        rw [attachFinCliqueGraph_adj_castSucc_castSucc, attachFinCliqueGraph_adj_castSucc_last]
        decide
      have h34 : H₅.Adj 3 4 := by
        change (attachFinCliqueGraph H₄ {0, 3}).Adj (3 : Fin 4).castSucc (Fin.last 4)
        exact attachFinCliqueGraph_adj_castSucc_last.mpr (by decide)
      have h04 : H₅.Adj 0 4 := by
        change (attachFinCliqueGraph H₄ {0, 3}).Adj (0 : Fin 4).castSucc (Fin.last 4)
        exact attachFinCliqueGraph_adj_castSucc_last.mpr (by decide)
      intro u v hadj
      fin_cases u <;> fin_cases v <;> first
        | exact absurd hadj (by decide)
        | exact h01 | exact h01.symm | exact h12 | exact h12.symm | exact h23
        | exact h23.symm | exact h34 | exact h34.symm | exact h04 | exact h04.symm
    exact (SimpleGraph.treewidth_mono hle).trans hH₅.treewidth_le
  · by_contra! hlt
    exact SimpleGraph.not_isChordal_cycleGraph_five
      (SimpleGraph.treewidth_le_one_iff_isAcyclic.mp (by omega)).isChordal

/-- Non-vacuity and tightness witness at `t = 2, ω = 2`: the `5`-cycle `cycleGraph 5` has
treewidth `2`, clique number `2`, and fractional chromatic number `5 / 2 = 2 + (2 - 1) / 2`,
attaining the upper bound of `fractionalChromaticNumber_le_upperBound` with equality. -/
theorem fractionalChromaticNumber_cycleGraph_five_eq_upperBound :
    (cycleGraph 5).treewidth = 2 ∧
      (cycleGraph 5).cliqueNum = 2 ∧
      (cycleGraph 5).fractionalChromaticNumber = (2 : ℝ) + ((2 : ℝ) - 1) / (2 : ℝ) := by
  refine ⟨treewidth_cycleGraph_five, SimpleGraph.cliqueNum_cycleGraph_five, ?_⟩
  rw [← SimpleGraph.measurableFractionalChromaticNumber_eq_fractionalChromaticNumber,
    SimpleGraph.measurableFractionalChromaticNumber_cycleGraph_five]
  norm_num

end UpperBounds

end Papers.arxiv_2302_09028
