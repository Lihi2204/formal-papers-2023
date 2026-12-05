module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dániel Keliger, László Lovász, Tamás Móri, and Gergely Ódor,
"Switchover phenomenon for general graphs", arXiv:2304.11971v1
(https://arxiv.org/abs/2304.11971; Journal of Graph Theory, 2024-10-08,
DOI 10.1002/jgt.23184). Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2304_11971.Expansion

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Large-Beta Lower Bound for Uniform Seeding

Formalization of Lemma 2.12 (`LEM:LARGE-BETA-STRONG`) and Remark 2.13 (`r:large_beta`) from
`swtichover_2023_april.tex`.

## Main declarations

- **Hypergeometric non-intersection probabilities**: `uniSubsetMeasure_real_disjoint`,
  `choose_sdiff_div_choose_eq_prod`, `choose_sdiff_div_choose_eq_zero`,
  `uniSubsetMeasure_real_disjoint_eq_prod`, `uniSubsetMeasure_real_disjoint_eq_zero`.
- **Fixed-percolation inequality (`ES-MAIN`)**: `integral_infectedSet_sub_ge_of_fixed_graph`.
- **Percolation expectations and induced-subgraph restriction**:
  `bondMeasure_real_neighborSet_empty`, `integral_card_isolated_compl_eq_sum`,
  `integral_card_isolated_compl_ge`, `restrictBondConfig`, `restrictBondConfig_apply`,
  `map_restrictBondConfig_bondMeasure`, `largestCompSize_bondOpenGraph_restrict_le`.
- **Large-beta lower bound (`LEM:LARGE-BETA-STRONG`)**:
  `expectedInfectedRand_sub_ge_of_largeBeta`.
- **Quantitative parameter selection and asymptotic consequence (`r:large_beta`)**:
  `exists_largeBeta_gap_param`, `eventually_expectedInfectedRand_sub_ge_of_largeBeta`.

## Source correspondence

- `swtichover_2023_april.tex`:
  - `\label{LEM:LARGE-BETA-STRONG}` and `\label{eq:lemma_main}` (lines 448–460, proof lines
    758–874): `uniSubsetMeasure_real_disjoint`, `integral_infectedSet_sub_ge_of_fixed_graph`,
    `integral_card_isolated_compl_ge`,
    `expectedInfectedRand_sub_ge_of_largeBeta`.
  - `\label{r:large_beta}` (lines 462–475): `exists_largeBeta_gap_param`,
    `eventually_expectedInfectedRand_sub_ge_of_largeBeta`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_11971

open SimpleGraph MeasureTheory ProbabilityTheory

/-! ### Hypergeometric non-intersection probabilities -/

section HypergeometricDisjoint

/-- Under the uniform distribution on `k`-element subsets of `L`, the probability of being
disjoint from `A` equals `((L \ A).card.choose k) / (L.card.choose k)`. -/
theorem uniSubsetMeasure_real_disjoint {V : Type*} [DecidableEq V]
    [MeasurableSingletonClass (Finset V)] (L A : Finset V) (k : ℕ) :
    (uniSubsetMeasure L k).real {S : Finset V | Disjoint S A} =
      ((L \ A).card.choose k : ℝ) / (L.card.choose k : ℝ) := by
  have hmeas : MeasurableSet (L.powersetCard k : Set (Finset V)) :=
    (L.powersetCard k).measurableSet
  have hinter : (L.powersetCard k : Set (Finset V)) ∩ {S : Finset V | Disjoint S A} =
      ((L \ A).powersetCard k : Set (Finset V)) := by
    ext S
    simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_powersetCard, Set.mem_ofPred_eq,
      Finset.subset_sdiff]
    tauto
  rw [uniSubsetMeasure_def, measureReal_def, uniformOn, cond_apply hmeas, hinter,
    Measure.count_apply_finset, Measure.count_apply_finset, Finset.card_powersetCard,
    Finset.card_powersetCard, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, inv_mul_eq_div]

/-- Product formula for the binomial ratio `((m - d).choose k) / (m.choose k)` when
`k ≤ m - d`. -/
theorem choose_sdiff_div_choose_eq_prod {m d k : ℕ} (hd : d ≤ m) (hk : k ≤ m - d) :
    (((m - d).choose k : ℝ) / (m.choose k : ℝ)) =
      ∏ i ∈ Finset.range k, (1 - (d : ℝ) / ((m : ℝ) - (i : ℝ))) := by
  have hkm : k ≤ m := hk.trans (Nat.sub_le m d)
  have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hdesc : (((m - d).choose k : ℝ) / (m.choose k : ℝ)) =
      ((m - d).descFactorial k : ℝ) / (m.descFactorial k : ℝ) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.cast_mul, Nat.cast_mul, mul_div_mul_left _ _ hfac_ne]
  rw [hdesc, Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range,
    Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hik : i < k := Finset.mem_range.mp hi
  have hmi_pos : (0 : ℝ) < (m : ℝ) - (i : ℝ) := by
    have : (i : ℝ) < (m : ℝ) := by exact_mod_cast lt_of_lt_of_le hik hkm
    linarith
  rw [Nat.cast_sub (hik.le.trans hk), Nat.cast_sub hd, Nat.cast_sub (hik.le.trans hkm)]
  field_simp [hmi_pos.ne']
  ring

/-- The binomial ratio `((m - d).choose k) / (m.choose k)` vanishes when `m - d < k`. -/
theorem choose_sdiff_div_choose_eq_zero {m d k : ℕ} (hk : m - d < k) :
    (((m - d).choose k : ℝ) / (m.choose k : ℝ)) = 0 := by
  rw [Nat.choose_eq_zero_of_lt hk, Nat.cast_zero, zero_div]

/-- Product representation of the non-intersection probability under `uniSubsetMeasure L k`
when `k ≤ (L \ A).card`. -/
theorem uniSubsetMeasure_real_disjoint_eq_prod {V : Type*} [DecidableEq V]
    [MeasurableSingletonClass (Finset V)] (L A : Finset V) {k : ℕ} (hk : k ≤ (L \ A).card) :
    (uniSubsetMeasure L k).real {S : Finset V | Disjoint S A} =
      ∏ i ∈ Finset.range k, (1 - ((L ∩ A).card : ℝ) / ((L.card : ℝ) - (i : ℝ))) := by
  have hsdiff : (L \ A).card = L.card - (L ∩ A).card := by
    have := Finset.card_sdiff_add_card_inter L A
    omega
  rw [uniSubsetMeasure_real_disjoint L A k, hsdiff]
  exact choose_sdiff_div_choose_eq_prod (Finset.card_le_card Finset.inter_subset_left)
    (hsdiff ▸ hk)

/-- The non-intersection probability under `uniSubsetMeasure L k` vanishes when
`(L \ A).card < k`. -/
theorem uniSubsetMeasure_real_disjoint_eq_zero {V : Type*} [DecidableEq V]
    [MeasurableSingletonClass (Finset V)] (L A : Finset V) {k : ℕ} (hk : (L \ A).card < k) :
    (uniSubsetMeasure L k).real {S : Finset V | Disjoint S A} = 0 := by
  rw [uniSubsetMeasure_real_disjoint L A k, Nat.choose_eq_zero_of_lt hk, Nat.cast_zero, zero_div]

end HypergeometricDisjoint

/-! ### Fixed-percolation inequality (`ES-MAIN`) -/

section FixedPercolation

private noncomputable def compFinset {V : Type*} [Fintype V] (H : SimpleGraph V)
    (comp : H.ConnectedComponent) : Finset V :=
  (Set.toFinite comp.supp).toFinset

private lemma coe_compFinset {V : Type*} [Fintype V] (H : SimpleGraph V)
    (comp : H.ConnectedComponent) : (compFinset H comp : Set V) = comp.supp :=
  Set.Finite.coe_toFinset (Set.toFinite comp.supp)

private lemma card_compFinset {V : Type*} [Fintype V] (H : SimpleGraph V)
    (comp : H.ConnectedComponent) : (compFinset H comp).card = comp.supp.ncard := by
  rw [← Set.ncard_coe_finset, coe_compFinset]

private lemma card_inter_compFinset {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    (C : Finset V) (comp : H.ConnectedComponent) :
    (C ∩ compFinset H comp).card = (comp.supp ∩ (C : Set V)).ncard := by
  rw [← Set.ncard_coe_finset, Finset.coe_inter, coe_compFinset, Set.inter_comm]

private lemma sum_ncard_inter_connectedComponent {V : Type*} [Finite V] (H : SimpleGraph V)
    [Fintype H.ConnectedComponent] (C : Finset V) :
    ∑ comp : H.ConnectedComponent, (comp.supp ∩ (C : Set V)).ncard = C.card := by
  classical
  let _ := Fintype.ofFinite V
  have hbi : C = Finset.univ.biUnion fun comp : H.ConnectedComponent ↦ C ∩ compFinset H comp := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter, compFinset,
      Set.Finite.mem_toFinset, ConnectedComponent.mem_supp_iff]
    exact ⟨fun hv ↦ ⟨H.connectedComponentMk v, hv, rfl⟩, fun ⟨_, hv, _⟩ ↦ hv⟩
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset H.ConnectedComponent) :
      Set H.ConnectedComponent) fun comp ↦ C ∩ compFinset H comp := by
    intro c₁ _ c₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv₁ hv₂
    exact Set.disjoint_left.mp (H.pairwise_disjoint_supp_connectedComponent hne)
      (by simpa [compFinset] using (Finset.mem_inter.mp hv₁).2)
      (by simpa [compFinset] using (Finset.mem_inter.mp hv₂).2)
  calc
    ∑ comp : H.ConnectedComponent, (comp.supp ∩ (C : Set V)).ncard
        = ∑ comp : H.ConnectedComponent, (C ∩ compFinset H comp).card :=
      Finset.sum_congr rfl fun comp _ ↦ (card_inter_compFinset H C comp).symm
    _ = (Finset.univ.biUnion fun comp : H.ConnectedComponent ↦ C ∩ compFinset H comp).card :=
      (Finset.card_biUnion hdisj).symm
    _ = C.card := by rw [← hbi]

private lemma integral_ncard_infectedSet_eq_sum_comp {V : Type*} [Fintype V]
    (H : SimpleGraph V) [Fintype H.ConnectedComponent] (L : Finset V) {k : ℕ} (hk : k ≤ L.card) :
    ∫ S, ((infectedSet H (S : Set V)).ncard : ℝ) ∂uniSubsetMeasure L k =
      ∑ comp : H.ConnectedComponent, (comp.supp.ncard : ℝ) *
        (1 - (uniSubsetMeasure L k).real {S : Finset V | Disjoint S (compFinset H comp)}) := by
  classical
  rw [integral_uniSubsetMeasure]
  simp_rw [ncard_infectedSet_eq_sum_connectedComponent H]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun comp _ ↦ ?_
  have hchoose_pos : (0 : ℝ) < (L.card.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have hiff : ∀ S : Finset V,
      (comp.supp ∩ (S : Set V)).Nonempty ↔ ¬Disjoint S (compFinset H comp) := fun S ↦ by
    rw [← coe_compFinset H comp, Finset.not_disjoint_iff]
    exact ⟨fun ⟨v, h1, h2⟩ ↦ ⟨v, h2, h1⟩, fun ⟨v, h1, h2⟩ ↦ ⟨v, h2, h1⟩⟩
  have hsum : ∑ S ∈ L.powersetCard k,
      (if (comp.supp ∩ (S : Set V)).Nonempty then (comp.supp.ncard : ℝ) else 0) =
      (comp.supp.ncard : ℝ) * (((L.powersetCard k).filter fun S ↦
        ¬Disjoint S (compFinset H comp)).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases h : (comp.supp ∩ (S : Set V)).Nonempty
    · have hnd : ¬Disjoint S (compFinset H comp) := (hiff S).mp h
      simp [h, hnd]
    · have hd : Disjoint S (compFinset H comp) := not_not.mp (mt (hiff S).mpr h)
      simp [h, hd]
  have hcomp_card :
      (((L.powersetCard k).filter fun S ↦ ¬Disjoint S (compFinset H comp)).card : ℝ) =
      (L.card.choose k : ℝ) - ((L \ compFinset H comp).card.choose k : ℝ) := by
    have hadd := Finset.card_filter_add_card_filter_not (s := L.powersetCard k)
      (p := fun S ↦ Disjoint S (compFinset H comp))
    have hfilt : (L.powersetCard k).filter (fun S ↦ Disjoint S (compFinset H comp)) =
        (L \ compFinset H comp).powersetCard k := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_sdiff]
      tauto
    rw [hfilt, Finset.card_powersetCard, Finset.card_powersetCard] at hadd
    have hcast : ((L \ compFinset H comp).card.choose k : ℝ) +
        (((L.powersetCard k).filter fun S ↦ ¬Disjoint S (compFinset H comp)).card : ℝ) =
        (L.card.choose k : ℝ) := by exact_mod_cast hadd
    linarith
  rw [hsum, Finset.card_powersetCard, hcomp_card, uniSubsetMeasure_real_disjoint]
  field_simp [hchoose_pos.ne']

private lemma choose_pred_div_choose {m k : ℕ} (hm : 1 ≤ m) (hk : k ≤ m) :
    (((m - 1).choose k : ℝ) / (m.choose k : ℝ)) = 1 - (k : ℝ) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hchoose_pos : (0 : ℝ) < (m.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hdesc_id : m * (m - 1).descFactorial k = m.descFactorial k * (m - k) := by
    cases m with
    | zero => omega
    | succ m' =>
      rw [Nat.succ_sub_one, ← Nat.succ_descFactorial_succ, Nat.descFactorial_succ, mul_comm]
  have hchoose_id : (m : ℝ) * ((m - 1).choose k : ℝ) =
      (m.choose k : ℝ) * ((m : ℝ) - (k : ℝ)) := by
    have hcast : (m : ℝ) * ((m - 1).descFactorial k : ℝ) =
        (m.descFactorial k : ℝ) * ((m : ℝ) - (k : ℝ)) := by
      rw [← Nat.cast_sub hk]
      exact_mod_cast hdesc_id
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.cast_mul, Nat.cast_mul] at hcast
    exact mul_left_cancel₀ hfac_ne (by linarith)
  field_simp [hm_pos.ne', hchoose_pos.ne']
  linarith

/-- Fixed-percolation inequality (`ES-MAIN`): for any fixed graph `H` on a finite vertex set `V`,
central region `C` with `0 < k < |C| < |V|`, and any connected component `H₁` of `H` maximizing
`|H₁ ∩ C|`, the difference between uniform and central expected infected sizes satisfies the
four-part component lower bound. -/
theorem integral_infectedSet_sub_ge_of_fixed_graph {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) {C : Finset V} {k : ℕ}
    (hk : 0 < k) (hkC : k < C.card) (hCn : C.card < Fintype.card V)
    (H₁ : H.ConnectedComponent)
    (hH₁_max : ∀ comp : H.ConnectedComponent,
      (comp.supp ∩ (C : Set V)).ncard ≤ (H₁.supp ∩ (C : Set V)).ncard) :
    let n : ℝ := (Fintype.card V : ℝ)
    let c : ℝ := (C.card : ℝ) / n
    let s : ℝ := (k : ℝ) / n
    let V₂ : Finset V := Cᶜ.filter fun v : V ↦ H.neighborSet v = ∅
    ∫ S, ((infectedSet H (S : Set V)).ncard : ℝ) ∂uniSubsetMeasure (Finset.univ : Finset V) k -
      ∫ S, ((infectedSet H (S : Set V)).ncard : ℝ) ∂uniSubsetMeasure C k ≥
      -n * Real.exp (-((H₁.supp.ncard : ℝ) * (k : ℝ) / n)) +
        ((k : ℝ) / n) * (V₂.card : ℝ) -
        (1 / (c - s)) * ((C.card : ℝ) - ((H₁.supp ∩ (C : Set V)).ncard : ℝ)) := by
  classical
  dsimp only
  set n : ℝ := (Fintype.card V : ℝ)
  set c : ℝ := (C.card : ℝ) / n
  set s : ℝ := (k : ℝ) / n
  set V₂ : Finset V := Cᶜ.filter fun v : V ↦ H.neighborSet v = ∅
  have hn_pos : 0 < n := Nat.cast_pos.mpr (by omega)
  have hk_le_C : k ≤ C.card := hkC.le
  have hk_le_n : k ≤ Fintype.card V := hkC.le.trans hCn.le
  have hcs_eq : c - s = ((C.card : ℝ) - (k : ℝ)) / n := by simp only [c, s, sub_div]
  have hrk_pos : 0 < (C.card : ℝ) - (k : ℝ) := by
    have : (k : ℝ) < (C.card : ℝ) := by exact_mod_cast hkC
    linarith
  have hcs_pos : 0 < c - s := hcs_eq ▸ div_pos hrk_pos hn_pos
  have : IsProbabilityMeasure (uniSubsetMeasure (Finset.univ : Finset V) k) :=
    isProbabilityMeasure_uniSubsetMeasure (by simpa using hk_le_n)
  have : IsProbabilityMeasure (uniSubsetMeasure C k) :=
    isProbabilityMeasure_uniSubsetMeasure hk_le_C
  let p : H.ConnectedComponent → ℝ := fun comp ↦
    (uniSubsetMeasure (Finset.univ : Finset V) k).real
      {S : Finset V | Disjoint S (compFinset H comp)}
  let q : H.ConnectedComponent → ℝ := fun comp ↦
    (uniSubsetMeasure C k).real {S : Finset V | Disjoint S (compFinset H comp)}
  let h : H.ConnectedComponent → ℕ := fun comp ↦ comp.supp.ncard
  let ccomp : H.ConnectedComponent → ℕ := fun comp ↦ (comp.supp ∩ (C : Set V)).ncard
  have hh_le_n : ∀ comp, (h comp : ℝ) ≤ n := fun comp ↦ by
    have hnat : h comp ≤ Fintype.card V := by
      simpa [h, Set.ncard_univ, Nat.card_eq_fintype_card] using
        Set.ncard_le_ncard (Set.subset_univ comp.supp) Set.finite_univ
    dsimp only [n]
    exact_mod_cast hnat
  have hfac_nn : ∀ comp, k ≤ (Finset.univ \ compFinset H comp).card →
      ∀ i ∈ Finset.range k, 0 ≤ 1 - (h comp : ℝ) / (n - (i : ℝ)) := by
    intro comp hcard i hi
    have hik : i < k := Finset.mem_range.mp hi
    have hsdiff : (Finset.univ \ compFinset H comp).card + h comp = Fintype.card V := by
      dsimp only [h]
      rw [← card_compFinset H comp]
      simpa [Finset.univ_inter] using
        Finset.card_sdiff_add_card_inter (Finset.univ : Finset V) (compFinset H comp)
    have hhi_le : (h comp : ℝ) ≤ n - (i : ℝ) := by
      have : h comp ≤ Fintype.card V - i := by omega
      simpa [n, Nat.cast_sub (hik.le.trans hk_le_n)] using (Nat.cast_le (α := ℝ)).mpr this
    have hni_pos : 0 < n - (i : ℝ) := by
      have hi_lt : (i : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast lt_of_lt_of_le hik hk_le_n
      dsimp only [n]
      linarith
    linarith [(div_le_one hni_pos).mpr hhi_le]
  have hdiff :
      ∫ S, ((infectedSet H (S : Set V)).ncard : ℝ) ∂uniSubsetMeasure (Finset.univ : Finset V) k -
        ∫ S, ((infectedSet H (S : Set V)).ncard : ℝ) ∂uniSubsetMeasure C k =
      ∑ comp : H.ConnectedComponent, (h comp : ℝ) * (q comp - p comp) := by
    rw [integral_ncard_infectedSet_eq_sum_comp H Finset.univ (by simpa using hk_le_n),
      integral_ncard_infectedSet_eq_sum_comp H C hk_le_C, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hc1_pos : 0 < ccomp H₁ := by
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
    have hpos : 0 < ((H.connectedComponentMk v₀).supp ∩ (C : Set V)).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨v₀, (ConnectedComponent.mem_supp_iff _ _).mpr rfl, hv₀⟩
    exact lt_of_lt_of_le hpos (hH₁_max (H.connectedComponentMk v₀))
  let K₁ : Finset H.ConnectedComponent := {H₁}
  let K₂ : Finset H.ConnectedComponent :=
    Finset.univ.filter fun comp ↦ h comp = 1 ∧ ccomp comp = 0
  let K₃ : Finset H.ConnectedComponent :=
    Finset.univ.filter fun comp ↦ comp ≠ H₁ ∧ (h comp : ℝ) ≤ (ccomp comp : ℝ) / (c - s)
  let K₄ : Finset H.ConnectedComponent :=
    Finset.univ.filter fun comp ↦
      comp ≠ H₁ ∧ ¬(h comp = 1 ∧ ccomp comp = 0) ∧
        ¬((h comp : ℝ) ≤ (ccomp comp : ℝ) / (c - s))
  let term : H.ConnectedComponent → ℝ := fun comp ↦ (h comp : ℝ) * (q comp - p comp)
  have hsplit : ∑ comp : H.ConnectedComponent, term comp =
      (∑ comp ∈ K₁, term comp) + (∑ comp ∈ K₂, term comp) +
        (∑ comp ∈ K₃, term comp) + (∑ comp ∈ K₄, term comp) := by
    have hd12 : Disjoint K₁ K₂ := Finset.disjoint_singleton_left.mpr fun hm ↦ by
      have := (Finset.mem_filter.mp hm).2.2; omega
    have hd13 : Disjoint K₁ K₃ := Finset.disjoint_singleton_left.mpr fun hm ↦
      (Finset.mem_filter.mp hm).2.1 rfl
    have hd23 : Disjoint K₂ K₃ := Finset.disjoint_left.mpr fun comp h2 h3 ↦ by
      obtain ⟨hh1, hc0⟩ := (Finset.mem_filter.mp h2).2
      have hle := (Finset.mem_filter.mp h3).2.2
      rw [hh1, hc0] at hle; norm_num at hle
    have hd123_4 : Disjoint (K₁ ∪ K₂ ∪ K₃) K₄ := Finset.disjoint_left.mpr fun comp h123 h4 ↦ by
      obtain ⟨hne, hnot2, hnot3⟩ := (Finset.mem_filter.mp h4).2
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
        true_and, K₁, K₂, K₃] at h123
      rcases h123 with (rfl | h2) | ⟨_, h3⟩
      · exact hne rfl
      · exact hnot2 h2
      · exact hnot3 h3
    have hunion : K₁ ∪ K₂ ∪ K₃ ∪ K₄ = Finset.univ := by
      ext comp
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true, K₁, K₂, K₃, K₄]
      by_cases h1 : comp = H₁
      · exact Or.inl (Or.inl (Or.inl h1))
      · by_cases h2 : h comp = 1 ∧ ccomp comp = 0
        · exact Or.inl (Or.inl (Or.inr h2))
        · by_cases h3 : (h comp : ℝ) ≤ (ccomp comp : ℝ) / (c - s)
          · exact Or.inl (Or.inr ⟨h1, h3⟩)
          · exact Or.inr ⟨h1, h2, h3⟩
    rw [← hunion, Finset.sum_union hd123_4,
      Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩), Finset.sum_union hd12]
  -- Bound on `K₁ = {H₁}`.
  have hK₁ : -n * Real.exp (-((h H₁ : ℝ) * (k : ℝ) / n)) ≤ ∑ comp ∈ K₁, term comp := by
    rw [Finset.sum_singleton]
    have h1mh_nn : 0 ≤ 1 - (h H₁ : ℝ) / n := by linarith [(div_le_one hn_pos).mpr (hh_le_n H₁)]
    have hp1_le_pow : p H₁ ≤ (1 - (h H₁ : ℝ) / n) ^ k := by
      by_cases hcard : k ≤ (Finset.univ \ compFinset H H₁).card
      · have hprod := uniSubsetMeasure_real_disjoint_eq_prod Finset.univ (compFinset H H₁) hcard
        rw [Finset.card_univ, Finset.univ_inter, card_compFinset] at hprod
        change p H₁ = _ at hprod
        rw [hprod, show (1 - (h H₁ : ℝ) / n) ^ k = ∏ _i ∈ Finset.range k, (1 - (h H₁ : ℝ) / n) by
          rw [Finset.prod_const, Finset.card_range]]
        have hprod_le : ∀ (s : Finset ℕ) (f g : ℕ → ℝ),
            (∀ i ∈ s, 0 ≤ f i) → (∀ i ∈ s, f i ≤ g i) → ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
          intro s f g hf hfg
          classical
          induction s using Finset.induction with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
              (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
                (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
              (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
              (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))
        refine hprod_le (Finset.range k) _ _ (fun i hi ↦ hfac_nn H₁ hcard i hi) (fun i hi ↦ ?_)
        have hni_pos : 0 < n - (i : ℝ) := by
          have hi_lt : (i : ℝ) < (Fintype.card V : ℝ) := by
            exact_mod_cast lt_of_lt_of_le (Finset.mem_range.mp hi) hk_le_n
          dsimp only [n]
          linarith
        linarith [div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) (h H₁)) hni_pos
          (by linarith [Nat.cast_nonneg (α := ℝ) i] : n - (i : ℝ) ≤ n)]
      · rw [show p H₁ = 0 from
          uniSubsetMeasure_real_disjoint_eq_zero Finset.univ (compFinset H H₁) (by omega)]
        exact pow_nonneg h1mh_nn k
    have hp1_le_exp : p H₁ ≤ Real.exp (-((h H₁ : ℝ) * (k : ℝ) / n)) := by
      calc
        p H₁ ≤ (1 - (h H₁ : ℝ) / n) ^ k := hp1_le_pow
        _ ≤ (Real.exp (-((h H₁ : ℝ) / n))) ^ k :=
          pow_le_pow_left₀ h1mh_nn (by linarith [Real.add_one_le_exp (-((h H₁ : ℝ) / n))]) k
        _ = Real.exp (-((h H₁ : ℝ) * (k : ℝ) / n)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
    have hmul_le : (h H₁ : ℝ) * p H₁ ≤ n * Real.exp (-((h H₁ : ℝ) * (k : ℝ) / n)) :=
      mul_le_mul (hh_le_n H₁) hp1_le_exp measureReal_nonneg hn_pos.le
    have : 0 ≤ (h H₁ : ℝ) * q H₁ := mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
    dsimp only [term]
    linarith
  -- Identity on `K₂` (isolated vertices in `Cᶜ`).
  have hK₂ : ∑ comp ∈ K₂, term comp = ((k : ℝ) / n) * (V₂.card : ℝ) := by
    have hterm2 : ∀ comp ∈ K₂, term comp = (k : ℝ) / n := by
      intro comp hcomp
      obtain ⟨hh1, hc0⟩ := (Finset.mem_filter.mp hcomp).2
      have hq1 : q comp = 1 := by
        have hdisj : Disjoint C (compFinset H comp) := by
          rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero, card_inter_compFinset]
          exact hc0
        have hne : (C.card.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hk_le_C).ne'
        change (uniSubsetMeasure C k).real _ = 1
        rw [uniSubsetMeasure_real_disjoint, Finset.sdiff_eq_self_of_disjoint hdisj, div_self hne]
      have hp_eq : p comp = 1 - (k : ℝ) / n := by
        have hsdiff : (Finset.univ \ compFinset H comp).card = Fintype.card V - 1 := by
          have hadd := Finset.card_sdiff_add_card_inter (Finset.univ : Finset V) (compFinset H comp)
          rw [Finset.card_univ, Finset.univ_inter, card_compFinset] at hadd
          change _ + h comp = _ at hadd; omega
        change (uniSubsetMeasure Finset.univ k).real _ = _
        rw [uniSubsetMeasure_real_disjoint, hsdiff, Finset.card_univ]
        exact choose_pred_div_choose (by omega) hk_le_n
      dsimp only [term]
      rw [hh1, Nat.cast_one, one_mul, hq1, hp_eq]; ring
    have hcard_eq : K₂.card = V₂.card := by
      symm
      refine Finset.card_bij (fun v _ ↦ H.connectedComponentMk v) ?_ ?_ ?_
      · intro v hv
        have hvCc : v ∉ C := Finset.mem_compl.mp (Finset.mem_filter.mp hv).1
        have hnb : H.neighborSet v = ∅ := (Finset.mem_filter.mp hv).2
        have hsupp : (H.connectedComponentMk v).supp = {v} := by
          ext u
          rw [ConnectedComponent.mem_supp_iff, Set.mem_singleton_iff]
          refine ⟨fun heq ↦ ?_, fun hu ↦ hu ▸ rfl⟩
          obtain ⟨w⟩ := (ConnectedComponent.exact heq).symm
          cases w with
          | nil => rfl
          | cons hadj _ =>
            have hmem : _ ∈ H.neighborSet v := hadj
            rw [hnb] at hmem
            exact False.elim hmem
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · dsimp only [h]
          rw [hsupp, Set.ncard_singleton]
        · have hinter : ({v} : Set V) ∩ (C : Set V) = ∅ := by
            ext u; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Finset.mem_coe,
              Set.mem_empty_iff_false, iff_false]
            rintro ⟨rfl, huC⟩; exact hvCc huC
          dsimp only [ccomp]
          rw [hsupp, hinter, Set.ncard_empty]
      · intro u hu _ _ heq
        have hnb : H.neighborSet u = ∅ := (Finset.mem_filter.mp hu).2
        obtain ⟨w⟩ := ConnectedComponent.exact heq
        cases w with
        | nil => rfl
        | cons hadj _ =>
          have hmem : _ ∈ H.neighborSet u := hadj
          rw [hnb] at hmem
          exact False.elim hmem
      · intro comp hcomp
        obtain ⟨hh1, hc0⟩ := (Finset.mem_filter.mp hcomp).2
        obtain ⟨v, hv_eq⟩ := Set.ncard_eq_one.mp hh1
        have hcomp_eq : H.connectedComponentMk v = comp :=
          (ConnectedComponent.mem_supp_iff comp v).mp (hv_eq ▸ Set.mem_singleton v)
        refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr ?_, ?_⟩, hcomp_eq⟩
        · intro hvC
          have hpos : 0 < ccomp comp :=
            (Set.ncard_pos (Set.toFinite _)).mpr ⟨v, hv_eq ▸ Set.mem_singleton v, hvC⟩
          omega
        · ext u
          simp only [SimpleGraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
          intro hadj
          have hu : u ∈ comp.supp := by
            rw [← hcomp_eq, ConnectedComponent.mem_supp_iff]
            exact ConnectedComponent.sound hadj.symm.reachable
          rw [hv_eq, Set.mem_singleton_iff] at hu
          exact H.loopless.irrefl u (hu ▸ hadj)
    rw [Finset.sum_congr rfl hterm2, Finset.sum_const, nsmul_eq_mul, hcard_eq, mul_comm]
  -- Bound on `K₃`.
  have hK₃ : -(1 / (c - s)) * ((C.card : ℝ) - (ccomp H₁ : ℝ)) ≤ ∑ comp ∈ K₃, term comp := by
    have hstep1 : ∑ comp ∈ K₃, (-(ccomp comp : ℝ) / (c - s)) ≤ ∑ comp ∈ K₃, term comp := by
      refine Finset.sum_le_sum fun comp hcomp ↦ ?_
      have hle := (Finset.mem_filter.mp hcomp).2.2
      have hq_nn : 0 ≤ q comp := measureReal_nonneg
      have hp_le : p comp ≤ 1 := measureReal_le_one
      have hqp : -1 ≤ q comp - p comp := by linarith
      dsimp only [term]
      have h1 : -(h comp : ℝ) ≤ (h comp : ℝ) * (q comp - p comp) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (h comp)]
      rw [neg_div]
      linarith
    have hsum_c : ∑ comp ∈ K₃, (ccomp comp : ℝ) ≤ (C.card : ℝ) - (ccomp H₁ : ℝ) := by
      have hsub : K₃ ⊆ Finset.univ.erase H₁ := fun comp hcomp ↦
        Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hcomp).2.1, Finset.mem_univ comp⟩
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun comp ↦ (ccomp comp : ℝ)) hsub
        fun _ _ _ ↦ Nat.cast_nonneg _
      have herase := Finset.sum_erase_add Finset.univ (fun comp ↦ (ccomp comp : ℝ))
        (Finset.mem_univ H₁)
      have htot : ∑ comp : H.ConnectedComponent, (ccomp comp : ℝ) = (C.card : ℝ) := by
        exact_mod_cast sum_ncard_inter_connectedComponent H C
      linarith
    have hrew : ∑ comp ∈ K₃, (-(ccomp comp : ℝ) / (c - s)) =
        -(1 / (c - s)) * ∑ comp ∈ K₃, (ccomp comp : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hinv_nn : 0 ≤ 1 / (c - s) := div_nonneg zero_le_one hcs_pos.le
    nlinarith
  -- Nonnegativity on `K₄`.
  have hK₄ : 0 ≤ ∑ comp ∈ K₄, term comp := by
    refine Finset.sum_nonneg fun comp hcomp ↦ ?_
    have hgt : (ccomp comp : ℝ) / (c - s) < (h comp : ℝ) :=
      lt_of_not_ge (Finset.mem_filter.mp hcomp).2.2.2
    have hratio : (ccomp comp : ℝ) / ((C.card : ℝ) - (k : ℝ)) < (h comp : ℝ) / n := by
      rw [hcs_eq, div_div_eq_mul_div] at hgt
      exact (div_lt_div_iff₀ hrk_pos hn_pos).mpr ((div_lt_iff₀ hrk_pos).mp hgt)
    have hccomp_le : (ccomp comp : ℝ) ≤ (C.card : ℝ) - (k : ℝ) := by
      by_contra hlt; push Not at hlt
      linarith [(one_lt_div hrk_pos).mpr hlt, (div_le_one hn_pos).mpr (hh_le_n comp)]
    have hk_le_Csdiff : k ≤ (C \ compFinset H comp).card := by
      have hadd := Finset.card_sdiff_add_card_inter C (compFinset H comp)
      rw [card_inter_compFinset] at hadd
      change _ + ccomp comp = C.card at hadd
      have hnat : ccomp comp + k ≤ C.card := by
        exact_mod_cast (by push_cast; linarith : ((ccomp comp + k : ℕ) : ℝ) ≤ (C.card : ℝ))
      omega
    have hpleq : p comp ≤ q comp := by
      by_cases hcard : k ≤ (Finset.univ \ compFinset H comp).card
      · have hp_prod := uniSubsetMeasure_real_disjoint_eq_prod Finset.univ (compFinset H comp) hcard
        have hq_prod := uniSubsetMeasure_real_disjoint_eq_prod C (compFinset H comp) hk_le_Csdiff
        rw [Finset.card_univ, Finset.univ_inter, card_compFinset] at hp_prod
        rw [card_inter_compFinset] at hq_prod
        change p comp = _ at hp_prod; change q comp = _ at hq_prod
        rw [hp_prod, hq_prod]
        have hprod_le : ∀ (s : Finset ℕ) (f g : ℕ → ℝ),
            (∀ i ∈ s, 0 ≤ f i) → (∀ i ∈ s, f i ≤ g i) → ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
          intro s f g hf hfg
          classical
          induction s using Finset.induction with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
              (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
                (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
              (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
              (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))
        refine hprod_le (Finset.range k) _ _ (fun i hi ↦ hfac_nn comp hcard i hi) (fun i hi ↦ ?_)
        have hik : i < k := Finset.mem_range.mp hi
        have hikR : (i : ℝ) < (k : ℝ) := by exact_mod_cast hik
        have hni_pos : 0 < n - (i : ℝ) := by
          have hi_lt : (i : ℝ) < (Fintype.card V : ℝ) := by
            exact_mod_cast lt_of_lt_of_le hik hk_le_n
          dsimp only [n]
          linarith
        have h1 := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) (ccomp comp)) hrk_pos
          (by linarith : (C.card : ℝ) - (k : ℝ) ≤ (C.card : ℝ) - (i : ℝ))
        have h2 := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) (h comp)) hni_pos
          (by linarith [Nat.cast_nonneg (α := ℝ) i] : n - (i : ℝ) ≤ n)
        linarith
      · rw [show p comp = 0 from
          uniSubsetMeasure_real_disjoint_eq_zero Finset.univ (compFinset H comp) (by omega)]
        exact measureReal_nonneg
    exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hpleq)
  rw [hdiff, hsplit]
  linarith

end FixedPercolation

/-! ### Percolation expectations and induced-subgraph restriction -/

section PercolationBounds

/-- Under bond percolation on a finite graph `G`, a vertex `v` is isolated with probability
`(1 - β) ^ deg_G(v)`. -/
theorem bondMeasure_real_neighborSet_empty {V : Type*} [Finite V] (G : SimpleGraph V)
    (β : unitInterval) (v : V) :
    (G.bondMeasure β).real {ω | (G.bondOpenGraph ω).neighborSet v = ∅} =
      (1 - (β : ℝ)) ^ (G.neighborSet v).ncard := by
  classical
  have hset : {ω : G.edgeSet → Bool | (G.bondOpenGraph ω).neighborSet v = ∅} =
      {ω : G.edgeSet → Bool |
        (G.bondOpenGraph ω).edgeBoundarySet (({v} : Finset V) : Set V) = ∅} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Finset.coe_singleton, edgeBoundarySet_singleton]
    constructor
    · intro hempty
      ext e
      simp only [Set.mem_empty_iff_false, iff_false]
      refine Sym2.ind (fun x y hmem ↦ ?_) e
      rw [(G.bondOpenGraph ω).mk'_mem_incidenceSet_iff] at hmem
      rcases hmem with ⟨hadj, rfl | rfl⟩
      · have hmem' : y ∈ (G.bondOpenGraph ω).neighborSet v := hadj
        rw [hempty] at hmem'; exact hmem'
      · have hmem' : x ∈ (G.bondOpenGraph ω).neighborSet v := hadj.symm
        rw [hempty] at hmem'; exact hmem'
    · intro hempty
      ext u
      simp only [SimpleGraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
      intro hadj
      have hmem : s(v, u) ∈ (G.bondOpenGraph ω).incidenceSet v :=
        ((G.bondOpenGraph ω).mk'_mem_incidenceSet_iff).mpr ⟨hadj, Or.inl rfl⟩
      rw [hempty] at hmem; exact hmem
  have hncard : (G.edgeBoundarySet (({v} : Finset V) : Set V)).ncard = (G.neighborSet v).ncard := by
    rw [Finset.coe_singleton, edgeBoundarySet_singleton]
    symm
    refine Set.ncard_congr (fun u _ ↦ s(v, u))
      (fun u hu ↦ (G.mk'_mem_incidenceSet_iff).mpr ⟨hu, Or.inl rfl⟩)
      (fun _ _ _ _ heq ↦ by
        rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨rfl, rfl⟩
        · exact h
        · rfl)
      (fun e he ↦ Sym2.ind (fun x y hxy ↦ by
        rw [G.mk'_mem_incidenceSet_iff] at hxy
        rcases hxy with ⟨hadj, rfl | rfl⟩
        · exact ⟨y, hadj, rfl⟩
        · exact ⟨x, hadj.symm, Sym2.eq_swap⟩) e he)
  rw [hset, bondMeasure_real_edgeBoundarySet_empty G β {v}, hncard]

/-- Expected number of isolated vertices of `G^β` inside `Cᶜ`. -/
theorem integral_card_isolated_compl_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (β : unitInterval) (C : Finset V) :
    ∫ ω, ((Cᶜ.filter fun v : V ↦ (G.bondOpenGraph ω).neighborSet v = ∅).card : ℝ)
        ∂G.bondMeasure β =
      ∑ v ∈ Cᶜ, (1 - (β : ℝ)) ^ (G.neighborSet v).ncard := by
  classical
  have htop : (MeasurableSpace.pi : MeasurableSpace (G.edgeSet → Bool)) = ⊤ :=
    measurableSpace_pi_bool_eq_top
  have hmsc : MeasurableSingletonClass (G.edgeSet → Bool) := ⟨fun _ ↦ htop ▸ trivial⟩
  have hfun : (fun ω : G.edgeSet → Bool ↦
      ((Cᶜ.filter fun v : V ↦ (G.bondOpenGraph ω).neighborSet v = ∅).card : ℝ)) =
      fun ω ↦ ∑ v ∈ Cᶜ,
        {ω' : G.edgeSet → Bool | (G.bondOpenGraph ω').neighborSet v = ∅}.indicator
          (1 : (G.edgeSet → Bool) → ℝ) ω := by
    ext ω
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases h : (G.bondOpenGraph ω).neighborSet v = ∅
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, h, ↓reduceIte, Nat.cast_one]
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, h, ↓reduceIte, Nat.cast_zero]
  rw [hfun, integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [integral_indicator_one (htop ▸ trivial), bondMeasure_real_neighborSet_empty G β v]

/-- Jensen's inequality (`eq:jensen`): when `β < 1` and `Cᶜ` is nonempty, the expected number of
isolated vertices of `G^β` in `Cᶜ` is at least `|Cᶜ| (1 - β) ^ avgDeg(G, Cᶜ)`. -/
theorem integral_card_isolated_compl_ge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {β : unitInterval} (hβ : (β : ℝ) < 1) {C : Finset V}
    (hCc : Cᶜ.Nonempty) :
    (Cᶜ.card : ℝ) * (1 - (β : ℝ)) ^ avgDeg G Cᶜ ≤
      ∫ ω, ((Cᶜ.filter fun v : V ↦ (G.bondOpenGraph ω).neighborSet v = ∅).card : ℝ)
        ∂G.bondMeasure β := by
  rw [integral_card_isolated_compl_eq_sum G β C]
  have hp : 0 < 1 - (β : ℝ) := sub_pos.mpr hβ
  have hCc_pos : (0 : ℝ) < (Cᶜ.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hCc)
  let f : ℝ → ℝ := fun x ↦ Real.exp (Real.log (1 - (β : ℝ)) * x)
  have hf_eq : ∀ x : ℝ, f x = (1 - (β : ℝ)) ^ x := fun x ↦ (Real.rpow_def_of_pos hp x).symm
  have hconv : ConvexOn ℝ Set.univ f :=
    convexOn_exp.comp_linearMap (LinearMap.mulLeft ℝ (Real.log (1 - (β : ℝ))))
  have hjensen := hconv.map_sum_le (t := Cᶜ) (w := fun _ ↦ (1 : ℝ) / (Cᶜ.card : ℝ))
    (p := fun v ↦ ((G.neighborSet v).ncard : ℝ)) (fun _ _ ↦ by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, div_self hCc_pos.ne'])
    (fun _ _ ↦ Set.mem_univ _)
  simp only [smul_eq_mul] at hjensen
  have havg : ∑ v ∈ Cᶜ, ((1 : ℝ) / (Cᶜ.card : ℝ)) * ((G.neighborSet v).ncard : ℝ) =
      avgDeg G Cᶜ := by
    rw [← Finset.mul_sum, one_div, inv_mul_eq_div, avgDeg_def]
  have hrhs : ∑ v ∈ Cᶜ, ((1 : ℝ) / (Cᶜ.card : ℝ)) * f ((G.neighborSet v).ncard : ℝ) =
      (∑ v ∈ Cᶜ, (1 - (β : ℝ)) ^ (G.neighborSet v).ncard) / (Cᶜ.card : ℝ) := by
    rw [← Finset.mul_sum, one_div, inv_mul_eq_div]
    congr 1
    exact Finset.sum_congr rfl fun v _ ↦ by rw [hf_eq, Real.rpow_natCast]
  rw [havg, hf_eq, hrhs] at hjensen
  exact (le_div_iff₀' hCc_pos).mp hjensen

private def induceEdgeMap {V : Type*} (G : SimpleGraph V) (C : Finset V) :
    (G.induce (C : Set V)).edgeSet → G.edgeSet :=
  fun e ↦ ⟨Sym2.map Subtype.val e.1, by
    rcases e with ⟨e, he⟩
    refine Sym2.ind (fun u v huv ↦ ?_) e he
    simpa [SimpleGraph.mem_edgeSet] using huv⟩

private lemma induceEdgeMap_injective {V : Type*} (G : SimpleGraph V) (C : Finset V) :
    Function.Injective (induceEdgeMap G C) := fun _ _ heq ↦
  Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val heq))

/-- Restriction of a bond percolation configuration on `G` to the induced subgraph `G[C]`. -/
def restrictBondConfig {V : Type*} (G : SimpleGraph V) (C : Finset V)
    (ω : G.edgeSet → Bool) (e : (G.induce (C : Set V)).edgeSet) : Bool :=
  ω (induceEdgeMap G C e)

/-- Pointwise evaluation of `restrictBondConfig` on an edge of `G[C]`. -/
@[simp]
theorem restrictBondConfig_apply {V : Type*} (G : SimpleGraph V) (C : Finset V)
    (ω : G.edgeSet → Bool) (u v : C)
    (h : @Sym2.mk C u v ∈ (G.induce (C : Set V)).edgeSet) :
    restrictBondConfig G C ω ⟨@Sym2.mk C u v, h⟩ = ω ⟨s(u.1, v.1), by simpa using h⟩ := by
  rfl

private lemma map_precomp_bernoulliHomMeasure {α γ : Type*} {ι : α → γ}
    (hι : Function.Injective ι) (β : unitInterval) :
    (bernoulliHomMeasure γ β).map (fun ω : γ → Bool ↦ fun a : α ↦ ω (ι a)) =
      bernoulliHomMeasure α β := by
  rw [bernoulliHomMeasure_def, bernoulliHomMeasure_def]
  let e : Set.range ι ≃ α := (Equiv.ofInjective ι hι).symm
  have hcomp : (fun ω : γ → Bool ↦ fun a : α ↦ ω (ι a)) =
      (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e) ∘ (Set.range ι).domRestrict := by
    ext ω a
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, e]
  have hmeas_dom : Measurable ((Set.range ι).domRestrict : (γ → Bool) → (Set.range ι → Bool)) :=
    Measurable.of_eval fun x ↦ measurable_pi_apply x.1
  rw [hcomp, ← Measure.map_map (MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) e).measurable hmeas_dom,
    map_domRestrict_bernoulliProdMeasure]
  simpa using map_piCongrLeft_bernoulliProdMeasure (fun _ : α ↦ β) e

/-- The marginal law of bond percolation on `G` restricted to `G[C]` is bond percolation on
`G[C]` with the same parameter `β`. -/
theorem map_restrictBondConfig_bondMeasure {V : Type*} (G : SimpleGraph V) (C : Finset V)
    (β : unitInterval) :
    (G.bondMeasure β).map (restrictBondConfig G C) = (G.induce (C : Set V)).bondMeasure β := by
  rw [SimpleGraph.bondMeasure_def, SimpleGraph.bondMeasure_def]
  exact map_precomp_bernoulliHomMeasure (induceEdgeMap_injective G C) β

/-- Every connected component of the restricted open subgraph `(G[C])^ω` embeds into the
`C`-intersection of a connected component of `G^ω`; in particular its largest component size is at
most the maximum `|comp ∩ C|` over components of `G^ω`. -/
theorem largestCompSize_bondOpenGraph_restrict_le {V : Type*} [Finite V] (G : SimpleGraph V)
    (C : Finset V) (ω : G.edgeSet → Bool) (H₁ : (G.bondOpenGraph ω).ConnectedComponent)
    (hH₁_max : ∀ comp : (G.bondOpenGraph ω).ConnectedComponent,
      (comp.supp ∩ (C : Set V)).ncard ≤ (H₁.supp ∩ (C : Set V)).ncard) :
    largestCompSize ((G.induce (C : Set V)).bondOpenGraph (restrictBondConfig G C ω)) ≤
      (H₁.supp ∩ (C : Set V)).ncard := by
  rw [largestCompSize_def]
  refine Finset.sup_le fun u _ ↦ ?_
  have hreach : ∀ {x y : (C : Set V)},
      ((G.induce (C : Set V)).bondOpenGraph (restrictBondConfig G C ω)).Reachable x y →
      (G.bondOpenGraph ω).Reachable x.1 y.1 := by
    intro x y hxy
    obtain ⟨w⟩ := hxy
    induction w with
    | nil => exact Reachable.refl _
    | cons hadj _ ih =>
      rw [SimpleGraph.bondOpenGraph_adj] at hadj
      exact ((G.bondOpenGraph_adj ω _ _).mpr hadj).reachable.trans ih
  have hsub : Subtype.val ''
      (((G.induce (C : Set V)).bondOpenGraph
        (restrictBondConfig G C ω)).connectedComponentMk u).supp
      ⊆ ((G.bondOpenGraph ω).connectedComponentMk u.1).supp ∩ (C : Set V) := by
    rintro _ ⟨w, hw, rfl⟩
    rw [ConnectedComponent.mem_supp_iff] at hw
    exact ⟨(ConnectedComponent.mem_supp_iff _ _).mpr
      (ConnectedComponent.sound (hreach (ConnectedComponent.exact hw))), w.2⟩
  calc
    (((G.induce (C : Set V)).bondOpenGraph
        (restrictBondConfig G C ω)).connectedComponentMk u).supp.ncard
        = (Subtype.val '' (((G.induce (C : Set V)).bondOpenGraph
            (restrictBondConfig G C ω)).connectedComponentMk u).supp).ncard :=
      (Set.ncard_image_of_injective _ Subtype.val_injective).symm
    _ ≤ (((G.bondOpenGraph ω).connectedComponentMk u.1).supp ∩ (C : Set V)).ncard :=
      Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ (H₁.supp ∩ (C : Set V)).ncard := hH₁_max _

end PercolationBounds

/-! ### Lemma 2.12 (`LEM:LARGE-BETA-STRONG`) and Remark 2.13 (`r:large_beta`) -/

section LargeBetaMain

/-- Lower bound for uniform versus central seeding at large percolation parameter `β`: if the
induced subgraph `G[C]` has edge-expansion `(a, q)` with `0 < q < 1 / 3` and `β < 1`, then
the difference `E(|G^β(S_V)|) - E(|G^β(S_C)|)` satisfies the quantitative lower bound in terms of
`s = k / n`, `c = |C| / n`, `b = avgDeg G Cᶜ`, and `ρ = expandRho a q β`. -/
theorem expectedInfectedRand_sub_ge_of_largeBeta {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {C : Finset V} {k : ℕ} {a q : ℝ} (β : unitInterval)
    (hk : 0 < k) (hkC : k < C.card) (hCn : C.card < Fintype.card V)
    (hexp : HasEdgeExpansion (G.induce (C : Set V)) a q) (hq0 : 0 < q) (hq3 : q < 1 / 3)
    (hβ : (β : ℝ) < 1) :
    let n : ℝ := (Fintype.card V : ℝ)
    let c : ℝ := (C.card : ℝ) / n
    let s : ℝ := (k : ℝ) / n
    let b : ℝ := avgDeg G Cᶜ
    let ρ : ℝ := expandRho a q β
    expectedInfectedRand G β Finset.univ k - expectedInfectedRand G β C k ≥
      s * (1 - c) * (1 - (β : ℝ)) ^ b * n - (c / (c - s)) * q * n -
        (1 + c / (c - s)) * n * ρ ^ C.card - n * Real.exp (-(2 * c * (k : ℝ) / 3)) := by
  classical
  dsimp only
  set n : ℝ := (Fintype.card V : ℝ)
  set c : ℝ := (C.card : ℝ) / n
  set s : ℝ := (k : ℝ) / n
  set b : ℝ := avgDeg G Cᶜ
  set ρ : ℝ := expandRho a q β
  have hn_pos : 0 < n := Nat.cast_pos.mpr (by omega)
  have hcs_pos : 0 < c - s := by
    have : (k : ℝ) < (C.card : ℝ) := by exact_mod_cast hkC
    simp only [c, s, ← sub_div]; exact div_pos (by linarith) hn_pos
  have htop : (MeasurableSpace.pi : MeasurableSpace (G.edgeSet → Bool)) = ⊤ :=
    measurableSpace_pi_bool_eq_top
  have hmsc : MeasurableSingletonClass (G.edgeSet → Bool) := ⟨fun _ ↦ htop ▸ trivial⟩
  have hexists_H₁ : ∀ ω : G.edgeSet → Bool,
      ∃ comp : (G.bondOpenGraph ω).ConnectedComponent,
        ∀ comp' : (G.bondOpenGraph ω).ConnectedComponent,
          (comp'.supp ∩ (C : Set V)).ncard ≤ (comp.supp ∩ (C : Set V)).ncard := fun ω ↦ by
    have hVne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨comp, _, hmax⟩ := Finset.exists_max_image Finset.univ
      (fun comp : (G.bondOpenGraph ω).ConnectedComponent ↦ (comp.supp ∩ (C : Set V)).ncard)
      ⟨(G.bondOpenGraph ω).connectedComponentMk (Classical.arbitrary V), Finset.mem_univ _⟩
    exact ⟨comp, fun comp' ↦ hmax comp' (Finset.mem_univ comp')⟩
  choose H₁ hH₁_max using hexists_H₁
  let h₁ : (G.edgeSet → Bool) → ℝ := fun ω ↦ ((H₁ ω).supp.ncard : ℝ)
  let c₁ : (G.edgeSet → Bool) → ℝ := fun ω ↦ (((H₁ ω).supp ∩ (C : Set V)).ncard : ℝ)
  let v₂ : (G.edgeSet → Bool) → ℝ := fun ω ↦
    ((Cᶜ.filter fun v : V ↦ (G.bondOpenGraph ω).neighborSet v = ∅).card : ℝ)
  let B : Set (G.edgeSet → Bool) :=
    {ω | (largestCompSize
      ((G.induce (C : Set V)).bondOpenGraph (restrictBondConfig G C ω)) : ℝ) <
      (1 - q) * (C.card : ℝ)}
  have hC_card_eq : Fintype.card (C : Set V) = C.card := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hB_prob : (G.bondMeasure β).real B ≤ ρ ^ C.card := by
    let B' : Set ((G.induce (C : Set V)).edgeSet → Bool) :=
      {η | (largestCompSize ((G.induce (C : Set V)).bondOpenGraph η) : ℝ) <
        (1 - q) * (Fintype.card (C : Set V) : ℝ)}
    have hB_pre : B = restrictBondConfig G C ⁻¹' B' := by
      ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, hC_card_eq, B, B']
    have hmeas_res : Measurable (restrictBondConfig G C) :=
      Measurable.of_eval fun e ↦ measurable_pi_apply (induceEdgeMap G C e)
    have htopC : (MeasurableSpace.pi : MeasurableSpace ((G.induce (C : Set V)).edgeSet → Bool)) =
        ⊤ := measurableSpace_pi_bool_eq_top
    have hreal_eq : (G.bondMeasure β).real B = ((G.induce (C : Set V)).bondMeasure β).real B' := by
      rw [hB_pre, ← map_restrictBondConfig_bondMeasure G C β, measureReal_def, measureReal_def,
        Measure.map_apply hmeas_res (htopC ▸ trivial)]
    rw [hreal_eq]
    dsimp only [B', ρ]
    rw [← hC_card_eq]
    exact bondMeasure_real_largestCompSize_lt_le_pow (G.induce (C : Set V)) hexp hq0 hq3 β hβ
  -- Bound 1: expectation of `exp(-(h₁ * k / n))`.
  have hexp_bound : ∫ ω, Real.exp (-(h₁ ω * (k : ℝ) / n)) ∂G.bondMeasure β ≤
      Real.exp (-(2 * c * (k : ℝ) / 3)) + ρ ^ C.card := by
    have hpt : ∀ ω : G.edgeSet → Bool,
        Real.exp (-(h₁ ω * (k : ℝ) / n)) ≤
          Real.exp (-(2 * c * (k : ℝ) / 3)) + B.indicator (1 : (G.edgeSet → Bool) → ℝ) ω := by
      intro ω
      by_cases hω : ω ∈ B
      · rw [Set.indicator_of_mem hω, Pi.one_apply]
        have hle1 : Real.exp (-(h₁ ω * (k : ℝ) / n)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith [show 0 ≤ h₁ ω * (k : ℝ) / n by positivity])
        linarith [Real.exp_pos (-(2 * c * (k : ℝ) / 3))]
      · rw [Set.indicator_of_notMem hω, add_zero]
        have hlarge : (1 - q) * (C.card : ℝ) ≤
            (largestCompSize
              ((G.induce (C : Set V)).bondOpenGraph (restrictBondConfig G C ω)) : ℝ) :=
          le_of_not_gt hω
        have hle_c1 : (largestCompSize
            ((G.induce (C : Set V)).bondOpenGraph (restrictBondConfig G C ω)) : ℝ) ≤ c₁ ω := by
          dsimp only [c₁]
          exact_mod_cast largestCompSize_bondOpenGraph_restrict_le G C ω (H₁ ω) (hH₁_max ω)
        have hc1_le_h1 : c₁ ω ≤ h₁ ω := by
          dsimp only [c₁, h₁]
          exact_mod_cast Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)
        have h23 : (2 / 3 : ℝ) * (C.card : ℝ) ≤ h₁ ω := by
          nlinarith [Nat.cast_nonneg (α := ℝ) C.card]
        have harg : 2 * c * (k : ℝ) / 3 ≤ h₁ ω * (k : ℝ) / n := by
          rw [show 2 * c * (k : ℝ) / 3 = ((2 / 3 : ℝ) * (C.card : ℝ)) * (k : ℝ) / n by
            dsimp only [c]; ring]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right h23 (Nat.cast_nonneg k)) hn_pos.le
        exact Real.exp_le_exp.mpr (by linarith)
    have hint := integral_mono (μ := G.bondMeasure β) Integrable.of_finite Integrable.of_finite hpt
    rw [integral_add (integrable_const _) Integrable.of_finite, integral_const,
      probReal_univ, one_smul, integral_indicator_one (htop ▸ trivial)] at hint
    linarith
  -- Bound 2: expectation of `|C| - c₁(ω)`.
  have hc1_bound : ∫ ω, ((C.card : ℝ) - c₁ ω) ∂G.bondMeasure β ≤
      q * (C.card : ℝ) + (C.card : ℝ) * ρ ^ C.card := by
    have hpt : ∀ ω : G.edgeSet → Bool,
        (C.card : ℝ) - c₁ ω ≤
          q * (C.card : ℝ) + (C.card : ℝ) * B.indicator (1 : (G.edgeSet → Bool) → ℝ) ω := by
      intro ω
      by_cases hω : ω ∈ B
      · rw [Set.indicator_of_mem hω, Pi.one_apply, mul_one]
        nlinarith [Nat.cast_nonneg (α := ℝ) C.card, show 0 ≤ c₁ ω from Nat.cast_nonneg _]
      · rw [Set.indicator_of_notMem hω, mul_zero, add_zero]
        have hlarge : (1 - q) * (C.card : ℝ) ≤
            (largestCompSize
              ((G.induce (C : Set V)).bondOpenGraph (restrictBondConfig G C ω)) : ℝ) :=
          le_of_not_gt hω
        have hle_c1 : (largestCompSize
            ((G.induce (C : Set V)).bondOpenGraph (restrictBondConfig G C ω)) : ℝ) ≤ c₁ ω := by
          dsimp only [c₁]
          exact_mod_cast largestCompSize_bondOpenGraph_restrict_le G C ω (H₁ ω) (hH₁_max ω)
        linarith
    have hint := integral_mono (μ := G.bondMeasure β) Integrable.of_finite Integrable.of_finite hpt
    rw [integral_add (integrable_const _) Integrable.of_finite, integral_const,
      probReal_univ, one_smul, integral_const_mul, integral_indicator_one (htop ▸ trivial)] at hint
    have hmul := mul_le_mul_of_nonneg_left hB_prob (Nat.cast_nonneg (α := ℝ) C.card)
    linarith
  -- Bound 3: expectation of `|V₂(ω)|` via Jensen's inequality.
  have hCc_ne : Cᶜ.Nonempty := Finset.card_pos.mp (by rw [Finset.card_compl]; omega)
  have hv2_bound : (Cᶜ.card : ℝ) * (1 - (β : ℝ)) ^ b ≤ ∫ ω, v₂ ω ∂G.bondMeasure β :=
    integral_card_isolated_compl_ge G hβ hCc_ne
  -- Combine via Fubini and `(ES-MAIN)`.
  have hfubini :
      expectedInfectedRand G β Finset.univ k - expectedInfectedRand G β C k =
        ∫ ω, (∫ S, ((infectedSet (G.bondOpenGraph ω) (S : Set V)).ncard : ℝ)
            ∂uniSubsetMeasure (Finset.univ : Finset V) k -
          ∫ S, ((infectedSet (G.bondOpenGraph ω) (S : Set V)).ncard : ℝ)
            ∂uniSubsetMeasure C k) ∂G.bondMeasure β := by
    rw [expectedInfectedRand_eq_integral_bondMeasure G,
      expectedInfectedRand_eq_integral_bondMeasure G,
      ← integral_sub Integrable.of_finite Integrable.of_finite]
  have hpt_main : ∀ ω : G.edgeSet → Bool,
      -n * Real.exp (-(h₁ ω * (k : ℝ) / n)) + ((k : ℝ) / n) * v₂ ω -
          (1 / (c - s)) * ((C.card : ℝ) - c₁ ω) ≤
        ∫ S, ((infectedSet (G.bondOpenGraph ω) (S : Set V)).ncard : ℝ)
          ∂uniSubsetMeasure (Finset.univ : Finset V) k -
        ∫ S, ((infectedSet (G.bondOpenGraph ω) (S : Set V)).ncard : ℝ)
          ∂uniSubsetMeasure C k := fun ω ↦
    integral_infectedSet_sub_ge_of_fixed_graph (G.bondOpenGraph ω) hk hkC hCn (H₁ ω) (hH₁_max ω)
  have hint_main :=
    integral_mono (μ := G.bondMeasure β) Integrable.of_finite Integrable.of_finite hpt_main
  rw [integral_sub Integrable.of_finite Integrable.of_finite,
    integral_add Integrable.of_finite Integrable.of_finite,
    integral_const_mul, integral_const_mul, integral_const_mul] at hint_main
  have hn0 : (Fintype.card V : ℝ) ≠ 0 := hn_pos.ne'
  have hCc_card : (Cᶜ.card : ℝ) = (1 - c) * n := by
    rw [Finset.card_compl, Nat.cast_sub hCn.le]; dsimp only [c, n]; field_simp [hn0]
  have hC_card : (C.card : ℝ) = c * n := by
    dsimp only [c, n]; field_simp [hn0]
  have hterm1 : -n * (Real.exp (-(2 * c * (k : ℝ) / 3)) + ρ ^ C.card) ≤
      -n * ∫ ω, Real.exp (-(h₁ ω * (k : ℝ) / n)) ∂G.bondMeasure β := by nlinarith
  have hterm2 : s * (1 - c) * (1 - (β : ℝ)) ^ b * n ≤
      ((k : ℝ) / n) * ∫ ω, v₂ ω ∂G.bondMeasure β := by
    have hmul := mul_le_mul_of_nonneg_left hv2_bound (div_nonneg (Nat.cast_nonneg k) hn_pos.le)
    rw [hCc_card, show ((k : ℝ) / n) * ((1 - c) * n * (1 - (β : ℝ)) ^ b) =
      s * (1 - c) * (1 - (β : ℝ)) ^ b * n by dsimp only [s]; ring] at hmul
    exact hmul
  have hterm3 : -(1 / (c - s)) * (q * (C.card : ℝ) + (C.card : ℝ) * ρ ^ C.card) ≤
      -(1 / (c - s)) * ∫ ω, ((C.card : ℝ) - c₁ ω) ∂G.bondMeasure β := by
    nlinarith [div_nonneg zero_le_one hcs_pos.le]
  have halg :
      -n * (Real.exp (-(2 * c * (k : ℝ) / 3)) + ρ ^ C.card) +
        s * (1 - c) * (1 - (β : ℝ)) ^ b * n -
        (1 / (c - s)) * (q * (C.card : ℝ) + (C.card : ℝ) * ρ ^ C.card) =
      s * (1 - c) * (1 - (β : ℝ)) ^ b * n - (c / (c - s)) * q * n -
        (1 + c / (c - s)) * n * ρ ^ C.card - n * Real.exp (-(2 * c * (k : ℝ) / 3)) := by
    rw [hC_card]; ring
  rw [hfubini]
  linarith

/-- Quantitative parameter choice for the large-beta regime: given `0 ≤ b < a`, `ε > 0`, and
uniform bounds `0 < s₀ < c₀` and `0 < c₁ < 1`, there exist `β ∈ (0, 1)` and `δ > 0` such that
`q = (1 + ε) e (1 - β)^a` satisfies `0 < q < 1 / 3`, `expandRho a q β < 1`, and the leading term
`s (1 - c) (1 - β)^b' - (c / (c - s)) q` is at least `δ` uniformly for all `s ≥ s₀`, `c ≤ c₁`,
`c - s ≥ c₀ - s₀`, and `b' ≤ b`. -/
theorem exists_largeBeta_gap_param {a b ε s₀ c₀ c₁ : ℝ}
    (hb0 : 0 ≤ b) (hba : b < a) (hε : 0 < ε) (hs₀ : 0 < s₀) (hc₀ : s₀ < c₀)
    (hc₁_pos : 0 < c₁) (hc₁ : c₁ < 1) :
    ∃ (β : unitInterval) (δ : ℝ),
      (β : ℝ) ∈ Set.Ioo 0 1 ∧ 0 < δ ∧
      let q : ℝ := (1 + ε) * Real.exp 1 * (1 - (β : ℝ)) ^ a
      0 < q ∧ q < 1 / 3 ∧ expandRho a q β < 1 ∧
      ∀ {c s b' : ℝ}, s₀ ≤ s → c ≤ c₁ → c₀ - s₀ ≤ c - s → b' ≤ b →
        δ ≤ s * (1 - c) * (1 - (β : ℝ)) ^ b' - (c / (c - s)) * q := by
  have ha_pos : 0 < a := lt_of_le_of_lt hb0 hba
  have hab_pos : 0 < a - b := sub_pos.mpr hba
  have h1e_pos : 0 < (1 + ε) * Real.exp 1 := mul_pos (by linarith) (Real.exp_pos 1)
  have hcs0_pos : 0 < c₀ - s₀ := sub_pos.mpr hc₀
  let A₁ : ℝ := 3 * ((1 + ε) * Real.exp 1)
  let M : ℝ := (c₁ / (c₀ - s₀)) * ((1 + ε) * Real.exp 1)
  let L : ℝ := s₀ * (1 - c₁)
  have hL_pos : 0 < L := mul_pos hs₀ (sub_pos.mpr hc₁)
  have hA₁_pos : 0 < A₁ := by positivity
  have hM_pos : 0 < M := mul_pos (div_pos hc₁_pos hcs0_pos) h1e_pos
  let t₁ : ℝ := (1 / (2 * A₁)) ^ (1 / a)
  let t₂ : ℝ := (L / (2 * M)) ^ (1 / (a - b))
  let t : ℝ := min (1 / 2) (min t₁ t₂)
  have ht_pos : 0 < t := lt_min (by norm_num)
    (lt_min (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos (by positivity) _))
  have ht_lt_one : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let β : unitInterval := ⟨1 - t, by linarith, by linarith⟩
  have h1mb : 1 - (β : ℝ) = t := by change 1 - (1 - t) = t; ring
  let q : ℝ := (1 + ε) * Real.exp 1 * (1 - (β : ℝ)) ^ a
  have hq_pos : 0 < q := by
    dsimp only [q]; rw [h1mb]; exact mul_pos h1e_pos (Real.rpow_pos_of_pos ht_pos a)
  refine ⟨β, t ^ b * (L / 2), ⟨by change 0 < 1 - t; linarith, by change 1 - t < 1; linarith⟩,
    mul_pos (Real.rpow_pos_of_pos ht_pos b) (by positivity), hq_pos, ?_, ?_, ?_⟩
  · -- `q < 1 / 3`
    rw [h1mb]
    have hta_le : t ^ a ≤ 1 / (2 * A₁) := by
      calc
        t ^ a ≤ t₁ ^ a := Real.rpow_le_rpow ht_pos.le
          ((min_le_right _ _).trans (min_le_left _ _)) ha_pos.le
        _ = 1 / (2 * A₁) := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel ha_pos.ne', Real.rpow_one]
    have hq_le : (1 + ε) * Real.exp 1 * t ^ a ≤ 1 / 6 := by
      calc
        (1 + ε) * Real.exp 1 * t ^ a ≤ (1 + ε) * Real.exp 1 * (1 / (2 * A₁)) :=
          mul_le_mul_of_nonneg_left hta_le h1e_pos.le
        _ = 1 / 6 := by dsimp only [A₁]; field_simp [h1e_pos.ne']; ring
    linarith
  · -- `expandRho a q β < 1`
    refine expandRho_lt_one_of_gt hq_pos ?_
    rw [h1mb]
    nlinarith [mul_pos (Real.exp_pos 1) (Real.rpow_pos_of_pos ht_pos a)]
  · -- Uniform gap bound
    intro c s b' hs hc hcs hb'
    rw [h1mb]
    have hlead : L * t ^ b ≤ s * (1 - c) * t ^ b' :=
      mul_le_mul (mul_le_mul hs (by linarith) (sub_pos.mpr hc₁).le (lt_of_lt_of_le hs₀ hs).le)
        (Real.rpow_le_rpow_of_exponent_ge ht_pos ht_lt_one.le hb')
        (Real.rpow_pos_of_pos ht_pos b).le (mul_nonneg (lt_of_lt_of_le hs₀ hs).le (by linarith))
    have hratio : c / (c - s) ≤ c₁ / (c₀ - s₀) := div_le_div₀ hc₁_pos.le hc hcs0_pos hcs
    have htab_le : t ^ (a - b) ≤ L / (2 * M) := by
      calc
        t ^ (a - b) ≤ t₂ ^ (a - b) := Real.rpow_le_rpow ht_pos.le
          ((min_le_right _ _).trans (min_le_right _ _)) hab_pos.le
        _ = L / (2 * M) := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hab_pos.ne', Real.rpow_one]
    have hsub_le : (c / (c - s)) * ((1 + ε) * Real.exp 1 * t ^ a) ≤ t ^ b * (L / 2) := by
      calc
        (c / (c - s)) * ((1 + ε) * Real.exp 1 * t ^ a)
            ≤ (c₁ / (c₀ - s₀)) * ((1 + ε) * Real.exp 1 * t ^ a) :=
          mul_le_mul_of_nonneg_right hratio
            (by dsimp only [q] at hq_pos; rw [h1mb] at hq_pos; exact hq_pos.le)
        _ = M * t ^ a := by dsimp only [M]; ring
        _ = t ^ b * (M * t ^ (a - b)) := by
          have hr : t ^ b * t ^ (a - b) = t ^ a := by
            rw [← Real.rpow_add ht_pos, add_sub_cancel]
          rw [← hr]; ring
        _ ≤ t ^ b * (M * (L / (2 * M))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htab_le hM_pos.le)
            (Real.rpow_pos_of_pos ht_pos b).le
        _ = t ^ b * (L / 2) := by congr 1; field_simp [hM_pos.ne']
    linarith

/-- Asymptotic consequence of the large-beta lower bound: for a sequence of graphs with
`|V m| → ∞`, uniformly bounded exterior average degree `≤ b < a`, seed and central fractions
satisfying `s₀ ≤ s m`, `c m ≤ c₁ < 1`, `c₀ - s₀ ≤ c m - s m`, and eventual edge-expansion
`(a, q)` of `G_m[C_m]` for every `0 < q < 1 / 3`, there exist `β ∈ (0, 1)` and `δ > 0` such
that uniform seeding exceeds central seeding by at least `δ |V m|` eventually. -/
theorem eventually_expectedInfectedRand_sub_ge_of_largeBeta {V : ℕ → Type*}
    [∀ m, Fintype (V m)] [∀ m, DecidableEq (V m)]
    (G : ∀ m, SimpleGraph (V m)) (C : ∀ m, Finset (V m)) (k : ℕ → ℕ)
    {a b s₀ c₀ c₁ : ℝ}
    (hb0 : 0 ≤ b) (hba : b < a) (hs₀ : 0 < s₀) (hc₀ : s₀ < c₀)
    (hc₁_pos : 0 < c₁) (hc₁ : c₁ < 1)
    (hn_top : Filter.Tendsto (fun m ↦ (Fintype.card (V m) : ℝ)) Filter.atTop Filter.atTop)
    (havg : ∀ᶠ m in Filter.atTop, avgDeg (G m) (C m)ᶜ ≤ b)
    (hs_lo : ∀ᶠ m in Filter.atTop, s₀ ≤ (k m : ℝ) / (Fintype.card (V m) : ℝ))
    (hc_hi : ∀ᶠ m in Filter.atTop, ((C m).card : ℝ) / (Fintype.card (V m) : ℝ) ≤ c₁)
    (hcs_lo : ∀ᶠ m in Filter.atTop,
      c₀ - s₀ ≤ ((C m).card : ℝ) / (Fintype.card (V m) : ℝ) -
        (k m : ℝ) / (Fintype.card (V m) : ℝ))
    (hexp : ∀ q : ℝ, 0 < q → q < 1 / 3 →
      ∀ᶠ m in Filter.atTop, HasEdgeExpansion ((G m).induce ((C m) : Set (V m))) a q) :
    ∃ (β : unitInterval) (δ : ℝ),
      (β : ℝ) ∈ Set.Ioo 0 1 ∧ 0 < δ ∧
      ∀ᶠ m in Filter.atTop,
        expectedInfectedRand (G m) β Finset.univ (k m) ≥
          expectedInfectedRand (G m) β (C m) (k m) + δ * (Fintype.card (V m) : ℝ) := by
  obtain ⟨β, δ₀, hβ_mem, hδ₀_pos, hq_pos, hq3, hrho_lt, hgap⟩ :=
    exists_largeBeta_gap_param hb0 hba one_pos hs₀ hc₀ hc₁_pos hc₁
  let q : ℝ := (1 + 1) * Real.exp 1 * (1 - (β : ℝ)) ^ a
  let ρ : ℝ := expandRho a q β
  have hrho_nn : 0 ≤ ρ := expandRho_nonneg a hq_pos.le β
  have hc₀_pos : 0 < c₀ := lt_trans hs₀ hc₀
  have hcs0_pos : 0 < c₀ - s₀ := sub_pos.mpr hc₀
  have hC_nat_top : Filter.Tendsto (fun m ↦ (C m).card) Filter.atTop Filter.atTop := by
    have hC_top : Filter.Tendsto (fun m ↦ ((C m).card : ℝ)) Filter.atTop Filter.atTop := by
      have hge : ∀ᶠ m in Filter.atTop, c₀ * (Fintype.card (V m) : ℝ) ≤ ((C m).card : ℝ) := by
        filter_upwards [hs_lo, hcs_lo, hn_top.eventually_gt_atTop 0] with m hsm hcsm hnm
        exact (le_div_iff₀ hnm).mp (by linarith)
      exact Filter.tendsto_atTop_mono' Filter.atTop hge
        (Filter.Tendsto.const_mul_atTop hc₀_pos hn_top)
    rw [Filter.tendsto_atTop_atTop]
    intro N
    obtain ⟨M, hM⟩ := (Filter.tendsto_atTop_atTop.mp hC_top) (N : ℝ)
    exact ⟨M, fun m hm ↦ by exact_mod_cast hM m hm⟩
  have hrho_ev : ∀ᶠ m in Filter.atTop, (1 + c₁ / (c₀ - s₀)) * ρ ^ (C m).card ≤ δ₀ / 4 := by
    have h0 : Filter.Tendsto (fun m ↦ (1 + c₁ / (c₀ - s₀)) * ρ ^ (C m).card)
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero, Function.comp_def] using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one hrho_nn hrho_lt).comp
          hC_nat_top).const_mul (1 + c₁ / (c₀ - s₀))
    exact h0.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < δ₀ / 4))
  have hexp_ev : ∀ᶠ m in Filter.atTop,
      Real.exp (-(2 * (((C m).card : ℝ) / (Fintype.card (V m) : ℝ)) * (k m : ℝ) / 3)) ≤
        δ₀ / 4 := by
    have harg_top : Filter.Tendsto
        (fun m ↦ 2 * (((C m).card : ℝ) / (Fintype.card (V m) : ℝ)) * (k m : ℝ) / 3)
        Filter.atTop Filter.atTop := by
      have hge : ∀ᶠ m in Filter.atTop,
          (2 * c₀ * s₀ / 3) * (Fintype.card (V m) : ℝ) ≤
            2 * (((C m).card : ℝ) / (Fintype.card (V m) : ℝ)) * (k m : ℝ) / 3 := by
        filter_upwards [hs_lo, hcs_lo, hn_top.eventually_gt_atTop 0] with m hsm hcsm hnm
        have hmul : c₀ * (s₀ * (Fintype.card (V m) : ℝ)) ≤
            (((C m).card : ℝ) / (Fintype.card (V m) : ℝ)) * (k m : ℝ) :=
          mul_le_mul (by linarith) ((le_div_iff₀ hnm).mp hsm) (by positivity) (by positivity)
        linarith
      exact Filter.tendsto_atTop_mono' Filter.atTop hge
        (Filter.Tendsto.const_mul_atTop (by positivity) hn_top)
    exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp harg_top).eventually
      (ge_mem_nhds (by positivity : (0 : ℝ) < δ₀ / 4))
  refine ⟨β, δ₀ / 2, hβ_mem, by positivity, ?_⟩
  filter_upwards [hn_top.eventually_gt_atTop 0, havg, hs_lo, hc_hi, hcs_lo,
    hexp q hq_pos hq3, hrho_ev, hexp_ev] with m hnm havgm hsm hcm hcsm hexpm hrhom hexpm'
  set n : ℝ := (Fintype.card (V m) : ℝ)
  set c : ℝ := ((C m).card : ℝ) / n
  set s : ℝ := (k m : ℝ) / n
  have hk_pos : 0 < k m := by
    exact_mod_cast (by nlinarith [(le_div_iff₀ hnm).mp hsm] : (0 : ℝ) < (k m : ℝ))
  have hkC : k m < (C m).card := by
    have : s < c := sub_pos.mp (lt_of_lt_of_le hcs0_pos hcsm)
    exact_mod_cast (div_lt_div_iff_of_pos_right hnm).mp this
  have hCn : (C m).card < Fintype.card (V m) := by
    have : ((C m).card : ℝ) < (Fintype.card (V m) : ℝ) :=
      (div_lt_one hnm).mp (lt_of_le_of_lt hcm hc₁)
    exact_mod_cast this
  have hmain := expectedInfectedRand_sub_ge_of_largeBeta (G m) β hk_pos hkC hCn
    hexpm hq_pos hq3 hβ_mem.2
  have hgapm := hgap hsm hcm hcsm havgm
  have hratio_le : 1 + c / (c - s) ≤ 1 + c₁ / (c₀ - s₀) := by
    linarith [div_le_div₀ hc₁_pos.le hcm hcs0_pos hcsm]
  have hrho_term : (1 + c / (c - s)) * n * ρ ^ (C m).card ≤ (δ₀ / 4) * n := by
    have h1 := mul_le_mul_of_nonneg_right hratio_le (pow_nonneg hrho_nn (C m).card)
    nlinarith
  have hexp_term : n * Real.exp (-(2 * c * (k m : ℝ) / 3)) ≤ (δ₀ / 4) * n := by nlinarith
  have hlead_term : δ₀ * n ≤
      s * (1 - c) * (1 - (β : ℝ)) ^ avgDeg (G m) (C m)ᶜ * n - (c / (c - s)) * q * n := by
    have := mul_le_mul_of_nonneg_right hgapm hnm.le
    linarith
  dsimp only [ge_iff_le] at hmain ⊢
  linarith

end LargeBetaMain

end Papers.arxiv_2304_11971
