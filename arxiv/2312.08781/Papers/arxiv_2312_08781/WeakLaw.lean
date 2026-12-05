module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Wu, Xuejun Wang, "The von Bahr-Esseen
   type inequality under sub-linear expectations and applications", arXiv:2312.08781v1,
   https://arxiv.org/abs/2312.08781v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_08781.VonBahrEsseen

/-!
# Kolmogorov-Type Weak Law of Large Numbers under Sublinear Expectations

This module formalizes the Kolmogorov-type weak law of large numbers for non-identically
distributed extended negatively dependent (END) sequences under sublinear expectations from
Section 2 and Section 4 of Wu and Wang ("The von Bahr-Esseen type inequality under sub-linear
expectations and applications", `arXiv:2312.08781v1`) under standard Lean axioms, together with
non-vacuity and `K = 2` sharpness witnesses.

## Main declarations

* `Papers.arxiv_2312_08781.thm2_3`, `Papers.arxiv_2312_08781.thm2_3_lowerCapacity`:
  Kolmogorov-type weak law of large numbers for non-identically distributed END sequences under
  uniform integrability, in upper-capacity and mean-interval lower-capacity forms.
* `Papers.arxiv_2312_08781.exists_thm2_3_witness`: intended-domain witness on
  `infinitePiSymmetricCredal` with strict second-moment Knightian ambiguity `1 < 4`.
* `Papers.arxiv_2312_08781.exists_thm2_1_2_3_sharp_K2_witness`: intended-domain witness with
  strict Knightian ambiguity and `IsENDWith Eh X 2` while failing `IsUpperENDWith Eh X 1`.

## Source correspondence

Corresponds to the Kolmogorov-type weak law of large numbers in Section 2 and its proof in
Section 4 of `main.tex`:
- Kolmogorov-type weak law of large numbers (`Theorem 2.3`, `(M5)`): `thm2_3`,
  `thm2_3_lowerCapacity`.
- Non-vacuity and `K = 2` sharpness witnesses: `exists_thm2_3_witness`,
  `exists_thm2_1_2_3_sharp_K2_witness`.

## Formalization Notes

None.
-/

public section

open ProbabilityTheory MeasureTheory Set Filter
open scoped Topology BigOperators

namespace Papers.arxiv_2312_08781

section AuxHelpers

private lemma ereal_coe_prod (s : Finset ℕ+) (r : ℕ+ → ℝ) :
    ∏ i ∈ s, (r i : EReal) = ((∏ i ∈ s, r i : ℝ) : EReal) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, ih, EReal.coe_mul]

private lemma ereal_coe_sum (s : Finset ℕ+) (r : ℕ+ → ℝ) :
    ∑ i ∈ s, (r i : EReal) = ((∑ i ∈ s, r i : ℝ) : EReal) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ih, EReal.coe_add]


private lemma ereal_toReal_neg (a : EReal) : (-a).toReal = -a.toReal := by
  induction a <;> simp


private lemma abs_sub_clamp_eq_max {c x : ℝ} (hc : 0 ≤ c) :
    |x - max (-c) (min x c)| = max (|x| - c) 0 := by
  rcases le_total x (-c) with h1 | h1
  · rw [min_eq_left (h1.trans (by linarith)), max_eq_left h1, abs_of_nonpos (sub_nonpos.mpr h1),
      abs_of_nonpos (h1.trans (neg_nonpos.mpr hc)), max_eq_left (by linarith)]; ring
  · rcases le_total x c with h2 | h2
    · rw [min_eq_left h2, max_eq_right h1, sub_self, abs_zero,
        max_eq_right (sub_nonpos.mpr (abs_le.mpr ⟨h1, h2⟩))]
    · rw [min_eq_right h2, max_eq_right (by linarith), abs_of_nonneg (sub_nonneg.mpr h2),
        abs_of_nonneg (hc.trans h2), max_eq_left (by linarith)]

private lemma clamp_centered_props {Ω : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → ℝ)}
    {Eh : (Ω → ℝ) → EReal} (hEh : IsPengSublinearExpectation 𝓗 Eh) {K c : ℝ} (hc : 0 ≤ c)
    {X : ℕ+ → Ω → ℝ} (hX_mem : ∀ n, X n ∈ 𝓗) (hEND : IsUpperENDWith Eh X K) :
    let X₁ : ℕ+ → Ω → ℝ := fun i ω ↦ max (-c) (min (X i ω) c)
    let Z : ℕ+ → Ω → ℝ := fun i ω ↦ X₁ i ω - (Eh (X₁ i)).toReal
    (∀ i, X₁ i ∈ 𝓗) ∧ (∀ i ω, |X₁ i ω| ≤ c) ∧
      (∀ i, ((Eh (X₁ i)).toReal : EReal) = Eh (X₁ i) ∧ |(Eh (X₁ i)).toReal| ≤ c) ∧
      (∀ i, Z i ∈ 𝓗) ∧ IsUpperENDWith Eh Z K ∧ (∀ i, Eh (Z i) ≤ 0) ∧
      (∀ i ω, |Z i ω| ≤ 2 * c) := by
  intro X₁ Z
  have hX₁_mem : ∀ i, X₁ i ∈ 𝓗 := fun i ↦
    hEh.isPengObservableSpace.comp_one (hX_mem i) (isPengBoundedLip_clamp c).isPengLocalLip
  have hX₁_bdd : ∀ i ω, |X₁ i ω| ≤ c := fun i ω ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hX₁_fin := fun i ↦ hEh.eq_coe_toReal_of_abs_le_const (hX₁_mem i) (hX₁_bdd i)
  refine ⟨hX₁_mem, hX₁_bdd, hX₁_fin,
    fun i ↦ hEh.isPengObservableSpace.sub_mem (hX₁_mem i) (hEh.isPengObservableSpace.const_mem _),
    (hEND.clamp (fun _ ↦ c)).sub_const (fun i ↦ (Eh (X₁ i)).toReal), fun i ↦ ?_, fun i ω ↦ ?_⟩
  · dsimp only [Z]; rw [hEh.map_sub_const (hX₁_mem i), ← (hX₁_fin i).1, EReal.toReal_coe,
      ← EReal.coe_sub, sub_self, EReal.coe_zero]
  · have htri : |X₁ i ω - (Eh (X₁ i)).toReal| ≤ |X₁ i ω| + |(Eh (X₁ i)).toReal| := by
      simpa [sub_eq_add_neg] using abs_add_le (X₁ i ω) (-(Eh (X₁ i)).toReal)
    linarith [hX₁_bdd i ω, (hX₁_fin i).2]

private lemma finset_prod_pnat_split {α : Type*} [CommMonoid α] (s : Finset ℕ+) (u : ℕ+ → α) :
    ∏ i ∈ s, u i = (if (1 : ℕ+) ∈ s then u 1 else 1) *
      ((if (2 : ℕ+) ∈ s then u 2 else 1) * ∏ i ∈ (s.erase 1).erase 2, u i) := by
  have h12 : (1 : ℕ+) ≠ 2 := by decide
  by_cases h1 : (1 : ℕ+) ∈ s <;> by_cases h2 : (2 : ℕ+) ∈ s
  · rw [ite_eq_left h1, ite_eq_left h2, ← Finset.mul_prod_erase s u h1,
      ← Finset.mul_prod_erase (s.erase 1) u (Finset.mem_erase.mpr ⟨h12.symm, h2⟩)]
  · rw [ite_eq_left h1, ite_eq_right h2, one_mul,
      Finset.erase_eq_of_notMem fun h ↦ h2 (Finset.mem_of_mem_erase h),
      ← Finset.mul_prod_erase s u h1]
  · rw [ite_eq_right h1, ite_eq_left h2, one_mul, Finset.erase_eq_of_notMem h1,
      ← Finset.mul_prod_erase s u h2]
  · rw [ite_eq_right h1, ite_eq_right h2, one_mul, one_mul, Finset.erase_eq_of_notMem h1,
      Finset.erase_eq_of_notMem h2]

end AuxHelpers

/-! ### 3. Kolmogorov-type weak law of large numbers for END sequences -/

section WeakLawOfLargeNumbers

private lemma finite_of_uniformIntegrable_iSup {Ω : Type*} [MeasurableSpace Ω]
    {𝓗 : Set (Ω → ℝ)} {Eh : (Ω → ℝ) → EReal} (hEh : IsPengSublinearExpectation 𝓗 Eh)
    {X : ℕ+ → Ω → ℝ} (hX_mem : ∀ n, X n ∈ 𝓗)
    (hui : Filter.Tendsto (fun c : ℝ ↦ ⨆ i : ℕ+, Eh (fun ω ↦ max (|X i ω| - c) 0))
      Filter.atTop (nhds 0)) :
    ∀ i : ℕ+, Eh (fun ω ↦ |X i ω|) ≠ ⊤ := by
  obtain ⟨c₀, hc₀⟩ := ((hui.eventually (Iio_mem_nhds (by simp : (0 : EReal) < 1))).and
    (eventually_ge_atTop (0 : ℝ))).exists
  intro i
  have htail_mem : (fun ω ↦ max (|X i ω| - c₀) 0) ∈ 𝓗 :=
    hEh.isPengObservableSpace.max_mem
      (hEh.isPengObservableSpace.sub_mem (hEh.isPengObservableSpace.abs_mem (hX_mem i))
        (hEh.isPengObservableSpace.const_mem c₀))
      hEh.isPengObservableSpace.zero_mem
  have htail_lt := (le_iSup (fun j : ℕ+ ↦ Eh (fun ω ↦ max (|X j ω| - c₀) 0)) i).trans_lt hc₀.1
  have hm := hEh.mono (hEh.isPengObservableSpace.abs_mem (hX_mem i))
    (hEh.isPengObservableSpace.add_mem htail_mem (hEh.isPengObservableSpace.const_mem c₀))
    fun ω ↦ by change |X i ω| ≤ max (|X i ω| - c₀) 0 + c₀; linarith [le_max_left (|X i ω| - c₀) 0]
  rw [show (fun ω ↦ max (|X i ω| - c₀) 0) + (fun _ : Ω ↦ c₀) =
    fun ω ↦ max (|X i ω| - c₀) 0 + c₀ from rfl, hEh.map_add_const htail_mem c₀] at hm
  have hle : Eh (fun ω ↦ |X i ω|) ≤ ((1 + c₀ : ℝ) : EReal) :=
    calc Eh (fun ω ↦ |X i ω|) ≤ Eh (fun ω ↦ max (|X i ω| - c₀) 0) + (c₀ : EReal) := hm
      _ ≤ (1 : EReal) + (c₀ : EReal) := add_le_add htail_lt.le le_rfl
      _ = ((1 + c₀ : ℝ) : EReal) := by rw [← EReal.coe_one, ← EReal.coe_add]
  exact (hle.trans_lt (EReal.coe_lt_top _)).ne

private lemma thm2_3_one_sided {Ω : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → ℝ)}
    {Eh : (Ω → ℝ) → EReal} (hEh : IsPengSublinearExpectation 𝓗 Eh)
    {K : ℝ} {Y : ℕ+ → Ω → ℝ} (hY_mem : ∀ n, Y n ∈ 𝓗)
    (hEND : IsUpperENDWith Eh Y K)
    (hui : Filter.Tendsto (fun c : ℝ ↦ ⨆ i : ℕ+, Eh (fun ω ↦ max (|Y i ω| - c) 0))
      Filter.atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun n : ℕ+ ↦ pengUpperCapacity 𝓗 Eh
      {ω | ε < (∑ i ∈ Finset.Icc 1 n, (Y i ω - (Eh (Y i)).toReal)) / (n : ℕ)})
      Filter.atTop (nhds 0) := by
  have hY_fin := fun i ↦ (hEh.finite_of_abs_expectation_ne_top (hY_mem i)
    (finite_of_uniformIntegrable_iSup hEh hY_mem hui i)).1
  rw [Metric.tendsto_atTop]; intro δ hδ
  let η : ℝ := min (ε / 3) (ε * δ / 9)
  have hη : 0 < η := lt_min (by linarith) (by positivity)
  obtain ⟨c, hc_lt, hc1⟩ := ((hui.eventually (Iio_mem_nhds (EReal.coe_pos.mpr hη))).and
    (eventually_ge_atTop (1 : ℝ))).exists
  have hc0 : 0 ≤ c := by linarith
  let Y₃ : ℕ+ → Ω → ℝ := fun i ω ↦ max (-c) (min (Y i ω) c)
  let Y₄ : ℕ+ → Ω → ℝ := fun i ω ↦ Y i ω - Y₃ i ω
  let Z : ℕ+ → Ω → ℝ := fun i ω ↦ Y₃ i ω - (Eh (Y₃ i)).toReal
  obtain ⟨hY₃_mem, _, hY₃_fin, hZ_mem, hZ_END, hZ_mean, hZ_bdd⟩ :=
    clamp_centered_props hEh hc0 hY_mem hEND
  have hY₄_mem : ∀ i, Y₄ i ∈ 𝓗 := fun i ↦ hEh.isPengObservableSpace.sub_mem (hY_mem i) (hY₃_mem i)
  have hY₄_le : ∀ i : ℕ+, Eh (fun ω ↦ |Y₄ i ω|) ≤ (η : EReal) := fun i ↦ by
    simp_rw [show ∀ ω, |Y₄ i ω| = max (|Y i ω| - c) 0 from fun ω ↦ abs_sub_clamp_eq_max hc0]
    exact (le_iSup (fun j : ℕ+ ↦ Eh (fun ω ↦ max (|Y j ω| - c) 0)) i).trans hc_lt.le
  have hK1 : 1 ≤ K := hEND.one_le
  let C₂ : ℝ := 16 * (1 + K * Real.exp 1) * (9 / ε ^ 2) * (4 * c ^ 2)
  obtain ⟨m, hm⟩ := exists_nat_gt (C₂ / (δ / 2))
  refine ⟨⟨m + 1, Nat.succ_pos m⟩, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hEh.pengUpperCapacity_nonneg _)]
  let s : Finset ℕ+ := Finset.Icc (1 : ℕ+) n
  have hs_card : (s.card : ℝ) = ((n : ℕ) : ℝ) := by simp [s, PNat.card_Icc]
  have hn_pos : (0 : ℝ) < ((n : ℕ) : ℝ) := Nat.cast_pos.mpr n.pos
  have hgap : ∑ i ∈ s, ((Eh (Y₃ i)).toReal - (Eh (Y i)).toReal) ≤ ((n : ℕ) : ℝ) * (ε / 3) := by
    have hterm : ∀ i ∈ s, (Eh (Y₃ i)).toReal - (Eh (Y i)).toReal ≤ ε / 3 := fun i _ ↦ by
      have hsub := hEh.sub_le_map_abs_sub (hY₃_mem i) (hY_mem i) (hY_fin i).1 (hY_fin i).2
      rw [show (fun ω ↦ |Y₃ i ω - Y i ω|) = fun ω ↦ |Y₄ i ω| by
        ext ω; dsimp only [Y₄]; rw [abs_sub_comm]] at hsub
      have hle := hsub.trans (hY₄_le i)
      rw [← (hY₃_fin i).1, ← EReal.coe_toReal (hY_fin i).1 (hY_fin i).2, ← EReal.coe_sub,
        EReal.coe_le_coe_iff] at hle
      exact hle.trans (min_le_left _ _)
    calc ∑ i ∈ s, ((Eh (Y₃ i)).toReal - (Eh (Y i)).toReal)
        ≤ ∑ _i ∈ s, (ε / 3) := Finset.sum_le_sum hterm
      _ = ((n : ℕ) : ℝ) * (ε / 3) := by rw [Finset.sum_const, nsmul_eq_mul, hs_card]
  have hsub_ev : {ω | ε < (∑ i ∈ s, (Y i ω - (Eh (Y i)).toReal)) / (n : ℕ)} ⊆
      {ω | ε * ((n : ℕ) : ℝ) / 3 < ∑ i ∈ s, Z i ω} ∪
        {ω | ε * ((n : ℕ) : ℝ) / 3 < ∑ i ∈ s, |Y₄ i ω|} := fun ω hω ↦ by
    have hω' : ε * ((n : ℕ) : ℝ) < ∑ i ∈ s, (Y i ω - (Eh (Y i)).toReal) :=
      (lt_div_iff₀ hn_pos).mp hω
    have hdecomp : ∑ i ∈ s, (Y i ω - (Eh (Y i)).toReal) =
        (∑ i ∈ s, Z i ω) + ∑ i ∈ s, ((Eh (Y₃ i)).toReal - (Eh (Y i)).toReal) +
          ∑ i ∈ s, Y₄ i ω := by
      simp only [Z, Y₄]; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hY₄_sum := Finset.sum_le_sum fun i (_ : i ∈ s) ↦ le_abs_self (Y₄ i ω)
    by_contra hnot; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
    linarith [hnot.1, hnot.2, hgap, hY₄_sum, hdecomp]
  have hboundZ :
      pengUpperCapacity 𝓗 Eh {ω | ε * ((n : ℕ) : ℝ) / 3 < ∑ i ∈ s, Z i ω} < δ / 2 := by
    have hZ_sq_le : ∀ i ω, |Z i ω| ^ (2 : ℝ) ≤ 4 * c ^ 2 := fun i ω ↦ by
      rw [Real.rpow_two]; exact (pow_le_pow_left₀ (abs_nonneg _) (hZ_bdd i ω) 2).trans_eq (by ring)
    have hfinZ : ∀ i ∈ s, Eh (fun ω ↦ |Z i ω| ^ (2 : ℝ)) ≠ ⊤ := fun i _ ↦
      (hEh.ne_top_of_bounded (hEh.isPengObservableSpace.abs_rpow_mem (hZ_mem i) one_le_two)
        (hZ_sq_le i)).2
    have hthm := thm2_2_upper_toReal hEh one_lt_two le_rfl hZ_mem hZ_END hZ_mean
      (by positivity : 0 < ε * ((n : ℕ) : ℝ) / 3) n hfinZ
    have hsumZ : ∑ i ∈ s, (Eh (fun ω ↦ |Z i ω| ^ (2 : ℝ))).toReal ≤
        ((n : ℕ) : ℝ) * (4 * c ^ 2) := by
      refine (Finset.sum_le_sum fun i hi ↦ ?_).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, hs_card])
      have hZp_mem := hEh.isPengObservableSpace.abs_rpow_mem (hZ_mem i) one_le_two
      have hle := (hEh.ne_top_of_bounded hZp_mem (hZ_sq_le i)).1
      have hbot : Eh (fun ω ↦ |Z i ω| ^ (2 : ℝ)) ≠ ⊥ := ((EReal.bot_lt_coe 0).trans_le
        (hEh.nonneg_of_nonneg hZp_mem fun _ ↦ Real.rpow_nonneg (abs_nonneg _) 2)).ne'
      rwa [← EReal.coe_toReal (hfinZ i hi) hbot, EReal.coe_le_coe_iff] at hle
    have hx_neg2 : (ε * ((n : ℕ) : ℝ) / 3) ^ (-(2 : ℝ)) = 9 / ε ^ 2 / ((n : ℕ) : ℝ) ^ 2 := by
      rw [Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]; field_simp [hε.ne', hn_pos.ne']; norm_num
    have hmul := mul_le_mul_of_nonneg_left hsumZ (show 0 ≤ (4 : ℝ) ^ (2 : ℝ) *
      (1 + K * Real.exp 1) * (ε * ((n : ℕ) : ℝ) / 3) ^ (-(2 : ℝ)) by positivity)
    have hC_eq : (4 : ℝ) ^ (2 : ℝ) * (1 + K * Real.exp 1) *
        (ε * ((n : ℕ) : ℝ) / 3) ^ (-(2 : ℝ)) * (((n : ℕ) : ℝ) * (4 * c ^ 2)) =
        C₂ / ((n : ℕ) : ℝ) := by
      rw [hx_neg2, show (4 : ℝ) ^ (2 : ℝ) = 16 by norm_num]; dsimp only [C₂]
      field_simp [hε.ne', hn_pos.ne']
    have hn_gt : C₂ / (δ / 2) < ((n : ℕ) : ℝ) :=
      hm.trans (lt_of_lt_of_le (by simp) (Nat.cast_le.mpr hn))
    exact (hthm.trans hmul).trans_lt (hC_eq ▸ (div_lt_iff₀ hn_pos).mpr
      (by have := (div_lt_iff₀ (half_pos hδ)).mp hn_gt; linarith))
  have hboundY₄ :
      pengUpperCapacity 𝓗 Eh {ω | ε * ((n : ℕ) : ℝ) / 3 < ∑ i ∈ s, |Y₄ i ω|} < δ / 2 := by
    have hsum_mem := hEh.isPengObservableSpace.sum_mem s fun i _ ↦
      hEh.isPengObservableSpace.abs_mem (hY₄_mem i)
    have hsum_le : Eh (fun ω ↦ ∑ i ∈ s, |Y₄ i ω|) ≤ ((((n : ℕ) : ℝ) * η : ℝ) : EReal) :=
      (hEh.map_sum_le_of_nonneg s (fun i _ ↦ hEh.isPengObservableSpace.abs_mem (hY₄_mem i))
        (fun _ _ _ ↦ abs_nonneg _)).trans ((Finset.sum_le_sum fun i _ ↦ hY₄_le i).trans_eq (by
          rw [ereal_coe_sum, Finset.sum_const, nsmul_eq_mul, hs_card]))
    have hmkv := hEh.pengUpperCapacity_markov_gt hsum_mem
      (fun ω ↦ Finset.sum_nonneg fun i _ ↦ abs_nonneg _)
      (by positivity : 0 < ε * ((n : ℕ) : ℝ) / 3) hsum_le
    rw [show (((n : ℕ) : ℝ) * η) / (ε * ((n : ℕ) : ℝ) / 3) = 3 * η / ε by
      field_simp [hε.ne', hn_pos.ne']] at hmkv
    have hη_le : 3 * η / ε ≤ δ / 3 := by
      have h1 : η ≤ ε * δ / 9 := min_le_right _ _
      calc 3 * η / ε ≤ 3 * (ε * δ / 9) / ε := by gcongr
        _ = δ / 3 := by field_simp [hε.ne']; ring
    exact hmkv.trans_lt (hη_le.trans_lt (by linarith))
  exact (hEh.pengUpperCapacity_mono hsub_ev).trans_lt
    ((hEh.pengUpperCapacity_union_le _ _).trans_lt (by linarith [hboundZ, hboundY₄]))

/-- **Kolmogorov-type weak law of large numbers for END sequences**: under uniform integrability
`⨆ i, Eh (max (|X i| - c) 0) → 0`, the upper capacity of the empirical average falling below
`n⁻¹ ∑ (pengLowerExpectation Eh (X i)).toReal - ε` or above `n⁻¹ ∑ (Eh (X i)).toReal + ε`
converges to `0` as `n → ∞`. -/
theorem thm2_3 {Ω : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → ℝ)}
    {Eh : (Ω → ℝ) → EReal} (hEh : IsPengSublinearExpectation 𝓗 Eh)
    {K : ℝ} {X : ℕ+ → Ω → ℝ} (hX_mem : ∀ n, X n ∈ 𝓗)
    (hEND : IsENDWith Eh X K)
    (hui : Filter.Tendsto (fun c : ℝ ↦ ⨆ i : ℕ+, Eh (fun ω ↦ max (|X i ω| - c) 0))
      Filter.atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun n : ℕ+ ↦ pengUpperCapacity 𝓗 Eh
      ({ω | (∑ i ∈ Finset.Icc 1 n, (X i ω - (pengLowerExpectation Eh (X i)).toReal)) /
        (n : ℕ) < -ε} ∪
       {ω | ε < (∑ i ∈ Finset.Icc 1 n, (X i ω - (Eh (X i)).toReal)) / (n : ℕ)}))
      Filter.atTop (nhds 0) := by
  have hpos := thm2_3_one_sided hEh hX_mem hEND.isUpperENDWith hui hε
  let X' : ℕ+ → Ω → ℝ := fun i ω ↦ -X i ω
  have hX'_mem : ∀ n, X' n ∈ 𝓗 := fun n ↦ hEh.isPengObservableSpace.neg_mem (hX_mem n)
  have hui' : Filter.Tendsto (fun c : ℝ ↦ ⨆ i : ℕ+, Eh (fun ω ↦ max (|X' i ω| - c) 0))
      Filter.atTop (nhds 0) := by simpa [X', abs_neg] using hui
  have hneg := thm2_3_one_sided hEh hX'_mem hEND.neg.isUpperENDWith hui' hε
  have hev_neg : (fun n : ℕ+ ↦ pengUpperCapacity 𝓗 Eh
      {ω | ε < (∑ i ∈ Finset.Icc 1 n, (X' i ω - (Eh (X' i)).toReal)) / (n : ℕ)}) =
      fun n : ℕ+ ↦ pengUpperCapacity 𝓗 Eh
      {ω | (∑ i ∈ Finset.Icc 1 n, (X i ω - (pengLowerExpectation Eh (X i)).toReal)) /
        (n : ℕ) < -ε} := by
    ext1 n; congr 1; ext ω; simp only [Set.mem_ofPred_eq, X']
    have hE_eq : ∀ i : ℕ+, (Eh (fun ω' ↦ -X i ω')).toReal =
        -(pengLowerExpectation Eh (X i)).toReal := fun i ↦ by
      rw [pengLowerExpectation_apply, ereal_toReal_neg, neg_neg]; rfl
    simp_rw [hE_eq, show ∀ i : ℕ+, -X i ω - -(pengLowerExpectation Eh (X i)).toReal =
      -(X i ω - (pengLowerExpectation Eh (X i)).toReal) from fun _ ↦ by ring,
      Finset.sum_neg_distrib, neg_div, lt_neg]
  rw [hev_neg] at hneg
  refine squeeze_zero (fun n ↦ hEh.pengUpperCapacity_nonneg _)
    (fun n ↦ hEh.pengUpperCapacity_union_le _ _) ?_
  simpa only [add_zero] using hneg.add hpos

/-- **Lower-capacity Kolmogorov weak law of large numbers**: under the hypotheses of `thm2_3`,
when `Eh (X n) = μUpper` and `pengLowerExpectation Eh (X n) = μLower` for all `n`, the lower
capacity of `{ω | μLower - ε ≤ (∑_{i=1}^n X_i) / n ≤ μUpper + ε}` converges to `1` as
`n → ∞`. -/
theorem thm2_3_lowerCapacity {Ω : Type*} [MeasurableSpace Ω] {𝓗 : Set (Ω → ℝ)}
    {Eh : (Ω → ℝ) → EReal} (hEh : IsPengSublinearExpectation 𝓗 Eh)
    {K : ℝ} {X : ℕ+ → Ω → ℝ} (hX_mem : ∀ n, X n ∈ 𝓗)
    (hEND : IsENDWith Eh X K)
    (hui : Filter.Tendsto (fun c : ℝ ↦ ⨆ i : ℕ+, Eh (fun ω ↦ max (|X i ω| - c) 0))
      Filter.atTop (nhds 0))
    {μUpper μLower : ℝ}
    (hupper : ∀ n, Eh (X n) = (μUpper : EReal))
    (hlower : ∀ n, pengLowerExpectation Eh (X n) = (μLower : EReal))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun n : ℕ+ ↦ pengLowerCapacity 𝓗 Eh
      {ω | μLower - ε ≤ (∑ i ∈ Finset.Icc 1 n, X i ω) / (n : ℕ) ∧
        (∑ i ∈ Finset.Icc 1 n, X i ω) / (n : ℕ) ≤ μUpper + ε})
      Filter.atTop (nhds 1) := by
  have hlim := thm2_3 hEh hX_mem hEND hui hε
  have hsub_eq : ∀ n : ℕ+,
      ({ω | μLower - ε ≤ (∑ i ∈ Finset.Icc 1 n, X i ω) / (n : ℕ) ∧
        (∑ i ∈ Finset.Icc 1 n, X i ω) / (n : ℕ) ≤ μUpper + ε} : Set Ω)ᶜ =
      {ω | (∑ i ∈ Finset.Icc 1 n, (X i ω - (pengLowerExpectation Eh (X i)).toReal)) /
        (n : ℕ) < -ε} ∪
      {ω | ε < (∑ i ∈ Finset.Icc 1 n, (X i ω - (Eh (X i)).toReal)) / (n : ℕ)} := fun n ↦ by
    ext ω
    have hcard : (Finset.Icc (1 : ℕ+) n).card = (n : ℕ) := by simp [PNat.card_Icc]
    have hn_ne : ((n : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr n.pos).ne'
    have hlo : ∀ i : ℕ+, (pengLowerExpectation Eh (X i)).toReal = μLower := fun i ↦ by
      rw [hlower i, EReal.toReal_coe]
    have hhi : ∀ i : ℕ+, (Eh (X i)).toReal = μUpper := fun i ↦ by rw [hupper i, EReal.toReal_coe]
    have hdiv : ∀ c : ℝ, (∑ i ∈ Finset.Icc 1 n, (X i ω - c)) / ((n : ℕ) : ℝ) =
        (∑ i ∈ Finset.Icc 1 n, X i ω) / ((n : ℕ) : ℝ) - c := fun c ↦ by
      rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul, sub_div,
        mul_div_cancel_left₀ _ hn_ne]
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, hlo, hhi, hdiv,
      not_and_or, not_le]
    constructor <;> rintro (h | h) <;> [exact Or.inl (by linarith); exact Or.inr (by linarith);
      exact Or.inl (by linarith); exact Or.inr (by linarith)]
  have h1 : Filter.Tendsto (fun n : ℕ+ ↦ 1 - pengUpperCapacity 𝓗 Eh
      {ω | μLower - ε ≤ (∑ i ∈ Finset.Icc 1 n, X i ω) / (n : ℕ) ∧
        (∑ i ∈ Finset.Icc 1 n, X i ω) / (n : ℕ) ≤ μUpper + ε}ᶜ)
      Filter.atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub (hlim.congr fun n ↦ by rw [hsub_eq n])
  simpa only [pengLowerCapacity_apply, sub_zero] using h1

end WeakLawOfLargeNumbers


/-! ### 4. Non-vacuity and sharpness witnesses -/

section NonVacuityWitnesses

/-- **Non-vacuity witness for the Kolmogorov-type weak law of large numbers**: derived directly
from `exists_isENDWith_infinitePi_credal`, proving uniform integrability from bounded second
moments `Eh (X n ^ 2) = 4` alongside strict Knightian ambiguity `1 < 4`, and verifying the
weak-law conclusion of `thm2_3`. -/
theorem exists_thm2_3_witness :
    ∃ (𝓗 : Set ((ℕ+ → ℝ) → ℝ)) (Eh : ((ℕ+ → ℝ) → ℝ) → EReal) (X : ℕ+ → (ℕ+ → ℝ) → ℝ),
      IsPengSublinearExpectation 𝓗 Eh ∧ (∀ n, X n ∈ 𝓗) ∧ IsENDWith Eh X 1 ∧
        (∀ n, pengLowerExpectation Eh (fun ω ↦ X n ω ^ 2) = 1 ∧
          Eh (fun ω ↦ X n ω ^ 2) = 4) ∧
        Filter.Tendsto (fun c : ℝ ↦ ⨆ i : ℕ+, Eh (fun ω ↦ max (|X i ω| - c) 0))
          Filter.atTop (nhds 0) ∧
        ∀ {ε : ℝ}, 0 < ε →
          Filter.Tendsto (fun n : ℕ+ ↦ pengLowerCapacity 𝓗 Eh
            {ω | -ε ≤ (∑ i ∈ Finset.Icc 1 n, X i ω) / (n : ℕ) ∧
              (∑ i ∈ Finset.Icc 1 n, X i ω) / (n : ℕ) ≤ ε})
            Filter.atTop (nhds 1) := by
  obtain ⟨𝓗, Eh, X, hS, hX_mem, hEND, _, hmean, hvar⟩ := exists_isENDWith_infinitePi_credal
  have hui : Filter.Tendsto (fun c : ℝ ↦ ⨆ i : ℕ+, Eh (fun ω ↦ max (|X i ω| - c) 0))
      Filter.atTop (nhds 0) := by
    have htail_mem : ∀ c : ℝ, ∀ i : ℕ+, (fun ω ↦ max (|X i ω| - c) 0) ∈ 𝓗 := fun c i ↦
      hS.isPengObservableSpace.max_mem (hS.isPengObservableSpace.sub_mem
        (hS.isPengObservableSpace.abs_mem (hX_mem i)) (hS.isPengObservableSpace.const_mem c))
        hS.isPengObservableSpace.zero_mem
    have hle_inv : ∀ c : ℝ, 0 < c →
        ⨆ i : ℕ+, Eh (fun ω ↦ max (|X i ω| - c) 0) ≤ ((c⁻¹ : ℝ) : EReal) := fun c hc ↦
      iSup_le fun i ↦ by
        have hsq_mem := hS.isPengObservableSpace.pow_mem (hX_mem i) 2
        have hpt : (fun ω ↦ max (|X i ω| - c) 0) ≤ fun ω ↦ (4 * c)⁻¹ * (X i ω ^ 2) := fun ω ↦ by
          change max (|X i ω| - c) 0 ≤ (4 * c)⁻¹ * (X i ω ^ 2)
          rcases le_total (|X i ω|) c with hle | hlt
          · rw [max_eq_right (sub_nonpos.mpr hle)]; exact mul_nonneg (by positivity) (sq_nonneg _)
          · rw [max_eq_left (sub_nonneg.mpr hlt), le_inv_mul_iff₀ (by positivity : 0 < 4 * c),
              ← sq_abs (X i ω)]; nlinarith [sq_nonneg (|X i ω| - 2 * c)]
        have hm := hS.mono (htail_mem c i) (hS.isPengObservableSpace.smul_mem (4 * c)⁻¹ hsq_mem) hpt
        rw [hS.map_smul_of_nonneg (by positivity) hsq_mem, (hvar i).2,
          show (4 : EReal) = ((4 : ℝ) : EReal) from rfl, ← EReal.coe_mul] at hm
        exact hm.trans_eq (by congr 1; field_simp [hc.ne'])
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp
        tendsto_inv_atTop_zero)
      (Eventually.of_forall fun c ↦ le_iSup_of_le 1 (hS.nonneg_of_nonneg (htail_mem c 1)
        fun _ ↦ le_max_right _ _))
      (eventually_atTop.mpr ⟨1, fun c hc ↦ hle_inv c (by linarith)⟩)
  exact ⟨𝓗, Eh, X, hS, hX_mem, hEND, hvar, hui, fun {ε} hε ↦ by
    simpa using thm2_3_lowerCapacity hS hX_mem hEND hui
      (fun n ↦ (hmean n).1) (fun n ↦ (hmean n).2) hε⟩

private noncomputable def twoPointSymmCredal : Set (Measure ℝ) :=
  {twoPointSymmMeasure 1, twoPointSymmMeasure 2}

private lemma twoPointSymmCredal_eval (c2 : ℝ → ℝ) (hc2_m : Measurable c2)
    (hc2_vals : c2 (-1) = -1 ∧ c2 1 = 1 ∧ c2 (-2) = -2 ∧ c2 2 = 2)
    {g : ℝ → ℝ} (hg : Measurable g) {M : ℝ} (hbdd : ∀ ω, |g (c2 ω)| ≤ M) :
    credalPengUpperExpectation twoPointSymmCredal (fun ω ↦ g (c2 ω)) =
      ((max ((1 / 2 : ℝ) * g (-1) + (1 / 2 : ℝ) * g 1)
        ((1 / 2 : ℝ) * g (-2) + (1 / 2 : ℝ) * g 2) : ℝ) : EReal) := by
  have hne : twoPointSymmCredal.Nonempty := ⟨twoPointSymmMeasure 1, Set.mem_insert _ _⟩
  have hprob : ∀ P ∈ twoPointSymmCredal, IsProbabilityMeasure P := fun P hP ↦ by
    rcases hP with rfl | rfl <;> infer_instance
  have hm : (fun ω ↦ g (c2 ω)) ∈ boundedMeasurablePengDomain ℝ :=
    mem_boundedMeasurablePengDomain_iff.mpr ⟨hg.comp hc2_m, M, hbdd⟩
  rw [credalPengUpperExpectation_eq_upperExpectation_of_bounded hne hprob hm,
    EReal.coe_eq_coe_iff, upperExpectation_apply]
  have hQ : ∀ a : ℝ, a = 1 ∨ a = 2 →
      ∫ ω, g (c2 ω) ∂twoPointSymmMeasure a = (1 / 2 : ℝ) * g (-a) + (1 / 2 : ℝ) * g a :=
    fun a ha ↦ by rw [integral_twoPointSymmMeasure]; rcases ha with rfl | rfl <;> simp [hc2_vals]
  have hQ_le : ∀ P ∈ twoPointSymmCredal, ∫ ω, g (c2 ω) ∂P ≤
      max ((1 / 2 : ℝ) * g (-1) + (1 / 2 : ℝ) * g 1)
        ((1 / 2 : ℝ) * g (-2) + (1 / 2 : ℝ) * g 2) := fun P hP ↦ by
    rcases hP with rfl | rfl <;> [rw [hQ 1 (Or.inl rfl)]; rw [hQ 2 (Or.inr rfl)]] <;>
      [exact le_max_left _ _; exact le_max_right _ _]
  have hbdd_sup : BddAbove ((fun P : Measure ℝ ↦ ∫ ω, g (c2 ω) ∂P) '' twoPointSymmCredal) :=
    ⟨_, by rintro _ ⟨P, hP, rfl⟩; exact hQ_le P hP⟩
  exact le_antisymm (csSup_le (hne.image _) (by rintro _ ⟨P, hP, rfl⟩; exact hQ_le P hP)) (max_le
    (hQ 1 (Or.inl rfl) ▸ le_csSup hbdd_sup ⟨twoPointSymmMeasure 1, Set.mem_insert _ _, rfl⟩)
    (hQ 2 (Or.inr rfl) ▸ le_csSup hbdd_sup
      ⟨twoPointSymmMeasure 2, Set.mem_insert_of_mem _ rfl, rfl⟩))

private lemma twoPointSymmCredal_END_bound (c2 : ℝ → ℝ) (hc2_m : Measurable c2)
    (hc2_vals : c2 (-1) = -1 ∧ c2 1 = 1 ∧ c2 (-2) = -2 ∧ c2 2 = 2) :
    IsENDWith (credalPengUpperExpectation twoPointSymmCredal)
      (fun n ω ↦ if n = (1 : ℕ+) ∨ n = 2 then c2 ω else 0) 2 := by
  have hne : twoPointSymmCredal.Nonempty := ⟨twoPointSymmMeasure 1, Set.mem_insert _ _⟩
  have hprob : ∀ P ∈ twoPointSymmCredal, IsProbabilityMeasure P := fun P hP ↦ by
    rcases hP with rfl | rfl <;> infer_instance
  let Eh := credalPengUpperExpectation twoPointSymmCredal
  have hS := isPengSublinearExpectation_boundedMeasurablePengDomain hne hprob
  let X : ℕ+ → ℝ → ℝ := fun n ω ↦ if n = 1 ∨ n = 2 then c2 ω else 0
  have hprod_bound : ∀ (s : Finset ℕ+) (f : ℕ+ → ℝ → ℝ),
      (∀ i ∈ s, IsPengBoundedLip (f i) ∧ (∀ x, 0 ≤ f i x)) →
      Eh (fun ω ↦ ∏ i ∈ s, f i (X i ω)) ≤ (2 : EReal) * ∏ i ∈ s, Eh (fun ω ↦ f i (X i ω)) := by
    intro s f hf; classical
    let g₁ : ℝ → ℝ := if (1 : ℕ+) ∈ s then f 1 else fun _ ↦ 1
    let g₂ : ℝ → ℝ := if (2 : ℕ+) ∈ s then f 2 else fun _ ↦ 1
    let C : ℝ := ∏ i ∈ (s.erase 1).erase 2, f i 0
    have hC0 : 0 ≤ C := Finset.prod_nonneg fun i hi ↦
      (hf i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))).2 0
    have hg₁_nn : ∀ x, 0 ≤ g₁ x := fun x ↦ by
      dsimp only [g₁]; split_ifs with h1 <;> [exact (hf 1 h1).2 x; exact zero_le_one]
    have hg₂_nn : ∀ x, 0 ≤ g₂ x := fun x ↦ by
      dsimp only [g₂]; split_ifs with h2 <;> [exact (hf 2 h2).2 x; exact zero_le_one]
    have ht_ne : ∀ i ∈ (s.erase 1).erase 2, i ≠ 1 ∧ i ≠ 2 := fun i hi ↦ by
      simp only [Finset.mem_erase] at hi; exact ⟨hi.2.1, hi.1⟩
    have hg_bdd : ∀ k ∈ s, ∃ M, ∀ x, |f k x| ≤ M := fun k hk ↦ by
      rcases isPengBoundedLip_iff.mp (hf k hk).1 with ⟨M, _, hMb, _⟩; exact ⟨M, hMb⟩
    have hpw : (fun ω ↦ ∏ i ∈ s, f i (X i ω)) = fun ω ↦ (g₁ (c2 ω) * (g₂ (c2 ω) * C)) := by
      ext ω; rw [finset_prod_pnat_split s fun i ↦ f i (X i ω),
        show (if (1 : ℕ+) ∈ s then f 1 (X 1 ω) else 1) = g₁ (c2 ω) by
          dsimp only [g₁]; split_ifs <;> simp [X],
        show (if (2 : ℕ+) ∈ s then f 2 (X 2 ω) else 1) = g₂ (c2 ω) by
          dsimp only [g₂]; split_ifs <;> simp [X],
        show ∏ i ∈ (s.erase 1).erase 2, f i (X i ω) = C from
          Finset.prod_congr rfl fun i hi ↦ by have h := ht_ne i hi; simp [X, h.1, h.2]]
    have hg₁_m : Measurable g₁ := by
      dsimp only [g₁]; split_ifs with h1; exacts [(hf 1 h1).1.measurable, measurable_const]
    have hg₂_m : Measurable g₂ := by
      dsimp only [g₂]; split_ifs with h2; exacts [(hf 2 h2).1.measurable, measurable_const]
    obtain ⟨M₁, hM₁⟩ : ∃ M, ∀ x, |g₁ x| ≤ M := by
      dsimp only [g₁]; split_ifs with h1; exacts [hg_bdd 1 h1, ⟨1, fun _ ↦ by norm_num⟩]
    obtain ⟨M₂, hM₂⟩ : ∃ M, ∀ x, |g₂ x| ≤ M := by
      dsimp only [g₂]; split_ifs with h2; exacts [hg_bdd 2 h2, ⟨1, fun _ ↦ by norm_num⟩]
    have hev_prod := twoPointSymmCredal_eval c2 hc2_m hc2_vals
      (g := fun x ↦ g₁ x * (g₂ x * C)) (hg₁_m.mul (hg₂_m.mul measurable_const))
      (M := M₁ * (M₂ * |C|)) fun ω ↦ by
        rw [abs_mul, abs_mul]
        exact mul_le_mul (hM₁ _)
          (mul_le_mul (hM₂ _) le_rfl (abs_nonneg C) ((abs_nonneg (g₂ (c2 ω))).trans (hM₂ _)))
          (mul_nonneg (abs_nonneg _) (abs_nonneg C)) ((abs_nonneg (g₁ (c2 ω))).trans (hM₁ _))
    have hEh_g : ∀ k : ℕ+, (k = 1 ∨ k = 2) → ∀ g : ℝ → ℝ, Measurable g →
        (∃ M, ∀ x, |g x| ≤ M) → (g = if k ∈ s then f k else fun _ ↦ 1) →
        (if k ∈ s then Eh (fun ω ↦ f k (X k ω)) else 1) =
          ((max ((1 / 2 : ℝ) * g (-1) + (1 / 2 : ℝ) * g 1)
            ((1 / 2 : ℝ) * g (-2) + (1 / 2 : ℝ) * g 2) : ℝ) : EReal) :=
      fun k hk g hg ⟨Mg, hMg⟩ hgeq ↦ by
        by_cases hks : k ∈ s
        · rw [ite_eq_left hks, show (fun ω ↦ f k (X k ω)) = fun ω ↦ g (c2 ω) by
            ext ω; simp [X, hk, hgeq, hks]]
          exact twoPointSymmCredal_eval c2 hc2_m hc2_vals hg fun ω ↦ hMg _
        · rw [ite_eq_right hks, show g = fun _ ↦ 1 from hgeq.trans (ite_eq_right hks)]; norm_num
    have hEh_t : ∏ i ∈ (s.erase 1).erase 2, Eh (fun ω ↦ f i (X i ω)) = (C : EReal) := by
      dsimp only [C]; rw [← ereal_coe_prod]; refine Finset.prod_congr rfl fun i hi ↦ ?_
      have h := ht_ne i hi
      rw [show (fun ω ↦ f i (X i ω)) = fun _ ↦ f i 0 by ext ω; simp [X, h.1, h.2]]
      exact hS.map_const (f i 0)
    rw [hpw]; dsimp only [Eh]; rw [hev_prod]
    change _ ≤ (2 : EReal) * ∏ i ∈ s, Eh (fun ω ↦ f i (X i ω))
    rw [finset_prod_pnat_split s fun i ↦ Eh (fun ω ↦ f i (X i ω)),
      hEh_g 1 (Or.inl rfl) g₁ hg₁_m ⟨M₁, hM₁⟩ rfl,
      hEh_g 2 (Or.inr rfl) g₂ hg₂_m ⟨M₂, hM₂⟩ rfl, hEh_t,
      show (2 : EReal) = ((2 : ℝ) : EReal) from rfl, ← EReal.coe_mul, ← EReal.coe_mul,
      ← EReal.coe_mul, EReal.coe_le_coe_iff]
    set u₁ := max ((1 / 2 : ℝ) * g₁ (-1) + (1 / 2 : ℝ) * g₁ 1)
      ((1 / 2 : ℝ) * g₁ (-2) + (1 / 2 : ℝ) * g₁ 2)
    set u₂ := max ((1 / 2 : ℝ) * g₂ (-1) + (1 / 2 : ℝ) * g₂ 1)
      ((1 / 2 : ℝ) * g₂ (-2) + (1 / 2 : ℝ) * g₂ 2)
    have hu₁_nn : 0 ≤ u₁ := (add_nonneg (mul_nonneg (by norm_num) (hg₁_nn _))
      (mul_nonneg (by norm_num) (hg₁_nn _))).trans (le_max_left _ _)
    have havg : ∀ a : ℝ, (1 / 2 : ℝ) * g₁ (-a) + 1 / 2 * g₁ a ≤ u₁ →
        (1 / 2 : ℝ) * g₂ (-a) + 1 / 2 * g₂ a ≤ u₂ →
        1 / 2 * (g₁ (-a) * (g₂ (-a) * C)) + 1 / 2 * (g₁ a * (g₂ a * C)) ≤ 2 * (u₁ * (u₂ * C)) :=
      fun a ha1 ha2 ↦ by
      have hp := mul_le_mul ha1 ha2 (add_nonneg (mul_nonneg (by norm_num) (hg₂_nn _))
        (mul_nonneg (by norm_num) (hg₂_nn _))) hu₁_nn
      have hb : 1 / 2 * (g₁ (-a) * g₂ (-a)) + 1 / 2 * (g₁ a * g₂ a) ≤ 2 * (u₁ * u₂) := by
        nlinarith [mul_nonneg (hg₁_nn (-a)) (hg₂_nn a), mul_nonneg (hg₁_nn a) (hg₂_nn (-a))]
      calc 1 / 2 * (g₁ (-a) * (g₂ (-a) * C)) + 1 / 2 * (g₁ a * (g₂ a * C))
          = (1 / 2 * (g₁ (-a) * g₂ (-a)) + 1 / 2 * (g₁ a * g₂ a)) * C := by ring
        _ ≤ 2 * (u₁ * u₂) * C := mul_le_mul_of_nonneg_right hb hC0
        _ = 2 * (u₁ * (u₂ * C)) := by ring
    exact max_le (havg 1 (le_max_left _ _) (le_max_left _ _))
      (havg 2 (le_max_right _ _) (le_max_right _ _))
  exact isENDWith_iff.mpr
    ⟨isUpperENDWith_iff.mpr ⟨by norm_num, fun s f hf ↦ hprod_bound s f fun i hi ↦
      ⟨(hf i hi).1, (hf i hi).2.1⟩⟩,
    isLowerENDWith_iff.mpr ⟨by norm_num, fun s f hf ↦ hprod_bound s f fun i hi ↦
      ⟨(hf i hi).1, (hf i hi).2.1⟩⟩⟩

/-- **`K = 2` sharpness witness for the bounded, unbounded, and weak-law inequalities with strict
Knightian ambiguity**: on `ℝ` with the symmetric two-law credal family
`{twoPointSymmMeasure 1, twoPointSymmMeasure 2}`, the process `X 1 = X 2 = clamp 2` and `X k = 0`
(`k ≥ 3`) satisfies `IsENDWith Eh X 2` while failing `IsUpperENDWith Eh X 1` (confirming non-trivial
`K > 1` alongside `exists_isENDWith_two_not_isUpperENDWith_one`), exhibits strict second-moment
Knightian ambiguity `1 < 4` at `X 1` and `X 2`, and satisfies all hypotheses of the bounded,
unbounded, and weak-law theorems. -/
theorem exists_thm2_1_2_3_sharp_K2_witness :
    (∃ (𝓗 : Set (Bool → ℝ)) (Eh : (Bool → ℝ) → EReal) (X : ℕ+ → Bool → ℝ),
      IsPengSublinearExpectation 𝓗 Eh ∧ (∀ n, X n ∈ 𝓗) ∧
        IsENDWith Eh X 2 ∧ ¬ IsUpperENDWith Eh X 1) ∧
    ∃ (𝓗 : Set (ℝ → ℝ)) (Eh : (ℝ → ℝ) → EReal) (X : ℕ+ → ℝ → ℝ),
      IsPengSublinearExpectation 𝓗 Eh ∧ (∀ n, X n ∈ 𝓗) ∧
        IsENDWith Eh X 2 ∧ ¬ IsUpperENDWith Eh X 1 ∧
        (∀ n, Eh (X n) = 0 ∧ pengLowerExpectation Eh (X n) = 0) ∧
        (∀ n ω, |X n ω| ≤ 2) ∧
        (pengLowerExpectation Eh (fun ω ↦ X 1 ω ^ 2) = 1 ∧ Eh (fun ω ↦ X 1 ω ^ 2) = 4) ∧
        Filter.Tendsto (fun c : ℝ ↦ ⨆ i : ℕ+, Eh (fun ω ↦ max (|X i ω| - c) 0))
          Filter.atTop (nhds 0) := by
  refine ⟨exists_isENDWith_two_not_isUpperENDWith_one, ?_⟩
  have hne : twoPointSymmCredal.Nonempty := ⟨twoPointSymmMeasure 1, Set.mem_insert _ _⟩
  have hprob : ∀ P ∈ twoPointSymmCredal, IsProbabilityMeasure P := fun P hP ↦ by
    rcases hP with rfl | rfl <;> infer_instance
  let 𝓗 := boundedMeasurablePengDomain ℝ
  let Eh := credalPengUpperExpectation twoPointSymmCredal
  have hS := isPengSublinearExpectation_boundedMeasurablePengDomain hne hprob
  let c2 : ℝ → ℝ := fun x ↦ max (-2) (min x 2)
  have hc2_lip : IsPengBoundedLip c2 := isPengBoundedLip_clamp 2
  have hc2_bdd : ∀ x, |c2 x| ≤ 2 := fun x ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  have hc2_vals : c2 (-1) = -1 ∧ c2 1 = 1 ∧ c2 (-2) = -2 ∧ c2 2 = 2 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [c2] <;> norm_num
  let X : ℕ+ → ℝ → ℝ := fun n ω ↦ if n = 1 ∨ n = 2 then c2 ω else 0
  have hX_bdd : ∀ n ω, |X n ω| ≤ 2 := fun n ω ↦ by
    dsimp only [X]; split_ifs with hn; exacts [hc2_bdd ω, by norm_num]
  have hX_mem : ∀ n, X n ∈ 𝓗 := fun n ↦
    mem_boundedMeasurablePengDomain_iff.mpr
      ⟨by dsimp only [X]; split_ifs; exacts [hc2_lip.measurable, measurable_const], 2, hX_bdd n⟩
  have hEND : IsENDWith Eh X 2 := twoPointSymmCredal_END_bound c2 hc2_lip.measurable hc2_vals
  have hnot_U1 : ¬ IsUpperENDWith Eh X 1 := fun hU1 ↦ by
    let g : ℝ → ℝ := fun x ↦ max 0 (min 1 x)
    have h12 : (1 : ℕ+) ≠ 2 := by decide
    have hg_vals : g (-1) = 0 ∧ g 1 = 1 ∧ g (-2) = 0 ∧ g 2 = 1 := by simp [g]
    have hg_bdd : ∀ x, |g x| ≤ 1 := fun x ↦ by
      rw [abs_of_nonneg (le_max_left 0 _)]; exact max_le zero_le_one (min_le_left _ _)
    have hg_lip : IsPengBoundedLip g ∧ (∀ x, 0 ≤ g x) ∧ Monotone g := by
      refine ⟨isPengBoundedLip_iff.mpr ⟨1, zero_lt_one, hg_bdd, fun x y ↦ ?_⟩,
        fun _ ↦ le_max_left _ _, fun _ _ hxy ↦ max_le_max le_rfl (min_le_min le_rfl hxy)⟩
      rw [Real.norm_eq_abs, one_mul]
      have h1 : |min 1 x - min 1 y| ≤ |x - y| := by
        rw [min_def, min_def]; split_ifs <;> rw [abs_le] <;> constructor <;>
          linarith [le_abs_self (x - y), neg_le_abs (x - y)]
      have h2 : |max 0 (min 1 x) - max 0 (min 1 y)| ≤ |min 1 x - min 1 y| := by
        rw [max_def, max_def]; split_ifs <;> rw [abs_le] <;> constructor <;>
          linarith [le_abs_self (min 1 x - min 1 y), neg_le_abs (min 1 x - min 1 y)]
      exact h2.trans h1
    have hcontra := (isUpperENDWith_iff.mp hU1).2 ({1, 2} : Finset ℕ+) (fun _ ↦ g)
      fun _ _ ↦ hg_lip
    have hlhs : Eh (fun ω ↦ ∏ i ∈ ({1, 2} : Finset ℕ+), g (X i ω)) = ((1 / 2 : ℝ) : EReal) := by
      rw [show (fun ω ↦ ∏ i ∈ ({1, 2} : Finset ℕ+), g (X i ω)) =
        fun ω ↦ (fun x ↦ g x ^ 2) (c2 ω) by ext ω; rw [Finset.prod_pair h12]; simp [X, sq]]
      refine (twoPointSymmCredal_eval c2 hc2_lip.measurable hc2_vals
        (hg_lip.1.measurable.pow_const 2) (M := 1) fun x ↦ by
          rw [abs_of_nonneg (sq_nonneg _)]
          have hx := hg_bdd (c2 x); rw [abs_of_nonneg (hg_lip.2.1 (c2 x))] at hx
          exact (pow_le_pow_left₀ (hg_lip.2.1 (c2 x)) hx 2).trans_eq (by norm_num)).trans ?_
      rw [hg_vals.1, hg_vals.2.1, hg_vals.2.2.1, hg_vals.2.2.2]; norm_num
    have hE12 : ∀ k ∈ ({1, 2} : Finset ℕ+), Eh (fun ω ↦ g (X k ω)) = ((1 / 2 : ℝ) : EReal) :=
      fun k hk ↦ by
      have hkn : k = 1 ∨ k = 2 := by simpa using hk
      rw [show (fun ω ↦ g (X k ω)) = fun ω ↦ g (c2 ω) by ext ω; simp [X, hkn]]
      refine (twoPointSymmCredal_eval c2 hc2_lip.measurable hc2_vals hg_lip.1.measurable
        fun _ ↦ hg_bdd _).trans ?_
      rw [hg_vals.1, hg_vals.2.1, hg_vals.2.2.1, hg_vals.2.2.2]; norm_num
    rw [hlhs, Finset.prod_pair h12, hE12 1 (by simp), hE12 2 (by simp),
      ← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff] at hcontra; norm_num at hcontra
  have hmean : ∀ n, Eh (X n) = 0 ∧ pengLowerExpectation Eh (X n) = 0 := fun n ↦ by
    dsimp only [X]; split_ifs with hn
    · refine ⟨(twoPointSymmCredal_eval c2 hc2_lip.measurable hc2_vals measurable_id
        hc2_bdd).trans (by norm_num), ?_⟩
      rw [pengLowerExpectation_apply,
        show -(fun ω ↦ c2 ω) = fun ω ↦ (fun x ↦ -x) (c2 ω) from rfl]
      have hev : credalPengUpperExpectation twoPointSymmCredal (fun ω ↦ (fun x ↦ -x) (c2 ω)) =
          0 := (twoPointSymmCredal_eval c2 hc2_lip.measurable hc2_vals (g := fun x ↦ -x)
        measurable_neg fun x ↦ by simpa [abs_neg] using hc2_bdd x).trans (by norm_num)
      change -(credalPengUpperExpectation twoPointSymmCredal (fun ω ↦ (fun x ↦ -x) (c2 ω))) = 0
      rw [hev, neg_zero]
    · exact ⟨hS.map_zero, hS.pengLowerExpectation_zero⟩
  have hvar : pengLowerExpectation Eh (fun ω ↦ X 1 ω ^ 2) = 1 ∧ Eh (fun ω ↦ X 1 ω ^ 2) = 4 := by
    rw [show (fun ω ↦ X 1 ω ^ 2) = fun ω ↦ (fun x : ℝ ↦ x ^ 2) (c2 ω) by ext ω; simp [X]]
    have hg_meas : Measurable (fun x : ℝ ↦ x ^ 2) := measurable_id.pow_const 2
    have hg_bdd : ∀ x, |(c2 x) ^ 2| ≤ 4 := fun x ↦ by
      rw [abs_of_nonneg (sq_nonneg _)]; have h := abs_le.mp (hc2_bdd x); nlinarith
    refine ⟨?_, (twoPointSymmCredal_eval c2 hc2_lip.measurable hc2_vals hg_meas hg_bdd).trans
      (by norm_num; rfl)⟩
    rw [pengLowerExpectation_apply,
      show -(fun ω ↦ (c2 ω) ^ 2) = fun ω ↦ (fun x ↦ -(x ^ 2)) (c2 ω) from rfl]
    have hev : credalPengUpperExpectation twoPointSymmCredal
        (fun ω ↦ (fun x ↦ -(x ^ 2)) (c2 ω)) = (-1 : EReal) :=
      (twoPointSymmCredal_eval c2 hc2_lip.measurable hc2_vals (g := fun x ↦ -(x ^ 2))
        hg_meas.neg fun x ↦ by simpa [abs_neg] using hg_bdd x).trans (by norm_num)
    change -(credalPengUpperExpectation twoPointSymmCredal (fun ω ↦ (fun x ↦ -(x ^ 2)) (c2 ω))) = 1
    rw [hev]; norm_num
  have hui : Filter.Tendsto (fun c : ℝ ↦ ⨆ i : ℕ+, Eh (fun ω ↦ max (|X i ω| - c) 0))
      Filter.atTop (nhds 0) := by
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨2, fun c hc ↦ ?_⟩)
    have h0 : ∀ i : ℕ+, Eh (fun ω ↦ max (|X i ω| - c) 0) = 0 := fun i ↦ by
      have heq : (fun ω ↦ max (|X i ω| - c) 0) = (0 : ℝ → ℝ) := by
        ext ω; rw [Pi.zero_apply, max_eq_right (sub_nonpos.mpr ((hX_bdd i ω).trans hc))]
      change credalPengUpperExpectation twoPointSymmCredal _ = 0; rw [heq, hS.map_zero]
    simp [h0]
  exact ⟨𝓗, Eh, X, hS, hX_mem, hEND, hnot_U1, hmean, hX_bdd, hvar, hui⟩

end NonVacuityWitnesses

end Papers.arxiv_2312_08781
