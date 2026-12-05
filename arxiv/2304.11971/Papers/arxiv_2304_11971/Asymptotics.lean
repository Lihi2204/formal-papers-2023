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

public import Papers.arxiv_2304_11971.Basic

/-!
# Boundary Limits and Extreme-$\beta$ Percolation Asymptotics

Formalization of the boundary limits ($\beta \to 0$ and $\beta \to 1$), the small-$\beta$
expansion `\eqref{eq:small_beta_original}`, and the large-$\beta$ expansion `\eqref{eq:small_gamma}`
under property `(*)` from `swtichover_2023_april.tex`
(Sections 2.2 and 3.1).

## Main declarations

- **Boundary limits and continuity**: `continuous_expectedInfected`,
  `expectedInfected_zero`, `expectedInfected_one`,
  `expectedInfected_tendsto_card`, `expectedInfected_tendsto_card_univ`.
- **Small-$\beta$ asymptotics**: `abs_expectedInfected_sub_smallBeta_le`,
  `abs_expectedInfected_sub_smallBeta_le_interedgesCount`,
  `expectedInfected_sub_smallBeta_isBigO`,
  `expectedInfected_sub_smallBeta_isBigO_interedgesCount`.
- **Large-$\beta$ asymptotics under property `(*)`**: `minDegVerts`,
  `minDegVerts_def`, `mem_minDegVerts`,
  `one_le_and_three_le_of_connected_hasPropertyStar`,
  `connected_or_existsUnique_star_closed_of_card_false_le`,
  `not_connected_of_star_closed`, `compl_reachable_of_star_closed`,
  `infectedSet_eq_compl_union_of_star_closed`,
  `infectedSet_singleton_eq_singleton_of_star_closed`,
  `abs_expectedInfected_sub_largeBeta_le`,
  `expectedInfected_sub_largeBeta_isBigO`,
  `abs_expectedInfected_sub_largeBeta_singleton_le`.

## Source correspondence

- `swtichover_2023_april.tex`:
  - Section 2.2 boundary remarks: `expectedInfected_tendsto_card`,
    `expectedInfected_tendsto_card_univ`.
  - Section 2.2 `\eqref{eq:small_beta_original}`:
    `abs_expectedInfected_sub_smallBeta_le`,
    `abs_expectedInfected_sub_smallBeta_le_interedgesCount`,
    `expectedInfected_sub_smallBeta_isBigO`,
    `expectedInfected_sub_smallBeta_isBigO_interedgesCount`.
  - Section 2.2 property `(*)` and `\eqref{eq:small_gamma}` (and Section 3.1 proofs):
    `minDegVerts`,
    `one_le_and_three_le_of_connected_hasPropertyStar`,
    `connected_or_existsUnique_star_closed_of_card_false_le`,
    `abs_expectedInfected_sub_largeBeta_le`,
    `expectedInfected_sub_largeBeta_isBigO`,
    `abs_expectedInfected_sub_largeBeta_singleton_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_11971

open SimpleGraph MeasureTheory ProbabilityTheory Filter
open scoped Topology

section FiniteBondHelpers

private lemma infectedSet_bot_eq {V : Type*} (S : Set V) :
    infectedSet (⊥ : SimpleGraph V) S = S := by
  ext v
  simp [mem_infectedSet, reachable_bot]

private lemma ncard_compl_singleton {V : Type*} [Fintype V] (v : V) :
    ({v}ᶜ : Set V).ncard = Fintype.card V - 1 := by
  classical
  rw [← Finset.coe_singleton, ← Finset.coe_compl, Set.ncard_coe_finset, Finset.card_compl,
    Finset.card_singleton]

private lemma expectedInfected_eq_sum {V : Type*} [Finite V] (G : SimpleGraph V)
    (β : unitInterval) (S : Finset V) :
    expectedInfected G β S =
      ∑' ω : G.edgeSet → Bool,
        (G.bondMeasure β).real {ω} *
          ((infectedSet (G.bondOpenGraph ω) (S : Set V)).ncard : ℝ) := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  rw [expectedInfected_def G, G.bondMeasure_def, bernoulliHomMeasure_def,
    integral_bernoulliProdMeasure_fintype]
  refine tsum_congr fun ω ↦ ?_
  rw [← bernoulliProdMeasure_real_singleton]

private lemma card_filter_true_add_false {α : Type*} [Fintype α] (ω : α → Bool) :
    (Finset.univ.filter fun a : α ↦ ω a = true).card +
      (Finset.univ.filter fun a : α ↦ ω a = false).card = Fintype.card α := by
  classical
  rw [← Finset.card_union_of_disjoint, ← Finset.card_univ]
  · congr 1; ext a; cases ω a <;> simp
  · rw [Finset.disjoint_left]; intro a h1 h2; simp_all

private lemma bondMeasure_real_singleton_eq_pow {V : Type*} (G : SimpleGraph V)
    [Fintype G.edgeSet] (β : unitInterval) (ω : G.edgeSet → Bool) :
    (G.bondMeasure β).real {ω} =
      (β : ℝ) ^ (Finset.univ.filter fun e : G.edgeSet ↦ ω e = true).card *
        (1 - (β : ℝ)) ^ (Finset.univ.filter fun e : G.edgeSet ↦ ω e = false).card := by
  classical
  rw [G.bondMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_real_singleton]
  have hdisj : Disjoint (Finset.univ.filter fun e : G.edgeSet ↦ ω e = true)
      (Finset.univ.filter fun e : G.edgeSet ↦ ω e = false) := by
    rw [Finset.disjoint_left]; intro e h1 h2; simp_all
  have hunion : (Finset.univ.filter fun e : G.edgeSet ↦ ω e = true) ∪
      (Finset.univ.filter fun e : G.edgeSet ↦ ω e = false) = Finset.univ := by
    ext e; cases ω e <;> simp
  have htrue : ∏ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ ω e = true),
      (if ω e then (β : ℝ) else 1 - (β : ℝ)) =
      (β : ℝ) ^ (Finset.univ.filter fun e : G.edgeSet ↦ ω e = true).card := by
    calc
      ∏ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ ω e = true),
          (if ω e then (β : ℝ) else 1 - (β : ℝ))
          = ∏ _e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ ω e = true), (β : ℝ) := by
        refine Finset.prod_congr rfl fun e he ↦ ?_
        simp [(Finset.mem_filter.mp he).2]
      _ = (β : ℝ) ^ (Finset.univ.filter fun e : G.edgeSet ↦ ω e = true).card :=
        Finset.prod_const _
  have hfalse : ∏ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ ω e = false),
      (if ω e then (β : ℝ) else 1 - (β : ℝ)) =
      (1 - (β : ℝ)) ^ (Finset.univ.filter fun e : G.edgeSet ↦ ω e = false).card := by
    calc
      ∏ e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ ω e = false),
          (if ω e then (β : ℝ) else 1 - (β : ℝ))
          = ∏ _e ∈ Finset.univ.filter (fun e : G.edgeSet ↦ ω e = false), (1 - (β : ℝ)) := by
        refine Finset.prod_congr rfl fun e he ↦ ?_
        simp [(Finset.mem_filter.mp he).2]
      _ = (1 - (β : ℝ)) ^ (Finset.univ.filter fun e : G.edgeSet ↦ ω e = false).card :=
        Finset.prod_const _
  nth_rw 1 [← hunion]
  rw [Finset.prod_union hdisj, htrue, hfalse]

private lemma bondMeasure_real_forall_mem_eq_pow {V : Type*} (G : SimpleGraph V)
    (β : unitInterval) (P : Finset G.edgeSet) (b : Bool) :
    (G.bondMeasure β).real {ω | ∀ e ∈ P, ω e = b} =
      (if b then (β : ℝ) else 1 - (β : ℝ)) ^ P.card := by
  have hindep := iIndepFun_eval_bernoulliProdMeasure (fun _ : G.edgeSet ↦ β)
  have hset : {ω : G.edgeSet → Bool | ∀ e ∈ P, ω e = b} =
      ⋂ e ∈ P, (fun ω : G.edgeSet → Bool ↦ ω e) ⁻¹' ({b} : Set Bool) := by ext ω; simp
  have hm : ∀ e ∈ P, MeasurableSet ({b} : Set Bool) := fun _ _ ↦ measurableSet_singleton b
  have hinter := hindep.measure_inter_preimage_eq_mul P (sets := fun _ ↦ {b}) hm
  rw [G.bondMeasure_def, bernoulliHomMeasure_def, hset, measureReal_def, hinter,
    ENNReal.toReal_prod]
  calc
    ∏ e ∈ P, ((bernoulliProdMeasure (fun _ : G.edgeSet ↦ β))
        ((fun ω ↦ ω e) ⁻¹' {b})).toReal
        = ∏ _e ∈ P, (if b then (β : ℝ) else 1 - (β : ℝ)) := by
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      cases b with
      | false =>
        rw [← measureReal_def]
        exact bernoulliProdMeasure_real_eval_false (fun _ : G.edgeSet ↦ β) e
      | true =>
        rw [← measureReal_def]
        exact bernoulliProdMeasure_real_eval_true (fun _ : G.edgeSet ↦ β) e
    _ = (if b then (β : ℝ) else 1 - (β : ℝ)) ^ P.card := Finset.prod_const _

private lemma bondMeasure_real_card_filter_ge_le {V : Type*} (G : SimpleGraph V)
    [Fintype G.edgeSet] (β : unitInterval) (b : Bool) (k : ℕ) :
    (G.bondMeasure β).real
        {ω | k ≤ (Finset.univ.filter fun e : G.edgeSet ↦ ω e = b).card} ≤
      ((Fintype.card G.edgeSet).choose k : ℝ) *
        (if b then (β : ℝ) else 1 - (β : ℝ)) ^ k := by
  have hsub : {ω : G.edgeSet → Bool |
      k ≤ (Finset.univ.filter fun e : G.edgeSet ↦ ω e = b).card} ⊆
      ⋃ P ∈ (Finset.univ : Finset G.edgeSet).powersetCard k, {ω | ∀ e ∈ P, ω e = b} := by
    intro ω hω
    obtain ⟨P, hPsub, hPcard⟩ := Finset.exists_subset_card_eq hω
    refine Set.mem_iUnion₂.mpr ⟨P, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ P, hPcard⟩,
      fun e he ↦ (Finset.mem_filter.mp (hPsub he)).2⟩
  have hbi : G.bondMeasure β
      (⋃ P ∈ (Finset.univ : Finset G.edgeSet).powersetCard k, {ω | ∀ e ∈ P, ω e = b}) ≤
      ∑ P ∈ (Finset.univ : Finset G.edgeSet).powersetCard k,
        G.bondMeasure β {ω | ∀ e ∈ P, ω e = b} := measure_biUnion_finset_le _ _
  have hreal : (G.bondMeasure β).real
      (⋃ P ∈ (Finset.univ : Finset G.edgeSet).powersetCard k, {ω | ∀ e ∈ P, ω e = b}) ≤
      ∑ P ∈ (Finset.univ : Finset G.edgeSet).powersetCard k,
        (G.bondMeasure β).real {ω | ∀ e ∈ P, ω e = b} := by
    rw [measureReal_def]
    refine ENNReal.toReal_le_of_le_ofReal (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
      (hbi.trans_eq ?_)
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ measureReal_nonneg]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans (hreal.trans_eq ?_)
  simp_rw [bondMeasure_real_forall_mem_eq_pow G β _ b]
  rw [Finset.sum_congr rfl fun P hP ↦ by rw [(Finset.mem_powersetCard.mp hP).2],
    Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul]

private lemma one_sub_one_sub_pow_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ k : ℕ, 1 - (1 - x) ^ k ≤ (k : ℝ) * x
  | 0 => by simp
  | k + 1 => by
    have ih := one_sub_one_sub_pow_le hx0 hx1 k
    have hpow : (1 - x) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hmul : x * (1 - x) ^ k ≤ x := by nlinarith
    calc
      1 - (1 - x) ^ (k + 1) = (1 - (1 - x) ^ k) + x * (1 - x) ^ k := by ring
      _ ≤ (k : ℝ) * x + x := add_le_add ih hmul
      _ = ((k + 1 : ℕ) : ℝ) * x := by push_cast; ring

private lemma abs_pow_mul_one_sub_pow_le {c x : ℝ} (hc : 0 ≤ c) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (k m : ℕ) :
    |c * x ^ k - c * x ^ k * (1 - x) ^ m| ≤ c * (m : ℝ) * x ^ (k + 1) := by
  have hnonneg : 0 ≤ 1 - (1 - x) ^ m := sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith))
  have hrew : c * x ^ k - c * x ^ k * (1 - x) ^ m = c * x ^ k * (1 - (1 - x) ^ m) := by ring
  rw [hrew, abs_of_nonneg (mul_nonneg (mul_nonneg hc (pow_nonneg hx0 _)) hnonneg)]
  calc
    c * x ^ k * (1 - (1 - x) ^ m) ≤ c * x ^ k * ((m : ℝ) * x) :=
      mul_le_mul_of_nonneg_left (one_sub_one_sub_pow_le hx0 hx1 m)
        (mul_nonneg hc (pow_nonneg hx0 _))
    _ = c * (m : ℝ) * x ^ (k + 1) := by ring

private lemma expectedInfected_sub_const_eq_sum {V : Type*} [Finite V] (G : SimpleGraph V)
    (β : unitInterval) (S : Finset V) (c : ℝ) :
    expectedInfected G β S - c =
      ∑' ω : G.edgeSet → Bool, (G.bondMeasure β).real {ω} *
        (((infectedSet (G.bondOpenGraph ω) (S : Set V)).ncard : ℝ) - c) := by
  classical
  let _ : Fintype (G.edgeSet → Bool) := Fintype.ofFinite (G.edgeSet → Bool)
  have hsum1 : ∑ ω : G.edgeSet → Bool, (G.bondMeasure β).real {ω} = 1 := by
    have hU : (Set.univ : Set (G.edgeSet → Bool)) =
        ⋃ ω ∈ (Finset.univ : Finset (G.edgeSet → Bool)), ({ω} : Set (G.edgeSet → Bool)) := by
      ext ω; simp
    have htop : (MeasurableSpace.pi : MeasurableSpace (G.edgeSet → Bool)) = ⊤ :=
      measurableSpace_pi_bool_eq_top
    have h1 := measureReal_biUnion_finset (μ := G.bondMeasure β)
      (s := (Finset.univ : Finset (G.edgeSet → Bool))) (f := fun ω ↦ ({ω} : Set (G.edgeSet → Bool)))
      (fun ω₁ _ ω₂ _ hne ↦ Set.disjoint_singleton.mpr hne) (fun _ _ ↦ htop ▸ trivial)
    rw [← hU] at h1
    simpa [measureReal_def] using h1.symm
  rw [expectedInfected_eq_sum G β S, tsum_fintype, tsum_fintype]
  calc
    (∑ ω : G.edgeSet → Bool, (G.bondMeasure β).real {ω} *
        ((infectedSet (G.bondOpenGraph ω) (S : Set V)).ncard : ℝ)) - c
        = (∑ ω : G.edgeSet → Bool, (G.bondMeasure β).real {ω} *
            ((infectedSet (G.bondOpenGraph ω) (S : Set V)).ncard : ℝ)) -
          ∑ ω : G.edgeSet → Bool, (G.bondMeasure β).real {ω} * c := by
      rw [← Finset.sum_mul, hsum1, one_mul]
    _ = ∑ ω : G.edgeSet → Bool, (G.bondMeasure β).real {ω} *
          (((infectedSet (G.bondOpenGraph ω) (S : Set V)).ncard : ℝ) - c) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ω _ ↦ by ring

private lemma abs_sum_filter_bondMeasure_mul_le {V : Type*} [Finite V] (G : SimpleGraph V)
    (β : unitInterval) (P : Finset (G.edgeSet → Bool))
    {f : (G.edgeSet → Bool) → ℝ} {M B : ℝ} (hM : ∀ ω, |f ω| ≤ M)
    (hB : (G.bondMeasure β).real (P : Set (G.edgeSet → Bool)) ≤ B) :
    |∑ ω ∈ P, (G.bondMeasure β).real {ω} * f ω| ≤ M * B := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM (fun _ ↦ false))
  have hU : (P : Set (G.edgeSet → Bool)) = ⋃ ω ∈ P, ({ω} : Set (G.edgeSet → Bool)) := by
    ext ω; simp
  have htop : (MeasurableSpace.pi : MeasurableSpace (G.edgeSet → Bool)) = ⊤ :=
    measurableSpace_pi_bool_eq_top
  have hmeas : ∀ ω : G.edgeSet → Bool, MeasurableSet ({ω} : Set (G.edgeSet → Bool)) :=
    fun _ ↦ htop ▸ trivial
  have hP : ∑ ω ∈ P, (G.bondMeasure β).real {ω} = (G.bondMeasure β).real (P : Set _) := by
    rw [hU, measureReal_biUnion_finset (fun ω₁ _ ω₂ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun ω _ ↦ hmeas ω)]
  calc
    |∑ ω ∈ P, (G.bondMeasure β).real {ω} * f ω|
        ≤ ∑ ω ∈ P, |(G.bondMeasure β).real {ω} * f ω| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ω ∈ P, (G.bondMeasure β).real {ω} * M := by
      refine Finset.sum_le_sum fun ω _ ↦ ?_
      rw [abs_mul, abs_of_nonneg measureReal_nonneg]
      exact mul_le_mul_of_nonneg_left (hM ω) measureReal_nonneg
    _ = (G.bondMeasure β).real (P : Set _) * M := by rw [← Finset.sum_mul, hP]
    _ ≤ B * M := mul_le_mul_of_nonneg_right hB hM0
    _ = M * B := mul_comm _ _

end FiniteBondHelpers

/-! ### Boundary limits and continuity -/

section BoundaryLimits

variable {V : Type*} (G : SimpleGraph V)

/-- For a finite graph $G$ and fixed seed set $S$, the expected infected count
$\beta \mapsto \mathbb{E}_\beta(|G^\beta(S)|)$ is continuous on $[0, 1]$. -/
theorem continuous_expectedInfected [Finite V] (S : Finset V) :
    Continuous (fun β : unitInterval ↦ expectedInfected G β S) := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let _ : Fintype (G.edgeSet → Bool) := Fintype.ofFinite (G.edgeSet → Bool)
  have hfun : (fun β : unitInterval ↦ expectedInfected G β S) =
      fun β : unitInterval ↦ ∑ ω : G.edgeSet → Bool,
        ((β : ℝ) ^ (Finset.univ.filter fun e : G.edgeSet ↦ ω e = true).card *
          (1 - (β : ℝ)) ^ (Finset.univ.filter fun e : G.edgeSet ↦ ω e = false).card) *
          ((infectedSet (G.bondOpenGraph ω) (S : Set V)).ncard : ℝ) := by
    ext β
    rw [expectedInfected_eq_sum G β S, tsum_fintype]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [bondMeasure_real_singleton_eq_pow G β ω]
  rw [hfun]
  fun_prop

/-- At $\beta = 0$, the expected infected count equals $|S|$. -/
@[simp]
theorem expectedInfected_zero [Finite V] (S : Finset V) : expectedInfected G 0 S = S.card := by
  have htop : (MeasurableSpace.pi : MeasurableSpace (G.edgeSet → Bool)) = ⊤ :=
    measurableSpace_pi_bool_eq_top
  have hmsc : MeasurableSingletonClass (G.edgeSet → Bool) := ⟨fun _ ↦ htop ▸ trivial⟩
  rw [expectedInfected_def G, G.bondMeasure_def, bernoulliHomMeasure_zero,
    integral_dirac _ (fun _ ↦ false), G.bondOpenGraph_false, infectedSet_bot_eq,
    Set.ncard_coe_finset]

/-- At $\beta = 1$, for connected $G$ and nonempty $S$, the expected infected count equals
$|V|$. -/
theorem expectedInfected_one [Fintype V] (hconn : G.Connected) {S : Finset V} (hS : S.Nonempty) :
    expectedInfected G 1 S = Fintype.card V := by
  have htop : (MeasurableSpace.pi : MeasurableSpace (G.edgeSet → Bool)) = ⊤ :=
    measurableSpace_pi_bool_eq_top
  have hmsc : MeasurableSingletonClass (G.edgeSet → Bool) := ⟨fun _ ↦ htop ▸ trivial⟩
  rw [expectedInfected_def G, G.bondMeasure_def, bernoulliHomMeasure_one,
    integral_dirac _ (fun _ ↦ true), G.bondOpenGraph_true,
    infectedSet_eq_univ_of_connected hconn (Finset.coe_nonempty.mpr hS),
    Set.ncard_univ, Nat.card_eq_fintype_card]

/-- As $\beta \to 0$, $\mathbb{E}_\beta(|G^\beta(S)|) \to |S|$. -/
theorem expectedInfected_tendsto_card [Finite V] (S : Finset V) :
    Tendsto (fun β : unitInterval ↦ expectedInfected G β S) (𝓝 0) (𝓝 (S.card : ℝ)) := by
  simpa only [expectedInfected_zero G S] using (continuous_expectedInfected G S).tendsto 0

/-- For connected $G$ and nonempty $S$, as $\beta \to 1$,
$\mathbb{E}_\beta(|G^\beta(S)|) \to |V|$. -/
theorem expectedInfected_tendsto_card_univ [Fintype V] (hconn : G.Connected) {S : Finset V}
    (hS : S.Nonempty) :
    Tendsto (fun β : unitInterval ↦ expectedInfected G β S) (𝓝 1) (𝓝 (Fintype.card V : ℝ)) := by
  simpa only [expectedInfected_one G hconn hS] using (continuous_expectedInfected G S).tendsto 1

end BoundaryLimits

/-! ### Small-$\beta$ asymptotics -/

section SmallBeta

private noncomputable def singleEdgeCfg {V : Type*} (G : SimpleGraph V) (e : G.edgeSet) :
    G.edgeSet → Bool := by
  classical
  exact fun e' ↦ decide (e' = e)

private lemma singleEdgeCfg_apply {V : Type*} (G : SimpleGraph V) (e e' : G.edgeSet) :
    singleEdgeCfg G e e' = true ↔ e' = e := by
  classical
  simp [singleEdgeCfg]

private lemma singleEdgeCfg_injective {V : Type*} (G : SimpleGraph V) :
    Function.Injective (singleEdgeCfg G) := by
  intro e₁ e₂ h
  have h1 := congr_fun h e₁
  have ht : singleEdgeCfg G e₁ e₁ = true := (singleEdgeCfg_apply G e₁ e₁).mpr rfl
  exact (singleEdgeCfg_apply G e₂ e₁).mp (h1 ▸ ht)

private lemma bondOpenGraph_singleEdgeCfg_adj {V : Type*} (G : SimpleGraph V)
    (e : G.edgeSet) (a b : V) :
    (G.bondOpenGraph (singleEdgeCfg G e)).Adj a b ↔ G.Adj a b ∧ s(a, b) = (e : Sym2 V) := by
  rw [G.bondOpenGraph_adj]
  exact ⟨fun ⟨h, hω⟩ ↦ ⟨h, congrArg Subtype.val ((singleEdgeCfg_apply G e _).mp hω)⟩,
    fun ⟨h, heq⟩ ↦ ⟨h, (singleEdgeCfg_apply G e _).mpr (Subtype.ext heq)⟩⟩

private lemma walk_singleEdgeCfg_not_boundary {V : Type*} (G : SimpleGraph V) (S : Set V)
    {e : G.edgeSet} (he : (e : Sym2 V) ∉ G.edgeBoundarySet S) :
    ∀ {x y : V}, (G.bondOpenGraph (singleEdgeCfg G e)).Walk x y → x ∈ S → y ∈ S
  | _, _, .nil, hx => hx
  | a, _, @Walk.cons _ _ _ b _ hadj q, ha => by
    rw [bondOpenGraph_singleEdgeCfg_adj] at hadj
    have hb : b ∈ S := by
      by_contra hnb
      exact he (hadj.2 ▸ (G.mem_edgeBoundarySet_mk S a b).mpr ⟨hadj.1, Or.inl ⟨ha, hnb⟩⟩)
    exact walk_singleEdgeCfg_not_boundary G S he q hb

private lemma walk_singleEdgeCfg_insert {V : Type*} (G : SimpleGraph V) (S : Set V)
    {u v : V} {e : G.edgeSet} (he : (e : Sym2 V) = s(u, v)) (hu : u ∈ S) {x y : V}
    (p : (G.bondOpenGraph (singleEdgeCfg G e)).Walk x y) (hx : x ∈ insert v S) :
    y ∈ insert v S := by
  induction p with
  | nil => exact hx
  | @cons a b _ hadj _ ih =>
    rw [bondOpenGraph_singleEdgeCfg_adj] at hadj
    have hb : b ∈ insert v S := by
      rcases Sym2.eq_iff.mp (hadj.2.trans he) with ⟨_, hbv⟩ | ⟨_, hbu⟩
      · rw [hbv]; exact Set.mem_insert v S
      · rw [hbu]; exact Set.mem_insert_of_mem v hu
    exact ih hb

private lemma ncard_infectedSet_singleEdgeCfg_of_notMem {V : Type*} (G : SimpleGraph V)
    (S : Finset V) {e : G.edgeSet} (he : (e : Sym2 V) ∉ G.edgeBoundarySet (S : Set V)) :
    (infectedSet (G.bondOpenGraph (singleEdgeCfg G e)) (S : Set V)).ncard = S.card := by
  have hset : infectedSet (G.bondOpenGraph (singleEdgeCfg G e)) (S : Set V) = (S : Set V) :=
    Set.Subset.antisymm (fun _ ⟨_, hx, ⟨p⟩⟩ ↦ walk_singleEdgeCfg_not_boundary G _ he p hx)
      (subset_infectedSet _ _)
  rw [hset, Set.ncard_coe_finset]

private lemma ncard_infectedSet_singleEdgeCfg_of_mem {V : Type*} (G : SimpleGraph V)
    (S : Finset V) {e : G.edgeSet} (he : (e : Sym2 V) ∈ G.edgeBoundarySet (S : Set V)) :
    (infectedSet (G.bondOpenGraph (singleEdgeCfg G e)) (S : Set V)).ncard = S.card + 1 := by
  obtain ⟨e₀, he₀⟩ := e
  revert he₀ he
  refine Sym2.ind (fun u v he₀ he ↦ ?_) e₀
  rw [G.mem_edgeBoundarySet_mk] at he
  have haux : ∀ {a b : V}, G.Adj a b → s(a, b) = s(u, v) → a ∈ S → b ∉ S →
      (infectedSet (G.bondOpenGraph (singleEdgeCfg G ⟨s(u, v), he₀⟩)) (S : Set V)).ncard =
        S.card + 1 := by
    intro a b hab heq ha hb
    have hset : infectedSet (G.bondOpenGraph (singleEdgeCfg G ⟨s(u, v), he₀⟩)) (S : Set V) =
        insert b (S : Set V) := by
      refine Set.Subset.antisymm ?_ ?_
      · rintro y ⟨x, hx, ⟨p⟩⟩
        exact walk_singleEdgeCfg_insert G (S : Set V) heq.symm ha p
          (Set.mem_insert_of_mem b hx)
      · intro y hy
        rcases Set.mem_insert_iff.mp hy with hyb | hyS
        · rw [hyb]
          exact ⟨a, ha, (show (G.bondOpenGraph (singleEdgeCfg G ⟨s(u, v), he₀⟩)).Adj a b from
            (bondOpenGraph_singleEdgeCfg_adj G _ a b).mpr ⟨hab, heq⟩).reachable⟩
        · exact subset_infectedSet _ _ hyS
    rw [hset, Set.ncard_insert_of_notMem hb (Finset.finite_toSet S), Set.ncard_coe_finset]
  rcases he with ⟨hadj, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩
  · exact haux hadj rfl hu hv
  · exact haux hadj.symm Sym2.eq_swap hv hu

private lemma card_filter_edgeBoundarySet_eq {V : Type*} (G : SimpleGraph V)
    [Fintype G.edgeSet] (S : Finset V) [DecidablePred fun e : G.edgeSet ↦
      (e : Sym2 V) ∈ G.edgeBoundarySet (S : Set V)] :
    (Finset.univ.filter fun e : G.edgeSet ↦
        (e : Sym2 V) ∈ G.edgeBoundarySet (S : Set V)).card =
      (G.edgeBoundarySet (S : Set V)).ncard := by
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun e _ ↦ (e : Sym2 V))
    (fun _ he ↦ by simpa only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      using he)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun e he ↦ ⟨⟨e, he.1⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩),
      rfl⟩)

/-- Explicit quadratic remainder bound for the small-$\beta$ expansion of the expected infected
count:
$\big|\mathbb{E}_\beta(|G^\beta(S)|) - (|S| + \beta\,|\partial_E^G S|)\big| \le
\binom{|E|}{2}(|V| + 2)\,\beta^2$. -/
theorem abs_expectedInfected_sub_smallBeta_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (β : unitInterval) (S : Finset V) :
    |expectedInfected G β S -
        ((S.card : ℝ) + (β : ℝ) * (G.edgeBoundarySet (S : Set V)).ncard)| ≤
      (G.edgeSet.ncard.choose 2 : ℝ) * ((Fintype.card V : ℝ) + 2) * (β : ℝ) ^ 2 := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let _ : Fintype (G.edgeSet → Bool) := Fintype.ofFinite (G.edgeSet → Bool)
  let openCnt : (G.edgeSet → Bool) → ℕ :=
    fun ω ↦ (Finset.univ.filter fun e : G.edgeSet ↦ ω e = true).card
  let g : (G.edgeSet → Bool) → ℝ := fun ω ↦
    (G.bondMeasure β).real {ω} *
      (((infectedSet (G.bondOpenGraph ω) (S : Set V)).ncard : ℝ) - (S.card : ℝ))
  have hm_eq : Fintype.card G.edgeSet = G.edgeSet.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hsum_eq : expectedInfected G β S - (S.card : ℝ) =
      (∑ ω ∈ Finset.univ.filter fun ω ↦ openCnt ω = 0, g ω) +
        (∑ ω ∈ Finset.univ.filter fun ω ↦ openCnt ω = 1, g ω) +
        (∑ ω ∈ Finset.univ.filter fun ω ↦ 2 ≤ openCnt ω, g ω) := by
    rw [expectedInfected_sub_const_eq_sum G β S (S.card : ℝ), tsum_fintype]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ω ↦ openCnt ω = 0) g,
      ← Finset.sum_filter_add_sum_filter_not
        (Finset.univ.filter fun ω ↦ ¬ openCnt ω = 0) (fun ω ↦ openCnt ω = 1) g]
    have h1 : (Finset.univ.filter fun ω ↦ ¬ openCnt ω = 0).filter (fun ω ↦ openCnt ω = 1) =
        Finset.univ.filter fun ω ↦ openCnt ω = 1 := by
      ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have h2 : (Finset.univ.filter fun ω ↦ ¬ openCnt ω = 0).filter (fun ω ↦ ¬ openCnt ω = 1) =
        Finset.univ.filter fun ω ↦ 2 ≤ openCnt ω := by
      ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [h1, h2, add_assoc]
  have h0 : ∑ ω ∈ Finset.univ.filter (fun ω ↦ openCnt ω = 0), g ω = 0 := by
    refine Finset.sum_eq_zero fun ω hω ↦ ?_
    have hcard0 : (Finset.univ.filter fun e : G.edgeSet ↦ ω e = true).card = 0 :=
      (Finset.mem_filter.mp hω).2
    have hωf : ω = fun _ ↦ false := by
      ext e; by_contra hne
      have hne0 : (Finset.univ.filter fun e' : G.edgeSet ↦ ω e' = true).Nonempty :=
        ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, Bool.eq_true_of_not_eq_false hne⟩⟩
      exact hne0.ne_empty (Finset.card_eq_zero.mp hcard0)
    simp [g, hωf, G.bondOpenGraph_false, infectedSet_bot_eq]
  have h1 : ∑ ω ∈ Finset.univ.filter (fun ω ↦ openCnt ω = 1), g ω =
      ((G.edgeBoundarySet (S : Set V)).ncard : ℝ) * (β : ℝ) *
        (1 - (β : ℝ)) ^ (G.edgeSet.ncard - 1) := by
    have hbij : ∑ ω ∈ Finset.univ.filter (fun ω ↦ openCnt ω = 1), g ω =
        ∑ e : G.edgeSet, g (singleEdgeCfg G e) := by
      symm
      refine Finset.sum_nbij (singleEdgeCfg G) ?_ (fun _ _ _ _ h ↦ singleEdgeCfg_injective G h)
        ?_ (fun _ _ ↦ rfl)
      · intro e _
        have hf : (Finset.univ.filter fun e' : G.edgeSet ↦ singleEdgeCfg G e e' = true) =
            {e} := by ext e'; simp [singleEdgeCfg_apply]
        simp [openCnt, hf]
      · intro ω hω
        obtain ⟨e, he⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hω).2
        refine ⟨e, Finset.mem_coe.mpr (Finset.mem_univ e), funext fun e' ↦ ?_⟩
        have hmem : ω e' = true ↔ e' = e := by simpa using Finset.ext_iff.mp he e'
        by_cases h : e' = e
        · rw [(singleEdgeCfg_apply G e e').mpr h, hmem.mpr h]
        · rw [Bool.eq_false_iff.mpr fun ht ↦ h (hmem.mp ht),
            Bool.eq_false_iff.mpr fun ht ↦ h ((singleEdgeCfg_apply G e e').mp ht)]
    have hterm : ∀ e : G.edgeSet, g (singleEdgeCfg G e) =
        ((β : ℝ) * (1 - (β : ℝ)) ^ (G.edgeSet.ncard - 1)) *
          (if (e : Sym2 V) ∈ G.edgeBoundarySet (S : Set V) then 1 else 0) := by
      intro e
      have hopen : (Finset.univ.filter fun e' : G.edgeSet ↦
          singleEdgeCfg G e e' = true).card = 1 := by
        have hf : (Finset.univ.filter fun e' : G.edgeSet ↦ singleEdgeCfg G e e' = true) =
            {e} := by ext e'; simp [singleEdgeCfg_apply]
        rw [hf, Finset.card_singleton]
      have hclosed : (Finset.univ.filter fun e' : G.edgeSet ↦ singleEdgeCfg G e e' = false).card =
          G.edgeSet.ncard - 1 := by
        have htot := card_filter_true_add_false (singleEdgeCfg G e)
        rw [hopen, hm_eq] at htot; omega
      have hsub : ((infectedSet (G.bondOpenGraph (singleEdgeCfg G e)) (S : Set V)).ncard : ℝ) -
            (S.card : ℝ) =
          if (e : Sym2 V) ∈ G.edgeBoundarySet (S : Set V) then 1 else 0 := by
        by_cases he : (e : Sym2 V) ∈ G.edgeBoundarySet (S : Set V)
        · simp only [he, ↓reduceIte, ncard_infectedSet_singleEdgeCfg_of_mem G S he]; push_cast; ring
        · simp only [he, ↓reduceIte, ncard_infectedSet_singleEdgeCfg_of_notMem G S he]; ring
      simp only [g, bondMeasure_real_singleton_eq_pow G β (singleEdgeCfg G e),
        hsub, hopen, hclosed, pow_one]
    rw [hbij, Finset.sum_congr rfl fun e _ ↦ hterm e, ← Finset.mul_sum,
      Finset.sum_boole, card_filter_edgeBoundarySet_eq G S]
    ring
  have h2_le : |∑ ω ∈ Finset.univ.filter (fun ω ↦ 2 ≤ openCnt ω), g ω| ≤
      (Fintype.card V : ℝ) * ((G.edgeSet.ncard.choose 2 : ℝ) * (β : ℝ) ^ 2) := by
    refine abs_sum_filter_bondMeasure_mul_le G β _ (M := Fintype.card V)
      (B := (G.edgeSet.ncard.choose 2 : ℝ) * (β : ℝ) ^ 2) (fun ω ↦ ?_) ?_
    · have hle : S.card ≤ (infectedSet (G.bondOpenGraph ω) (S : Set V)).ncard := by
        rw [← Set.ncard_coe_finset S]
        exact Set.ncard_le_ncard (subset_infectedSet _ _) (Set.toFinite _)
      have hle' : (infectedSet (G.bondOpenGraph ω) (S : Set V)).ncard ≤ Fintype.card V :=
        ncard_infectedSet_le_card (G.bondOpenGraph ω) (S : Set V)
      rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle))]
      linarith [show (0 : ℝ) ≤ S.card from Nat.cast_nonneg _,
        show ((infectedSet (G.bondOpenGraph ω) (S : Set V)).ncard : ℝ) ≤ Fintype.card V from
          Nat.cast_le.mpr hle']
    · simpa [Finset.coe_filter, openCnt, hm_eq] using bondMeasure_real_card_filter_ge_le G β true 2
  have hpow_diff : |((G.edgeBoundarySet (S : Set V)).ncard : ℝ) * (β : ℝ) *
      (1 - (β : ℝ)) ^ (G.edgeSet.ncard - 1) -
      (β : ℝ) * ((G.edgeBoundarySet (S : Set V)).ncard : ℝ)| ≤
      2 * (G.edgeSet.ncard.choose 2 : ℝ) * (β : ℝ) ^ 2 := by
    have hbd_le : ((G.edgeBoundarySet (S : Set V)).ncard : ℝ) ≤ G.edgeSet.ncard := by
      exact_mod_cast Set.ncard_le_ncard (fun _ h ↦ ((G.mem_edgeBoundarySet _ _).mp h).1)
        (Set.toFinite _)
    have hnat : G.edgeSet.ncard * (G.edgeSet.ncard - 1) = 2 * G.edgeSet.ncard.choose 2 := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
    have hreal : (G.edgeSet.ncard : ℝ) * ((G.edgeSet.ncard - 1 : ℕ) : ℝ) =
        2 * (G.edgeSet.ncard.choose 2 : ℝ) := by exact_mod_cast hnat
    have hrew : ((G.edgeBoundarySet (S : Set V)).ncard : ℝ) * (β : ℝ) *
          (1 - (β : ℝ)) ^ (G.edgeSet.ncard - 1) -
          (β : ℝ) * ((G.edgeBoundarySet (S : Set V)).ncard : ℝ) =
        -(((G.edgeBoundarySet (S : Set V)).ncard : ℝ) * (β : ℝ) ^ 1 -
          ((G.edgeBoundarySet (S : Set V)).ncard : ℝ) * (β : ℝ) ^ 1 *
            (1 - (β : ℝ)) ^ (G.edgeSet.ncard - 1)) := by ring
    rw [hrew, abs_neg]
    refine (abs_pow_mul_one_sub_pow_le (Nat.cast_nonneg _) β.2.1 β.2.2 1
      (G.edgeSet.ncard - 1)).trans ?_
    calc
      ((G.edgeBoundarySet (S : Set V)).ncard : ℝ) * ((G.edgeSet.ncard - 1 : ℕ) : ℝ) *
          (β : ℝ) ^ (1 + 1)
          ≤ (G.edgeSet.ncard : ℝ) * ((G.edgeSet.ncard - 1 : ℕ) : ℝ) * (β : ℝ) ^ 2 := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbd_le (Nat.cast_nonneg _))
          (sq_nonneg _)
      _ = 2 * (G.edgeSet.ncard.choose 2 : ℝ) * (β : ℝ) ^ 2 := by rw [hreal]
  have hdiff : expectedInfected G β S -
      ((S.card : ℝ) + (β : ℝ) * (G.edgeBoundarySet (S : Set V)).ncard) =
      (((G.edgeBoundarySet (S : Set V)).ncard : ℝ) * (β : ℝ) *
          (1 - (β : ℝ)) ^ (G.edgeSet.ncard - 1) -
          (β : ℝ) * ((G.edgeBoundarySet (S : Set V)).ncard : ℝ)) +
        ∑ ω ∈ Finset.univ.filter (fun ω ↦ 2 ≤ openCnt ω), g ω := by
    linarith [hsum_eq, h0, h1]
  rw [hdiff]
  calc
    |(((G.edgeBoundarySet (S : Set V)).ncard : ℝ) * (β : ℝ) *
          (1 - (β : ℝ)) ^ (G.edgeSet.ncard - 1) -
          (β : ℝ) * ((G.edgeBoundarySet (S : Set V)).ncard : ℝ)) +
        ∑ ω ∈ Finset.univ.filter (fun ω ↦ 2 ≤ openCnt ω), g ω|
        ≤ |((G.edgeBoundarySet (S : Set V)).ncard : ℝ) * (β : ℝ) *
            (1 - (β : ℝ)) ^ (G.edgeSet.ncard - 1) -
            (β : ℝ) * ((G.edgeBoundarySet (S : Set V)).ncard : ℝ)| +
          |∑ ω ∈ Finset.univ.filter (fun ω ↦ 2 ≤ openCnt ω), g ω| := abs_add_le _ _
    _ ≤ 2 * (G.edgeSet.ncard.choose 2 : ℝ) * (β : ℝ) ^ 2 +
          (Fintype.card V : ℝ) * ((G.edgeSet.ncard.choose 2 : ℝ) * (β : ℝ) ^ 2) :=
        add_le_add hpow_diff h2_le
    _ = (G.edgeSet.ncard.choose 2 : ℝ) * ((Fintype.card V : ℝ) + 2) * (β : ℝ) ^ 2 := by ring

/-- Ordered-interedge variant of `abs_expectedInfected_sub_smallBeta_le` using
`interedgesCount G S Sᶜ`. -/
theorem abs_expectedInfected_sub_smallBeta_le_interedgesCount {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) (β : unitInterval) (S : Finset V) :
    |expectedInfected G β S - ((S.card : ℝ) + (β : ℝ) * (interedgesCount G S Sᶜ : ℝ))| ≤
      (G.edgeSet.ncard.choose 2 : ℝ) * ((Fintype.card V : ℝ) + 2) * (β : ℝ) ^ 2 := by
  rw [interedgesCount_compl_eq_ncard_edgeBoundarySet G S]
  exact abs_expectedInfected_sub_smallBeta_le G β S

/-- Asymptotic small-$\beta$ expansion of the expected infected count:
$\mathbb{E}_\beta(|G^\beta(S)|) = |S| + \beta\,|\partial_E^G S| + O(\beta^2)$ as $\beta \to 0$. -/
theorem expectedInfected_sub_smallBeta_isBigO {V : Type*} [Finite V] (G : SimpleGraph V)
    (S : Finset V) :
    (fun β : unitInterval ↦
        expectedInfected G β S -
          ((S.card : ℝ) + (β : ℝ) * (G.edgeBoundarySet (S : Set V)).ncard)) =O[𝓝 0]
      (fun β : unitInterval ↦ (β : ℝ) ^ 2) := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [Asymptotics.isBigO_iff]
  refine ⟨(G.edgeSet.ncard.choose 2 : ℝ) * ((Fintype.card V : ℝ) + 2),
    Filter.Eventually.of_forall fun β ↦ ?_⟩
  simp only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (β : ℝ))]
  exact abs_expectedInfected_sub_smallBeta_le G β S

/-- Ordered-interedge variant of `expectedInfected_sub_smallBeta_isBigO` using
`interedgesCount G S Sᶜ`. -/
theorem expectedInfected_sub_smallBeta_isBigO_interedgesCount {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) (S : Finset V) :
    (fun β : unitInterval ↦
        expectedInfected G β S - ((S.card : ℝ) + (β : ℝ) * (interedgesCount G S Sᶜ : ℝ))) =O[𝓝 0]
      (fun β : unitInterval ↦ (β : ℝ) ^ 2) := by
  simpa only [interedgesCount_compl_eq_ncard_edgeBoundarySet G S] using
    expectedInfected_sub_smallBeta_isBigO G S

end SmallBeta

/-! ### Large-$\beta$ asymptotics under property `(*)` -/

section LargeBeta

/-- The finset $Y \subseteq V$ of vertices of degree `d` in `G`. -/
noncomputable def minDegVerts {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) : Finset V :=
  @Finset.filter V (fun v ↦ (G.neighborSet v).ncard = d) (Classical.decPred _) Finset.univ

/-- Definitional expansion of `minDegVerts`. -/
theorem minDegVerts_def {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) :
    minDegVerts G d = @Finset.filter V (fun v ↦ (G.neighborSet v).ncard = d)
      (Classical.decPred _) Finset.univ := rfl

/-- Membership characterization of `minDegVerts`. -/
@[simp, grind =]
theorem mem_minDegVerts {V : Type*} [Fintype V] (G : SimpleGraph V) (d : ℕ) (v : V) :
    v ∈ minDegVerts G d ↔ (G.neighborSet v).ncard = d := by
  simp [minDegVerts_def]

private lemma ncard_incidenceSet_eq_ncard_neighborSet {V : Type*} (G : SimpleGraph V) (v : V) :
    (G.incidenceSet v).ncard = (G.neighborSet v).ncard := by
  symm
  refine Set.ncard_congr (fun w _ ↦ s(v, w)) ?_ ?_ ?_
  · intro w hw
    exact G.mk'_mem_incidenceSet_iff.mpr ⟨hw, Or.inl rfl⟩
  · intro w₁ w₂ hw₁ _ heq
    rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h'⟩
    · exact h
    · exact False.elim (G.ne_of_adj hw₁ h'.symm)
  · intro e he
    refine Sym2.ind (fun a b hab ↦ ?_) e he
    rw [G.mk'_mem_incidenceSet_iff] at hab
    rcases hab with ⟨hadj, hva | hvb⟩
    · subst hva; exact ⟨b, hadj, rfl⟩
    · subst hvb; exact ⟨a, hadj.symm, Sym2.eq_swap⟩

/-- Every connected finite graph satisfying `HasPropertyStar G d` has $1 \le d$, $3 \le |V|$, and
$d + 1 \le |E(G)|$. -/
theorem one_le_and_three_le_of_connected_hasPropertyStar {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) {d : ℕ} (hstar : HasPropertyStar G d) :
    1 ≤ d ∧ 3 ≤ Fintype.card V ∧ d + 1 ≤ G.edgeSet.ncard := by
  rw [hasPropertyStar_iff G] at hstar
  rcases hstar with ⟨⟨v₁, hv₁⟩, _, ⟨v₂, hv₂⟩, _⟩
  have hv12 : v₁ ≠ v₂ := fun heq ↦ by subst heq; omega
  have h2n : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨v₁, v₂, hv12⟩
  have hdeg_pos : ∀ v : V, 1 ≤ (G.neighborSet v).ncard := fun v ↦ by
    obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card h2n v
    obtain ⟨e, he⟩ := G.edgeBoundarySet_nonempty_of_connected hconn ⟨v, rfl⟩
      ⟨w, Set.mem_compl_singleton_iff.mpr hw⟩
    rw [edgeBoundarySet_singleton G] at he
    rw [← ncard_incidenceSet_eq_ncard_neighborSet G]
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨e, he⟩
  have h1d : 1 ≤ d := hv₁ ▸ hdeg_pos v₁
  have h3n : 3 ≤ Fintype.card V := by
    by_contra hlt
    have hv2_le : (G.neighborSet v₂).ncard ≤ 1 := by
      have hsub : G.neighborSet v₂ ⊆ ({v₂}ᶜ : Set V) := fun w hw hmem ↦
        G.ne_of_adj hw (Set.mem_singleton_iff.mp hmem).symm
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
        ((ncard_compl_singleton v₂) ▸ by omega)
    omega
  have hinc_le : (G.incidenceSet v₂).ncard ≤ G.edgeSet.ncard :=
    Set.ncard_le_ncard (fun _ h ↦ h.1) (Set.toFinite _)
  rw [ncard_incidenceSet_eq_ncard_neighborSet G] at hinc_le
  exact ⟨h1d, h3n, by omega⟩

private lemma eq_of_incidenceSet_subset_of_hasPropertyStar {V : Type*} [Finite V]
    (G : SimpleGraph V) (hconn : G.Connected) {d : ℕ} (hstar : HasPropertyStar G d)
    {u v : V} (hu : (G.neighborSet u).ncard = d) (hv : (G.neighborSet v).ncard = d)
    (hsub : G.incidenceSet u ⊆ G.incidenceSet v) : u = v := by
  let _ : Fintype V := Fintype.ofFinite V
  by_contra huv
  obtain ⟨_, h3n, _⟩ := one_le_and_three_le_of_connected_hasPropertyStar G hconn hstar
  have hinc_sub : G.incidenceSet u ⊆ ({s(u, v)} : Set (Sym2 V)) := by
    intro e he
    have hev : e ∈ G.incidenceSet v := hsub he
    revert he hev
    refine Sym2.ind (fun a b hea heb ↦ ?_) e
    rw [G.mk'_mem_incidenceSet_iff] at hea heb
    rcases hea.2 with rfl | rfl <;> rcases heb.2 with h1 | h2
    · exact False.elim (huv h1.symm)
    · rw [h2]; rfl
    · rw [h1, Sym2.eq_swap]; rfl
    · exact False.elim (huv h2.symm)
  have hinc_u_le1 : (G.incidenceSet u).ncard ≤ 1 :=
    (Set.ncard_le_ncard hinc_sub (Set.toFinite _)).trans (by simp)
  have hd1 : d = 1 := by
    have := ncard_incidenceSet_eq_ncard_neighborSet G u
    omega
  have hne_u : (G.incidenceSet u).Nonempty := by
    rw [← Set.ncard_pos (Set.toFinite _), ncard_incidenceSet_eq_ncard_neighborSet G, hu, hd1]
    exact zero_lt_one
  obtain ⟨e₀, he₀⟩ := hne_u
  have hinc_u_eq : G.incidenceSet u = {s(u, v)} := by
    refine Set.Subset.antisymm hinc_sub ?_
    rw [Set.singleton_subset_iff, ← (hinc_sub he₀ : e₀ = s(u, v))]
    exact he₀
  have hinc_v_eq : G.incidenceSet v = {s(u, v)} := by
    have hcard_eq : (G.incidenceSet v).ncard ≤ (G.incidenceSet u).ncard := by
      simp only [ncard_incidenceSet_eq_ncard_neighborSet G, hu, hv, le_rfl]
    exact (Set.eq_of_subset_of_ncard_le hsub hcard_eq (Set.toFinite _)).symm.trans hinc_u_eq
  have hbd_empty : G.edgeBoundarySet ({u, v} : Set V) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun e he ↦ ?_
    revert he
    refine Sym2.ind (fun a b hab ↦ ?_) e
    rw [G.mem_edgeBoundarySet_mk] at hab
    have hstep : ∀ {p q : V}, G.Adj p q → p ∈ ({u, v} : Set V) → q ∉ ({u, v} : Set V) →
        False := by
      intro p q hpq hp hq
      rcases (by simpa using hp : p = u ∨ p = v) with hpu | hpv
      · have hs : s(p, q) ∈ G.incidenceSet u :=
          G.mk'_mem_incidenceSet_iff.mpr ⟨hpq, Or.inl hpu.symm⟩
        rw [hinc_u_eq, Set.mem_singleton_iff, Sym2.eq_iff] at hs
        rcases hs with ⟨_, hqv⟩ | ⟨hpv', _⟩
        · exact hq (by simp [hqv])
        · exact huv (hpu.symm.trans hpv')
      · have hs : s(p, q) ∈ G.incidenceSet v :=
          G.mk'_mem_incidenceSet_iff.mpr ⟨hpq, Or.inl hpv.symm⟩
        rw [hinc_v_eq, Set.mem_singleton_iff, Sym2.eq_iff] at hs
        rcases hs with ⟨hpu', _⟩ | ⟨_, hqu⟩
        · exact huv (hpu'.symm.trans hpv)
        · exact hq (by simp [hqu])
    rcases hab with ⟨hadj, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩
    · exact hstep hadj ha hb
    · exact hstep hadj.symm hb ha
  have hcompl_ne : ({u, v} : Set V)ᶜ.Nonempty := by
    by_contra! hall
    classical
    have hsub_uv : (Finset.univ : Finset V) ⊆ {u, v} := fun w _ ↦ by
      by_contra hnw
      have hnw' : w ∉ ({u, v} : Set V) := by simpa using hnw
      exact Set.eq_empty_iff_forall_notMem.mp hall w hnw'
    have hcard := (Finset.card_le_card hsub_uv).trans Finset.card_le_two
    rw [Finset.card_univ] at hcard
    omega
  obtain ⟨e, he⟩ := G.edgeBoundarySet_nonempty_of_connected hconn ⟨u, by simp⟩ hcompl_ne
  rw [hbd_empty] at he
  exact he

private lemma mem_bondOpenGraph_edgeBoundarySet_of_true {V : Type*} (G : SimpleGraph V)
    {ω : G.edgeSet → Bool} {A : Set V} {e : Sym2 V} (he : e ∈ G.edgeBoundarySet A)
    (ht : ω ⟨e, ((G.mem_edgeBoundarySet _ _).mp he).1⟩ = true) :
    e ∈ (G.bondOpenGraph ω).edgeBoundarySet A := by
  revert he ht
  refine Sym2.ind (fun a b hab ht ↦ ?_) e
  rw [G.mem_edgeBoundarySet_mk] at hab
  rw [(G.bondOpenGraph ω).mem_edgeBoundarySet_mk, G.bondOpenGraph_adj]
  exact ⟨⟨hab.1, ht⟩, hab.2⟩

/-- Deterministic structural cut lemma under `HasPropertyStar G d`: if a bond configuration `ω` has
at most `d` closed (`false`) edges, then either `G.bondOpenGraph ω` is connected, or there is a
unique degree-`d` vertex `v` whose incident edges are precisely the closed edges of `ω`. -/
theorem connected_or_existsUnique_star_closed_of_card_false_le {V : Type*} [Finite V]
    (G : SimpleGraph V) (hconn : G.Connected) {d : ℕ} (hstar : HasPropertyStar G d)
    {ω : G.edgeSet → Bool} (hclosed : ({e : G.edgeSet | ω e = false}).ncard ≤ d) :
    (G.bondOpenGraph ω).Connected ∨
      ∃! v : V, (G.neighborSet v).ncard = d ∧
        ∀ e : G.edgeSet, ω e = false ↔ (e : Sym2 V) ∈ G.incidenceSet v := by
  by_cases hωc : (G.bondOpenGraph ω).Connected
  · exact Or.inl hωc
  · right
    have hneV : Nonempty V := hconn.nonempty
    have hnot_reach : ∃ x₀ y₀ : V, ¬ (G.bondOpenGraph ω).Reachable x₀ y₀ := by
      by_contra! h
      exact hωc (Connected.mk h)
    obtain ⟨x₀, y₀, hxy₀⟩ := hnot_reach
    let A : Set V := {z : V | (G.bondOpenGraph ω).Reachable x₀ z}
    have hbd_open_empty : (G.bondOpenGraph ω).edgeBoundarySet A = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun e he ↦ ?_
      revert he
      refine Sym2.ind (fun a b hab ↦ ?_) e
      rw [(G.bondOpenGraph ω).mem_edgeBoundarySet_mk] at hab
      rcases hab with ⟨hadj, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩
      · exact hb (ha.trans hadj.reachable)
      · exact ha (hb.trans hadj.symm.reachable)
    have hbd_sub : G.edgeBoundarySet A ⊆ Subtype.val '' {e : G.edgeSet | ω e = false} := by
      intro e he
      refine ⟨⟨e, ((G.mem_edgeBoundarySet _ _).mp he).1⟩, ?_, rfl⟩
      by_contra hnt
      have ht : ω ⟨e, ((G.mem_edgeBoundarySet _ _).mp he).1⟩ = true :=
        Bool.eq_true_of_not_eq_false hnt
      have he_open := mem_bondOpenGraph_edgeBoundarySet_of_true G he ht
      rw [hbd_open_empty] at he_open
      exact he_open
    have hclosed_img : (Subtype.val '' {e : G.edgeSet | ω e = false}).ncard =
        ({e : G.edgeSet | ω e = false}).ncard :=
      Set.ncard_image_of_injective _ Subtype.val_injective
    have hbd_le : (G.edgeBoundarySet A).ncard ≤ d :=
      (Set.ncard_le_ncard hbd_sub (Set.toFinite _)).trans (hclosed_img ▸ hclosed)
    obtain ⟨v, hvdeg, hbd_eq⟩ := ((hasPropertyStar_iff G d).mp hstar).2.2.2 A
      ⟨x₀, Reachable.refl _⟩ ⟨y₀, hxy₀⟩ hbd_le
    rw [edgeBoundarySet_singleton G] at hbd_eq
    have hcard_le : (Subtype.val '' {e : G.edgeSet | ω e = false}).ncard ≤
        (G.incidenceSet v).ncard := by
      rw [hclosed_img, ncard_incidenceSet_eq_ncard_neighborSet G, hvdeg]
      exact hclosed
    have hset_eq : Subtype.val '' {e : G.edgeSet | ω e = false} = G.incidenceSet v :=
      (Set.eq_of_subset_of_ncard_le (hbd_eq ▸ hbd_sub) hcard_le (Set.toFinite _)).symm
    have hiff : ∀ e : G.edgeSet, ω e = false ↔ (e : Sym2 V) ∈ G.incidenceSet v := fun e ↦ by
      rw [← hset_eq]
      exact ⟨fun he ↦ ⟨e, he, rfl⟩, fun ⟨e', he', heq⟩ ↦ (Subtype.ext heq) ▸ he'⟩
    refine ⟨v, ⟨hvdeg, hiff⟩, fun v' ⟨hv'deg, hv'iff⟩ ↦ ?_⟩
    exact eq_of_incidenceSet_subset_of_hasPropertyStar G hconn hstar hv'deg hvdeg fun e he ↦
      (hiff ⟨e, he.1⟩).mp ((hv'iff ⟨e, he.1⟩).mpr he)

/-- If every edge incident to `v` is closed in `ω` and `G` is connected with `HasPropertyStar G d`,
then `G.bondOpenGraph ω` is disconnected. -/
theorem not_connected_of_star_closed {V : Type*} [Finite V] (G : SimpleGraph V)
    (hconn : G.Connected) {d : ℕ} (hstar : HasPropertyStar G d) {ω : G.edgeSet → Bool}
    {v : V} (hω : ∀ e : G.edgeSet, ω e = false ↔ (e : Sym2 V) ∈ G.incidenceSet v) :
    ¬ (G.bondOpenGraph ω).Connected := by
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨_, h3n, _⟩ := one_le_and_three_le_of_connected_hasPropertyStar G hconn hstar
  intro hωc
  obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v
  obtain ⟨e, he⟩ := (G.bondOpenGraph ω).edgeBoundarySet_nonempty_of_connected hωc ⟨v, rfl⟩
    ⟨w, Set.mem_compl_singleton_iff.mpr hw⟩
  rw [edgeBoundarySet_singleton (G.bondOpenGraph ω)] at he
  have hG : e ∈ G.incidenceSet v := ⟨SimpleGraph.edgeSet_mono (G.bondOpenGraph_le ω) he.1, he.2⟩
  have hfalse : ω ⟨e, hG.1⟩ = false := (hω ⟨e, hG.1⟩).mpr hG
  induction e using Sym2.ind with
  | _ a b =>
    rw [(G.bondOpenGraph ω).mk'_mem_incidenceSet_iff] at he
    rcases (G.bondOpenGraph_adj ω a b).mp he.1 with ⟨_, htrue⟩
    rw [htrue] at hfalse
    exact Bool.false_ne_true hfalse.symm

/-- If the closed edges of `ω` are precisely `G.incidenceSet v` for a degree-`d` vertex `v` in a
connected graph with `HasPropertyStar G d`, then all vertices outside `v` are mutually reachable in
`G.bondOpenGraph ω`. -/
theorem compl_reachable_of_star_closed {V : Type*} [Finite V] (G : SimpleGraph V)
    (hconn : G.Connected) {d : ℕ} (hstar : HasPropertyStar G d) {ω : G.edgeSet → Bool}
    {v : V} (hv : (G.neighborSet v).ncard = d)
    (hω : ∀ e : G.edgeSet, ω e = false ↔ (e : Sym2 V) ∈ G.incidenceSet v)
    {x y : V} (hx : x ≠ v) (hy : y ≠ v) :
    (G.bondOpenGraph ω).Reachable x y := by
  by_contra hnr
  let B : Set V := {z : V | (G.bondOpenGraph ω).Reachable x z}
  have hvB : v ∉ B := fun ⟨p⟩ ↦ by
    have hv_walk : ∀ {a b : V}, (G.bondOpenGraph ω).Walk a b → a ≠ v → b ≠ v := by
      intro a b q ha
      induction q with
      | nil => exact ha
      | @cons a' b' _ hadj _ ih =>
        rw [G.bondOpenGraph_adj] at hadj
        refine ih fun hbv ↦ ?_
        have hinc : s(a', b') ∈ G.incidenceSet v :=
          G.mk'_mem_incidenceSet_iff.mpr ⟨hadj.1, Or.inr hbv.symm⟩
        have hf := (hω ⟨s(a', b'), G.mem_edgeSet.mpr hadj.1⟩).mpr hinc
        simp [hadj.2] at hf
    exact hv_walk p hx rfl
  let B' : Set V := {z : V | z ≠ v ∧ z ∉ B}
  have hbd_open_B : (G.bondOpenGraph ω).edgeBoundarySet B = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun e he ↦ ?_
    revert he
    refine Sym2.ind (fun a b hab ↦ ?_) e
    rw [(G.bondOpenGraph ω).mem_edgeBoundarySet_mk] at hab
    rcases hab with ⟨hadj, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩
    · exact hb (ha.trans hadj.reachable)
    · exact ha (hb.trans hadj.symm.reachable)
  have hbd_B_sub : G.edgeBoundarySet B ⊆ G.incidenceSet v := by
    intro e he
    rw [← hω ⟨e, ((G.mem_edgeBoundarySet _ _).mp he).1⟩]
    by_contra hnt
    have ht : ω ⟨e, ((G.mem_edgeBoundarySet _ _).mp he).1⟩ = true :=
      Bool.eq_true_of_not_eq_false hnt
    have he_open := mem_bondOpenGraph_edgeBoundarySet_of_true G he ht
    rw [hbd_open_B] at he_open
    exact he_open
  have hbd_B_le : (G.edgeBoundarySet B).ncard ≤ d := by
    refine (Set.ncard_le_ncard hbd_B_sub (Set.toFinite _)).trans ?_
    rw [ncard_incidenceSet_eq_ncard_neighborSet G, hv]
  obtain ⟨u, hudeg, hbd_u⟩ := ((hasPropertyStar_iff G d).mp hstar).2.2.2 B
    ⟨x, Reachable.refl _⟩ ⟨v, hvB⟩ hbd_B_le
  rw [edgeBoundarySet_singleton G] at hbd_u
  have huv : u = v :=
    eq_of_incidenceSet_subset_of_hasPropertyStar G hconn hstar hudeg hv (hbd_u ▸ hbd_B_sub)
  have hbd_B_eq : G.edgeBoundarySet B = G.incidenceSet v := huv ▸ hbd_u
  have hbd_B'_empty : G.edgeBoundarySet B' = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun e he ↦ ?_
    revert he
    refine Sym2.ind (fun a b hab ↦ ?_) e
    rw [G.mem_edgeBoundarySet_mk] at hab
    have hstep : ∀ {p q : V}, G.Adj p q → p ∈ B' → q ∉ B' → False := by
      intro p q hpq hp hq
      by_cases hqv : q = v
      · have hs : s(p, q) ∈ G.incidenceSet v :=
          G.mk'_mem_incidenceSet_iff.mpr ⟨hpq, Or.inr hqv.symm⟩
        rw [← hbd_B_eq, G.mem_edgeBoundarySet_mk] at hs
        rcases hs.2 with ⟨hpB, _⟩ | ⟨hqB, _⟩
        · exact hp.2 hpB
        · exact hvB (hqv ▸ hqB)
      · have hqB : q ∈ B := by
          by_contra hqnB
          exact hq ⟨hqv, hqnB⟩
        have hs : s(p, q) ∈ G.edgeBoundarySet B :=
          (G.mem_edgeBoundarySet_mk _ _ _).mpr ⟨hpq, Or.inr ⟨hqB, hp.2⟩⟩
        rw [hbd_B_eq, G.mk'_mem_incidenceSet_iff] at hs
        rcases hs.2 with hvp | hvq
        · exact hp.1 hvp.symm
        · exact hqv hvq.symm
    rcases hab with ⟨hadj, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩
    · exact hstep hadj ha hb
    · exact hstep hadj.symm hb ha
  obtain ⟨e, he⟩ := G.edgeBoundarySet_nonempty_of_connected hconn (S := B')
    ⟨y, hy, hnr⟩ ⟨v, fun h ↦ h.1 rfl⟩
  rw [hbd_B'_empty] at he
  exact he

/-- If the closed edges of `ω` are precisely `G.incidenceSet v` for a degree-`d` vertex `v` in a
connected graph with `HasPropertyStar G d`, then any seed set `S` meeting `{v}ᶜ` infects
`({v}ᶜ : Set V) ∪ S`. -/
theorem infectedSet_eq_compl_union_of_star_closed {V : Type*} [Finite V] (G : SimpleGraph V)
    (hconn : G.Connected) {d : ℕ} (hstar : HasPropertyStar G d) {ω : G.edgeSet → Bool}
    {v : V} (hv : (G.neighborSet v).ncard = d)
    (hω : ∀ e : G.edgeSet, ω e = false ↔ (e : Sym2 V) ∈ G.incidenceSet v)
    {S : Set V} (hSc : (S ∩ ({v}ᶜ : Set V)).Nonempty) :
    infectedSet (G.bondOpenGraph ω) S = ({v}ᶜ : Set V) ∪ S := by
  ext w
  rw [mem_infectedSet]
  constructor
  · rintro ⟨u, hu, ⟨p⟩⟩
    by_cases hw : w = v
    · have hu_eq : ∀ {a b : V}, (G.bondOpenGraph ω).Walk a b → b = v → a = v := by
        intro a b q hb
        induction q with
        | nil => exact hb
        | @cons a' b' c' hadj _ ih =>
          have hb' : b' = v := ih hb
          rw [G.bondOpenGraph_adj] at hadj
          have hinc : s(a', b') ∈ G.incidenceSet v :=
            G.mk'_mem_incidenceSet_iff.mpr ⟨hadj.1, Or.inr hb'.symm⟩
          have hf := (hω ⟨s(a', b'), G.mem_edgeSet.mpr hadj.1⟩).mpr hinc
          simp [hadj.2] at hf
      rw [hu_eq p hw] at hu
      rw [hw]
      exact Or.inr hu
    · exact Or.inl hw
  · rintro (hw | hw)
    · obtain ⟨u, huS, huv⟩ := hSc
      exact ⟨u, huS, compl_reachable_of_star_closed G hconn hstar hv hω huv hw⟩
    · exact ⟨w, hw, Reachable.refl _⟩

/-- If every edge incident to `v` is closed in `ω`, the singleton seed `{v}` infects only `{v}`. -/
theorem infectedSet_singleton_eq_singleton_of_star_closed {V : Type*} (G : SimpleGraph V)
    {ω : G.edgeSet → Bool} {v : V}
    (hω : ∀ e : G.edgeSet, ω e = false ↔ (e : Sym2 V) ∈ G.incidenceSet v) :
    infectedSet (G.bondOpenGraph ω) {v} = {v} := by
  ext w
  rw [mem_infectedSet]
  constructor
  · rintro ⟨u, hu, ⟨p⟩⟩
    rw [Set.mem_singleton_iff] at hu
    subst hu
    induction p with
    | nil => rfl
    | @cons a b _ hadj _ =>
      rw [G.bondOpenGraph_adj] at hadj
      have hinc : s(a, b) ∈ G.incidenceSet a :=
        G.mk'_mem_incidenceSet_iff.mpr ⟨hadj.1, Or.inl rfl⟩
      have hf := (hω ⟨s(a, b), G.mem_edgeSet.mpr hadj.1⟩).mpr hinc
      simp [hadj.2] at hf
  · intro hw
    rw [Set.mem_singleton_iff] at hw
    subst hw
    exact ⟨w, rfl, Reachable.refl _⟩

private noncomputable def starClosedCfg {V : Type*} (G : SimpleGraph V) (v : V) :
    G.edgeSet → Bool := by
  classical
  exact fun e ↦ decide ((e : Sym2 V) ∉ G.incidenceSet v)

private lemma starClosedCfg_eq_false_iff {V : Type*} (G : SimpleGraph V) (v : V)
    (e : G.edgeSet) :
    starClosedCfg G v e = false ↔ (e : Sym2 V) ∈ G.incidenceSet v := by
  classical
  simp [starClosedCfg]

private lemma card_filter_starClosedCfg_false {V : Type*} (G : SimpleGraph V)
    [Fintype G.edgeSet] (v : V) [DecidablePred fun e : G.edgeSet ↦ starClosedCfg G v e = false] :
    (Finset.univ.filter fun e : G.edgeSet ↦ starClosedCfg G v e = false).card =
      (G.neighborSet v).ncard := by
  rw [← ncard_incidenceSet_eq_ncard_neighborSet G v, ← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun e _ ↦ (e : Sym2 V))
    (fun e he ↦ by
      simpa only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        starClosedCfg_eq_false_iff] using he)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun e he ↦ ⟨⟨e, he.1⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (starClosedCfg_eq_false_iff G v ⟨e, he.1⟩).mpr he⟩), rfl⟩)

private lemma expectedInfected_sub_card_eq_star_sum {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hconn : G.Connected) {d : ℕ} (hstar : HasPropertyStar G d) (β : unitInterval)
    {S : Finset V} (hS : S.Nonempty) :
    |expectedInfected G β S - (Fintype.card V : ℝ) -
        ∑ v ∈ minDegVerts G d,
          (1 - (β : ℝ)) ^ d * (β : ℝ) ^ (G.edgeSet.ncard - d) *
            (((infectedSet (G.bondOpenGraph (starClosedCfg G v)) (S : Set V)).ncard : ℝ) -
              (Fintype.card V : ℝ))| ≤
      (Fintype.card V : ℝ) * (G.edgeSet.ncard.choose (d + 1) : ℝ) * (1 - (β : ℝ)) ^ (d + 1) := by
  classical
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  let _ : Fintype (G.edgeSet → Bool) := Fintype.ofFinite (G.edgeSet → Bool)
  let closedCnt : (G.edgeSet → Bool) → ℕ :=
    fun ω ↦ (Finset.univ.filter fun e : G.edgeSet ↦ ω e = false).card
  let h : (G.edgeSet → Bool) → ℝ := fun ω ↦
    (G.bondMeasure β).real {ω} *
      (((infectedSet (G.bondOpenGraph ω) (S : Set V)).ncard : ℝ) - (Fintype.card V : ℝ))
  have hm_eq : Fintype.card G.edgeSet = G.edgeSet.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hsum_eq : expectedInfected G β S - (Fintype.card V : ℝ) =
      (∑ ω ∈ Finset.univ.filter fun ω ↦ closedCnt ω ≤ d ∧ (G.bondOpenGraph ω).Connected, h ω) +
        (∑ ω ∈ Finset.univ.filter fun ω ↦ closedCnt ω ≤ d ∧ ¬ (G.bondOpenGraph ω).Connected,
          h ω) +
        (∑ ω ∈ Finset.univ.filter fun ω ↦ d + 1 ≤ closedCnt ω, h ω) := by
    rw [expectedInfected_sub_const_eq_sum G β S (Fintype.card V : ℝ), tsum_fintype]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun ω ↦ closedCnt ω ≤ d) h,
      ← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter fun ω ↦ closedCnt ω ≤ d)
        (fun ω ↦ (G.bondOpenGraph ω).Connected) h]
    have ha : (Finset.univ.filter fun ω ↦ closedCnt ω ≤ d).filter
        (fun ω ↦ (G.bondOpenGraph ω).Connected) =
        Finset.univ.filter fun ω ↦ closedCnt ω ≤ d ∧ (G.bondOpenGraph ω).Connected := by
      ext ω; simp [and_comm]
    have hb : (Finset.univ.filter fun ω ↦ closedCnt ω ≤ d).filter
        (fun ω ↦ ¬ (G.bondOpenGraph ω).Connected) =
        Finset.univ.filter fun ω ↦ closedCnt ω ≤ d ∧ ¬ (G.bondOpenGraph ω).Connected := by
      ext ω; simp [and_comm]
    have hc : Finset.univ.filter (fun ω ↦ ¬ closedCnt ω ≤ d) =
        Finset.univ.filter fun ω ↦ d + 1 ≤ closedCnt ω := by
      ext ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [ha, hb, hc]
  have hconn_zero : ∑ ω ∈ Finset.univ.filter
      (fun ω ↦ closedCnt ω ≤ d ∧ (G.bondOpenGraph ω).Connected), h ω = 0 := by
    refine Finset.sum_eq_zero fun ω hω ↦ ?_
    have hωc : (G.bondOpenGraph ω).Connected := (Finset.mem_filter.mp hω).2.2
    simp only [h, infectedSet_eq_univ_of_connected hωc (Finset.coe_nonempty.mpr hS),
      Set.ncard_univ, Nat.card_eq_fintype_card, sub_self, mul_zero]
  have hstar_sum : ∑ ω ∈ Finset.univ.filter
      (fun ω ↦ closedCnt ω ≤ d ∧ ¬ (G.bondOpenGraph ω).Connected), h ω =
      ∑ v ∈ minDegVerts G d,
        (1 - (β : ℝ)) ^ d * (β : ℝ) ^ (G.edgeSet.ncard - d) *
          (((infectedSet (G.bondOpenGraph (starClosedCfg G v)) (S : Set V)).ncard : ℝ) -
            (Fintype.card V : ℝ)) := by
    have hbij : ∑ ω ∈ Finset.univ.filter
        (fun ω ↦ closedCnt ω ≤ d ∧ ¬ (G.bondOpenGraph ω).Connected), h ω =
        ∑ v ∈ minDegVerts G d, h (starClosedCfg G v) := by
      symm
      refine Finset.sum_nbij (starClosedCfg G) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro v hv
        rw [mem_minDegVerts G] at hv
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_,
          not_connected_of_star_closed G hconn hstar (starClosedCfg_eq_false_iff G v)⟩)
        dsimp only [closedCnt]
        rw [card_filter_starClosedCfg_false G v, hv]
      · intro v₁ hv₁ v₂ hv₂ heq
        simp only [Finset.mem_coe, mem_minDegVerts G] at hv₁ hv₂
        exact eq_of_incidenceSet_subset_of_hasPropertyStar G hconn hstar hv₁ hv₂ fun e he ↦
          (starClosedCfg_eq_false_iff G v₂ ⟨e, he.1⟩).mp
            (heq ▸ (starClosedCfg_eq_false_iff G v₁ ⟨e, he.1⟩).mpr he)
      · intro ω hω
        obtain ⟨hcl, hnc⟩ := (Finset.mem_filter.mp hω).2
        have hncard_le : ({e : G.edgeSet | ω e = false}).ncard ≤ d := by
          dsimp only [closedCnt] at hcl
          rwa [← Set.ncard_coe_finset, show ((Finset.univ.filter fun e : G.edgeSet ↦
            ω e = false : Finset G.edgeSet) : Set G.edgeSet) = {e : G.edgeSet | ω e = false} by
              ext e; simp] at hcl
        rcases connected_or_existsUnique_star_closed_of_card_false_le G hconn hstar hncard_le with
            hc | ⟨v, ⟨hvdeg, hviff⟩, _⟩
        · exact False.elim (hnc hc)
        · refine ⟨v, (mem_minDegVerts G d v).mpr hvdeg, funext fun e ↦ ?_⟩
          by_cases he : ω e = false
          · rw [he, (starClosedCfg_eq_false_iff G v e).mpr ((hviff e).mp he)]
          · rw [Bool.eq_true_of_not_eq_false he, Bool.eq_true_of_not_eq_false fun hf ↦
              he ((hviff e).mpr ((starClosedCfg_eq_false_iff G v e).mp hf))]
    rw [hbij]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [mem_minDegVerts G] at hv
    have hclosed :
        (Finset.univ.filter fun e : G.edgeSet ↦ starClosedCfg G v e = false).card = d := by
      rw [card_filter_starClosedCfg_false G v, hv]
    have hopen : (Finset.univ.filter fun e : G.edgeSet ↦ starClosedCfg G v e = true).card =
        G.edgeSet.ncard - d := by
      have htot := card_filter_true_add_false (starClosedCfg G v)
      rw [hclosed, hm_eq] at htot; omega
    simp only [h, bondMeasure_real_singleton_eq_pow G β (starClosedCfg G v), hclosed, hopen]
    ring
  have htail_le : |∑ ω ∈ Finset.univ.filter (fun ω ↦ d + 1 ≤ closedCnt ω), h ω| ≤
      (Fintype.card V : ℝ) * (G.edgeSet.ncard.choose (d + 1) : ℝ) * (1 - (β : ℝ)) ^ (d + 1) := by
    refine (abs_sum_filter_bondMeasure_mul_le G β _ (M := Fintype.card V)
      (B := (G.edgeSet.ncard.choose (d + 1) : ℝ) * (1 - (β : ℝ)) ^ (d + 1)) (fun ω ↦ ?_)
      ?_).trans_eq (by ring)
    · have hle : (infectedSet (G.bondOpenGraph ω) (S : Set V)).ncard ≤ Fintype.card V :=
        ncard_infectedSet_le_card (G.bondOpenGraph ω) (S : Set V)
      have hle' : ((infectedSet (G.bondOpenGraph ω) (S : Set V)).ncard : ℝ) ≤ Fintype.card V :=
        Nat.cast_le.mpr hle
      rw [abs_of_nonpos (sub_nonpos.mpr hle')]
      linarith [show (0 : ℝ) ≤ (infectedSet (G.bondOpenGraph ω) (S : Set V)).ncard from
        Nat.cast_nonneg _]
    · have hprob := bondMeasure_real_card_filter_ge_le G β false (d + 1)
      simp only [Bool.false_eq_true, ↓reduceIte, hm_eq] at hprob
      simpa [Finset.coe_filter, closedCnt] using hprob
  have hrem : expectedInfected G β S - (Fintype.card V : ℝ) -
      ∑ v ∈ minDegVerts G d,
        (1 - (β : ℝ)) ^ d * (β : ℝ) ^ (G.edgeSet.ncard - d) *
          (((infectedSet (G.bondOpenGraph (starClosedCfg G v)) (S : Set V)).ncard : ℝ) -
            (Fintype.card V : ℝ)) =
      ∑ ω ∈ Finset.univ.filter (fun ω ↦ d + 1 ≤ closedCnt ω), h ω := by
    linarith [hsum_eq, hconn_zero, hstar_sum]
  rw [hrem]
  exact htail_le

private lemma abs_expectedInfected_sub_largeBeta_of_coeff {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) {d : ℕ} (hstar : HasPropertyStar G d)
    (β : unitInterval) {S : Finset V} (hS : S.Nonempty) {c M : ℝ} (hc0 : 0 ≤ c) (hcM : c ≤ M)
    (hsum : ∑ v ∈ minDegVerts G d,
      (1 - (β : ℝ)) ^ d * (β : ℝ) ^ (G.edgeSet.ncard - d) *
        (((infectedSet (G.bondOpenGraph (starClosedCfg G v)) (S : Set V)).ncard : ℝ) -
          (Fintype.card V : ℝ)) =
      -c * (1 - (β : ℝ)) ^ d * (β : ℝ) ^ (G.edgeSet.ncard - d)) :
    |expectedInfected G β S - ((Fintype.card V : ℝ) - c * (1 - (β : ℝ)) ^ d)| ≤
      (M * (G.edgeSet.ncard : ℝ) +
        (Fintype.card V : ℝ) * (G.edgeSet.ncard.choose (d + 1) : ℝ)) * (1 - (β : ℝ)) ^ (d + 1) := by
  have hmain := expectedInfected_sub_card_eq_star_sum G hconn hstar β hS
  rw [hsum] at hmain
  have hγ0 : 0 ≤ 1 - (β : ℝ) := sub_nonneg.mpr β.2.2
  have hγ1 : 1 - (β : ℝ) ≤ 1 := by linarith [β.2.1]
  have hrew : 1 - (1 - (β : ℝ)) = (β : ℝ) := by ring
  have hpow_diff : |c * (1 - (β : ℝ)) ^ d -
      c * (1 - (β : ℝ)) ^ d * (β : ℝ) ^ (G.edgeSet.ncard - d)| ≤
      M * (G.edgeSet.ncard : ℝ) * (1 - (β : ℝ)) ^ (d + 1) := by
    have hle := abs_pow_mul_one_sub_pow_le hc0 hγ0 hγ1 d (G.edgeSet.ncard - d)
    rw [hrew] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right (mul_le_mul hcM
      (by exact_mod_cast Nat.sub_le G.edgeSet.ncard d) (Nat.cast_nonneg _) (hc0.trans hcM))
      (pow_nonneg hγ0 _))
  have hsplit : expectedInfected G β S - ((Fintype.card V : ℝ) - c * (1 - (β : ℝ)) ^ d) =
      (expectedInfected G β S - (Fintype.card V : ℝ) -
        (-c * (1 - (β : ℝ)) ^ d * (β : ℝ) ^ (G.edgeSet.ncard - d))) +
      (c * (1 - (β : ℝ)) ^ d - c * (1 - (β : ℝ)) ^ d * (β : ℝ) ^ (G.edgeSet.ncard - d)) := by
    ring
  rw [hsplit]
  calc
    |_ + _| ≤ |expectedInfected G β S - (Fintype.card V : ℝ) -
        (-c * (1 - (β : ℝ)) ^ d * (β : ℝ) ^ (G.edgeSet.ncard - d))| +
        |c * (1 - (β : ℝ)) ^ d - c * (1 - (β : ℝ)) ^ d * (β : ℝ) ^ (G.edgeSet.ncard - d)| :=
      abs_add_le _ _
    _ ≤ (Fintype.card V : ℝ) * (G.edgeSet.ncard.choose (d + 1) : ℝ) * (1 - (β : ℝ)) ^ (d + 1) +
          M * (G.edgeSet.ncard : ℝ) * (1 - (β : ℝ)) ^ (d + 1) := add_le_add hmain hpow_diff
    _ = (M * (G.edgeSet.ncard : ℝ) +
          (Fintype.card V : ℝ) * (G.edgeSet.ncard.choose (d + 1) : ℝ)) *
          (1 - (β : ℝ)) ^ (d + 1) := by ring

/-- Explicit error bound for the large-$\beta$ expansion of `expectedInfected G β S` under
`HasPropertyStar G d`, for every seed set $S$ with $|S| \ge 2$. -/
theorem abs_expectedInfected_sub_largeBeta_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hconn : G.Connected) {d : ℕ} (hstar : HasPropertyStar G d)
    (β : unitInterval) {S : Finset V} (hS : 2 ≤ S.card) :
    |expectedInfected G β S -
        ((Fintype.card V : ℝ) - ((minDegVerts G d \ S).card : ℝ) * (1 - (β : ℝ)) ^ d)| ≤
      (Fintype.card V : ℝ) *
        ((G.edgeSet.ncard : ℝ) + (G.edgeSet.ncard.choose (d + 1) : ℝ)) *
        (1 - (β : ℝ)) ^ (d + 1) := by
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hsum_v : ∑ v ∈ minDegVerts G d,
      (1 - (β : ℝ)) ^ d * (β : ℝ) ^ (G.edgeSet.ncard - d) *
        (((infectedSet (G.bondOpenGraph (starClosedCfg G v)) (S : Set V)).ncard : ℝ) -
          (Fintype.card V : ℝ)) =
      -((minDegVerts G d \ S).card : ℝ) * (1 - (β : ℝ)) ^ d *
        (β : ℝ) ^ (G.edgeSet.ncard - d) := by
    have hterm : ∀ v ∈ minDegVerts G d,
        (((infectedSet (G.bondOpenGraph (starClosedCfg G v)) (S : Set V)).ncard : ℝ) -
          (Fintype.card V : ℝ)) = -(if v ∉ S then (1 : ℝ) else 0) := by
      intro v hv
      rw [mem_minDegVerts G] at hv
      have hSc : ((S : Set V) ∩ ({v}ᶜ : Set V)).Nonempty := by
        obtain ⟨u, huS, huv⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) v
        exact ⟨u, huS, huv⟩
      rw [infectedSet_eq_compl_union_of_star_closed G hconn hstar hv
        (starClosedCfg_eq_false_iff G v) hSc]
      by_cases hvS : v ∈ S
      · have huniv : ({v}ᶜ : Set V) ∪ (S : Set V) = Set.univ := by
          ext w; by_cases h : w = v <;> simp [h, hvS]
        simp only [huniv, Set.ncard_univ, Nat.card_eq_fintype_card, hvS, not_true_eq_false,
          ↓reduceIte, sub_self, neg_zero]
      · have hcompl : ({v}ᶜ : Set V) ∪ (S : Set V) = ({v}ᶜ : Set V) :=
          Set.union_eq_left.mpr fun w hw hmem ↦ hvS ((Set.mem_singleton_iff.mp hmem) ▸ hw)
        have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
        simp only [hcompl, ncard_compl_singleton, Nat.cast_sub hpos, Nat.cast_one, hvS,
          not_false_eq_true, ↓reduceIte]
        ring
    have hsdiff : (∑ v ∈ minDegVerts G d, if v ∉ S then (1 : ℝ) else 0) =
        ((minDegVerts G d \ S).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
        show (minDegVerts G d).filter (· ∉ S) = minDegVerts G d \ S from by
          ext v; simp [Finset.mem_sdiff]]
    rw [Finset.sum_congr rfl fun v hv ↦ by rw [hterm v hv]]
    simp_rw [mul_neg, Finset.sum_neg_distrib, ← Finset.mul_sum, hsdiff]
    ring
  refine (abs_expectedInfected_sub_largeBeta_of_coeff G hconn hstar β hSne
    (M := (Fintype.card V : ℝ)) (Nat.cast_nonneg _) (by exact_mod_cast Finset.card_le_univ _)
    hsum_v).trans_eq (by ring)

/-- Asymptotic large-$\beta$ expansion of `expectedInfected G β S` under `HasPropertyStar G d` for
$|S| \ge 2$:
$\mathbb{E}_\beta(|G^\beta(S)|) = |V| - |Y \setminus S|(1 - \beta)^d + O((1 - \beta)^{d+1})$
as $\beta \to 1$. -/
theorem expectedInfected_sub_largeBeta_isBigO {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hconn : G.Connected) {d : ℕ} (hstar : HasPropertyStar G d)
    {S : Finset V} (hS : 2 ≤ S.card) :
    (fun β : unitInterval ↦
        expectedInfected G β S -
          ((Fintype.card V : ℝ) - ((minDegVerts G d \ S).card : ℝ) * (1 - (β : ℝ)) ^ d))
      =O[𝓝 (1 : unitInterval)] (fun β : unitInterval ↦ (1 - (β : ℝ)) ^ (d + 1)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨(Fintype.card V : ℝ) *
      ((G.edgeSet.ncard : ℝ) + (G.edgeSet.ncard.choose (d + 1) : ℝ)),
    Filter.Eventually.of_forall fun β ↦ ?_⟩
  simp only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr β.2.2) _)]
  exact abs_expectedInfected_sub_largeBeta_le G hconn hstar β hS

/-- Explicit error bound for the large-$\beta$ expansion of a singleton seed `{v₀}` under
`HasPropertyStar G d`. -/
theorem abs_expectedInfected_sub_largeBeta_singleton_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hconn : G.Connected) {d : ℕ} (hstar : HasPropertyStar G d)
    (β : unitInterval) (v₀ : V) :
    |expectedInfected G β {v₀} -
        ((Fintype.card V : ℝ) -
          (((minDegVerts G d \ {v₀}).card : ℝ) +
            if (G.neighborSet v₀).ncard = d then (Fintype.card V : ℝ) - 1 else 0) *
            (1 - (β : ℝ)) ^ d)| ≤
      (Fintype.card V : ℝ) *
        (2 * (G.edgeSet.ncard : ℝ) + (G.edgeSet.ncard.choose (d + 1) : ℝ)) *
        (1 - (β : ℝ)) ^ (d + 1) := by
  let c₀ : ℝ := ((minDegVerts G d \ {v₀}).card : ℝ) +
    if (G.neighborSet v₀).ncard = d then (Fintype.card V : ℝ) - 1 else 0
  have hsum_v : ∑ v ∈ minDegVerts G d,
      (1 - (β : ℝ)) ^ d * (β : ℝ) ^ (G.edgeSet.ncard - d) *
        (((infectedSet (G.bondOpenGraph (starClosedCfg G v)) ({v₀} : Finset V)).ncard : ℝ) -
          (Fintype.card V : ℝ)) =
      -c₀ * (1 - (β : ℝ)) ^ d * (β : ℝ) ^ (G.edgeSet.ncard - d) := by
    have hterm : ∀ v ∈ minDegVerts G d,
        (((infectedSet (G.bondOpenGraph (starClosedCfg G v)) ({v₀} : Finset V)).ncard : ℝ) -
          (Fintype.card V : ℝ)) = -(if v = v₀ then (Fintype.card V : ℝ) - 1 else 1) := by
      intro v hv
      rw [mem_minDegVerts G] at hv
      by_cases hvv₀ : v = v₀
      · subst hvv₀
        simp only [↓reduceIte, Finset.coe_singleton,
          infectedSet_singleton_eq_singleton_of_star_closed G (starClosedCfg_eq_false_iff G v),
          Set.ncard_singleton, Nat.cast_one]
        ring
      · have hSc : (({v₀} : Set V) ∩ ({v}ᶜ : Set V)).Nonempty := ⟨v₀, rfl, Ne.symm hvv₀⟩
        have hcompl : ({v}ᶜ : Set V) ∪ ({v₀} : Set V) = ({v}ᶜ : Set V) :=
          Set.union_eq_left.mpr fun w hw hmem ↦
            hvv₀ ((Set.mem_singleton_iff.mp hmem).symm.trans (Set.mem_singleton_iff.mp hw))
        have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hconn.nonempty
        simp only [hvv₀, ↓reduceIte, Finset.coe_singleton,
          infectedSet_eq_compl_union_of_star_closed G hconn hstar hv
            (starClosedCfg_eq_false_iff G v) hSc,
          hcompl, ncard_compl_singleton, Nat.cast_sub hpos, Nat.cast_one]
        ring
    have hsum_coeff : ∑ v ∈ minDegVerts G d,
        (if v = v₀ then (Fintype.card V : ℝ) - 1 else 1) = c₀ := by
      have hite : ∀ v : V, (if v = v₀ then (Fintype.card V : ℝ) - 1 else 1) =
          (if v ≠ v₀ then (1 : ℝ) else 0) +
            (if v = v₀ then (Fintype.card V : ℝ) - 1 else 0) := fun v ↦ by
        by_cases h : v = v₀ <;> simp [h]
      simp_rw [hite, Finset.sum_add_distrib]
      have hp1 : (∑ v ∈ minDegVerts G d, if v ≠ v₀ then (1 : ℝ) else 0) =
          ((minDegVerts G d \ {v₀}).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
          show (minDegVerts G d).filter (· ≠ v₀) = minDegVerts G d \ {v₀} from by
            ext v; simp [Finset.mem_sdiff]]
      have hp2 : (∑ v ∈ minDegVerts G d, if v = v₀ then (Fintype.card V : ℝ) - 1 else 0) =
          if (G.neighborSet v₀).ncard = d then (Fintype.card V : ℝ) - 1 else 0 := by
        rw [Finset.sum_ite_eq']
        simp [mem_minDegVerts G]
      rw [hp1, hp2]
    rw [Finset.sum_congr rfl fun v hv ↦ by rw [hterm v hv]]
    simp_rw [mul_neg, Finset.sum_neg_distrib, ← Finset.mul_sum, hsum_coeff]
    ring
  have hc0_nonneg : 0 ≤ c₀ := by
    have h1n : 1 ≤ (Fintype.card V : ℝ) := by
      exact_mod_cast (Fintype.card_pos_iff.mpr hconn.nonempty : 1 ≤ Fintype.card V)
    by_cases hdeg : (G.neighborSet v₀).ncard = d <;> simp only [c₀, hdeg, ↓reduceIte] <;>
      linarith [show (0 : ℝ) ≤ (minDegVerts G d \ {v₀}).card from Nat.cast_nonneg _]
  have hc0_le : c₀ ≤ 2 * (Fintype.card V : ℝ) := by
    have hcard_le : ((minDegVerts G d \ {v₀}).card : ℝ) ≤ Fintype.card V := by
      exact_mod_cast (Finset.card_le_univ (minDegVerts G d \ {v₀}))
    by_cases hdeg : (G.neighborSet v₀).ncard = d <;>
      simp only [c₀, hdeg, ↓reduceIte] <;> linarith
  refine (abs_expectedInfected_sub_largeBeta_of_coeff G hconn hstar β (Finset.singleton_nonempty v₀)
    (M := 2 * (Fintype.card V : ℝ)) hc0_nonneg hc0_le hsum_v).trans_eq (by ring)

end LargeBeta

end Papers.arxiv_2304_11971
