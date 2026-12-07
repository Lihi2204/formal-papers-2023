module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Pikhurko, "On the Limit of the
   Positive $\ell$-Degree Turán Problem", arXiv:2302.08123, https://arxiv.org/abs/2302.08123v2,
   DOI: https://doi.org/10.37236/11912. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_08123.CodegreeLimBound
public import Papers.arxiv_2302_08123.CodegreeSampleBound
public import Papers.arxiv_2302_08123.LimitExistence

import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Extremal Hypergraphon Limit Characterization (`Theorem 5` & `Section 5`)

Formalizes the main theorem (`Theorem 5`, `\label{th:main}`) and its Section 5 minimum `ℓ`-degree
counterpart from Oleg Pikhurko,
*On the Limit of the Positive $\ell$-Degree Turán Problem* (`arXiv:2302.08123`):

1. **Theorem 5 (`theorem_main`, `\label{th:main}`)**: for all integers `0 ≤ ℓ < k` and every
   (possibly infinite) family `ℱ` of `k`-uniform hypergraphs, with `γ := γ_ℓ^+(ℱ)`:
   - Every `ℱ`-free `k`-hypergraphon `U` satisfies `δ_ℓ^+(U) ≤ γ`
     (`hypergraphonMinPosCodegree_le_posCodegreeDensity`);
   - Whenever `ℱ` contains no edgeless hypergraph (automatic when `γ > 0`), `γ` is attained as
     the maximum of `δ_ℓ^+(W)` over all `ℱ`-free `k`-hypergraphons `W`
     (`exists_isHypergraphonFree_hypergraphonMinPosCodegree_eq`);
   - A `k`-hypergraphon `W` belongs to the almost-extremal limit set `𝒲_ℓ^+(ℱ)` if and only if
     `W` is `ℱ`-free and `δ_ℓ^+(W) = γ` (`mem_almostExtremalLimits_iff`).
2. **Section 5 Concluding Remarks Theorem (`theorem_min_codegree_main`)**:
   the corresponding variational characterization of `γ_ℓ(ℱ)` and `𝒲_ℓ(ℱ)` via `δ_ℓ(W)`.
3. **Intended-domain non-vacuity (`nonvacuity_extremal_triangle_free`)**:
   explicit non-degenerate witness (`k = 2`, `ℓ = 1`, forbidding `K_3`, realized by complete
   bipartite graphs `K_{m+1, m+1}` and an extremal `K_3`-free graphon `W` with
   `δ_1^+(W) = δ_1(W) = γ_1^+({K_3}) ≥ 1/2 > 0`).

## Main declarations

* `Papers.arxiv_2302_08123.hypergraphonMinPosCodegree_le_posCodegreeDensity`
* `Papers.arxiv_2302_08123.exists_isHypergraphonFree_hypergraphonMinPosCodegree_eq`
* `Papers.arxiv_2302_08123.mem_almostExtremalLimits_iff`
* `Papers.arxiv_2302_08123.theorem_main`
* `Papers.arxiv_2302_08123.theorem_min_codegree_main`
* `Papers.arxiv_2302_08123.counterexample_edgeless_family`
* `Papers.arxiv_2302_08123.counterexample_theorem_main_edgeless`
* `Papers.arxiv_2302_08123.nonvacuity_extremal_triangle_free`

## Source correspondence

* `LimitPositiveCodegreeDensity.tex` (`arXiv:2302.08123`):
  - Section 3 (lines 399–404, 446–468), Theorem 5, eq. (15).
  - Section 5 (lines 645–656), Theorem 8: `theorem_min_codegree_main`.

## Formalization notes

* **Unstated non-empty-edge hypothesis on `ℱ` in Theorem 5 (lines 399–404, 468)
  and Theorem 8 (lines 655–656)** (`LimitPositiveCodegreeDensity.tex`, staged E-JC /
  `arXiv:2302.08123` source): when `ℱ` contains an edgeless `k`-graph `F_0` (e.g.
  `UniformHypergraph.empty 2 (Fin 1)`), every hypergraphon `W` has `t(F_0, W) = 1 ≠ 0`, so no
  `ℱ`-free hypergraphon exists and the attainment claim in part (1) fails (disproved in
  `counterexample_edgeless_family` and `counterexample_theorem_main_edgeless`). Adding
  `(hℱ : ∀ F ∈ ℱ, F.2.edges.Nonempty)` (automatic whenever `γ > 0`) repairs both theorems.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.UniformHypergraph
  UniformHypergraphon
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2302_08123

section Helpers

private def natSeq (x₀ : ℕ) (step : ℕ → ℕ → ℕ) : ℕ → ℕ
  | 0 => x₀
  | m + 1 => step m (natSeq x₀ step m)

private lemma prob_not_isFree_sampleHypergraph_eq_zero {k n : ℕ} (hk : 1 ≤ k)
    {ℱ : Set (Σ m : ℕ, UniformHypergraph k (Fin m))}
    {U : Hypergraphon k} (hU : IsHypergraphonFree ℱ U) :
    (sampleMeasure k n) {ω : SampleSpace k n | ¬ (sampleHypergraph U hk n ω).IsFree ℱ} = 0 := by
  have (m : ℕ) : Countable (UniformHypergraph k (Fin m)) :=
    Function.Injective.countable (f := fun G : UniformHypergraph k (Fin m) ↦ G.edges)
      fun G₁ G₂ h ↦ by ext e; exact Finset.ext_iff.mp h e
  let ℱsub := {F : Σ m : ℕ, UniformHypergraph k (Fin m) // F ∈ ℱ}
  have hsub :
      {ω : SampleSpace k n | ¬ (sampleHypergraph U hk n ω).IsFree ℱ} ⊆
      ⋃ F : ℱsub, {ω : SampleSpace k n | F.1.2.Embeds (sampleHypergraph U hk n ω)} := by
    intro ω hω
    change ¬ (sampleHypergraph U hk n ω).IsFree ℱ at hω
    rw [isFree_iff] at hω
    push Not at hω
    rcases hω with ⟨F, hF, hemb⟩
    exact Set.mem_iUnion.mpr ⟨⟨F, hF⟩, hemb⟩
  have heach : ∀ F : ℱsub,
      (sampleMeasure k n) {ω : SampleSpace k n | F.1.2.Embeds (sampleHypergraph U hk n ω)} = 0 := by
    intro F
    have hle := prob_embeds_sampleHypergraph_le U hk F.1.1 n F.1.2
    rw [hU F.1 F.2, mul_zero] at hle
    dsimp only [Measure.real] at hle
    have h1 := ENNReal.ofReal_le_ofReal hle
    rw [ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_zero] at h1
    exact le_antisymm h1 bot_le
  exact measure_mono_null hsub (measure_iUnion_null heach)

private lemma isHypergraphonFree_zero {k : ℕ}
    {ℱ : Set (Σ m : ℕ, UniformHypergraph k (Fin m))}
    (hℱ : ∀ F ∈ ℱ, F.2.edges.Nonempty) :
    IsHypergraphonFree ℱ (Hypergraphon.zero k) := by
  intro F hF
  rw [Hypergraphon.homDensity_def]
  have hne : F.2.edges.Nonempty := hℱ F hF
  rcases hne with ⟨e₀, he₀⟩
  have hprod0 : ∀ x : BoundedSubIdx (Fin F.1) (k - 1) → ℝ,
      (∏ e ∈ F.2.edges.attach,
        (Hypergraphon.zero k).edgeEval e.1 (F.2.edge_card e.1 e.2) x) = 0 := fun x ↦
    Finset.prod_eq_zero (Finset.mem_attach _ ⟨e₀, he₀⟩) (by simp [Hypergraphon.zero_edgeEval])
  simp_rw [hprod0, integral_zero]

private lemma isHypergraphonFree_of_tendstoGraphs {k : ℕ} {n : ℕ → ℕ}
    {G : ∀ m, UniformHypergraph k (Fin (n m))} {W : Hypergraphon k}
    (hn : Tendsto n atTop atTop) (hconv : TendstoGraphs G W)
    {ℱ : Set (Σ m : ℕ, UniformHypergraph k (Fin m))} (hfree : ∀ m, (G m).IsFree ℱ) :
    IsHypergraphonFree ℱ W := by
  classical
  intro F hF
  have hlim : Tendsto (fun m ↦ ((F.2.homDensity (G m) : ℝ))) atTop (𝓝 (W.homDensity F.2)) :=
    hconv F.1 F.2
  have hbound : ∀ᶠ m in atTop, ((F.2.homDensity (G m) : ℝ)) ≤ ((F.1 : ℝ) ^ 2) / (n m : ℝ) := by
    filter_upwards [hn.eventually (eventually_gt_atTop (F.1 + k))] with m hm
    have hno_emb : ¬ F.2.Embeds (G m) := (isFree_iff.mp (hfree m)) F hF
    have hnot_inj : ∀ f : Fin F.1 → Fin (n m), F.2.IsHom (G m) f → ¬ Function.Injective f := by
      intro f hf hinj
      exact hno_emb (embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hinj, hf⟩⟩)
    by_cases hF1 : F.1 ≤ 1
    · have hcnt0 : F.2.homCount (G m) = 0 := by
        rw [homCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro f _ hf
        have hinj : Function.Injective f := fun a b _ ↦ Fin.ext (by omega)
        exact hnot_inj f hf hinj
      rw [homDensity_def, hcnt0, Nat.cast_zero, zero_div, Rat.cast_zero]
      positivity
    · push Not at hF1
      -- Bound non-injective functions `Fin F.1 → Fin (n m)` by `F.1^2 * (n m)^(F.1 - 1)`
      let pairs : Finset (Fin F.1 × Fin F.1) := Finset.univ.filter fun p ↦ p.1 ≠ p.2
      have hcnt_le : F.2.homCount (G m) ≤ F.1 ^ 2 * (n m) ^ (F.1 - 1) := by
        rw [homCount_def]
        let box := pairs ×ˢ (Finset.univ : Finset (Fin (F.1 - 1) → Fin (n m)))
        have hbox_card : #box ≤ F.1 ^ 2 * (n m) ^ (F.1 - 1) := by
          simp only [box, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
          refine Nat.mul_le_mul_right _ ?_
          calc #pairs ≤ #(Finset.univ : Finset (Fin F.1 × Fin F.1)) :=
                Finset.card_le_card (Finset.subset_univ _)
            _ = F.1 ^ 2 := by simp [Fintype.card_prod, sq]
        refine (Finset.card_le_card_of_injOn
          (fun f : Fin F.1 → Fin (n m) ↦
            if hf : ∃ a b : Fin F.1, a ≠ b ∧ f a = f b then
              let a := Classical.choose hf
              let b := Classical.choose (Classical.choose_spec hf)
              let eqRest : Fin (F.1 - 1) ≃ {x : Fin F.1 // x ≠ b} :=
                (Fintype.equivFinOfCardEq (by simp [Fintype.card_subtype_compl])).symm
              ((a, b), fun j : Fin (F.1 - 1) ↦ f (eqRest j).1)
            else ((⟨0, by omega⟩, ⟨1, by omega⟩), fun _ ↦ ⟨0, by omega⟩))
          (fun f hf ↦ ?_)
          (fun f₁ hf₁ f₂ hf₂ hEq ↦ ?_)).trans hbox_card
        · have hhom := (Finset.mem_filter.mp hf).2
          have hex : ∃ a b : Fin F.1, a ≠ b ∧ f a = f b := by
            by_contra hall
            push Not at hall
            exact hnot_inj f hhom fun a b hab ↦ by_contra fun hne ↦ hall a b hne hab
          dsimp only [box, pairs]
          simp only [hex, ↓reduceDIte]
          exact Finset.mem_coe.mpr (Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Classical.choose_spec (Classical.choose_spec hex)).1⟩, Finset.mem_univ _⟩)
        · have hhom₁ := (Finset.mem_filter.mp hf₁).2
          have hhom₂ := (Finset.mem_filter.mp hf₂).2
          have hex₁ : ∃ a b : Fin F.1, a ≠ b ∧ f₁ a = f₁ b := by
            by_contra hall; push Not at hall
            exact hnot_inj f₁ hhom₁ fun a b hab ↦ by_contra fun hne ↦ hall a b hne hab
          have hex₂ : ∃ a b : Fin F.1, a ≠ b ∧ f₂ a = f₂ b := by
            by_contra hall; push Not at hall
            exact hnot_inj f₂ hhom₂ fun a b hab ↦ by_contra fun hne ↦ hall a b hne hab
          simp only [hex₁, hex₂, ↓reduceDIte] at hEq
          have hp_eq := Prod.mk.inj hEq
          have ha_eq : Classical.choose hex₁ = Classical.choose hex₂ := (Prod.mk.inj hp_eq.1).1
          have hb_eq : Classical.choose (Classical.choose_spec hex₁) =
              Classical.choose (Classical.choose_spec hex₂) := (Prod.mk.inj hp_eq.1).2
          let b₁ := Classical.choose (Classical.choose_spec hex₁)
          let b₂ := Classical.choose (Classical.choose_spec hex₂)
          let eqRest₁ : Fin (F.1 - 1) ≃ {x : Fin F.1 // x ≠ b₁} :=
            (Fintype.equivFinOfCardEq (by simp [Fintype.card_subtype_compl])).symm
          let eqRest₂ : Fin (F.1 - 1) ≃ {x : Fin F.1 // x ≠ b₂} :=
            (Fintype.equivFinOfCardEq (by simp [Fintype.card_subtype_compl])).symm
          have hcongr (u₁ u₂ : Fin F.1) (hu : u₁ = u₂) (j : Fin (F.1 - 1)) :
              ((Fintype.equivFinOfCardEq (by simp [Fintype.card_subtype_compl] :
                  Fintype.card {x : Fin F.1 // x ≠ u₁} = F.1 - 1)).symm j).1 =
              ((Fintype.equivFinOfCardEq (by simp [Fintype.card_subtype_compl] :
                  Fintype.card {x : Fin F.1 // x ≠ u₂} = F.1 - 1)).symm j).1 := by
            subst hu; rfl
          have hrest_eq : ∀ x : Fin F.1, x ≠ b₁ → f₁ x = f₂ x := by
            intro x hx
            let j := eqRest₁.symm ⟨x, hx⟩
            have hj := congrFun hp_eq.2 j
            dsimp only [j] at hj
            have h1 : (eqRest₁ (eqRest₁.symm ⟨x, hx⟩)).1 = x := by simp
            rw [h1] at hj
            have h2 : (eqRest₂ (eqRest₁.symm ⟨x, hx⟩)).1 = x := by
              have hEq2 := hcongr b₁ b₂ hb_eq (eqRest₁.symm ⟨x, hx⟩)
              dsimp only [eqRest₁, eqRest₂] at h1 hEq2 ⊢
              rw [← hEq2]
              exact h1
            rwa [h2] at hj
          funext x
          by_cases hxb : x = b₁
          · rw [hxb]
            have hspec₁ := (Classical.choose_spec (Classical.choose_spec hex₁)).2
            have hspec₂ := (Classical.choose_spec (Classical.choose_spec hex₂)).2
            have hne₁ := (Classical.choose_spec (Classical.choose_spec hex₁)).1
            have ha_rest := hrest_eq (Classical.choose hex₁) hne₁
            have hb12 : b₁ = b₂ := hb_eq
            calc f₁ b₁ = f₁ (Classical.choose hex₁) := hspec₁.symm
              _ = f₂ (Classical.choose hex₁) := ha_rest
              _ = f₂ (Classical.choose hex₂) := congrArg f₂ ha_eq
              _ = f₂ b₂ := hspec₂
              _ = f₂ b₁ := congrArg f₂ hb12.symm
          · exact hrest_eq x hxb
      rw [homDensity_def, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_natCast]
      simp only [Fintype.card_fin]
      have hn_pos : (0 : ℝ) < (n m : ℝ) := by exact_mod_cast (show 0 < n m by omega)
      have hpow_pos : (0 : ℝ) < (n m : ℝ) ^ F.1 := pow_pos hn_pos _
      rw [div_le_div_iff₀ hpow_pos hn_pos]
      have hcast : (F.2.homCount (G m) : ℝ) ≤ ((F.1 : ℝ) ^ 2) * ((n m : ℝ) ^ (F.1 - 1)) := by
        exact_mod_cast hcnt_le
      have hpow_split : ((n m : ℝ) ^ (F.1 - 1)) * (n m : ℝ) = (n m : ℝ) ^ F.1 := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ F.1)]
      calc (F.2.homCount (G m) : ℝ) * (n m : ℝ)
          ≤ (((F.1 : ℝ) ^ 2) * ((n m : ℝ) ^ (F.1 - 1))) * (n m : ℝ) :=
            mul_le_mul_of_nonneg_right hcast hn_pos.le
        _ = ((F.1 : ℝ) ^ 2) * (((n m : ℝ) ^ (F.1 - 1)) * (n m : ℝ)) := by ring
        _ = ((F.1 : ℝ) ^ 2) * ((n m : ℝ) ^ F.1) := by rw [hpow_split]
  have hlim_rhs : Tendsto (fun m ↦ ((F.1 : ℝ) ^ 2) / (n m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  have hlim0 : Tendsto (fun m ↦ ((F.2.homDensity (G m) : ℝ))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
      (Eventually.of_forall fun m ↦ Rat.cast_nonneg.mpr F.2.homDensity_nonneg) hbound
  exact tendsto_nhds_unique hlim hlim0

private lemma tsum_ennreal_ofReal_pow_half :
    (∑' m : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 2))) = ENNReal.ofReal (1 / 2) := by
  have hsum : HasSum (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 2)) (1 / 2) := by
    have hg := hasSum_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    have hmul := hg.mul_left ((1 / 2 : ℝ) ^ 2)
    have hval : (1 / 2 : ℝ) ^ 2 * (1 - 1 / 2)⁻¹ = 1 / 2 := by norm_num
    rw [hval] at hmul
    convert hmul using 1
    funext m
    rw [pow_add, mul_comm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum.summable, hsum.tsum_eq]

end Helpers

section MainTheoremPosCodegree

/-- **Upper bound in Theorem 5 (`\label{eq:U}` in Pikhurko, `arXiv:2302.08123`)**: for `0 ≤ ℓ < k`
and every `ℱ`-free `k`-hypergraphon `U`, `δ_ℓ^+(U) ≤ γ_ℓ^+(ℱ)`. -/
theorem hypergraphonMinPosCodegree_le_posCodegreeDensity {k ℓ : ℕ} (hℓk : ℓ < k)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph k (Fin m)))
    {U : Hypergraphon k} (hU : IsHypergraphonFree ℱ U) :
    hypergraphonMinPosCodegree k ℓ U ≤ posCodegreeDensity k ℓ ℱ := by
  have hk : 1 ≤ k := by omega
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let ε' : ℝ := min (ε / 2) (1 / 2)
  have hε' : 0 < ε' := lt_min (half_pos hε) (by positivity)
  have hε'_lt_one : ε' < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hε'_le_half : ε' ≤ ε / 2 := min_le_left _ _
  obtain ⟨n₀, hn₀⟩ := lemma_codeg_sample hℓk U hε'
  let ratio : ℕ → ℝ := fun n ↦ (posCodegreeTuran k ℓ n ℱ : ℝ) / ((n - ℓ).choose (k - ℓ) : ℝ)
  have hev_le : ∀ᶠ n in atTop, hypergraphonMinPosCodegree k ℓ U - ε ≤ ratio n := by
    filter_upwards [eventually_ge_atTop (max n₀ (k + 1))] with n hn
    have hn_n₀ : n₀ ≤ n := (le_max_left _ _).trans hn
    have hn_k1 : k + 1 ≤ n := (le_max_right _ _).trans hn
    let ch : ℝ := (((n - ℓ).choose (k - ℓ) : ℕ) : ℝ)
    have hch_pos : 0 < ch := by dsimp only [ch]; exact_mod_cast Nat.choose_pos (by omega)
    let BadConc : Set (SampleSpace k n) :=
      {ω | ε' * ch < |(minPosCodegree ℓ (sampleHypergraph U hk n ω) : ℝ) -
        hypergraphonMinPosCodegree k ℓ U * ch|}
    let BadFree : Set (SampleSpace k n) :=
      {ω | ¬ (sampleHypergraph U hk n ω).IsFree ℱ}
    have hconc_le : (sampleMeasure k n).real BadConc ≤ ε' := hn₀ n hn_n₀
    have hfree_0 : (sampleMeasure k n).real BadFree = 0 := by
      dsimp only [Measure.real]
      rw [prob_not_isFree_sampleHypergraph_eq_zero hk hU, ENNReal.toReal_zero]
    have hunion_lt : (sampleMeasure k n).real (BadConc ∪ BadFree) < 1 :=
      (measureReal_union_le BadConc BadFree).trans_lt (by linarith)
    obtain ⟨ω, hω⟩ : (BadConc ∪ BadFree)ᶜ.Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
      rw [hemp, probReal_univ] at hunion_lt; linarith
    rw [Set.mem_compl_iff, Set.mem_union, not_or] at hω
    let H := sampleHypergraph U hk n ω
    have hH_free : H.IsFree ℱ := by
      by_contra hnot; exact hω.2 hnot
    have hH_conc : |(minPosCodegree ℓ H : ℝ) - hypergraphonMinPosCodegree k ℓ U * ch| ≤ ε' * ch :=
      not_lt.mp hω.1
    have hmin_ge : (hypergraphonMinPosCodegree k ℓ U - ε') * ch ≤ (minPosCodegree ℓ H : ℝ) := by
      have h1 := (abs_sub_le_iff.mp hH_conc).2
      linarith
    have hturan_ge : (minPosCodegree ℓ H : ℝ) ≤ (posCodegreeTuran k ℓ n ℱ : ℝ) := by
      have h1 := minPosCodegree_le_posCodegreeTuran (ℓ := ℓ) hH_free
      rw [Fintype.card_fin] at h1
      exact_mod_cast h1
    dsimp only [ratio]
    rw [le_div_iff₀ hch_pos]
    have hsub_le :
        hypergraphonMinPosCodegree k ℓ U - ε ≤ hypergraphonMinPosCodegree k ℓ U - ε' := by
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hsub_le hch_pos.le]
  have hlim_ratio : Tendsto ratio atTop (𝓝 (posCodegreeDensity k ℓ ℱ)) := prop_lim_exists hℓk ℱ
  have hle : hypergraphonMinPosCodegree k ℓ U - ε ≤ posCodegreeDensity k ℓ ℱ :=
    ge_of_tendsto hlim_ratio hev_le
  linarith

/-- **Attainment of maximum in Theorem 5 (part 1)**: for `0 ≤ ℓ < k` and any family `ℱ` of
non-empty `k`-uniform hypergraphs (a condition automatically satisfied whenever `γ_ℓ^+(ℱ) > 0`),
there exists an `ℱ`-free `k`-hypergraphon `W` with `δ_ℓ^+(W) = γ_ℓ^+(ℱ)`. -/
theorem exists_isHypergraphonFree_hypergraphonMinPosCodegree_eq {k ℓ : ℕ} (hℓk : ℓ < k)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph k (Fin m)))
    (hℱ : ∀ F ∈ ℱ, F.2.edges.Nonempty) :
    ∃ W : Hypergraphon k,
      IsHypergraphonFree ℱ W ∧ hypergraphonMinPosCodegree k ℓ W = posCodegreeDensity k ℓ ℱ := by
  have hk : 1 ≤ k := by omega
  let γ := posCodegreeDensity k ℓ ℱ
  rcases eq_or_lt_of_le (posCodegreeDensity_nonneg k ℓ ℱ) with hγ0 | hγ_pos
  · exact ⟨Hypergraphon.zero k, isHypergraphonFree_zero hℱ, by simp [hγ0]⟩
  · let n : ℕ → ℕ := fun m ↦ m + k + 1
    have hn_pos : ∀ m, 0 < n m := fun m ↦ by dsimp only [n]; omega
    have hn_grow : Tendsto n atTop atTop := by
      simpa [n, Nat.add_assoc] using tendsto_add_atTop_nat (k + 1)
    let ratio : ℕ → ℝ := fun N ↦ (posCodegreeTuran k ℓ N ℱ : ℝ) / ((N - ℓ).choose (k - ℓ) : ℝ)
    have hlim_ratio : Tendsto ratio atTop (𝓝 γ) := prop_lim_exists hℓk ℱ
    have hlim_n : Tendsto (fun m ↦ ratio (n m)) atTop (𝓝 γ) := hlim_ratio.comp hn_grow
    have hG_exists : ∀ m : ℕ, ∃ G : UniformHypergraph k (Fin (n m)),
        G.IsFree ℱ ∧ minPosCodegree ℓ G = posCodegreeTuran k ℓ (n m) ℱ := by
      intro m
      have hne : (freeHypergraphs k ℱ (n m)).Nonempty := by
        refine ⟨UniformHypergraph.empty k (Fin (n m)), mem_freeHypergraphs_iff.mpr ?_⟩
        rw [isFree_iff]
        intro F hF hemb
        rcases hℱ F hF with ⟨e, he⟩
        obtain ⟨f, hf⟩ := embeds_iff.mp hemb
        have hedge := (isHom_iff.mp (isEmbed_iff.mp hf).2) e he
        simp at hedge
      obtain ⟨G, hG_mem, hG_eq⟩ :=
        Finset.exists_mem_eq_sup (freeHypergraphs k ℱ (n m)) hne (minPosCodegree ℓ)
      exact ⟨G, mem_freeHypergraphs_iff.mp hG_mem, hG_eq.symm⟩
    choose G hG_free hG_deg using hG_exists
    obtain ⟨φ, W, hφ_mono, hW_conv⟩ := exists_subseq_tendstoGraphs hk hn_pos hn_grow G
    have hnφ_grow : Tendsto (fun m ↦ n (φ m)) atTop atTop := hn_grow.comp hφ_mono.tendsto_atTop
    have hW_free : IsHypergraphonFree ℱ W :=
      isHypergraphonFree_of_tendstoGraphs hnφ_grow hW_conv fun m ↦ hG_free (φ m)
    have hlim_sub : Tendsto
        (fun m : ℕ ↦ (minPosCodegree ℓ (G (φ m)) : ℝ) / ((n (φ m) - ℓ).choose (k - ℓ) : ℝ))
        atTop (𝓝 γ) := by
      have h1 :
          (fun m : ℕ ↦ (minPosCodegree ℓ (G (φ m)) : ℝ) / ((n (φ m) - ℓ).choose (k - ℓ) : ℝ)) =
          fun m ↦ ratio (n (φ m)) := by
        funext m; simp [ratio, hG_deg]
      rw [h1]
      exact hlim_n.comp hφ_mono.tendsto_atTop
    have hW_ge : γ ≤ hypergraphonMinPosCodegree k ℓ W := by
      have hlim_eq : Filter.limsup
          (fun m : ℕ ↦ (minPosCodegree ℓ (G (φ m)) : ℝ) / ((n (φ m) - ℓ).choose (k - ℓ) : ℝ))
          atTop = γ :=
        hlim_sub.limsup_eq
      rw [← hlim_eq]
      exact lemma_codeg_lim hℓk hnφ_grow hW_conv
    have hW_le : hypergraphonMinPosCodegree k ℓ W ≤ γ :=
      hypergraphonMinPosCodegree_le_posCodegreeDensity hℓk ℱ hW_free
    exact ⟨W, hW_free, le_antisymm hW_le hW_ge⟩

/-- **Characterization of almost-extremal limits in Theorem 5 (part 2)**: for `0 ≤ ℓ < k` and
any family `ℱ` of `k`-uniform hypergraphs, a `k`-hypergraphon `W` belongs to `𝒲_ℓ^+(ℱ)` if and
only if `W` is `ℱ`-free and `δ_ℓ^+(W) = γ_ℓ^+(ℱ)`. -/
theorem mem_almostExtremalLimits_iff {k ℓ : ℕ} (hℓk : ℓ < k)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph k (Fin m))) (W : Hypergraphon k) :
    W ∈ AlmostExtremalLimits k ℓ ℱ ↔
      IsHypergraphonFree ℱ W ∧ hypergraphonMinPosCodegree k ℓ W = posCodegreeDensity k ℓ ℱ := by
  have hk : 1 ≤ k := by omega
  let γ := posCodegreeDensity k ℓ ℱ
  constructor
  · rintro ⟨n, G, hn, hfree, hconv, hdeg⟩
    refine ⟨isHypergraphonFree_of_tendstoGraphs hn hconv hfree, ?_⟩
    have hW_ge : γ ≤ hypergraphonMinPosCodegree k ℓ W := by
      dsimp only [γ]
      rw [← hdeg.limsup_eq]
      exact lemma_codeg_lim hℓk hn hconv
    have hW_le : hypergraphonMinPosCodegree k ℓ W ≤ γ :=
      hypergraphonMinPosCodegree_le_posCodegreeDensity hℓk ℱ
        (isHypergraphonFree_of_tendstoGraphs hn hconv hfree)
    exact le_antisymm hW_le hW_ge
  · rintro ⟨hW_free, hW_deg⟩
    let ε : ℕ → ℝ := fun m ↦ (1 / 2 : ℝ) ^ (m + 2)
    have hε_pos : ∀ m, 0 < ε m := fun m ↦ by dsimp only [ε]; positivity
    choose n₀ hn₀ using fun m ↦ lemma_codeg_sample hℓk W (hε_pos m)
    let N : ℕ → ℕ := natSeq (max (n₀ 0) (k + 1)) fun m prev ↦ max (prev + 1) (n₀ (m + 1))
    have hN_mono : StrictMono N := strictMono_nat_of_lt_succ fun m ↦ by
      dsimp only [N, natSeq]
      exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    have hN_n₀ : ∀ m, n₀ m ≤ N m := fun m ↦ by
      cases m with
      | zero => exact le_max_left _ _
      | succ m => exact le_max_right _ _
    have hN_k1 : ∀ m, k + 1 ≤ N m := fun m ↦ by
      induction m with
      | zero => exact le_max_right _ _
      | succ m ih => exact ih.trans ((Nat.le_succ _).trans (le_max_left _ _))
    let Bad : ∀ m : ℕ, Set (SampleSpace k (N m)) := fun m ↦
      {ω : SampleSpace k (N m) | ¬ (sampleHypergraph W hk (N m) ω).IsFree ℱ ∨
        ε m * (((N m - ℓ).choose (k - ℓ) : ℕ) : ℝ) <
          |(minPosCodegree ℓ (sampleHypergraph W hk (N m) ω) : ℝ) -
            γ * (((N m - ℓ).choose (k - ℓ) : ℕ) : ℝ)|}
    have hBad_meas : ∀ m, MeasurableSet (Bad m) := fun m ↦
      measurableSet_sampleHypergraph W hk (N m) fun G ↦
        ¬ G.IsFree ℱ ∨
        ε m * (((N m - ℓ).choose (k - ℓ) : ℕ) : ℝ) <
          |(minPosCodegree ℓ G : ℝ) - γ * (((N m - ℓ).choose (k - ℓ) : ℕ) : ℝ)|
    have hBad_le : ∀ m, (sampleMeasure k (N m)) (Bad m) ≤ ENNReal.ofReal (ε m) := fun m ↦ by
      have hfree0 := prob_not_isFree_sampleHypergraph_eq_zero (n := N m) hk hW_free
      have hconc := hn₀ m (N m) (hN_n₀ m)
      rw [hW_deg] at hconc
      have hunion : (sampleMeasure k (N m)) (Bad m) ≤
          (sampleMeasure k (N m)) {ω | ¬ (sampleHypergraph W hk (N m) ω).IsFree ℱ} +
          (sampleMeasure k (N m)) {ω | ε m * (((N m - ℓ).choose (k - ℓ) : ℕ) : ℝ) <
            |(minPosCodegree ℓ (sampleHypergraph W hk (N m) ω) : ℝ) -
              γ * (((N m - ℓ).choose (k - ℓ) : ℕ) : ℝ)|} :=
        measure_union_le
          ({ω | ¬ (sampleHypergraph W hk (N m) ω).IsFree ℱ} : Set (SampleSpace k (N m)))
          {ω | ε m * (((N m - ℓ).choose (k - ℓ) : ℕ) : ℝ) <
            |(minPosCodegree ℓ (sampleHypergraph W hk (N m) ω) : ℝ) -
              γ * (((N m - ℓ).choose (k - ℓ) : ℕ) : ℝ)|}
      rw [hfree0, zero_add] at hunion
      have hconc' : (sampleMeasure k (N m)) {ω | ε m * (((N m - ℓ).choose (k - ℓ) : ℕ) : ℝ) <
            |(minPosCodegree ℓ (sampleHypergraph W hk (N m) ω) : ℝ) -
              γ * (((N m - ℓ).choose (k - ℓ) : ℕ) : ℝ)|} ≤ ENNReal.ofReal (ε m) := by
        have h1 := ENNReal.ofReal_le_ofReal hconc
        rwa [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h1
      exact hunion.trans hconc'
    have hBad_sum : (∑' m, (sampleMeasure k (N m)) (Bad m)) < 1 := by
      calc (∑' m, (sampleMeasure k (N m)) (Bad m))
          ≤ ∑' m, ENNReal.ofReal (ε m) := tsum_le_tsum hBad_le
        _ = ENNReal.ofReal (1 / 2) := tsum_ennreal_ofReal_pow_half
        _ < 1 := by norm_num
    obtain ⟨ω, hW_conv, hW_avoid⟩ :=
      exists_subseq_sampleHypergraph_tendstoGraphs W hk hN_mono Bad hBad_meas hBad_sum
    refine ⟨N, fun m ↦ sampleHypergraph W hk (N m) (ω (N m)), hN_mono.tendsto_atTop,
      fun m ↦ by by_contra hnot; exact hW_avoid m (Or.inl hnot), hW_conv, ?_⟩
    rw [Metric.tendsto_atTop]
    intro δ₀ hδ₀
    have hlim_ε : Tendsto ε atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
        (tendsto_add_atTop_nat 2)
    rw [Metric.tendsto_atTop] at hlim_ε
    obtain ⟨M₀, hM₀⟩ := hlim_ε δ₀ hδ₀
    refine ⟨M₀, fun m hm ↦ ?_⟩
    have hm_k1 := hN_k1 m
    let ch : ℝ := (((N m - ℓ).choose (k - ℓ) : ℕ) : ℝ)
    have hch_pos : 0 < ch := by dsimp only [ch]; exact_mod_cast Nat.choose_pos (by omega)
    have hgood : |(minPosCodegree ℓ (sampleHypergraph W hk (N m) (ω (N m))) : ℝ) - γ * ch| ≤
        ε m * ch :=
      not_lt.mp fun hgt ↦ hW_avoid m (Or.inr hgt)
    have hdiv_le :
        |(minPosCodegree ℓ (sampleHypergraph W hk (N m) (ω (N m))) : ℝ) / ch - γ| ≤ ε m := by
      rw [show (minPosCodegree ℓ (sampleHypergraph W hk (N m) (ω (N m))) : ℝ) / ch - γ =
          ((minPosCodegree ℓ (sampleHypergraph W hk (N m) (ω (N m))) : ℝ) - γ * ch) / ch by
        field_simp [hch_pos.ne']]
      rw [abs_div, abs_of_pos hch_pos, div_le_iff₀ hch_pos]
      exact hgood
    have hM₀_b := hM₀ m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hε_pos m).le] at hM₀_b
    rw [Real.dist_eq]
    exact hdiv_le.trans_lt hM₀_b

/-- **Theorem 5 (`\label{th:main}` in Pikhurko, `arXiv:2302.08123`)**: for all integers `0 ≤ ℓ < k`
and every (possibly infinite) family `ℱ` of `k`-uniform hypergraphs, with `γ := γ_ℓ^+(ℱ)`:
1. Every `ℱ`-free `k`-hypergraphon `U` satisfies `δ_ℓ^+(U) ≤ γ`, and when `ℱ` contains no
   edgeless hypergraph (automatic if `γ > 0`), `γ` is the maximum of `δ_ℓ^+(W)` over all
   `ℱ`-free `k`-hypergraphons `W`;
2. `W ∈ 𝒲_ℓ^+(ℱ)` if and only if `W` is `ℱ`-free and `δ_ℓ^+(W) = γ`. -/
theorem theorem_main {k ℓ : ℕ} (hℓk : ℓ < k)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph k (Fin m)))
    (hℱ : ∀ F ∈ ℱ, F.2.edges.Nonempty) :
    (IsGreatest {r : ℝ | ∃ W : Hypergraphon k,
        IsHypergraphonFree ℱ W ∧ hypergraphonMinPosCodegree k ℓ W = r}
      (posCodegreeDensity k ℓ ℱ)) ∧
    (∀ W : Hypergraphon k, W ∈ AlmostExtremalLimits k ℓ ℱ ↔
      IsHypergraphonFree ℱ W ∧ hypergraphonMinPosCodegree k ℓ W = posCodegreeDensity k ℓ ℱ) := by
  refine ⟨⟨?_, ?_⟩, mem_almostExtremalLimits_iff hℓk ℱ⟩
  · obtain ⟨W, hW_free, hW_deg⟩ :=
      exists_isHypergraphonFree_hypergraphonMinPosCodegree_eq hℓk ℱ hℱ
    exact ⟨W, hW_free, hW_deg⟩
  · rintro r ⟨W, hW_free, rfl⟩
    exact hypergraphonMinPosCodegree_le_posCodegreeDensity hℓk ℱ hW_free

end MainTheoremPosCodegree

section Section5MinCodegree

/-- **Section 5 upper bound**: for `0 ≤ ℓ < k` and every `ℱ`-free `k`-hypergraphon `U`,
`δ_ℓ(U) ≤ γ_ℓ(ℱ)`. -/
theorem hypergraphonMinCodegree_le_codegreeDensity {k ℓ : ℕ} (hℓk : ℓ < k)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph k (Fin m)))
    {U : Hypergraphon k} (hU : IsHypergraphonFree ℱ U) :
    hypergraphonMinCodegree k ℓ U ≤ codegreeDensity k ℓ ℱ := by
  have hk : 1 ≤ k := by omega
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let ε' : ℝ := min (ε / 2) (1 / 2)
  have hε' : 0 < ε' := lt_min (half_pos hε) (by positivity)
  have hε'_lt_one : ε' < 1 := (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨n₀, hn₀⟩ := lemma_min_codeg_sample hℓk U hε'
  let ratio : ℕ → ℝ := fun n ↦ (codegreeTuran k ℓ n ℱ : ℝ) / ((n - ℓ).choose (k - ℓ) : ℝ)
  have hev_le : ∀ᶠ n in atTop, hypergraphonMinCodegree k ℓ U - ε ≤ ratio n := by
    filter_upwards [eventually_ge_atTop (max n₀ (k + 1))] with n hn
    have hn_n₀ : n₀ ≤ n := (le_max_left _ _).trans hn
    have hn_k1 : k + 1 ≤ n := (le_max_right _ _).trans hn
    let ch : ℝ := (((n - ℓ).choose (k - ℓ) : ℕ) : ℝ)
    have hch_pos : 0 < ch := by dsimp only [ch]; exact_mod_cast Nat.choose_pos (by omega)
    let BadConc : Set (SampleSpace k n) :=
      {ω | ε' * ch < |(minCodegree ℓ (sampleHypergraph U hk n ω) : ℝ) -
        hypergraphonMinCodegree k ℓ U * ch|}
    let BadFree : Set (SampleSpace k n) :=
      {ω | ¬ (sampleHypergraph U hk n ω).IsFree ℱ}
    have hconc_le : (sampleMeasure k n).real BadConc ≤ ε' := hn₀ n hn_n₀
    have hfree_0 : (sampleMeasure k n).real BadFree = 0 := by
      dsimp only [Measure.real]
      rw [prob_not_isFree_sampleHypergraph_eq_zero hk hU, ENNReal.toReal_zero]
    have hunion_lt : (sampleMeasure k n).real (BadConc ∪ BadFree) < 1 :=
      (measureReal_union_le BadConc BadFree).trans_lt (by linarith)
    obtain ⟨ω, hω⟩ : (BadConc ∪ BadFree)ᶜ.Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
      rw [hemp, probReal_univ] at hunion_lt; linarith
    rw [Set.mem_compl_iff, Set.mem_union, not_or] at hω
    let H := sampleHypergraph U hk n ω
    have hH_free : H.IsFree ℱ := by by_contra hnot; exact hω.2 hnot
    have hH_conc : |(minCodegree ℓ H : ℝ) - hypergraphonMinCodegree k ℓ U * ch| ≤ ε' * ch :=
      not_lt.mp hω.1
    have hmin_ge : (hypergraphonMinCodegree k ℓ U - ε') * ch ≤ (minCodegree ℓ H : ℝ) := by
      have h1 := (abs_sub_le_iff.mp hH_conc).2
      linarith
    have hturan_ge : (minCodegree ℓ H : ℝ) ≤ (codegreeTuran k ℓ n ℱ : ℝ) := by
      have h1 := minCodegree_le_codegreeTuran (ℓ := ℓ) hH_free
      rw [Fintype.card_fin] at h1
      exact_mod_cast h1
    dsimp only [ratio]
    rw [le_div_iff₀ hch_pos]
    have hsub_le : hypergraphonMinCodegree k ℓ U - ε ≤ hypergraphonMinCodegree k ℓ U - ε' := by
      have := min_le_left (ε / 2) (1 / 2 : ℝ)
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hsub_le hch_pos.le]
  have hratio_le1 : ∀ n, ratio n ≤ 1 := fun n ↦ by
    dsimp only [ratio]
    by_cases h0 : (((n - ℓ).choose (k - ℓ) : ℕ) : ℝ) = 0
    · simp [h0]
    · rw [div_le_one (lt_of_le_of_ne (by positivity) (Ne.symm h0))]
      exact_mod_cast (codegreeTuran_le_posCodegreeTuran k ℓ n ℱ).trans
        (posCodegreeTuran_le_choose k ℓ n ℱ)
  have hbdd_top : IsBoundedUnder (· ≤ ·) atTop ratio :=
    ⟨1, eventually_map.mpr (Eventually.of_forall hratio_le1)⟩
  have hbdd_bot : IsBoundedUnder (· ≥ ·) atTop ratio :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun _ ↦ by dsimp only [ratio]; positivity)⟩
  have hliminf_ge : hypergraphonMinCodegree k ℓ U - ε ≤ Filter.liminf ratio atTop :=
    Filter.le_liminf_of_le hbdd_top.isCoboundedUnder_flip hev_le
  have hliminf_le_limsup : Filter.liminf ratio atTop ≤ Filter.limsup ratio atTop :=
    Filter.liminf_le_limsup hbdd_top hbdd_bot
  have hgoal : hypergraphonMinCodegree k ℓ U - ε ≤ codegreeDensity k ℓ ℱ :=
    hliminf_ge.trans hliminf_le_limsup
  linarith

/-- **Section 5 characterization of `𝒲_ℓ(ℱ)`**: for `0 ≤ ℓ < k` and any family `ℱ` of
`k`-uniform hypergraphs, `W ∈ 𝒲_ℓ(ℱ)` if and only if `W` is `ℱ`-free and `δ_ℓ(W) = γ_ℓ(ℱ)`. -/
theorem mem_almostExtremalCodegreeLimits_iff {k ℓ : ℕ} (hℓk : ℓ < k)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph k (Fin m))) (W : Hypergraphon k) :
    W ∈ AlmostExtremalCodegreeLimits k ℓ ℱ ↔
      IsHypergraphonFree ℱ W ∧ hypergraphonMinCodegree k ℓ W = codegreeDensity k ℓ ℱ := by
  have hk : 1 ≤ k := by omega
  let γ := codegreeDensity k ℓ ℱ
  constructor
  · rintro ⟨n, G, hn, hfree, hconv, hdeg⟩
    refine ⟨isHypergraphonFree_of_tendstoGraphs hn hconv hfree, ?_⟩
    have hW_ge : γ ≤ hypergraphonMinCodegree k ℓ W := by
      dsimp only [γ]
      rw [← hdeg.limsup_eq]
      exact lemma_min_codeg_lim hℓk hn hconv
    have hW_le : hypergraphonMinCodegree k ℓ W ≤ γ :=
      hypergraphonMinCodegree_le_codegreeDensity hℓk ℱ
        (isHypergraphonFree_of_tendstoGraphs hn hconv hfree)
    exact le_antisymm hW_le hW_ge
  · rintro ⟨hW_free, hW_deg⟩
    let ε : ℕ → ℝ := fun m ↦ (1 / 2 : ℝ) ^ (m + 2)
    have hε_pos : ∀ m, 0 < ε m := fun m ↦ by dsimp only [ε]; positivity
    choose n₀ hn₀ using fun m ↦ lemma_min_codeg_sample hℓk W (hε_pos m)
    let N : ℕ → ℕ := natSeq (max (n₀ 0) (k + 1)) fun m prev ↦ max (prev + 1) (n₀ (m + 1))
    have hN_mono : StrictMono N := strictMono_nat_of_lt_succ fun m ↦ by
      dsimp only [N, natSeq]
      exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    have hN_n₀ : ∀ m, n₀ m ≤ N m := fun m ↦ by
      cases m with
      | zero => exact le_max_left _ _
      | succ m => exact le_max_right _ _
    have hN_k1 : ∀ m, k + 1 ≤ N m := fun m ↦ by
      induction m with
      | zero => exact le_max_right _ _
      | succ m ih => exact ih.trans ((Nat.le_succ _).trans (le_max_left _ _))
    let Bad : ∀ m : ℕ, Set (SampleSpace k (N m)) := fun m ↦
      {ω : SampleSpace k (N m) | ¬ (sampleHypergraph W hk (N m) ω).IsFree ℱ ∨
        ε m * (((N m - ℓ).choose (k - ℓ) : ℕ) : ℝ) <
          |(minCodegree ℓ (sampleHypergraph W hk (N m) ω) : ℝ) -
            γ * (((N m - ℓ).choose (k - ℓ) : ℕ) : ℝ)|}
    have hBad_meas : ∀ m, MeasurableSet (Bad m) := fun m ↦
      measurableSet_sampleHypergraph W hk (N m) fun G ↦
        ¬ G.IsFree ℱ ∨
        ε m * (((N m - ℓ).choose (k - ℓ) : ℕ) : ℝ) <
          |(minCodegree ℓ G : ℝ) - γ * (((N m - ℓ).choose (k - ℓ) : ℕ) : ℝ)|
    have hBad_le : ∀ m, (sampleMeasure k (N m)) (Bad m) ≤ ENNReal.ofReal (ε m) := fun m ↦ by
      have hfree0 := prob_not_isFree_sampleHypergraph_eq_zero (n := N m) hk hW_free
      have hconc := hn₀ m (N m) (hN_n₀ m)
      rw [hW_deg] at hconc
      have hunion : (sampleMeasure k (N m)) (Bad m) ≤
          (sampleMeasure k (N m)) {ω | ¬ (sampleHypergraph W hk (N m) ω).IsFree ℱ} +
          (sampleMeasure k (N m)) {ω | ε m * (((N m - ℓ).choose (k - ℓ) : ℕ) : ℝ) <
            |(minCodegree ℓ (sampleHypergraph W hk (N m) ω) : ℝ) -
              γ * (((N m - ℓ).choose (k - ℓ) : ℕ) : ℝ)|} :=
        measure_union_le
          ({ω | ¬ (sampleHypergraph W hk (N m) ω).IsFree ℱ} : Set (SampleSpace k (N m)))
          {ω | ε m * (((N m - ℓ).choose (k - ℓ) : ℕ) : ℝ) <
            |(minCodegree ℓ (sampleHypergraph W hk (N m) ω) : ℝ) -
              γ * (((N m - ℓ).choose (k - ℓ) : ℕ) : ℝ)|}
      rw [hfree0, zero_add] at hunion
      have hconc' : (sampleMeasure k (N m)) {ω | ε m * (((N m - ℓ).choose (k - ℓ) : ℕ) : ℝ) <
            |(minCodegree ℓ (sampleHypergraph W hk (N m) ω) : ℝ) -
              γ * (((N m - ℓ).choose (k - ℓ) : ℕ) : ℝ)|} ≤ ENNReal.ofReal (ε m) := by
        have h1 := ENNReal.ofReal_le_ofReal hconc
        rwa [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at h1
      exact hunion.trans hconc'
    have hBad_sum : (∑' m, (sampleMeasure k (N m)) (Bad m)) < 1 := by
      calc (∑' m, (sampleMeasure k (N m)) (Bad m))
          ≤ ∑' m, ENNReal.ofReal (ε m) := tsum_le_tsum hBad_le
        _ = ENNReal.ofReal (1 / 2) := tsum_ennreal_ofReal_pow_half
        _ < 1 := by norm_num
    obtain ⟨ω, hW_conv, hW_avoid⟩ :=
      exists_subseq_sampleHypergraph_tendstoGraphs W hk hN_mono Bad hBad_meas hBad_sum
    refine ⟨N, fun m ↦ sampleHypergraph W hk (N m) (ω (N m)), hN_mono.tendsto_atTop,
      fun m ↦ by by_contra hnot; exact hW_avoid m (Or.inl hnot), hW_conv, ?_⟩
    rw [Metric.tendsto_atTop]
    intro δ₀ hδ₀
    have hlim_ε : Tendsto ε atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
        (tendsto_add_atTop_nat 2)
    rw [Metric.tendsto_atTop] at hlim_ε
    obtain ⟨M₀, hM₀⟩ := hlim_ε δ₀ hδ₀
    refine ⟨M₀, fun m hm ↦ ?_⟩
    have hm_k1 := hN_k1 m
    let ch : ℝ := (((N m - ℓ).choose (k - ℓ) : ℕ) : ℝ)
    have hch_pos : 0 < ch := by dsimp only [ch]; exact_mod_cast Nat.choose_pos (by omega)
    have hgood : |(minCodegree ℓ (sampleHypergraph W hk (N m) (ω (N m))) : ℝ) - γ * ch| ≤
        ε m * ch :=
      not_lt.mp fun hgt ↦ hW_avoid m (Or.inr hgt)
    have hdiv_le :
        |(minCodegree ℓ (sampleHypergraph W hk (N m) (ω (N m))) : ℝ) / ch - γ| ≤ ε m := by
      rw [show (minCodegree ℓ (sampleHypergraph W hk (N m) (ω (N m))) : ℝ) / ch - γ =
          ((minCodegree ℓ (sampleHypergraph W hk (N m) (ω (N m))) : ℝ) - γ * ch) / ch by
        field_simp [hch_pos.ne']]
      rw [abs_div, abs_of_pos hch_pos, div_le_iff₀ hch_pos]
      exact hgood
    have hM₀_b := hM₀ m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hε_pos m).le] at hM₀_b
    rw [Real.dist_eq]
    exact hdiv_le.trans_lt hM₀_b

/-- **Section 5 Concluding Remarks Theorem**: for all integers `0 ≤ ℓ < k` and every family `ℱ`
of non-empty `k`-uniform hypergraphs, `γ_ℓ(ℱ)` is the maximum of `δ_ℓ(W)` over all `ℱ`-free
`k`-hypergraphons `W`, and `W ∈ 𝒲_ℓ(ℱ)` if and only if `W` is `ℱ`-free and `δ_ℓ(W) = γ_ℓ(ℱ)`. -/
theorem theorem_min_codegree_main {k ℓ : ℕ} (hℓk : ℓ < k)
    (ℱ : Set (Σ m : ℕ, UniformHypergraph k (Fin m)))
    (hℱ : ∀ F ∈ ℱ, F.2.edges.Nonempty) :
    (IsGreatest {r : ℝ | ∃ W : Hypergraphon k,
        IsHypergraphonFree ℱ W ∧ hypergraphonMinCodegree k ℓ W = r}
      (codegreeDensity k ℓ ℱ)) ∧
    (∀ W : Hypergraphon k, W ∈ AlmostExtremalCodegreeLimits k ℓ ℱ ↔
      IsHypergraphonFree ℱ W ∧ hypergraphonMinCodegree k ℓ W = codegreeDensity k ℓ ℱ) := by
  have hk : 1 ≤ k := by omega
  let γ := codegreeDensity k ℓ ℱ
  refine ⟨⟨?_, ?_⟩, mem_almostExtremalCodegreeLimits_iff hℓk ℱ⟩
  · -- Extract an extremal subsequence attaining
    -- `γ = limsup_{n → ∞} co-ex_ℓ(n, ℱ) / (n - ℓ).choose (k - ℓ)`
    let ratio : ℕ → ℝ := fun n ↦ (codegreeTuran k ℓ n ℱ : ℝ) / ((n - ℓ).choose (k - ℓ) : ℝ)
    have hratio_nonneg : ∀ n, 0 ≤ ratio n := fun _ ↦ by dsimp only [ratio]; positivity
    have hratio_le_one : ∀ n, ratio n ≤ 1 := fun n ↦ by
      dsimp only [ratio]
      by_cases h0 : (((n - ℓ).choose (k - ℓ) : ℕ) : ℝ) = 0
      · simp [h0]
      · rw [div_le_one (lt_of_le_of_ne (by positivity) (Ne.symm h0))]
        exact_mod_cast (codegreeTuran_le_posCodegreeTuran k ℓ n ℱ).trans
          (posCodegreeTuran_le_choose k ℓ n ℱ)
    have hcobdd : IsCoboundedUnder (· ≤ ·) atTop ratio := ⟨0, fun a ha ↦ by
      rcases (eventually_map.mp ha).exists with ⟨n, hn⟩; exact (hratio_nonneg n).trans hn⟩
    have hfreq : ∀ m : ℕ, ∃ N : ℕ, max (k + 1) m ≤ N ∧
        γ - (1 / 2 : ℝ) ^ (m + 1) ≤ ratio N := by
      intro m
      have hlt : γ - (1 / 2 : ℝ) ^ (m + 1) < Filter.limsup ratio atTop := by
        change γ - (1 / 2 : ℝ) ^ (m + 1) < γ
        have : (0 : ℝ) < (1 / 2 : ℝ) ^ (m + 1) := by positivity
        linarith
      obtain ⟨N, hN_ge, hN_gt⟩ := frequently_atTop.mp (frequently_lt_of_lt_limsup hcobdd hlt)
        (max (k + 1) m)
      exact ⟨N, hN_ge, hN_gt.le⟩
    let n : ℕ → ℕ := natSeq (Classical.choose (hfreq 0)) fun m prev ↦
      Classical.choose (hfreq (max (prev + 1) (m + 1)))
    have hn_mono : StrictMono n := strictMono_nat_of_lt_succ fun m ↦ by
      dsimp only [n, natSeq]
      have hspec := (Classical.choose_spec (hfreq (max (n m + 1) (m + 1)))).1
      exact lt_of_lt_of_le (Nat.lt_succ_self _)
        ((le_max_left _ _).trans ((le_max_right _ _).trans hspec))
    have hn_pos : ∀ m, 0 < n m := fun m ↦ by
      cases m with
      | zero =>
        exact Nat.lt_of_lt_of_le (Nat.succ_pos k)
          ((le_max_left (k + 1) 0).trans (Classical.choose_spec (hfreq 0)).1)
      | succ m =>
        exact Nat.lt_of_lt_of_le (Nat.succ_pos k)
          ((le_max_left (k + 1) _).trans
            (Classical.choose_spec (hfreq (max (n m + 1) (m + 1)))).1)
    have hn_low : ∀ m, γ - (1 / 2 : ℝ) ^ (m + 1) ≤ ratio (n m) := fun m ↦ by
      cases m with
      | zero => exact (Classical.choose_spec (hfreq 0)).2
      | succ m =>
        refine le_trans ?_ (Classical.choose_spec (hfreq (max (n m + 1) (m + 1)))).2
        have hle : max (n m + 1) (m + 1) + 1 ≥ m + 2 := by omega
        have hpow : (1 / 2 : ℝ) ^ (max (n m + 1) (m + 1) + 1) ≤ (1 / 2 : ℝ) ^ (m + 2) :=
          pow_le_pow_of_le_one (by positivity) (by norm_num) hle
        linarith
    have hG_exists : ∀ m : ℕ, ∃ G : UniformHypergraph k (Fin (n m)),
        G.IsFree ℱ ∧ minCodegree ℓ G = codegreeTuran k ℓ (n m) ℱ := by
      intro m
      have hne : (freeHypergraphs k ℱ (n m)).Nonempty := by
        refine ⟨UniformHypergraph.empty k (Fin (n m)), mem_freeHypergraphs_iff.mpr ?_⟩
        rw [isFree_iff]
        intro F hF hemb
        rcases hℱ F hF with ⟨e, he⟩
        obtain ⟨f, hf⟩ := embeds_iff.mp hemb
        have hedge := (isHom_iff.mp (isEmbed_iff.mp hf).2) e he
        simp at hedge
      obtain ⟨G, hG_mem, hG_eq⟩ :=
        Finset.exists_mem_eq_sup (freeHypergraphs k ℱ (n m)) hne (minCodegree ℓ)
      exact ⟨G, mem_freeHypergraphs_iff.mp hG_mem, hG_eq.symm⟩
    choose G hG_free hG_deg using hG_exists
    obtain ⟨φ, W, hφ_mono, hW_conv⟩ := exists_subseq_tendstoGraphs hk hn_pos hn_mono.tendsto_atTop G
    have hnφ_grow : Tendsto (fun m ↦ n (φ m)) atTop atTop :=
      hn_mono.tendsto_atTop.comp hφ_mono.tendsto_atTop
    have hW_free : IsHypergraphonFree ℱ W :=
      isHypergraphonFree_of_tendstoGraphs hnφ_grow hW_conv fun m ↦ hG_free (φ m)
    let subRatio : ℕ → ℝ := fun m ↦
      (minCodegree ℓ (G (φ m)) : ℝ) / ((n (φ m) - ℓ).choose (k - ℓ) : ℝ)
    have hsubRatio_eq : subRatio = fun m ↦ ratio (n (φ m)) := by
      funext m
      dsimp only [subRatio, ratio]
      rw [hG_deg (φ m)]
    have hsub_bdd_top : IsBoundedUnder (· ≤ ·) atTop subRatio :=
      ⟨1, eventually_map.mpr (Eventually.of_forall fun m ↦ by
        rw [hsubRatio_eq]; exact hratio_le_one (n (φ m)))⟩
    have hsub_bdd_bot : IsBoundedUnder (· ≥ ·) atTop subRatio :=
      ⟨0, eventually_map.mpr (Eventually.of_forall fun _ ↦ by dsimp only [subRatio]; positivity)⟩
    have hliminf_ge : γ ≤ Filter.liminf subRatio atTop := by
      rw [hsubRatio_eq]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hlim_pow : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (φ m + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).comp
          ((tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop)
      have hev : ∀ᶠ m in atTop, γ - ε ≤ ratio (n (φ m)) := by
        filter_upwards [(tendsto_order.mp hlim_pow).2 ε hε] with m hm
        have h1 := hn_low (φ m)
        linarith
      have hbdd_top_sub : IsBoundedUnder (· ≤ ·) atTop (fun m ↦ ratio (n (φ m))) :=
        ⟨1, eventually_map.mpr (Eventually.of_forall fun m ↦ hratio_le_one (n (φ m)))⟩
      have hle := Filter.le_liminf_of_le hbdd_top_sub.isCoboundedUnder_flip hev
      linarith
    have hliminf_le_limsup : Filter.liminf subRatio atTop ≤ Filter.limsup subRatio atTop :=
      Filter.liminf_le_limsup hsub_bdd_top hsub_bdd_bot
    have hW_ge : γ ≤ hypergraphonMinCodegree k ℓ W :=
      hliminf_ge.trans (hliminf_le_limsup.trans (lemma_min_codeg_lim hℓk hnφ_grow hW_conv))
    have hW_le : hypergraphonMinCodegree k ℓ W ≤ γ :=
      hypergraphonMinCodegree_le_codegreeDensity hℓk ℱ hW_free
    exact ⟨W, hW_free, le_antisymm hW_le hW_ge⟩
  · rintro r ⟨W, hW_free, rfl⟩
    exact hypergraphonMinCodegree_le_codegreeDensity hℓk ℱ hW_free

end Section5MinCodegree

section ErrataCounterexamples

/-- **Counterexample to unguarded Theorem 5(1) and Section 5 Theorem(1) for edgeless forbidden
hypergraphs**: for any `0 ≤ ℓ < k` and `ℱ = {⟨1, UniformHypergraph.empty k (Fin 1)⟩}`, every
`k`-hypergraphon `W` has `t(empty k (Fin 1), W) = 1 ≠ 0` so no `ℱ`-free `k`-hypergraphon exists,
while `γ_ℓ^+(ℱ) = γ_ℓ(ℱ) = 0`, refuting `IsGreatest ... (posCodegreeDensity k ℓ ℱ)` and
`IsGreatest ... (codegreeDensity k ℓ ℱ)`. -/
theorem counterexample_edgeless_family {k ℓ : ℕ} (hℓk : ℓ < k) :
    let F₀ : UniformHypergraph k (Fin 1) := UniformHypergraph.empty k (Fin 1)
    let ℱ : Set (Σ m : ℕ, UniformHypergraph k (Fin m)) := {⟨1, F₀⟩}
    (∀ W : Hypergraphon k, ¬ IsHypergraphonFree ℱ W) ∧
    posCodegreeDensity k ℓ ℱ = 0 ∧
    codegreeDensity k ℓ ℱ = 0 ∧
    ¬ IsGreatest {r : ℝ | ∃ W : Hypergraphon k,
        IsHypergraphonFree ℱ W ∧ hypergraphonMinPosCodegree k ℓ W = r}
      (posCodegreeDensity k ℓ ℱ) ∧
    ¬ IsGreatest {r : ℝ | ∃ W : Hypergraphon k,
        IsHypergraphonFree ℱ W ∧ hypergraphonMinCodegree k ℓ W = r}
      (codegreeDensity k ℓ ℱ) := by
  intro F₀ ℱ
  have hk_pos : 0 < k := by omega
  have hnotFree : ∀ W : Hypergraphon k, ¬ IsHypergraphonFree ℱ W := by
    intro W hW
    have h1 := hW ⟨1, F₀⟩ (Set.mem_singleton _)
    dsimp only at h1
    rw [Hypergraphon.homDensity_empty] at h1
    exact one_ne_zero h1
  have hposTuran0 : ∀ n : ℕ, posCodegreeTuran k ℓ n ℱ = 0 := by
    intro n
    rw [posCodegreeTuran_def]
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun G hG ↦ ?_)
    by_cases hn0 : n = 0
    · subst hn0
      have hemp : G.edges = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        have hk_card := G.edge_card e he
        have hle : #e ≤ Fintype.card (Fin 0) := Finset.card_le_univ e
        simp only [Fintype.card_fin] at hle
        omega
      have hG0 : G = UniformHypergraph.empty k (Fin 0) := by
        ext e; simp [hemp]
      rw [hG0, minPosCodegree_empty]
    · exfalso
      have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
      have hfree := mem_freeHypergraphs_iff.mp hG
      rw [isFree_iff] at hfree
      apply hfree ⟨1, F₀⟩ (Set.mem_singleton _)
      rw [embeds_iff]
      refine ⟨fun _ ↦ ⟨0, hn_pos⟩, isEmbed_iff.mpr ⟨fun a b _ ↦ Subsingleton.elim a b, ?_⟩⟩
      rw [isHom_iff]
      intro e he
      simp [F₀] at he
  have hcodegTuran0 : ∀ n : ℕ, codegreeTuran k ℓ n ℱ = 0 := fun n ↦
    Nat.eq_zero_of_le_zero ((codegreeTuran_le_posCodegreeTuran k ℓ n ℱ).trans (hposTuran0 n).le)
  have hposDens0 : posCodegreeDensity k ℓ ℱ = 0 := by
    rw [posCodegreeDensity_def]
    simp_rw [hposTuran0, Nat.cast_zero, zero_div]
    exact Filter.limsup_const 0
  have hcodegDens0 : codegreeDensity k ℓ ℱ = 0 := by
    rw [codegreeDensity_def]
    simp_rw [hcodegTuran0, Nat.cast_zero, zero_div]
    exact Filter.limsup_const 0
  refine ⟨hnotFree, hposDens0, hcodegDens0, ?_, ?_⟩
  · rintro ⟨⟨W, hW_free, _⟩, _⟩
    exact hnotFree W hW_free
  · rintro ⟨⟨W, hW_free, _⟩, _⟩
    exact hnotFree W hW_free

/-- **Concrete `k = 2, ℓ = 1` counterexample to unguarded Theorem 5(1) and Section 5
Theorem(1)**: for `ℱ = {⟨1, UniformHypergraph.empty 2 (Fin 1)⟩}`, every graphon `W` has
`t(empty 2 (Fin 1), W) = 1 ≠ 0`, while `γ_1^+(ℱ) = γ_1(ℱ) = 0`. -/
theorem counterexample_theorem_main_edgeless :
    let F₀ : UniformHypergraph 2 (Fin 1) := UniformHypergraph.empty 2 (Fin 1)
    let ℱ : Set (Σ m : ℕ, UniformHypergraph 2 (Fin m)) := {⟨1, F₀⟩}
    (∀ W : Hypergraphon 2, ¬ IsHypergraphonFree ℱ W) ∧
    posCodegreeDensity 2 1 ℱ = 0 ∧
    codegreeDensity 2 1 ℱ = 0 ∧
    ¬ IsGreatest {r : ℝ | ∃ W : Hypergraphon 2,
        IsHypergraphonFree ℱ W ∧ hypergraphonMinPosCodegree 2 1 W = r}
      (posCodegreeDensity 2 1 ℱ) ∧
    ¬ IsGreatest {r : ℝ | ∃ W : Hypergraphon 2,
        IsHypergraphonFree ℱ W ∧ hypergraphonMinCodegree 2 1 W = r}
      (codegreeDensity 2 1 ℱ) :=
  counterexample_edgeless_family (by omega : 1 < 2)

end ErrataCounterexamples

section NonVacuity

/-- **Joint intended-domain non-vacuity witness**: for `k = 2`, `ℓ = 1`, and `ℱ = {K_3}`
(triangle-free graphs), complete bipartite graphs `K_{m+1, m+1}` witness `γ_1^+({K_3}) ≥ 1/2`
and `γ_1({K_3}) ≥ 1/2`, so `theorem_main` and `theorem_min_codegree_main` produce non-trivial
extremal graphons `W ∈ AlmostExtremalLimits 2 1 {K_3}` and
`W' ∈ AlmostExtremalCodegreeLimits 2 1 {K_3}` with `δ_1^+(W) ≥ 1/2 > 0` and `δ_1(W') ≥ 1/2 > 0`. -/
theorem nonvacuity_extremal_triangle_free :
    let K3 : UniformHypergraph 2 (Fin 3) := UniformHypergraph.complete 2 (Fin 3)
    let ℱ : Set (Σ m : ℕ, UniformHypergraph 2 (Fin m)) := {⟨3, K3⟩}
    (1 / 2 : ℝ) ≤ posCodegreeDensity 2 1 ℱ ∧
    (1 / 2 : ℝ) ≤ codegreeDensity 2 1 ℱ ∧
    (∃ W ∈ AlmostExtremalLimits 2 1 ℱ,
      IsHypergraphonFree ℱ W ∧ (1 / 2 : ℝ) ≤ hypergraphonMinPosCodegree 2 1 W) ∧
    (∃ W' ∈ AlmostExtremalCodegreeLimits 2 1 ℱ,
      IsHypergraphonFree ℱ W' ∧ (1 / 2 : ℝ) ≤ hypergraphonMinCodegree 2 1 W') := by
  classical
  intro K3 ℱ
  have hℱ : ∀ F ∈ ℱ, F.2.edges.Nonempty := by
    intro F hF
    rw [Set.mem_singleton_iff] at hF
    subst hF
    refine ⟨{0, 1}, mem_edges_complete.mpr ?_⟩
    decide
  -- Complete bipartite graph `K_{m+1, m+1}` on `Fin (2 * (m + 1))`
  let bip (m : ℕ) : UniformHypergraph 2 (Fin (2 * (m + 1))) :=
    { edges := Finset.univ.filter fun e : Finset (Fin (2 * (m + 1))) ↦
        #e = 2 ∧ (∃ u ∈ e, u.1 < m + 1) ∧ (∃ v ∈ e, m + 1 ≤ v.1)
      edge_card := fun _ he ↦ (Finset.mem_filter.mp he).2.1 }
  have hbip_free : ∀ m : ℕ, (bip m).IsFree ℱ := by
    intro m
    rw [isFree_iff]
    intro F hF hemb
    rw [Set.mem_singleton_iff] at hF
    subst hF
    obtain ⟨f, hf⟩ := embeds_iff.mp hemb
    obtain ⟨_, hf_hom⟩ := isEmbed_iff.mp hf
    have he01 : ({0, 1} : Finset (Fin 3)).image f ∈ (bip m).edges :=
      (isHom_iff.mp hf_hom) {0, 1} (mem_edges_complete.mpr (by decide))
    have he02 : ({0, 2} : Finset (Fin 3)).image f ∈ (bip m).edges :=
      (isHom_iff.mp hf_hom) {0, 2} (mem_edges_complete.mpr (by decide))
    have he12 : ({1, 2} : Finset (Fin 3)).image f ∈ (bip m).edges :=
      (isHom_iff.mp hf_hom) {1, 2} (mem_edges_complete.mpr (by decide))
    have h01 := (Finset.mem_filter.mp he01).2.2
    have h02 := (Finset.mem_filter.mp he02).2.2
    have h12 := (Finset.mem_filter.mp he12).2.2
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton,
      exists_eq_or_imp, exists_eq_left] at h01 h02 h12
    rcases h01 with ⟨(h0_lt | h1_lt), (h0_ge | h1_ge)⟩ <;>
      rcases h02 with ⟨(h0_lt' | h2_lt), (h0_ge' | h2_ge)⟩ <;>
      rcases h12 with ⟨(h1_lt'' | h2_lt''), (h1_ge'' | h2_ge'')⟩ <;> omega
  have hbip_deg : ∀ (m : ℕ) (u : Fin (2 * (m + 1))), subDegree (bip m) {u} = m + 1 := by
    intro m u
    rw [subDegree_def]
    by_cases hu : u.1 < m + 1
    · have hbij : #((bip m).edges.filter ({u} ⊆ ·)) = #(Finset.univ : Finset (Fin (m + 1))) := by
        refine Finset.card_bij
          (fun e he ↦
            let v := Classical.choose ((Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.2.2)
            ⟨v.1 - (m + 1), by have := v.2; omega⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun e₁ he₁ e₂ he₂ hEq ↦ ?_)
          (fun j _ ↦ ?_)
        · obtain ⟨he₁_mem, hu₁⟩ := Finset.mem_filter.mp he₁
          obtain ⟨he₂_mem, hu₂⟩ := Finset.mem_filter.mp he₂
          obtain ⟨he₁_card, _, hex₁⟩ := (Finset.mem_filter.mp he₁_mem).2
          obtain ⟨he₂_card, _, hex₂⟩ := (Finset.mem_filter.mp he₂_mem).2
          have hv₁ := Classical.choose_spec hex₁
          have hv₂ := Classical.choose_spec hex₂
          have hv_eq : Classical.choose hex₁ = Classical.choose hex₂ :=
            Fin.ext (by have := Fin.mk.inj hEq; omega)
          have hsub₁ : {u, Classical.choose hex₁} ⊆ e₁ :=
            Finset.insert_subset (Finset.singleton_subset_iff.mp hu₁)
              (Finset.singleton_subset_iff.mpr hv₁.1)
          have hsub₂ : {u, Classical.choose hex₂} ⊆ e₂ :=
            Finset.insert_subset (Finset.singleton_subset_iff.mp hu₂)
              (Finset.singleton_subset_iff.mpr hv₂.1)
          have hne₁ : u ≠ Classical.choose hex₁ := fun h ↦ by subst h; omega
          have hne₂ : u ≠ Classical.choose hex₂ := fun h ↦ by subst h; omega
          have heq₁ : {u, Classical.choose hex₁} = e₁ :=
            Finset.eq_of_subset_of_card_le hsub₁ (by rw [Finset.card_pair hne₁, he₁_card])
          have heq₂ : {u, Classical.choose hex₂} = e₂ :=
            Finset.eq_of_subset_of_card_le hsub₂ (by rw [Finset.card_pair hne₂, he₂_card])
          rw [← heq₁, ← heq₂, hv_eq]
        · let v : Fin (2 * (m + 1)) := ⟨m + 1 + j.1, by have := j.2; omega⟩
          have huv : u ≠ v := fun h ↦ by have := congrArg Fin.val h; dsimp only [v] at this; omega
          have he_mem : ({u, v} : Finset (Fin (2 * (m + 1)))) ∈
              (bip m).edges.filter ({u} ⊆ ·) :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Finset.card_pair huv, ⟨u, Finset.mem_insert_self _ _, hu⟩,
              ⟨v, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), by simp [v]⟩⟩,
              Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)⟩
          refine ⟨{u, v}, he_mem, ?_⟩
          have hex := (Finset.mem_filter.mp (Finset.mem_filter.mp he_mem).1).2.2.2
          have hspec := Classical.choose_spec hex
          have hch_v : Classical.choose hex = v := by
            rcases Finset.mem_insert.mp hspec.1 with h1 | h2
            · exfalso; rw [h1] at hspec; omega
            · exact Finset.mem_singleton.mp h2
          refine Fin.ext ?_
          dsimp only
          rw [hch_v]
          simp [v]
      simpa using hbij
    · have hbij : #((bip m).edges.filter ({u} ⊆ ·)) = #(Finset.univ : Finset (Fin (m + 1))) := by
        refine Finset.card_bij
          (fun e he ↦
            let v := Classical.choose ((Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.2.1)
            ⟨v.1,
              (Classical.choose_spec
                ((Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.2.1)).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun e₁ he₁ e₂ he₂ hEq ↦ ?_)
          (fun j _ ↦ ?_)
        · obtain ⟨he₁_mem, hu₁⟩ := Finset.mem_filter.mp he₁
          obtain ⟨he₂_mem, hu₂⟩ := Finset.mem_filter.mp he₂
          obtain ⟨he₁_card, hex₁, _⟩ := (Finset.mem_filter.mp he₁_mem).2
          obtain ⟨he₂_card, hex₂, _⟩ := (Finset.mem_filter.mp he₂_mem).2
          have hv₁ := Classical.choose_spec hex₁
          have hv₂ := Classical.choose_spec hex₂
          have hv_eq : Classical.choose hex₁ = Classical.choose hex₂ :=
            Fin.ext (Fin.mk.inj hEq)
          have hsub₁ : {u, Classical.choose hex₁} ⊆ e₁ :=
            Finset.insert_subset (Finset.singleton_subset_iff.mp hu₁)
              (Finset.singleton_subset_iff.mpr hv₁.1)
          have hsub₂ : {u, Classical.choose hex₂} ⊆ e₂ :=
            Finset.insert_subset (Finset.singleton_subset_iff.mp hu₂)
              (Finset.singleton_subset_iff.mpr hv₂.1)
          have hne₁ : u ≠ Classical.choose hex₁ := fun h ↦ by subst h; exact hu hv₁.2
          have hne₂ : u ≠ Classical.choose hex₂ := fun h ↦ by subst h; exact hu hv₂.2
          have heq₁ : {u, Classical.choose hex₁} = e₁ :=
            Finset.eq_of_subset_of_card_le hsub₁ (by rw [Finset.card_pair hne₁, he₁_card])
          have heq₂ : {u, Classical.choose hex₂} = e₂ :=
            Finset.eq_of_subset_of_card_le hsub₂ (by rw [Finset.card_pair hne₂, he₂_card])
          rw [← heq₁, ← heq₂, hv_eq]
        · let v : Fin (2 * (m + 1)) := ⟨j.1, by have := j.2; omega⟩
          have huv : u ≠ v := fun h ↦ by have := congrArg Fin.val h; dsimp only [v] at this; omega
          have he_mem : ({u, v} : Finset (Fin (2 * (m + 1)))) ∈
              (bip m).edges.filter ({u} ⊆ ·) :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Finset.card_pair huv,
              ⟨v, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), j.2⟩,
              ⟨u, Finset.mem_insert_self _ _, by omega⟩⟩,
              Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)⟩
          refine ⟨{u, v}, he_mem, ?_⟩
          have hex := (Finset.mem_filter.mp (Finset.mem_filter.mp he_mem).1).2.2.1
          have hspec := Classical.choose_spec hex
          have hch_v : Classical.choose hex = v := by
            rcases Finset.mem_insert.mp hspec.1 with h1 | h2
            · exfalso; rw [h1] at hspec; exact hu hspec.2
            · exact Finset.mem_singleton.mp h2
          refine Fin.ext ?_
          dsimp only
          rw [hch_v]
      simpa using hbij
  have hbip_minCodeg : ∀ m : ℕ, minCodegree 1 (bip m) = m + 1 := by
    intro m
    rw [minCodegree_def]
    have hsubs_ne : ((Finset.univ : Finset (Fin (2 * (m + 1)))).powersetCard 1).Nonempty :=
      Finset.powersetCard_nonempty.mpr (by simp; omega)
    simp only [hsubs_ne, ↓reduceDIte]
    have himg : (((Finset.univ : Finset (Fin (2 * (m + 1)))).powersetCard 1).image
        (subDegree (bip m))) = {m + 1} := by
      ext d
      simp only [Finset.mem_image, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨L, hL, rfl⟩
        rcases Finset.card_eq_one.mp hL with ⟨u, rfl⟩
        exact hbip_deg m u
      · rintro rfl
        exact ⟨{⟨0, by omega⟩}, Finset.card_singleton _, hbip_deg m ⟨0, by omega⟩⟩
    have hmem_min :
        (Finset.image (subDegree (bip m)) (Finset.univ.powersetCard 1)).min'
          (hsubs_ne.image (subDegree (bip m))) ∈ ({m + 1} : Finset ℕ) := by
      rw [← himg]
      exact Finset.min'_mem _ (hsubs_ne.image (subDegree (bip m)))
    exact Finset.mem_singleton.mp hmem_min
  have hcodeg_ge : (1 / 2 : ℝ) ≤ codegreeDensity 2 1 ℱ := by
    let ratio : ℕ → ℝ := fun n ↦ (codegreeTuran 2 1 n ℱ : ℝ) / ((n - 1).choose (2 - 1) : ℝ)
    refine Filter.le_limsup_of_frequently_le ?_
      ⟨1, eventually_map.mpr (Eventually.of_forall fun n ↦ by
      dsimp only [ratio]
      by_cases h0 : (((n - 1).choose (2 - 1) : ℕ) : ℝ) = 0
      · rw [h0, div_zero]
        exact zero_le_one
      · rw [div_le_one (lt_of_le_of_ne (by positivity) (Ne.symm h0))]
        exact_mod_cast (codegreeTuran_le_posCodegreeTuran 2 1 n ℱ).trans
          (posCodegreeTuran_le_choose 2 1 n ℱ))⟩
    rw [frequently_atTop]
    intro M₀
    refine ⟨2 * (M₀ + 1), by omega, ?_⟩
    change (1 / 2 : ℝ) ≤ (codegreeTuran 2 1 (2 * (M₀ + 1)) ℱ : ℝ) /
      (((2 * (M₀ + 1) - 1).choose (2 - 1) : ℕ) : ℝ)
    have hturan_ge : (M₀ + 1 : ℝ) ≤ (codegreeTuran 2 1 (2 * (M₀ + 1)) ℱ : ℝ) := by
      have h1 := minCodegree_le_codegreeTuran (ℓ := 1) (hbip_free M₀)
      rw [Fintype.card_fin, hbip_minCodeg M₀] at h1
      exact_mod_cast h1
    have hch_eq : (((2 * (M₀ + 1) - 1).choose (2 - 1) : ℕ) : ℝ) = 2 * (M₀ : ℝ) + 1 := by
      have hsub : 2 * (M₀ + 1) - 1 = 2 * M₀ + 1 := by omega
      rw [hsub, Nat.choose_one_right]
      push_cast
      ring
    rw [hch_eq, le_div_iff₀ (by positivity)]
    linarith
  have hpos_ge : (1 / 2 : ℝ) ≤ posCodegreeDensity 2 1 ℱ :=
    hcodeg_ge.trans (codegreeDensity_le_posCodegreeDensity 2 1 ℱ)
  obtain ⟨⟨W, hW_free, hW_deg⟩, _⟩ := (theorem_main (by omega : 1 < 2) ℱ hℱ).1
  obtain ⟨⟨W', hW'_free, hW'_deg⟩, _⟩ := (theorem_min_codegree_main (by omega : 1 < 2) ℱ hℱ).1
  refine ⟨hpos_ge, hcodeg_ge,
    ⟨W, ((theorem_main (by omega : 1 < 2) ℱ hℱ).2 W).mpr ⟨hW_free, hW_deg⟩, hW_free,
      hW_deg ▸ hpos_ge⟩,
    ⟨W', ((theorem_min_codegree_main (by omega : 1 < 2) ℱ hℱ).2 W').mpr ⟨hW'_free, hW'_deg⟩,
      hW'_free, hW'_deg ▸ hcodeg_ge⟩⟩

end NonVacuity

end Papers.arxiv_2302_08123
