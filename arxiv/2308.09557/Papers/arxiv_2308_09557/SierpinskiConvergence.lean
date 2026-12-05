module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafał Filipów, Adam Kwela, "Spaces not
   distinguishing ideal pointwise and $\sigma$-uniform convergence", arXiv:2308.09557 (v1),
   https://arxiv.org/abs/2308.09557. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09557.UniformConvergence
public import PaperLib.SetTheory.Descriptive.SierpinskiTransfinite

import PaperLib.Topology.Baire.Lavrentiev
import Mathlib.MeasureTheory.Function.Egorov
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Section 6.1 of `arXiv:2308.09557v1`: Sierpiński Sets and Convergence Classes

This module formalizes Section 6.1 of Rafał Filipów and Adam Kwela, *Spaces not distinguishing ideal
pointwise and $\sigma$-uniform convergence* (`arXiv:2308.09557v1`, `paper.tex:1931-1969`) under
standard Lean axioms:

1. **Unconditional diagonalization for $\emptyset \otimes \mathrm{Fin}$ on Sierpiński sets**
   (elementary elimination of `[MR2270601 Theorem 5]` via Kuratowski--Lavrentiev
   $G_\delta$-extension, Egorov's theorem, Borel--Cantelli, and the null-countable property of
   Sierpiński sets): `Papers.arxiv_2308_09557.sierpinski_exists_botProdFinite_finPointwise`.
2. **Theorem 6.6(1)** (`thm:Sierpinski-set-not-distinguishes-convergence:item`,
   `paper.tex:1945, 1952-1966`): every Lebesgue Sierpiński set $S \subseteq \mathbb{R}$ belongs
   to $(\mathcal{I}\text{-p}, \mathcal{I}\text{-}\sigma\text{-u})$,
   $(\mathcal{I}\text{-p}, \mathcal{I}\text{-qn})$, and
   $(\mathcal{I}\text{-qn}, \mathcal{I}\text{-}\sigma\text{-u})$ for
   $\mathcal{I} = \emptyset \otimes \mathrm{Fin}$ (both directly on $\mathbb{N} \times \mathbb{N}$
   and transported to $\mathbb{N}$ along any bijection `e : ℕ × ℕ ≃ ℕ`).
3. **Theorem 6.6(2)** (`thm:Sierpinski-set-not-distinguishes-convergence:item-CH`,
   `paper.tex:1947, 1967-1968`): under `Cardinal.ContinuumHypothesis` (`CH`), there exists an
   uncountable subspace $S \subseteq \mathbb{R}$ of cardinality $\aleph_1$ belonging to all three
   classes for $\mathcal{I} = \emptyset \otimes \mathrm{Fin}$.

## Main declarations

- `Papers.arxiv_2308_09557.botProdFinite`,
  `Papers.arxiv_2308_09557.botProdFinite_def`,
  `Papers.arxiv_2308_09557.mem_botProdFinite_iff`,
  `Papers.arxiv_2308_09557.isFree_botProdFinite`
- `Papers.arxiv_2308_09557.sierpinski_exists_botProdFinite_finPointwise`,
  `Papers.arxiv_2308_09557.sierpinski_tendstoIdealSigmaUniform_of_tendstoIdealPointwise`
- `Papers.arxiv_2308_09557.thm_sierpinski_inConvClass_botProdFinite`,
  `Papers.arxiv_2308_09557.thm_sierpinski_inConvClass_mapEquiv_botProdFinite`
- `Papers.arxiv_2308_09557.thm_exists_uncountable_real_subspace_botProdFinite_of_ch`,
  `Papers.arxiv_2308_09557.thm_exists_uncountable_real_subspace_of_ch`

## Source correspondence

`paper.tex` (`arXiv:2308.09557v1`), Section 6.1
(`paper.tex:1931-1969`).
-/

public section

namespace Papers.arxiv_2308_09557

open PaperLib PaperLib.Descriptive Descriptive Filter Function MeasureTheory Order Set
open scoped Cardinal ENNReal Topology

/-! ### 1. The Ideal $\emptyset \otimes \mathrm{Fin}$ and `Order.Ideal.mapEquiv` Transport -/

section BotProdFiniteAndTransport

/-- The Fubini product ideal $\emptyset \otimes \mathrm{Fin}$ on $\mathbb{N} \times \mathbb{N}$
(`paper.tex:317, 325, 1942`). -/
def botProdFinite : Order.Ideal (Set (ℕ × ℕ)) :=
  Order.Ideal.fubiniProd (⊥ : Order.Ideal (Set ℕ)) (Order.Ideal.finite ℕ)

theorem botProdFinite_def :
    botProdFinite =
      Order.Ideal.fubiniProd (⊥ : Order.Ideal (Set ℕ)) (Order.Ideal.finite ℕ) := by
  rfl

@[simp, grind =]
theorem mem_botProdFinite_iff {A : Set (ℕ × ℕ)} :
    A ∈ botProdFinite ↔ ∀ n : ℕ, (Prod.mk n ⁻¹' A).Finite := by
  rw [botProdFinite_def, Order.Ideal.mem_bot_fubiniProd_left_iff]
  simp only [Order.Ideal.mem_finite]

/-- The ideal `botProdFinite` on `ℕ × ℕ` is free. -/
theorem isFree_botProdFinite : botProdFinite.IsFree :=
  Order.Ideal.isFree_bot_fubiniProd Order.Ideal.isFree_finite_nat

private theorem idealTendstoZero_mapEquiv_iff {α β : Type*} (e : α ≃ β)
    (I : Order.Ideal (Set α)) (a : β → ℝ) :
    IdealTendstoZero (Order.Ideal.mapEquiv e I) a ↔ IdealTendstoZero I (fun i ↦ a (e i)) := by
  simp only [idealTendstoZero_iff, Order.Ideal.mem_mapEquiv_iff]
  rfl

private theorem tendstoIdealPointwise_mapEquiv_iff {α β X : Type*} (e : α ≃ β)
    (I : Order.Ideal (Set α)) (f : β → X → ℝ) :
    TendstoIdealPointwise (Order.Ideal.mapEquiv e I) f ↔
      TendstoIdealPointwise I (fun i x ↦ f (e i) x) := by
  simp only [tendstoIdealPointwise_iff, Order.Ideal.mem_mapEquiv_iff]
  rfl

private theorem tendstoIdealUniformOn_mapEquiv_iff {α β X : Type*} (e : α ≃ β)
    (I : Order.Ideal (Set α)) (f : β → X → ℝ) (S : Set X) :
    TendstoIdealUniformOn (Order.Ideal.mapEquiv e I) f S ↔
      TendstoIdealUniformOn I (fun i x ↦ f (e i) x) S := by
  simp only [tendstoIdealUniformOn_iff, Order.Ideal.mem_mapEquiv_iff]
  rfl

private theorem tendstoIdealSigmaUniform_mapEquiv_iff {α β X : Type*} (e : α ≃ β)
    (I : Order.Ideal (Set α)) (f : β → X → ℝ) :
    TendstoIdealSigmaUniform (Order.Ideal.mapEquiv e I) f ↔
      TendstoIdealSigmaUniform I (fun i x ↦ f (e i) x) := by
  simp only [tendstoIdealSigmaUniform_def, tendstoIdealUniformOn_mapEquiv_iff]

private theorem tendstoIdealQuasiNormal_mapEquiv_iff {α β X : Type*} (e : α ≃ β)
    (I : Order.Ideal (Set α)) (f : β → X → ℝ) :
    TendstoIdealQuasiNormal (Order.Ideal.mapEquiv e I) f ↔
      TendstoIdealQuasiNormal I (fun i x ↦ f (e i) x) := by
  simp only [tendstoIdealQuasiNormal_iff]
  constructor
  · rintro ⟨ε, hpos, hlim, hdom⟩
    refine ⟨fun i ↦ ε (e i), fun i ↦ hpos (e i),
      (idealTendstoZero_mapEquiv_iff e I ε).mp hlim, fun x ↦ ?_⟩
    exact (Order.Ideal.mem_mapEquiv_iff).mp (hdom x)
  · rintro ⟨ε, hpos, hlim, hdom⟩
    refine ⟨fun j ↦ ε (e.symm j), fun j ↦ hpos (e.symm j), ?_, fun x ↦ ?_⟩
    · rw [idealTendstoZero_mapEquiv_iff]
      simpa using hlim
    · rw [Order.Ideal.mem_mapEquiv_iff]
      simpa using hdom x

end BotProdFiniteAndTransport

/-! ### 2. Measurability, Borel--Cantelli, and Diagonalization on Sierpiński Sets -/

section SierpinskiDiagonalization

private lemma measurableSet_tendsto_zero {α : Type*} [MeasurableSpace α]
    {F : ℕ → α → ℝ} (hF : ∀ m, Measurable (F m)) :
    MeasurableSet {x : α | Tendsto (fun m ↦ F m x) atTop (𝓝 0)} := by
  have heq : {x : α | Tendsto (fun m ↦ F m x) atTop (𝓝 0)} =
      ⋂ k : ℕ, ⋃ M : ℕ, ⋂ j : ℕ, {x : α | |F (M + j) x| < 1 / ((k : ℝ) + 1)} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
    constructor
    · intro hx k
      obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hx (1 / ((k : ℝ) + 1)) (by positivity)
      exact ⟨M, fun j ↦ by simpa [Real.dist_eq] using hM (M + j) (Nat.le_add_right M j)⟩
    · intro hx
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨M, hM⟩ := hx k
      refine ⟨M, fun m hm ↦ ?_⟩
      have hmj : M + (m - M) = m := Nat.add_sub_of_le hm
      have hlt := hM (m - M)
      rw [hmj] at hlt
      simpa [Real.dist_eq] using hlt.trans hk
  rw [heq]
  refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun M ↦ MeasurableSet.iInter fun j ↦ ?_
  exact measurableSet_lt ((continuous_abs.measurable.comp (hF (M + j)))) measurable_const

private lemma measure_iInter_iUnion_null_of_le_pow {t : ℕ → Set ℝ}
    (ht : ∀ n : ℕ, volume (t n) ≤ (2⁻¹ : ℝ≥0∞) ^ (n + 1)) :
    volume (⋂ k : ℕ, ⋃ j : ℕ, t (k + j)) = 0 := by
  have hle : ∀ k : ℕ, volume (⋂ k' : ℕ, ⋃ j : ℕ, t (k' + j)) ≤ (2⁻¹ : ℝ≥0∞) ^ k := by
    intro k
    calc
      volume (⋂ k' : ℕ, ⋃ j : ℕ, t (k' + j))
          ≤ volume (⋃ j : ℕ, t (k + j)) := measure_mono (iInter_subset _ k)
      _ ≤ ∑' j : ℕ, volume (t (k + j)) := measure_iUnion_le _
      _ ≤ ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + j + 1) := tsum_le_tsum fun j ↦ ht (k + j)
      _ = ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ (k + 1) * (2⁻¹ : ℝ≥0∞) ^ j := by
        refine tsum_congr fun j ↦ ?_
        rw [show k + j + 1 = (k + 1) + j by omega, pow_add]
      _ = (2⁻¹ : ℝ≥0∞) ^ (k + 1) * ∑' j : ℕ, (2⁻¹ : ℝ≥0∞) ^ j := ENNReal.tsum_mul_left
      _ = (2⁻¹ : ℝ≥0∞) ^ (k + 1) * 2 := by rw [ENNReal.tsum_geometric_two]
      _ = (2⁻¹ : ℝ≥0∞) ^ k := by
        rw [pow_succ, mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by simp), mul_one]
  have htend : Tendsto (fun k : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ k) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.inv_lt_one.mpr (by norm_num))
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto' htend hle)

private lemma exists_lavrentiev_extension_family {S : Set ℝ} {f : ℕ × ℕ → S → ℝ}
    (hcont : ∀ p : ℕ × ℕ, Continuous (f p)) :
    ∃ ghat : ℕ × ℕ → ℝ → ℝ,
      (∀ p : ℕ × ℕ, StronglyMeasurable (ghat p)) ∧
      (∀ p : ℕ × ℕ, ∀ x : S, ghat p x.1 = f p x) := by
  choose G hSG g hGgd _ hgcont hgeq using
    fun p : ℕ × ℕ ↦ (hcont p).exists_isGδ_subtype_extension (X := ℝ) (Y := ℝ) isClosed_closure.isGδ
  refine ⟨fun p ↦ Function.extend (Subtype.val : G p → ℝ) (g p) 0, fun p ↦ ?_, fun p x ↦ ?_⟩
  · exact (MeasurableEmbedding.subtype_coe (hGgd p).measurableSet).stronglyMeasurable_extend
      (hgcont p).stronglyMeasurable stronglyMeasurable_const
  · change Function.extend (Subtype.val : G p → ℝ) (g p) 0 (Subtype.val ⟨x.1, hSG p x.2⟩) = f p x
    rw [Subtype.coe_injective.extend_apply]
    exact hgeq p x

/-- **Elementary elimination of `[MR2270601 Theorem 5]` under standard Lean axioms for
$\emptyset \otimes \mathrm{Fin}$ on Sierpiński sets**: for any Lebesgue Sierpiński set
$S \subseteq \mathbb{R}$, every continuous function sequence $(f_p)_{p \in \mathbb{N} \times
\mathbb{N}}$ on $S$ converging $(\emptyset \otimes \mathrm{Fin})$-pointwise to zero admits an ideal
set $A \in \emptyset \otimes \mathrm{Fin}$ outside which $(f_p)_{p \notin A}$ converges
$\mathrm{Fin}$-pointwise to zero on $S$ (`paper.tex:1955-1956`). -/
theorem sierpinski_exists_botProdFinite_finPointwise {S : Set ℝ}
    (hS : IsSierpinskiSet volume S) {f : ℕ × ℕ → S → ℝ}
    (hcont : ∀ p : ℕ × ℕ, Continuous (f p)) (hf : TendstoIdealPointwise botProdFinite f) :
    ∃ A ∈ botProdFinite, ∀ x : S, ∀ ε : ℝ, 0 < ε →
      {p : ℕ × ℕ | p ∉ A ∧ |f p x| ≥ ε}.Finite := by
  have hcol : ∀ (x : S) (n : ℕ), Tendsto (fun m ↦ f (n, m) x) atTop (𝓝 0) := by
    intro x n
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hfin : {m : ℕ | |f (n, m) x| ≥ ε}.Finite :=
      (mem_botProdFinite_iff.mp (tendstoIdealPointwise_iff.mp hf x ε hε)) n
    obtain ⟨M, hM⟩ := hfin.bddAbove
    refine ⟨M + 1, fun m hm ↦ ?_⟩
    rw [Real.dist_eq, sub_zero]
    by_contra hnot
    have hmem : m ∈ {k : ℕ | |f (n, k) x| ≥ ε} := not_lt.mp hnot
    have := hM hmem
    omega
  obtain ⟨ghat, hghat_sm, hghat_eq⟩ := exists_lavrentiev_extension_family hcont
  let B : Set ℝ := {x : ℝ | ∀ n : ℕ, Tendsto (fun m ↦ ghat (n, m) x) atTop (𝓝 0)}
  have hB_eq : B = ⋂ n : ℕ, {x : ℝ | Tendsto (fun m ↦ ghat (n, m) x) atTop (𝓝 0)} := by
    ext x
    simp [B]
  have hB_meas : MeasurableSet B := by
    rw [hB_eq]
    exact MeasurableSet.iInter fun n ↦
      measurableSet_tendsto_zero fun m ↦ (hghat_sm (n, m)).measurable
  have hSB : ∀ x : S, x.1 ∈ B := fun x n ↦ by
    simpa only [hghat_eq] using hcol x n
  have hegorov : ∀ R n : ℕ, ∃ t ⊆ B ∩ Icc (-(R : ℝ)) R,
      MeasurableSet t ∧ volume t ≤ (2⁻¹ : ℝ≥0∞) ^ (n + 1) ∧
      TendstoUniformlyOn (fun m x ↦ ghat (n, m) x) 0 atTop
        ((B ∩ Icc (-(R : ℝ)) R) \ t) := by
    intro R n
    refine tendstoUniformlyOn_of_ae_tendsto (fun m ↦ hghat_sm (n, m)) stronglyMeasurable_const
      (hB_meas.inter measurableSet_Icc)
      (ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono inter_subset_right))
      (Filter.Eventually.of_forall fun x hx ↦ hx.1 n) ?_
    exact pos_iff_ne_zero.mpr (pow_ne_zero _ (by simp))
  choose t ht_sub _ ht_vol ht_unif using hegorov
  let N₁ : Set ℝ := ⋃ R : ℕ, ⋂ k : ℕ, ⋃ j : ℕ, t R (k + j)
  have hN₁_null : volume N₁ = 0 :=
    measure_iUnion_null fun R ↦ measure_iInter_iUnion_null_of_le_pow (ht_vol R)
  have hM₀ : ∀ R n : ℕ, ∃ M₀ : ℕ, ∀ m ≥ M₀,
      ∀ y ∈ (B ∩ Icc (-(R : ℝ)) R) \ t R n, |ghat (n, m) y| < 1 / ((n : ℝ) + 1) := by
    intro R n
    simpa [dist_zero_left] using
      (Metric.tendstoUniformlyOn_iff.mp (ht_unif R n) (1 / ((n : ℝ) + 1)) (by positivity))
  choose M₀ hM₀_spec using hM₀
  let M₁ : ℕ → ℕ := fun n ↦ (Finset.range (n + 1)).sup (fun R ↦ M₀ R n)
  let T₁ : Set S := {x : S | x.1 ∈ N₁}
  have hT₁_cnt : T₁.Countable := by
    have himg : Subtype.val '' T₁ ⊆ S ∩ N₁ := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x.2, hx⟩
    exact Set.countable_of_injective_of_countable_image Subtype.val_injective.injOn
      ((hS.inter_countable_of_measure_zero hN₁_null).mono himg)
  have hexM₂ : ∃ M₂ : ℕ → ℕ → ℕ, ∀ x : S, x.1 ∈ N₁ →
      ∃ k : ℕ, ∀ n m : ℕ, M₂ k n ≤ m → |f (n, m) x| < 1 / ((n : ℝ) + 1) := by
    rcases T₁.eq_empty_or_nonempty with hT₁_emp | hT₁_ne
    · refine ⟨fun _ _ ↦ 0, fun x hx ↦ ?_⟩
      have : x ∈ T₁ := hx
      rw [hT₁_emp] at this
      exact this.elim
    · have : Nonempty T₁ := hT₁_ne.coe_sort
      have : Countable T₁ := hT₁_cnt.to_subtype
      obtain ⟨u, hu⟩ := exists_surjective_nat T₁
      have hM₂_ex : ∀ k n : ℕ, ∃ M₂ : ℕ, ∀ m ≥ M₂,
          |f (n, m) (u k).1| < 1 / ((n : ℝ) + 1) := fun k n ↦ by
        simpa [Real.dist_eq] using
          Metric.tendsto_atTop.mp (hcol (u k).1 n) (1 / ((n : ℝ) + 1)) (by positivity)
      choose M₂ hM₂_spec using hM₂_ex
      refine ⟨M₂, fun x hx ↦ ?_⟩
      obtain ⟨k, hk⟩ := hu ⟨x, hx⟩
      have hux : (u k).1 = x := congrArg Subtype.val hk
      exact ⟨k, fun n m hm ↦ hux ▸ hM₂_spec k n m hm⟩
  obtain ⟨M₂, hM₂_spec⟩ := hexM₂
  let M : ℕ → ℕ := fun n ↦ max (M₁ n) ((Finset.range (n + 1)).sup (fun k ↦ M₂ k n))
  let A : Set (ℕ × ℕ) := {p : ℕ × ℕ | p.2 < M p.1}
  refine ⟨A, mem_botProdFinite_iff.mpr fun n ↦ Set.finite_lt_nat (M n), fun x ε hε ↦ ?_⟩
  obtain ⟨Kε, hKε⟩ := exists_nat_one_div_lt hε
  have hbound : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ m ≥ M n, |f (n, m) x| < ε := by
    by_cases hxN : x.1 ∈ N₁
    · obtain ⟨k, hk⟩ := hM₂_spec x hxN
      refine ⟨max k Kε, fun n hn m hm ↦ ?_⟩
      have hkn : k ≤ n := (le_max_left k Kε).trans hn
      have hKn : Kε ≤ n := (le_max_right k Kε).trans hn
      have hM₂_le : M₂ k n ≤ M n := le_trans
        (Finset.le_sup (f := fun j ↦ M₂ j n) (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)))
        (le_max_right _ _)
      have hlt : |f (n, m) x| < 1 / ((n : ℝ) + 1) := hk n m (hM₂_le.trans hm)
      have hdiv : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((Kε : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hKn)
      linarith
    · obtain ⟨R₀, hR₀⟩ := exists_nat_ge |x.1|
      have hxIcc : x.1 ∈ Icc (-(R₀ : ℝ)) R₀ := abs_le.mp hR₀
      have hx_not : x.1 ∉ ⋂ k : ℕ, ⋃ j : ℕ, t R₀ (k + j) :=
        fun hmem ↦ hxN (mem_iUnion.mpr ⟨R₀, hmem⟩)
      simp only [mem_iInter, mem_iUnion, not_forall, not_exists] at hx_not
      obtain ⟨k₀, hk₀⟩ := hx_not
      refine ⟨max (max R₀ k₀) Kε, fun n hn m hm ↦ ?_⟩
      have hRn : R₀ ≤ n := (le_max_left R₀ k₀).trans ((le_max_left _ Kε).trans hn)
      have hkn : k₀ ≤ n := (le_max_right R₀ k₀).trans ((le_max_left _ Kε).trans hn)
      have hKn : Kε ≤ n := (le_max_right _ Kε).trans hn
      have hx_diff : x.1 ∈ (B ∩ Icc (-(R₀ : ℝ)) R₀) \ t R₀ n := by
        refine ⟨⟨hSB x, hxIcc⟩, ?_⟩
        have heq : k₀ + (n - k₀) = n := Nat.add_sub_of_le hkn
        simpa [heq] using hk₀ (n - k₀)
      have hM₀_le : M₀ R₀ n ≤ M n := le_trans
        (Finset.le_sup (f := fun R ↦ M₀ R n) (Finset.mem_range.mpr (Nat.lt_succ_of_le hRn)))
        (le_max_left _ _)
      have hlt : |ghat (n, m) x.1| < 1 / ((n : ℝ) + 1) :=
        hM₀_spec R₀ n m (hM₀_le.trans hm) x.1 hx_diff
      rw [hghat_eq] at hlt
      have hdiv : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((Kε : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hKn)
      linarith
  obtain ⟨n₀, hn₀⟩ := hbound
  have hsub : {p : ℕ × ℕ | p ∉ A ∧ |f p x| ≥ ε} ⊆
      ⋃ n ∈ Finset.range n₀, (Prod.mk n) '' {m : ℕ | |f (n, m) x| ≥ ε} := by
    rintro ⟨n, m⟩ ⟨hpA, hge⟩
    have hm : M n ≤ m := not_lt.mp hpA
    have hn_lt : n < n₀ := by
      by_contra hnot
      have hlt := hn₀ n (not_lt.mp hnot) m hm
      linarith
    exact mem_biUnion (Finset.mem_range.mpr hn_lt) ⟨m, hge, rfl⟩
  refine ((Finset.range n₀).finite_toSet.biUnion fun n _ ↦ ?_).subset hsub
  exact ((mem_botProdFinite_iff.mp (tendstoIdealPointwise_iff.mp hf x ε hε)) n).image _

/-- Every continuous function sequence on a Lebesgue Sierpiński set $S \subseteq \mathbb{R}$ that
converges $(\emptyset \otimes \mathrm{Fin})$-pointwise to zero also converges
$(\emptyset \otimes \mathrm{Fin})$-$\sigma$-uniformly to zero (`paper.tex:1952-1965`). -/
theorem sierpinski_tendstoIdealSigmaUniform_of_tendstoIdealPointwise {S : Set ℝ}
    (hS : IsSierpinskiSet volume S) {f : ℕ × ℕ → S → ℝ}
    (hcont : ∀ p : ℕ × ℕ, Continuous (f p)) (hf : TendstoIdealPointwise botProdFinite f) :
    TendstoIdealSigmaUniform botProdFinite f := by
  classical
  rcases S.eq_empty_or_nonempty with hS_emp | hS_ne
  · have : IsEmpty S := ⟨fun x ↦ (Set.mem_empty_iff_false x.1).mp (hS_emp ▸ x.2)⟩
    refine (tendstoIdealSigmaUniform_iff).mpr ⟨fun _ ↦ Set.univ, iUnion_const Set.univ, ?_⟩
    intro _ ε _
    have hemp : {p : ℕ × ℕ | ∃ x ∈ (Set.univ : Set S), |f p x| ≥ ε} = ∅ := by
      ext p
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists]
      intro x
      exact isEmptyElim x
    rw [hemp]
    exact botProdFinite.bot_mem
  · obtain ⟨A, hA_mem, hA_fin⟩ := sierpinski_exists_botProdFinite_finPointwise hS hcont hf
    obtain ⟨ghat, hghat_sm, hghat_eq⟩ := exists_lavrentiev_extension_family hcont
    let e : ℕ × ℕ ≃ ℕ := Nat.pairEquiv
    let hhat : ℕ → ℝ → ℝ := fun idx y ↦ if e.symm idx ∈ A then 0 else ghat (e.symm idx) y
    have hhhat_sm : ∀ idx : ℕ, StronglyMeasurable (hhat idx) := by
      intro idx
      dsimp only [hhat]
      split_ifs
      · exact stronglyMeasurable_const
      · exact hghat_sm (e.symm idx)
    let B' : Set ℝ := {y : ℝ | Tendsto (fun idx ↦ hhat idx y) atTop (𝓝 0)}
    have hB'_meas : MeasurableSet B' :=
      measurableSet_tendsto_zero fun idx ↦ (hhhat_sm idx).measurable
    have hSB' : ∀ x : S, x.1 ∈ B' := by
      intro x
      dsimp only [B', mem_ofPred_eq]
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hF_fin : (e '' {p : ℕ × ℕ | p ∉ A ∧ |f p x| ≥ ε}).Finite :=
        (hA_fin x ε hε).image e
      obtain ⟨N, hN⟩ := hF_fin.bddAbove
      refine ⟨N + 1, fun idx hidx ↦ ?_⟩
      rw [Real.dist_eq, sub_zero]
      by_contra hnot
      have hge : |hhat idx x.1| ≥ ε := not_lt.mp hnot
      have hnotA : e.symm idx ∉ A := by
        intro hmem
        have hzero : hhat idx x.1 = 0 := by
          dsimp only [hhat]
          split_ifs
          rfl
        rw [hzero, abs_zero] at hge
        linarith
      have hval : hhat idx x.1 = f (e.symm idx) x := by
        dsimp only [hhat]
        split_ifs
        exact hghat_eq (e.symm idx) x
      rw [hval] at hge
      have himg : idx ∈ e '' {p : ℕ × ℕ | p ∉ A ∧ |f p x| ≥ ε} :=
        ⟨e.symm idx, ⟨hnotA, hge⟩, e.apply_symm_apply idx⟩
      have := hN himg
      omega
    have hegorov₂ : ∀ R k : ℕ, ∃ t' ⊆ B' ∩ Icc (-(R : ℝ)) R,
        MeasurableSet t' ∧ volume t' ≤ (2⁻¹ : ℝ≥0∞) ^ (k + 1) ∧
        TendstoUniformlyOn hhat 0 atTop ((B' ∩ Icc (-(R : ℝ)) R) \ t') := by
      intro R k
      refine tendstoUniformlyOn_of_ae_tendsto hhhat_sm stronglyMeasurable_const
        (hB'_meas.inter measurableSet_Icc)
        (ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono inter_subset_right))
        (Filter.Eventually.of_forall fun y hy ↦ hy.1) ?_
      exact pos_iff_ne_zero.mpr (pow_ne_zero _ (by simp))
    choose t' ht'_sub _ ht'_vol ht'_unif using hegorov₂
    let N₂ : Set ℝ := ⋃ R : ℕ, ⋂ k : ℕ, t' R k
    have hN₂_null : volume N₂ = 0 := by
      refine measure_iUnion_null fun R ↦ ?_
      have hle : ∀ k : ℕ, volume (⋂ k' : ℕ, t' R k') ≤ (2⁻¹ : ℝ≥0∞) ^ (k + 1) :=
        fun k ↦ (measure_mono (iInter_subset _ k)).trans (ht'_vol R k)
      have htend : Tendsto (fun k : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (k + 1)) atTop (𝓝 0) :=
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
          (ENNReal.inv_lt_one.mpr (by norm_num))).comp (tendsto_add_atTop_nat 1)
      exact nonpos_iff_eq_zero.mp (ge_of_tendsto' htend hle)
    let T₂ : Set S := {x : S | x.1 ∈ N₂}
    have hT₂_cnt : T₂.Countable := by
      have himg : Subtype.val '' T₂ ⊆ S ∩ N₂ := by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨x.2, hx⟩
      exact Set.countable_of_injective_of_countable_image Subtype.val_injective.injOn
        ((hS.inter_countable_of_measure_zero hN₂_null).mono himg)
    have hex_v : ∃ v : ℕ → S, ∀ x : S, x.1 ∈ N₂ → ∃ j : ℕ, v j = x := by
      rcases T₂.eq_empty_or_nonempty with hT₂_emp | hT₂_ne
      · obtain ⟨x₀, hx₀⟩ := hS_ne
        refine ⟨fun _ ↦ ⟨x₀, hx₀⟩, fun x hx ↦ ?_⟩
        have : x ∈ T₂ := hx
        rw [hT₂_emp] at this
        exact this.elim
      · have : Nonempty T₂ := hT₂_ne.coe_sort
        have : Countable T₂ := hT₂_cnt.to_subtype
        obtain ⟨v, hv⟩ := exists_surjective_nat T₂
        refine ⟨fun j ↦ (v j).1, fun x hx ↦ ?_⟩
        obtain ⟨j, hj⟩ := hv ⟨x, hx⟩
        exact ⟨j, congrArg Subtype.val hj⟩
    obtain ⟨v, hv⟩ := hex_v
    let C : ℕ × ℕ → Set S :=
      fun p ↦ Subtype.val ⁻¹' ((B' ∩ Icc (-(p.1 : ℝ)) p.1) \ t' p.1 p.2)
    let Xk : ℕ → Set S := fun n ↦ if n % 2 = 0 then C (e.symm (n / 2)) else {v (n / 2)}
    rw [tendstoIdealSigmaUniform_iff]
    refine ⟨Xk, ?_, fun n ε hε ↦ ?_⟩
    · ext x
      simp only [mem_iUnion, mem_univ, iff_true]
      by_cases hxN : x.1 ∈ N₂
      · obtain ⟨j, hj⟩ := hv x hxN
        refine ⟨2 * j + 1, ?_⟩
        dsimp only [Xk]
        split_ifs with hmod
        · omega
        · have hdiv : (2 * j + 1) / 2 = j := by omega
          rw [hdiv, hj]
          exact mem_singleton x
      · obtain ⟨R, hR⟩ := exists_nat_ge |x.1|
        have hxIcc : x.1 ∈ Icc (-(R : ℝ)) R := abs_le.mp hR
        have hx_not : x.1 ∉ ⋂ k : ℕ, t' R k := fun hmem ↦ hxN (mem_iUnion.mpr ⟨R, hmem⟩)
        obtain ⟨k, hk⟩ := not_forall.mp (by simpa using hx_not)
        refine ⟨2 * e (R, k), ?_⟩
        dsimp only [Xk]
        split_ifs with hmod
        · have hdiv : (2 * e (R, k)) / 2 = e (R, k) := by omega
          rw [hdiv, e.symm_apply_apply]
          exact ⟨⟨hSB' x, hxIcc⟩, hk⟩
        · omega
    · by_cases hmod : n % 2 = 0
      · have hXk : Xk n = C (e.symm (n / 2)) := by
          dsimp only [Xk]
          split_ifs
          rfl
        rw [hXk]
        set q := e.symm (n / 2)
        have hunif := Metric.tendstoUniformlyOn_iff.mp (ht'_unif q.1 q.2) ε hε
        obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hunif
        have hsub : {p : ℕ × ℕ | ∃ x ∈ C q, |f p x| ≥ ε} ⊆
            A ∪ e.symm '' {idx : ℕ | idx < N₀} := by
          rintro p ⟨x, hxC, hge⟩
          by_cases hpA : p ∈ A
          · exact Or.inl hpA
          · refine Or.inr ⟨e p, ?_, e.symm_apply_apply p⟩
            change e p < N₀
            by_contra hnot
            have hlt : dist (0 : ℝ) (hhat (e p) x.1) < ε := hN₀ (e p) (not_lt.mp hnot) x.1 hxC
            rw [dist_zero_left, Real.norm_eq_abs] at hlt
            have hval : hhat (e p) x.1 = f p x := by
              dsimp only [hhat]
              split_ifs with hmem'
              · exact (hpA (by simpa using hmem')).elim
              · rw [e.symm_apply_apply, hghat_eq]
            rw [hval] at hlt
            linarith
        have hfin_set : (e.symm '' {idx : ℕ | idx < N₀}).Finite :=
          (Set.finite_lt_nat N₀).image e.symm
        exact botProdFinite.lower hsub
          (botProdFinite.sup_mem hA_mem (isFree_botProdFinite.finite_mem hfin_set))
      · have hXk : Xk n = {v (n / 2)} := by
          dsimp only [Xk]
          split_ifs
          rfl
        rw [hXk]
        have heq : {p : ℕ × ℕ | ∃ x ∈ ({v (n / 2)} : Set S), |f p x| ≥ ε} =
            {p : ℕ × ℕ | |f p (v (n / 2))| ≥ ε} := by
          ext p
          simp
        rw [heq]
        exact tendstoIdealPointwise_iff.mp hf (v (n / 2)) ε hε

end SierpinskiDiagonalization

/-! ### 3. Main Theorems (Theorem 6.6(1)--(2), `paper.tex:1940-1968`) -/

section MainTheorems

/-- Helper transporting `InConvClass X (P (mapEquiv e I)) (Q (mapEquiv e I))` to
`InConvClass X (P I) (Q I)`. -/
private theorem inConvClass_mapEquiv_iff_aux {α β X : Type*} [TopologicalSpace X] (e : α ≃ β)
    {P : (β → X → ℝ) → Prop} {P' : (α → X → ℝ) → Prop}
    {Q : (β → X → ℝ) → Prop} {Q' : (α → X → ℝ) → Prop}
    (hP : ∀ f : β → X → ℝ, P f ↔ P' (fun i x ↦ f (e i) x))
    (hQ : ∀ f : β → X → ℝ, Q f ↔ Q' (fun i x ↦ f (e i) x)) :
    InConvClass X P Q ↔ InConvClass X P' Q' := by
  simp only [inConvClass_iff]
  refine and_congr_right fun _ ↦ ⟨fun h g hg ↦ ?_, fun h f hf ↦ ?_⟩
  · have hfg := h (fun j x ↦ g (e.symm j) x) (fun j ↦ hg (e.symm j))
    rw [hP, hQ] at hfg
    simpa only [e.symm_apply_apply] using hfg
  · rw [hP, hQ]
    exact h (fun i x ↦ f (e i) x) (fun i ↦ hf (e i))

/-- **Theorem 6.6(1) (`botProdFinite` form)**
(`thm:Sierpinski-set-not-distinguishes-convergence:item`, `paper.tex:1945, 1952-1966`): every
Lebesgue Sierpiński set $S \subseteq \mathbb{R}$ belongs to the three convergence classes for
$\mathcal{I} = \emptyset \otimes \mathrm{Fin}$ on $\mathbb{N} \times \mathbb{N}$. -/
theorem thm_sierpinski_inConvClass_botProdFinite {S : Set ℝ}
    (hS : IsSierpinskiSet volume S) :
    InConvClass S (TendstoIdealPointwise botProdFinite)
        (TendstoIdealSigmaUniform botProdFinite) ∧
      InConvClass S (TendstoIdealPointwise botProdFinite)
        (TendstoIdealQuasiNormal botProdFinite) ∧
      InConvClass S (TendstoIdealQuasiNormal botProdFinite)
        (TendstoIdealSigmaUniform botProdFinite) := by
  let e : ℕ × ℕ ≃ ℕ := Nat.pairEquiv
  let I : Order.Ideal (Set ℕ) := Order.Ideal.mapEquiv e botProdFinite
  have : I.IsFree := isFree_botProdFinite.mapEquiv e
  have hp_su_bot :
      InConvClass S (TendstoIdealPointwise botProdFinite)
        (TendstoIdealSigmaUniform botProdFinite) := by
    rw [inConvClass_iff]
    refine ⟨inferInstance, fun f hcont ↦ ⟨?_, fun hf ↦ ?_⟩⟩
    · exact sierpinski_tendstoIdealSigmaUniform_of_tendstoIdealPointwise hS hcont
    · have hfI : TendstoIdealSigmaUniform I (fun j x ↦ f (e.symm j) x) := by
        rw [tendstoIdealSigmaUniform_mapEquiv_iff]
        simpa only [e.symm_apply_apply] using hf
      have hpI : TendstoIdealPointwise I (fun j x ↦ f (e.symm j) x) :=
        hfI.tendstoIdealQuasiNormal.tendstoIdealPointwise
      rw [tendstoIdealPointwise_mapEquiv_iff] at hpI
      simpa only [e.symm_apply_apply] using hpI
  have hp_su_I :
      InConvClass S (TendstoIdealPointwise I) (TendstoIdealSigmaUniform I) :=
    (inConvClass_mapEquiv_iff_aux e
      (tendstoIdealPointwise_mapEquiv_iff e botProdFinite)
      (tendstoIdealSigmaUniform_mapEquiv_iff e botProdFinite)).mpr hp_su_bot
  obtain ⟨hp_qn_I, hqn_su_I⟩ := (cor_inConvClass_pointwise_sigmaUniform_iff I).mp hp_su_I
  have hp_qn_bot :
      InConvClass S (TendstoIdealPointwise botProdFinite)
        (TendstoIdealQuasiNormal botProdFinite) :=
    (inConvClass_mapEquiv_iff_aux e
      (tendstoIdealPointwise_mapEquiv_iff e botProdFinite)
      (tendstoIdealQuasiNormal_mapEquiv_iff e botProdFinite)).mp hp_qn_I
  have hqn_su_bot :
      InConvClass S (TendstoIdealQuasiNormal botProdFinite)
        (TendstoIdealSigmaUniform botProdFinite) :=
    (inConvClass_mapEquiv_iff_aux e
      (tendstoIdealQuasiNormal_mapEquiv_iff e botProdFinite)
      (tendstoIdealSigmaUniform_mapEquiv_iff e botProdFinite)).mp hqn_su_I
  exact ⟨hp_su_bot, hp_qn_bot, hqn_su_bot⟩

/-- **Theorem 6.6(1) (`Order.Ideal (Set ℕ)` form)**
(`thm:Sierpinski-set-not-distinguishes-convergence:item`, `paper.tex:1945, 1952-1966`): for any
bijection `e : ℕ × ℕ ≃ ℕ` identifying `ℕ × ℕ` with `ℕ`, every Lebesgue Sierpiński set
$S \subseteq \mathbb{R}$ belongs to $(\mathcal{I}\text{-p}, \mathcal{I}\text{-}\sigma\text{-u})$,
$(\mathcal{I}\text{-p}, \mathcal{I}\text{-qn})$, and
$(\mathcal{I}\text{-qn}, \mathcal{I}\text{-}\sigma\text{-u})$ for
$\mathcal{I} = \mathrm{mapEquiv}\,e\,(\emptyset \otimes \mathrm{Fin})$. -/
theorem thm_sierpinski_inConvClass_mapEquiv_botProdFinite (e : ℕ × ℕ ≃ ℕ) {S : Set ℝ}
    (hS : IsSierpinskiSet volume S) :
    InConvClass S (TendstoIdealPointwise (Order.Ideal.mapEquiv e botProdFinite))
        (TendstoIdealSigmaUniform (Order.Ideal.mapEquiv e botProdFinite)) ∧
      InConvClass S (TendstoIdealPointwise (Order.Ideal.mapEquiv e botProdFinite))
        (TendstoIdealQuasiNormal (Order.Ideal.mapEquiv e botProdFinite)) ∧
      InConvClass S (TendstoIdealQuasiNormal (Order.Ideal.mapEquiv e botProdFinite))
        (TendstoIdealSigmaUniform (Order.Ideal.mapEquiv e botProdFinite)) := by
  obtain ⟨hp_su, hp_qn, hqn_su⟩ := thm_sierpinski_inConvClass_botProdFinite hS
  refine ⟨?_, ?_, ?_⟩
  · exact (inConvClass_mapEquiv_iff_aux e
      (tendstoIdealPointwise_mapEquiv_iff e botProdFinite)
      (tendstoIdealSigmaUniform_mapEquiv_iff e botProdFinite)).mpr hp_su
  · exact (inConvClass_mapEquiv_iff_aux e
      (tendstoIdealPointwise_mapEquiv_iff e botProdFinite)
      (tendstoIdealQuasiNormal_mapEquiv_iff e botProdFinite)).mpr hp_qn
  · exact (inConvClass_mapEquiv_iff_aux e
      (tendstoIdealQuasiNormal_mapEquiv_iff e botProdFinite)
      (tendstoIdealSigmaUniform_mapEquiv_iff e botProdFinite)).mpr hqn_su

/-- **Theorem 6.6(2) (`botProdFinite` form)**
(`thm:Sierpinski-set-not-distinguishes-convergence:item-CH`, `paper.tex:1947, 1967-1968`): under
`Cardinal.ContinuumHypothesis`, there exists an uncountable subspace $S \subseteq \mathbb{R}$ of
cardinality $\aleph_1$ belonging to all three convergence classes for
$\mathcal{I} = \emptyset \otimes \mathrm{Fin}$ on $\mathbb{N} \times \mathbb{N}$. -/
theorem thm_exists_uncountable_real_subspace_botProdFinite_of_ch
    (hch : Cardinal.ContinuumHypothesis) :
    ∃ S : Set ℝ, ¬ S.Countable ∧ #S = Cardinal.aleph 1 ∧
      InConvClass S (TendstoIdealPointwise botProdFinite)
        (TendstoIdealSigmaUniform botProdFinite) ∧
      InConvClass S (TendstoIdealPointwise botProdFinite)
        (TendstoIdealQuasiNormal botProdFinite) ∧
      InConvClass S (TendstoIdealQuasiNormal botProdFinite)
        (TendstoIdealSigmaUniform botProdFinite) := by
  obtain ⟨S, hcard, hnc, hS⟩ := exists_uncountable_isSierpinskiSet_of_continuumHypothesis hch
  obtain ⟨hp_su, hp_qn, hqn_su⟩ := thm_sierpinski_inConvClass_botProdFinite hS
  exact ⟨S, hnc, hcard, hp_su, hp_qn, hqn_su⟩

/-- **Theorem 6.6(2) (`Order.Ideal (Set ℕ)` form)**
(`thm:Sierpinski-set-not-distinguishes-convergence:item-CH`, `paper.tex:1947, 1967-1968`): under
`Cardinal.ContinuumHypothesis`, for any bijection `e : ℕ × ℕ ≃ ℕ`, there exists an uncountable
subspace $S \subseteq \mathbb{R}$ of cardinality $\aleph_1$ belonging to
$(\mathcal{I}\text{-p}, \mathcal{I}\text{-}\sigma\text{-u})$,
$(\mathcal{I}\text{-p}, \mathcal{I}\text{-qn})$, and
$(\mathcal{I}\text{-qn}, \mathcal{I}\text{-}\sigma\text{-u})$ for
$\mathcal{I} = \mathrm{mapEquiv}\,e\,(\emptyset \otimes \mathrm{Fin})$. -/
theorem thm_exists_uncountable_real_subspace_of_ch (e : ℕ × ℕ ≃ ℕ)
    (hch : Cardinal.ContinuumHypothesis) :
    ∃ S : Set ℝ, ¬ S.Countable ∧ #S = Cardinal.aleph 1 ∧
      InConvClass S (TendstoIdealPointwise (Order.Ideal.mapEquiv e botProdFinite))
        (TendstoIdealSigmaUniform (Order.Ideal.mapEquiv e botProdFinite)) ∧
      InConvClass S (TendstoIdealPointwise (Order.Ideal.mapEquiv e botProdFinite))
        (TendstoIdealQuasiNormal (Order.Ideal.mapEquiv e botProdFinite)) ∧
      InConvClass S (TendstoIdealQuasiNormal (Order.Ideal.mapEquiv e botProdFinite))
        (TendstoIdealSigmaUniform (Order.Ideal.mapEquiv e botProdFinite)) := by
  obtain ⟨S, hcard, hnc, hS⟩ := exists_uncountable_isSierpinskiSet_of_continuumHypothesis hch
  obtain ⟨hp_su, hp_qn, hqn_su⟩ := thm_sierpinski_inConvClass_mapEquiv_botProdFinite e hS
  exact ⟨S, hnc, hcard, hp_su, hp_qn, hqn_su⟩

end MainTheorems

end Papers.arxiv_2308_09557
