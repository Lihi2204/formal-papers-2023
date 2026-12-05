module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Mazurkiewicz and
   Szymon Żeberski, "Sequences with increasing subsequence", arXiv:2305.11333
   (v1), https://arxiv.org/abs/2305.11333v1. Original paper copyright (c) 2023
   Łukasz Mazurkiewicz and Szymon Żeberski, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See
   Papers/arxiv_2305_11333/README.md. -/

public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.SetTheory.Cardinal.Continuum
public import Papers.arxiv_2305_11333.SequenceOrders

import Mathlib.Data.List.Lex
import Mathlib.Order.CountableDenseLinearOrder
import Mathlib.Order.Interval.Set.UnorderedInterval
import Mathlib.Topology.Order.Real
import TauCeti.SetTheory.Descriptive.PerfectSet

/-!
# Characterization of Countable Linear Orders Yielding $\boldsymbol{\Sigma}^1_1$-Complete Sets

This module formalizes the main characterization theorems concluding Section 3 (`hard.tex`,
lines 96–188) of Łukasz Mazurkiewicz and Szymon Żeberski, *Sequences with increasing subsequence*
(`arXiv:2305.11333v1`):

1. **Nontrivial order-dense subsets (`HasDenseSubset`)**:
   a linear order `(X, ≤)` contains a nontrivial `≤`-dense subset (`Y.Nontrivial` and
   `DenselyOrdered Y`), equivalent to containing a nonempty endpoint-free dense subset, and — for
   countable `X` via Cantor's back-and-forth theorem (`Order.iso_of_countable_dense`) — equivalent
   to `Nonempty (ℚ ↪o X)`.
2. **Euclidean closure dichotomy on $\mathbb{Q} \cap [0, 1]$ (`hard.tex:L98-162`)**:
   for $X \subseteq \mathbb{Q} \cap [0, 1]$ with Euclidean closure $\overline{X} \subseteq [0, 1]$:
   - $\overline{X}$ satisfies the closed/analytic continuum dichotomy: either $\overline{X}$ is
     countable ($\lvert \overline{X} \rvert = \aleph_0$ when $X$ is infinite) or
     $\lvert \overline{X} \rvert = \mathfrak{c}$;
   - **(1)** if $\overline{X}$ is countable (in particular if $\lvert \overline{X} \rvert =
     \aleph_0$), then $L_{(X, \le_X)}$ is Borel measurable;
   - **(2)** if $\overline{X}$ is uncountable (in particular if $\lvert \overline{X} \rvert =
     \mathfrak{c}$), then $X$ contains a nontrivial $\le_X$-dense subset.
3. **Complete characterization for countable linear orders (`hard.tex:L164-171`)**:
   for every countable linear order $(X, \le_X)$, $L_{(X, \le_X)}$ is
   $\boldsymbol{\Sigma}^1_1$-complete if and only if $X$ contains a nontrivial $\le_X$-dense
   subset.
4. **Lexicographical order on $2^{<\omega}$ (`hard.tex:L172-184`, Corollary 3.10)**:
   the set $A = \{x \string^ 1 : x \in 2^{<\omega}\}$ is nontrivially $\le_{\mathrm{lex}}$-dense,
   hence $L_{(2^{<\omega}, \le_{\mathrm{lex}})}$ is $\boldsymbol{\Sigma}^1_1$-complete.

## Main declarations

- `Papers.arxiv_2305_11333.HasDenseSubset`,
  `Papers.arxiv_2305_11333.hasDenseSubset_iff_exists_noEndpoints`,
  `Papers.arxiv_2305_11333.hasDenseSubset_iff_nonempty_rat_orderEmbedding`,
  `Papers.arxiv_2305_11333.hasDenseSubset_rat`,
  `Papers.arxiv_2305_11333.not_hasDenseSubset_int`.
- `Papers.arxiv_2305_11333.closure_countable_or_mk_eq_continuum`,
  `Papers.arxiv_2305_11333.measurableSet_borel_incSubseqSet_of_countable_closure`,
  `Papers.arxiv_2305_11333.measurableSet_borel_incSubseqSet_of_mk_closure_eq_aleph0`,
  `Papers.arxiv_2305_11333.hasDenseSubset_of_not_countable_closure`,
  `Papers.arxiv_2305_11333.hasDenseSubset_of_mk_closure_eq_continuum`,
  `Papers.arxiv_2305_11333.characterization_rat_unitInterval`: Theorem 3.8.
- `Papers.arxiv_2305_11333.isAnalyticComplete_incSubseqSet_le_iff_hasDenseSubset`: Theorem 3.9.
- `Papers.arxiv_2305_11333.listBoolLexLe`,
  `Papers.arxiv_2305_11333.hasDenseSubset_lex_listBool`,
  `Papers.arxiv_2305_11333.isAnalyticComplete_incSubseqSet_listBool_lex`: Corollary 3.10.

## Source correspondence

- `hard.tex` (`arXiv:2305.11333v1`):
  Theorem 3.8, Theorem 3.9, and Corollary 3.10.

## Formalization Notes

None in theorem statements. As standard in order theory (and explicitly used in the proof of
Theorem 3.9 invoking Cantor's characterization of $(\mathbb{Q}, \le)$ and in Corollary 3.10), a
"$\le_X$-dense subset" means a nontrivial densely ordered subset (`Y.Nontrivial ∧ DenselyOrdered Y`,
ruling out empty and singleton sets which satisfy strict betweenness vacuously on every order such
as $\mathbb{Z}$). See `Papers/arxiv_2305_11333/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2305_11333

open Cardinal Descriptive Filter Function MeasureTheory Set TopologicalSpace Topology

/-! ### 1. Nontrivial Order-Dense Subsets (`HasDenseSubset`) and Cantor Isomorphism Bridges -/

section DenseSubsets

/-- A linear order `(X, ≤)` contains a nontrivial `≤`-dense subset (`hard.tex:L102, L165`), i.e.
a subset `Y ⊆ X` with at least two distinct elements (`Y.Nontrivial`) that is densely ordered under
the restricted order (`DenselyOrdered Y`). -/
def HasDenseSubset (X : Type*) [LinearOrder X] : Prop :=
  ∃ Y : Set X, Y.Nontrivial ∧ DenselyOrdered Y

lemma hasDenseSubset_def (X : Type*) [LinearOrder X] :
    HasDenseSubset X = ∃ Y : Set X, Y.Nontrivial ∧ DenselyOrdered Y := rfl

@[simp, grind =]
lemma hasDenseSubset_iff {X : Type*} [LinearOrder X] :
    HasDenseSubset X ↔ ∃ Y : Set X, Y.Nontrivial ∧ DenselyOrdered Y := Iff.rfl

/-- Elementwise characterization of `HasDenseSubset X` avoiding subtype projections. -/
theorem hasDenseSubset_iff_exists_set {X : Type*} [LinearOrder X] :
    HasDenseSubset X ↔
      ∃ Y : Set X, (∃ a ∈ Y, ∃ b ∈ Y, a < b) ∧
        ∀ a ∈ Y, ∀ b ∈ Y, a < b → ∃ c ∈ Y, a < c ∧ c < b := by
  refine ⟨?_, ?_⟩
  · rintro ⟨Y, hnt, hdense⟩
    obtain ⟨a, haY, b, hbY, hne⟩ := hnt
    have hpair : ∃ u ∈ Y, ∃ v ∈ Y, u < v := by
      rcases lt_or_gt_of_ne hne with hab | hba
      · exact ⟨a, haY, b, hbY, hab⟩
      · exact ⟨b, hbY, a, haY, hba⟩
    refine ⟨Y, hpair, fun u hu v hv huv ↦ ?_⟩
    obtain ⟨⟨c, hcY⟩, huc, hcv⟩ := @exists_between Y _ hdense ⟨u, hu⟩ ⟨v, hv⟩ huv
    exact ⟨c, hcY, huc, hcv⟩
  · rintro ⟨Y, ⟨a, haY, b, hbY, hab⟩, hdense⟩
    refine ⟨Y, ⟨a, haY, b, hbY, ne_of_lt hab⟩, ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ huv ↦ ?_⟩⟩
    obtain ⟨c, hcY, huc, hcv⟩ := hdense u hu v hv huv
    exact ⟨⟨c, hcY⟩, huc, hcv⟩

/-- Restricting a nontrivial dense subset inside any pair `a < b` yields a nonempty, endpoint-free
dense subset (`NoMinOrder` and `NoMaxOrder`). -/
theorem hasDenseSubset_iff_exists_noEndpoints {X : Type*} [LinearOrder X] :
    HasDenseSubset X ↔
      ∃ Y : Set X, Nonempty Y ∧ NoMinOrder Y ∧ NoMaxOrder Y ∧ DenselyOrdered Y := by
  rw [hasDenseSubset_iff_exists_set]
  refine ⟨?_, ?_⟩
  · rintro ⟨Y, ⟨a, haY, b, hbY, hab⟩, hdense⟩
    obtain ⟨c₀, hc₀Y, hac₀, hc₀b⟩ := hdense a haY b hbY hab
    let Y' : Set X := {x : X | x ∈ Y ∧ a < x ∧ x < b}
    have hne : Nonempty Y' := ⟨⟨c₀, hc₀Y, hac₀, hc₀b⟩⟩
    have hmin : NoMinOrder Y' := ⟨fun ⟨y, hyY, hay, hyb⟩ ↦ by
      obtain ⟨z, hzY, haz, hzy⟩ := hdense a haY y hyY hay
      exact ⟨⟨z, hzY, haz, lt_trans hzy hyb⟩, hzy⟩⟩
    have hmax : NoMaxOrder Y' := ⟨fun ⟨y, hyY, hay, hyb⟩ ↦ by
      obtain ⟨z, hzY, hyz, hzb⟩ := hdense y hyY b hbY hyb
      exact ⟨⟨z, hzY, lt_trans hay hyz, hzb⟩, hyz⟩⟩
    have hdo : DenselyOrdered Y' := ⟨fun p₁ p₂ huv ↦ by
      rcases p₁ with ⟨u, huY, hau, _⟩
      rcases p₂ with ⟨v, hvY, _, hvb⟩
      have huv' : u < v := huv
      obtain ⟨z, hzY, huz, hzv⟩ := hdense u huY v hvY huv'
      exact ⟨⟨z, hzY, lt_trans hau huz, lt_trans hzv hvb⟩, huz, hzv⟩⟩
    exact ⟨Y', hne, hmin, hmax, hdo⟩
  · rintro ⟨Y, ⟨⟨y₀, hy₀⟩⟩, _, hmax, hdo⟩
    obtain ⟨⟨y₁, hy₁⟩, hy₀₁⟩ := @exists_gt Y _ hmax ⟨y₀, hy₀⟩
    refine ⟨Y, ⟨y₀, hy₀, y₁, hy₁, hy₀₁⟩, fun u hu v hv huv ↦ ?_⟩
    obtain ⟨⟨z, hz⟩, huz, hzv⟩ := @exists_between Y _ hdo ⟨u, hu⟩ ⟨v, hv⟩ huv
    exact ⟨z, hz, huz, hzv⟩

/-- `HasDenseSubset` pushes forward along any `OrderEmbedding`. -/
theorem HasDenseSubset.of_orderEmbedding {X Y : Type*} [LinearOrder X] [LinearOrder Y]
    (f : X ↪o Y) (hX : HasDenseSubset X) : HasDenseSubset Y := by
  rw [hasDenseSubset_iff_exists_set] at hX ⊢
  rcases hX with ⟨S, ⟨a, ha, b, hb, hab⟩, hdense⟩
  refine ⟨f '' S, ⟨f a, mem_image_of_mem f ha, f b, mem_image_of_mem f hb, f.strictMono hab⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ huv
  have huv' : u < v := f.lt_iff_lt.mp huv
  obtain ⟨c, hc, huc, hcv⟩ := hdense u hu v hv huv'
  exact ⟨f c, mem_image_of_mem f hc, f.strictMono huc, f.strictMono hcv⟩

/-- `HasDenseSubset` is invariant under `OrderIso`. -/
theorem hasDenseSubset_iff_of_orderIso {X Y : Type*} [LinearOrder X] [LinearOrder Y]
    (e : X ≃o Y) : HasDenseSubset X ↔ HasDenseSubset Y :=
  ⟨HasDenseSubset.of_orderEmbedding e.toOrderEmbedding,
    HasDenseSubset.of_orderEmbedding e.symm.toOrderEmbedding⟩

/-- `ℚ` has a nontrivial dense subset (`Set.univ`). -/
theorem hasDenseSubset_rat : HasDenseSubset ℚ :=
  ⟨Set.univ, ⟨0, trivial, 1, trivial, by norm_num⟩,
    ⟨fun p₁ p₂ hab ↦ by
      rcases p₁ with ⟨a, _⟩
      rcases p₂ with ⟨b, _⟩
      have hab' : a < b := hab
      exact ⟨⟨(a + b) / 2, trivial⟩, by change a < (a + b) / 2; linarith,
        by change (a + b) / 2 < b; linarith⟩⟩⟩

/-- `ℤ` does not contain any nontrivial dense subset. -/
theorem not_hasDenseSubset_int : ¬ HasDenseSubset ℤ := by
  rw [hasDenseSubset_iff_exists_set]
  rintro ⟨Y, ⟨a, haY, b, hbY, hab⟩, hdense⟩
  have hstep : ∀ p : {y : ℤ // y ∈ Y ∧ a < y}, ∃ q : {y : ℤ // y ∈ Y ∧ a < y}, q.1 < p.1 := by
    rintro ⟨y, hyY, hay⟩
    obtain ⟨z, hzY, haz, hzy⟩ := hdense a haY y hyY hay
    exact ⟨⟨z, hzY, haz⟩, hzy⟩
  obtain ⟨c₀, hc₀Y, hac₀, hc₀b⟩ := hdense a haY b hbY hab
  let p₀ : {y : ℤ // y ∈ Y ∧ a < y} := ⟨c₀, hc₀Y, hac₀⟩
  let seq : ℕ → {y : ℤ // y ∈ Y ∧ a < y} :=
    fun n ↦ (fun p ↦ Classical.choose (hstep p))^[n] p₀
  have hlt : ∀ n : ℕ, (seq (n + 1)).1 < (seq n).1 := fun n ↦ by
    simpa [seq, Function.iterate_succ_apply'] using Classical.choose_spec (hstep (seq n))
  have hbound : ∀ n : ℕ, (seq n).1 ≤ c₀ - n := by
    intro n
    induction n with
    | zero => simp [seq, p₀]
    | succ n ih =>
      have := hlt n
      push_cast
      omega
  let N : ℕ := (c₀ - a + 1).natAbs
  have hgt_a : a < (seq N).1 := (seq N).2.2
  have hle_N := hbound N
  omega

/-- Cantor back-and-forth characterization (`hard.tex:L170`): a countable linear order `X` contains
a nontrivial `≤`-dense subset if and only if `ℚ` order-embeds into `X`. -/
theorem hasDenseSubset_iff_nonempty_rat_orderEmbedding {X : Type*} [LinearOrder X] [Countable X] :
    HasDenseSubset X ↔ Nonempty (ℚ ↪o X) := by
  refine ⟨?_, fun ⟨f⟩ ↦ hasDenseSubset_rat.of_orderEmbedding f⟩
  rw [hasDenseSubset_iff_exists_noEndpoints]
  rintro ⟨Y, hne, hmin, hmax, hdo⟩
  let _ : Nonempty Y := hne
  let _ : NoMinOrder Y := hmin
  let _ : NoMaxOrder Y := hmax
  let _ : DenselyOrdered Y := hdo
  obtain ⟨iso⟩ := Order.iso_of_countable_dense ℚ Y
  exact ⟨iso.toOrderEmbedding.trans (OrderEmbedding.subtype _)⟩

end DenseSubsets

/-! ### 2. Theorem 3.8: Closure Dichotomy on $\mathbb{Q} \cap [0, 1]$ -/

section Theorem38Characterization

/-- Closed subsets of `ℝ` satisfy the continuum dichotomy: for every `X : Set ℝ`, either
`closure X` is countable or `#(closure X) = 𝔠`. -/
theorem closure_countable_or_mk_eq_continuum (X : Set ℝ) :
    (closure X).Countable ∨ #(closure X) = Cardinal.continuum := by
  by_cases hcnt : (closure X).Countable
  · exact Or.inl hcnt
  · have han : AnalyticSet (closure X) := isClosed_closure.measurableSet.analyticSet
    exact Or.inr (han.mk_eq_continuum_of_not_countable hcnt)

/-- Exact cardinal dichotomy for infinite subsets `X ⊆ ℝ` (`hard.tex:L100-103`): either
`#(closure X) = ℵ₀` or `#(closure X) = 𝔠`. -/
theorem mk_closure_eq_aleph0_or_continuum_of_infinite {X : Set ℝ} (hinf : X.Infinite) :
    #(closure X) = Cardinal.aleph0 ∨ #(closure X) = Cardinal.continuum := by
  rcases closure_countable_or_mk_eq_continuum X with hcnt | hcont
  · left
    have hle : #(closure X) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0_iff.mpr hcnt
    have hclos_inf : (closure X).Infinite := hinf.mono subset_closure
    have hge : Cardinal.aleph0 ≤ #(closure X) := Cardinal.infinite_iff.mp hclos_inf.to_subtype
    exact le_antisymm hle hge
  · exact Or.inr hcont

/-- Strict-limit witness set $L'_g \subseteq X^\omega$ (`hard.tex:L108`) capturing sequences in
$X \subseteq [0, 1]$ possessing a strictly increasing subsequence converging up to $g$. -/
private def strictLimitSet (X : Set ℝ) (g : ℝ) : Set (ℕ → X) :=
  {y : ℕ → X | (∃ k₀ : ℕ, (y k₀ : ℝ) < g) ∧
    ∀ a : X, (a : ℝ) < g → ∀ N : ℕ, ∃ n > N, (a : ℝ) < (y n : ℝ) ∧ (y n : ℝ) < g}

private lemma incSubseqSet_lt_eq_iUnion_strictLimitSet {X : Set ℝ}
    (hX : X ⊆ Set.Icc (0 : ℝ) 1) :
    incSubseqSet (· < · : X → X → Prop) = ⋃ g : closure X, strictLimitSet X g.1 := by
  ext y
  simp only [mem_incSubseqSet_iff, mem_iUnion, strictLimitSet, mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, hk, hlt⟩
    let z : ℕ → ℝ := fun i ↦ (y (k i) : ℝ)
    have hz_strict : StrictMono z := strictMono_nat_of_lt_succ fun i ↦ hlt i
    have hbdd : BddAbove (Set.range z) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨i, rfl⟩
      exact (hX (y (k i)).2).2
    let g : ℝ := sSup (Set.range z)
    have h_tendsto : Tendsto z atTop (𝓝 g) := by
      have heq : g = ⨆ i : ℕ, z i := sSup_range
      rw [heq]
      exact tendsto_atTop_ciSup hz_strict.monotone hbdd
    have hg_clos : g ∈ closure X :=
      mem_closure_of_tendsto h_tendsto (Eventually.of_forall fun i ↦ (y (k i)).2)
    have hz_lt_g : ∀ i : ℕ, z i < g := fun i ↦
      lt_of_lt_of_le (hz_strict (Nat.lt_succ_self i)) (le_csSup hbdd (mem_range_self (i + 1)))
    refine ⟨⟨g, hg_clos⟩, ⟨k 0, hz_lt_g 0⟩, fun a ha N ↦ ?_⟩
    have hev : ∀ᶠ i in atTop, (a : ℝ) < z i := h_tendsto.eventually (Ioi_mem_nhds ha)
    rw [eventually_atTop] at hev
    rcases hev with ⟨M, hM⟩
    let idx := max M (N + 1)
    refine ⟨k idx, lt_of_lt_of_le (by omega : N < idx) (hk.id_le idx),
      hM idx (le_max_left _ _), hz_lt_g idx⟩
  · rintro ⟨g, ⟨k₀, hk₀⟩, hstep⟩
    let nextIdx : {m : ℕ // (y m : ℝ) < g.1} → {m : ℕ // (y m : ℝ) < g.1} := fun p ↦
      let hex := hstep (y p.1) p.2 p.1
      ⟨Classical.choose hex, (Classical.choose_spec hex).2.2⟩
    let p₀ : {m : ℕ // (y m : ℝ) < g.1} := ⟨k₀, hk₀⟩
    let seq : ℕ → {m : ℕ // (y m : ℝ) < g.1} := fun i ↦ nextIdx^[i] p₀
    have hidx_lt : ∀ i : ℕ, (seq i).1 < (seq (i + 1)).1 := fun i ↦ by
      simpa [seq, nextIdx, Function.iterate_succ_apply'] using
        (Classical.choose_spec (hstep (y (seq i).1) (seq i).2 (seq i).1)).1
    have hval_lt : ∀ i : ℕ, y (seq i).1 < y (seq (i + 1)).1 := fun i ↦ by
      change ((y (seq i).1 : ℝ) < (y (seq (i + 1)).1 : ℝ))
      simpa [seq, nextIdx, Function.iterate_succ_apply'] using
        (Classical.choose_spec (hstep (y (seq i).1) (seq i).2 (seq i).1)).2.1
    exact ⟨fun i ↦ (seq i).1, strictMono_nat_of_lt_succ hidx_lt, hval_lt⟩

private lemma isGδ_strictLimitSet {X : Set ℝ} [Countable X] (g : ℝ) :
    IsGδ (strictLimitSet X g) := by
  have heq : strictLimitSet X g =
      (⋃ k₀ : ℕ, {y : ℕ → X | (y k₀ : ℝ) < g}) ∩
        ⋂ a : {a : X // (a : ℝ) < g}, ⋂ N : ℕ, ⋃ n : {n : ℕ // N < n},
          {y : ℕ → X | (a.1 : ℝ) < (y n.1 : ℝ) ∧ (y n.1 : ℝ) < g} := by
    ext y
    simp only [strictLimitSet, mem_inter_iff, mem_iUnion, mem_iInter, mem_ofPred_eq,
      Subtype.forall, Subtype.exists]
    exact and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ forall_congr' fun _ ↦
      forall_congr' fun _ ↦
        ⟨fun ⟨n, hn, h1, h2⟩ ↦ ⟨n, hn, h1, h2⟩, fun ⟨n, hn, h1, h2⟩ ↦ ⟨n, hn, h1, h2⟩⟩
  rw [heq]
  have hopen_left : IsOpen (⋃ k₀ : ℕ, {y : ℕ → X | (y k₀ : ℝ) < g}) := by
    refine isOpen_iUnion fun k₀ ↦ ?_
    change IsOpen ((fun y : ℕ → X ↦ (y k₀ : ℝ)) ⁻¹' Set.Iio g)
    exact isOpen_Iio.preimage (continuous_subtype_val.comp (continuous_apply k₀))
  refine hopen_left.isGδ.inter ?_
  refine IsGδ.iInter fun a ↦ IsGδ.iInter_of_isOpen fun N ↦ isOpen_iUnion fun n ↦ ?_
  change IsOpen ((fun y : ℕ → X ↦ (y n.1 : ℝ)) ⁻¹' Set.Ioo (a.1 : ℝ) g)
  exact isOpen_Ioo.preimage (continuous_subtype_val.comp (continuous_apply n.1))

/-- Theorem 3.8(1) (`\label{charakteryzacja}`, `hard.tex:L101`, general countable-closure form):
if $X \subseteq [0, 1]$ is countable and its Euclidean closure $\overline{X}$ is countable, then
$L_{(X, \le_X)}$ is Borel measurable in $X^\omega$. -/
theorem measurableSet_borel_incSubseqSet_of_countable_closure {X : Set ℝ}
    (hX_sub : X ⊆ Set.Icc (0 : ℝ) 1) (hX_cnt : X.Countable)
    (hclos : (closure X).Countable) :
    @MeasurableSet (ℕ → X) (borel (ℕ → X)) (incSubseqSet (· ≤ · : X → X → Prop)) := by
  let _ : Countable X := hX_cnt.to_subtype
  let _ : Countable (closure X) := hclos.to_subtype
  borelize (ℕ → X)
  rw [incSubseqSet_le_eq_union, incSubseqSet_lt_eq_iUnion_strictLimitSet hX_sub]
  refine (measurableSet_borel_incSubseqSet_eq (X := X)).union ?_
  exact MeasurableSet.iUnion fun g ↦ (isGδ_strictLimitSet g.1).measurableSet

/-- Theorem 3.8(1) (`\label{charakteryzacja}`, `hard.tex:L101`, exact cardinal form
$|\overline{X}| = \aleph_0$): if $X \subseteq \mathbb{Q} \cap [0, 1]$ satisfies
`#(closure X) = ℵ₀`, then $L_{(X, \le_X)}$ is Borel measurable. -/
theorem measurableSet_borel_incSubseqSet_of_mk_closure_eq_aleph0 {X : Set ℝ}
    (hX : X ⊆ Set.range ((↑) : ℚ → ℝ) ∩ Set.Icc (0 : ℝ) 1)
    (hcard : #(closure X) = Cardinal.aleph0) :
    @MeasurableSet (ℕ → X) (borel (ℕ → X)) (incSubseqSet (· ≤ · : X → X → Prop)) := by
  have hX_cnt : X.Countable :=
    (Set.countable_range ((↑) : ℚ → ℝ)).mono (hX.trans inter_subset_left)
  have hclos : (closure X).Countable :=
    Cardinal.mk_le_aleph0_iff.mp (le_of_eq hcard)
  exact measurableSet_borel_incSubseqSet_of_countable_closure
    (hX.trans inter_subset_right) hX_cnt hclos

/-! #### Condensation Equivalence Relation Proof of Theorem 3.8(2) -/

/-- Two real points have `countableGap X x y` if `closure (X ∩ uIcc x y)` is countable. -/
private def countableGap (X : Set ℝ) (x y : ℝ) : Prop :=
  (closure (X ∩ Set.uIcc x y)).Countable

private lemma countableGap_refl (X : Set ℝ) (x : ℝ) : countableGap X x x := by
  refine (Set.countable_singleton x).mono ?_
  calc closure (X ∩ Set.uIcc x x)
      ⊆ closure ({x} : Set ℝ) :=
        closure_mono (by rw [Set.uIcc_self]; exact inter_subset_right)
    _ = {x} := isClosed_singleton.closure_eq

private lemma countableGap_symm {X : Set ℝ} {x y : ℝ} (h : countableGap X x y) :
    countableGap X y x := by
  simpa only [countableGap, Set.uIcc_comm] using h

private lemma countableGap_trans {X : Set ℝ} {x y z : ℝ}
    (hxy : countableGap X x y) (hyz : countableGap X y z) : countableGap X x z := by
  have hsub : X ∩ Set.uIcc x z ⊆ (X ∩ Set.uIcc x y) ∪ (X ∩ Set.uIcc y z) := by
    intro t ⟨htX, ht_xz⟩
    rcases Set.uIcc_subset_uIcc_union_uIcc ht_xz with ht_xy | ht_yz
    · exact Or.inl ⟨htX, ht_xy⟩
    · exact Or.inr ⟨htX, ht_yz⟩
  have hclos : closure (X ∩ Set.uIcc x z) ⊆
      closure (X ∩ Set.uIcc x y) ∪ closure (X ∩ Set.uIcc y z) :=
    (closure_mono hsub).trans (le_of_eq closure_union)
  exact (hxy.union hyz).mono hclos

private lemma countableGap_of_mem_uIcc {X : Set ℝ} {x y w : ℝ}
    (hw : w ∈ Set.uIcc x y) (hxy : countableGap X x y) : countableGap X x w := by
  have hsub : Set.uIcc x w ⊆ Set.uIcc x y :=
    Set.uIcc_subset_uIcc_left hw
  exact hxy.mono (closure_mono (inter_subset_inter_right X hsub))

private lemma countable_closure_of_pairwise_countableGap {X S : Set ℝ}
    (hSX : S ⊆ X) (hbdd_lo : BddBelow S) (hbdd_hi : BddAbove S)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, countableGap X x y) :
    (closure S).Countable := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  let α : ℝ := sInf S
  let β : ℝ := sSup S
  have hsub_Icc : closure S ⊆ Set.Icc α β :=
    isClosed_Icc.closure_subset_iff.mpr fun s hs ↦ ⟨csInf_le hbdd_lo hs, le_csSup hbdd_hi hs⟩
  let U : ℕ → Set ℝ := fun n ↦ Set.Ioo (α + 1 / ((n : ℝ) + 1)) (β - 1 / ((n : ℝ) + 1))
  have hcover : closure S ⊆ {α, β} ∪ ⋃ n : ℕ, closure (S ∩ U n) := by
    intro z hz
    have hz_Icc := hsub_Icc hz
    by_cases hzα : z = α
    · exact Or.inl (by simp [hzα])
    by_cases hzβ : z = β
    · exact Or.inl (by simp [hzβ])
    have hz_lt : α < z ∧ z < β :=
      ⟨lt_of_le_of_ne hz_Icc.1 (Ne.symm hzα), lt_of_le_of_ne hz_Icc.2 hzβ⟩
    obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt (sub_pos.mpr hz_lt.1)
    obtain ⟨n₂, hn₂⟩ := exists_nat_one_div_lt (sub_pos.mpr hz_lt.2)
    let n : ℕ := max n₁ n₂
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((n₁ : ℝ) + 1) := by
      have hn1 : (n₁ : ℝ) + 1 ≤ (n : ℝ) + 1 := by
        exact_mod_cast Nat.add_le_add_right (le_max_left _ _) 1
      exact one_div_le_one_div_of_le (by positivity) hn1
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 / ((n₂ : ℝ) + 1) := by
      have hn2 : (n₂ : ℝ) + 1 ≤ (n : ℝ) + 1 := by
        exact_mod_cast Nat.add_le_add_right (le_max_right _ _) 1
      exact one_div_le_one_div_of_le (by positivity) hn2
    have hzU : z ∈ U n := ⟨by linarith, by linarith⟩
    refine Or.inr (mem_iUnion.mpr ⟨n, ?_⟩)
    rw [mem_closure_iff] at hz ⊢
    intro V hV hzV
    obtain ⟨w, ⟨hwV, hwU⟩, hwS⟩ := hz (V ∩ U n) (hV.inter isOpen_Ioo) ⟨hzV, hzU⟩
    exact ⟨w, hwV, hwS, hwU⟩
  have hpiece : ∀ n : ℕ, (closure (S ∩ U n)).Countable := fun n ↦ by
    rcases (S ∩ U n).eq_empty_or_nonempty with hemp | ⟨s₀, _, hs₀U⟩
    · simp [hemp]
    · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨p, hpS, hp_lt⟩ := exists_lt_of_csInf_lt hne (by linarith : α < α + 1 / ((n : ℝ) + 1))
      obtain ⟨q, hqS, hq_gt⟩ := exists_lt_of_lt_csSup hne (by linarith : β - 1 / ((n : ℝ) + 1) < β)
      have hsub_pq : S ∩ U n ⊆ X ∩ Set.uIcc p q := by
        intro s ⟨hsS, hsU⟩
        have hps : p ≤ s := le_of_lt (lt_trans hp_lt hsU.1)
        have hsq : s ≤ q := le_of_lt (lt_trans hsU.2 hq_gt)
        exact ⟨hSX hsS, Set.uIcc_of_le (le_trans hps hsq) ▸ ⟨hps, hsq⟩⟩
      exact (hpair p hpS q hqS).mono (closure_mono hsub_pq)
  have hpair_cnt : ({α, β} : Set ℝ).Countable :=
    (Set.countable_singleton β).insert α
  exact (hpair_cnt.union (countable_iUnion hpiece)).mono hcover

/-- Theorem 3.8(2) (`\label{charakteryzacja}`, `hard.tex:L102`, general uncountable-closure form):
if $X \subseteq \mathbb{R}$ is bounded (`BddBelow X` and `BddAbove X`) and $\overline{X}$ is
uncountable, then $X$ contains a nontrivial $\le$-dense subset. -/
theorem hasDenseSubset_of_not_countable_closure {X : Set ℝ}
    (hbdd_lo : BddBelow X) (hbdd_hi : BddAbove X) (hunc : ¬ (closure X).Countable) :
    HasDenseSubset X := by
  let s : Setoid X :=
    { r := fun a b ↦ countableGap X a.1 b.1
      iseqv := ⟨fun a ↦ countableGap_refl X a.1,
        fun h ↦ countableGap_symm h,
        fun h₁ h₂ ↦ countableGap_trans h₁ h₂⟩ }
  let rep : Quotient s → X := Quotient.out
  let P : Set ℝ := Subtype.val '' Set.range rep
  have hP_sub : P ⊆ X := by
    rintro _ ⟨x, _, rfl⟩
    exact x.2
  have hrep_equiv : ∀ x : X, countableGap X x.1 (rep (Quotient.mk s x)).1 := fun x ↦ by
    have heq : Quotient.mk s (rep (Quotient.mk s x)) = Quotient.mk s x :=
      Quotient.out_eq (Quotient.mk s x)
    exact countableGap_symm (Quotient.exact heq)
  have hrep_mem : ∀ x : X, (rep (Quotient.mk s x)).1 ∈ P := fun x ↦
    ⟨rep (Quotient.mk s x), mem_range_self _, rfl⟩
  have hP_not_gap : ∀ {a b : ℝ}, a ∈ P → b ∈ P → a < b → ¬ countableGap X a b := by
    rintro _ _ ⟨_, ⟨q₁, rfl⟩, rfl⟩ ⟨_, ⟨q₂, rfl⟩, rfl⟩ hab hgap
    have hq_eq : q₁ = q₂ := by
      rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
      exact Quotient.sound hgap
    subst hq_eq
    exact lt_irrefl _ hab
  -- `P` must have at least two distinct elements, else `closure X` would be countable
  have hP_nontriv : ∃ a ∈ P, ∃ b ∈ P, a < b := by
    by_contra hsub_single
    push Not at hsub_single
    have hall_gap : ∀ x ∈ X, ∀ y ∈ X, countableGap X x y := by
      intro x hx y hy
      let rx := (rep (Quotient.mk s ⟨x, hx⟩)).1
      let ry := (rep (Quotient.mk s ⟨y, hy⟩)).1
      have hrxP : rx ∈ P := hrep_mem ⟨x, hx⟩
      have hryP : ry ∈ P := hrep_mem ⟨y, hy⟩
      have hr_eq : rx = ry :=
        le_antisymm (hsub_single ry hryP rx hrxP) (hsub_single rx hrxP ry hryP)
      have hx_rx : countableGap X x rx := hrep_equiv ⟨x, hx⟩
      have hy_ry : countableGap X y ry := hrep_equiv ⟨y, hy⟩
      rw [← hr_eq] at hy_ry
      exact countableGap_trans hx_rx (countableGap_symm hy_ry)
    exact hunc (countable_closure_of_pairwise_countableGap Subset.rfl hbdd_lo hbdd_hi hall_gap)
  -- `P` is densely ordered
  have hP_dense : ∀ a ∈ P, ∀ b ∈ P, a < b → ∃ c ∈ P, a < c ∧ c < b := by
    intro a haP b hbP hab
    have hnot_ab : ¬ countableGap X a b := hP_not_gap haP hbP hab
    by_contra hno_mid
    push Not at hno_mid
    let A : Set ℝ := {x ∈ X ∩ Set.Icc a b | countableGap X x a}
    let B : Set ℝ := {x ∈ X ∩ Set.Icc a b | countableGap X x b}
    have hcov_ab : X ∩ Set.uIcc a b ⊆ A ∪ B := by
      rw [Set.uIcc_of_le (le_of_lt hab)]
      intro x ⟨hxX, hax, hxb⟩
      let c : ℝ := (rep (Quotient.mk s ⟨x, hxX⟩)).1
      have hcP : c ∈ P := hrep_mem ⟨x, hxX⟩
      have hxc : countableGap X x c := hrep_equiv ⟨x, hxX⟩
      by_cases hca : c ≤ a
      · left
        refine ⟨⟨hxX, hax, hxb⟩, ?_⟩
        have ha_in : a ∈ Set.uIcc x c := by
          rw [Set.uIcc_comm, Set.uIcc_of_le (le_trans hca hax)]
          exact ⟨hca, hax⟩
        exact countableGap_of_mem_uIcc ha_in hxc
      · have hac : a < c := lt_of_not_ge hca
        have hbc : b ≤ c := hno_mid c hcP hac
        right
        refine ⟨⟨hxX, hax, hxb⟩, ?_⟩
        have hb_in : b ∈ Set.uIcc x c := by
          rw [Set.uIcc_of_le (le_trans hxb hbc)]
          exact ⟨hxb, hbc⟩
        exact countableGap_of_mem_uIcc hb_in hxc
    have hA_cnt : (closure A).Countable :=
      countable_closure_of_pairwise_countableGap
        (fun x hx ↦ hx.1.1)
        ⟨a, fun x hx ↦ hx.1.2.1⟩
        ⟨b, fun x hx ↦ hx.1.2.2⟩
        (fun x hx y hy ↦ countableGap_trans hx.2 (countableGap_symm hy.2))
    have hB_cnt : (closure B).Countable :=
      countable_closure_of_pairwise_countableGap
        (fun x hx ↦ hx.1.1)
        ⟨a, fun x hx ↦ hx.1.2.1⟩
        ⟨b, fun x hx ↦ hx.1.2.2⟩
        (fun x hx y hy ↦ countableGap_trans hx.2 (countableGap_symm hy.2))
    have hab_cnt : countableGap X a b := by
      refine (hA_cnt.union hB_cnt).mono ?_
      exact (closure_mono hcov_ab).trans (le_of_eq closure_union)
    exact hnot_ab hab_cnt
  -- Lift `P ⊆ X` to a subset of the subtype `X`
  rw [hasDenseSubset_iff_exists_set]
  rcases hP_nontriv with ⟨a, haP, b, hbP, hab⟩
  refine ⟨{x : X | x.1 ∈ P},
    ⟨⟨a, hP_sub haP⟩, haP, ⟨b, hP_sub hbP⟩, hbP, hab⟩,
    fun u huP v hvP (huv : (u : ℝ) < (v : ℝ)) ↦ ?_⟩
  obtain ⟨c, hcP, huc, hcv⟩ := hP_dense u.1 huP v.1 hvP huv
  exact ⟨⟨c, hP_sub hcP⟩, hcP, huc, hcv⟩

/-- Theorem 3.8(2) (`\label{charakteryzacja}`, `hard.tex:L102`, exact cardinal form
$|\overline{X}| = \mathfrak{c}$): if $X \subseteq \mathbb{Q} \cap [0, 1]$ satisfies
`#(closure X) = Cardinal.continuum`, then $X$ contains a nontrivial $\le_X$-dense subset. -/
theorem hasDenseSubset_of_mk_closure_eq_continuum {X : Set ℝ}
    (hX : X ⊆ Set.range ((↑) : ℚ → ℝ) ∩ Set.Icc (0 : ℝ) 1)
    (hcard : #(closure X) = Cardinal.continuum) :
    HasDenseSubset X := by
  have hbdd_lo : BddBelow X := ⟨0, fun x hx ↦ (hX hx).2.1⟩
  have hbdd_hi : BddAbove X := ⟨1, fun x hx ↦ (hX hx).2.2⟩
  have hunc : ¬ (closure X).Countable := by
    intro hcnt
    have hle : #(closure X) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0_iff.mpr hcnt
    rw [hcard] at hle
    exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum
  exact hasDenseSubset_of_not_countable_closure hbdd_lo hbdd_hi hunc

/-- Theorem 3.8 (`\label{charakteryzacja}`, `hard.tex:L98-104`, combined two-case statement):
for every $X \subseteq \mathbb{Q} \cap [0, 1]$, either $\overline{X}$ is countable and
$L_{(X, \le_X)}$ is Borel measurable, or $\#\overline{X} = \mathfrak{c}$ and $X$ contains a
nontrivial $\le_X$-dense subset. -/
theorem characterization_rat_unitInterval {X : Set ℝ}
    (hX : X ⊆ Set.range ((↑) : ℚ → ℝ) ∩ Set.Icc (0 : ℝ) 1) :
    ((closure X).Countable ∧
        @MeasurableSet (ℕ → X) (borel (ℕ → X)) (incSubseqSet (· ≤ · : X → X → Prop))) ∨
      (#(closure X) = Cardinal.continuum ∧ HasDenseSubset X) := by
  rcases closure_countable_or_mk_eq_continuum X with hcnt | hcont
  · left
    have hX_cnt : X.Countable :=
      (Set.countable_range ((↑) : ℚ → ℝ)).mono (hX.trans inter_subset_left)
    exact ⟨hcnt, measurableSet_borel_incSubseqSet_of_countable_closure
      (hX.trans inter_subset_right) hX_cnt hcnt⟩
  · exact Or.inr ⟨hcont, hasDenseSubset_of_mk_closure_eq_continuum hX hcont⟩

end Theorem38Characterization

/-! ### 3. Theorem 3.9 and Corollary 3.10 ($\le_{\mathrm{lex}}$ on $2^{<\omega}$)
-/

section LinearOrderCharacterization

private instance instNontrivialIooRatUnit : Nontrivial (Set.Ioo (0 : ℚ) 1) :=
  ⟨⟨1 / 3, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩,
    fun h ↦ by
      have hval := congrArg Subtype.val h
      norm_num at hval⟩

private instance instDenselyOrderedIooRatUnit : DenselyOrdered (Set.Ioo (0 : ℚ) 1) :=
  ⟨fun p₁ p₂ hab ↦ by
    rcases p₁ with ⟨a, ha0, _⟩
    rcases p₂ with ⟨b, _, hb1⟩
    have hab' : a < b := hab
    exact ⟨⟨(a + b) / 2, by linarith, by linarith⟩,
      by change a < (a + b) / 2; linarith,
      by change (a + b) / 2 < b; linarith⟩⟩

/-- Every countable linear order embeds into $\mathbb{Q} \cap [0, 1] \subseteq \mathbb{R}$
(`hard.tex:L168`). -/
theorem exists_orderEmbedding_rat_unitInterval (X : Type*) [LinearOrder X] [Countable X] :
    ∃ j : X ↪o ℝ, Set.range j ⊆ Set.range ((↑) : ℚ → ℝ) ∩ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨e⟩ := Order.embedding_from_countable_to_dense X (Set.Ioo (0 : ℚ) 1)
  let castEmb : ℚ ↪o ℝ := OrderEmbedding.ofStrictMono ((↑) : ℚ → ℝ) fun _ _ h ↦ by exact_mod_cast h
  let j : X ↪o ℝ := (e.trans (OrderEmbedding.subtype _)).trans castEmb
  refine ⟨j, ?_⟩
  rintro _ ⟨x, rfl⟩
  have hmem := (e x).2
  have hjx : j x = ((e x).1 : ℝ) := rfl
  rw [hjx]
  refine ⟨⟨(e x).1, rfl⟩, ?_, ?_⟩
  · exact le_of_lt (by exact_mod_cast hmem.1)
  · exact le_of_lt (by exact_mod_cast hmem.2)

/-- Theorem 3.9 (`\label{linki}`, `hard.tex:L164-171`): for every countable ($T_1$
second-countable) linear order `(X, ≤)`, the set $L_{(X, \le)}$ is
$\boldsymbol{\Sigma}^1_1$-complete if and only if `X` contains a nontrivial `≤`-dense subset. -/
theorem isAnalyticComplete_incSubseqSet_le_iff_hasDenseSubset {X : Type*} [LinearOrder X]
    [TopologicalSpace X] [T1Space X] [SecondCountableTopology X] [Countable X] :
    IsAnalyticComplete (incSubseqSet (· ≤ · : X → X → Prop)) ↔ HasDenseSubset X := by
  refine ⟨fun hcomp ↦ ?_, fun hdense ↦ ?_⟩
  · obtain ⟨j, hj_sub⟩ := exists_orderEmbedding_rat_unitInterval X
    let S : Set ℝ := Set.range j
    let iso : X ≃o S := j.orderIso
    have hS_cnt : Countable S :=
      ((Set.countable_range ((↑) : ℚ → ℝ)).mono (hj_sub.trans inter_subset_left)).to_subtype
    have hS_comp : IsAnalyticComplete (incSubseqSet (· ≤ · : S → S → Prop)) :=
      isAnalyticComplete_incSubseqSet_of_orderIso iso hcomp
    have hS_not_borel :
        ¬ @MeasurableSet (ℕ → S) (borel (ℕ → S)) (incSubseqSet (· ≤ · : S → S → Prop)) :=
      not_borel_of_isAnalyticComplete hS_comp
    rcases characterization_rat_unitInterval hj_sub with ⟨_, hborel⟩ | ⟨_, hdenseS⟩
    · exact absurd hborel hS_not_borel
    · exact (hasDenseSubset_iff_of_orderIso iso).mpr hdenseS
  · obtain ⟨f⟩ := hasDenseSubset_iff_nonempty_rat_orderEmbedding.mp hdense
    exact isAnalyticComplete_incSubseqSet_of_rel_iff f
      (fun a b ↦ (f.le_iff_le (a := a) (b := b)).symm)
      isAnalyticComplete_incSubseqSet_rat_le

/-- Concrete negative specialization of Theorem 3.9: $L_{(\mathbb{Z}, \le)}$ is not
$\boldsymbol{\Sigma}^1_1$-complete. -/
theorem not_isAnalyticComplete_incSubseqSet_int_le :
    ¬ IsAnalyticComplete (incSubseqSet ((· ≤ ·) : ℤ → ℤ → Prop)) := by
  rw [isAnalyticComplete_incSubseqSet_le_iff_hasDenseSubset]
  exact not_hasDenseSubset_int

/-! #### Corollary 3.10: Lexicographical Order $\le_{\mathrm{lex}}$ on $2^{<\omega}$ -/

/-- Standard lexicographical order $\le_{\mathrm{lex}}$ on $2^{<\omega}$ (`List Bool`,
`hard.tex:L173`), matching Mathlib's `LinearOrder (List Bool)`. -/
def listBoolLexLe (x y : List Bool) : Prop :=
  x ≤ y

lemma listBoolLexLe_def (x y : List Bool) : listBoolLexLe x y = (x ≤ y) := rfl

@[simp, grind =]
lemma listBoolLexLe_iff {x y : List Bool} : listBoolLexLe x y ↔ x ≤ y := Iff.rfl

private lemma list_lt_append_of_ne_nil : ∀ {u w : List Bool}, w ≠ [] →
    (u : List Bool) < u ++ w
  | [], [], hw => absurd rfl hw
  | [], _ :: _, _ => List.Lex.nil
  | _ :: _, _, hw => List.Lex.cons (list_lt_append_of_ne_nil hw)

private lemma list_append_lt_append_left : ∀ {p u v : List Bool},
    (u : List Bool) < v → p ++ u < p ++ v
  | [], _, _, h => h
  | _ :: _, _, _, h => List.Lex.cons (list_append_lt_append_left h)

private lemma list_append_lt_of_lt_of_not_prefix : ∀ {u v w : List Bool},
    (u : List Bool) < v → ¬ (u <+: v) → u ++ w < v
  | [], _, _, _, hnp => absurd List.nil_prefix hnp
  | _ :: _, [], _, hlt, _ => nomatch (show List.Lex (· < ·) _ [] from hlt)
  | a :: u, b :: v, w, hlt, hnp => by
    rcases (show List.Lex (· < ·) (a :: u) (b :: v) from hlt) with _ | hab | hlt'
    · exact List.Lex.rel hab
    · exact List.Lex.cons (list_append_lt_of_lt_of_not_prefix hlt'
        fun hp ↦ hnp (List.cons_prefix_cons.mpr ⟨rfl, hp⟩))

private lemma list_zeros_false_true_lt_append_true : ∀ r : List Bool,
    (List.replicate r.length false ++ [false, true] : List Bool) < r ++ [true]
  | [] => List.Lex.rel (by decide : false < true)
  | false :: r => List.Lex.cons (list_zeros_false_true_lt_append_true r)
  | true :: _ => List.Lex.rel (by decide : false < true)

/-- Proof in `hard.tex:L176-182`: the subset $A = \{x \string^ 1 : x \in 2^{<\omega}\}$ of binary
words ending in `1` (`true`) is a nontrivial $\le_{\mathrm{lex}}$-dense subset of `List Bool`. -/
theorem hasDenseSubset_lex_listBool : HasDenseSubset (List Bool) := by
  rw [hasDenseSubset_iff_exists_set]
  let A : Set (List Bool) := {w | ∃ x : List Bool, w = x ++ [true]}
  refine ⟨A, ⟨[false, true], ⟨[false], rfl⟩, [true], ⟨[], rfl⟩,
    List.Lex.rel (by decide : false < true)⟩, ?_⟩
  rintro _ ⟨σ, rfl⟩ _ ⟨τ, rfl⟩ hlt
  by_cases hpref : (σ ++ [true]) <+: (τ ++ [true])
  · have hne : σ ++ [true] ≠ τ ++ [true] := fun heq ↦ lt_irrefl _ (heq ▸ hlt)
    have hlen_lt : (σ ++ [true]).length < (τ ++ [true]).length := by
      refine lt_of_le_of_ne hpref.length_le fun hlen_eq ↦ hne ?_
      rcases hpref with ⟨rem, hrem⟩
      have hrem0 : rem.length = 0 := by
        have hsum := congrArg List.length hrem
        simp only [List.length_append] at hsum hlen_eq
        omega
      rw [← hrem, List.eq_nil_of_length_eq_zero hrem0, List.append_nil]
    have hlen_le_τ : (σ ++ [true]).length ≤ τ.length := by
      simp at hlen_lt ⊢
      omega
    have hpref_τ : (σ ++ [true]) <+: τ := by
      rcases hpref with ⟨rem, hrem⟩
      have htake : (τ ++ [true]).take (σ ++ [true]).length = σ ++ [true] := by
        rw [← hrem, List.take_append_of_le_length (le_refl _), List.take_length]
      rw [List.take_append_of_le_length hlen_le_τ] at htake
      exact htake ▸ List.take_prefix _ τ
    rcases hpref_τ with ⟨r, hr⟩
    let midPrefix : List Bool := σ ++ [true] ++ List.replicate (r.length + 1) false
    refine ⟨midPrefix ++ [true], ⟨midPrefix, rfl⟩, ?_, ?_⟩
    · have heq : midPrefix ++ [true] =
          (σ ++ [true]) ++ (List.replicate (r.length + 1) false ++ [true]) := by
        simp [midPrefix, List.append_assoc]
      rw [heq]
      exact list_lt_append_of_ne_nil (by simp)
    · have hmid_eq : midPrefix ++ [true] =
          (σ ++ [true]) ++ (List.replicate r.length false ++ [false, true]) := by
        simp [midPrefix, List.replicate_succ', List.append_assoc]
      have hτ_eq : τ ++ [true] = (σ ++ [true]) ++ (r ++ [true]) := by
        rw [← hr, List.append_assoc]
      rw [hmid_eq, hτ_eq]
      exact list_append_lt_append_left (list_zeros_false_true_lt_append_true r)
  · refine ⟨(σ ++ [true]) ++ [true], ⟨σ ++ [true], rfl⟩,
      list_lt_append_of_ne_nil (by simp),
      list_append_lt_of_lt_of_not_prefix hlt hpref⟩

/-- Corollary 3.10 (`hard.tex:L172-184`): let $\le_{\mathrm{lex}}$ be the lexicographical order on
$2^{<\omega}$ (`List Bool`). Then $L_{(2^{<\omega}, \le_{\mathrm{lex}})}$ is
$\boldsymbol{\Sigma}^1_1$-complete in $(2^{<\omega})^\omega$. -/
theorem isAnalyticComplete_incSubseqSet_listBool_lex :
    IsAnalyticComplete (incSubseqSet listBoolLexLe) :=
  isAnalyticComplete_incSubseqSet_le_iff_hasDenseSubset.mpr hasDenseSubset_lex_listBool

end LinearOrderCharacterization

end Papers.arxiv_2305_11333

end
