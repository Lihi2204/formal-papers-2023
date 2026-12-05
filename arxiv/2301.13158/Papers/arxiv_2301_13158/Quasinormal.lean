module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boaz Tsaban, "Selection principles and
   proofs from the Book", arXiv:2301.13158, https://arxiv.org/abs/2301.13158v1, DOI:
   https://doi.org/10.4153/S0008439523000905. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13158.PointFiniteCovers
public import PaperLib.Topology.SelectionPrinciples.Basic
public import PaperLib.Topology.SelectionPrinciples.Covers
public import PaperLib.Topology.SelectionPrinciples.FunctionFamily
public import PaperLib.Topology.SelectionPrinciples.QuasiNormal

import Mathlib.Data.Nat.Pairing

/-!
# The Quasinormal Convergence Theorem ($\alpha_1$ and $\mathrm{C}_p(X)$ Characterization)

Formalization of Lemma 2.3, Theorem 2.4, and Theorem 2.1 in Section 2 of Boaz Tsaban, *"Selection
principles and proofs from the Book"* (`arXiv:2301.13158`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
Real sets, `pointFiniteOpenCovers`, and Lemma 2.2 live in
`Papers.arxiv_2301_13158.PointFiniteCovers`; the Gerlits--Nagy space $\mathrm{T}(X)$ and
Theorem 2.5 live in `Papers.arxiv_2301_13158.GerlitsNagy`.

## Main declarations

- `IsAlphaOneSpace`, `seqDirectSum`, `tendsto_seqDirectSum_iff`,
  `IsAlphaOneSpace.exists_tail_tendsto_seqDirectSum`:
  Arhangel'ski\u{\i}'s $\alpha_1$ property and Lemma 2.3.
- `hasSingleSelection_pointFiniteOpenCovers_of_piece_decomp`,
  `isAlphaOneSpace_continuousRealFuns_iff`, `isQNSpace_iff_isAlphaOneSpace_continuousRealFuns`,
  `isQNSpace_iff_forall_borelMeasurable_nat_isEventuallyBoundedSeq_of_isRealSet`,
  `isAlphaOneSpace_continuousRealFuns_nat`, `not_isAlphaOneSpace_continuousRealFuns_baire`:
  Theorem 2.4, Theorem 2.1, and positive/negative witnesses.
-/

public section

namespace Papers.arxiv_2301_13158

open Filter Set
open scoped Topology

/-! ### Shared measurability and combinatorial helpers -/

section Helpers

private lemma exists_forall_ge_notMem_of_finite {S : Set ℕ} (hS : S.Finite) :
    ∃ N : ℕ, ∀ m ≥ N, m ∉ S := by
  by_cases hne : S.Nonempty
  · obtain ⟨M, hM⟩ := hS.bddAbove
    exact ⟨M + 1, fun _ hm hxm ↦ Nat.not_succ_le_self M ((hM hxm).trans' hm)⟩
  · rw [not_nonempty_iff_eq_empty] at hne
    exact ⟨0, fun _ _ hxm ↦ by rw [hne] at hxm; exact hxm⟩

private noncomputable def enumCountableInfinite {α : Type*} {S : Set α}
    (hcnt : S.Countable) (hinf : S.Infinite) : ℕ ≃ S :=
  have : Countable S := hcnt.to_subtype
  have : Infinite S := hinf.to_subtype
  Classical.choice nonempty_equiv_of_countable

private lemma exists_enum_countable_infinite {α : Type*} {S : Set α}
    (hcnt : S.Countable) (hinf : S.Infinite) :
    ∃ f : ℕ → α, Function.Injective f ∧ range f = S := by
  let e := enumCountableInfinite hcnt hinf
  exact ⟨fun n ↦ (e n).1, Subtype.val_injective.comp e.injective,
    Set.ext fun x ↦ ⟨fun ⟨n, hn⟩ ↦ hn ▸ (e n).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩⟩

private lemma measurable_natSeq_of_measurableSet_le {X : Type*} [MeasurableSpace X]
    (g : X → ℕ → ℕ) (hle : ∀ n M : ℕ, MeasurableSet {x : X | g x n ≤ M}) :
    Measurable g :=
  Measurable.of_eval fun n ↦ measurable_to_countable fun x₀ ↦ by
    rcases hgx : g x₀ n with _ | M
    · simpa [show (fun x ↦ g x n) ⁻¹' {0} = {x : X | g x n ≤ 0} by ext; simp] using hle n 0
    · have heq : (fun x ↦ g x n) ⁻¹' {M + 1} =
          {x : X | g x n ≤ M + 1} \ {x : X | g x n ≤ M} := by
        ext x; simp only [mem_preimage, mem_singleton_iff, Set.mem_sdiff, mem_ofPred_eq]; omega
      exact heq ▸ (hle n (M + 1)).diff (hle n M)

private lemma exists_injective_selection_ge {α : Type*} (a : ℕ → ℕ → α)
    (ha : ∀ n, Function.Injective (a n)) (b : ℕ → ℕ) :
    ∃ u : ℕ → α, Function.Injective u ∧ ∀ n, ∃ m ≥ b n, u n = a n m := by
  classical
  have hex : ∀ (n : ℕ) (S : Finset α), ∃ m, b n ≤ m ∧ a n m ∉ S := fun n S ↦ by
    by_contra hall; push Not at hall
    exact (infinite_range_of_injective ((ha n).comp fun _ _ h ↦ Nat.add_right_cancel h))
      (S.finite_toSet.subset (range_subset_iff.mpr fun k ↦ hall (k + b n) (Nat.le_add_left _ _)))
  have : ∀ (n : ℕ) (S : Finset α), DecidablePred fun m ↦ b n ≤ m ∧ a n m ∉ S :=
    fun _ _ ↦ Classical.decPred _
  let step : ℕ → Finset α := Nat.rec ∅ fun n prev ↦ insert (a n (Nat.find (hex n prev))) prev
  let mIdx : ℕ → ℕ := fun n ↦ Nat.find (hex n (step n))
  have hstep : ∀ {i n : ℕ}, i < n → a i (mIdx i) ∈ step n := fun {i n} hin ↦ by
    induction hin with
    | refl => exact Finset.mem_insert_self _ _
    | step _ ih => exact Finset.mem_insert_of_mem ih
  refine ⟨fun n ↦ a n (mIdx n), fun i j hij ↦ ?_,
    fun n ↦ ⟨mIdx n, (Nat.find_spec (hex n (step n))).1, rfl⟩⟩
  have hij' : a i (mIdx i) = a j (mIdx j) := hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact absurd (hij' ▸ hstep hlt) (Nat.find_spec (hex j (step j))).2
  · rfl
  · exact absurd (hij'.symm ▸ hstep hgt) (Nat.find_spec (hex i (step i))).2

private lemma exists_pairwise_disjoint_infinite_subfamilies {α : Type*} {A : ℕ → Set α}
    (hcnt : ∀ n, (A n).Countable) (hinf : ∀ n, (A n).Infinite) :
    ∃ B : ℕ → Set α, (∀ n, B n ⊆ A n) ∧ (∀ n, (B n).Countable) ∧
      (∀ n, (B n).Infinite) ∧ Pairwise fun i j ↦ Disjoint (B i) (B j) := by
  classical
  choose e he_inj he_rng using fun n ↦ exists_enum_countable_infinite (hcnt n) (hinf n)
  obtain ⟨pick, hpick_inj, hpick_spec⟩ := exists_injective_selection_ge
    (fun k m ↦ e (Nat.unpair k).1 m) (fun k ↦ he_inj (Nat.unpair k).1) (fun _ ↦ 0)
  let b : ℕ → ℕ → α := fun n m ↦ pick (Nat.pair n m)
  refine ⟨fun n ↦ range (b n), ?_, fun n ↦ countable_range (b n), ?_, ?_⟩
  · rintro n _ ⟨m, rfl⟩
    obtain ⟨j, _, hj⟩ := hpick_spec (Nat.pair n m)
    rw [← he_rng n]; exact ⟨j, by simp [b, hj]⟩
  · exact fun n ↦ infinite_range_of_injective fun m₁ m₂ hm ↦
      (Nat.pair_eq_pair.mp (hpick_inj hm)).2
  · intro i j hij; rw [disjoint_left]
    rintro _ ⟨m₁, rfl⟩ ⟨m₂, hm₂⟩
    exact hij (Nat.pair_eq_pair.mp (hpick_inj hm₂.symm)).1

private lemma isClopen_continuous_indicator_one {X : Type*} [TopologicalSpace X]
    {A : Set X} (hA : IsClopen A) : Continuous (A.indicator (fun _ : X ↦ (1 : ℝ))) := by
  classical
  refine continuous_def.mpr fun U _ ↦ ?_
  by_cases h0 : (0 : ℝ) ∈ U <;> by_cases h1 : (1 : ℝ) ∈ U
  · convert isOpen_univ using 1; ext x; by_cases hx : x ∈ A <;> simp [hx, h0, h1]
  · convert hA.isClosed.isOpen_compl using 1; ext x; by_cases hx : x ∈ A <;> simp [hx, h0, h1]
  · convert hA.isOpen using 1; ext x; by_cases hx : x ∈ A <;> simp [hx, h0, h1]
  · convert isOpen_empty using 1; ext x; by_cases hx : x ∈ A <;> simp [hx, h0, h1]

end Helpers

/-! ### Arhangel'ski\u{\i}'s $\alpha_1$ property and Lemma 2.3 -/

section AlphaOne

/-- A topological space $Y$ has Arhangel'ski\u{\i}'s **$\alpha_1$ property** if for every sequence
$s : \mathbb{N} \to (\mathbb{N} \to Y)$ of sequences converging to the same point $p \in Y$, there
exists a sequence $t : \mathbb{N} \to Y$ converging to $p$ such that
$\mathrm{range}(s_n) \setminus \mathrm{range}(t)$ is finite for every $n \in \mathbb{N}$. -/
def IsAlphaOneSpace (Y : Type*) [TopologicalSpace Y] : Prop :=
  ∀ (s : ℕ → ℕ → Y) (p : Y),
    (∀ n : ℕ, Filter.Tendsto (s n) Filter.atTop (nhds p)) →
    ∃ t : ℕ → Y, Filter.Tendsto t Filter.atTop (nhds p) ∧
      ∀ n : ℕ, (range (s n) \ range t).Finite

theorem isAlphaOneSpace_def (Y : Type*) [TopologicalSpace Y] : IsAlphaOneSpace Y =
    (∀ (s : ℕ → ℕ → Y) (p : Y), (∀ n : ℕ, Filter.Tendsto (s n) Filter.atTop (nhds p)) →
      ∃ t : ℕ → Y, Filter.Tendsto t Filter.atTop (nhds p) ∧
        ∀ n : ℕ, (range (s n) \ range t).Finite) := by rfl

@[simp, grind =]
theorem isAlphaOneSpace_iff {Y : Type*} [TopologicalSpace Y] : IsAlphaOneSpace Y ↔
    ∀ (s : ℕ → ℕ → Y) (p : Y), (∀ n : ℕ, Filter.Tendsto (s n) Filter.atTop (nhds p)) →
      ∃ t : ℕ → Y, Filter.Tendsto t Filter.atTop (nhds p) ∧
        ∀ n : ℕ, (range (s n) \ range t).Finite := by rfl

/-- Direct sum $\bigsqcup_{n=0}^{\infty} s_n$ of a sequence of sequences $s : \mathbb{N} \to
(\mathbb{N} \to Y)$, indexed via Cantor's pairing bijection `Nat.unpair`. -/
def seqDirectSum {Y : Type*} (s : ℕ → ℕ → Y) (k : ℕ) : Y :=
  s (Nat.unpair k).1 (Nat.unpair k).2

theorem seqDirectSum_def {Y : Type*} (s : ℕ → ℕ → Y) (k : ℕ) :
    seqDirectSum s k = s (Nat.unpair k).1 (Nat.unpair k).2 := by rfl

@[simp, grind =]
theorem seqDirectSum_pair {Y : Type*} (s : ℕ → ℕ → Y) (n m : ℕ) :
    seqDirectSum s (Nat.pair n m) = s n m := by simp [seqDirectSum_def]

private lemma finite_sdiff_range_seqDirectSum_tail {Y : Type*} (s : ℕ → ℕ → Y) (k : ℕ → ℕ)
    (n : ℕ) : (range (s n) \ range (seqDirectSum fun i m ↦ s i (m + k i))).Finite := by
  refine ((finite_lt_nat (k n)).image (s n)).subset ?_
  rintro _ ⟨⟨m, rfl⟩, hnot⟩
  refine ⟨m, ?_, rfl⟩
  exact not_le.mp fun (hge : k n ≤
    m) ↦ hnot ⟨Nat.pair n (m - k n), by simp [Nat.sub_add_cancel hge]⟩

/-- Characterization of convergence of the direct sum $\bigsqcup_{n=0}^{\infty} s_n$ to $p$. -/
theorem tendsto_seqDirectSum_iff {Y : Type*} [TopologicalSpace Y]
    {s : ℕ → ℕ → Y} {p : Y} :
    Filter.Tendsto (seqDirectSum s) Filter.atTop (nhds p) ↔
      (∀ n : ℕ, Filter.Tendsto (s n) Filter.atTop (nhds p)) ∧
      ∀ U ∈ nhds p, ∀ᶠ n in Filter.atTop, range (s n) ⊆ U := by
  refine ⟨fun h ↦ ⟨fun n ↦ ?_, fun U hU ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  · have hpair : Tendsto (fun m : ℕ ↦ Nat.pair n m) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun K ↦ ⟨K, fun m hm ↦ hm.trans (Nat.right_le_pair n m)⟩
    exact (h.comp hpair).congr fun m ↦ seqDirectSum_pair s n m
  · obtain ⟨K, hK⟩ := eventually_atTop.mp (h.eventually hU)
    refine eventually_atTop.mpr
      ⟨((Finset.range K).image fun k ↦ (Nat.unpair k).1).sup id + 1, fun n hn _ ⟨m, hm⟩ ↦ ?_⟩
    have hge : K ≤ Nat.pair n m := not_lt.mp fun hlt ↦ by
      have hn_lt : n < ((Finset.range K).image fun k ↦ (Nat.unpair k).1).sup id + 1 :=
        Nat.lt_succ_of_le (Finset.le_sup (f := id)
          (Finset.mem_image.mpr ⟨Nat.pair n m, Finset.mem_range.mpr hlt, by simp⟩))
      omega
    rw [← hm]; simpa using hK (Nat.pair n m) hge
  · rw [tendsto_def]; intro U hU
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h2 U hU)
    choose M hM using fun n : ℕ ↦ eventually_atTop.mp ((h1 n).eventually hU)
    refine eventually_atTop.mpr ⟨((Finset.range N).biUnion fun n ↦
      (Finset.range (M n)).image fun m ↦ Nat.pair n m).sup id + 1, fun k hk ↦ ?_⟩
    by_cases hnN : N ≤ (Nat.unpair k).1
    · exact hN (Nat.unpair k).1 hnN ⟨(Nat.unpair k).2, rfl⟩
    · have hmM : M (Nat.unpair k).1 ≤ (Nat.unpair k).2 := not_lt.mp fun hlt ↦ by
        have hk_lt : k < ((Finset.range N).biUnion fun n ↦
            (Finset.range (M n)).image fun m ↦ Nat.pair n m).sup id + 1 :=
          Nat.lt_succ_of_le (Finset.le_sup (f := id)
            (Finset.mem_biUnion.mpr ⟨(Nat.unpair k).1, Finset.mem_range.mpr (not_le.mp hnN),
              (Finset.mem_image (f := fun m ↦ Nat.pair (Nat.unpair k).1 m)).mpr
                ⟨(Nat.unpair k).2, Finset.mem_range.mpr hlt, Nat.pair_unpair k⟩⟩))
        omega
      exact hM (Nat.unpair k).1 (Nat.unpair k).2 hmM

/-- **Lemma 2.3**: In an $\alpha_1$ space $Y$, every sequence $(s_n)_{n \in \mathbb{N}}$ of
sequences converging to the same point $p \in Y$ admits tails $(s_n(m + k_n))_{m \in \mathbb{N}}$
whose direct sum converges to $p$. -/
theorem IsAlphaOneSpace.exists_tail_tendsto_seqDirectSum
    {Y : Type*} [TopologicalSpace Y] (hY : IsAlphaOneSpace Y)
    (s : ℕ → ℕ → Y) (p : Y)
    (hs : ∀ n : ℕ, Filter.Tendsto (s n) Filter.atTop (nhds p)) :
    ∃ k : ℕ → ℕ, Filter.Tendsto (seqDirectSum fun n m ↦ s n (m + k n)) Filter.atTop (nhds p) := by
  classical
  obtain ⟨t, ht, hfin⟩ := hY s p hs
  have havoid : ∀ (n : ℕ) (y : Y), (∃ U ∈ nhds p, y ∉ U) → ∃ M : ℕ, ∀ m ≥ M, s n m ≠ y :=
    fun n y ⟨U, hU, hyU⟩ ↦ let ⟨M, hM⟩ := eventually_atTop.mp ((hs n).eventually hU)
      ⟨M, fun m hm hEq ↦ hyU (hEq ▸ hM m hm)⟩
  let pick : ℕ → Y → ℕ := fun n y ↦
    if hy : ∃ U ∈ nhds p, y ∉ U then Classical.choose (havoid n y hy) else 0
  let k : ℕ → ℕ := fun n ↦
    max ((hfin n).toFinset.sup (pick n)) ((Finset.range (n + 1)).sup fun j ↦ pick n (t j))
  refine ⟨k, tendsto_seqDirectSum_iff.mpr ⟨fun n ↦ (hs n).comp (tendsto_add_atTop_nat (k n)),
    fun U hU ↦ ?_⟩⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually hU)
  refine eventually_atTop.mpr ⟨N, fun n hn _ ⟨m, hm⟩ ↦ ?_⟩
  dsimp only at hm; rw [← hm]
  have havoid_step : ∀ y : Y, y ∉ U → pick n y ≤ k n → s n (m + k n) ≠ y := fun y hyU hle ↦ by
    have hhex : ∃ V ∈ nhds p, y ∉ V := ⟨U, hU, hyU⟩
    have hpick : Classical.choose (havoid n y hhex) ≤ k n := by simpa [pick, hhex] using hle
    exact Classical.choose_spec (havoid n y hhex) (m + k n) (hpick.trans (Nat.le_add_left _ _))
  by_cases hmem : s n (m + k n) ∈ range t
  · obtain ⟨j, hj⟩ := hmem; rw [← hj]
    by_cases hjN : N ≤ j
    · exact hN j hjN
    · by_contra hnotU
      exact havoid_step (t j) hnotU ((Finset.le_sup (f := fun j ↦ pick n (t j))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le ((not_le.mp hjN).le.trans hn)))).trans
        (le_max_right _ _)) hj.symm
  · by_contra hnotU
    exact havoid_step _ hnotU ((Finset.le_sup (f := pick n)
      ((hfin n).mem_toFinset.mpr ⟨⟨m + k n, rfl⟩, hmem⟩)).trans (le_max_left _ _)) rfl

end AlphaOne

/-! ### Function space $\mathrm{C}_p(X)$, Theorems 2.4 and 2.1, and witnesses -/

section ContinuousFunctions

private def strictMonoMajorant (b₀ : ℕ → ℕ) : ℕ → ℕ
  | 0 => b₀ 0
  | k + 1 => max (strictMonoMajorant b₀ k + 1) (b₀ (k + 1))

private lemma le_strictMonoMajorant (b₀ : ℕ → ℕ) : ∀ k, b₀ k ≤ strictMonoMajorant b₀ k
  | 0 => le_rfl
  | _ + 1 => le_max_right _ _

private lemma tendstoQuasiNormally_zero_of_bound {X : Type*} {f : ℕ → X → ℝ} (b₀ : ℕ → ℕ)
    (h : ∀ x : X, ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ n ≥ strictMonoMajorant b₀ j, |f n x| ≤ 1 / (j + 1 : ℝ)) :
    Topology.TendstoQuasiNormally f 0 := by
  classical
  rw [Topology.tendstoQuasiNormally_iff]
  let b := strictMonoMajorant b₀
  have hb : StrictMono b :=
    strictMono_nat_of_lt_succ fun _ ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  let idx : ℕ → ℕ := fun n ↦ (Finset.range (n + 1)).sup fun j ↦ if b j ≤ n then j else 0
  have hle_idx : ∀ {j n : ℕ}, b j ≤ n → j ≤ idx n := fun {j n} hjn ↦ by
    have hj_mem : j ∈ Finset.range (n + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le ((hb.id_le j).trans hjn))
    simpa [idx, hjn] using (Finset.le_sup (f := fun j ↦ if b j ≤ n then j else 0) hj_mem)
  have hb_idx_le : ∀ {n : ℕ}, b 0 ≤ n → b (idx n) ≤ n := fun {n} h0n ↦ by
    suffices ∀ j ∈ Finset.range (n + 1), b (if b j ≤ n then j else 0) ≤ n by
      rcases (Finset.range (n + 1)).eq_empty_or_nonempty with hemp | hne
      · simp [idx, hemp, h0n]
      · obtain ⟨j, hj, hsup⟩ := Finset.exists_mem_eq_sup (Finset.range (n + 1)) hne
          (fun j ↦ if b j ≤ n then j else 0)
        simpa [idx, hsup] using this j hj
    intro j _; split_ifs with hjn <;> assumption
  refine ⟨fun n ↦ 1 / (idx n + 1 : ℝ), Metric.tendsto_atTop.2 fun δ hδ ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨M, hM⟩ := exists_nat_one_div_lt hδ
    refine ⟨b M, fun n hn ↦ ?_⟩
    have := hle_idx hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    exact (show (1 : ℝ) / (idx n + 1 : ℝ) ≤ 1 / (M + 1 : ℝ) by gcongr).trans_lt hM
  · obtain ⟨j₀, hj₀⟩ := h x
    exact eventually_atTop.2 ⟨b j₀, fun n hn ↦ by
      rw [Pi.zero_apply, sub_zero]
      exact hj₀ (idx n) (hle_idx hn) n (hb_idx_le ((hb.monotone (Nat.zero_le j₀)).trans hn))⟩

/-- General piece-decomposition criterion for $S_1(\mathrm{PF}(X), \mathrm{PF}(X))$ via
`seqDirectSum` tails. -/
theorem hasSingleSelection_pointFiniteOpenCovers_of_piece_decomp
    {X : Type*} [TopologicalSpace X] {ι : Type*} (pieceSet : ι → Set X) (P : ι → Prop)
    (hcov_pieces : ∀ U : Set X, IsOpen U → ∃ 𝒲 : Set ι,
      𝒲.Countable ∧ (∀ w ∈ 𝒲, (pieceSet w).Nonempty) ∧
      (∀ w ∈ 𝒲, pieceSet w ⊆ U) ∧
      (Pairwise fun w₁ w₂ : 𝒲 ↦ Disjoint (pieceSet w₁.1) (pieceSet w₂.1)) ∧
      (⋃ w ∈ 𝒲, pieceSet w) = U ∧ ∀ w ∈ 𝒲, P w)
    (h_tail : ∀ 𝒜 : ℕ → Set ι, (∀ n, (𝒜 n).Countable) → (∀ n, (𝒜 n).Infinite) →
      (∀ n x, {w ∈ 𝒜 n | x ∈ pieceSet w}.Finite) → (∀ n, ∀ w ∈ 𝒜 n, P w) →
      ∃ (a : ℕ → ℕ → ι) (k : ℕ → ℕ),
        (∀ n, Function.Injective (a n)) ∧ (∀ n, range (a n) = 𝒜 n) ∧
        ∀ x : X, {q : ℕ | x ∈ pieceSet (seqDirectSum (fun n m ↦ a n (m + k n)) q)}.Finite) :
    Topology.HasSingleSelection (pointFiniteOpenCovers X) (pointFiniteOpenCovers X) := by
  classical
  rw [Topology.hasSingleSelection_iff]
  intro 𝒰₀ h𝒰₀
  obtain ⟨𝒰, h𝒰_sub, h𝒰_cnt, h𝒰_inf, h𝒰_disj⟩ := exists_pairwise_disjoint_infinite_subfamilies
    (fun n ↦ (mem_pointFiniteOpenCovers_iff.mp (h𝒰₀ n)).2.1)
    (fun n ↦ (mem_pointFiniteOpenCovers_iff.mp (h𝒰₀ n)).2.2.1)
  have h𝒰_pf : ∀ n, 𝒰 n ∈ pointFiniteOpenCovers X := fun n ↦
    mem_pointFiniteOpenCovers_iff.mpr
      ⟨fun U hU ↦ (mem_pointFiniteOpenCovers_iff.mp (h𝒰₀ n)).1 U (h𝒰_sub n hU), h𝒰_cnt n,
        h𝒰_inf n, isPointFinite_iff.mpr fun x ↦
          (isPointFinite_iff.mp (mem_pointFiniteOpenCovers_iff.mp (h𝒰₀ n)).2.2.2 x).subset
            fun U hU ↦ ⟨h𝒰_sub n hU.1, hU.2⟩⟩
  choose 𝒲 h𝒲_cnt h𝒲_ne h𝒲_sub h𝒲_disj h𝒲_un h𝒲_P using hcov_pieces
  let pieceOf (n : ℕ) (U : Set X) : Set ι :=
    if hU : U ∈ 𝒰 n then 𝒲 U ((mem_pointFiniteOpenCovers_iff.mp (h𝒰_pf n)).1 U hU) else ∅
  have hpieceOf_eq : ∀ {n : ℕ} {U : Set X} (hU : U ∈ 𝒰 n),
      pieceOf n U = 𝒲 U ((mem_pointFiniteOpenCovers_iff.mp (h𝒰_pf n)).1 U hU) :=
    fun hU ↦ by simp [pieceOf, hU]
  let 𝒜 : ℕ → Set ι := fun n ↦ ⋃ U ∈ 𝒰 n, pieceOf n U
  have h𝒜_cnt : ∀ n, (𝒜 n).Countable := fun n ↦
    (h𝒰_cnt n).biUnion fun U hU ↦ hpieceOf_eq hU ▸ h𝒲_cnt U _
  have h𝒜_inf : ∀ n, (𝒜 n).Infinite := fun n hfin ↦ (h𝒰_inf n) ((hfin.powerset.image
    fun S : Set ι ↦ ⋃ w ∈ S, pieceSet w).subset fun U hU ↦
      ⟨pieceOf n U, fun _ hw ↦ mem_iUnion₂.mpr ⟨U, hU, hw⟩, hpieceOf_eq hU ▸ h𝒲_un U _⟩)
  have h𝒜_pf : ∀ (n : ℕ) (x : X), {w ∈ 𝒜 n | x ∈ pieceSet w}.Finite := fun n x ↦ by
    have hsub : {w ∈ 𝒜 n | x ∈ pieceSet w} ⊆
        ⋃ U ∈ {U ∈ 𝒰 n | x ∈ U}, {w ∈ pieceOf n U | x ∈ pieceSet w} := by
      rintro w ⟨hw, hxw⟩
      obtain ⟨U, hU, hwU⟩ := mem_iUnion₂.mp hw
      have hxU : x ∈ U := (h𝒲_un U ((mem_pointFiniteOpenCovers_iff.mp (h𝒰_pf n)).1 U hU)) ▸
        mem_iUnion₂.mpr ⟨w, hpieceOf_eq hU ▸ hwU, hxw⟩
      exact mem_iUnion₂.mpr ⟨U, ⟨hU, hxU⟩, hwU, hxw⟩
    refine ((isPointFinite_iff.mp (mem_pointFiniteOpenCovers_iff.mp (h𝒰_pf n)).2.2.2 x).biUnion
      fun U hU ↦ Set.Subsingleton.finite fun w₁ hw₁ w₂ hw₂ ↦ ?_).subset hsub
    by_contra hne
    exact disjoint_left.mp (h𝒲_disj U ((mem_pointFiniteOpenCovers_iff.mp (h𝒰_pf n)).1 U hU.1)
      (show (⟨w₁, hpieceOf_eq hU.1 ▸ hw₁.1⟩ : 𝒲 U _) ≠ ⟨w₂, hpieceOf_eq hU.1 ▸ hw₂.1⟩ by
        intro h; exact hne (congrArg Subtype.val h))) hw₁.2 hw₂.2
  obtain ⟨a, k, ha_inj, ha_rng, hb_pf⟩ := h_tail 𝒜 h𝒜_cnt h𝒜_inf h𝒜_pf fun n w hw ↦ by
    obtain ⟨U, hU, hwU⟩ := mem_iUnion₂.mp hw
    exact h𝒲_P U ((mem_pointFiniteOpenCovers_iff.mp (h𝒰_pf n)).1 U hU) w (hpieceOf_eq hU ▸ hwU)
  let b : ℕ → ι := seqDirectSum fun n m ↦ a n (m + k n)
  have hbad_U : ∀ n : ℕ, {U ∈ 𝒰 n | ∃ w ∈ pieceOf n U,
      w ∉ range fun m ↦ a n (m + k n)}.Finite := fun n ↦ by
    let BadW : Set (𝒜 n) := {w : 𝒜 n | w.1 ∉ range fun m ↦ a n (m + k n)}
    have hBadW_fin : BadW.Finite :=
      (((finite_lt_nat (k n)).image (a n)).preimage Subtype.val_injective.injOn).subset
        fun w hw ↦ by
          obtain ⟨m₀, hm₀⟩ := (ha_rng n).symm.subset w.2
          exact ⟨m₀, not_le.mp fun hge ↦ hw ⟨m₀ - k n, by
            dsimp only; rw [Nat.sub_add_cancel hge, hm₀]⟩, hm₀⟩
    have hex_pt : ∀ w : BadW, ∃ x : X, x ∈ pieceSet w.1 := fun w ↦ by
      obtain ⟨U, hU, hwU⟩ := mem_iUnion₂.mp w.1.2
      exact h𝒲_ne U ((mem_pointFiniteOpenCovers_iff.mp (h𝒰_pf n)).1 U hU) w.1
        (hpieceOf_eq hU ▸ hwU)
    have : Finite BadW := hBadW_fin.to_subtype
    refine (finite_iUnion fun w : BadW ↦
      isPointFinite_iff.mp (mem_pointFiniteOpenCovers_iff.mp (h𝒰_pf n)).2.2.2
        (hex_pt w).choose).subset ?_
    rintro U ⟨hU, w, hw, hnot⟩
    let wb : BadW := ⟨⟨w, mem_iUnion₂.mpr ⟨U, hU, hw⟩⟩, hnot⟩
    exact mem_iUnion.mpr ⟨wb, hU,
      h𝒲_sub U ((mem_pointFiniteOpenCovers_iff.mp (h𝒰_pf n)).1 U hU) w
        (hpieceOf_eq hU ▸ hw) (hex_pt wb).choose_spec⟩
  choose u hu_mem hu_notBad using fun n : ℕ ↦
    ((mem_pointFiniteOpenCovers_iff.mp (h𝒰_pf n)).2.2.1.sdiff (hbad_U n)).nonempty
  refine ⟨u, fun n ↦ h𝒰_sub n (hu_mem n), mem_pointFiniteOpenCovers_iff.mpr
    ⟨?_, countable_range u, infinite_range_of_injective fun i j hij ↦ by_contra fun hne ↦
      disjoint_left.mp (h𝒰_disj hne) (hu_mem i) (hij ▸ hu_mem j), isPointFinite_iff.mpr fun x ↦ ?_⟩⟩
  · rintro _ ⟨n, rfl⟩; exact (mem_pointFiniteOpenCovers_iff.mp (h𝒰_pf n)).1 (u n) (hu_mem n)
  · have hn_sub : {n : ℕ | x ∈ u n} ⊆
        (fun q ↦ (Nat.unpair q).1) '' {q : ℕ | x ∈ pieceSet (b q)} := fun n hxn ↦ by
      have hxn' : x ∈ ⋃ w ∈ 𝒲 (u n)
          ((mem_pointFiniteOpenCovers_iff.mp (h𝒰_pf n)).1 (u n) (hu_mem n)), pieceSet w := by
        rwa [h𝒲_un]
      obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.mp hxn'
      obtain ⟨m, hm⟩ := (by_contra fun hnot ↦
        hu_notBad n ⟨hu_mem n, w, hpieceOf_eq (hu_mem n) ▸ hw, hnot⟩ :
        w ∈ range fun m ↦ a n (m + k n))
      refine ⟨Nat.pair n m, ?_, by simp⟩
      change x ∈ pieceSet (b (Nat.pair n m)); simpa [b, hm] using hxw
    refine (((hb_pf x).image fun q ↦ (Nat.unpair q).1).image u).subset ?_
    rintro _ ⟨⟨n, rfl⟩, hxn⟩; exact ⟨n, hn_sub hxn, rfl⟩

private lemma exists_pairwise_disjoint_clopen_of_isRealSet {X : Type*} [TopologicalSpace X]
    (hX : IsRealSet X) {U : Set X} (hU : IsOpen U) :
    ∃ 𝒞 : Set (Set X), 𝒞.Countable ∧ (∀ V ∈ 𝒞, V.Nonempty) ∧ (∀ V ∈ 𝒞, V ⊆ U) ∧
      (Pairwise fun V₁ V₂ : 𝒞 ↦ Disjoint V₁.1 V₂.1) ∧ (⋃ V ∈ 𝒞, V) = U ∧
      ∀ V ∈ 𝒞, IsClopen V := by
  classical
  obtain ⟨𝒞₀, h𝒞₀_cnt, h𝒞₀_cl, h𝒞₀_un⟩ := isRealSet_iff.mp hX U hU
  rcases 𝒞₀.eq_empty_or_nonempty with rfl | h𝒞₀_ne
  · exact ⟨∅, countable_empty, fun _ h ↦ h.elim, fun _ h ↦ h.elim,
      fun ⟨_, h⟩ ↦ h.elim, by simpa using h𝒞₀_un, fun _ h ↦ h.elim⟩
  · obtain ⟨C, rfl⟩ := h𝒞₀_cnt.exists_eq_range h𝒞₀_ne
    have hC_cl : ∀ k, IsClopen (C k) := fun k ↦ h𝒞₀_cl (C k) ⟨k, rfl⟩
    let D : ℕ → Set X := fun k ↦ C k \ ⋃ i < k, C i
    have hD_cl : ∀ k, IsClopen (D k) := fun k ↦ by
      have heq : (⋃ i < k, C i) = ⋃ i ∈ {i : ℕ | i < k}, C i := by ext x; simp
      exact (hC_cl k).diff ⟨(finite_lt_nat k).isClosed_biUnion fun i _ ↦ (hC_cl i).isClosed,
        heq ▸ isOpen_biUnion (s := {i : ℕ | i < k}) fun i _ ↦ (hC_cl i).isOpen⟩
    have hD_disj : Pairwise fun i j ↦ Disjoint (D i) (D j) := fun i j hij ↦ by
      wlog hlt : i < j generalizing i j
      · exact (this j i hij.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt) hij.symm)).symm
      rw [disjoint_left]; exact fun _ hxi hxj ↦ hxj.2 (mem_iUnion₂.mpr ⟨i, hlt, hxi.1⟩)
    have hD_un : (⋃ k, D k) = U := by
      rw [← h𝒞₀_un, sUnion_range]; ext x; simp only [mem_iUnion]
      exact ⟨fun ⟨k, hxk⟩ ↦ ⟨k, hxk.1⟩, fun hex ↦ ⟨Nat.find hex, Nat.find_spec hex, fun hlt ↦ by
        obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hlt; exact Nat.find_min hex hi hxi⟩⟩
    refine ⟨range D \ {∅}, (countable_range D).mono sdiff_subset,
      fun _ hV ↦ nonempty_iff_ne_empty.mpr hV.2,
      by rintro _ ⟨⟨k, rfl⟩, _⟩; exact hD_un ▸ subset_iUnion D k,
      fun ⟨_, ⟨⟨i, rfl⟩, _⟩⟩ ⟨_, ⟨⟨j, rfl⟩, _⟩⟩ hne ↦ hD_disj fun h ↦ hne (by subst h; rfl),
      ?_, by rintro _ ⟨⟨k, rfl⟩, _⟩; exact hD_cl k⟩
    ext x; simp only [mem_iUnion, Set.mem_sdiff, mem_range, mem_singleton_iff, exists_prop]
    refine ⟨fun ⟨_, ⟨⟨k, rfl⟩, _⟩, hxV⟩ ↦ hD_un ▸ mem_iUnion.mpr ⟨k, hxV⟩, fun hxU ↦ ?_⟩
    obtain ⟨k, hxk⟩ := mem_iUnion.mp (hD_un.symm ▸ hxU)
    exact ⟨D k, ⟨⟨k, rfl⟩, fun h0 ↦ by rw [h0] at hxk; exact hxk⟩, hxk⟩

private lemma tendsto_continuousRealFuns_iff {X : Type*} [TopologicalSpace X]
    {s : ℕ → Topology.continuousRealFuns X} {f : Topology.continuousRealFuns X} :
    Tendsto s atTop (nhds f) ↔
      ∀ x : X, Tendsto (fun m ↦ (s m : X → ℝ) x) atTop (nhds ((f : X → ℝ) x)) := by
  rw [tendsto_subtype_rng, tendsto_pi_nhds]

private lemma tendsto_seqDirectSum_continuousRealFuns_of_bound {X : Type*} [TopologicalSpace X]
    {s : ℕ → ℕ → Topology.continuousRealFuns X} {f : Topology.continuousRealFuns X}
    (hs : ∀ n, Tendsto (s n) atTop (nhds f)) (k : ℕ → ℕ)
    (hbound : ∀ x : X, ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ,
      |(s n (m + k n) : X → ℝ) x - (f : X → ℝ) x| ≤ 1 / (n + 1 : ℝ)) :
    Tendsto (seqDirectSum fun n m ↦ s n (m + k n)) atTop (nhds f) := by
  classical
  refine tendsto_seqDirectSum_iff.mpr ⟨fun n ↦ (hs n).comp (tendsto_add_atTop_nat (k n)),
    fun U hU ↦ ?_⟩
  rw [nhds_induced, Filter.mem_comap] at hU; obtain ⟨V, hV, hVU⟩ := hU
  rw [nhds_pi, Filter.mem_pi] at hV; obtain ⟨I, hIfin, W, hW, hWV⟩ := hV
  choose r hr_pos hr_sub using fun x : X ↦ Metric.mem_nhds_iff.mp (hW x)
  let A : Finset X := hIfin.toFinset
  choose N₁ hN₁ using fun x : A ↦ hbound x.1
  choose N₀ hN₀ using fun x : A ↦ exists_nat_one_div_lt (hr_pos x.1)
  refine eventually_atTop.mpr ⟨max (A.attach.sup N₁) (A.attach.sup N₀), fun n hn _ ⟨m, hm⟩ ↦ ?_⟩
  dsimp only at hm; rw [← hm]; refine hVU (hWV fun x hxI ↦ ?_)
  have hxA : x ∈ A := hIfin.mem_toFinset.mpr hxI
  have hle1 : N₁ ⟨x, hxA⟩ ≤ n :=
    (Finset.le_sup (f := N₁) (Finset.mem_attach A ⟨x, hxA⟩)).trans ((le_max_left _ _).trans hn)
  have hle0 : N₀ ⟨x, hxA⟩ ≤ n :=
    (Finset.le_sup (f := N₀) (Finset.mem_attach A ⟨x, hxA⟩)).trans ((le_max_right _ _).trans hn)
  exact hr_sub x (by simpa [Real.dist_eq] using
    (hN₁ ⟨x, hxA⟩ n hle1 m).trans_lt ((one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hle0 1)).trans_lt (hN₀ ⟨x, hxA⟩)))

/-- **Theorem 2.4**: For every real set $X$ equipped with its Borel $\sigma$-algebra, the space
$\mathrm{C}_p(X)$ of continuous real-valued functions on $X$ has Arhangel'ski\u{\i}'s $\alpha_1$
property if and only if every Borel measurable map $X \to \mathbb{N}^{\mathbb{N}}$ has eventually
bounded range. -/
theorem isAlphaOneSpace_continuousRealFuns_iff {X : Type*} [TopologicalSpace X]
    (hX : IsRealSet X) [MeasurableSpace X] [BorelSpace X] :
    IsAlphaOneSpace (Topology.continuousRealFuns X) ↔
      ∀ g : X → ℕ → ℕ, Measurable g → Topology.IsEventuallyBoundedSeq (range g) := by
  classical
  constructor
  · intro hα
    refine (hasSingleSelection_pointFiniteOpenCovers_iff_of_isRealSet hX).mp ?_
    let indFun : Set X → Topology.continuousRealFuns X := fun V ↦
      ⟨if hV : IsClopen V then V.indicator (fun _ ↦ (1 : ℝ)) else 0,
        Topology.mem_continuousRealFuns_iff.mpr <| by
          split_ifs with hV; exacts [isClopen_continuous_indicator_one hV, continuous_const]⟩
    let zeroF : Topology.continuousRealFuns X :=
      ⟨0, Topology.mem_continuousRealFuns_iff.mpr continuous_const⟩
    refine hasSingleSelection_pointFiniteOpenCovers_of_piece_decomp id IsClopen
      (fun _ hU ↦ exists_pairwise_disjoint_clopen_of_isRealSet hX hU)
      fun 𝒜 h𝒜_cnt h𝒜_inf h𝒜_pf h𝒜_cl ↦ ?_
    choose a ha_inj ha_rng using fun n ↦ exists_enum_countable_infinite (h𝒜_cnt n) (h𝒜_inf n)
    let s : ℕ → ℕ → Topology.continuousRealFuns X := fun n m ↦ indFun (a n m)
    have hs_lim : ∀ n, Tendsto (s n) atTop (nhds zeroF) := fun n ↦
      tendsto_continuousRealFuns_iff.mpr fun x ↦ by
        have hfin_m : {m : ℕ | x ∈ a n m}.Finite :=
          ((h𝒜_pf n x).preimage (ha_inj n).injOn).subset fun m hm ↦
            ⟨(ha_rng n).subset ⟨m, rfl⟩, hm⟩
        obtain ⟨M, hM⟩ := exists_forall_ge_notMem_of_finite hfin_m
        rw [tendsto_def]; intro U hU
        refine eventually_atTop.mpr ⟨M, fun m hm ↦ ?_⟩
        have hval : (s n m : X → ℝ) x = (zeroF : X → ℝ) x := by
          dsimp only [s, indFun, zeroF, Subtype.coe_mk]
          split_ifs with hcl
          · exact indicator_of_notMem (hM m hm) (fun _ ↦ (1 : ℝ))
          · rfl
        change (s n m : X → ℝ) x ∈ U; rw [hval]; exact mem_of_mem_nhds hU
    obtain ⟨k, hk_lim⟩ := hα.exists_tail_tendsto_seqDirectSum s zeroF hs_lim
    refine ⟨a, k, ha_inj, ha_rng, fun x ↦ ?_⟩
    obtain ⟨Q, hQ⟩ := Metric.tendsto_atTop.mp (tendsto_continuousRealFuns_iff.mp hk_lim x)
      (1 / 2) (by norm_num)
    refine (finite_lt_nat Q).subset fun q (hqx : x ∈ a _ _) ↦ ?_
    change q < Q; by_contra hge; rw [not_lt] at hge
    have hlt := hQ q hge
    have hcl_q := h𝒜_cl (Nat.unpair q).1 _ ((ha_rng (Nat.unpair q).1).subset
      ⟨(Nat.unpair q).2 + k (Nat.unpair q).1, rfl⟩)
    simp only [zeroF, seqDirectSum_def, s, indFun, Subtype.coe_mk, Pi.zero_apply, Real.dist_eq,
      sub_zero, hcl_q, ↓reduceDIte, indicator_of_mem hqx, abs_one] at hlt
    norm_num at hlt
  · intro hbdd; rw [isAlphaOneSpace_iff]; intro s f hs
    have hf_cont : Continuous (f : X → ℝ) := Topology.mem_continuousRealFuns_iff.mp f.2
    have hs_cont : ∀ n m, Continuous ((s n m : Topology.continuousRealFuns X) : X → ℝ) :=
      fun n m ↦ Topology.mem_continuousRealFuns_iff.mp (s n m).2
    have hex : ∀ (x : X) (n : ℕ), ∃ k : ℕ,
        ∀ m ≥ k, |(s n m : X → ℝ) x - (f : X → ℝ) x| ≤ 1 / (n + 1 : ℝ) := fun x n ↦ by
      obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp
        (tendsto_continuousRealFuns_iff.mp (hs n) x) (1 / (n + 1 : ℝ)) (by positivity)
      exact ⟨k, fun m hm ↦ by simpa [Real.dist_eq] using (hk m hm).le⟩
    let Ψ : X → ℕ → ℕ := fun x n ↦ Nat.find (hex x n)
    have hΨ_meas : Measurable Ψ := measurable_natSeq_of_measurableSet_le Ψ fun n k ↦ by
      have heq : {x : X | Ψ x n ≤ k} =
          ⋂ m ≥ k, {x : X | |(s n m : X → ℝ) x - (f : X → ℝ) x| ≤ 1 / (n + 1 : ℝ)} := by
        ext x; simp only [mem_ofPred_eq, mem_iInter]
        exact ⟨fun hxk m hm ↦ Nat.find_spec (hex x n) m (hxk.trans hm),
          fun hall ↦ Nat.find_min' (hex x n) hall⟩
      exact heq ▸ MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
        (isClosed_Iic.preimage ((hs_cont n m).sub hf_cont).abs).measurableSet
    obtain ⟨g, hg⟩ := Topology.isEventuallyBoundedSeq_iff.mp (hbdd Ψ hΨ_meas)
    refine ⟨seqDirectSum fun n m ↦ s n (m + g n),
      tendsto_seqDirectSum_continuousRealFuns_of_bound hs g fun x ↦ ?_,
      finite_sdiff_range_seqDirectSum_tail s g⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hg (Ψ x) ⟨x, rfl⟩)
    exact ⟨N, fun n hn m ↦ Nat.find_spec (hex x n) (m +
      g n) ((hN n hn).trans (Nat.le_add_left _ _))⟩

/-- **Theorem 2.1 (Quasinormal Convergence Theorem, $\alpha_1$ equivalence)**: A topological space
$X$ is a $QN$-space if and only if $\mathrm{C}_p(X)$ has Arhangel'ski\u{\i}'s $\alpha_1$
property. -/
theorem isQNSpace_iff_isAlphaOneSpace_continuousRealFuns
    {X : Type*} [TopologicalSpace X] :
    Topology.IsQNSpace X ↔ IsAlphaOneSpace (Topology.continuousRealFuns X) := by
  constructor
  · intro hQN; rw [Topology.isQNSpace_iff] at hQN; rw [isAlphaOneSpace_iff]; intro s f hs
    have hf_cont : Continuous (f : X → ℝ) := Topology.mem_continuousRealFuns_iff.mp f.2
    have hs_cont : ∀ n m, Continuous ((s n m : Topology.continuousRealFuns X) : X → ℝ) :=
      fun n m ↦ Topology.mem_continuousRealFuns_iff.mp (s n m).2
    let φ : ℕ → X → ℝ := fun q x ↦ min (1 / ((Nat.unpair q).1 + 1 : ℝ))
      |(s (Nat.unpair q).1 (Nat.unpair q).2 : X → ℝ) x - (f : X → ℝ) x|
    have hφ_lim : ∀ x : X, Tendsto (fun q ↦ φ q x) atTop (nhds 0) := fun x ↦
      Metric.tendsto_atTop.mpr fun r hr ↦ by
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
        choose M hM using fun n : Fin N ↦
          Metric.tendsto_atTop.mp (tendsto_continuousRealFuns_iff.mp (hs n.1) x) r hr
        let Q : ℕ := (Finset.univ.biUnion fun n : Fin N ↦
          (Finset.range (M n)).image fun m ↦ Nat.pair n.1 m).sup id + 1
        refine ⟨Q, fun q hq ↦ ?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_min (by positivity) (abs_nonneg _))]
        by_cases hnN : N ≤ (Nat.unpair q).1
        · exact (min_le_left _ _).trans_lt ((one_div_le_one_div_of_le (by positivity)
            (by exact_mod_cast Nat.add_le_add_right hnN 1)).trans_lt hN)
        · have hn_lt : (Nat.unpair q).1 < N := not_le.mp hnN
          have hmM : M ⟨(Nat.unpair q).1, hn_lt⟩ ≤ (Nat.unpair q).2 := not_lt.mp fun hlt ↦ by
            have hq_lt : q < Q := Nat.lt_succ_of_le (Finset.le_sup (f := id)
              (Finset.mem_biUnion.mpr ⟨⟨(Nat.unpair q).1, hn_lt⟩, Finset.mem_univ _,
                Finset.mem_image.mpr ⟨(Nat.unpair q).2, Finset.mem_range.mpr hlt, by simp⟩⟩))
            omega
          exact (min_le_right _ _).trans_lt
            (by simpa [Real.dist_eq] using hM ⟨(Nat.unpair q).1, hn_lt⟩ (Nat.unpair q).2 hmM)
    obtain ⟨ε, hε_lim, hε_le⟩ := Topology.tendstoQuasiNormally_iff.mp
      (hQN φ (fun q ↦ continuous_const.min ((hs_cont _ _).sub hf_cont).abs) hφ_lim)
    have hex_k : ∀ n : ℕ, ∃ K : ℕ, ∀ m ≥ K, ε (Nat.pair n m) < 1 / (n + 1 : ℝ) := fun n ↦ by
      have hpair : Tendsto (fun m : ℕ ↦ Nat.pair n m) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun m hm ↦ hm.trans (Nat.right_le_pair n m)⟩
      obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (hε_lim.comp hpair)
        (1 / (n + 1 : ℝ)) (by positivity)
      exact ⟨K, fun m hm ↦ (le_abs_self _).trans_lt
        (by simpa [Function.comp_apply, Real.dist_eq] using hK m hm)⟩
    choose k hk using hex_k
    refine ⟨seqDirectSum fun n m ↦ s n (m + k n),
      tendsto_seqDirectSum_continuousRealFuns_of_bound hs k fun x ↦ ?_,
      finite_sdiff_range_seqDirectSum_tail s k⟩
    obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.mp (hε_le x)
    refine ⟨((Finset.range Q₀).image fun q ↦ (Nat.unpair q).1).sup id + 1, fun n hn m ↦ ?_⟩
    have hq_ge : Q₀ ≤ Nat.pair n (m + k n) := not_lt.mp fun hlt ↦ by
      have hn_lt : n < ((Finset.range Q₀).image fun q ↦ (Nat.unpair q).1).sup id + 1 :=
        Nat.lt_succ_of_le (Finset.le_sup (f := id)
          (Finset.mem_image.mpr ⟨Nat.pair n (m + k n), Finset.mem_range.mpr hlt, by simp⟩))
      omega
    have hφ_le := hQ₀ (Nat.pair n (m + k n)) hq_ge
    simp only [φ, Pi.zero_apply, sub_zero, Nat.unpair_pair] at hφ_le
    rw [abs_of_nonneg (le_min (by positivity) (abs_nonneg _))] at hφ_le
    have hlt_m := hφ_le.trans_lt (hk n (m + k n) (Nat.le_add_left _ _))
    rcases min_cases (1 / (n + 1 : ℝ)) |(s n (m + k n) : X → ℝ) x - (f : X → ℝ) x| with
      ⟨heq, _⟩ | ⟨heq, _⟩ <;> [linarith; exact le_of_lt (heq ▸ hlt_m)]
  · intro hα; rw [Topology.isQNSpace_iff]; intro f hf hlim
    let zeroF : Topology.continuousRealFuns X :=
      ⟨0, Topology.mem_continuousRealFuns_iff.mpr continuous_const⟩
    let s : ℕ → ℕ → Topology.continuousRealFuns X := fun n m ↦
      ⟨fun x ↦ min 1 ((n + 1 : ℝ) * |f m x|), Topology.mem_continuousRealFuns_iff.mpr
        (continuous_const.min (continuous_const.mul (hf m).abs))⟩
    obtain ⟨k, hk_lim⟩ := hα.exists_tail_tendsto_seqDirectSum s zeroF fun n ↦
      tendsto_continuousRealFuns_iff.mpr fun x ↦ by
        have hmul : Tendsto (fun m ↦ (n + 1 : ℝ) * |f m x|) atTop (nhds 0) := by
          simpa using (tendsto_const_nhds (x := (n + 1 : ℝ))).mul (hlim x).abs
        simpa [s, zeroF, min_eq_right (zero_le_one : (0 : ℝ) ≤ 1)] using
          (tendsto_const_nhds (x := (1 : ℝ))).min hmul
    refine tendstoQuasiNormally_zero_of_bound k fun x ↦ ?_
    obtain ⟨Q, hQ⟩ := Metric.tendsto_atTop.mp (tendsto_continuousRealFuns_iff.mp hk_lim x)
      (1 / 2) (by norm_num)
    let N : ℕ := ((Finset.range Q).image fun q ↦ (Nat.unpair q).1).sup id + 1
    refine ⟨N, fun j hj n hn ↦ ?_⟩
    have hq_ge : Q ≤ Nat.pair j (n - k j) := not_lt.mp fun hlt ↦ by
      have hj_lt : j < N := Nat.lt_succ_of_le (Finset.le_sup (f := id)
        (Finset.mem_image.mpr ⟨Nat.pair j (n - k j), Finset.mem_range.mpr hlt, by simp⟩))
      omega
    have hlt := hQ (Nat.pair j (n - k j)) hq_ge
    have hsub : n - k j + k j = n := Nat.sub_add_cancel ((le_strictMonoMajorant k j).trans hn)
    simp only [seqDirectSum_pair, s, zeroF, Subtype.coe_mk, Pi.zero_apply, Real.dist_eq,
      sub_zero, hsub] at hlt
    rw [abs_of_nonneg (le_min zero_le_one (mul_nonneg (by positivity) (abs_nonneg _)))] at hlt
    rcases min_cases (1 : ℝ) ((j + 1 : ℝ) * |f n x|) with ⟨heq, _⟩ | ⟨heq, _⟩
    · linarith [hlt.trans (by norm_num : (1 : ℝ) / 2 < 1)]
    · rw [heq] at hlt; exact (le_div_iff₀' (by positivity : (0 : ℝ) < j + 1)).mpr (by linarith)

/-- **Theorem 2.1 (Quasinormal Convergence Theorem)**: A real set $X$ equipped with its Borel
$\sigma$-algebra is a $QN$-space if and only if every Borel measurable map
$X \to \mathbb{N}^{\mathbb{N}}$ has eventually bounded range. -/
theorem isQNSpace_iff_forall_borelMeasurable_nat_isEventuallyBoundedSeq_of_isRealSet
    {X : Type*} [TopologicalSpace X] (hX : IsRealSet X) [MeasurableSpace X] [BorelSpace X] :
    Topology.IsQNSpace X ↔
      ∀ g : X → ℕ → ℕ, Measurable g → Topology.IsEventuallyBoundedSeq (range g) :=
  isQNSpace_iff_isAlphaOneSpace_continuousRealFuns.trans
    (isAlphaOneSpace_continuousRealFuns_iff hX)

/-- Positive witness: $\mathrm{C}_p(\mathbb{N})$ is an $\alpha_1$ space. -/
theorem isAlphaOneSpace_continuousRealFuns_nat :
    IsAlphaOneSpace (Topology.continuousRealFuns ℕ) :=
  (isAlphaOneSpace_continuousRealFuns_iff isRealSet_nat).mpr fun g _ ↦
    Topology.isEventuallyBoundedSeq_iff.mpr
      ⟨fun n ↦ (Finset.range (n + 1)).sup (fun x ↦ g x n), by
        rintro _ ⟨x, rfl⟩
        exact eventually_atTop.mpr ⟨x, fun n hn ↦
          Finset.le_sup (f := fun x ↦ g x n) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))⟩⟩

/-- Negative witness: $\mathrm{C}_p(\mathbb{N}^{\mathbb{N}})$ is not an $\alpha_1$ space. -/
theorem not_isAlphaOneSpace_continuousRealFuns_baire :
    ¬ IsAlphaOneSpace (Topology.continuousRealFuns (ℕ → ℕ)) := fun hα ↦ by
  have hbdd := (isAlphaOneSpace_continuousRealFuns_iff isRealSet_baire).mp hα id measurable_id
  obtain ⟨b₀, hb₀⟩ := Topology.isEventuallyBoundedSeq_iff.mp hbdd
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hb₀ (fun n ↦ b₀ n + 1) ⟨fun n ↦ b₀ n + 1, rfl⟩)
  exact Nat.not_succ_le_self (b₀ N) (hN N le_rfl)

end ContinuousFunctions

end Papers.arxiv_2301_13158
