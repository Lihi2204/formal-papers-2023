module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jozef Chaber, Roman Pol, "A remark on
   Fremlin-Miller theorem concerning the Menger property and Michael concentrated sets",
   arXiv:2305.10797 (v1), https://arxiv.org/abs/2305.10797v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Descriptive.BaireCompactBox
public import PaperLib.Topology.Metrizable.HilbertCube
public import PaperLib.Topology.SelectionPrinciples.BaireCardinals
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated
public import Mathlib.Topology.MetricSpace.Polish

import Mathlib.Data.Nat.Find
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.GDelta.Basic
import Mathlib.Topology.Metrizable.CompletelyMetrizable

universe u

/-!
# $\sigma$-Compact Sets in $\mathbb{N}^{\mathbb{N}}$, Perfect Surjections, and Scale Enumeration

Formalizes the characterization of $\sigma$-compact subsets of Baire space $\mathbb{N}^{\mathbb{N}}$
via eventual dominance sets $F(t) = \{s \in \mathbb{N}^{\mathbb{N}} \mid s \le^* t\}$, the existence
of proper continuous surjections from $\mathbb{N}^{\mathbb{N}}$ onto nonempty Polish spaces without
compact sets of nonempty interior, the Hilbert-cube compactification $Z$ of $X$, and the
scale-indexed $G_\delta$ enumeration $(G_\xi, m(\xi))_{\xi < \mathfrak{d}}$ for $Z^m \setminus Q^m$
under $\mathfrak{b} = \mathfrak{d}$, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_10797.eventuallyLeSet`: the set
  $F(t) = \{s \in \mathbb{N}^{\mathbb{N}} \mid s \le^* t\}$ of sequences eventually bounded by $t$.
- `Papers.arxiv_2305_10797.isSigmaCompact_eventuallyLeSet`: every $F(t)$ is $\sigma$-compact in
  $\mathbb{N}^{\mathbb{N}}$.
- `Papers.arxiv_2305_10797.exists_subset_eventuallyLeSet_of_isSigmaCompact`: every
  $\sigma$-compact subset of $\mathbb{N}^{\mathbb{N}}$ is contained in $F(t)$ for some $t$.
- `Papers.arxiv_2305_10797.exists_isProperMap_surjective_baire`: existence of a proper continuous
  surjection $f : \mathbb{N}^{\mathbb{N}} \to Y$ onto any nonempty Polish space $Y$ having no
  compact subset with nonempty interior.
- `Papers.arxiv_2305_10797.exists_idx_subset_image_eventuallyLeSet_of_isSigmaCompact`: every
  $\sigma$-compact subset of a $T_2$ proper continuous image of $\mathbb{N}^{\mathbb{N}}$ is
  contained in $f(F(t_\alpha))$ for some index $\alpha$ of a dominating family.
- `Papers.arxiv_2305_10797.exists_gdelta_scale_enumeration`: under $\mathfrak{b} = \mathfrak{d}$,
  enumeration $(G_\xi, m(\xi))_{\xi < \mathfrak{d}}$ of $G_\delta$-sets in $X^{m(\xi)}$ containing
  $Q^{m(\xi)}$ dominating intersections of fewer than $\mathfrak{d}$ such $G_\delta$-sets.

## Source correspondence

- `main.tex` (`arXiv:2305.10797v1`), lines 80--89 ($F(t)$,
  $\sigma$-compact characterization in $\mathbb{N}^{\mathbb{N}}$, and perfect surjection
  $f : \mathbb{N}^{\mathbb{N}} \to X$) and lines 99--122 ($F_\alpha = f(F(t_\alpha))$,
  compactification $Z$, perfect surjections $g_m : \mathbb{N}^{\mathbb{N}} \to Z^m \setminus Q^m$,
  and re-enumeration $(G_\xi, m(\xi))_{\xi < \mathfrak{d}}$).

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_10797

open Filter Metric Set Topology

/-! ### Eventual dominance sets $F(t)$ and $\sigma$-compact sets in $\mathbb{N}^{\mathbb{N}}$ -/

section EventuallyLeSet

/-- For $t : \mathbb{N} \to \mathbb{N}$, the set
$F(t) = \{s \in \mathbb{N}^{\mathbb{N}} \mid s \le^* t\}$ of sequences eventually bounded above
by $t$. -/
@[expose] def eventuallyLeSet (t : ℕ → ℕ) : Set (ℕ → ℕ) :=
  {s : ℕ → ℕ | ∀ᶠ n in Filter.atTop, s n ≤ t n}

/-- Definitional unfolding of `eventuallyLeSet`. -/
theorem eventuallyLeSet_def (t : ℕ → ℕ) :
    eventuallyLeSet t = {s : ℕ → ℕ | ∀ᶠ n in Filter.atTop, s n ≤ t n} :=
  rfl

/-- Membership characterization for `eventuallyLeSet`. -/
@[simp]
theorem mem_eventuallyLeSet_iff {s t : ℕ → ℕ} :
    s ∈ eventuallyLeSet t ↔ ∀ᶠ n in Filter.atTop, s n ≤ t n :=
  Iff.rfl

/-- Monotonicity of `eventuallyLeSet` with respect to eventual dominance $\le^*$. -/
theorem eventuallyLeSet_mono {t₁ t₂ : ℕ → ℕ} (ht : ∀ᶠ n in Filter.atTop, t₁ n ≤ t₂ n) :
    eventuallyLeSet t₁ ⊆ eventuallyLeSet t₂ := by
  intro s hs
  rw [mem_eventuallyLeSet_iff] at hs ⊢
  filter_upwards [hs, ht] with n hsn htn using le_trans hsn htn

/-- Every set $F(t) = \{s \in \mathbb{N}^{\mathbb{N}} \mid s \le^* t\}$ is $\sigma$-compact in
Baire space $\mathbb{N}^{\mathbb{N}}$. -/
theorem isSigmaCompact_eventuallyLeSet (t : ℕ → ℕ) : IsSigmaCompact (eventuallyLeSet t) := by
  let K : ℕ × ℕ → Set (ℕ → ℕ) := fun p ↦
    {s : ℕ → ℕ | s ≤ fun n ↦ if n < p.1 then p.2 else t n}
  have heq : eventuallyLeSet t = ⋃ p : ℕ × ℕ, K p := by
    ext s
    simp only [mem_eventuallyLeSet_iff, Filter.eventually_atTop, mem_iUnion, mem_ofPred_eq,
      Prod.exists, K]
    constructor
    · rintro ⟨N, hN⟩
      refine ⟨N, (Finset.range N).sup s, fun n ↦ ?_⟩
      dsimp only
      split_ifs with hn
      · exact Finset.le_sup (f := s) (Finset.mem_range.mpr hn)
      · exact hN n (Nat.le_of_not_lt hn)
    · rintro ⟨N, M, hNM⟩
      refine ⟨N, fun n hn ↦ ?_⟩
      have h := hNM n
      dsimp only at h
      rwa [ite_eq_right_iff.mpr fun hlt ↦ False.elim (Nat.not_lt.mpr hn hlt)] at h
  rw [heq]
  exact isSigmaCompact_iUnion_of_isCompact K fun p ↦
    Descriptive.isCompact_Iic_baire (fun n ↦ if n < p.1 then p.2 else t n)

/-- Every $\sigma$-compact subset of Baire space $\mathbb{N}^{\mathbb{N}}$ is contained in $F(t)$
for some $t : \mathbb{N} \to \mathbb{N}$. -/
theorem exists_subset_eventuallyLeSet_of_isSigmaCompact {E : Set (ℕ → ℕ)}
    (hE : IsSigmaCompact E) : ∃ t : ℕ → ℕ, E ⊆ eventuallyLeSet t := by
  rcases hE with ⟨K, hK_comp, rfl⟩
  have hex : ∀ k : ℕ, ∃ b : ℕ → ℕ, ∀ s ∈ K k, s ≤ b := fun k ↦
    Descriptive.exists_le_of_isCompact_baire (hK_comp k)
  choose b hb using hex
  let t : ℕ → ℕ := fun n ↦ (Finset.range (n + 1)).sup (fun k ↦ b k n)
  refine ⟨t, fun s hs ↦ ?_⟩
  obtain ⟨k, hsk⟩ := mem_iUnion.mp hs
  rw [mem_eventuallyLeSet_iff, Filter.eventually_atTop]
  refine ⟨k, fun n hn ↦ ?_⟩
  have h1 : s n ≤ b k n := hb k s hsk n
  have h2 : b k n ≤ t n :=
    Finset.le_sup (f := fun j ↦ b j n) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  exact le_trans h1 h2

end EventuallyLeSet

/-! ### Proper continuous surjections from $\mathbb{N}^{\mathbb{N}}$ onto Polish spaces -/

section PolishProperSurjection

/-- In a metric space where every compact subset has empty interior, any nonempty open set $U$ can
be covered by the closures of a sequence of nonempty open subsets $W_k \subseteq U$ of diameter at
most $2\rho$ such that every compact set meets only finitely many $\overline{W_k}$. -/
private lemma exists_locallyFinite_open_subcover_of_no_compact_interior
    {Y : Type*} [MetricSpace Y] [CompleteSpace Y]
    (hno_int : ∀ K : Set Y, IsCompact K → interior K = ∅)
    {q : ℕ → Y} (hq : DenseRange q)
    {U : Set Y} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ W : ℕ → Set Y,
      (∀ k, IsOpen (W k)) ∧
      (∀ k, (W k).Nonempty) ∧
      (∀ k, W k ⊆ U) ∧
      (∀ k, ∃ c : Y, closure (W k) ⊆ Metric.closedBall c ρ) ∧
      closure U = ⋃ k, closure (W k) ∧
      ∀ K : Set Y, IsCompact K → {k : ℕ | (K ∩ closure (W k)).Nonempty}.Finite := by
  classical
  let V : ℕ → Set Y := fun k ↦
    (U ∩ Metric.ball (q k) ρ) \ ⋃ j ∈ Finset.range k, Metric.closedBall (q j) (ρ / 2)
  have hV_open : ∀ k, IsOpen (V k) := fun k ↦
    (hU_open.inter Metric.isOpen_ball).sdiff
      ((Finset.finite_toSet _).isClosed_biUnion fun _ _ ↦ Metric.isClosed_closedBall)
  have hV_sub_U : ∀ k, V k ⊆ U := fun _ y hy ↦ hy.1.1
  have hV_sub_ball : ∀ k, closure (V k) ⊆ Metric.closedBall (q k) ρ := fun k ↦
    Metric.isClosed_closedBall.closure_subset_iff.mpr
      (fun _ hy ↦ Metric.ball_subset_closedBall hy.1.2)
  have hV_cov : closure U ⊆ ⋃ k, closure (V k) := by
    intro y hyU
    have hex_m : ∃ m : ℕ, y ∈ Metric.closedBall (q m) (ρ / 2) := by
      obtain ⟨m, hm⟩ := hq.exists_dist_lt y (half_pos hρ)
      exact ⟨m, by rw [Metric.mem_closedBall]; exact hm.le⟩
    let k := Nat.find hex_m
    have hk : y ∈ Metric.closedBall (q k) (ρ / 2) := Nat.find_spec hex_m
    have hk_min : ∀ j < k, y ∉ Metric.closedBall (q j) (ρ / 2) := fun j hj ↦
      Nat.find_min hex_m hj
    refine mem_iUnion.mpr ⟨k, _root_.mem_closure_iff.mpr fun O hO hyO ↦ ?_⟩
    let O' : Set Y :=
      O ∩ (Metric.ball (q k) ρ \ ⋃ j ∈ Finset.range k, Metric.closedBall (q j) (ρ / 2))
    have hO'_open : IsOpen O' :=
      hO.inter (Metric.isOpen_ball.sdiff
        ((Finset.finite_toSet _).isClosed_biUnion fun _ _ ↦ Metric.isClosed_closedBall))
    have hyO' : y ∈ O' := by
      refine ⟨hyO, ⟨?_, ?_⟩⟩
      · rw [Metric.mem_ball]
        exact lt_of_le_of_lt (Metric.mem_closedBall.mp hk) (half_lt_self hρ)
      · simp only [mem_iUnion, Finset.mem_range, exists_prop, not_exists, not_and]
        exact hk_min
    obtain ⟨z, hzO', hzU⟩ := _root_.mem_closure_iff.mp hyU O' hO'_open hyO'
    exact ⟨z, hzO'.1, ⟨hzU, hzO'.2.1⟩, hzO'.2.2⟩
  have hV_fin : ∀ K : Set Y, IsCompact K → {k : ℕ | (K ∩ closure (V k)).Nonempty}.Finite := by
    intro K hK
    obtain ⟨M, hM⟩ := hK.elim_finite_subcover
      (fun m : ℕ ↦ Metric.ball (q m) (ρ / 2))
      (fun _ ↦ Metric.isOpen_ball)
      (fun y _ ↦ by
        obtain ⟨m, hm⟩ := hq.exists_dist_lt y (half_pos hρ)
        exact mem_iUnion.mpr ⟨m, by rwa [Metric.mem_ball]⟩)
    refine (Set.finite_Iic (M.sup id)).subset fun k hk ↦ ?_
    obtain ⟨y, hyK, hyV⟩ := hk
    obtain ⟨m, hmM, hym⟩ := mem_iUnion₂.mp (hM hyK)
    have hmk : k ≤ m := by
      by_contra hlt
      have hkm : m < k := Nat.lt_of_not_le hlt
      obtain ⟨z, hzm, hzV⟩ := _root_.mem_closure_iff.mp hyV
        (Metric.ball (q m) (ρ / 2)) Metric.isOpen_ball hym
      apply hzV.2
      exact mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr hkm, Metric.ball_subset_closedBall hzm⟩
    exact le_trans hmk (Finset.le_sup (f := id) hmM)
  have hex_k₀ : ∃ k₀ : ℕ, (V k₀).Nonempty := by
    obtain ⟨u₀, hu₀⟩ := hU_ne
    obtain ⟨k₀, hk₀⟩ := mem_iUnion.mp (hV_cov (subset_closure hu₀))
    exact ⟨k₀, closure_nonempty_iff.mp ⟨u₀, hk₀⟩⟩
  obtain ⟨k₀, hk₀⟩ := hex_k₀
  let U₀ := V k₀
  have hU₀_not_compact : ¬ IsCompact (closure U₀) := by
    intro hcomp
    have hint := hno_int (closure U₀) hcomp
    have hsub : U₀ ⊆ interior (closure U₀) := (hV_open k₀).subset_interior_iff.mpr subset_closure
    rw [hint, subset_empty_iff] at hsub
    exact hk₀.ne_empty hsub
  have hU₀_not_tb : ¬ TotallyBounded (closure U₀) := by
    intro htb
    exact hU₀_not_compact (htb.isCompact_of_isClosed isClosed_closure)
  rw [Metric.totallyBounded_iff] at hU₀_not_tb
  push Not at hU₀_not_tb
  obtain ⟨ε, hε, hsep_fin⟩ := hU₀_not_tb
  have hstep_seq : ∀ (n : ℕ) (prev : Fin n → Y),
      ∃ x ∈ closure U₀, ∀ i : Fin n, ε ≤ dist x (prev i) := by
    intro n prev
    obtain ⟨x, hxU₀, hx_not_mem⟩ :=
      not_subset.mp (hsep_fin (Set.range prev) (Set.finite_range prev))
    refine ⟨x, hxU₀, fun i ↦ ?_⟩
    by_contra hlt
    apply hx_not_mem
    exact mem_iUnion₂.mpr ⟨prev i, ⟨i, rfl⟩, by simpa [Metric.mem_ball] using not_le.mp hlt⟩
  have hex_seq : ∃ x : ℕ → Y, (∀ m, x m ∈ closure U₀) ∧
      ∀ i j, i ≠ j → ε ≤ dist (x i) (x j) := by
    let build : (n : ℕ) → {f : Fin n → Y //
        (∀ i, f i ∈ closure U₀) ∧ ∀ i j, i ≠ j → ε ≤ dist (f i) (f j)} :=
      Nat.rec
        ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
        (fun n prev ↦
          let spec := Classical.choose_spec (hstep_seq n prev.1)
          ⟨Fin.snoc prev.1 (Classical.choose (hstep_seq n prev.1)),
            fun i ↦ by
              refine Fin.lastCases ?_ (fun j ↦ ?_) i
              · simpa using spec.1
              · simpa using prev.2.1 j,
            fun i j hij ↦ by
              rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
              · rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
                · have hij' : i' ≠ j' := fun h ↦ hij (congrArg Fin.castSucc h)
                  simpa using prev.2.2 i' j' hij'
                · rw [dist_comm]
                  simpa using spec.2 i'
              · rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
                · simpa using spec.2 j'
                · exact False.elim (hij rfl)⟩)
    refine ⟨fun m ↦ (build (m + 1)).1 (Fin.last m), fun m ↦ (build (m + 1)).2.1 _, fun i j hij ↦ ?_⟩
    wlog hlt : i < j generalizing i j
    · rw [dist_comm]
      exact this j i hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
    have h1 : ∀ (k : ℕ) (hk : i < k),
        (build (i + 1)).1 (Fin.last i) = (build k).1 ⟨i, hk⟩ := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => rfl
      | succ k hk ih =>
        have hsnoc_val : (build (k + 1)).1 ⟨i, Nat.lt_succ_of_lt hk⟩ = (build k).1 ⟨i, hk⟩ := by
          dsimp only [build, Fin.snoc]
          split_ifs with h
          · rfl
          · exact False.elim (h hk)
        exact ih.trans hsnoc_val.symm
    let N := j + 1
    let i' : Fin N := ⟨i, Nat.lt_succ_of_lt hlt⟩
    let j' : Fin N := Fin.last j
    have hij' : i' ≠ j' := fun h ↦ Nat.ne_of_lt hlt (congrArg Fin.val h)
    dsimp only
    rw [h1 N (Nat.lt_succ_of_lt hlt)]
    exact (build N).2.2 i' j' hij'
  obtain ⟨x, hx_mem, hx_sep⟩ := hex_seq
  have hex_y : ∀ m : ℕ, ∃ y ∈ U₀, dist (x m) y < ε / 4 := fun m ↦ by
    obtain ⟨y, hyB, hyU⟩ := _root_.mem_closure_iff.mp (hx_mem m)
      (Metric.ball (x m) (ε / 4)) Metric.isOpen_ball (Metric.mem_ball_self (by positivity))
    exact ⟨y, hyU, by rwa [Metric.mem_ball, dist_comm] at hyB⟩
  choose y hyU hxy using hex_y
  have hy_sep : ∀ i j, i ≠ j → ε / 2 < dist (y i) (y j) := by
    intro i j hij
    have h1 : ε ≤ dist (x i) (x j) := hx_sep i j hij
    have h2 : dist (x i) (x j) ≤ dist (x i) (y j) + dist (y j) (x j) :=
      dist_triangle (x i) (y j) (x j)
    have h3 : dist (x i) (y j) ≤ dist (x i) (y i) + dist (y i) (y j) :=
      dist_triangle (x i) (y i) (y j)
    have h4 := hxy i
    have h5 : dist (y j) (x j) < ε / 4 := by rw [dist_comm]; exact hxy j
    linarith
  let D : ℕ → Set Y := fun m ↦ U₀ ∩ Metric.ball (y m) (ε / 8)
  have hD_open : ∀ m, IsOpen (D m) := fun _ ↦ (hV_open k₀).inter Metric.isOpen_ball
  have hD_ne : ∀ m, (D m).Nonempty := fun m ↦
    ⟨y m, hyU m, Metric.mem_ball_self (by positivity)⟩
  have hD_sub : ∀ m, D m ⊆ U₀ := fun _ _ h ↦ h.1
  have hD_sep : ∀ i j, i ≠ j → ∀ z₁ ∈ closure (D i), ∀ z₂ ∈ closure (D j),
      ε / 4 < dist z₁ z₂ := by
    intro i j hij z₁ hz₁ z₂ hz₂
    have hb₁ : closure (D i) ⊆ Metric.closedBall (y i) (ε / 8) :=
      Metric.isClosed_closedBall.closure_subset_iff.mpr
        (fun _ h ↦ Metric.ball_subset_closedBall h.2)
    have hb₂ : closure (D j) ⊆ Metric.closedBall (y j) (ε / 8) :=
      Metric.isClosed_closedBall.closure_subset_iff.mpr
        (fun _ h ↦ Metric.ball_subset_closedBall h.2)
    have d1 : dist (y i) z₁ ≤ ε / 8 := by
      rw [dist_comm]; exact Metric.mem_closedBall.mp (hb₁ hz₁)
    have d2 : dist z₂ (y j) ≤ ε / 8 := Metric.mem_closedBall.mp (hb₂ hz₂)
    have htri1 : dist (y i) (y j) ≤ dist (y i) z₂ + dist z₂ (y j) :=
      dist_triangle (y i) z₂ (y j)
    have htri2 : dist (y i) z₂ ≤ dist (y i) z₁ + dist z₁ z₂ :=
      dist_triangle (y i) z₁ z₂
    have hlt := hy_sep i j hij
    linarith
  have hD_fin : ∀ K : Set Y, IsCompact K → {m : ℕ | (K ∩ closure (D m)).Nonempty}.Finite := by
    intro K hK
    obtain ⟨F, hF⟩ := hK.elim_finite_subcover
      (fun z : Y ↦ Metric.ball z (ε / 8))
      (fun _ ↦ Metric.isOpen_ball)
      (fun z _ ↦ mem_iUnion.mpr ⟨z, Metric.mem_ball_self (by positivity)⟩)
    have hsub_union : {m : ℕ | (K ∩ closure (D m)).Nonempty} ⊆
        ⋃ z ∈ F, {m : ℕ | (Metric.ball z (ε / 8) ∩ closure (D m)).Nonempty} := by
      intro m hm
      obtain ⟨w, hwK, hwD⟩ := hm
      obtain ⟨z, hzF, hwz⟩ := mem_iUnion₂.mp (hF hwK)
      exact mem_iUnion₂.mpr ⟨z, hzF, ⟨w, hwz, hwD⟩⟩
    refine (F.finite_toSet.biUnion fun z _ ↦ Set.Subsingleton.finite fun i hi j hj ↦ ?_).subset
      hsub_union
    by_contra hij
    obtain ⟨w₁, hw₁B, hw₁D⟩ := hi
    obtain ⟨w₂, hw₂B, hw₂D⟩ := hj
    have hd1 : dist w₁ w₂ ≤ dist w₁ z + dist z w₂ := dist_triangle w₁ z w₂
    have hd2 : dist w₁ z < ε / 8 := Metric.mem_ball.mp hw₁B
    have hd3 : dist z w₂ < ε / 8 := by rw [dist_comm]; exact Metric.mem_ball.mp hw₂B
    have hd4 : ε / 4 < dist w₁ w₂ := hD_sep i j hij w₁ hw₁D w₂ hw₂D
    linarith
  let W : ℕ → Set Y := fun k ↦ if (V k).Nonempty then V k else D k
  refine ⟨W, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    dsimp [W]
    split_ifs
    · exact hV_open k
    · exact hD_open k
  · intro k
    dsimp [W]
    split_ifs with h
    · exact h
    · exact hD_ne k
  · intro k
    dsimp [W]
    split_ifs
    · exact hV_sub_U k
    · exact Subset.trans (hD_sub k) (hV_sub_U k₀)
  · intro k
    dsimp [W]
    split_ifs
    · exact ⟨q k, hV_sub_ball k⟩
    · exact ⟨q k₀, Subset.trans (closure_mono (hD_sub k)) (hV_sub_ball k₀)⟩
  · apply Subset.antisymm
    · intro y hy
      obtain ⟨k, hk⟩ := mem_iUnion.mp (hV_cov hy)
      have hVk_ne : (V k).Nonempty := closure_nonempty_iff.mp ⟨y, hk⟩
      refine mem_iUnion.mpr ⟨k, ?_⟩
      dsimp [W]
      rwa [ite_eq_left_iff.mpr fun h ↦ False.elim (h hVk_ne)]
    · refine iUnion_subset fun k ↦ closure_mono ?_
      dsimp [W]
      split_ifs
      · exact hV_sub_U k
      · exact Subset.trans (hD_sub k) (hV_sub_U k₀)
  · intro K hK
    have hsub : {k : ℕ | (K ∩ closure (W k)).Nonempty} ⊆
        {k : ℕ | (K ∩ closure (V k)).Nonempty} ∪ {k : ℕ | (K ∩ closure (D k)).Nonempty} := by
      intro k hk
      dsimp [W] at hk
      split_ifs at hk
      · exact Or.inl hk
      · exact Or.inr hk
    exact ((hV_fin K hK).union (hD_fin K hK)).subset hsub

/-- Every nonempty Polish space $Y$ having no compact subset with nonempty interior is the image
of Baire space $\mathbb{N}^{\mathbb{N}}$ under a proper continuous surjection. -/
theorem exists_isProperMap_surjective_baire {Y : Type*} [TopologicalSpace Y] [PolishSpace Y]
    [Nonempty Y] (hno_int : ∀ K : Set Y, IsCompact K → interior K = ∅) :
    ∃ f : (ℕ → ℕ) → Y, IsProperMap f ∧ Function.Surjective f := by
  classical
  let := TopologicalSpace.upgradeIsCompletelyMetrizable Y
  obtain ⟨q, hq⟩ := TopologicalSpace.exists_dense_seq Y
  let r : ℕ → ℝ := fun n ↦ (2⁻¹ : ℝ) ^ (n + 2)
  have hr_pos : ∀ n, 0 < r n := fun _ ↦ by positivity
  let NodeData := {U : Set Y // IsOpen U ∧ U.Nonempty}
  let stepFn : (n : ℕ) → (nd : NodeData) →
      {W : ℕ → Set Y //
        (∀ k, IsOpen (W k)) ∧
        (∀ k, (W k).Nonempty) ∧
        (∀ k, W k ⊆ nd.1) ∧
        (∀ k, ∃ c : Y, closure (W k) ⊆ Metric.closedBall c (r n)) ∧
        closure nd.1 = ⋃ k, closure (W k) ∧
        ∀ K : Set Y, IsCompact K → {k : ℕ | (K ∩ closure (W k)).Nonempty}.Finite} :=
    fun n nd ↦
      let h := exists_locallyFinite_open_subcover_of_no_compact_interior
        hno_int hq nd.2.1 nd.2.2 (hr_pos n)
      ⟨Classical.choose h, Classical.choose_spec h⟩
  let tree : (n : ℕ) → (Fin n → ℕ) → NodeData :=
    Nat.rec
      (fun _ ↦ ⟨Set.univ, isOpen_univ, Set.univ_nonempty⟩)
      (fun n prev t ↦
        let st := stepFn n (prev (Fin.init t))
        let k := t (Fin.last n)
        ⟨st.1 k, st.2.1 k, st.2.2.1 k⟩)
  let F : (n : ℕ) → (Fin n → ℕ) → Set Y := fun n s ↦ closure (tree n s).1
  have hF_closed : ∀ n s, IsClosed (F n s) := fun _ _ ↦ isClosed_closure
  have hF_ne : ∀ n s, (F n s).Nonempty := fun n s ↦ (tree n s).2.2.closure
  have hinit_snoc : ∀ (n : ℕ) (s : Fin n → ℕ) (k : ℕ),
      Fin.init (Fin.snoc (α := fun _ ↦ ℕ) s k) = s := fun _ _ _ ↦ by
    ext j
    simp [Fin.init, Fin.snoc]
  have hF_snoc_sub : ∀ n (s : Fin n → ℕ) (k : ℕ), F (n + 1) (Fin.snoc s k) ⊆ F n s := by
    intro n s k
    have hsub : (tree (n + 1) (Fin.snoc s k)).1 ⊆ (tree n s).1 := by
      dsimp only [tree]
      rw [hinit_snoc]
      exact (stepFn n (tree n s)).2.2.2.1 _
    exact closure_mono hsub
  have hF_ball : ∀ n (t : Fin (n + 1) → ℕ), ∃ c : Y, F (n + 1) t ⊆ Metric.closedBall c (r n) := by
    intro n t
    dsimp only [F, tree]
    exact (stepFn n (tree n (Fin.init t))).2.2.2.2.1 (t (Fin.last n))
  have hF_cov : ∀ n (s : Fin n → ℕ), F n s = ⋃ k : ℕ, F (n + 1) (Fin.snoc s k) := by
    intro n s
    dsimp only [F]
    rw [(stepFn n (tree n s)).2.2.2.2.2.1]
    refine iUnion_congr fun k ↦ ?_
    have hlast : Fin.snoc (α := fun _ ↦ ℕ) s k (Fin.last n) = k := by simp [Fin.snoc]
    dsimp only [tree]
    rw [hinit_snoc, hlast]
  have hF_fin : ∀ n (s : Fin n → ℕ) (K : Set Y), IsCompact K →
      {k : ℕ | (K ∩ F (n + 1) (Fin.snoc s k)).Nonempty}.Finite := by
    intro n s K hK
    have heq : {k : ℕ | (K ∩ F (n + 1) (Fin.snoc s k)).Nonempty} =
        {k : ℕ | (K ∩ closure ((stepFn n (tree n s)).1 k)).Nonempty} := by
      ext k
      have hlast : Fin.snoc (α := fun _ ↦ ℕ) s k (Fin.last n) = k := by simp [Fin.snoc]
      dsimp only [F, tree]
      simp only [mem_ofPred_eq]
      rw [hinit_snoc, hlast]
    rw [heq]
    exact (stepFn n (tree n s)).2.2.2.2.2.2 K hK
  have hF_diam : ∀ n (t : Fin (n + 1) → ℕ), Metric.diam (F (n + 1) t) ≤ (2⁻¹ : ℝ) ^ (n + 1) := by
    intro n t
    obtain ⟨c, hc⟩ := hF_ball n t
    calc Metric.diam (F (n + 1) t)
        ≤ Metric.diam (Metric.closedBall c (r n)) :=
          Metric.diam_mono hc Metric.isBounded_closedBall
      _ ≤ 2 * r n := Metric.diam_closedBall (hr_pos n).le
      _ = (2⁻¹ : ℝ) ^ (n + 1) := by
          dsimp only [r]
          rw [pow_succ']
          ring
  let seq : (ℕ → ℕ) → ℕ → Set Y := fun α n ↦ F (n + 1) (fun i : Fin (n + 1) ↦ α i)
  have hseq_anti : ∀ α, Antitone (seq α) := by
    intro α
    refine antitone_nat_of_succ_le fun n ↦ ?_
    have hsnoc : (fun i : Fin (n + 2) ↦ α i) =
        Fin.snoc (fun i : Fin (n + 1) ↦ α i) (α (n + 1)) := by
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp
      · simp
    dsimp only [seq]
    rw [hsnoc]
    exact hF_snoc_sub (n + 1) _ _
  have hseq_bdd : ∀ α n, Bornology.IsBounded (seq α n) := by
    intro α n
    obtain ⟨c, hc⟩ := hF_ball n (fun i : Fin (n + 1) ↦ α i)
    exact (Metric.isBounded_iff_subset_closedBall c).mpr ⟨r n, hc⟩
  have hseq_tendsto : ∀ α, Tendsto (fun n ↦ Metric.diam (seq α n)) atTop (𝓝 0) := by
    intro α
    refine squeeze_zero (fun _ ↦ Metric.diam_nonneg) (fun n ↦ hF_diam n _) ?_
    have ht : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n * (2⁻¹ : ℝ)) atTop (𝓝 (0 * (2⁻¹ : ℝ))) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _
    simpa [pow_succ] using ht
  have hinter_ne : ∀ α : ℕ → ℕ, (⋂ n : ℕ, seq α n).Nonempty := by
    intro α
    refine nonempty_iInter_of_nonempty_biInter
      (fun n ↦ hF_closed (n + 1) _) (hseq_bdd α) (fun N ↦ ?_) (hseq_tendsto α)
    exact (hF_ne (N + 1) _).mono (subset_iInter₂ fun n hn ↦ hseq_anti α hn)
  let f : (ℕ → ℕ) → Y := fun α ↦ Classical.choose (hinter_ne α)
  have hf_mem : ∀ (α : ℕ → ℕ) (n : ℕ), f α ∈ seq α n := fun α n ↦
    mem_iInter.mp (Classical.choose_spec (hinter_ne α)) n
  have hf_cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro α
    change Tendsto f (𝓝 α) (𝓝 (f α))
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (2⁻¹ : ℝ) < 1)
    let O : Set (ℕ → ℕ) := ⋂ i : Fin (N + 1), (fun β : ℕ → ℕ ↦ β i) ⁻¹' {α i}
    have hO_nhds : O ∈ 𝓝 α :=
      (isOpen_iInter_of_finite fun i : Fin (N + 1) ↦
        (isOpen_discrete ({α i} : Set ℕ)).preimage (continuous_apply (i : ℕ))).mem_nhds
        (mem_iInter.mpr fun _ ↦ rfl)
    refine Filter.mem_of_superset hO_nhds fun β hβ ↦ ?_
    have heq_prefix : (fun i : Fin (N + 1) ↦ β i) = (fun i : Fin (N + 1) ↦ α i) := by
      ext i
      exact mem_iInter.mp hβ i
    have hfβ : f β ∈ seq α N := by
      have h := hf_mem β N
      dsimp only [seq] at h ⊢
      rwa [heq_prefix] at h
    calc dist (f β) (f α)
        ≤ Metric.diam (seq α N) :=
          Metric.dist_le_diam_of_mem (hseq_bdd α N) hfβ (hf_mem α N)
      _ ≤ (2⁻¹ : ℝ) ^ (N + 1) := hF_diam N _
      _ ≤ (2⁻¹ : ℝ) ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ N)
      _ < ε := hN
  have hf_surj : Function.Surjective f := by
    intro y
    have hstep_y : ∀ (n : ℕ) (s : Fin n → ℕ), y ∈ F n s →
        ∃ k : ℕ, y ∈ F (n + 1) (Fin.snoc s k) := by
      intro n s hys
      rw [hF_cov n s] at hys
      exact mem_iUnion.mp hys
    have hy0 : y ∈ F 0 Fin.elim0 := by
      dsimp only [F, tree]
      simp
    let buildY : (n : ℕ) → {s : Fin n → ℕ // y ∈ F n s} :=
      Nat.rec
        ⟨Fin.elim0, hy0⟩
        (fun n prev ↦
          let k := Classical.choose (hstep_y n prev.1 prev.2)
          ⟨Fin.snoc prev.1 k, Classical.choose_spec (hstep_y n prev.1 prev.2)⟩)
    let α : ℕ → ℕ := fun n ↦ (buildY (n + 1)).1 (Fin.last n)
    have hprefix : ∀ n : ℕ, (fun i : Fin n ↦ α i) = (buildY n).1 := by
      intro n
      induction n with
      | zero => ext i; exact i.elim0
      | succ n ih =>
        ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp [α]
        · change α j = (buildY (n + 1)).1 (Fin.castSucc j)
          have h1 : α j = (buildY n).1 j := congrFun ih j
          rw [h1]
          dsimp only [buildY]
          rw [Fin.snoc_castSucc]
    refine ⟨α, ?_⟩
    apply dist_le_zero.mp
    have hle : ∀ n : ℕ, dist (f α) y ≤ (2⁻¹ : ℝ) ^ (n + 1) := by
      intro n
      have hy_mem : y ∈ seq α n := by
        dsimp only [seq]
        rw [hprefix (n + 1)]
        exact (buildY (n + 1)).2
      calc dist (f α) y
          ≤ Metric.diam (seq α n) :=
            Metric.dist_le_diam_of_mem (hseq_bdd α n) (hf_mem α n) hy_mem
        _ ≤ (2⁻¹ : ℝ) ^ (n + 1) := hF_diam n _
    have ht : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ (n + 1)) atTop (𝓝 0) := by
      have ht0 : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n * (2⁻¹ : ℝ)) atTop (𝓝 (0 * (2⁻¹ : ℝ))) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _
      simpa [pow_succ] using ht0
    exact ge_of_tendsto' ht hle
  have hf_prop : IsProperMap f := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨hf_cont, fun K hK ↦ ?_⟩
    let I : (n : ℕ) → Set (Fin n → ℕ) := fun n ↦ {s : Fin n → ℕ | (K ∩ F n s).Nonempty}
    have hI_fin : ∀ n : ℕ, (I n).Finite := by
      intro n
      induction n with
      | zero => exact Set.toFinite (I 0)
      | succ n ih =>
        have hsub : I (n + 1) ⊆
            ⋃ s ∈ I n, (fun k : ℕ ↦ Fin.snoc s k) ''
              {k : ℕ | (K ∩ F (n + 1) (Fin.snoc s k)).Nonempty} := by
          intro t ht
          have ht_eq : Fin.snoc (Fin.init t) (t (Fin.last n)) = t := Fin.snoc_init_self t
          have hs_mem : Fin.init t ∈ I n := by
            obtain ⟨y, hyK, hyF⟩ := ht
            refine ⟨y, hyK, hF_snoc_sub n (Fin.init t) (t (Fin.last n)) ?_⟩
            rwa [ht_eq]
          refine mem_iUnion₂.mpr ⟨Fin.init t, hs_mem, ⟨t (Fin.last n), ?_, ht_eq⟩⟩
          dsimp only [mem_ofPred_eq]
          rwa [ht_eq]
        exact (ih.biUnion fun s _ ↦ ((hF_fin n s K hK).image _)).subset hsub
    let A : ℕ → Set ℕ := fun n ↦ (fun s : Fin (n + 1) → ℕ ↦ s (Fin.last n)) '' I (n + 1)
    have hA_fin : ∀ n : ℕ, (A n).Finite := fun n ↦ (hI_fin (n + 1)).image _
    have hpre_sub : f ⁻¹' K ⊆ Set.pi Set.univ A := by
      intro α hα n _
      have hmem : (fun i : Fin (n + 1) ↦ α i) ∈ I (n + 1) :=
        ⟨f α, hα, hf_mem α n⟩
      exact ⟨fun i : Fin (n + 1) ↦ α i, hmem, by simp⟩
    have hpi_comp : IsCompact (Set.pi Set.univ A) :=
      isCompact_univ_pi fun n ↦ (hA_fin n).isCompact
    exact hpi_comp.of_isClosed_subset (hK.isClosed.preimage hf_cont) hpre_sub
  exact ⟨f, hf_prop, hf_surj⟩

end PolishProperSurjection

/-! ### Covering $\sigma$-compact sets by $f(F(t_\alpha))$ and scale $G_\delta$ enumeration -/

section ScaleGDeltaEnumeration

/-- If $f : \mathbb{N}^{\mathbb{N}} \to X$ is a proper continuous surjection and
$(t_\alpha)_{\alpha \in \iota}$ is a dominating family in $\mathbb{N}^{\mathbb{N}}$, then every
$\sigma$-compact subset $E \subseteq X$ is contained in $f(F(t_\alpha))$ for some
$\alpha \in \iota$. -/
theorem exists_idx_subset_image_eventuallyLeSet_of_isSigmaCompact
    {X ι : Type*} [TopologicalSpace X]
    {f : (ℕ → ℕ) → X} (hf_prop : IsProperMap f) (hf_surj : Function.Surjective f)
    {t : ι → (ℕ → ℕ)} (ht_dom : ∀ s : ℕ → ℕ, ∃ α : ι, ∀ᶠ n in Filter.atTop, s n ≤ t α n)
    {E : Set X} (hE : IsSigmaCompact E) :
    ∃ α : ι, E ⊆ f '' eventuallyLeSet (t α) := by
  rcases hE with ⟨K, hK_comp, rfl⟩
  have hpre_comp : ∀ k : ℕ, IsCompact (f ⁻¹' K k) := fun k ↦
    hf_prop.isCompact_preimage (hK_comp k)
  have hpre_sigma : IsSigmaCompact (f ⁻¹' ⋃ k : ℕ, K k) := by
    rw [Set.preimage_iUnion]
    exact isSigmaCompact_iUnion_of_isCompact (fun k ↦ f ⁻¹' K k) hpre_comp
  obtain ⟨s, hs_sub⟩ := exists_subset_eventuallyLeSet_of_isSigmaCompact hpre_sigma
  obtain ⟨α, hα⟩ := ht_dom s
  refine ⟨α, ?_⟩
  calc ⋃ k : ℕ, K k
      = f '' (f ⁻¹' ⋃ k : ℕ, K k) := (Set.image_preimage_eq _ hf_surj).symm
    _ ⊆ f '' eventuallyLeSet s := Set.image_mono hs_sub
    _ ⊆ f '' eventuallyLeSet (t α) := Set.image_mono (eventuallyLeSet_mono hα)

/-- In a topological space where every compact subset has empty interior, no singleton is open. -/
theorem not_isOpen_singleton_of_isCompact_interior_eq_empty
    {X : Type*} [TopologicalSpace X]
    (hno_int : ∀ K : Set X, IsCompact K → interior K = ∅) (x : X) :
    ¬ IsOpen ({x} : Set X) := by
  intro hopen
  have hint := hno_int {x} isCompact_singleton
  rw [hopen.interior_eq] at hint
  exact Set.singleton_ne_empty x hint

/-- Every nonempty Polish space in which every compact subset has empty interior is uncountable. -/
theorem not_countable_of_polishSpace_of_isCompact_interior_eq_empty
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [Nonempty X]
    (hno_int : ∀ K : Set X, IsCompact K → interior K = ∅) :
    ¬ Countable X := by
  intro hcnt
  have hdense : ∀ x : X, Dense ({x}ᶜ : Set X) := fun x ↦ by
    rw [dense_compl_singleton_iff_not_open]
    exact not_isOpen_singleton_of_isCompact_interior_eq_empty hno_int x
  have hd_inter : Dense (⋂ x : X, ({x}ᶜ : Set X)) :=
    dense_iInter_of_isOpen (fun _ ↦ isClosed_singleton.isOpen_compl) hdense
  have hempty : (⋂ x : X, ({x}ᶜ : Set X)) = ∅ := by
    ext x
    simp
  rw [hempty] at hd_inter
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hmem : x₀ ∈ closure (∅ : Set X) := by
    rw [hd_inter.closure_eq]
    exact mem_univ x₀
  rwa [closure_empty] at hmem

/-- In a nonempty Polish space $X$ without compact subsets of nonempty interior, the complement
$X \setminus Q$ of any countable subset $Q \subseteq X$ is nonempty. -/
theorem nonempty_compl_of_countable_of_polishSpace_of_isCompact_interior_eq_empty
    {X : Type*} [TopologicalSpace X] [PolishSpace X] [Nonempty X]
    (hno_int : ∀ K : Set X, IsCompact K → interior K = ∅)
    {Q : Set X} (hQ_cnt : Q.Countable) :
    (Qᶜ : Set X).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty
  have : Countable Q := hQ_cnt.to_subtype
  have : Countable X := Function.Injective.countable
    (f := fun x : X ↦ (⟨x, hempty ▸ mem_univ x⟩ : Q))
    (fun _ _ h ↦ congrArg Subtype.val h)
  exact not_countable_of_polishSpace_of_isCompact_interior_eq_empty hno_int this

/-- There exists a dominating family in $\mathbb{N}^{\mathbb{N}}$ indexed by
`Cardinal.dominatingNumber.ord.ToType`. -/
private lemma exists_dominating_seq_ord :
    ∃ t : Cardinal.dominatingNumber.ord.ToType → (ℕ → ℕ),
      ∀ s : ℕ → ℕ, ∃ α : Cardinal.dominatingNumber.ord.ToType,
        ∀ᶠ n in Filter.atTop, s n ≤ t α n := by
  classical
  obtain ⟨D, hD_dom, hD_card⟩ := Cardinal.exists_isDominatingSeq_card_eq_dominatingNumber
  have hθ_card : Cardinal.mk Cardinal.dominatingNumber.ord.ToType = Cardinal.mk D := by
    rw [Cardinal.mk_ord_toType, hD_card]
  obtain ⟨e⟩ := Cardinal.eq.mp hθ_card
  refine ⟨fun α ↦ (e α : ℕ → ℕ), fun s ↦ ?_⟩
  obtain ⟨d, hdD, hsd⟩ := Topology.isDominatingSeq_iff_le.mp hD_dom s
  obtain ⟨α, hα⟩ := e.surjective ⟨d, hdD⟩
  refine ⟨α, ?_⟩
  have heα : (e α : ℕ → ℕ) = d := congrArg Subtype.val hα
  dsimp only
  rwa [heα]

/-- Under $\mathfrak{b} = \mathfrak{d}$, for any nonempty Polish space $X : \mathrm{Type}\ u$
without compact sets of nonempty interior and any countable dense subset $Q \subseteq X$, there
exist a sequence of positive integers $m(\xi) \ge 1$ and $G_\delta$-sets
$Q^{m(\xi)} \subseteq G_\xi \subseteq X^{m(\xi)}$ indexed by
$\xi \in \mathfrak{d}.\mathrm{ord}.\mathrm{ToType}$ such that every intersection of fewer than
$\mathfrak{d}$ $G_\delta$-sets in $X^m$ containing $Q^m$ contains some $G_\xi$ with
$m(\xi) = m$. -/
theorem exists_gdelta_scale_enumeration
    {X : Type u} [TopologicalSpace X] [PolishSpace X] [Nonempty X]
    (hno_int : ∀ K : Set X, IsCompact K → interior K = ∅)
    {Q : Set X} (hQ_cnt : Q.Countable) (hQ_dense : Dense Q)
    (hbd : Cardinal.boundingNumber = Cardinal.dominatingNumber) :
    ∃ (mSeq : Cardinal.dominatingNumber.ord.ToType → ℕ)
      (GSeq : (ξ : Cardinal.dominatingNumber.ord.ToType) → Set (Fin (mSeq ξ) → X)),
      (∀ ξ, 1 ≤ mSeq ξ) ∧
      (∀ ξ, IsGδ (GSeq ξ) ∧ {w : Fin (mSeq ξ) → X | ∀ i, w i ∈ Q} ⊆ GSeq ξ) ∧
      ∀ (m : ℕ), 1 ≤ m → ∀ (ℋ : Set (Set (Fin m → X))),
        (∀ U ∈ ℋ, IsGδ U ∧ {w : Fin m → X | ∀ i, w i ∈ Q} ⊆ U) →
        Cardinal.mk ℋ < Cardinal.lift.{u} Cardinal.dominatingNumber →
        ∃ (ξ : Cardinal.dominatingNumber.ord.ToType) (hmξ : mSeq ξ = m),
          (fun w : Fin m → X ↦ fun i : Fin (mSeq ξ) ↦ w (Fin.cast hmξ i)) ⁻¹' GSeq ξ ⊆ ⋂₀ ℋ := by
  classical
  let θ := Cardinal.dominatingNumber.ord
  obtain ⟨t, ht_dom⟩ := exists_dominating_seq_ord
  obtain ⟨e, he⟩ := TopologicalSpace.exists_isEmbedding_hilbertCube X
  let Z : Set TopologicalSpace.HilbertCube := closure (Set.range e)
  have hZ_closed : IsClosed Z := isClosed_closure
  have hZ_comp : CompactSpace Z := isCompact_iff_compactSpace.mp hZ_closed.isCompact
  have : PolishSpace Z :=
    TopologicalSpace.polishSpace_of_compact_t2_secondCountable Z
  have : Nonempty Z := by
    obtain ⟨x₀⟩ := ‹Nonempty X›
    exact ⟨⟨e x₀, subset_closure ⟨x₀, rfl⟩⟩⟩
  let eZ : X → ↥Z := fun x ↦ ⟨e x, subset_closure ⟨x, rfl⟩⟩
  have heZ_emb : IsEmbedding eZ := he.codRestrict _ _
  have heZ_dense : DenseRange eZ := by
    rw [denseRange_iff_closure_range]
    ext ⟨z, hz⟩
    simp only [mem_univ, iff_true]
    rw [_root_.mem_closure_iff]
    intro U hU hzU
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨y, hyW, ⟨x, rfl⟩⟩ := _root_.mem_closure_iff.mp hz W hW hzU
    exact ⟨eZ x, hyW, ⟨x, rfl⟩⟩
  have hQZ_dense : Dense (eZ '' Q) := heZ_dense.dense_image heZ_emb.continuous hQ_dense
  have hZ_no_iso : ∀ z : Z, ¬ IsOpen ({z} : Set Z) := by
    intro z hopen
    obtain ⟨x, rfl⟩ := heZ_dense.mem_nhds (hopen.mem_nhds rfl)
    have hpre : eZ ⁻¹' {eZ x} = {x} := by
      ext x'
      simp [heZ_emb.injective.eq_iff]
    have hopenX : IsOpen ({x} : Set X) := hpre ▸ hopen.preimage heZ_emb.continuous
    exact not_isOpen_singleton_of_isCompact_interior_eq_empty hno_int x hopenX
  have hm_data : ∀ (m : ℕ) (hm : 1 ≤ m),
      ∃ H : θ.ToType → Set (Fin m → X),
        (∀ α, IsGδ (H α) ∧ {w : Fin m → X | ∀ i, w i ∈ Q} ⊆ H α) ∧
        ∀ ℋ : Set (Set (Fin m → X)),
          (∀ U ∈ ℋ, IsGδ U ∧ {w : Fin m → X | ∀ i, w i ∈ Q} ⊆ U) →
          Cardinal.mk ℋ < Cardinal.lift.{u} Cardinal.dominatingNumber →
          ∃ α : θ.ToType, H α ⊆ ⋂₀ ℋ := by
    intro m hm
    let Q_Z : Set (Fin m → Z) := {w : Fin m → Z | ∀ i, w i ∈ eZ '' Q}
    have hQZ_cnt : Q_Z.Countable := by
      have : Countable (eZ '' Q) := (hQ_cnt.image eZ).to_subtype
      have heq : Set.range (fun f : Fin m → eZ '' Q ↦ fun i ↦ (f i : Z)) = Q_Z := by
        ext w
        simp only [mem_range, mem_ofPred_eq, Q_Z]
        constructor
        · rintro ⟨f, rfl⟩ i
          exact (f i).2
        · intro hw
          exact ⟨fun i ↦ ⟨w i, hw i⟩, rfl⟩
      rw [← heq]
      exact Set.countable_range _
    have hQZ_m_dense : Dense Q_Z := by
      have heq : Q_Z = Set.pi Set.univ (fun _ : Fin m ↦ eZ '' Q) := by
        ext w
        simp [Q_Z]
      rw [heq]
      exact dense_pi Set.univ fun _ _ ↦ hQZ_dense
    have hZm_no_iso : ∀ w : Fin m → Z, ¬ IsOpen ({w} : Set (Fin m → Z)) := by
      intro w hopen
      let i₀ : Fin m := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hm⟩
      have hpre : (fun z : Z ↦ Function.update w i₀ z) ⁻¹' {w} = {w i₀} := by
        ext z
        simp only [mem_preimage, mem_singleton_iff, Function.update_eq_self_iff]
      have hopenZ : IsOpen ({w i₀} : Set Z) :=
        hpre ▸ hopen.preimage (continuous_const.update i₀ continuous_id)
      exact hZ_no_iso (w i₀) hopenZ
    have hcompl_eq : (Q_Zᶜ : Set (Fin m → Z)) =
        ⋂ p : Q_Z, ({(p : Fin m → Z)}ᶜ : Set (Fin m → Z)) := by
      ext w
      simp only [mem_compl_iff, mem_iInter, mem_singleton_iff, Subtype.forall]
      exact ⟨fun hw i hi hwi ↦ hw (hwi ▸ hi), fun h hw ↦ h w hw rfl⟩
    have hcompl_gdelta : IsGδ (Q_Zᶜ : Set (Fin m → Z)) := by
      have : Countable Q_Z := hQZ_cnt.to_subtype
      rw [hcompl_eq]
      exact IsGδ.iInter_of_isOpen fun _ ↦ isClosed_singleton.isOpen_compl
    have hcompl_dense : Dense (Q_Zᶜ : Set (Fin m → Z)) := by
      have : Countable Q_Z := hQZ_cnt.to_subtype
      have : BaireSpace (Fin m → Z) := inferInstance
      rw [hcompl_eq]
      refine dense_iInter_of_isOpen (fun _ ↦ isClosed_singleton.isOpen_compl) fun p ↦ ?_
      rw [dense_compl_singleton_iff_not_open]
      exact hZm_no_iso p
    let Y_m := (Q_Zᶜ : Set (Fin m → Z))
    have : PolishSpace Y_m := hcompl_gdelta.polishSpace
    have : Nonempty Y_m := hcompl_dense.nonempty.to_subtype
    have hYm_no_int : ∀ K : Set Y_m, IsCompact K → interior K = ∅ := by
      intro K hK
      by_contra hne
      obtain ⟨u, hu⟩ := Set.nonempty_iff_ne_empty.mpr hne
      obtain ⟨W, hW, hW_eq⟩ := isOpen_induced_iff.mp (isOpen_interior (s := K))
      have hW_ne : W.Nonempty := by
        refine ⟨u.1, ?_⟩
        have : u ∈ Subtype.val ⁻¹' W := by rwa [hW_eq]
        exact this
      have hW_sub_K : W ∩ Q_Zᶜ ⊆ Subtype.val '' K := by
        rintro z ⟨hzW, hzQ⟩
        have hmem : (⟨z, hzQ⟩ : Y_m) ∈ interior K := by
          rw [← hW_eq]
          exact hzW
        exact ⟨⟨z, hzQ⟩, interior_subset hmem, rfl⟩
      have hK_closed : IsClosed (Subtype.val '' K) :=
        (hK.image continuous_subtype_val).isClosed
      have hW_sub_compl : W ⊆ Q_Zᶜ := by
        calc W ⊆ closure (W ∩ Q_Zᶜ) := hcompl_dense.open_subset_closure_inter hW
          _ ⊆ closure (Subtype.val '' K) := closure_mono hW_sub_K
          _ = Subtype.val '' K := hK_closed.closure_eq
          _ ⊆ Q_Zᶜ := Subtype.coe_image_subset _ _
      obtain ⟨z, hzW, hzQ⟩ := hQZ_m_dense.inter_open_nonempty W hW hW_ne
      exact hW_sub_compl hzW hzQ
    obtain ⟨g, hg_prop, hg_surj⟩ := exists_isProperMap_surjective_baire hYm_no_int
    let eZm : (Fin m → X) → (Fin m → Z) := fun w i ↦ eZ (w i)
    have heZm_emb : IsEmbedding eZm := IsEmbedding.piMap fun _ ↦ heZ_emb
    let H : θ.ToType → Set (Fin m → X) := fun α ↦
      eZm ⁻¹' (Subtype.val '' (g '' eventuallyLeSet (t α)))ᶜ
    refine ⟨H, fun α ↦ ⟨?_, ?_⟩, ?_⟩
    · have hsig : IsSigmaCompact (Subtype.val '' (g '' eventuallyLeSet (t α))) :=
        ((isSigmaCompact_eventuallyLeSet (t α)).image hg_prop.continuous).image
          continuous_subtype_val
      rcases hsig with ⟨C, hC_comp, hC_cov⟩
      have hcompl_gδ : IsGδ ((Subtype.val '' (g '' eventuallyLeSet (t α)))ᶜ) := by
        rw [← hC_cov, Set.compl_iUnion]
        exact IsGδ.iInter_of_isOpen fun n ↦ (hC_comp n).isClosed.isOpen_compl
      exact hcompl_gδ.preimage heZm_emb.continuous
    · intro w hw hmem
      obtain ⟨y, _, hy_eq⟩ := hmem
      have hwZ : eZm w ∈ Q_Z := fun i ↦ ⟨w i, hw i, rfl⟩
      have hyZ : y.1 ∈ Q_Zᶜ := y.2
      rw [hy_eq] at hyZ
      exact hyZ hwZ
    · intro ℋ hℋ_gδ hℋ_card
      have hlift : ∀ U : ℋ, ∃ W : Set (Fin m → Z),
          IsGδ W ∧ Q_Z ⊆ W ∧ eZm ⁻¹' W = U.1 := by
        intro U
        obtain ⟨O, hO_open, hU_eq⟩ := (hℋ_gδ U.1 U.2).1.eq_iInter_nat
        have hexO : ∀ n : ℕ, ∃ V : Set (Fin m → Z), IsOpen V ∧ eZm ⁻¹' V = O n := fun n ↦
          heZm_emb.isInducing.isOpen_iff.mp (hO_open n)
        choose V hV_open hV_pre using hexO
        refine ⟨⋂ n : ℕ, V n, IsGδ.iInter_of_isOpen hV_open, ?_, ?_⟩
        · rintro p hp
          obtain ⟨w, hwQ, rfl⟩ : ∃ w : Fin m → X, (∀ i, w i ∈ Q) ∧ eZm w = p := by
            choose w hwQ hwe using fun i ↦ hp i
            exact ⟨w, hwQ, funext hwe⟩
          have hwU : w ∈ ⋂ n : ℕ, O n := hU_eq ▸ (hℋ_gδ U.1 U.2).2 hwQ
          rw [Set.mem_iInter] at hwU ⊢
          intro n
          change w ∈ eZm ⁻¹' V n
          rw [hV_pre n]
          exact hwU n
        · rw [Set.preimage_iInter, hU_eq]
          exact iInter_congr hV_pre
      choose W hW_gδ hW_Q hW_pre using hlift
      have hex_αU : ∀ U : ℋ, ∃ α : θ.ToType,
          (Subtype.val ⁻¹' (W U)ᶜ : Set Y_m) ⊆ g '' eventuallyLeSet (t α) := by
        intro U
        obtain ⟨V, hV_open, hV_eq⟩ := (hW_gδ U).eq_iInter_nat
        have hWc_sig : IsSigmaCompact ((W U)ᶜ) := by
          rw [hV_eq, Set.compl_iInter]
          exact isSigmaCompact_iUnion_of_isCompact (fun n ↦ (V n)ᶜ)
            fun n ↦ (hV_open n).isClosed_compl.isCompact
        have hWc_sub : (W U)ᶜ ⊆ Q_Zᶜ := Set.compl_subset_compl.mpr (hW_Q U)
        have himg_eq : Subtype.val '' (Subtype.val ⁻¹' (W U)ᶜ : Set Y_m) = (W U)ᶜ := by
          rw [Subtype.image_preimage_coe]
          exact inter_eq_right.mpr hWc_sub
        have hpre_sig : IsSigmaCompact (Subtype.val ⁻¹' (W U)ᶜ : Set Y_m) := by
          rw [Subtype.isSigmaCompact_iff, himg_eq]
          exact hWc_sig
        exact exists_idx_subset_image_eventuallyLeSet_of_isSigmaCompact
          hg_prop hg_surj ht_dom hpre_sig
      choose αU hαU using hex_αU
      have hℋ_lt_b : Cardinal.mk ℋ < Cardinal.lift.{u} Cardinal.boundingNumber := by
        rw [hbd]
        exact hℋ_card
      obtain ⟨s, hs⟩ := Cardinal.exists_eventually_le_of_mk_lt_boundingNumber
        (fun U : ℋ ↦ t (αU U)) hℋ_lt_b
      obtain ⟨α, hα⟩ := ht_dom s
      refine ⟨α, fun w hw ↦ ?_⟩
      rw [Set.mem_sInter]
      intro U hU
      change w ∈ (⟨U, hU⟩ : ℋ).1
      rw [← hW_pre ⟨U, hU⟩, Set.mem_preimage]
      by_contra hnotW
      have hwQZ_compl : eZm w ∈ Q_Zᶜ := (Set.compl_subset_compl.mpr (hW_Q ⟨U, hU⟩)) hnotW
      have hy_mem : (⟨eZm w, hwQZ_compl⟩ : Y_m) ∈ Subtype.val ⁻¹' (W ⟨U, hU⟩)ᶜ := hnotW
      have himg_sub : g '' eventuallyLeSet (t (αU ⟨U, hU⟩)) ⊆ g '' eventuallyLeSet (t α) := by
        refine Set.image_mono (eventuallyLeSet_mono ?_)
        filter_upwards [hs ⟨U, hU⟩, hα] with n h1 h2 using le_trans h1 h2
      obtain ⟨σ, hσ_mem, hσ_eq⟩ := himg_sub (hαU ⟨U, hU⟩ hy_mem)
      apply hw
      refine ⟨⟨eZm w, hwQZ_compl⟩, ⟨σ, hσ_mem, hσ_eq⟩, rfl⟩
  choose H hH_prop hH_dom using hm_data
  let PosNat := {m : ℕ // 1 ≤ m}
  have hPosNat_card : Cardinal.mk PosNat = Cardinal.aleph0 := by
    have : Infinite PosNat := Infinite.of_injective
      (fun n : ℕ ↦ (⟨n + 1, Nat.succ_pos n⟩ : PosNat))
      (fun _ _ h ↦ Nat.succ.inj (congrArg Subtype.val h))
    exact Cardinal.mk_eq_aleph0 PosNat
  have h_aleph0_le_d : Cardinal.aleph0 ≤ Cardinal.dominatingNumber :=
    le_of_lt (lt_of_lt_of_le Cardinal.aleph0_lt_boundingNumber
      Cardinal.boundingNumber_le_dominatingNumber)
  have hprod_card : Cardinal.mk (PosNat × Cardinal.dominatingNumber.ord.ToType) =
      Cardinal.mk Cardinal.dominatingNumber.ord.ToType := by
    rw [Cardinal.mk_prod, Cardinal.lift_uzero, Cardinal.lift_uzero, hPosNat_card,
      Cardinal.mk_ord_toType]
    exact Cardinal.mul_eq_right h_aleph0_le_d h_aleph0_le_d Cardinal.aleph0_ne_zero
  obtain ⟨eIdx⟩ := Cardinal.eq.mp hprod_card.symm
  let mSeq : θ.ToType → ℕ := fun ξ ↦ (eIdx ξ).1.1
  let GSeq : (ξ : θ.ToType) → Set (Fin (mSeq ξ) → X) := fun ξ ↦
    H (eIdx ξ).1.1 (eIdx ξ).1.2 (eIdx ξ).2
  refine ⟨mSeq, GSeq, fun ξ ↦ (eIdx ξ).1.2, fun ξ ↦ hH_prop (eIdx ξ).1.1 (eIdx ξ).1.2 (eIdx ξ).2,
    fun m hm ℋ hℋ_gδ hℋ_card ↦ ?_⟩
  obtain ⟨α, hα⟩ := hH_dom m hm ℋ hℋ_gδ hℋ_card
  let ξ := eIdx.symm (⟨m, hm⟩, α)
  have hmξ : mSeq ξ = m := congrArg (fun p ↦ p.1.1) (eIdx.apply_symm_apply (⟨m, hm⟩, α))
  refine ⟨ξ, hmξ, ?_⟩
  have hpre : ∀ (p : PosNat × θ.ToType) (hp : p.1.1 = m),
      p = (⟨m, hm⟩, α) →
      (fun w : Fin m → X ↦ fun i : Fin p.1.1 ↦ w (Fin.cast hp i)) ⁻¹' H p.1.1 p.1.2 p.2 ⊆ ⋂₀ ℋ := by
    intro p hp heq
    subst heq
    simpa using hα
  exact hpre (eIdx ξ) hmξ (eIdx.apply_symm_apply (⟨m, hm⟩, α))

end ScaleGDeltaEnumeration

end Papers.arxiv_2305_10797
