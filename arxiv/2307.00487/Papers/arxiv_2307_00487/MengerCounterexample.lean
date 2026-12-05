module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaurav Kumar, Sumit Mittal, Brij K. Tyagi,
   "On $\theta$-Hurewicz and $\alpha$-Hurewicz Topological spaces", arXiv:2307.00487,
   https://arxiv.org/abs/2307.00487v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00487.OmegaSelection
public import PaperLib.Topology.SelectionPrinciples.BaireCardinals
public import Mathlib.Topology.ExtremallyDisconnected

import Papers.arxiv_2307_00487.BaireCharacterizations
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.Topology.Compactification.StoneCech

/-!
# Counterexamples to the Literal Statements of Theorem 2.10 and Corollary 2.14

In `arXiv:2307.00487v1` (lines 206--221), Theorem 2.10 prints item (2) as
$U_{\mathrm{fin}}(\theta\text{-}\Omega, \theta\text{-}\mathcal{O})$ ($\theta$-Menger), whereas
line 218 of the proof uses the $\theta$-$\Gamma$ covering condition
$U_{\mathrm{fin}}(\theta\text{-}\Omega, \theta\text{-}\Gamma)$. Similarly, Corollary 2.14
(`\label{BHO}`, lines 262--264) prints the condition $U_{\mathrm{fin}}(\theta\text{-}\Omega,
\theta\text{-}\Omega)$ for an extremally disconnected space $X$ to have all finite powers
$\theta$-Hurewicz, whereas the proof uses the finite-subfamily selection principle
`HasOmegaFinSelection IsThetaOpen`.

This file provides formal counterexamples to both literal printed equivalences:
1. In ZFC (following the Chaber--Pol method via the dominating number $\mathfrak{d}$), a
   regular, second-countable subspace $X \subseteq (\mathbb{N} \to \mathrm{Bool})$ on which
   $\theta$-open sets coincide with open sets, such that $X$ satisfies Menger's property and hence
   $U_{\mathrm{fin}}(\theta\text{-}\Omega, \theta\text{-}\mathcal{O})$, yet $X$ is not
   $\theta$-Hurewicz.
2. Under the ZFC-consistent cardinal inequality $\mathfrak{b} < \mathfrak{d}$ (cited at line 364
   of `arXiv:2307.00487v1`), an extremally disconnected space $E \subseteq \beta\mathbb{N}$
   (pulled back along a perfect map onto a subspace $Y \subseteq (\mathbb{N} \to \mathrm{Bool})$
   of cardinality $\mathfrak{b} < \mathfrak{d}$) satisfying
   $U_{\mathrm{fin}}(\theta\text{-}\Omega, \theta\text{-}\Omega)$ in both the canonical
   `Topology.HasUnionFinSelection` formulation and the sequential `HasUFinSelection` formulation,
   yet failing to be $\theta$-Hurewicz.

## Main declarations

- `Papers.arxiv_2307_00487.exists_thetaMenger_not_isThetaHurewiczSpace` — ZFC counterexample
  refuting the literal printed `(2) → (1)` implication of Theorem 2.10.
- `exists_extremallyDisconnected_thetaOmegaUFin_not_isThetaHurewiczSpace_of_lt` — counterexample
  under $\mathfrak{b} < \mathfrak{d}$ refuting the literal printed statement of Corollary 2.14.

## Source correspondence

- Source file —
  `ON_theta-HUREWICZ_AND_alpha-HUREWICZ_TOPOLOGICAL_SPACES.tex`
  (`arXiv:2307.00487v1`, Section 2, Theorem 2.10, lines 206--221, and Corollary 2.14, lines
  262--264; Section 4, line 364).
-/

public section

namespace Papers.arxiv_2307_00487

open Set Filter PaperLib.TopologicalSpace TopologicalSpace
open scoped Cardinal Topology

section ChaberPolConstruction

private def Q1 : Set (ℕ → Bool) := {x | {k : ℕ | x k = true}.Finite}
private def Q2 : Set (ℕ → Bool) := {x | {k : ℕ | x k = false}.Finite}
private def P1 : Set (ℕ → Bool) := Q1ᶜ
private def P2 : Set (ℕ → Bool) := Q2ᶜ

private lemma q1_nonempty : Q1.Nonempty :=
  ⟨fun _ ↦ false, by simp [Q1]⟩

private lemma q1_countable : Q1.Countable := by
  let f : Q1 → Finset ℕ := fun x ↦ (show {k : ℕ | x.1 k = true}.Finite from x.2).toFinset
  have hf : Function.Injective f := fun x y hxy ↦ by
    apply Subtype.ext
    funext k
    have hk := Finset.ext_iff.mp hxy k
    simp only [f, Set.Finite.mem_toFinset, mem_ofPred_eq] at hk
    cases hx : x.1 k <;> cases hy : y.1 k <;> simp_all
  have : Countable Q1 := hf.countable
  exact Set.countable_coe_iff.mp this

private lemma q1_subset_p2 : Q1 ⊆ P2 := fun x hx ↦ by
  change ({k : ℕ | x k = false}).Infinite
  have heq : {k : ℕ | x k = false} = {k : ℕ | x k = true}ᶜ := by
    ext k
    cases h : x k <;> simp
  rw [heq]
  exact hx.infinite_compl

private noncomputable def enumSet (s : Set ℕ) (hs : s.Infinite) : ℕ ↪o ℕ := by
  classical
  have : Infinite s := hs.to_subtype
  exact Nat.orderEmbeddingOfSet s

private lemma enumSet_range (s : Set ℕ) (hs : s.Infinite) : range (enumSet s hs) = s := by
  classical
  have : Infinite s := hs.to_subtype
  simpa only [enumSet] using Nat.orderEmbeddingOfSet_range s

private lemma enumSet_mem (s : Set ℕ) (hs : s.Infinite) (n : ℕ) : enumSet s hs n ∈ s := by
  have h : enumSet s hs n ∈ range (enumSet s hs) := mem_range_self n
  rwa [enumSet_range s hs] at h

private lemma enumSet_eq_of_agree {s t : Set ℕ} (hs : s.Infinite) (ht : t.Infinite) {M : ℕ}
    (hagree : ∀ k ≤ M, k ∈ s ↔ k ∈ t) :
    ∀ m, enumSet s hs m ≤ M → enumSet s hs m = enumSet t ht m := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hmM
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have ha_t : enumSet s hs m ∈ t := (hagree _ hmM).mp (enumSet_mem s hs m)
      rw [← enumSet_range t ht] at ha_t
      obtain ⟨j, hj⟩ := ha_t
      have hjm : j < m := (enumSet t ht).lt_iff_lt.mp (hj.symm ▸ hlt)
      have hjM : enumSet s hs j ≤ M :=
        le_trans ((enumSet s hs).monotone hjm.le) hmM
      have heq := ih j hjm hjM
      exact hjm.ne ((enumSet s hs).injective (heq.trans hj))
    · have hbM : enumSet t ht m ≤ M := le_trans hgt.le hmM
      have hb_s : enumSet t ht m ∈ s := (hagree _ hbM).mpr (enumSet_mem t ht m)
      rw [← enumSet_range s hs] at hb_s
      obtain ⟨j, hj⟩ := hb_s
      have hjm : j < m := (enumSet s hs).lt_iff_lt.mp (hj.symm ▸ hgt)
      have hjM : enumSet s hs j ≤ M :=
        le_trans ((enumSet s hs).monotone hjm.le) hmM
      have heq := ih j hjm hjM
      exact hjm.ne ((enumSet t ht).injective (heq.symm.trans hj))

private lemma enumSet_le_iff_card (s : Set ℕ) [DecidablePred (· ∈ s)] (hs : s.Infinite)
    (n M : ℕ) :
    enumSet s hs n ≤ M ↔
      n + 1 ≤ ((Finset.range (M + 1)).filter (fun k ↦ k ∈ s)).card := by
  constructor
  · intro hle
    have hcard : (Finset.range (n + 1)).card ≤
        ((Finset.range (M + 1)).filter (fun k ↦ k ∈ s)).card := by
      refine Finset.card_le_card_of_injOn (enumSet s hs) ?_ ?_
      · intro j hj
        have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_coe.mp hj))
        refine Finset.mem_coe.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, enumSet_mem s hs j⟩)
        exact Nat.lt_succ_of_le (le_trans ((enumSet s hs).monotone hjn) hle)
      · intro a _ b _ hab
        exact (enumSet s hs).injective hab
    simpa using hcard
  · intro hcard
    by_contra hnot
    have hlt : M < enumSet s hs n := Nat.lt_of_not_ge hnot
    have hsub : (Finset.range (M + 1)).filter (fun k ↦ k ∈ s) ⊆
        (Finset.range n).image (enumSet s hs) := by
      intro k hk
      obtain ⟨hkM, hks⟩ := Finset.mem_filter.mp hk
      rw [← enumSet_range s hs] at hks
      obtain ⟨j, rfl⟩ := hks
      have hjn : j < n := (enumSet s hs).lt_iff_lt.mp
        (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hkM)) hlt)
      exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hjn, rfl⟩
    have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
    simp only [Finset.card_range] at hle
    omega

private lemma enumSet_range_strictMono {u : ℕ → ℕ} (hu : StrictMono u) :
    ∀ n, enumSet (range u) (infinite_range_of_injective hu.injective) n = u n := by
  have hs : (range u).Infinite := infinite_range_of_injective hu.injective
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨j, hj⟩ := enumSet_mem (range u) hs n
      have hjn : j < n := hu.lt_iff_lt.mp (hj.symm ▸ hlt)
      have heq := ih j hjn
      exact hjn.ne ((enumSet (range u) hs).injective (heq.trans hj))
    · have hu_mem : u n ∈ range (enumSet (range u) hs) := by
        rw [enumSet_range]
        exact mem_range_self n
      obtain ⟨j, hj⟩ := hu_mem
      have hjn : j < n := (enumSet (range u) hs).lt_iff_lt.mp (hj.symm ▸ hgt)
      have heq := ih j hjn
      exact hjn.ne (hu.injective (heq.symm.trans hj))

private noncomputable def enumTrue (x : P1) : ℕ → ℕ :=
  enumSet {k : ℕ | x.1 k = true} x.2

private noncomputable def enumFalse (x : P2) : ℕ → ℕ :=
  enumSet {k : ℕ | x.1 k = false} x.2

private lemma continuous_enumTrue : Continuous enumTrue := by
  refine continuous_pi fun n ↦ continuous_discrete_rng.mpr fun m ↦
    isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_
  have hxm : enumTrue x n = m := hx
  let U : Set P1 :=
    ⋂ k ∈ Finset.range (enumTrue x n + 1), ((fun p : ℕ → Bool ↦ p k) ∘ Subtype.val) ⁻¹' {x.1 k}
  have hUo : IsOpen U := isOpen_biInter_finset fun k _ ↦
    (isOpen_discrete {x.1 k}).preimage ((continuous_apply k).comp continuous_subtype_val)
  have hxU : x ∈ U := by simp [U]
  refine Filter.mem_of_superset (hUo.mem_nhds hxU) fun y hy ↦ ?_
  have hagree : ∀ k ≤ enumTrue x n, k ∈ {k | x.1 k = true} ↔ k ∈ {k | y.1 k = true} := by
    intro k hk
    have hyk : y.1 k = x.1 k :=
      mem_iInter₂.mp hy k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    simp [hyk]
  change enumTrue y n = m
  rw [← hxm]
  exact (enumSet_eq_of_agree x.2 y.2 hagree n le_rfl).symm

private lemma continuous_enumFalse : Continuous enumFalse := by
  refine continuous_pi fun n ↦ continuous_discrete_rng.mpr fun m ↦
    isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_
  have hxm : enumFalse x n = m := hx
  let U : Set P2 :=
    ⋂ k ∈ Finset.range (enumFalse x n + 1), ((fun p : ℕ → Bool ↦ p k) ∘ Subtype.val) ⁻¹' {x.1 k}
  have hUo : IsOpen U := isOpen_biInter_finset fun k _ ↦
    (isOpen_discrete {x.1 k}).preimage ((continuous_apply k).comp continuous_subtype_val)
  have hxU : x ∈ U := by simp [U]
  refine Filter.mem_of_superset (hUo.mem_nhds hxU) fun y hy ↦ ?_
  have hagree : ∀ k ≤ enumFalse x n, k ∈ {k | x.1 k = false} ↔ k ∈ {k | y.1 k = false} := by
    intro k hk
    have hyk : y.1 k = x.1 k :=
      mem_iInter₂.mp hy k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    simp [hyk]
  change enumFalse y n = m
  rw [← hxm]
  exact (enumSet_eq_of_agree x.2 y.2 hagree n le_rfl).symm

private lemma exists_bound_of_isCompact_subset_p1 {K : Set (ℕ → Bool)} (hKc : IsCompact K)
    (hKP : K ⊆ P1) :
    ∃ b : ℕ → ℕ, ∀ x (hx : x ∈ K), ∀ n, enumTrue ⟨x, hKP hx⟩ n ≤ b n := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  have hex : ∀ n : ℕ, ∃ M : ℕ, ∀ x : K, enumTrue ⟨x.1, hKP x.2⟩ n ≤ M := fun n ↦ by
    let f : K → ℕ := fun x ↦ enumTrue ⟨x.1, hKP x.2⟩ n
    have hf : Continuous f :=
      (continuous_apply n).comp (continuous_enumTrue.comp (continuous_inclusion hKP))
    have hfin : (range f).Finite := (isCompact_range hf).finite_of_discrete
    obtain ⟨M, hM⟩ := hfin.bddAbove
    exact ⟨M, fun x ↦ hM (mem_range_self x)⟩
  choose b hb using hex
  exact ⟨b, fun x hx n ↦ hb n ⟨x, hx⟩⟩

private def compactBox (h : ℕ → ℕ) : Set (ℕ → Bool) :=
  {x | ∀ n : ℕ, n + 1 ≤ ((Finset.range (h n + 1)).filter (fun k ↦ x k = true)).card}

private lemma isClosed_compactBox (h : ℕ → ℕ) : IsClosed (compactBox h) := by
  have heq : compactBox h =
      ⋂ n : ℕ,
        {x : ℕ → Bool | n + 1 ≤ ((Finset.range (h n + 1)).filter (fun k ↦ x k = true)).card} := by
    ext x; simp [compactBox]
  rw [heq]
  refine isClosed_iInter fun n ↦ ?_
  let φ : (ℕ → Bool) → ℕ := fun x ↦ ((Finset.range (h n + 1)).filter (fun k ↦ x k = true)).card
  have hφ : Continuous φ := by
    refine continuous_discrete_rng.mpr fun m ↦ isOpen_iff_mem_nhds.mpr fun x hx ↦ ?_
    have hxm : φ x = m := hx
    let U : Set (ℕ → Bool) := ⋂ k ∈ Finset.range (h n + 1), (fun y : ℕ → Bool ↦ y k) ⁻¹' {x k}
    have hUo : IsOpen U := isOpen_biInter_finset fun k _ ↦
      (isOpen_discrete {x k}).preimage (continuous_apply k)
    have hxU : x ∈ U := by simp [U]
    refine Filter.mem_of_superset (hUo.mem_nhds hxU) fun y hy ↦ ?_
    change φ y = m
    rw [← hxm]
    dsimp only [φ]
    congr 1
    refine Finset.filter_congr fun k hk ↦ ?_
    have hyk : y k = x k := mem_iInter₂.mp hy k hk
    rw [hyk]
  exact (isClosed_discrete {m : ℕ | n + 1 ≤ m}).preimage hφ

private lemma compactBox_subset_p1 (h : ℕ → ℕ) : compactBox h ⊆ P1 := fun x hx hfin ↦ by
  let F : Finset ℕ := hfin.toFinset
  have hcard := hx F.card
  have hsub : (Finset.range (h F.card + 1)).filter (fun k ↦ x k = true) ⊆ F := fun k hk ↦ by
    have hk' := (Finset.mem_filter.mp hk).2
    exact hfin.mem_toFinset.mpr hk'
  have hle := Finset.card_le_card hsub
  omega

private lemma mem_compactBox_iff (h : ℕ → ℕ) (x : P1) :
    x.1 ∈ compactBox h ↔ ∀ n, enumTrue x n ≤ h n := by
  constructor
  · intro hx n
    exact (enumSet_le_iff_card {k | x.1 k = true} x.2 n (h n)).mpr (hx n)
  · intro hx n
    exact (enumSet_le_iff_card {k | x.1 k = true} x.2 n (h n)).mp (hx n)

/-! ### Bloating map to force `enumFalse` above a monotone function `h` -/

private def bloatGrid (h : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => max (bloatGrid h k + 1) (h (bloatGrid h k) + 1)

private lemma bloatGrid_strictMono (h : ℕ → ℕ) : StrictMono (bloatGrid h) :=
  strictMono_nat_of_lt_succ fun _ ↦ lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)

private lemma bloatGrid_gt_h (h : ℕ → ℕ) (k : ℕ) : h (bloatGrid h k) < bloatGrid h (k + 1) :=
  lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)

private def bloatIdx (h : ℕ → ℕ) (i : ℕ) : ℕ :=
  ((Finset.range (i + 1)).filter (fun k ↦ bloatGrid h k ≤ i)).max'
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos i), Nat.zero_le i⟩⟩

private lemma bloatIdx_spec (h : ℕ → ℕ) (i : ℕ) :
    bloatGrid h (bloatIdx h i) ≤ i ∧ i < bloatGrid h (bloatIdx h i + 1) := by
  let S := (Finset.range (i + 1)).filter (fun k ↦ bloatGrid h k ≤ i)
  have hne : S.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos i), Nat.zero_le i⟩⟩
  have hmem : bloatIdx h i ∈ S := Finset.max'_mem S hne
  refine ⟨(Finset.mem_filter.mp hmem).2, ?_⟩
  by_contra hnot
  have hle : bloatGrid h (bloatIdx h i + 1) ≤ i := Nat.le_of_not_lt hnot
  have hsucc_le : bloatIdx h i + 1 ≤ i :=
    le_trans ((bloatGrid_strictMono h).id_le _) hle
  have hsucc_mem : bloatIdx h i + 1 ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hsucc_le), hle⟩
  have hmax : bloatIdx h i + 1 ≤ bloatIdx h i := Finset.le_max' S (bloatIdx h i + 1) hsucc_mem
  omega

private lemma bloatIdx_eq_iff (h : ℕ → ℕ) (i k : ℕ) :
    bloatIdx h i = k ↔ bloatGrid h k ≤ i ∧ i < bloatGrid h (k + 1) := by
  constructor
  · rintro rfl; exact bloatIdx_spec h i
  · rintro ⟨h1, h2⟩
    obtain ⟨g1, g2⟩ := bloatIdx_spec h i
    have hsm := bloatGrid_strictMono h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : bloatGrid h (bloatIdx h i + 1) ≤ bloatGrid h k := hsm.monotone hlt
      omega
    · have hle : bloatGrid h (k + 1) ≤ bloatGrid h (bloatIdx h i) := hsm.monotone hgt
      omega

private lemma bloatIdx_grid (h : ℕ → ℕ) (k : ℕ) : bloatIdx h (bloatGrid h k) = k :=
  (bloatIdx_eq_iff h (bloatGrid h k) k).mpr ⟨le_rfl, bloatGrid_strictMono h (Nat.lt_succ_self k)⟩

private def bloatMap (h : ℕ → ℕ) (y : ℕ → Bool) : ℕ → Bool :=
  fun i ↦ y (bloatIdx h i)

private lemma continuous_bloatMap (h : ℕ → ℕ) : Continuous (bloatMap h) :=
  continuous_pi fun i ↦ continuous_apply (bloatIdx h i)

private lemma bloatMap_mem_p1_iff (h : ℕ → ℕ) (y : ℕ → Bool) :
    bloatMap h y ∈ P1 ↔ y ∈ P1 := by
  constructor
  · intro hby hyfin
    apply hby
    obtain ⟨M, hM⟩ := hyfin.bddAbove
    refine (finite_lt_nat (bloatGrid h (M + 1))).subset fun i hi ↦ ?_
    have hbi : bloatIdx h i ≤ M := hM hi
    have hlt := (bloatIdx_spec h i).2
    exact lt_of_lt_of_le hlt ((bloatGrid_strictMono h).monotone (Nat.succ_le_succ hbi))
  · intro hy
    have hy' : ({k : ℕ | y k = true}).Infinite := hy
    have hsub : bloatGrid h '' {k | y k = true} ⊆ {i | bloatMap h y i = true} := by
      rintro _ ⟨k, hk, rfl⟩
      simp only [mem_ofPred_eq, bloatMap, bloatIdx_grid]
      exact hk
    exact (hy'.image ((bloatGrid_strictMono h).injective.injOn)).mono hsub

private lemma bloatMap_mem_p2 (h : ℕ → ℕ) {y : ℕ → Bool} (hy : y ∈ P2) :
    bloatMap h y ∈ P2 := by
  have hy' : ({k : ℕ | y k = false}).Infinite := hy
  have hsub : bloatGrid h '' {k | y k = false} ⊆ {i | bloatMap h y i = false} := by
    rintro _ ⟨k, hk, rfl⟩
    simp only [mem_ofPred_eq, bloatMap, bloatIdx_grid]
    exact hk
  exact (hy'.image ((bloatGrid_strictMono h).injective.injOn)).mono hsub

private lemma not_eventually_le_bloatMap {h : ℕ → ℕ} (hh : Monotone h) {y : ℕ → Bool}
    (hy1 : y ∈ P1) (hy2 : y ∈ P2) :
    ¬ (∀ᶠ m in atTop, enumFalse ⟨bloatMap h y, bloatMap_mem_p2 h hy2⟩ m ≤ h m) := by
  intro hevt
  rw [Filter.eventually_atTop] at hevt
  obtain ⟨N, hN⟩ := hevt
  let K0 : ℕ := enumFalse ⟨y, hy2⟩ N + 1
  have hy1' : ({k : ℕ | y k = true}).Infinite := hy1
  have hinf_above : ({k : ℕ | y k = true} \ Iio K0).Infinite := hy1'.sdiff (finite_lt_nat K0)
  obtain ⟨k, hky, hkge⟩ := hinf_above.nonempty
  have hkK : K0 ≤ k := not_lt.mp hkge
  let S : Finset ℕ := (Finset.range (bloatGrid h k)).filter (fun i ↦ bloatMap h y i = false)
  let m : ℕ := S.card
  have hmN : N ≤ m := by
    have hcard : (Finset.range N).card ≤ S.card := by
      refine Finset.card_le_card_of_injOn (fun r ↦ bloatGrid h (enumFalse ⟨y, hy2⟩ r)) ?_ ?_
      · intro r hr
        have hrN : r < N := Finset.mem_range.mp (Finset.mem_coe.mp hr)
        have hlt_k : enumFalse ⟨y, hy2⟩ r < k :=
          lt_of_lt_of_le (Nat.lt_succ_of_lt ((enumSet {j | y j = false} hy2).strictMono hrN)) hkK
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩)
        · exact bloatGrid_strictMono h hlt_k
        · simp only [bloatMap, bloatIdx_grid]
          exact enumSet_mem {j | y j = false} hy2 r
      · intro a _ b _ hab
        exact (enumSet {j | y j = false} hy2).injective ((bloatGrid_strictMono h).injective hab)
    simpa [m] using hcard
  have hmg : m ≤ bloatGrid h k := by
    have := Finset.card_filter_le (Finset.range (bloatGrid h k)) (fun i ↦ bloatMap h y i = false)
    simpa [m] using this
  have hS_eq :
      (Finset.range (bloatGrid h (k + 1))).filter (fun i ↦ bloatMap h y i = false) = S := by
    ext i
    simp only [S, Finset.mem_filter, Finset.mem_range]
    refine ⟨fun ⟨hi, hfalse⟩ ↦ ⟨?_, hfalse⟩, fun ⟨hi, hfalse⟩ ↦ ⟨?_, hfalse⟩⟩
    · by_contra hge
      have hidx : bloatIdx h i = k := (bloatIdx_eq_iff h i k).mpr ⟨not_lt.mp hge, hi⟩
      have htrue : bloatMap h y i = true := by
        simp only [bloatMap, hidx]
        exact hky
      rw [htrue] at hfalse
      exact Bool.noConfusion hfalse
    · exact lt_trans hi (bloatGrid_strictMono h (Nat.lt_succ_self k))
  have hge_grid : bloatGrid h (k + 1) ≤ enumFalse ⟨bloatMap h y, bloatMap_mem_p2 h hy2⟩ m := by
    by_contra hlt
    have hle : enumFalse ⟨bloatMap h y, bloatMap_mem_p2 h hy2⟩ m ≤ bloatGrid h (k + 1) - 1 := by
      omega
    have hcard := (enumSet_le_iff_card {i | bloatMap h y i = false}
      (bloatMap_mem_p2 h hy2) m (bloatGrid h (k + 1) - 1)).mp hle
    have hpos : 0 < bloatGrid h (k + 1) :=
      lt_of_le_of_lt (Nat.zero_le _) (bloatGrid_strictMono h (Nat.succ_pos k))
    have hsucc : bloatGrid h (k + 1) - 1 + 1 = bloatGrid h (k + 1) := Nat.sub_add_cancel hpos
    simp only [mem_ofPred_eq] at hcard
    rw [hsucc, hS_eq] at hcard
    change m + 1 ≤ m at hcard
    omega
  have hle_h : enumFalse ⟨bloatMap h y, bloatMap_mem_p2 h hy2⟩ m ≤ h m := hN m hmN
  have hhm : h m ≤ h (bloatGrid h k) := hh hmg
  have hgt : h (bloatGrid h k) < bloatGrid h (k + 1) := bloatGrid_gt_h h k
  omega

/-! ### Dominating family indexed by ordinals below `𝔠_d.ord` -/

private abbrev DomOrd : Type 1 :=
  Set.Iio Cardinal.dominatingNumber.ord

private lemma aleph0_le_dominatingNumber : ℵ₀ ≤ Cardinal.dominatingNumber :=
  le_trans Cardinal.aleph0_lt_boundingNumber.le Cardinal.boundingNumber_le_dominatingNumber

private lemma mk_domOrd : #DomOrd = Cardinal.lift.{1} Cardinal.dominatingNumber := by
  rw [Ordinal.cardinalMk_Iio, Cardinal.card_ord]

private lemma mk_lt_domOrd (α : DomOrd) :
    #{β : DomOrd // β < α} < Cardinal.lift.{1} Cardinal.dominatingNumber := by
  let f : {β : DomOrd // β < α} → Set.Iio α.1 := fun β ↦ ⟨β.1.1, β.2⟩
  have hf : Function.Injective f := fun a b hab ↦
    Subtype.ext (Subtype.ext (congrArg (fun p : Set.Iio α.1 ↦ p.1) hab))
  have hle : #{β : DomOrd // β < α} ≤ #(Set.Iio α.1) := Cardinal.mk_le_of_injective hf
  rw [Ordinal.cardinalMk_Iio] at hle
  exact lt_of_le_of_lt hle (Cardinal.lift_lt.mpr (Cardinal.lt_ord.mp α.2))

private lemma mk_le_domOrd (α : DomOrd) :
    #{β : DomOrd // β ≤ α} < Cardinal.lift.{1} Cardinal.dominatingNumber := by
  have hsucc : Order.succ α.1 < Cardinal.dominatingNumber.ord :=
    (Cardinal.isSuccLimit_ord aleph0_le_dominatingNumber).succ_lt α.2
  let α' : DomOrd := ⟨Order.succ α.1, hsucc⟩
  let f : {β : DomOrd // β ≤ α} → {β : DomOrd // β < α'} := fun β ↦
    ⟨β.1, Order.lt_succ_of_le (show β.1.1 ≤ α.1 from β.2)⟩
  have hf : Function.Injective f := fun a b hab ↦
    Subtype.ext (congrArg (fun p : {β : DomOrd // β < α'} ↦ p.1) hab)
  exact lt_of_le_of_lt (Cardinal.mk_le_of_injective hf) (mk_lt_domOrd α')

private def monBound (d : ℕ → ℕ) (c : ℕ) (n : ℕ) : ℕ :=
  c + ∑ i ∈ Finset.range (n + 1), d i

private lemma monBound_monotone (d : ℕ → ℕ) (c : ℕ) : Monotone (monBound d c) := fun a b hab ↦ by
  dsimp only [monBound]
  exact Nat.add_le_add_left
    (Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hab))) c

private lemma exists_monotone_dominating_domOrd :
    ∃ h : DomOrd → (ℕ → ℕ),
      (∀ α, Monotone (h α)) ∧ ∀ f : ℕ → ℕ, ∃ α, ∀ n, f n ≤ h α n := by
  obtain ⟨D, hDdom, hDcard⟩ := Cardinal.exists_isDominatingSeq_card_eq_dominatingNumber
  have hmk_prod : #(ULift.{1} ↥D × ULift.{1} ℕ) = Cardinal.lift.{1} Cardinal.dominatingNumber := by
    have hnat : (#ℕ : Cardinal.{0}) = ℵ₀ := by simp
    have hle : (ℵ₀ : Cardinal.{1}) ≤ Cardinal.lift.{1} Cardinal.dominatingNumber := by
      simpa only [Cardinal.lift_aleph0] using Cardinal.lift_le.mpr aleph0_le_dominatingNumber
    rw [Cardinal.mk_prod, Cardinal.mk_uLift, Cardinal.mk_uLift, hDcard, hnat, Cardinal.lift_aleph0,
      Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.mul_eq_left hle hle (by simp)
  obtain ⟨e⟩ := Cardinal.eq.mp (mk_domOrd.trans hmk_prod.symm)
  refine ⟨fun α ↦ monBound (e α).1.down.1 (e α).2.down,
    fun α ↦ monBound_monotone _ _, fun f ↦ ?_⟩
  obtain ⟨d, hd, hevt⟩ := Topology.isDominatingSeq_iff.mp hDdom f
  rw [Filter.eventually_atTop] at hevt
  obtain ⟨N, hN⟩ := hevt
  let c : ℕ := ∑ i ∈ Finset.range N, f i
  refine ⟨e.symm (ULift.up ⟨d, hd⟩, ULift.up c), fun n ↦ ?_⟩
  simp only [Equiv.apply_symm_apply]
  by_cases hn : n < N
  · have hfc : f n ≤ c :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr hn)
    exact le_trans hfc (Nat.le_add_right _ _)
  · have hfd : f n ≤ d n := (hN n (not_lt.mp hn)).le
    have hdsum : d n ≤ ∑ i ∈ Finset.range (n + 1), d i :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self n))
    exact le_trans (le_trans hfd hdsum) (Nat.le_add_left _ _)

/-! ### Construction of the Chaber--Pol subspace $X \subseteq (\mathbb{N} \to \mathrm{Bool})$ -/

private def gappedSeq (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0 + 1
  | n + 1 => max (gappedSeq f n + 2) (f (n + 1))

private lemma gappedSeq_strictMono (f : ℕ → ℕ) : StrictMono (gappedSeq f) :=
  strictMono_nat_of_lt_succ fun n ↦
    lt_of_lt_of_le (by omega : gappedSeq f n < gappedSeq f n + 2) (le_max_left _ _)

private lemma gappedSeq_ge (f : ℕ → ℕ) (n : ℕ) : f n ≤ gappedSeq f n := by
  cases n with
  | zero => exact Nat.le_succ (f 0)
  | succ n => exact le_max_right _ _

private lemma gappedSeq_gap (f : ℕ → ℕ) (n : ℕ) : gappedSeq f n + 1 ∉ range (gappedSeq f) := by
  rintro ⟨j, hj⟩
  rcases lt_trichotomy j n with hlt | rfl | hgt
  · have := gappedSeq_strictMono f hlt
    omega
  · omega
  · have hle : gappedSeq f (n + 1) ≤ gappedSeq f j := (gappedSeq_strictMono f).monotone hgt
    have hstep : gappedSeq f n + 2 ≤ gappedSeq f (n + 1) := le_max_left _ _
    omega

private lemma exists_chaberPol_points (h : DomOrd → (ℕ → ℕ)) (hh : ∀ α, Monotone (h α)) :
    ∃ x : DomOrd → (ℕ → Bool),
      (∀ α, x α ∈ P1 ∧ x α ∈ P2) ∧
      (∀ α β, β < α → x α ∉ compactBox (h β)) ∧
      (∀ α, ∀ hx : x α ∈ P2, ¬ (∀ᶠ m in atTop, enumFalse ⟨x α, hx⟩ m ≤ h α m)) := by
  classical
  have hex : ∀ α : DomOrd,
      ∃ p : ℕ → Bool,
        (p ∈ P1 ∧ p ∈ P2) ∧
        (∀ β : DomOrd, β < α → p ∉ compactBox (h β)) ∧
        (∀ hp : p ∈ P2, ¬ (∀ᶠ m in atTop, enumFalse ⟨p, hp⟩ m ≤ h α m)) := fun α ↦ by
    have hbound : ∀ β : {β : DomOrd // β < α},
        ∃ b : ℕ → ℕ, ∀ y (hy : y ∈ bloatMap (h α) ⁻¹' compactBox (h β.1)),
          ∀ n, enumTrue ⟨y, (bloatMap_mem_p1_iff (h α) y).mp (compactBox_subset_p1 (h β.1) hy)⟩ n ≤
            b n := fun β ↦ by
      have hclosed : IsClosed (bloatMap (h α) ⁻¹' compactBox (h β.1)) :=
        (isClosed_compactBox (h β.1)).preimage (continuous_bloatMap (h α))
      have hsub : bloatMap (h α) ⁻¹' compactBox (h β.1) ⊆ P1 := fun y hy ↦
        (bloatMap_mem_p1_iff (h α) y).mp (compactBox_subset_p1 (h β.1) hy)
      exact exists_bound_of_isCompact_subset_p1 hclosed.isCompact hsub
    choose b hb using hbound
    obtain ⟨f, hf⟩ := Cardinal.exists_frequently_lt_of_mk_lt_dominatingNumber b (mk_lt_domOrd α)
    let u : ℕ → ℕ := gappedSeq f
    have hu_strict : StrictMono u := gappedSeq_strictMono f
    let y : ℕ → Bool := fun k ↦ decide (k ∈ range u)
    have hy1 : y ∈ P1 := by
      have heq : {k | y k = true} = range u := by ext k; simp [y]
      change {k | y k = true}.Infinite
      rw [heq]
      exact infinite_range_of_injective hu_strict.injective
    have hy2 : y ∈ P2 := by
      have hsub : range (fun n ↦ u n + 1) ⊆ {k | y k = false} := by
        rintro _ ⟨n, rfl⟩
        simp only [mem_ofPred_eq, y, decide_eq_false_iff_not]
        exact gappedSeq_gap f n
      have hinj : Function.Injective (fun n ↦ u n + 1) := fun a b hab ↦
        hu_strict.injective (Nat.succ.inj hab)
      exact (infinite_range_of_injective hinj).mono hsub
    have hy_enum : ∀ n, enumTrue ⟨y, hy1⟩ n = u n := fun n ↦ by
      have heq : {k | y k = true} = range u := by ext k; simp [y]
      have hagree : ∀ k ≤ enumTrue ⟨y, hy1⟩ n, k ∈ {k | y k = true} ↔ k ∈ range u := fun k _ ↦ by
        rw [heq]
      have h1 := enumSet_eq_of_agree hy1 (infinite_range_of_injective hu_strict.injective) hagree n
        le_rfl
      exact h1.trans (enumSet_range_strictMono hu_strict n)
    refine ⟨bloatMap (h α) y, ⟨(bloatMap_mem_p1_iff (h α) y).mpr hy1, bloatMap_mem_p2 (h α) hy2⟩,
      fun β hβα hmem ↦ ?_, fun _ ↦ not_eventually_le_bloatMap (hh α) hy1 hy2⟩
    obtain ⟨n, hn⟩ := (hf ⟨β, hβα⟩).exists
    have hle1 : u n ≤ b ⟨β, hβα⟩ n := by
      have := hb ⟨β, hβα⟩ y hmem n
      rwa [hy_enum n] at this
    have hle2 : f n ≤ u n := gappedSeq_ge f n
    omega
  choose x hx12 hxbox hxunb using hex
  exact ⟨x, hx12, hxbox, hxunb⟩

/-- Counterexample to the literal statement of Theorem 2.10 (`\label{AD}`, lines
206--221) of `arXiv:2307.00487v1`: there exists a nonempty regular, second-countable subspace
$X \subseteq (\mathbb{N} \to \mathrm{Bool})$ (on which $\theta$-open sets coincide with open sets)
that satisfies $U_{\mathrm{fin}}(\theta\text{-}\Omega, \theta\text{-}\mathcal{O})$ — in both the
canonical `Topology.HasUnionFinSelection` formulation and the sequential `HasUFinSelection`
formulation — yet is not $\theta$-Hurewicz. -/
theorem exists_thetaMenger_not_isThetaHurewiczSpace :
    ∃ (X : Set (ℕ → Bool)), X.Nonempty ∧
      Topology.HasUnionFinSelection
        (Topology.omegaCoversIn {U : Set X | IsThetaOpen U})
        (Topology.properCoversIn {U : Set X | IsThetaOpen U}) ∧
      HasUFinSelection
        (omegaCoversOf (IsThetaOpen : Set X → Prop))
        (openSeqCoversOf (IsThetaOpen : Set X → Prop)) ∧
      ¬ IsThetaHurewiczSpace X := by
  classical
  obtain ⟨h, hh_mono, hh_dom⟩ := exists_monotone_dominating_domOrd
  obtain ⟨x, hx12, hxbox, hxunb⟩ := exists_chaberPol_points h hh_mono
  let X : Set (ℕ → Bool) := Q1 ∪ range x
  have hXne : X.Nonempty := q1_nonempty.mono subset_union_left
  have hXP2 : X ⊆ P2 := by
    rintro p (hp | ⟨α, rfl⟩)
    · exact q1_subset_p2 hp
    · exact (hx12 α).2
  have hnotThetaHur : ¬ IsThetaHurewiczSpace X := by
    intro hHur
    let F : X → (ℕ → ℕ) := fun p ↦ enumFalse ⟨p.1, hXP2 p.2⟩
    have hFcont : Continuous F := continuous_enumFalse.comp (continuous_inclusion hXP2)
    have hbdd : Topology.IsEventuallyBoundedSeq (range F) :=
      hHur.isEventuallyBoundedSeq_range_of_continuous hFcont
    obtain ⟨g, hg⟩ := Topology.isEventuallyBoundedSeq_iff.mp hbdd
    obtain ⟨α, hα⟩ := hh_dom g
    have hxα : x α ∈ X := Or.inr (mem_range_self α)
    have hevt_g : ∀ᶠ m in atTop, enumFalse ⟨x α, (hx12 α).2⟩ m ≤ g m :=
      hg (F ⟨x α, hxα⟩) (mem_range_self (⟨x α, hxα⟩ : X))
    have hevt_h : ∀ᶠ m in atTop, enumFalse ⟨x α, (hx12 α).2⟩ m ≤ h α m :=
      hevt_g.mono fun m hm ↦ le_trans hm (hα m)
    exact hxunb α (hx12 α).2 hevt_h
  have hMenger : ∀ 𝒜 : ℕ → Set (Set X),
      (∀ k, (∀ U ∈ 𝒜 k, IsOpen U) ∧ ⋃₀ 𝒜 k = univ) →
      ∃ ℬ : ℕ → Set (Set X), (∀ k, ℬ k ⊆ 𝒜 k ∧ (ℬ k).Finite) ∧
        ⋃ k, ⋃₀ ℬ k = univ := by
    intro 𝒜 h𝒜
    have : Nonempty Q1 := q1_nonempty.to_subtype
    have : Countable Q1 := Set.countable_coe_iff.mpr q1_countable
    obtain ⟨q, hq_surj⟩ := exists_surjective_nat Q1
    have hpick_even : ∀ j : ℕ, ∃ U ∈ 𝒜 (2 * j), (⟨(q j).1, Or.inl (q j).2⟩ : X) ∈ U := fun j ↦
      mem_sUnion.mp ((h𝒜 (2 * j)).2.symm ▸ mem_univ _)
    choose Ueven hUeven_mem hqUeven using hpick_even
    have hlift : ∀ j : ℕ, ∃ W : Set (ℕ → Bool), IsOpen W ∧ Subtype.val ⁻¹' W = Ueven j := fun j ↦
      isOpen_induced_iff.mp ((h𝒜 (2 * j)).1 (Ueven j) (hUeven_mem j))
    choose Weven hWeven_open hWeven_pre using hlift
    let W : Set (ℕ → Bool) := ⋃ j, Weven j
    have hW_open : IsOpen W := isOpen_iUnion hWeven_open
    have hQ1W : Q1 ⊆ W := fun p hp ↦ by
      obtain ⟨j, hj⟩ := hq_surj ⟨p, hp⟩
      refine mem_iUnion.mpr ⟨j, ?_⟩
      have hmem : (⟨(q j).1, Or.inl (q j).2⟩ : X) ∈ Subtype.val ⁻¹' Weven j := by
        rw [hWeven_pre j]; exact hqUeven j
      simpa [hj] using hmem
    let K : Set (ℕ → Bool) := Wᶜ
    have hKc : IsCompact K := hW_open.isClosed_compl.isCompact
    have hKP1 : K ⊆ P1 := fun p hp hpQ1 ↦ hp (hQ1W hpQ1)
    obtain ⟨bK, hbK⟩ := exists_bound_of_isCompact_subset_p1 hKc hKP1
    obtain ⟨α₀, hα₀⟩ := hh_dom bK
    have hK_box : K ⊆ compactBox (h α₀) := fun p hp ↦
      (mem_compactBox_iff (h α₀) ⟨p, hKP1 hp⟩).mpr fun n ↦ le_trans (hbK p hp n) (hα₀ n)
    let R : Set X := {p : X | p.1 ∉ W}
    have hR_card : #R < Cardinal.dominatingNumber := by
      have hexα : ∀ p : R, ∃ α : {β : DomOrd // β ≤ α₀}, p.1.1 = x α.1 := fun p ↦ by
        have hpK : p.1.1 ∈ K := p.2
        have hpNotQ1 : p.1.1 ∉ Q1 := hKP1 hpK
        rcases p.1.2 with hpQ1 | ⟨α, hαeq⟩
        · exact absurd hpQ1 hpNotQ1
        · have hle : α ≤ α₀ := by
            by_contra hnot
            have hlt : α₀ < α := lt_of_not_ge hnot
            exact hxbox α α₀ hlt (hαeq ▸ hK_box hpK)
          exact ⟨⟨α, hle⟩, hαeq.symm⟩
      choose αR hαR using hexα
      have hinj : Function.Injective (fun p : ULift.{1} R ↦ αR p.down) := fun a b hab ↦ by
        dsimp only at hab
        apply ULift.ext
        apply Subtype.ext
        apply Subtype.ext
        rw [hαR a.down, hαR b.down, hab]
      have hlift : Cardinal.lift.{1} #R < Cardinal.lift.{1} Cardinal.dominatingNumber := by
        rw [← Cardinal.mk_uLift]
        exact lt_of_le_of_lt (Cardinal.mk_le_of_injective hinj) (mk_le_domOrd α₀)
      exact Cardinal.lift_lt.mp hlift
    have hodd_cov : ∀ j : ℕ, ∃ V : ℕ → Set X, (∀ m, V m ∈ 𝒜 (2 * j + 1)) ∧ ⋃ m, V m = univ := by
      intro j
      obtain ⟨𝒯, h𝒯cnt, h𝒯sub, h𝒯eq⟩ :=
        isOpen_sUnion_countable (𝒜 (2 * j + 1)) (h𝒜 (2 * j + 1)).1
      have h𝒯cov : ⋃₀ 𝒯 = univ := h𝒯eq.trans (h𝒜 (2 * j + 1)).2
      have h𝒯ne : 𝒯.Nonempty := by
        by_contra hemp
        rw [not_nonempty_iff_eq_empty] at hemp
        obtain ⟨p0, hp0⟩ := hXne
        have : (⟨p0, hp0⟩ : X) ∈ ⋃₀ 𝒯 := h𝒯cov.symm ▸ mem_univ _
        simp [hemp] at this
      have : Nonempty 𝒯 := h𝒯ne.to_subtype
      have : Countable 𝒯 := Set.countable_coe_iff.mpr h𝒯cnt
      obtain ⟨e, he⟩ := exists_surjective_nat 𝒯
      refine ⟨fun m ↦ (e m).1, fun m ↦ h𝒯sub (e m).2, eq_univ_iff_forall.mpr fun p ↦ ?_⟩
      obtain ⟨U, hU𝒯, hpU⟩ := mem_sUnion.mp (h𝒯cov.symm ▸ mem_univ p)
      obtain ⟨m, hm⟩ := he ⟨U, hU𝒯⟩
      exact mem_iUnion.mpr ⟨m, by simpa [hm] using hpU⟩
    choose Vodd hVodd_mem hVodd_cov using hodd_cov
    have hpsi_ex : ∀ (p : R) (j : ℕ), ∃ m : ℕ, p.1 ∈ Vodd j m := fun p j ↦
      mem_iUnion.mp ((hVodd_cov j).symm ▸ mem_univ p.1)
    choose ψ hψ using hpsi_ex
    obtain ⟨g, hg⟩ := Cardinal.exists_frequently_lt_of_mk_lt_dominatingNumber₀ ψ hR_card
    let ℬ : ℕ → Set (Set X) := fun k ↦
      if k % 2 = 0 then {Ueven (k / 2)} else Vodd (k / 2) '' {m | m < g (k / 2)}
    refine ⟨ℬ, fun k ↦ ?_, eq_univ_iff_forall.mpr fun p ↦ ?_⟩
    · by_cases hk : k % 2 = 0
      · simp only [ℬ, hk, ↓reduceIte]
        refine ⟨singleton_subset_iff.mpr ?_, finite_singleton _⟩
        have hmem := hUeven_mem (k / 2)
        rwa [show 2 * (k / 2) = k by omega] at hmem
      · simp only [ℬ, hk, ↓reduceIte]
        refine ⟨?_, (finite_lt_nat (g (k / 2))).image _⟩
        rintro _ ⟨m, _, rfl⟩
        have hmem := hVodd_mem (k / 2) m
        rwa [show 2 * (k / 2) + 1 = k by omega] at hmem
    · by_cases hpW : p.1 ∈ W
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hpW
        refine mem_iUnion.mpr ⟨2 * j, mem_sUnion.mpr ⟨Ueven j, ?_, ?_⟩⟩
        · simp [ℬ]
        · rw [← hWeven_pre j]; exact hj
      · obtain ⟨j, hj⟩ := (hg ⟨p, hpW⟩).exists
        refine mem_iUnion.mpr
          ⟨2 * j + 1, mem_sUnion.mpr ⟨Vodd j (ψ ⟨p, hpW⟩ j), ?_, hψ ⟨p, hpW⟩ j⟩⟩
        have hmod : (2 * j + 1) % 2 ≠ 0 := by omega
        have hdiv : (2 * j + 1) / 2 = j := by omega
        simp only [ℬ, hmod, ↓reduceIte, hdiv]
        exact ⟨ψ ⟨p, hpW⟩ j, hj, rfl⟩
  have htheta_of_open : ∀ U : Set X, IsOpen U → IsThetaOpen U := fun U hU ↦
    isOpen_thetaTopology_iff.mp (by rwa [thetaTopology_eq_self])
  refine ⟨X, hXne, ?_, ?_, hnotThetaHur⟩
  · rw [Topology.hasUnionFinSelection_iff]
    intro 𝒜 h𝒜
    have h𝒜o : ∀ k, (∀ U ∈ 𝒜 k, IsOpen U) ∧ ⋃₀ 𝒜 k = univ := fun k ↦ by
      have hk := Topology.mem_omegaCoversIn_iff.mp (h𝒜 k)
      exact ⟨fun U hU ↦ (hk.1 hU).isOpen,
        (Topology.isProperCover_iff.mp (Topology.isOmegaCover_iff.mp hk.2).1).1⟩
    obtain ⟨ℬ, hℬ, hℬcov⟩ := hMenger 𝒜 h𝒜o
    refine ⟨ℬ, hℬ, ?_⟩
    by_cases huniv : ∃ n, ⋃₀ ℬ n = univ
    · exact Or.inr huniv
    · refine Or.inl (Topology.mem_properCoversIn_iff.mpr ⟨?_,
        Topology.isProperCover_iff.mpr ⟨?_, ?_⟩⟩)
      · rintro _ ⟨n, rfl⟩
        exact htheta_of_open _ (isOpen_sUnion fun U hU ↦ (h𝒜o n).1 U ((hℬ n).1 hU))
      · rw [sUnion_range]
        exact hℬcov
      · rintro ⟨n, hn⟩
        exact huniv ⟨n, hn⟩
  · rw [hasUFinSelection_iff]
    intro 𝒜 h𝒜
    have h𝒜o : ∀ k, (∀ U ∈ 𝒜 k, IsOpen U) ∧ ⋃₀ 𝒜 k = univ := fun k ↦ by
      have hk := mem_omegaCoversOf_iff.mp (h𝒜 k)
      refine ⟨fun U hU ↦ (hk.1 U hU).isOpen, eq_univ_iff_forall.mpr fun p ↦ ?_⟩
      obtain ⟨U, hU, hpU⟩ := hk.2 {p}
      exact mem_sUnion.mpr ⟨U, hU, hpU (by simp)⟩
    obtain ⟨ℬ, hℬ, hℬcov⟩ := hMenger 𝒜 h𝒜o
    refine ⟨ℬ, hℬ, mem_openSeqCoversOf_iff.mpr ⟨fun k ↦ ?_, hℬcov⟩⟩
    exact htheta_of_open _ (isOpen_sUnion fun U hU ↦ (h𝒜o k).1 U ((hℬ k).1 hU))

end ChaberPolConstruction

section Corollary2_14Counterexample

private lemma dense_q1 : Dense Q1 := by
  rw [dense_iff_inter_open]
  rintro U hUo ⟨x, hxU⟩
  obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.mp hUo x hxU
  let y : ℕ → Bool := fun k ↦ if k ∈ I then x k else false
  have hyU : y ∈ U := hIu fun k hk ↦ by
    have hkI : k ∈ I := Finset.mem_coe.mp hk
    simpa only [y, hkI, ↓reduceIte] using (hu k hkI).2
  have hyQ1 : y ∈ Q1 := I.finite_toSet.subset fun k hk ↦ by
    by_contra hkI
    have hkI' : k ∉ I := Finset.mem_coe.not.mp hkI
    have hfalse : y k = false := by simp only [y, hkI', ↓reduceIte]
    have htrue : y k = true := hk
    exact Bool.noConfusion (htrue.symm.trans hfalse)
  exact ⟨y, hyU, hyQ1⟩

private lemma ufin_of_card_finset_lt_dominatingNumber {Y : Set (ℕ → Bool)} (hYne : Y.Nonempty)
    (hFinCard : #(Finset Y) < Cardinal.dominatingNumber) :
    ∀ 𝒜 : ℕ → Set (Set Y), (∀ k, (∀ U ∈ 𝒜 k, IsOpen U) ∧ ⋃₀ 𝒜 k = univ) →
      ∃ ℬ : ℕ → Set (Set Y), (∀ k, ℬ k ⊆ 𝒜 k ∧ (ℬ k).Finite) ∧
        ∀ F : Finset Y, ∃ k : ℕ, (F : Set Y) ⊆ ⋃₀ ℬ k := by
  classical
  intro 𝒜 h𝒜
  have hcov : ∀ k : ℕ, ∃ V : ℕ → Set Y, (∀ m, V m ∈ 𝒜 k) ∧ ⋃ m, V m = univ := fun k ↦ by
    obtain ⟨𝒯, h𝒯cnt, h𝒯sub, h𝒯eq⟩ := isOpen_sUnion_countable (𝒜 k) (h𝒜 k).1
    have h𝒯cov : ⋃₀ 𝒯 = univ := h𝒯eq.trans (h𝒜 k).2
    have h𝒯ne : 𝒯.Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty] at hemp
      obtain ⟨p0, hp0⟩ := hYne
      have : (⟨p0, hp0⟩ : Y) ∈ ⋃₀ 𝒯 := h𝒯cov.symm ▸ mem_univ _
      simp [hemp] at this
    have : Nonempty 𝒯 := h𝒯ne.to_subtype
    have : Countable 𝒯 := Set.countable_coe_iff.mpr h𝒯cnt
    obtain ⟨e, he⟩ := exists_surjective_nat 𝒯
    refine ⟨fun m ↦ (e m).1, fun m ↦ h𝒯sub (e m).2, eq_univ_iff_forall.mpr fun p ↦ ?_⟩
    obtain ⟨U, hU𝒯, hpU⟩ := mem_sUnion.mp (h𝒯cov.symm ▸ mem_univ p)
    obtain ⟨m, hm⟩ := he ⟨U, hU𝒯⟩
    exact mem_iUnion.mpr ⟨m, by simpa [hm] using hpU⟩
  choose V hV_mem hV_cov using hcov
  have hex : ∀ (y : Y) (k : ℕ), ∃ m : ℕ, y ∈ V k m := fun y k ↦
    mem_iUnion.mp ((hV_cov k).symm ▸ mem_univ y)
  let ψ : Finset Y → ℕ → ℕ := fun F k ↦ F.sup fun y ↦ Nat.find (hex y k)
  obtain ⟨g, hg⟩ := Cardinal.exists_frequently_lt_of_mk_lt_dominatingNumber₀ ψ hFinCard
  let ℬ : ℕ → Set (Set Y) := fun k ↦ V k '' {m | m < g k}
  refine ⟨ℬ, fun k ↦ ⟨?_, (finite_lt_nat (g k)).image _⟩, fun F ↦ ?_⟩
  · rintro _ ⟨m, _, rfl⟩
    exact hV_mem k m
  · obtain ⟨k, hk⟩ := (hg F).exists
    refine ⟨k, fun y hyF ↦ mem_sUnion.mpr ⟨V k (Nat.find (hex y k)), ?_, Nat.find_spec (hex y k)⟩⟩
    have hm_lt : Nat.find (hex y k) < g k :=
      lt_of_le_of_lt (Finset.le_sup (f := fun z ↦ Nat.find (hex z k)) (Finset.mem_coe.mp hyF)) hk
    exact ⟨Nat.find (hex y k), hm_lt, rfl⟩

/-- Counterexample under $\mathfrak{b} < \mathfrak{d}$ (whose ZFC consistency is cited at
`arXiv:2307.00487v1`, line 364) refuting the literal printed statement of Corollary 2.14
(`\label{BHO}`, lines 262--264): there exists an extremally disconnected topological space $E$
satisfying $U_{\mathrm{fin}}(\theta\text{-}\Omega, \theta\text{-}\Omega)$ (in both the canonical
`Topology.HasUnionFinSelection` formulation and the sequential `HasUFinSelection` formulation)
that is not $\theta$-Hurewicz. -/
theorem exists_extremallyDisconnected_thetaOmegaUFin_not_isThetaHurewiczSpace_of_lt
    (hbd : Cardinal.boundingNumber < Cardinal.dominatingNumber) :
    ∃ (E : Type) (t : TopologicalSpace E),
      @ExtremallyDisconnected E t ∧
      @Topology.HasUnionFinSelection E
        (Topology.omegaCoversIn {U : Set E | @IsThetaOpen E t U})
        (Topology.omegaCoversIn {U : Set E | @IsThetaOpen E t U}) ∧
      @HasUFinSelection E
        (omegaCoversOf (fun U ↦ @IsThetaOpen E t U))
        (omegaSeqCoversOf (fun U ↦ @IsThetaOpen E t U)) ∧
      ¬ @IsThetaHurewiczSpace E t := by
  classical
  obtain ⟨B, hB_unb, hB_card⟩ := Cardinal.exists_not_isEventuallyBoundedSeq_card_eq_boundingNumber
  let zOf : (ℕ → ℕ) → (ℕ → Bool) := fun f k ↦ !decide (k ∈ range (gappedSeq f))
  have hzOf_false : ∀ f : ℕ → ℕ, {k : ℕ | zOf f k = false} = range (gappedSeq f) := fun f ↦ by
    ext k
    simp only [zOf, mem_ofPred_eq, Bool.not_eq_false', decide_eq_true_eq]
  have hzOf_p2 : ∀ f : ℕ → ℕ, zOf f ∈ P2 := fun f ↦ by
    change ({k : ℕ | zOf f k = false}).Infinite
    rw [hzOf_false f]
    exact infinite_range_of_injective (gappedSeq_strictMono f).injective
  have hzOf_enum : ∀ (f : ℕ → ℕ) (n : ℕ),
      enumFalse ⟨zOf f, hzOf_p2 f⟩ n = gappedSeq f n := fun f n ↦ by
    have hagree : ∀ k ≤ enumFalse ⟨zOf f, hzOf_p2 f⟩ n,
        k ∈ {k | zOf f k = false} ↔ k ∈ range (gappedSeq f) := fun k _ ↦ by
      rw [hzOf_false f]
    have h1 := enumSet_eq_of_agree (hzOf_p2 f)
      (infinite_range_of_injective (gappedSeq_strictMono f).injective) hagree n le_rfl
    exact h1.trans (enumSet_range_strictMono (gappedSeq_strictMono f) n)
  let Y : Set (ℕ → Bool) := Q1 ∪ zOf '' B
  have hYne : Y.Nonempty := q1_nonempty.mono subset_union_left
  have hYP2 : Y ⊆ P2 := by
    rintro p (hp | ⟨f, _, rfl⟩)
    · exact q1_subset_p2 hp
    · exact hzOf_p2 f
  have hY_inf : Infinite Y := by
    let ι : ℕ → Y := fun n ↦ ⟨fun k ↦ decide (k = n), Or.inl (by
      have heq : {k : ℕ | decide (k = n) = true} = {n} := by ext k; simp
      change {k : ℕ | decide (k = n) = true}.Finite
      rw [heq]
      exact finite_singleton n)⟩
    have hinj : Function.Injective ι := fun m n hmn ↦ by
      have hval := congrFun (congrArg Subtype.val hmn) m
      simpa [ι] using hval
    exact Infinite.of_injective ι hinj
  have hY_card : #Y < Cardinal.dominatingNumber := by
    have hAleph0_lt_d : ℵ₀ < Cardinal.dominatingNumber :=
      Cardinal.aleph0_lt_boundingNumber.trans hbd
    have hQ1_lt_d : #Q1 < Cardinal.dominatingNumber :=
      (Cardinal.le_aleph0_iff_set_countable.mpr q1_countable).trans_lt hAleph0_lt_d
    have hIm_lt_d : #(zOf '' B) < Cardinal.dominatingNumber :=
      (Cardinal.mk_image_le.trans_eq hB_card).trans_lt hbd
    exact (Cardinal.mk_union_le Q1 (zOf '' B)).trans_lt
      (Cardinal.add_lt_of_lt hAleph0_lt_d.le hQ1_lt_d hIm_lt_d)
  have hFinset_card : #(Finset Y) < Cardinal.dominatingNumber := by
    rw [Cardinal.mk_finset_of_infinite]
    exact hY_card
  have hnotHur_Y : ¬ IsThetaHurewiczSpace Y := by
    intro hHur
    let F : Y → (ℕ → ℕ) := fun p ↦ enumFalse ⟨p.1, hYP2 p.2⟩
    have hFcont : Continuous F := continuous_enumFalse.comp (continuous_inclusion hYP2)
    obtain ⟨g, hg⟩ := Topology.isEventuallyBoundedSeq_iff.mp
      (hHur.isEventuallyBoundedSeq_range_of_continuous hFcont)
    refine hB_unb (Topology.isEventuallyBoundedSeq_iff.mpr ⟨g, fun f hfB ↦ ?_⟩)
    have hmem : zOf f ∈ Y := Or.inr ⟨f, hfB, rfl⟩
    have hevt : ∀ᶠ n in atTop, F ⟨zOf f, hmem⟩ n ≤ g n :=
      hg (F ⟨zOf f, hmem⟩) (mem_range_self (⟨zOf f, hmem⟩ : Y))
    refine hevt.mono fun n hn ↦ ?_
    have hge : f n ≤ F ⟨zOf f, hmem⟩ n := by
      dsimp only [F]
      rw [hzOf_enum f n]
      exact gappedSeq_ge f n
    exact le_trans hge hn
  have hY_ufin := ufin_of_card_finset_lt_dominatingNumber hYne hFinset_card
  have : Nonempty Q1 := q1_nonempty.to_subtype
  have : Countable Q1 := Set.countable_coe_iff.mpr q1_countable
  obtain ⟨q, hq_surj⟩ := exists_surjective_nat Q1
  let g0 : ℕ → (ℕ → Bool) := fun n ↦ (q n).1
  let π : StoneCech ℕ → (ℕ → Bool) := stoneCechExtend (continuous_of_discreteTopology (f := g0))
  have hπ_cont : Continuous π := continuous_stoneCechExtend _
  have hπ_ext : ∀ n : ℕ, π (stoneCechUnit n) = (q n).1 := fun n ↦
    stoneCechExtend_stoneCechUnit (continuous_of_discreteTopology (f := g0)) n
  have hπ_surj : Function.Surjective π := by
    have hQ1_sub : Q1 ⊆ range π := fun p hp ↦ by
      obtain ⟨n, hn⟩ := hq_surj ⟨p, hp⟩
      exact ⟨stoneCechUnit n, (hπ_ext n).trans (congrArg Subtype.val hn)⟩
    have hclosed : IsClosed (range π) := by
      rw [← image_univ]
      exact (isCompact_univ.image hπ_cont).isClosed
    have huniv : univ ⊆ range π := by
      rw [← dense_q1.closure_eq]
      exact closure_minimal hQ1_sub hclosed
    intro p
    exact huniv (mem_univ p)
  let E : Set (StoneCech ℕ) := π ⁻¹' Y
  have hE_dense : Dense E := denseRange_stoneCechUnit.mono (by
    rintro _ ⟨n, rfl⟩
    change π (stoneCechUnit n) ∈ Y
    rw [hπ_ext n]
    exact Or.inl (q n).2)
  have hED_sc : ExtremallyDisconnected (StoneCech ℕ) :=
    CompactT2.Projective.extremallyDisconnected StoneCech.projective
  have hED_E : ExtremallyDisconnected E := by
    refine ⟨fun U hU ↦ ?_⟩
    obtain ⟨W, hWo, rfl⟩ := Topology.IsEmbedding.subtypeVal.isInducing.isOpen_iff.mp hU
    have hcl : closure ((Subtype.val : E → StoneCech ℕ) ⁻¹' W) =
        (Subtype.val : E → StoneCech ℕ) ⁻¹' closure W := by
      refine Subset.antisymm
        (closure_minimal (fun x (hx : x.1 ∈ W) ↦ subset_closure hx)
          (isClosed_closure.preimage continuous_subtype_val))
        fun x hx ↦ mem_closure_iff.mpr fun O hOo hxO ↦ ?_
      obtain ⟨V, hVo, rfl⟩ := Topology.IsEmbedding.subtypeVal.isInducing.isOpen_iff.mp hOo
      obtain ⟨z, hzV, hzW⟩ := mem_closure_iff.mp hx V hVo hxO
      obtain ⟨y, ⟨hyV, hyW⟩, hyE⟩ :=
        hE_dense.inter_open_nonempty (V ∩ W) (hVo.inter hWo) ⟨z, hzV, hzW⟩
      exact ⟨⟨y, hyE⟩, hyV, hyW⟩
    rw [hcl]
    exact (hED_sc.open_closure W hWo).preimage continuous_subtype_val
  let πE : E → Y := fun x ↦ ⟨π x.1, x.2⟩
  have hπE_cont : Continuous πE := (hπ_cont.comp continuous_subtype_val).subtype_mk _
  have hπE_surj : Function.Surjective πE := fun y ↦ by
    obtain ⟨x, hx⟩ := hπ_surj y.1
    have hxE : x ∈ E := by
      change π x ∈ Y
      rw [hx]
      exact y.2
    exact ⟨⟨x, hxE⟩, Subtype.ext hx⟩
  have hπE_closed : IsClosedMap πE := fun F hFc ↦ by
    obtain ⟨C, hCc, rfl⟩ := Topology.IsEmbedding.subtypeVal.isInducing.isClosed_iff.mp hFc
    have himg_closed : IsClosed (π '' C) := (hCc.isCompact.image hπ_cont).isClosed
    have heq : πE '' ((Subtype.val : E → StoneCech ℕ) ⁻¹' C) =
        (Subtype.val : Y → (ℕ → Bool)) ⁻¹' (π '' C) := by
      ext y
      simp only [mem_image, mem_preimage, Subtype.exists]
      refine ⟨fun ⟨z, hzE, hzC, hzy⟩ ↦ ⟨z, hzC, congrArg Subtype.val hzy⟩,
        fun ⟨z, hzC, hzy⟩ ↦ ⟨z, ?_, hzC, Subtype.ext hzy⟩⟩
      change π z ∈ Y
      rw [hzy]
      exact y.2
    rw [heq]
    exact himg_closed.preimage continuous_subtype_val
  have hπE_fib : ∀ y : Y, IsCompact (πE ⁻¹' {y}) := fun y ↦ by
    rw [Topology.IsEmbedding.subtypeVal.isInducing.isCompact_iff]
    have heq : (Subtype.val : E → StoneCech ℕ) '' (πE ⁻¹' {y}) = π ⁻¹' {y.1} := by
      ext z
      simp only [mem_image, mem_preimage, mem_singleton_iff, Subtype.exists]
      refine ⟨fun ⟨w, _, hwy, hwz⟩ ↦ hwz ▸ congrArg Subtype.val hwy, fun hz ↦ ?_⟩
      have hzE : z ∈ E := by
        change π z ∈ Y
        rw [hz]
        exact y.2
      exact ⟨z, hzE, Subtype.ext hz, rfl⟩
    rw [heq]
    exact (isClosed_singleton.preimage hπ_cont).isCompact
  have hE_ufin : ∀ 𝒜 : ℕ → Set (Set E),
      (∀ k, (∀ U ∈ 𝒜 k, IsOpen U) ∧ ⋃₀ 𝒜 k = univ) →
      ∃ ℬ : ℕ → Set (Set E), (∀ k, ℬ k ⊆ 𝒜 k ∧ (ℬ k).Finite) ∧
        ∀ F : Finset E, ∃ k : ℕ, (F : Set E) ⊆ ⋃₀ ℬ k := by
    intro 𝒜 h𝒜
    have hfib : ∀ (k : ℕ) (y : Y),
        ∃ ℱ : Set (Set E), ℱ ⊆ 𝒜 k ∧ ℱ.Finite ∧ πE ⁻¹' {y} ⊆ ⋃₀ ℱ := fun k y ↦ by
      obtain ⟨t, ht⟩ := (hπE_fib y).elim_finite_subcover (fun U : 𝒜 k ↦ (U : Set E))
        (fun U ↦ (h𝒜 k).1 U.1 U.2) (fun x _ ↦ by
          obtain ⟨U, hU𝒜, hxU⟩ := mem_sUnion.mp ((h𝒜 k).2.symm ▸ mem_univ x)
          exact mem_iUnion.mpr ⟨⟨U, hU𝒜⟩, hxU⟩)
      refine ⟨Subtype.val '' (t : Set (𝒜 k)), ?_, t.finite_toSet.image Subtype.val,
        ht.trans fun x hx ↦ ?_⟩
      · rintro _ ⟨U, _, rfl⟩; exact U.2
      · obtain ⟨U, hUt, hxU⟩ := mem_iUnion₂.mp hx
        exact mem_sUnion.mpr ⟨U.1, ⟨U, hUt, rfl⟩, hxU⟩
    choose ℱ hℱ_sub hℱ_fin hℱ_cov using hfib
    let V : ℕ → Y → Set Y := fun k y ↦ (πE '' (⋃₀ ℱ k y)ᶜ)ᶜ
    have hVo : ∀ k y, IsOpen (V k y) := fun k y ↦ by
      have ho : IsOpen (⋃₀ ℱ k y) := isOpen_sUnion fun U hU ↦ (h𝒜 k).1 U (hℱ_sub k y hU)
      exact (hπE_closed _ ho.isClosed_compl).isOpen_compl
    have hyV : ∀ k y, y ∈ V k y := fun k y hmem ↦ by
      obtain ⟨x, hx_not, hxy⟩ := hmem
      exact hx_not (hℱ_cov k y hxy)
    have hV_pre : ∀ k y, πE ⁻¹' (V k y) ⊆ ⋃₀ ℱ k y := fun k y x hx ↦ by
      by_contra hx_not
      exact hx ⟨x, hx_not, rfl⟩
    let 𝒲 : ℕ → Set (Set Y) := fun k ↦ range (V k)
    have h𝒲 : ∀ k, (∀ W ∈ 𝒲 k, IsOpen W) ∧ ⋃₀ 𝒲 k = univ := fun k ↦ by
      refine ⟨?_, eq_univ_iff_forall.mpr fun y ↦ mem_sUnion.mpr ⟨V k y, ⟨y, rfl⟩, hyV k y⟩⟩
      rintro _ ⟨y, rfl⟩
      exact hVo k y
    obtain ⟨𝒢, h𝒢, h𝒢_cov⟩ := hY_ufin 𝒲 h𝒲
    choose yOf hyOf using fun (k : ℕ) (W : 𝒢 k) ↦ (h𝒢 k).1 W.2
    let ℬ : ℕ → Set (Set E) := fun k ↦ ⋃ W : 𝒢 k, ℱ k (yOf k W)
    refine ⟨ℬ, fun k ↦ ⟨iUnion_subset fun W ↦ hℱ_sub k (yOf k W), ?_⟩, fun F ↦ ?_⟩
    · have : Finite (𝒢 k) := (h𝒢 k).2.to_subtype
      exact finite_iUnion fun W ↦ hℱ_fin k (yOf k W)
    · obtain ⟨k, hk⟩ := h𝒢_cov (F.image πE)
      refine ⟨k, fun x hxF ↦ ?_⟩
      have hmem_im : πE x ∈ (F.image πE : Set Y) :=
        Finset.mem_coe.mpr (Finset.mem_image_of_mem πE hxF)
      obtain ⟨W, hW𝒢, hxW⟩ := mem_sUnion.mp (hk hmem_im)
      have hxV : πE x ∈ V k (yOf k ⟨W, hW𝒢⟩) := by
        rwa [hyOf k ⟨W, hW𝒢⟩]
      obtain ⟨U, hUℱ, hxU⟩ := mem_sUnion.mp (hV_pre k (yOf k ⟨W, hW𝒢⟩) hxV)
      exact mem_sUnion.mpr ⟨U, mem_iUnion.mpr ⟨⟨W, hW𝒢⟩, hUℱ⟩, hxU⟩
  refine ⟨E, inferInstance, hED_E, ?_, ?_, fun hHur ↦ hnotHur_Y
    (hHur.of_continuous_surjective hπE_cont hπE_surj)⟩
  · rw [Topology.hasUnionFinSelection_iff]
    intro 𝒜 h𝒜
    have h𝒜o : ∀ k, (∀ U ∈ 𝒜 k, IsOpen U) ∧ ⋃₀ 𝒜 k = univ := fun k ↦ by
      have hk := Topology.mem_omegaCoversIn_iff.mp (h𝒜 k)
      exact ⟨fun U hU ↦ (hk.1 hU).isOpen,
        (Topology.isProperCover_iff.mp (Topology.isOmegaCover_iff.mp hk.2).1).1⟩
    obtain ⟨ℬ, hℬ, hℬcov⟩ := hE_ufin 𝒜 h𝒜o
    refine ⟨ℬ, hℬ, ?_⟩
    by_cases huniv : ∃ n, ⋃₀ ℬ n = univ
    · exact Or.inr huniv
    · refine Or.inl (Topology.mem_omegaCoversIn_iff.mpr ⟨?_,
        Topology.isOmegaCover_iff.mpr ⟨Topology.isProperCover_iff.mpr ⟨?_, ?_⟩, ?_⟩⟩)
      · rintro _ ⟨n, rfl⟩
        exact isThetaOpen_sUnion fun U hU ↦
          (Topology.mem_omegaCoversIn_iff.mp (h𝒜 n)).1 ((hℬ n).1 hU)
      · refine eq_univ_iff_forall.mpr fun x ↦ ?_
        obtain ⟨n, hn⟩ := hℬcov {x}
        exact mem_sUnion.mpr ⟨⋃₀ ℬ n, ⟨n, rfl⟩, hn (by simp)⟩
      · rintro ⟨n, hn⟩
        exact huniv ⟨n, hn⟩
      · intro F
        obtain ⟨n, hn⟩ := hℬcov F
        exact ⟨⋃₀ ℬ n, ⟨n, rfl⟩, hn⟩
  · rw [hasUFinSelection_iff]
    intro 𝒜 h𝒜
    have h𝒜o : ∀ k, (∀ U ∈ 𝒜 k, IsOpen U) ∧ ⋃₀ 𝒜 k = univ := fun k ↦ by
      have hk := mem_omegaCoversOf_iff.mp (h𝒜 k)
      refine ⟨fun U hU ↦ (hk.1 U hU).isOpen, eq_univ_iff_forall.mpr fun p ↦ ?_⟩
      obtain ⟨U, hU, hpU⟩ := hk.2 {p}
      exact mem_sUnion.mpr ⟨U, hU, hpU (by simp)⟩
    obtain ⟨ℬ, hℬ, hℬcov⟩ := hE_ufin 𝒜 h𝒜o
    refine ⟨ℬ, hℬ, mem_omegaSeqCoversOf_iff.mpr ⟨fun k ↦ ?_, hℬcov⟩⟩
    exact isThetaOpen_sUnion fun U hU ↦
      (mem_omegaCoversOf_iff.mp (h𝒜 k)).1 U ((hℬ k).1 hU)

end Corollary2_14Counterexample

end Papers.arxiv_2307_00487
