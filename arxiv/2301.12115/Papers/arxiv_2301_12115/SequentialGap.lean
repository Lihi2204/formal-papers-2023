module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Hegland, Conrad J. Burden, and
   Zbigniew Stachurski, "Computing expected moments of the Rényi parking problem on the circle",
   arXiv:2301.12115 (2023-01-28), https://arxiv.org/abs/2301.12115. Original paper copyright (c)
   2023 Markus Hegland, Conrad J. Burden, and Zbigniew Stachurski, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Data.Finset.Sort
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Tactic.Linarith

/-!
# Sequential Available-Subset Gap Geometry and Uniform Sampling

Develops the deterministic gap-interval decomposition `gapIntervals a b S` of the available
parking locus `availableLocus a b S ⊆ [a, b - 1]`, the inverse-CDF sampler `sampleAtLength`, the
sequential step map `nextPoint a b S u`, its translation, splitting, and mirror-symmetry
identities, and the theorem `map_nextPoint_eq_uniform_availableLocus` proving that under
`Uniform(0, 1)`, each sequential step is uniformly distributed (normalized Lebesgue measure) over
the remaining available subset of `[a, b - 1]`.

## Main declarations

- `Papers.arxiv_2301_12115.unitClamp`: projection of `ℝ` onto `[0, 1]`.
- `Papers.arxiv_2301_12115.carInterval`, `Papers.arxiv_2301_12115.accessibleLocus_eq_union`,
  `Papers.arxiv_2301_12115.availableLocus`, `Papers.arxiv_2301_12115.IsValidCarSet`,
  `Papers.arxiv_2301_12115.card_le_floor_of_isValidCarSet`.
- `Papers.arxiv_2301_12115.gapIntervals`, `Papers.arxiv_2301_12115.totalLength`,
  `Papers.arxiv_2301_12115.sampleAtLength`, `Papers.arxiv_2301_12115.nextPoint`,
  `Papers.arxiv_2301_12115.map_nextPoint_eq_uniform_availableLocus`.
-/

public section

namespace Papers.arxiv_2301_12115

open Function MeasureTheory Set TauCeti.Probability
open scoped ENNReal

/-! ### 1. Unit Clamping and Car Intervals -/

/-- Projection of `ℝ` onto the closed unit interval `[0, 1]` given by `max 0 (min 1 u)`. -/
def unitClamp (u : ℝ) : ℝ := max 0 (min 1 u)
theorem unitClamp_def (u : ℝ) : unitClamp u = max 0 (min 1 u) := (rfl)
/-- Every real number is mapped into `[0, 1]` by `unitClamp`. -/
theorem unitClamp_mem_Icc (u : ℝ) : unitClamp u ∈ Set.Icc 0 1 :=
  ⟨le_max_left 0 (min 1 u), max_le zero_le_one (min_le_left 1 u)⟩
/-- `unitClamp` fixes every point in `[0, 1]`. -/
theorem unitClamp_of_mem_Icc {u : ℝ} (hu : u ∈ Set.Icc 0 1) : unitClamp u = u := by
  rw [unitClamp_def, min_eq_right hu.2, max_eq_right hu.1]
@[simp, grind =] theorem unitClamp_zero : unitClamp 0 = 0 :=
  unitClamp_of_mem_Icc ⟨le_rfl, zero_le_one⟩
@[simp, grind =] theorem unitClamp_one : unitClamp 1 = 1 :=
  unitClamp_of_mem_Icc ⟨zero_le_one, le_rfl⟩
/-- `unitClamp` intertwines reflection `u ↦ 1 - u` around `1 / 2`. -/
theorem unitClamp_one_sub (u : ℝ) : unitClamp (1 - u) = 1 - unitClamp u := by
  by_cases h0 : u ≤ 0
  · rw [unitClamp_def, unitClamp_def, min_eq_left (by linarith), min_eq_right (by linarith),
      max_eq_right zero_le_one, max_eq_left h0, sub_zero]
  · by_cases h1 : 1 ≤ u
    · rw [unitClamp_def, unitClamp_def, min_eq_right (by linarith), min_eq_left h1,
        max_eq_left (by linarith), max_eq_right zero_le_one, sub_self]
    · rw [unitClamp_of_mem_Icc ⟨by linarith, by linarith⟩,
        unitClamp_of_mem_Icc ⟨by linarith, by linarith⟩]
/-- Continuity of `unitClamp : ℝ → ℝ`. -/
@[fun_prop] theorem continuous_unitClamp : Continuous unitClamp := by unfold unitClamp; fun_prop
/-- Borel measurability of `unitClamp : ℝ → ℝ`. -/
@[fun_prop] theorem measurable_unitClamp : Measurable unitClamp := continuous_unitClamp.measurable
/-- `unitClamp` agrees almost everywhere with the identity under `uniformMeasure 0 1`. -/
theorem ae_unitClamp_eq_id : ∀ᵐ u ∂(uniformMeasure 0 1), unitClamp u = u :=
  ae_mem_Ioc_uniformMeasure.mono fun _ hu ↦ unitClamp_of_mem_Icc (Ioc_subset_Icc_self hu)

/-- Half-open unit interval `[y, y + 1)` occupied by a unit-length car parked at `y : ℝ`. -/
def carInterval (y : ℝ) : Set ℝ := Set.Ico y (y + 1)
theorem carInterval_def (y : ℝ) : carInterval y = Set.Ico y (y + 1) := (rfl)
@[simp, grind =] theorem mem_carInterval {y x : ℝ} :
    x ∈ carInterval y ↔ y ≤ x ∧ x < y + 1 := Iff.rfl

/-- Disjointness of unit car intervals `[z, z + 1)` and `[y, y + 1)` via `z ≤ y - 1 ∨ y + 1 ≤ z`. -/
theorem disjoint_carInterval_iff {z y : ℝ} :
    Disjoint (carInterval z) (carInterval y) ↔ z ≤ y - 1 ∨ y + 1 ≤ z := by
  rw [disjoint_left]; refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra! hnot
    exact h (a := max z y) ⟨le_max_left z y, max_lt (by linarith) (by linarith [hnot.1])⟩
      ⟨le_max_right z y, max_lt (by linarith [hnot.2]) (by linarith)⟩
  · rintro (h | h) x ⟨hxz₁, hxz₂⟩ ⟨hxy₁, hxy₂⟩ <;> linarith

/-- Two unit car intervals `[z, z + 1)` and `[y, y + 1)` are disjoint iff `1 ≤ |z - y|`. -/
theorem disjoint_carInterval_iff_one_le_abs_sub {z y : ℝ} :
    Disjoint (carInterval z) (carInterval y) ↔ 1 ≤ |z - y| := by
  rw [disjoint_carInterval_iff, le_abs]
  exact ⟨fun h ↦ h.elim (fun h ↦ Or.inr (by linarith)) (fun h ↦ Or.inl (by linarith)),
    fun h ↦ h.elim (fun h ↦ Or.inr (by linarith)) (fun h ↦ Or.inl (by linarith))⟩

/-- Accessible locus in `[a, b - 1]` after parking the first car at `y ∈ [a, b - 1]`. -/
theorem accessibleLocus_eq_union {a b y : ℝ} (hy : y ∈ Set.Icc a (b - 1)) :
    {z ∈ Set.Icc a (b - 1) | Disjoint (carInterval z) (carInterval y)} =
      Set.Icc a (y - 1) ∪ Set.Icc (y + 1) (b - 1) := by
  rcases hy with ⟨hay, hyb⟩; ext z; simp only [mem_Icc, mem_union, disjoint_carInterval_iff]
  exact ⟨fun ⟨⟨haz, hzb⟩, h⟩ ↦ h.elim (fun hzy ↦ Or.inl ⟨haz, hzy⟩) (fun hyz ↦ Or.inr ⟨hyz, hzb⟩),
    fun h ↦ h.elim (fun ⟨haz, hzy⟩ ↦ ⟨⟨haz, by linarith⟩, Or.inl hzy⟩)
      (fun ⟨hyz, hzb⟩ ↦ ⟨⟨by linarith, hzb⟩, Or.inr hyz⟩)⟩

/-- Remaining available locus of left endpoints in `[a, b - 1]` disjoint from all cars in `S`. -/
def availableLocus (a b : ℝ) (S : Finset ℝ) : Set ℝ :=
  {z ∈ Set.Icc a (b - 1) | ∀ x ∈ S, Disjoint (carInterval z) (carInterval x)}
theorem availableLocus_def (a b : ℝ) (S : Finset ℝ) :
    availableLocus a b S =
      {z ∈ Set.Icc a (b - 1) | ∀ x ∈ S, Disjoint (carInterval z) (carInterval x)} := (rfl)
@[simp, grind =] theorem mem_availableLocus {a b z : ℝ} {S : Finset ℝ} :
    z ∈ availableLocus a b S ↔
      z ∈ Set.Icc a (b - 1) ∧ ∀ x ∈ S, Disjoint (carInterval z) (carInterval x) := Iff.rfl

/-- Validity predicate for a finite set `S` of non-overlapping unit cars in `[a, b]`. -/
def IsValidCarSet (a b : ℝ) (S : Finset ℝ) : Prop :=
  (S : Set ℝ) ⊆ Set.Icc a (b - 1) ∧ (S : Set ℝ).PairwiseDisjoint carInterval

theorem isValidCarSet_def (a b : ℝ) (S : Finset ℝ) :
    IsValidCarSet a b S ↔
      (S : Set ℝ) ⊆ Set.Icc a (b - 1) ∧ (S : Set ℝ).PairwiseDisjoint carInterval := Iff.rfl

theorem isValidCarSet_empty (a b : ℝ) : IsValidCarSet a b ∅ := ⟨by simp, by simp⟩

theorem isValidCarSet_singleton {a b y : ℝ} (hy : y ∈ Set.Icc a (b - 1)) :
    IsValidCarSet a b {y} := ⟨by simpa using hy, by simp⟩

theorem isValidCarSet_insert {a b y : ℝ} {S : Finset ℝ} (hS : IsValidCarSet a b S)
    (hy : y ∈ availableLocus a b S) : IsValidCarSet a b (insert y S) := by
  refine ⟨?_, ?_⟩
  · rw [Finset.coe_insert]; exact Set.insert_subset hy.1 hS.1
  · rw [Finset.coe_insert]; exact hS.2.insert fun x hx _ ↦ hy.2 x hx

/-- Any valid car set `S` in `[a, b]` has cardinality at most `⌊b - a⌋₊`. -/
theorem card_le_floor_of_isValidCarSet {a b : ℝ} {S : Finset ℝ} (hS : IsValidCarSet a b S) :
    S.card ≤ Nat.floor (b - a) := by
  suffices h : ∀ (n : ℕ) (a b : ℝ) (S : Finset ℝ),
      S.card = n → IsValidCarSet a b S → S.card ≤ Nat.floor (b - a) from h S.card a b S rfl hS
  intro n
  induction n with
  | zero => intro a b S hcard _; simp [hcard]
  | succ n ih =>
    intro a b S hcard hS'
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let m := S.min' hne
    have hm_mem : m ∈ S := Finset.min'_mem S hne
    have hm_Icc : m ∈ Set.Icc a (b - 1) := hS'.1 hm_mem
    have hvalid_erase : IsValidCarSet (m + 1) b (S.erase m) := by
      refine ⟨fun x hx ↦ ?_, hS'.2.subset (by simp)⟩
      rcases Finset.mem_erase.mp hx with ⟨hxne, hxS⟩
      have hmx : m ≤ x := Finset.min'_le S x hxS
      have hdisj := disjoint_carInterval_iff.mp (hS'.2 hm_mem hxS hxne.symm)
      exact ⟨by rcases hdisj with h1 | h2 <;> linarith, (hS'.1 hxS).2⟩
    have hcard_erase : (S.erase m).card = n := by
      have := Finset.card_erase_add_one hm_mem; omega
    have ih_res := ih (m + 1) b (S.erase m) hcard_erase hvalid_erase
    have hfloor : 1 + Nat.floor (b - (m + 1)) ≤ Nat.floor (b - a) := Nat.le_floor <| by
      push_cast
      linarith [Nat.floor_le (by linarith [hm_Icc.2] : 0 ≤ b - (m + 1)), hm_Icc.1]
    rw [← Finset.card_erase_add_one hm_mem]; omega

/-! ### 2. Gap-Interval Decomposition `gapIntervals` -/

/-- Auxiliary list of candidate gap intervals `[prev + 1, x - 1]` and `[prev + 1, b - 1]`. -/
def gapAux (b prev : ℝ) : List ℝ → List (ℝ × ℝ)
  | [] => [(prev + 1, b - 1)]
  | x :: xs => (prev + 1, x - 1) :: gapAux b x xs

@[simp] theorem gapAux_nil (b prev : ℝ) : gapAux b prev [] = [(prev + 1, b - 1)] := by rfl
@[simp] theorem gapAux_cons (b prev x : ℝ) (xs : List ℝ) :
    gapAux b prev (x :: xs) = (prev + 1, x - 1) :: gapAux b x xs := by rfl

theorem gapAux_append_cons (b prev y : ℝ) (l₁ l₂ : List ℝ) :
    gapAux b prev (l₁ ++ y :: l₂) = gapAux y prev l₁ ++ gapAux b y l₂ := by
  induction l₁ generalizing prev with
  | nil => rfl
  | cons w ws ih => simp only [List.cons_append, gapAux, ih]

theorem gapAux_map_add (b prev t : ℝ) (l : List ℝ) :
    gapAux (b + t) (t + prev) (l.map (fun y ↦ t + y)) =
      (gapAux b prev l).map (fun p ↦ (t + p.1, t + p.2)) := by
  induction l generalizing prev with
  | nil =>
    simp only [List.map_nil, gapAux, List.map_singleton]
    apply congrArg (· :: [])
    apply Prod.ext <;> ring
  | cons x xs ih =>
    simp only [List.map_cons, gapAux, ih]
    congr 1; apply Prod.ext <;> ring

/-- Pairwise interval reflection `p ↦ (c - p.2, c - p.1)` across `c / 2`. -/
def reflectPair (c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (c - p.2, c - p.1)
theorem reflectPair_def (c : ℝ) (p : ℝ × ℝ) : reflectPair c p = (c - p.2, c - p.1) := by rfl

theorem gapAux_reverse_map (c : ℝ) :
    ∀ (l : List ℝ) (b prev : ℝ),
      gapAux b prev (l.reverse.map (fun y ↦ c - y)) =
        (gapAux (c - prev) (c - b) l).reverse.map (reflectPair c)
  | [], b, prev => by
    simp only [List.reverse_nil, List.map_nil, gapAux, List.reverse_singleton,
      List.map_singleton, reflectPair]
    apply congrArg (· :: [])
    apply Prod.ext <;> ring
  | x :: xs, b, prev => by
    have ih := gapAux_reverse_map c xs (c - x) prev
    simp only [List.reverse_cons, List.map_append, List.map_singleton,
      gapAux_append_cons (l₂ := []), gapAux, ih, reflectPair, sub_sub_cancel]
    congr 2; apply Prod.ext <;> ring

/-- Nonempty closed intervals `[l, r]` partitioning `availableLocus a b S`. -/
noncomputable def gapIntervals (a b : ℝ) (S : Finset ℝ) : List (ℝ × ℝ) :=
  if 1 ≤ b - a then (gapAux b (a - 1) (S.sort (· ≤ ·))).filter (fun p ↦ decide (p.1 ≤ p.2))
  else []

theorem gapIntervals_def (a b : ℝ) (S : Finset ℝ) :
    gapIntervals a b S =
      if 1 ≤ b - a then (gapAux b (a - 1) (S.sort (· ≤ ·))).filter (fun p ↦ decide (p.1 ≤ p.2))
      else [] := by rfl

private lemma sort_map_add_const (S : Finset ℝ) (t : ℝ) :
    (S.map ⟨fun y ↦ t + y, add_right_injective t⟩).sort (· ≤ ·) =
      (S.sort (· ≤ ·)).map (fun y ↦ t + y) := by
  refine List.Perm.eq_of_pairwise' (Finset.pairwise_sort _ _) ?_ ?_
  · exact List.pairwise_map.mpr ((S.pairwise_sort (· ≤ ·)).imp fun h ↦ by linarith)
  · refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
      ((S.sort_nodup _).map (add_right_injective t))).mpr fun z ↦ ?_
    simp [Finset.mem_sort, Finset.mem_map]

private lemma sort_map_reflect (S : Finset ℝ) (c : ℝ) :
    (S.map ⟨fun y ↦ c - y, fun _ _ h ↦ by linarith⟩).sort (· ≤ ·) =
      (S.sort (· ≤ ·)).reverse.map (fun y ↦ c - y) := by
  refine List.Perm.eq_of_pairwise' (Finset.pairwise_sort _ _) ?_ ?_
  · exact List.pairwise_map.mpr
      (List.pairwise_reverse.mpr ((S.pairwise_sort (· ≤ ·)).imp fun h ↦ by linarith))
  · refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
      ((List.nodup_reverse.mpr (S.sort_nodup _)).map fun _ _ h ↦ by linarith)).mpr fun z ↦ ?_
    simp [Finset.mem_sort, Finset.mem_map]
    rfl

theorem gapIntervals_of_lt {a b : ℝ} (h : b - a < 1) (S : Finset ℝ) :
    gapIntervals a b S = [] := by
  rw [gapIntervals, ite_eq_right (not_le.mpr h)]

theorem gapIntervals_empty_of_le {a b : ℝ} (h : 1 ≤ b - a) :
    gapIntervals a b ∅ = [(a, b - 1)] := by
  rw [gapIntervals, ite_eq_left h, Finset.sort_empty, gapAux]
  simp only [sub_add_cancel, List.filter_cons, decide_eq_true_eq, List.filter_nil]
  rw [ite_eq_left (by linarith)]

theorem mem_gapIntervals_le {a b : ℝ} {S : Finset ℝ} {p : ℝ × ℝ}
    (hp : p ∈ gapIntervals a b S) : p.1 ≤ p.2 := by
  rw [gapIntervals] at hp
  split_ifs at hp with h
  · exact of_decide_eq_true (List.mem_filter.mp hp).2
  · simp at hp

private lemma gapAux_fst_ge {b : ℝ} :
    ∀ (l : List ℝ) (prev : ℝ), l.Pairwise (fun u v ↦ u + 1 ≤ v) →
      (∀ w ∈ l, prev ≤ w) → ∀ q ∈ gapAux b prev l, prev + 1 ≤ q.1
  | [], prev, _, _, q, hq => by
    simp only [gapAux, List.mem_singleton] at hq
    rw [hq]
  | y :: ys, prev, hsep, hprev, q, hq => by
    simp only [gapAux, List.mem_cons] at hq
    rcases hq with rfl | hq'
    · exact le_rfl
    · have hsep_ys := (List.pairwise_cons.mp hsep).2
      have hprev_y : prev ≤ y := hprev y List.mem_cons_self
      have hy_ys : ∀ w ∈ ys, y ≤ w := fun w hw ↦
        by linarith [(List.pairwise_cons.mp hsep).1 w hw]
      exact le_trans (by linarith) (gapAux_fst_ge ys y hsep_ys hy_ys q hq')

private lemma gapAux_pairwise_add_two_le {b prev : ℝ} {l : List ℝ}
    (hl_sep : l.Pairwise (fun x y ↦ x + 1 ≤ y)) :
    (gapAux b prev l).Pairwise (fun p q ↦ p.2 + 2 ≤ q.1) := by
  induction l generalizing prev with
  | nil => simp [gapAux]
  | cons x xs ih =>
    rw [gapAux, List.pairwise_cons]
    refine ⟨fun q hq ↦ ?_, ih (List.pairwise_cons.mp hl_sep).2⟩
    have hxs_sep := (List.pairwise_cons.mp hl_sep).2
    have hx_xs : ∀ w ∈ xs, x ≤ w := fun w hw ↦
      by linarith [(List.pairwise_cons.mp hl_sep).1 w hw]
    linarith [gapAux_fst_ge xs x hxs_sep hx_xs q hq]

private lemma sort_pairwise_sep {a b : ℝ} {S : Finset ℝ} (hS : IsValidCarSet a b S) :
    (S.sort (· ≤ ·)).Pairwise (fun x y ↦ x + 1 ≤ y) := by
  suffices h : ∀ l : List ℝ, (∀ x ∈ l, x ∈ S) → l.Pairwise (· ≤ ·) → l.Nodup →
      l.Pairwise (fun x y ↦ x + 1 ≤ y) from
    h (S.sort (· ≤ ·)) (fun _ hx ↦ (Finset.mem_sort _).mp hx)
      (S.pairwise_sort (· ≤ ·)) (S.sort_nodup (· ≤ ·))
  intro l hmem hsort hnodup
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.pairwise_cons] at hsort ⊢
    rw [List.nodup_cons] at hnodup
    refine ⟨fun y hy ↦ ?_, ih (fun z hz ↦ hmem z (List.mem_cons_of_mem x hz)) hsort.2 hnodup.2⟩
    have hxy_le : x ≤ y := hsort.1 y hy
    have hne : x ≠ y := fun heq ↦ hnodup.1 (heq ▸ hy)
    have hdisj := hS.2 (hmem x List.mem_cons_self) (hmem y (List.mem_cons_of_mem x hy)) hne
    rcases disjoint_carInterval_iff.mp hdisj with h1 | h2 <;> linarith

theorem gapIntervals_pairwise_add_two_le {a b : ℝ} {S : Finset ℝ} (hS : IsValidCarSet a b S) :
    (gapIntervals a b S).Pairwise (fun p q ↦ p.2 + 2 ≤ q.1) := by
  rw [gapIntervals]
  split_ifs with h
  · exact (gapAux_pairwise_add_two_le (sort_pairwise_sep hS)).filter _
  · simp

theorem gapIntervals_pairwise_lt {a b : ℝ} {S : Finset ℝ} (hS : IsValidCarSet a b S) :
    (gapIntervals a b S).Pairwise (fun p q ↦ p.2 < q.1) :=
  (gapIntervals_pairwise_add_two_le hS).imp fun h ↦ by linarith

private lemma mem_gapAux_iff {b prev z : ℝ} {l : List ℝ}
    (hl_bound : ∀ x ∈ l, prev + 1 ≤ x ∧ x ≤ b - 1)
    (hl_sep : l.Pairwise (fun x y ↦ x + 1 ≤ y)) :
    (∃ p ∈ gapAux b prev l, z ∈ Set.Icc p.1 p.2) ↔
      z ∈ Set.Icc (prev + 1) (b - 1) ∧ ∀ x ∈ l, Disjoint (carInterval z) (carInterval x) := by
  induction l generalizing prev with
  | nil =>
    simp only [gapAux, List.mem_singleton, exists_eq_left, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true]
  | cons x xs ih =>
    have hxs_bound : ∀ w ∈ xs, x + 1 ≤ w ∧ w ≤ b - 1 := fun w hw ↦
      ⟨(List.pairwise_cons.mp hl_sep).1 w hw, (hl_bound w (List.mem_cons_of_mem x hw)).2⟩
    have hxs_sep : xs.Pairwise (fun u v ↦ u + 1 ≤ v) := (List.pairwise_cons.mp hl_sep).2
    have hx_bound := hl_bound x List.mem_cons_self
    have ih' := ih hxs_bound hxs_sep
    simp only [gapAux, List.mem_cons, exists_eq_or_imp, forall_eq_or_imp]
    rw [ih']
    simp only [disjoint_carInterval_iff]
    constructor
    · rintro (⟨hz₁, hz₂⟩ | ⟨⟨hz₁, hz₂⟩, hxs⟩)
      · refine ⟨⟨hz₁, by linarith [hx_bound.2]⟩, Or.inl hz₂, fun w hw ↦ ?_⟩
        exact Or.inl (by linarith [(List.pairwise_cons.mp hl_sep).1 w hw])
      · refine ⟨⟨by linarith [hx_bound.1], hz₂⟩, Or.inr hz₁, hxs⟩
    · rintro ⟨⟨hz₁, hz₂⟩, (hzx | hxz), hxs⟩
      · exact Or.inl ⟨hz₁, hzx⟩
      · exact Or.inr ⟨⟨hxz, hz₂⟩, hxs⟩

theorem mem_availableLocus_iff_exists_mem_gapIntervals {a b z : ℝ} {S : Finset ℝ}
    (hS : IsValidCarSet a b S) :
    z ∈ availableLocus a b S ↔ ∃ p ∈ gapIntervals a b S, z ∈ Set.Icc p.1 p.2 := by
  rw [gapIntervals, mem_availableLocus]
  by_cases hab : 1 ≤ b - a
  · rw [ite_eq_left hab]
    have hmem : ∀ x, x ∈ S.sort (· ≤ ·) ↔ x ∈ S := fun x ↦ Finset.mem_sort _
    have hbound : ∀ x ∈ S.sort (· ≤ ·), (a - 1) + 1 ≤ x ∧ x ≤ b - 1 := fun x hx ↦ by
      have := hS.1 ((hmem x).mp hx); exact ⟨by linarith [this.1], this.2⟩
    have hres := mem_gapAux_iff (z := z) hbound (sort_pairwise_sep hS)
    simp only [sub_add_cancel] at hres
    have hall : (∀ x ∈ S, Disjoint (carInterval z) (carInterval x)) ↔
        ∀ x ∈ S.sort (· ≤ ·), Disjoint (carInterval z) (carInterval x) :=
      ⟨fun h x hx ↦ h x ((hmem x).mp hx), fun h x hx ↦ h x ((hmem x).mpr hx)⟩
    rw [hall, ← hres]
    constructor
    · rintro ⟨p, hp, hz⟩
      exact ⟨p, List.mem_filter.mpr ⟨hp, decide_eq_true (hz.1.trans hz.2)⟩, hz⟩
    · rintro ⟨p, hp, hz⟩
      exact ⟨p, (List.mem_filter.mp hp).1, hz⟩
  · rw [ite_eq_right hab]
    simp only [List.not_mem_nil, false_and, exists_false, iff_false, not_and]
    intro hz; exfalso; linarith [hz.1, hz.2]

theorem gapIntervals_eq_nil_iff {a b : ℝ} {S : Finset ℝ} (hS : IsValidCarSet a b S) :
    gapIntervals a b S = [] ↔ availableLocus a b S = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  simp_rw [mem_availableLocus_iff_exists_mem_gapIntervals hS]
  constructor
  · intro h z ⟨p, hp, _⟩; simp [h] at hp
  · intro h
    cases hgap : gapIntervals a b S with
    | nil => rfl
    | cons p rest =>
      exfalso
      have hle := mem_gapIntervals_le (hgap ▸ List.mem_cons_self)
      exact h p.1 ⟨p, hgap ▸ List.mem_cons_self, ⟨le_rfl, hle⟩⟩

theorem gapIntervals_add_const (a b t : ℝ) (S : Finset ℝ) :
    gapIntervals (a + t) (b + t) (S.map ⟨fun y ↦ t + y, add_right_injective t⟩) =
      (gapIntervals a b S).map (fun p ↦ (t + p.1, t + p.2)) := by
  simp only [gapIntervals]
  have hlen : (b + t) - (a + t) = b - a := by ring
  rw [hlen]
  split_ifs with h
  · rw [sort_map_add_const, show a + t - 1 = t + (a - 1) by ring, gapAux_map_add, List.filter_map]
    congr 1; apply List.filter_congr; intro p _; simp
  · simp

theorem gapIntervals_mirror (a b : ℝ) (S : Finset ℝ) :
    gapIntervals a b (S.map ⟨fun y ↦ a + b - 1 - y, fun _ _ h ↦ by linarith⟩) =
      (gapIntervals a b S).reverse.map (reflectPair (a + b - 1)) := by
  simp only [gapIntervals]
  split_ifs with h
  · rw [sort_map_reflect, gapAux_reverse_map,
      show (a + b - 1) - (a - 1) = b by ring,
      show (a + b - 1) - b = a - 1 by ring, List.filter_map, List.filter_reverse]
    congr 2
    refine List.filter_congr fun p _ ↦ ?_
    by_cases hp : p.1 ≤ p.2
    · simp [reflectPair, hp, show a + b - 1 - p.2 ≤ a + b - 1 - p.1 by linarith]
    · simp [reflectPair, hp, show ¬ (a + b - 1 - p.2 ≤ a + b - 1 - p.1) by linarith]
  · simp

theorem gapIntervals_split {a b y : ℝ} (hy : y ∈ Set.Icc a (b - 1))
    {S_L S_R : Finset ℝ} (hSL : IsValidCarSet a y S_L) (hSR : IsValidCarSet (y + 1) b S_R) :
    gapIntervals a b (insert y (S_L ∪ S_R)) =
      gapIntervals a y S_L ++ gapIntervals (y + 1) b S_R := by
  have hab : 1 ≤ b - a := by linarith [hy.1, hy.2]
  have hsort : (insert y (S_L ∪ S_R)).sort (· ≤ ·) =
      S_L.sort (· ≤ ·) ++ y :: S_R.sort (· ≤ ·) := by
    have hdisjLR : List.Disjoint (S_L.sort (· ≤ ·)) (y :: S_R.sort (· ≤ ·)) := by
      rw [List.disjoint_left]
      intro x hxL hxR
      have hx1 := hSL.1 ((Finset.mem_sort _).mp hxL)
      rcases List.mem_cons.mp hxR with rfl | hxR'
      · linarith [hx1.2]
      · have hx2 := hSR.1 ((Finset.mem_sort _).mp hxR'); linarith [hx1.2, hx2.1]
    have hyR : y ∉ S_R.sort (· ≤ ·) := fun h ↦ by
      have := hSR.1 ((Finset.mem_sort _).mp h); linarith [this.1]
    have hnodupRhs : (S_L.sort (· ≤ ·) ++ y :: S_R.sort (· ≤ ·)).Nodup :=
      List.nodup_append.mpr ⟨S_L.sort_nodup _, List.nodup_cons.mpr ⟨hyR, S_R.sort_nodup _⟩,
        fun _ h1 _ h2 heq ↦ hdisjLR h1 (heq ▸ h2)⟩
    refine List.Perm.eq_of_pairwise' (Finset.pairwise_sort _ _) ?_ ?_
    · rw [List.pairwise_append]
      refine ⟨S_L.pairwise_sort _, List.pairwise_cons.mpr ⟨fun z hz ↦ ?_, S_R.pairwise_sort _⟩,
        fun x hx z hz ↦ ?_⟩
      · have hz' := hSR.1 ((Finset.mem_sort _).mp hz); linarith [hz'.1]
      · have hx' := hSL.1 ((Finset.mem_sort _).mp hx)
        rcases List.mem_cons.mp hz with rfl | hzR
        · linarith [hx'.2]
        · have hz' := hSR.1 ((Finset.mem_sort _).mp hzR); linarith [hx'.2, hz'.1]
    · rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hnodupRhs]
      intro z
      simp only [Finset.mem_sort, Finset.mem_insert, Finset.mem_union, List.mem_append,
        List.mem_cons]
      tauto
  simp only [gapIntervals, ite_eq_left hab, hsort, gapAux_append_cons, List.filter_append]
  congr 1
  · split_ifs with hL
    · rfl
    · have hSL_empty : S_L = ∅ := by
        by_contra hne
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have := hSL.1 hx; linarith [this.1, this.2]
      rw [hSL_empty, Finset.sort_empty, gapAux]
      simp; linarith
  · split_ifs with hR
    · rw [show (y + 1) - 1 = y by ring]
    · have hSR_empty : S_R = ∅ := by
        by_contra hne
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have := hSR.1 hx; linarith [this.1, this.2]
      rw [hSR_empty, Finset.sort_empty, gapAux]
      simp; linarith

/-! ### 3. Total Length, Inverse-CDF Quantile Sampler, and Uniformity on `availableLocus` -/

/-- Total Lebesgue length of a list of closed intervals `[(l₁, r₁), ...]`. -/
def totalLength : List (ℝ × ℝ) → ℝ
  | [] => 0
  | (l, r) :: rest => max 0 (r - l) + totalLength rest

@[simp] theorem totalLength_nil : totalLength [] = 0 := by rfl
@[simp] theorem totalLength_cons (p : ℝ × ℝ) (rest : List (ℝ × ℝ)) :
    totalLength (p :: rest) = max 0 (p.2 - p.1) + totalLength rest := by rfl

theorem totalLength_nonneg : ∀ I : List (ℝ × ℝ), 0 ≤ totalLength I
  | [] => le_rfl
  | (l, r) :: rest => add_nonneg (le_max_left 0 (r - l)) (totalLength_nonneg rest)

theorem totalLength_append (I₁ I₂ : List (ℝ × ℝ)) :
    totalLength (I₁ ++ I₂) = totalLength I₁ + totalLength I₂ := by
  induction I₁ with
  | nil => simp [totalLength]
  | cons p rest ih => simp only [List.cons_append, totalLength, ih, add_assoc]

theorem totalLength_map_add (t : ℝ) (I : List (ℝ × ℝ)) :
    totalLength (I.map (fun p ↦ (t + p.1, t + p.2))) = totalLength I := by
  induction I with
  | nil => rfl
  | cons p rest ih => simp only [List.map_cons, totalLength, ih]; congr 1; ring_nf

theorem totalLength_reverse_reflect (c : ℝ) (I : List (ℝ × ℝ)) :
    totalLength (I.reverse.map (reflectPair c)) = totalLength I := by
  induction I with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.reverse_cons, List.map_append, List.map_singleton, totalLength_append,
      totalLength, reflectPair, add_zero, ih]
    rw [add_comm]; congr 1; ring_nf

private lemma totalLength_filter_le (I : List (ℝ × ℝ)) :
    totalLength (I.filter (fun p ↦ decide (p.1 ≤ p.2))) = totalLength I := by
  induction I with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.filter_cons, decide_eq_true_eq]
    split_ifs with h
    · simp only [totalLength, ih]
    · simp only [totalLength, ih, max_eq_left (by linarith : p.2 - p.1 ≤ 0), zero_add]

/-- Inverse-CDF / quantile sampler at cumulative length `t ∈ [0, totalLength I]` on `I`. -/
noncomputable def sampleAtLength : List (ℝ × ℝ) → ℝ → ℝ
  | [], _ => 0
  | [(l, r)], t => l + min (max 0 (r - l)) (max 0 t)
  | (l, r) :: rest, t =>
    let len := max 0 (r - l)
    if t ≤ len ∧ 0 < len then l + max 0 t
    else sampleAtLength rest (t - len)

@[simp] theorem sampleAtLength_nil (t : ℝ) : sampleAtLength [] t = 0 := by rfl
@[simp] theorem sampleAtLength_singleton (q : ℝ × ℝ) (t : ℝ) :
    sampleAtLength [q] t = q.1 + min (max 0 (q.2 - q.1)) (max 0 t) := by rfl
theorem sampleAtLength_cons_cons (q p : ℝ × ℝ) (rest : List (ℝ × ℝ)) (t : ℝ) :
    sampleAtLength (q :: p :: rest) t =
      let len := max 0 (q.2 - q.1)
      if t ≤ len ∧ 0 < len then q.1 + max 0 t
      else sampleAtLength (p :: rest) (t - len) := by rfl

private lemma totalLength_tail_bounds {l r t L_rest : ℝ}
    (h : ¬ (t ≤ max 0 (r - l) ∧ 0 < max 0 (r - l)))
    (hpos : 0 < max 0 (r - l) + L_rest) (ht0 : 0 ≤ t) (htL : t ≤ max 0 (r - l) + L_rest) :
    0 < L_rest ∧ 0 ≤ t - max 0 (r - l) ∧ t - max 0 (r - l) ≤ L_rest := by
  have hlen_or : max 0 (r - l) = 0 ∨ max 0 (r - l) < t := by
    by_cases hp : 0 < max 0 (r - l)
    · exact Or.inr (lt_of_not_ge fun hc ↦ h ⟨hc, hp⟩)
    · exact Or.inl (le_antisymm (not_lt.mp hp) (le_max_left 0 _))
  rcases hlen_or with h0 | hlt <;> exact ⟨by linarith, by linarith, by linarith⟩

theorem sampleAtLength_mem_Icc :
    ∀ (I : List (ℝ × ℝ)) {t : ℝ},
      (∀ p ∈ I, p.1 ≤ p.2) → 0 < totalLength I → 0 ≤ t → t ≤ totalLength I →
      ∃ p ∈ I, sampleAtLength I t ∈ Set.Icc p.1 p.2
  | [], _, _, hpos, _, _ => by simp [totalLength] at hpos
  | [(l, r)], t, hle, hpos, ht0, htL => by
    simp only [totalLength, add_zero] at hpos htL
    refine ⟨(l, r), List.mem_cons_self, ?_⟩
    simp only [sampleAtLength]
    have hlr : max 0 (r - l) = r - l :=
      max_eq_right (sub_nonneg.mpr (hle (l, r) List.mem_cons_self))
    rw [max_eq_right ht0, min_eq_right htL]
    exact ⟨by linarith, by linarith [hlr]⟩
  | (l, r) :: p :: rest, t, hle, hpos, ht0, htL => by
    simp only [sampleAtLength]
    split_ifs with h
    · refine ⟨(l, r), List.mem_cons_self, ?_⟩
      rw [max_eq_right ht0]
      have hlen : max 0 (r - l) = r - l :=
        max_eq_right (sub_nonneg.mpr (hle (l, r) List.mem_cons_self))
      exact ⟨by linarith, by linarith [h.1]⟩
    · simp only [totalLength] at hpos htL
      obtain ⟨hpos', ht0', htL'⟩ := totalLength_tail_bounds h hpos ht0 htL
      obtain ⟨q, hq, hmem⟩ := sampleAtLength_mem_Icc (p :: rest)
        (fun q hq' ↦ hle q (List.mem_cons_of_mem _ hq')) hpos' ht0' htL'
      exact ⟨q, List.mem_cons_of_mem _ hq, hmem⟩

theorem sampleAtLength_map_add (t₀ : ℝ) :
    ∀ (I : List (ℝ × ℝ)) {t : ℝ}, 0 < totalLength I → 0 ≤ t → t ≤ totalLength I →
      sampleAtLength (I.map (fun p ↦ (t₀ + p.1, t₀ + p.2))) t = t₀ + sampleAtLength I t
  | [], _, hpos, _, _ => by simp [totalLength] at hpos
  | [(l, r)], t, _, _, _ => by
    simp only [List.map_cons, List.map_nil, sampleAtLength]
    rw [show t₀ + r - (t₀ + l) = r - l by ring]; ring
  | (l, r) :: p :: rest, t, hpos, ht0, htL => by
    have ih := sampleAtLength_map_add t₀ (p :: rest) (t := t - max 0 (r - l))
    simp only [List.map_cons, sampleAtLength]
    rw [show t₀ + r - (t₀ + l) = r - l by ring]
    split_ifs with h
    · ring
    · simp only [totalLength] at hpos htL
      obtain ⟨hpos', ht0', htL'⟩ := totalLength_tail_bounds h hpos ht0 htL
      exact ih hpos' ht0' htL'

theorem sampleAtLength_append_left :
    ∀ (I₁ I₂ : List (ℝ × ℝ)) {t : ℝ},
      0 < totalLength I₁ → 0 ≤ t → t ≤ totalLength I₁ →
      sampleAtLength (I₁ ++ I₂) t = sampleAtLength I₁ t
  | [], _, _, hpos, _, _ => by simp [totalLength] at hpos
  | [(l, r)], I₂, t, hpos, ht0, htL => by
    simp only [totalLength, add_zero] at hpos htL
    cases I₂ with
    | nil => simp
    | cons q qs =>
      simp only [List.singleton_append, sampleAtLength]
      rw [ite_eq_left ⟨htL, hpos⟩, max_eq_right ht0, min_eq_right htL]
  | (l, r) :: p :: rest, I₂, t, hpos, ht0, htL => by
    simp only [List.cons_append, sampleAtLength]
    split_ifs with h
    · rfl
    · simp only [totalLength] at hpos htL
      obtain ⟨hpos', ht0', htL'⟩ := totalLength_tail_bounds h hpos ht0 htL
      exact sampleAtLength_append_left (p :: rest) I₂ hpos' ht0' htL'

theorem sampleAtLength_append_right :
    ∀ (I₁ I₂ : List (ℝ × ℝ)) {t : ℝ},
      0 < totalLength I₂ →
      (totalLength I₁ < t ∨ (totalLength I₁ = 0 ∧ 0 ≤ t)) →
      t ≤ totalLength I₁ + totalLength I₂ →
      sampleAtLength (I₁ ++ I₂) t = sampleAtLength I₂ (t - totalLength I₁)
  | [], I₂, t, _, _, _ => by simp [totalLength]
  | (l, r) :: rest, I₂, t, hpos₂, ht1, ht12 => by
    cases hrest : rest ++ I₂ with
    | nil =>
      have : I₂ = [] := (List.append_eq_nil_iff.mp hrest).2
      subst this; simp [totalLength] at hpos₂
    | cons q qs =>
      have hnot : ¬ (t ≤ max 0 (r - l) ∧ 0 < max 0 (r - l)) := by
        rintro ⟨hle, hpos⟩
        rcases ht1 with hgt | ⟨h0, _⟩
        · have : max 0 (r - l) ≤ totalLength ((l, r) :: rest) := by
            simp only [totalLength]; linarith [totalLength_nonneg rest]
          linarith
        · simp only [totalLength] at h0; linarith [totalLength_nonneg rest]
      simp only [List.cons_append, hrest, sampleAtLength, ite_eq_right hnot]
      rw [← hrest]
      have ht1' : totalLength rest < t - max 0 (r - l) ∨
          (totalLength rest = 0 ∧ 0 ≤ t - max 0 (r - l)) := by
        rcases ht1 with hgt | ⟨h0, ht0⟩
        · left; simp only [totalLength] at hgt; linarith
        · right
          simp only [totalLength] at h0
          have hm0 : max 0 (r - l) = 0 :=
            le_antisymm (by linarith [totalLength_nonneg rest]) (le_max_left 0 _)
          have hr0 : totalLength rest = 0 :=
            le_antisymm (by linarith [le_max_left 0 (r - l)]) (totalLength_nonneg rest)
          exact ⟨hr0, by linarith⟩
      have ht12' : t - max 0 (r - l) ≤ totalLength rest + totalLength I₂ := by
        simp only [totalLength] at ht12; linarith
      rw [sampleAtLength_append_right rest I₂ hpos₂ ht1' ht12']
      simp only [totalLength]; ring_nf

/-- Finite set of cumulative boundary points of `I` (where tie-breaking happens). -/
noncomputable def splitPoints : List (ℝ × ℝ) → ℝ → Finset ℝ
  | [], acc => {acc}
  | (l, r) :: rest, acc => insert acc (splitPoints rest (acc + max 0 (r - l)))

@[simp] theorem splitPoints_nil (acc : ℝ) : splitPoints [] acc = {acc} := by rfl
@[simp] theorem splitPoints_cons (p : ℝ × ℝ) (rest : List (ℝ × ℝ)) (acc : ℝ) :
    splitPoints (p :: rest) acc =
      insert acc (splitPoints rest (acc + max 0 (p.2 - p.1))) := by rfl

private lemma splitPoints_shift (I : List (ℝ × ℝ)) (acc d : ℝ) :
    splitPoints I (acc + d) = (splitPoints I acc).map ⟨fun x ↦ x + d, add_left_injective d⟩ := by
  induction I generalizing acc with
  | nil => simp [splitPoints]
  | cons p rest ih =>
    simp only [splitPoints, Finset.map_insert]
    congr 1
    rw [show acc + d + max 0 (p.2 - p.1) = (acc + max 0 (p.2 - p.1)) + d by ring]
    exact ih (acc + max 0 (p.2 - p.1))

private lemma notMem_splitPoints_sub {p : ℝ × ℝ} {rest : List (ℝ × ℝ)} {t : ℝ}
    (ht : t ∉ splitPoints (p :: rest) 0) :
    t - max 0 (p.2 - p.1) ∉ splitPoints rest 0 := by
  simp only [splitPoints, zero_add, Finset.mem_insert, not_or] at ht
  intro hmem
  let f : ℝ ↪ ℝ := ⟨fun x ↦ x + max 0 (p.2 - p.1), add_left_injective _⟩
  have h1 : f (t - max 0 (p.2 - p.1)) ∈ (splitPoints rest 0).map f :=
    Finset.mem_map.mpr ⟨_, hmem, rfl⟩
  have h2 : f (t - max 0 (p.2 - p.1)) = t := by dsimp [f]; ring
  rw [← splitPoints_shift, zero_add, h2] at h1
  exact ht.2 h1

theorem sampleAtLength_reverse_reflect (c : ℝ) :
    ∀ (I : List (ℝ × ℝ)) {t : ℝ},
      (∀ p ∈ I, p.1 ≤ p.2) → 0 < t → t < totalLength I → t ∉ splitPoints I 0 →
      sampleAtLength (I.reverse.map (reflectPair c)) (totalLength I - t) = c - sampleAtLength I t
  | [], _, _, ht0, htL, _ => by simp [totalLength] at htL; linarith
  | [(l, r)], t, hle, ht0, htL, _ => by
    simp only [totalLength, add_zero] at htL
    have hlen : max 0 (r - l) = r - l := max_eq_right (by linarith [hle (l, r) List.mem_cons_self])
    simp only [List.reverse_singleton, List.map_singleton, reflectPair, sampleAtLength,
      totalLength, add_zero]
    rw [show (c - l) - (c - r) = r - l by ring, hlen,
      max_eq_right ht0.le, max_eq_right (by linarith : 0 ≤ (r - l) - t),
      min_eq_right (by linarith : t ≤ r - l), min_eq_right (by linarith : (r - l) - t ≤ r - l)]
    ring
  | (l, r) :: p :: rest, t, hle, ht0, htL, hsplit => by
    have hlen_le : ∀ q ∈ (p :: rest), q.1 ≤ q.2 := fun q hq ↦ hle q (List.mem_cons_of_mem _ hq)
    have hnot_rest := notMem_splitPoints_sub hsplit
    have hsplit_eq : t ≠ max 0 (r - l) := by
      simp only [splitPoints, zero_add, Finset.mem_insert, not_or] at hsplit
      exact hsplit.2.1
    have hrev_app : ((l, r) :: p :: rest).reverse.map (reflectPair c) =
        (p :: rest).reverse.map (reflectPair c) ++ [reflectPair c (l, r)] := by
      simp only [List.reverse_cons, List.map_append, List.map_singleton]
    rw [hrev_app]
    rcases lt_or_gt_of_ne hsplit_eq with hlt | hgt
    · have hlen_pos : 0 < max 0 (r - l) := ht0.trans hlt
      have hlen_eq : max 0 (r - l) = r - l :=
        max_eq_right (sub_nonneg.mpr (hle (l, r) List.mem_cons_self))
      have hcond : t ≤ r - l ∧ 0 < r - l := ⟨by linarith [hlen_eq], by linarith [hlen_eq]⟩
      have hLHS : sampleAtLength ((p :: rest).reverse.map (reflectPair c) ++ [reflectPair c (l, r)])
          (totalLength ((l, r) :: p :: rest) - t) =
          sampleAtLength [reflectPair c (l, r)]
            ((totalLength ((l, r) :: p :: rest) - t) -
              totalLength ((p :: rest).reverse.map (reflectPair c))) := by
        refine sampleAtLength_append_right _ _ ?_ ?_ ?_
        · simp [totalLength, reflectPair, show (c - l) - (c - r) = r - l by ring]; linarith
        · left; rw [totalLength_reverse_reflect, totalLength]
          simp only [totalLength] at htL ⊢; linarith
        · rw [totalLength_reverse_reflect, totalLength]
          simp only [totalLength, reflectPair, add_zero, show (c - l) - (c - r) = r - l by ring]
          linarith
      rw [hLHS, totalLength_reverse_reflect, totalLength, hlen_eq]
      simp only [sampleAtLength, reflectPair, show (c - l) - (c - r) = r - l by ring, hlen_eq,
        ite_eq_left hcond, max_eq_right ht0.le]
      rw [show r - l + totalLength (p :: rest) - t - totalLength (p :: rest) = (r - l) - t by ring,
        max_eq_right (by linarith [hlen_eq]), min_eq_right (by linarith [hlen_eq])]
      ring
    · have hrest_pos : 0 < totalLength (p :: rest) := by
        simp only [totalLength] at htL ⊢; linarith
      have hLHS : sampleAtLength ((p :: rest).reverse.map (reflectPair c) ++ [reflectPair c (l, r)])
          (totalLength ((l, r) :: p :: rest) - t) =
          sampleAtLength ((p :: rest).reverse.map (reflectPair c))
            (totalLength ((l, r) :: p :: rest) - t) := by
        refine sampleAtLength_append_left _ _ ?_ ?_ ?_
        · rw [totalLength_reverse_reflect]; exact hrest_pos
        · simp only [totalLength] at htL ⊢; linarith
        · rw [totalLength_reverse_reflect, totalLength]; linarith
      rw [hLHS, totalLength]
      have hsub : max 0 (r - l) + totalLength (p :: rest) - t =
          totalLength (p :: rest) - (t - max 0 (r - l)) := by ring
      have hsub_lt : t - max 0 (r - l) < totalLength (p :: rest) := by
        simp only [totalLength] at htL ⊢; linarith
      rw [hsub, sampleAtLength_reverse_reflect c (p :: rest) hlen_le (by linarith)
        hsub_lt hnot_rest]
      have hnot : ¬ (t ≤ max 0 (r - l) ∧ 0 < max 0 (r - l)) := fun hc ↦ by linarith
      simp only [sampleAtLength, ite_eq_right hnot]

/-- First pair `(l, r)` in `I` with `l ≤ r`, returning `some l`. -/
noncomputable def firstLeOpt : List (ℝ × ℝ) → Option ℝ
  | [] => none
  | (l, r) :: rest => if l ≤ r then some l else firstLeOpt rest

theorem firstLeOpt_def (I : List (ℝ × ℝ)) :
    firstLeOpt I = match I with
      | [] => none
      | (l, r) :: rest => if l ≤ r then some l else firstLeOpt rest := by
  cases I <;> rfl

@[simp] theorem firstLeOpt_cons (p : ℝ × ℝ) (rest : List (ℝ × ℝ)) :
    firstLeOpt (p :: rest) = if p.1 ≤ p.2 then some p.1 else firstLeOpt rest := by rfl

private lemma firstLeOpt_filter_le (I : List (ℝ × ℝ)) :
    firstLeOpt (I.filter (fun p ↦ decide (p.1 ≤ p.2))) = firstLeOpt I := by
  induction I with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.filter_cons, decide_eq_true_eq]
    split_ifs with h
    · simp [firstLeOpt, h]
    · simp [firstLeOpt, h, ih]

private lemma firstLeOpt_map_add (t : ℝ) (I : List (ℝ × ℝ)) :
    firstLeOpt (I.map (fun p ↦ (t + p.1, t + p.2))) = (firstLeOpt I).map (fun y ↦ t + y) := by
  induction I with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons, firstLeOpt]
    by_cases h : p.1 ≤ p.2
    · rw [ite_eq_left (by linarith : t + p.1 ≤ t + p.2), ite_eq_left h]; rfl
    · rw [ite_eq_right (by linarith : ¬ t + p.1 ≤ t + p.2), ite_eq_right h, ih]

/-- One sequential step drawing uniformly from `availableLocus a b S` (or deterministically
picking the leftmost isolated endpoint when `availableLocus a b S` has zero Lebesgue measure). -/
noncomputable def nextPoint (a b : ℝ) (S : Finset ℝ) (u : ℝ) : Option ℝ :=
  if 1 ≤ b - a then
    let I := gapAux b (a - 1) (S.sort (· ≤ ·))
    let L := totalLength I
    if 0 < L then some (sampleAtLength I (unitClamp u * L))
    else firstLeOpt I
  else none

theorem nextPoint_def (a b : ℝ) (S : Finset ℝ) (u : ℝ) :
    nextPoint a b S u =
      if 1 ≤ b - a then
        let I := gapAux b (a - 1) (S.sort (· ≤ ·))
        let L := totalLength I
        if 0 < L then some (sampleAtLength I (unitClamp u * L))
        else firstLeOpt I
      else none := by rfl

private lemma sampleAtLength_filter_le :
    ∀ (I : List (ℝ × ℝ)) {t : ℝ}, 0 < totalLength I → 0 ≤ t → t ≤ totalLength I →
      sampleAtLength (I.filter (fun p ↦ decide (p.1 ≤ p.2))) t = sampleAtLength I t
  | [], _, hpos, _, _ => by simp [totalLength] at hpos
  | [(l, r)], t, hpos, _, _ => by
    have hlt : l < r := by
      simp only [totalLength, add_zero, lt_max_iff] at hpos
      rcases hpos with h1 | h2 <;> linarith
    simp [decide_eq_true hlt.le]
  | (l, r) :: p :: rest, t, hpos, ht0, htL => by
    by_cases hle : l ≤ r
    · rw [List.filter_cons, ite_eq_left (decide_eq_true hle)]
      cases hfilt : (p :: rest).filter (fun q ↦ decide (q.1 ≤ q.2)) with
      | nil =>
        have hlen_rest : totalLength (p :: rest) = 0 := by
          rw [← totalLength_filter_le (p :: rest), hfilt, totalLength]
        simp only [totalLength] at hpos htL hlen_rest
        have hpos_lr : 0 < max 0 (r - l) := by linarith
        have ht_le_lr : t ≤ max 0 (r - l) := by linarith
        simp [sampleAtLength, hpos_lr, ht_le_lr, max_eq_right ht0]
      | cons q qs =>
        simp only [sampleAtLength]
        split_ifs with h
        · rfl
        · rw [← hfilt]
          simp only [totalLength] at hpos htL
          obtain ⟨hpos', ht0', htL'⟩ := totalLength_tail_bounds h hpos ht0 htL
          exact sampleAtLength_filter_le (p :: rest) hpos' ht0' htL'
    · rw [List.filter_cons, ite_eq_right (by simp [hle])]
      have hlen0 : max 0 (r - l) = 0 := max_eq_left (by linarith)
      simp only [sampleAtLength, hlen0, sub_zero, lt_self_iff_false, and_false, ↓reduceIte]
      exact sampleAtLength_filter_le (p :: rest)
        (by simp only [totalLength] at hpos ⊢; linarith) ht0
        (by simp only [totalLength] at htL ⊢; linarith)

theorem nextPoint_eq_on_gapIntervals (a b : ℝ) (S : Finset ℝ) (u : ℝ) :
    nextPoint a b S u =
      let I := gapIntervals a b S
      let L := totalLength I
      if 0 < L then some (sampleAtLength I (unitClamp u * L))
      else firstLeOpt I := by
  by_cases hab : 1 ≤ b - a
  · simp only [nextPoint, ite_eq_left hab, gapIntervals]
    rw [totalLength_filter_le]
    split_ifs with hL
    · congr 1
      have h01 := unitClamp_mem_Icc u
      exact (sampleAtLength_filter_le _ hL (mul_nonneg h01.1 hL.le)
        (mul_le_of_le_one_left hL.le h01.2)).symm
    · exact (firstLeOpt_filter_le _).symm
  · simp only [nextPoint, ite_eq_right hab, gapIntervals_of_lt (not_le.mp hab)]
    simp [totalLength, firstLeOpt]

theorem nextPoint_eq_none_iff {a b : ℝ} {S : Finset ℝ} (hS : IsValidCarSet a b S) (u : ℝ) :
    nextPoint a b S u = none ↔ availableLocus a b S = ∅ := by
  rw [nextPoint_eq_on_gapIntervals, ← gapIntervals_eq_nil_iff hS]
  cases hgap : gapIntervals a b S with
  | nil => simp [totalLength, firstLeOpt]
  | cons p rest =>
    dsimp only
    split_ifs with hL
    · simp
    · simp [firstLeOpt, mem_gapIntervals_le (hgap ▸ List.mem_cons_self)]

theorem nextPoint_mem_availableLocus {a b y : ℝ} {S : Finset ℝ} (hS : IsValidCarSet a b S)
    {u : ℝ} (hy : nextPoint a b S u = some y) : y ∈ availableLocus a b S := by
  rw [nextPoint_eq_on_gapIntervals] at hy
  rw [mem_availableLocus_iff_exists_mem_gapIntervals hS]
  dsimp only at hy
  split_ifs at hy with hL
  · rw [Option.some.injEq] at hy; subst hy
    have h01 := unitClamp_mem_Icc u
    exact sampleAtLength_mem_Icc (gapIntervals a b S) (fun _ hp ↦ mem_gapIntervals_le hp)
      hL (mul_nonneg h01.1 hL.le) (mul_le_of_le_one_left hL.le h01.2)
  · cases hgap : gapIntervals a b S with
    | nil => simp [hgap, firstLeOpt] at hy
    | cons p rest =>
      have hp_le := mem_gapIntervals_le (hgap ▸ List.mem_cons_self)
      simp only [hgap, firstLeOpt, ite_eq_left hp_le, Option.some.injEq] at hy
      subst hy
      exact ⟨p, List.mem_cons_self, le_rfl, hp_le⟩

theorem nextPoint_empty {a b : ℝ} (h : 1 ≤ b - a) (u : ℝ) :
    nextPoint a b ∅ u = some (a + (b - 1 - a) * unitClamp u) := by
  rw [nextPoint_eq_on_gapIntervals, gapIntervals_empty_of_le h]
  dsimp only
  rcases eq_or_lt_of_le h with h1 | hgt
  · have hlen0 : totalLength [(a, b - 1)] = 0 := by simp [totalLength]; linarith
    rw [hlen0, ite_eq_right (lt_irrefl 0), firstLeOpt, ite_eq_left (by linarith)]
    congr 1; rw [show b - 1 - a = 0 by linarith, zero_mul, add_zero]
  · have hlen : totalLength [(a, b - 1)] = b - 1 - a := by simp [totalLength]; linarith
    have hpos : 0 < totalLength [(a, b - 1)] := by linarith
    rw [ite_eq_left hpos, hlen, sampleAtLength]
    have h01 := unitClamp_mem_Icc u
    rw [max_eq_right (by linarith), max_eq_right (mul_nonneg h01.1 (by linarith)),
      min_eq_right (mul_le_of_le_one_left (by linarith) h01.2), mul_comm]

theorem nextPoint_add_const (a b t : ℝ) (S : Finset ℝ) (u : ℝ) :
    nextPoint (a + t) (b + t) (S.map ⟨fun y ↦ t + y, add_right_injective t⟩) u =
      (nextPoint a b S u).map (fun y ↦ t + y) := by
  rw [nextPoint_eq_on_gapIntervals, nextPoint_eq_on_gapIntervals, gapIntervals_add_const]
  dsimp only
  rw [totalLength_map_add]
  split_ifs with hL
  · have h01 := unitClamp_mem_Icc u
    simp only [Option.map_some, Option.some.injEq]
    exact sampleAtLength_map_add t _ hL (mul_nonneg h01.1 hL.le)
      (mul_le_of_le_one_left hL.le h01.2)
  · exact firstLeOpt_map_add t _

/-! ### 4. Uniformity of `nextPoint` over `availableLocus` -/

private lemma ae_restrict_Ioc_sub_Ioc {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    uniformMeasure 0 1 = volume.restrict (Set.Ioc 0 p) + volume.restrict (Set.Ioc p 1) := by
  rw [uniformMeasure_eq_smul, show (1 : ℝ) - 0 = 1 by norm_num, ENNReal.ofReal_one, inv_one,
    one_smul, ← Measure.restrict_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
    Set.Ioc_union_Ioc_eq_Ioc hp0.le hp1.le]

theorem measurable_sampleAtLength : ∀ (I : List (ℝ × ℝ)), Measurable (sampleAtLength I)
  | [] => measurable_const
  | [(_, _)] =>
    measurable_const.add (measurable_const.min (measurable_const.max measurable_id))
  | (l, r) :: p :: rest => by
    let len := max 0 (r - l)
    have hset : MeasurableSet {t : ℝ | t ≤ len ∧ 0 < len} := by
      by_cases h : 0 < len
      · have heq : {t : ℝ | t ≤ len ∧ 0 < len} = Set.Iic len := by
          ext t; simp [h]
        rw [heq]; exact measurableSet_Iic
      · have heq : {t : ℝ | t ≤ len ∧ 0 < len} = ∅ := by
          ext t; simp [h]
        rw [heq]; exact MeasurableSet.empty
    exact Measurable.ite hset (measurable_const.add (measurable_const.max measurable_id))
      ((measurable_sampleAtLength (p :: rest)).comp (measurable_id.sub measurable_const))

private lemma map_sampleAtLength_intervals :
    ∀ (I : List (ℝ × ℝ)),
      (∀ q ∈ I, q.1 ≤ q.2) →
      I.Pairwise (fun p q ↦ p.2 < q.1) →
      0 < totalLength I →
      (uniformMeasure 0 1).map (fun u ↦ sampleAtLength I (unitClamp u * totalLength I)) =
        (ENNReal.ofReal (totalLength I))⁻¹ •
          (I.map (fun p ↦ volume.restrict (Set.Icc p.1 p.2))).sum
  | [], _, _, hpos => by simp [totalLength] at hpos
  | [(l, r)], hle, _, hpos => by
    simp only [totalLength, add_zero] at hpos
    have hlt : l < r := by
      rcases lt_max_iff.mp hpos with h1 | h2 <;> linarith
    have hae : (fun u ↦ sampleAtLength [(l, r)] (unitClamp u * totalLength [(l, r)]))
        =ᵐ[uniformMeasure 0 1] fun u ↦ l + (r - l) * u := by
      filter_upwards [ae_unitClamp_eq_id] with u hu
      have hu01' : u ∈ Set.Icc 0 1 := by
        by_contra hnot
        have : unitClamp u ≠ u := fun heq ↦ hnot (heq ▸ unitClamp_mem_Icc u)
        exact this hu
      simp only [sampleAtLength, totalLength, add_zero, hu,
        max_eq_right (sub_nonneg.mpr hlt.le),
        max_eq_right (mul_nonneg hu01'.1 (sub_nonneg.mpr hlt.le)),
        min_eq_right (mul_le_of_le_one_left (sub_nonneg.mpr hlt.le) hu01'.2)]
      ring
    rw [Measure.map_congr hae, map_uniformMeasure_affine hlt, uniformMeasure_eq_smul,
      Measure.restrict_congr_set Ioc_ae_eq_Icc, totalLength, totalLength, add_zero,
      max_eq_right (sub_nonneg.mpr hlt.le)]
    simp
  | (l, r) :: q :: rest, hle, hpair, hpos => by
    set L₁ := max 0 (r - l)
    set L₂ := totalLength (q :: rest)
    have hL_sum : totalLength ((l, r) :: q :: rest) = L₁ + L₂ := rfl
    set L := totalLength ((l, r) :: q :: rest)
    have hL_pos : 0 < L := hpos
    have hL_ne : L ≠ 0 := hL_pos.ne'
    have hle_rest : ∀ p ∈ q :: rest, p.1 ≤ p.2 := fun p hp ↦ hle p (List.mem_cons_of_mem _ hp)
    have hpair_rest : (q :: rest).Pairwise (fun a b ↦ a.2 < b.1) :=
      (List.pairwise_cons.mp hpair).2
    by_cases hL₁ : L₁ = 0
    · have hrl0 : max 0 (r - l) = 0 := hL₁
      have hlr : r = l := le_antisymm (by
        by_contra! hlt
        have : 0 < max 0 (r - l) := lt_max_of_lt_right (sub_pos.mpr hlt)
        linarith) (hle (l, r) List.mem_cons_self)
      have hpos₂ : 0 < L₂ := by rw [hL_sum] at hL_pos; linarith
      have hL_eq : L = L₂ := by rw [hL_sum, hL₁, zero_add]
      have hae : (fun u ↦ sampleAtLength ((l, r) :: q :: rest) (unitClamp u * L))
          =ᵐ[uniformMeasure 0 1] fun u ↦ sampleAtLength (q :: rest) (unitClamp u * L₂) := by
        filter_upwards [ae_mem_Ioc_uniformMeasure] with u _
        have h01 := unitClamp_mem_Icc u
        have happ := sampleAtLength_append_right [(l, r)] (q :: rest) hpos₂
          (Or.inr ⟨by simp [totalLength, hrl0], mul_nonneg h01.1 hL_pos.le⟩)
          (by
            change unitClamp u * L ≤ totalLength [(l, r)] + L₂
            rw [totalLength, totalLength, add_zero, ← hL_sum]
            exact mul_le_of_le_one_left hL_pos.le h01.2)
        simp only [List.singleton_append, totalLength, add_zero] at happ
        rw [happ, hrl0, sub_zero, hL_eq]
      rw [Measure.map_congr hae,
        map_sampleAtLength_intervals (q :: rest) hle_rest hpair_rest hpos₂]
      simp only [List.map_cons, List.sum_cons, hlr, Set.Icc_self, Measure.restrict_singleton,
        Real.volume_singleton, zero_smul, zero_add]
      rw [hL_eq]
    · have hL₁_pos : 0 < L₁ := lt_of_le_of_ne (le_max_left 0 (r - l)) (Ne.symm hL₁)
      have hlt : l < r := by rcases lt_max_iff.mp hL₁_pos with h1 | h2 <;> linarith
      have hL₁_eq : L₁ = r - l := max_eq_right (sub_nonneg.mpr hlt.le)
      by_cases hL₂ : L₂ = 0
      · have hL_eq : L = L₁ := by rw [hL_sum, hL₂, add_zero]
        have hrest_zero :
            ((q :: rest).map (fun p ↦ volume.restrict (Set.Icc p.1 p.2))).sum = 0 := by
          clear hpair hpair_rest
          suffices ∀ (xs : List (ℝ × ℝ)), (∀ p ∈ xs, p.1 ≤ p.2) → totalLength xs = 0 →
              (xs.map (fun p ↦ volume.restrict (Set.Icc p.1 p.2))).sum = 0 from
            this (q :: rest) hle_rest hL₂
          intro xs hxs_le hxs_0
          induction xs with
          | nil => simp
          | cons p ps ih =>
            simp only [totalLength] at hxs_0
            have hp0 : max 0 (p.2 - p.1) = 0 :=
              le_antisymm (by linarith [totalLength_nonneg ps]) (le_max_left 0 _)
            have hps0 : totalLength ps = 0 :=
              le_antisymm (by linarith [le_max_left 0 (p.2 - p.1)]) (totalLength_nonneg ps)
            have hp_eq : p.2 = p.1 := le_antisymm (by
              by_contra! h
              have : 0 < max 0 (p.2 - p.1) := lt_max_of_lt_right (sub_pos.mpr h)
              linarith) (hxs_le p List.mem_cons_self)
            simp [hp_eq, ih (fun z hz ↦ hxs_le z (List.mem_cons_of_mem _ hz)) hps0]
        have hae : (fun u ↦ sampleAtLength ((l, r) :: q :: rest) (unitClamp u * L))
            =ᵐ[uniformMeasure 0 1] fun u ↦ l + (r - l) * u := by
          filter_upwards [ae_mem_Ioc_uniformMeasure] with u hu
          have h01 := Ioc_subset_Icc_self hu
          have happ := sampleAtLength_append_left [(l, r)] (q :: rest)
            (by simpa [totalLength] using hlt) (mul_nonneg h01.1 hL₁_pos.le)
            (by
              rw [totalLength, totalLength, add_zero, ← hL₁_eq, max_eq_right hL₁_pos.le]
              exact mul_le_of_le_one_left hL₁_pos.le h01.2)
          simp only [List.singleton_append] at happ
          rw [hL_eq, unitClamp_of_mem_Icc h01, happ]
          simp only [sampleAtLength, hL₁_eq, max_eq_right (sub_nonneg.mpr hlt.le)]
          rw [mul_comm u (r - l), max_eq_right (mul_nonneg (sub_nonneg.mpr hlt.le) h01.1),
            min_eq_right (mul_le_of_le_one_right (sub_nonneg.mpr hlt.le) h01.2)]
        rw [Measure.map_congr hae, map_uniformMeasure_affine hlt, uniformMeasure_eq_smul,
          Measure.restrict_congr_set Ioc_ae_eq_Icc, List.map_cons, List.sum_cons, hrest_zero,
          add_zero, hL_eq, hL₁_eq]
      · have hL₂_pos : 0 < L₂ := lt_of_le_of_ne (totalLength_nonneg _) (Ne.symm hL₂)
        let p := L₁ / L
        have hp0 : 0 < p := div_pos hL₁_pos hL_pos
        have hp1 : p < 1 := (div_lt_one hL_pos).mpr (by rw [hL_sum]; linarith)
        have h1mp : 1 - p = L₂ / L := by
          dsimp [p]; rw [one_sub_div hL_ne, hL_sum, add_sub_cancel_left]
        let f : ℝ → ℝ := fun u ↦ sampleAtLength ((l, r) :: q :: rest) (unitClamp u * L)
        have hmeas_f : Measurable f :=
          (measurable_sampleAtLength _).comp (measurable_unitClamp.mul measurable_const)
        have hvol_left : volume.restrict (Set.Ioc 0 p) =
            ENNReal.ofReal p • ((uniformMeasure 0 1).map (fun v : ℝ ↦ p * v)) := by
          have haff := map_uniformMeasure_affine hp0
          simp only [zero_add, sub_zero] at haff
          rw [haff, uniformMeasure_eq_smul, sub_zero, smul_smul,
            ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top,
            one_smul]
        have hvol_right : volume.restrict (Set.Ioc p 1) =
            ENNReal.ofReal (1 - p) • ((uniformMeasure 0 1).map (fun v : ℝ ↦ p + (1 - p) * v)) := by
          rw [map_uniformMeasure_affine hp1, uniformMeasure_eq_smul, smul_smul,
            ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (by linarith)).ne' ENNReal.ofReal_ne_top,
            one_smul]
        have hmap_left : (volume.restrict (Set.Ioc 0 p)).map f =
            (ENNReal.ofReal L)⁻¹ • volume.restrict (Set.Icc l r) := by
          rw [hvol_left, Measure.map_smul,
            Measure.map_map hmeas_f (by fun_prop : Measurable (fun v : ℝ ↦ p * v))]
          · have haeL : (f ∘ fun v : ℝ ↦ p * v) =ᵐ[uniformMeasure 0 1] fun v ↦ l + (r - l) * v := by
              filter_upwards [ae_mem_Ioc_uniformMeasure] with v hv
              have hv01 := Ioc_subset_Icc_self hv
              have hpv01 : p * v ∈ Set.Icc 0 1 := ⟨mul_nonneg hp0.le hv01.1,
                (mul_le_of_le_one_right hp0.le hv01.2).trans hp1.le⟩
              have hpt : unitClamp (p * v) * L = L₁ * v := by
                rw [unitClamp_of_mem_Icc hpv01]; dsimp [p]
                rw [mul_right_comm (L₁ / L) v L, div_mul_cancel₀ _ hL_ne]
              dsimp only [Function.comp_apply, f]
              rw [hpt]
              have happ := sampleAtLength_append_left [(l, r)] (q :: rest)
                (by simpa [totalLength] using hlt) (mul_nonneg hL₁_pos.le hv01.1)
                (by
                  rw [totalLength, totalLength, add_zero, ← hL₁_eq, max_eq_right hL₁_pos.le]
                  exact mul_le_of_le_one_right hL₁_pos.le hv01.2)
              simp only [List.singleton_append] at happ
              rw [happ]
              simp only [sampleAtLength, hL₁_eq,
                max_eq_right (sub_nonneg.mpr hlt.le),
                max_eq_right (mul_nonneg (sub_nonneg.mpr hlt.le) hv01.1),
                min_eq_right (mul_le_of_le_one_right (sub_nonneg.mpr hlt.le) hv01.2)]
            rw [Measure.map_congr haeL, map_uniformMeasure_affine hlt, uniformMeasure_eq_smul,
              Measure.restrict_congr_set Ioc_ae_eq_Icc, smul_smul, ← hL₁_eq]
            congr 1
            change ENNReal.ofReal (L₁ / L) * (ENNReal.ofReal L₁)⁻¹ = (ENNReal.ofReal L)⁻¹
            rw [ENNReal.ofReal_div_of_pos hL_pos, ENNReal.div_eq_inv_mul, mul_assoc,
              ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hL₁_pos).ne' ENNReal.ofReal_ne_top,
              mul_one]
          · exact hmeas_f.aemeasurable
        have hmap_right : (volume.restrict (Set.Ioc p 1)).map f =
            (ENNReal.ofReal L)⁻¹ •
              ((q :: rest).map (fun a ↦ volume.restrict (Set.Icc a.1 a.2))).sum := by
          rw [hvol_right, Measure.map_smul, Measure.map_map hmeas_f
            (by fun_prop : Measurable (fun v : ℝ ↦ p + (1 - p) * v))]
          · have haeR : (f ∘ fun v : ℝ ↦ p + (1 - p) * v) =ᵐ[uniformMeasure 0 1]
                fun v ↦ sampleAtLength (q :: rest) (unitClamp v * L₂) := by
              filter_upwards [ae_mem_Ioc_uniformMeasure] with v hv
              have hv01 := Ioc_subset_Icc_self hv
              have hpv01 : p + (1 - p) * v ∈ Set.Icc 0 1 :=
                ⟨by nlinarith [hv01.1, hp0, hp1], by nlinarith [hv01.2, hp0, hp1]⟩
              have hpt : unitClamp (p + (1 - p) * v) * L = L₁ + v * L₂ := by
                rw [unitClamp_of_mem_Icc hpv01]
                have hLp : p * L = L₁ := by dsimp [p]; exact div_mul_cancel₀ _ hL_ne
                have hL1p : (1 - p) * L = L₂ := by rw [h1mp]; exact div_mul_cancel₀ _ hL_ne
                calc
                  (p + (1 - p) * v) * L = p * L + ((1 - p) * L) * v := by ring
                  _ = L₁ + v * L₂ := by rw [hLp, hL1p]; ring
              dsimp only [Function.comp_apply, f]
              rw [hpt]
              have happ := sampleAtLength_append_right [(l, r)] (q :: rest) hL₂_pos
                (Or.inl (by
                  rw [totalLength, totalLength, add_zero, ← hL₁_eq, max_eq_right hL₁_pos.le]
                  exact lt_add_of_pos_right L₁ (mul_pos hv.1 hL₂_pos)))
                (by
                  change L₁ + v * L₂ ≤ totalLength [(l, r)] + L₂
                  rw [totalLength, totalLength, add_zero]
                  exact add_le_add le_rfl (mul_le_of_le_one_left hL₂_pos.le hv01.2))
              simp only [List.singleton_append, totalLength, add_zero] at happ
              rw [happ, show (L₁ + v * L₂) - max 0 (r - l) = v * L₂ by dsimp [L₁]; ring,
                unitClamp_of_mem_Icc hv01]
            rw [Measure.map_congr haeR,
              map_sampleAtLength_intervals (q :: rest) hle_rest hpair_rest hL₂_pos, smul_smul]
            congr 1
            change ENNReal.ofReal (1 - p) * (ENNReal.ofReal L₂)⁻¹ = (ENNReal.ofReal L)⁻¹
            rw [h1mp, ENNReal.ofReal_div_of_pos hL_pos, ENNReal.div_eq_inv_mul, mul_assoc,
              ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hL₂_pos).ne' ENNReal.ofReal_ne_top,
              mul_one]
          · exact hmeas_f.aemeasurable
        rw [ae_restrict_Ioc_sub_Ioc hp0 hp1, Measure.map_add _ _ hmeas_f, hmap_left, hmap_right]
        simp only [List.map_cons, List.sum_cons, smul_add]

private lemma restrict_biUnion_intervals :
    ∀ (I : List (ℝ × ℝ)), I.Pairwise (fun p q ↦ p.2 < q.1) →
      (I.map (fun p ↦ volume.restrict (Set.Icc p.1 p.2))).sum =
        volume.restrict (⋃ p ∈ I, Set.Icc p.1 p.2)
  | [], _ => by simp
  | p :: rest, hpair => by
    have hdisj : Disjoint (Set.Icc p.1 p.2) (⋃ q ∈ rest, Set.Icc q.1 q.2) := by
      rw [Set.disjoint_iUnion₂_right]
      intro q hq
      rw [Set.disjoint_left]
      intro z hzp hzq
      linarith [(List.pairwise_cons.mp hpair).1 q hq, hzp.2, hzq.1]
    have hmeas : MeasurableSet (⋃ q ∈ rest, Set.Icc q.1 q.2) :=
      MeasurableSet.biUnion (List.finite_toSet rest).countable fun _ _ ↦ measurableSet_Icc
    rw [List.map_cons, List.sum_cons,
      restrict_biUnion_intervals rest (List.pairwise_cons.mp hpair).2,
      ← Measure.restrict_union hdisj hmeas]
    congr 1; ext z; simp

/-- **Uniformity on the available subset**: whenever `availableLocus a b S` has positive Lebesgue
measure, a single sequential step `nextPoint a b S u` under `u ~ Uniform(0, 1]` has exact law
equal to normalized Lebesgue measure on `availableLocus a b S`. -/
theorem map_nextPoint_eq_uniform_availableLocus {a b : ℝ} {S : Finset ℝ}
    (hS : IsValidCarSet a b S) (hL : 0 < totalLength (gapIntervals a b S)) :
    (uniformMeasure 0 1).map (fun u ↦ (nextPoint a b S u).getD 0) =
      (ENNReal.ofReal (totalLength (gapIntervals a b S)))⁻¹ •
        volume.restrict (availableLocus a b S) := by
  have heq : (fun u ↦ (nextPoint a b S u).getD 0) = fun u ↦
      sampleAtLength (gapIntervals a b S) (unitClamp u * totalLength (gapIntervals a b S)) :=
    funext fun u ↦ by rw [nextPoint_eq_on_gapIntervals]; simp [hL]
  rw [heq, map_sampleAtLength_intervals _ (fun _ hp ↦ mem_gapIntervals_le hp)
    (gapIntervals_pairwise_lt hS) hL, restrict_biUnion_intervals _ (gapIntervals_pairwise_lt hS)]
  congr 2; ext z; simp only [mem_availableLocus_iff_exists_mem_gapIntervals hS, mem_iUnion,
    exists_prop]

/-! ### 5. Split and Mirror Lemmas for Sequential Steps -/

private lemma disjoint_carInterval_reflect {c z y : ℝ} :
    Disjoint (carInterval (c - z)) (carInterval (c - y)) ↔
      Disjoint (carInterval z) (carInterval y) := by
  simp only [disjoint_carInterval_iff]
  constructor <;> rintro (h | h) <;> [exact Or.inr (by linarith); exact Or.inl (by linarith);
    exact Or.inr (by linarith); exact Or.inl (by linarith)]

theorem isValidCarSet_mirror {a b : ℝ} {S : Finset ℝ} (hS : IsValidCarSet a b S) :
    IsValidCarSet a b (S.map ⟨fun y ↦ a + b - 1 - y, fun _ _ h ↦ by linarith⟩) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx
    rcases hx with ⟨y, hy, rfl⟩
    have hy' := hS.1 hy
    change a ≤ a + b - 1 - y ∧ a + b - 1 - y ≤ b - 1
    exact ⟨by linarith [hy'.2], by linarith [hy'.1]⟩
  · intro x₁ hx₁ x₂ hx₂ hne
    simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hx₁ hx₂
    rcases hx₁ with ⟨y₁, hy₁, rfl⟩
    rcases hx₂ with ⟨y₂, hy₂, rfl⟩
    have hyne : y₁ ≠ y₂ := fun heq ↦ hne (by rw [heq])
    exact disjoint_carInterval_reflect.mpr (hS.2 hy₁ hy₂ hyne)

theorem availableLocus_mirror (a b : ℝ) (S : Finset ℝ) :
    availableLocus a b (S.map ⟨fun y ↦ a + b - 1 - y, fun _ _ h ↦ by linarith⟩) =
      (fun y ↦ a + b - 1 - y) '' availableLocus a b S := by
  ext z
  simp only [mem_availableLocus, Set.mem_Icc, Finset.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Set.mem_image]
  constructor
  · rintro ⟨⟨hz1, hz2⟩, hdisj⟩
    refine ⟨a + b - 1 - z, ⟨⟨by linarith, by linarith⟩, fun x hx ↦ ?_⟩, by ring⟩
    have h1 := hdisj x hx
    change Disjoint (carInterval z) (carInterval (a + b - 1 - x)) at h1
    rw [← show a + b - 1 - (a + b - 1 - z) = z by ring] at h1
    exact disjoint_carInterval_reflect.mp h1
  · rintro ⟨w, ⟨⟨hw1, hw2⟩, hdisj⟩, rfl⟩
    exact ⟨⟨by linarith, by linarith⟩, fun x hx ↦ disjoint_carInterval_reflect.mpr (hdisj x hx)⟩

theorem totalLength_gapIntervals_mirror (a b : ℝ) (S : Finset ℝ) :
    totalLength (gapIntervals a b (S.map ⟨fun y ↦ a + b - 1 - y, fun _ _ h ↦ by linarith⟩)) =
      totalLength (gapIntervals a b S) := by
  rw [gapIntervals_mirror, totalLength_reverse_reflect]

theorem ae_notMem_splitPoints_mul (I : List (ℝ × ℝ)) {L : ℝ} (hL : 0 < L) :
    ∀ᵐ u ∂(uniformMeasure 0 1), u * L ∉ splitPoints I 0 := by
  have hfinite : ((fun u : ℝ ↦ u * L) ⁻¹' (splitPoints I 0 : Set ℝ)).Finite := by
    refine Set.Finite.preimage (fun x _ y _ hxy ↦ ?_) (Finset.finite_toSet _)
    exact mul_right_cancel₀ hL.ne' hxy
  have hnull : volume ((fun u : ℝ ↦ u * L) ⁻¹' (splitPoints I 0 : Set ℝ)) = 0 :=
    hfinite.countable.measure_zero volume
  have hnull_u : uniformMeasure 0 1 ((fun u : ℝ ↦ u * L) ⁻¹' (splitPoints I 0 : Set ℝ)) = 0 := by
    rw [uniformMeasure_eq_smul, smul_apply, Measure.restrict_apply' measurableSet_Ioc,
      measure_mono_null Set.inter_subset_left hnull, smul_zero]
  rw [ae_iff]
  convert hnull_u using 2
  ext u; simp

theorem nextPoint_mirror {a b u : ℝ} {S : Finset ℝ}
    (hL : 0 < totalLength (gapIntervals a b S)) (hu : u ∈ Set.Ioo 0 1)
    (hsplit : u * totalLength (gapIntervals a b S) ∉ splitPoints (gapIntervals a b S) 0) :
    nextPoint a b (S.map ⟨fun y ↦ a + b - 1 - y, fun _ _ h ↦ by linarith⟩) (1 - u) =
      (nextPoint a b S u).map (fun y ↦ a + b - 1 - y) := by
  let L := totalLength (gapIntervals a b S)
  rw [nextPoint_eq_on_gapIntervals, nextPoint_eq_on_gapIntervals, gapIntervals_mirror]
  dsimp only
  rw [totalLength_reverse_reflect]
  simp only [ite_eq_left hL, Option.map_some, Option.some.injEq]
  have hu01 : u ∈ Set.Icc 0 1 := Ioo_subset_Icc_self hu
  have h1u01 : 1 - u ∈ Set.Icc 0 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  rw [unitClamp_of_mem_Icc hu01, unitClamp_of_mem_Icc h1u01,
    show (1 - u) * L = L - u * L by ring]
  exact sampleAtLength_reverse_reflect (a + b - 1) (gapIntervals a b S)
    (fun _ hp ↦ mem_gapIntervals_le hp) (mul_pos hu.1 hL) (mul_lt_of_lt_one_left hL hu.2) hsplit

theorem isValidCarSet_split {a b y : ℝ} (hy : y ∈ Set.Icc a (b - 1))
    {S_L S_R : Finset ℝ} (hSL : IsValidCarSet a y S_L) (hSR : IsValidCarSet (y + 1) b S_R) :
    IsValidCarSet a b (insert y (S_L ∪ S_R)) := by
  refine ⟨?_, ?_⟩
  · intro z hz
    simp only [Finset.coe_insert, Finset.coe_union, Set.mem_insert_iff, Set.mem_union,
      Finset.mem_coe] at hz
    rcases hz with rfl | hzL | hzR
    · exact hy
    · exact ⟨(hSL.1 hzL).1, by linarith [(hSL.1 hzL).2, hy.2]⟩
    · exact ⟨by linarith [(hSR.1 hzR).1, hy.1], (hSR.1 hzR).2⟩
  · rw [Finset.coe_insert, Finset.coe_union]
    refine Set.PairwiseDisjoint.insert ?_ ?_
    · refine hSL.2.union hSR.2 fun z₁ hz₁ z₂ hz₂ _ ↦ ?_
      exact disjoint_carInterval_iff.mpr (Or.inl (by linarith [(hSL.1 hz₁).2, (hSR.1 hz₂).1]))
    · intro z hz _
      rcases hz with hzL | hzR
      · exact disjoint_carInterval_iff.mpr (Or.inr (by linarith [(hSL.1 hzL).2]))
      · exact disjoint_carInterval_iff.mpr (Or.inl (by linarith [(hSR.1 hzR).1]))

theorem card_insert_union_split {a b y : ℝ} {S_L S_R : Finset ℝ}
    (hSL : IsValidCarSet a y S_L) (hSR : IsValidCarSet (y + 1) b S_R) :
    (insert y (S_L ∪ S_R)).card = 1 + S_L.card + S_R.card := by
  have hyL : y ∉ S_L := fun h ↦ by linarith [(hSL.1 h).2]
  have hyR : y ∉ S_R := fun h ↦ by linarith [(hSR.1 h).1]
  have hdisj : Disjoint S_L S_R := Finset.disjoint_left.mpr fun z hzL hzR ↦ by
    linarith [(hSL.1 hzL).2, (hSR.1 hzR).1]
  rw [Finset.card_insert_of_notMem (by simp [hyL, hyR]), Finset.card_union_of_disjoint hdisj]
  omega

theorem availableLocus_split {a b y : ℝ} (hy : y ∈ Set.Icc a (b - 1))
    {S_L S_R : Finset ℝ} (hSL : IsValidCarSet a y S_L) (hSR : IsValidCarSet (y + 1) b S_R) :
    availableLocus a b (insert y (S_L ∪ S_R)) =
      availableLocus a y S_L ∪ availableLocus (y + 1) b S_R := by
  ext z
  simp only [mem_availableLocus, Finset.mem_insert, Finset.mem_union, Set.mem_union, Set.mem_Icc]
  constructor
  · rintro ⟨⟨haz, hzb⟩, hdisj⟩
    have hzy_disj := disjoint_carInterval_iff.mp (hdisj y (Or.inl rfl))
    rcases hzy_disj with hL | hR
    · left
      refine ⟨⟨haz, hL⟩, fun x hxL ↦ hdisj x (Or.inr (Or.inl hxL))⟩
    · right
      refine ⟨⟨hR, hzb⟩, fun x hxR ↦ hdisj x (Or.inr (Or.inr hxR))⟩
  · rintro (⟨⟨haz, hzy⟩, hdisjL⟩ | ⟨⟨hyz, hzb⟩, hdisjR⟩)
    · refine ⟨⟨haz, by linarith [hy.2]⟩, ?_⟩
      rintro x (rfl | hxL | hxR)
      · exact disjoint_carInterval_iff.mpr (Or.inl hzy)
      · exact hdisjL x hxL
      · exact disjoint_carInterval_iff.mpr (Or.inl (by linarith [(hSR.1 hxR).1]))
    · refine ⟨⟨by linarith [hy.1], hzb⟩, ?_⟩
      rintro x (rfl | hxL | hxR)
      · exact disjoint_carInterval_iff.mpr (Or.inr hyz)
      · exact disjoint_carInterval_iff.mpr (Or.inr (by linarith [(hSL.1 hxL).2]))
      · exact hdisjR x hxR

theorem nextPoint_split_left_of_zero {a b y : ℝ} (hy : y ∈ Set.Icc a (b - 1))
    {S_L S_R : Finset ℝ} (hSL : IsValidCarSet a y S_L) (hSR : IsValidCarSet (y + 1) b S_R)
    (hLL : 0 < totalLength (gapIntervals a y S_L))
    (hLR : totalLength (gapIntervals (y + 1) b S_R) = 0) (u : ℝ) :
    nextPoint a b (insert y (S_L ∪ S_R)) u = nextPoint a y S_L u := by
  rw [nextPoint_eq_on_gapIntervals, nextPoint_eq_on_gapIntervals,
    gapIntervals_split hy hSL hSR]
  dsimp only
  rw [totalLength_append, hLR, add_zero, ite_eq_left hLL, ite_eq_left hLL]
  congr 1
  have h01 := unitClamp_mem_Icc u
  exact sampleAtLength_append_left _ _ hLL (mul_nonneg h01.1 hLL.le)
    (mul_le_of_le_one_left hLL.le h01.2)

theorem nextPoint_split_right_of_zero {a b y : ℝ} (hy : y ∈ Set.Icc a (b - 1))
    {S_L S_R : Finset ℝ} (hSL : IsValidCarSet a y S_L) (hSR : IsValidCarSet (y + 1) b S_R)
    (hLL : totalLength (gapIntervals a y S_L) = 0)
    (hLR : 0 < totalLength (gapIntervals (y + 1) b S_R)) {u : ℝ} (hu : u ∈ Set.Ioc 0 1) :
    nextPoint a b (insert y (S_L ∪ S_R)) u = nextPoint (y + 1) b S_R u := by
  rw [nextPoint_eq_on_gapIntervals, nextPoint_eq_on_gapIntervals,
    gapIntervals_split hy hSL hSR]
  dsimp only
  rw [totalLength_append, hLL, zero_add, ite_eq_left hLR, ite_eq_left hLR]
  congr 1
  have hu01 := Ioc_subset_Icc_self hu
  rw [unitClamp_of_mem_Icc hu01]
  have happ := sampleAtLength_append_right (gapIntervals a y S_L) (gapIntervals (y + 1) b S_R) hLR
    (Or.inr ⟨hLL, mul_nonneg hu01.1 hLR.le⟩)
    (by rw [hLL, zero_add]; exact mul_le_of_le_one_left hLR.le hu01.2)
  simpa [hLL] using happ

theorem nextPoint_split_left_scaled {a b y : ℝ} (hy : y ∈ Set.Icc a (b - 1))
    {S_L S_R : Finset ℝ} (hSL : IsValidCarSet a y S_L) (hSR : IsValidCarSet (y + 1) b S_R)
    (hLL : 0 < totalLength (gapIntervals a y S_L))
    (hLR : 0 < totalLength (gapIntervals (y + 1) b S_R)) {v : ℝ} (hv : v ∈ Set.Ioc 0 1) :
    let L := totalLength (gapIntervals a y S_L) + totalLength (gapIntervals (y + 1) b S_R)
    let p := totalLength (gapIntervals a y S_L) / L
    nextPoint a b (insert y (S_L ∪ S_R)) (p * v) = nextPoint a y S_L v := by
  intro L p
  have hL : 0 < L := add_pos hLL hLR
  have hp0 : 0 < p := div_pos hLL hL
  have hp1 : p < 1 := (div_lt_one hL).mpr (lt_add_of_pos_right _ hLR)
  have hv01 := Ioc_subset_Icc_self hv
  have hpv01 : p * v ∈ Set.Icc 0 1 := ⟨mul_nonneg hp0.le hv01.1,
    (mul_le_of_le_one_right hp0.le hv01.2).trans hp1.le⟩
  rw [nextPoint_eq_on_gapIntervals, nextPoint_eq_on_gapIntervals,
    gapIntervals_split hy hSL hSR]
  dsimp only
  rw [totalLength_append]
  change (if 0 < L then _ else _) = _
  rw [ite_eq_left hL, ite_eq_left hLL, unitClamp_of_mem_Icc hpv01, unitClamp_of_mem_Icc hv01]
  have hmul : p * v * L = v * totalLength (gapIntervals a y S_L) := by
    dsimp [p]; rw [mul_right_comm _ v L, div_mul_cancel₀ _ hL.ne', mul_comm]
  rw [hmul]
  congr 1
  exact sampleAtLength_append_left _ _ hLL (mul_nonneg hv01.1 hLL.le)
    (mul_le_of_le_one_left hLL.le hv01.2)

theorem nextPoint_split_right_scaled {a b y : ℝ} (hy : y ∈ Set.Icc a (b - 1))
    {S_L S_R : Finset ℝ} (hSL : IsValidCarSet a y S_L) (hSR : IsValidCarSet (y + 1) b S_R)
    (hLL : 0 < totalLength (gapIntervals a y S_L))
    (hLR : 0 < totalLength (gapIntervals (y + 1) b S_R)) {v : ℝ} (hv : v ∈ Set.Ioc 0 1) :
    let L := totalLength (gapIntervals a y S_L) + totalLength (gapIntervals (y + 1) b S_R)
    let p := totalLength (gapIntervals a y S_L) / L
    nextPoint a b (insert y (S_L ∪ S_R)) (p + (1 - p) * v) = nextPoint (y + 1) b S_R v := by
  intro L p
  have hL : 0 < L := add_pos hLL hLR
  have hp0 : 0 < p := div_pos hLL hL
  have hp1 : p < 1 := (div_lt_one hL).mpr (lt_add_of_pos_right _ hLR)
  have h1mp : 1 - p = totalLength (gapIntervals (y + 1) b S_R) / L := by
    dsimp [p]; rw [one_sub_div hL.ne']; ring
  have hv01 := Ioc_subset_Icc_self hv
  have hpv01 : p + (1 - p) * v ∈ Set.Icc 0 1 :=
    ⟨by nlinarith [hv01.1, hp0, hp1], by nlinarith [hv01.2, hp0, hp1]⟩
  rw [nextPoint_eq_on_gapIntervals, nextPoint_eq_on_gapIntervals,
    gapIntervals_split hy hSL hSR]
  dsimp only
  rw [totalLength_append]
  change (if 0 < L then _ else _) = _
  rw [ite_eq_left hL, ite_eq_left hLR, unitClamp_of_mem_Icc hpv01, unitClamp_of_mem_Icc hv01]
  have hmul : (p + (1 - p) * v) * L =
      totalLength (gapIntervals a y S_L) + v * totalLength (gapIntervals (y + 1) b S_R) := by
    have hLp : p * L = totalLength (gapIntervals a y S_L) := by
      dsimp [p]; exact div_mul_cancel₀ _ hL.ne'
    have hL1p : (1 - p) * L = totalLength (gapIntervals (y + 1) b S_R) := by
      rw [h1mp]; exact div_mul_cancel₀ _ hL.ne'
    calc
      (p + (1 - p) * v) * L = p * L + ((1 - p) * L) * v := by ring
      _ = totalLength (gapIntervals a y S_L) + v * totalLength (gapIntervals (y + 1) b S_R) := by
        rw [hLp, hL1p]; ring
  rw [hmul]
  congr 1
  have happ := sampleAtLength_append_right (gapIntervals a y S_L) (gapIntervals (y + 1) b S_R) hLR
    (Or.inl (lt_add_of_pos_right _ (mul_pos hv.1 hLR)))
    (add_le_add le_rfl (mul_le_of_le_one_left hLR.le hv01.2))
  simpa using happ

end Papers.arxiv_2301_12115

