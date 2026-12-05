module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmytro Seliutin, "On integration with
   respect to filter", arXiv:2309.10879, https://arxiv.org/abs/2309.10879v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.Bases.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Separation.Hausdorff
public import Papers.arxiv_2309_10879.Partition

/-!
# Filter Integration, Boundedness, and Linearity

This module formalizes Section 2 of Dmytro Seliutin's *On integration with respect to filter*
(`arXiv:2309.10879v1`): integration of real-valued functions over `[a, b]` with respect to a
filter `F` on `TaggedPartition a b`, the Riemann mesh filter `F_{<δ}`, `F`-boundedness,
boundedness of Riemann-integrable functions, and linearity of the filter integral.

## Main declarations

- `Papers.arxiv_2309_10879.FilterIntegrableAt`: predicate `lim_F S(f, Π, T) = I`.
- `Papers.arxiv_2309_10879.FilterIntegrable`: existence of a limit `I ∈ ℝ` of `S(f, Π, T)`
  along `F`.
- `Papers.arxiv_2309_10879.filterIntegral`: the value `∫ f dF` as
  `Filter.limUnder F (riemannSum f)`.
- `Papers.arxiv_2309_10879.riemannFilterBasis` and `Papers.arxiv_2309_10879.riemannFilter`:
  the Riemann mesh filter base `{P_{<δ} : δ > 0}` and generated filter `F_{<δ}`.
- `Papers.arxiv_2309_10879.FilterBounded`: `F`-boundedness of a real-valued function.
- `Papers.arxiv_2309_10879.filterBounded_of_tendsto`: convergent functions along `F` are
  `F`-bounded.
- `Papers.arxiv_2309_10879.FilterIntegrable.riemannSum_filterBounded`: Riemann sums of an
  `F`-integrable function are `F`-bounded.
- `Papers.arxiv_2309_10879.bounded_of_riemannFilterIntegrable`: Riemann-integrable functions
  are uniformly bounded on `[a, b]`.
- `Papers.arxiv_2309_10879.bounded_of_filterIntegrable_of_le_riemannFilter`: boundedness for
  filters coarser than `F_{<δ}`.
- `tendsto_add_of_filter` and `tendsto_const_mul_of_filter`: filter limit additivity and scalar
  multiplication (Lemmas `sum` and `mult`).
- `Papers.arxiv_2309_10879.FilterIntegrable.linear_comb`: linearity of filter integration.

## Source correspondence

- Dmytro Seliutin, *On integration with respect to filter* (`arXiv:2309.10879v1`), Section 2
  (`main.tex`, lines 106–200): Definition `main_def` (lines 106–108),
  Riemann filter remarks (lines 110–127), `F`-boundedness definition (lines 130–132),
  Lemma `lemma_bounded` (lines 136–138), boundedness theorems (lines 150–167),
  Lemmas `sum` and `mult` (lines 175–188), and Theorem `add_mult` (lines 194–196).

## Formalization Notes

- None.
-/

@[expose] public section

namespace Papers.arxiv_2309_10879

section Definitions

variable {a b : ℝ}

/-- `f : [a, b] → ℝ` is `F`-integrable with value `I` if `S(f, Π, T)` converges to `I` along `F`. -/
def FilterIntegrableAt (F : Filter (TaggedPartition a b)) (f : Set.Icc a b → ℝ) (I : ℝ) : Prop :=
  Filter.Tendsto (riemannSum f) F (nhds I)

theorem filterIntegrableAt_def (F : Filter (TaggedPartition a b)) (f : Set.Icc a b → ℝ) (I : ℝ) :
    FilterIntegrableAt F f I ↔ Filter.Tendsto (riemannSum f) F (nhds I) := Iff.rfl

/-- `f : [a, b] → ℝ` is `F`-integrable (`f ∈ Int(F)`) if `lim_F S(f, Π, T)` exists in `ℝ`. -/
def FilterIntegrable (F : Filter (TaggedPartition a b)) (f : Set.Icc a b → ℝ) : Prop :=
  ∃ I : ℝ, FilterIntegrableAt F f I

theorem filterIntegrable_def (F : Filter (TaggedPartition a b)) (f : Set.Icc a b → ℝ) :
    FilterIntegrable F f ↔ ∃ I : ℝ, FilterIntegrableAt F f I := Iff.rfl

/-- The `F`-integral `∫ f dF` of `f : [a, b] → ℝ`. -/
noncomputable def filterIntegral (F : Filter (TaggedPartition a b)) (f : Set.Icc a b → ℝ) : ℝ :=
  Filter.limUnder F (riemannSum f)

/-- Uniqueness of the `F`-integral when `F` is a proper filter (`∅ ∉ F`). -/
theorem FilterIntegrableAt.unique {F : Filter (TaggedPartition a b)} [F.NeBot]
    {f : Set.Icc a b → ℝ} {I₁ I₂ : ℝ}
    (h₁ : FilterIntegrableAt F f I₁) (h₂ : FilterIntegrableAt F f I₂) : I₁ = I₂ :=
  tendsto_nhds_unique h₁ h₂

/-- When `FilterIntegrableAt F f I` holds for a proper filter `F`, `filterIntegral F f = I`. -/
theorem FilterIntegrableAt.filterIntegral_eq {F : Filter (TaggedPartition a b)} [F.NeBot]
    {f : Set.Icc a b → ℝ} {I : ℝ} (hI : FilterIntegrableAt F f I) :
    filterIntegral F f = I :=
  Filter.Tendsto.limUnder_eq hI

/-- Every `F`-integrable function converges to `filterIntegral F f` along `F`. -/
theorem FilterIntegrable.filterIntegrableAt_filterIntegral
    {F : Filter (TaggedPartition a b)} {f : Set.Icc a b → ℝ} (hf : FilterIntegrable F f) :
    FilterIntegrableAt F f (filterIntegral F f) :=
  tendsto_nhds_limUnder hf

end Definitions

section RiemannFilter

/-- The set `P_{<δ} = {(Π, T) ∈ TP[a, b] : d(Π) < δ}` of tagged partitions with mesh `< δ`. -/
def meshBall (a b δ : ℝ) : Set (TaggedPartition a b) :=
  {p | p.diam < δ}

theorem meshBall_def (a b δ : ℝ) : meshBall a b δ = {p | p.diam < δ} := rfl

@[simp]
theorem mem_meshBall {a b δ : ℝ} {p : TaggedPartition a b} :
    p ∈ meshBall a b δ ↔ p.diam < δ := Iff.rfl

/-- For `a < b` and `δ > 0`, `P_{<δ}` is nonempty (witnessed by a fine uniform partition). -/
theorem meshBall_nonempty {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ) :
    (meshBall a b δ).Nonempty := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((b - a) / δ)
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
    subst hm0
    have hnonneg : 0 ≤ (b - a) / δ := div_nonneg (sub_pos.mpr hab).le hδ.le
    linarith [show ((0 : ℕ) : ℝ) = 0 by simp]
  refine ⟨uniformPartition hab m hm_pos, ?_⟩
  rw [mem_meshBall, uniformPartition_diam]
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  rw [div_lt_iff₀ hm_real]
  rw [div_lt_iff₀ hδ] at hm
  linarith [mul_comm (m : ℝ) δ]

/-- The Riemann mesh filter base `B_{<δ} = {P_{<δ} : δ > 0}` on `TP[a, b]`. -/
def riemannFilterBasis {a b : ℝ} (_hab : a < b) : FilterBasis (TaggedPartition a b) where
  sets := {S | ∃ δ : ℝ, 0 < δ ∧ S = meshBall a b δ}
  nonempty := ⟨meshBall a b 1, 1, zero_lt_one, rfl⟩
  inter_sets := by
    rintro _ _ ⟨δ₁, hδ₁, rfl⟩ ⟨δ₂, hδ₂, rfl⟩
    refine ⟨meshBall a b (min δ₁ δ₂), ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, rfl⟩, ?_⟩
    intro p hp
    rw [mem_meshBall] at hp
    exact ⟨lt_of_lt_of_le hp (min_le_left δ₁ δ₂), lt_of_lt_of_le hp (min_le_right δ₁ δ₂)⟩

/-- The Riemann filter `F_{<δ}` on `TP[a, b]` generated by `{P_{<δ} : δ > 0}`. -/
def riemannFilter {a b : ℝ} (hab : a < b) : Filter (TaggedPartition a b) :=
  (riemannFilterBasis hab).filter

/-- Membership characterization for the Riemann filter `F_{<δ}`. -/
theorem mem_riemannFilter_iff {a b : ℝ} (hab : a < b) {S : Set (TaggedPartition a b)} :
    S ∈ riemannFilter hab ↔ ∃ δ : ℝ, 0 < δ ∧ meshBall a b δ ⊆ S := by
  rw [riemannFilter, FilterBasis.mem_filter_iff]
  constructor
  · rintro ⟨_, ⟨δ, hδ, rfl⟩, hsub⟩
    exact ⟨δ, hδ, hsub⟩
  · rintro ⟨δ, hδ, hsub⟩
    exact ⟨meshBall a b δ, ⟨δ, hδ, rfl⟩, hsub⟩

/-- `meshBall a b δ` belongs to `riemannFilter hab` for every `δ > 0`. -/
theorem meshBall_mem_riemannFilter {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ) :
    meshBall a b δ ∈ riemannFilter hab :=
  (mem_riemannFilter_iff hab).mpr ⟨δ, hδ, Set.Subset.rfl⟩

/-- The Riemann filter `F_{<δ}` is a proper filter (`∅ ∉ F_{<δ}`). -/
instance riemannFilter_neBot {a b : ℝ} (hab : a < b) : (riemannFilter hab).NeBot := by
  rw [Filter.neBot_iff]
  intro hbot
  have hempty : (∅ : Set (TaggedPartition a b)) ∈ riemannFilter hab := by
    rw [hbot]
    trivial
  obtain ⟨δ, hδ, hsub⟩ := (mem_riemannFilter_iff hab).mp hempty
  obtain ⟨p, hp⟩ := meshBall_nonempty hab hδ
  exact hsub hp

end RiemannFilter

section Boundedness

/-- A function `f : X → ℝ` is `F`-bounded if there exist `C > 0` and `A ∈ F` such that
`|f(t)| < C` for every `t ∈ A`. -/
def FilterBounded {X : Type*} (F : Filter X) (f : X → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ A ∈ F, ∀ t ∈ A, |f t| < C

theorem filterBounded_def {X : Type*} (F : Filter X) (f : X → ℝ) :
    FilterBounded F f ↔ ∃ C : ℝ, 0 < C ∧ ∃ A ∈ F, ∀ t ∈ A, |f t| < C := Iff.rfl

/-- Any real-valued function having a finite limit along a filter `F` is `F`-bounded. -/
theorem filterBounded_of_tendsto {X : Type*} {F : Filter X} {f : X → ℝ} {I : ℝ}
    (h : Filter.Tendsto f F (nhds I)) : FilterBounded F f := by
  refine ⟨|I| + 1, by positivity, ?_⟩
  have hA : {t | dist (f t) I < 1} ∈ F := Metric.tendsto_nhds.mp h 1 zero_lt_one
  refine ⟨{t | dist (f t) I < 1}, hA, fun t ht ↦ ?_⟩
  change dist (f t) I < 1 at ht
  rw [Real.dist_eq] at ht
  have htri : |f t| - |I| ≤ |f t - I| := abs_sub_abs_le_abs_sub (f t) I
  linarith

/-- If `f` is `F`-integrable, then its Riemann sum `S(f, Π, T)` is `F`-bounded. -/
theorem FilterIntegrable.riemannSum_filterBounded {a b : ℝ}
    {F : Filter (TaggedPartition a b)} {f : Set.Icc a b → ℝ} (hf : FilterIntegrable F f) :
    FilterBounded F (riemannSum f) := by
  obtain ⟨I, hI⟩ := hf
  exact filterBounded_of_tendsto hI

private noncomputable def replaceSingleTag {a b : ℝ} (hab : a < b) (m : ℕ) (hm : 0 < m)
    (k₀ : Fin m) (t : Set.Icc a b)
    (ht : (t : ℝ) ∈ Set.Icc ((uniformPartition hab m hm).pts k₀.castSucc)
      ((uniformPartition hab m hm).pts k₀.succ)) : TaggedPartition a b where
  n := m
  hn := hm
  pts := (uniformPartition hab m hm).pts
  pts_zero := (uniformPartition hab m hm).pts_zero
  pts_last := (uniformPartition hab m hm).pts_last
  pts_strictMono := (uniformPartition hab m hm).pts_strictMono
  tags k := if k = k₀ then t else (uniformPartition hab m hm).tags k
  tags_mem k := by
    by_cases hk : k = k₀
    · subst hk
      simpa using ht
    · simp only [hk, ↓reduceIte]
      exact (uniformPartition hab m hm).tags_mem k
  tags_strictMono := by
    intro i j hij
    have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hba : 0 < b - a := sub_pos.mpr hab
    by_cases hi : i = k₀
    · subst hi
      have hj : j ≠ i := hij.ne'
      simp only [↓reduceIte, hj]
      rw [Subtype.mk_lt_mk]
      have h_upper : (t : ℝ) ≤ (uniformPartition hab m hm).pts i.succ := ht.2
      have h_mid : (uniformPartition hab m hm).pts i.succ <
          ((uniformPartition hab m hm).tags j : ℝ) := by
        have hij1 : (i : ℝ) + 1 ≤ (j : ℝ) := by
          have : (i : ℕ) + 1 ≤ (j : ℕ) := hij
          exact_mod_cast this
        rw [uniformPartition_pts, uniformPartition_tags]
        simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
        have hstep : (b - a) * ((i : ℝ) + 1) / m < (b - a) * ((j : ℝ) + 1 / 2) / m := by
          apply div_lt_div_of_pos_right _ hm'
          exact mul_lt_mul_of_pos_left (by linarith) hba
        linarith
      exact lt_of_le_of_lt h_upper h_mid
    · by_cases hj : j = k₀
      · subst hj
        simp only [hi, ↓reduceIte]
        rw [Subtype.mk_lt_mk]
        have h_lower : (uniformPartition hab m hm).pts j.castSucc ≤ (t : ℝ) := ht.1
        have h_mid : ((uniformPartition hab m hm).tags i : ℝ) <
            (uniformPartition hab m hm).pts j.castSucc := by
          have hij1 : (i : ℝ) + 1 ≤ (j : ℝ) := by
            have : (i : ℕ) + 1 ≤ (j : ℕ) := hij
            exact_mod_cast this
          rw [uniformPartition_tags, uniformPartition_pts]
          simp only [Fin.val_castSucc]
          have hstep : (b - a) * ((i : ℝ) + 1 / 2) / m < (b - a) * (j : ℝ) / m := by
            apply div_lt_div_of_pos_right _ hm'
            exact mul_lt_mul_of_pos_left (by linarith) hba
          linarith
        exact lt_of_lt_of_le h_mid h_lower
      · simp only [hi, hj, ↓reduceIte]
        exact (uniformPartition hab m hm).tags_strictMono hij

private theorem exists_uniform_subinterval {a b : ℝ} (hab : a < b) (m : ℕ) (hm : 0 < m)
    (t : Set.Icc a b) :
    ∃ k₀ : Fin m, (t : ℝ) ∈ Set.Icc ((uniformPartition hab m hm).pts k₀.castSucc)
      ((uniformPartition hab m hm).pts k₀.succ) := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have h_exists : ∃ k : ℕ, k < m ∧ (t : ℝ) ≤ a + (b - a) * ((k + 1 : ℕ) : ℝ) / m := by
    refine ⟨m - 1, Nat.sub_lt hm Nat.one_pos, ?_⟩
    have hm1 : ((m - 1 + 1 : ℕ) : ℝ) = (m : ℝ) := by
      have : m - 1 + 1 = m := Nat.sub_add_cancel hm
      exact_mod_cast this
    rw [hm1, mul_div_cancel_right₀ _ hm', add_sub_cancel]
    exact t.2.2
  set k := Nat.find h_exists
  have hk_spec := Nat.find_spec h_exists
  refine ⟨⟨k, hk_spec.1⟩, ?_, ?_⟩
  · by_cases hk0 : k = 0
    · rw [uniformPartition_pts]
      simp [hk0, t.2.1]
    · have hk_pred : ¬ (k - 1 < m ∧ (t : ℝ) ≤ a + (b - a) * ((k - 1 + 1 : ℕ) : ℝ) / m) :=
        Nat.find_min h_exists (Nat.sub_lt (Nat.pos_of_ne_zero hk0) Nat.one_pos)
      have hlt_m : k - 1 < m := by omega
      have hnot_le : ¬ ((t : ℝ) ≤ a + (b - a) * ((k - 1 + 1 : ℕ) : ℝ) / m) :=
        fun hle ↦ hk_pred ⟨hlt_m, hle⟩
      have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)
      rw [uniformPartition_pts]
      simp only [Fin.val_castSucc]
      rw [← hk_eq]
      exact le_of_not_ge hnot_le
  · rw [uniformPartition_pts]
    simpa [Fin.val_succ, k] using hk_spec.2

/-- If `f : [a, b] → ℝ` is Riemann-integrable (integrable with respect to `F_{<δ}`), then `f` is
uniformly bounded on `[a, b]`. -/
theorem bounded_of_riemannFilterIntegrable {a b : ℝ} (hab : a < b)
    {f : Set.Icc a b → ℝ} (hf : FilterIntegrable (riemannFilter hab) f) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : Set.Icc a b, |f t| ≤ C := by
  obtain ⟨I, hI⟩ := hf
  have hmem : {p | dist (riemannSum f p) I < 1} ∈ riemannFilter hab :=
    Metric.tendsto_nhds.mp hI 1 zero_lt_one
  obtain ⟨δ, hδ, hsub⟩ := (mem_riemannFilter_iff hab).mp hmem
  obtain ⟨m, hm_gt⟩ := exists_nat_gt ((b - a) / δ)
  have hm : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
    subst hm0
    have hnonneg : 0 ≤ (b - a) / δ := div_nonneg (sub_pos.mpr hab).le hδ.le
    linarith [show ((0 : ℕ) : ℝ) = 0 by simp]
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  set Δ : ℝ := (b - a) / m
  have hΔ_pos : 0 < Δ := div_pos (sub_pos.mpr hab) hm'
  have hΔ_lt : Δ < δ := by
    dsimp [Δ]
    rw [div_lt_iff₀ hm']
    rw [div_lt_iff₀ hδ] at hm_gt
    linarith [mul_comm (m : ℝ) δ]
  let p₀ := uniformPartition hab m hm
  have hp₀_ball : p₀ ∈ meshBall a b δ := by
    rw [mem_meshBall, uniformPartition_diam]
    exact hΔ_lt
  have hp₀_close : |riemannSum f p₀ - I| < 1 := by
    simpa [Real.dist_eq] using hsub hp₀_ball
  let M₀ : ℝ := Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun k ↦ |f (p₀.tags k)|
  refine ⟨M₀ + 2 / Δ + 1, by
    have hM₀ : 0 ≤ M₀ :=
      le_trans (abs_nonneg _) (Finset.le_sup' (fun k ↦ |f (p₀.tags k)|) (Finset.mem_univ ⟨0, hm⟩))
    positivity, ?_⟩
  intro t
  obtain ⟨k₀, ht⟩ := exists_uniform_subinterval hab m hm t
  let pt := replaceSingleTag hab m hm k₀ t ht
  have hpt_sub : ∀ k : Fin m, pt.subLength k = Δ := fun k ↦
    uniformPartition_subLength hab m hm k
  have hpt_diam : pt.diam = Δ := by
    refine le_antisymm ?_ ?_
    · rw [TaggedPartition.diam_def]
      exact Finset.sup'_le _ _ fun k _ ↦ (hpt_sub k).le
    · rw [← hpt_sub ⟨0, hm⟩]
      exact pt.subLength_le_diam ⟨0, hm⟩
  have hpt_close : |riemannSum f pt - I| < 1 := by
    have hpt_ball : pt ∈ meshBall a b δ := by
      rw [mem_meshBall, hpt_diam]
      exact hΔ_lt
    simpa [Real.dist_eq] using hsub hpt_ball
  have hdiff_sum : riemannSum f pt - riemannSum f p₀ = Δ * (f t - f (p₀.tags k₀)) := by
    change (∑ k : Fin m, pt.subLength k * f (pt.tags k)) -
      (∑ k : Fin m, (uniformPartition hab m hm).subLength k *
        f ((uniformPartition hab m hm).tags k)) =
      Δ * (f t - f ((uniformPartition hab m hm).tags k₀))
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ k : Fin m,
        pt.subLength k * f (pt.tags k) -
          (uniformPartition hab m hm).subLength k * f ((uniformPartition hab m hm).tags k) =
          if k = k₀ then Δ * (f t - f ((uniformPartition hab m hm).tags k₀)) else 0 := by
      intro k
      rw [hpt_sub k, uniformPartition_subLength hab m hm k]
      by_cases hk : k = k₀
      · subst hk
        simp [pt, replaceSingleTag, Δ, mul_sub]
      · simp [hk, pt, replaceSingleTag, Δ]
    rw [Finset.sum_congr rfl (fun k _ ↦ hterm k)]
    simp
  have hdiff_lt : |riemannSum f pt - riemannSum f p₀| < 2 := by
    calc
      |riemannSum f pt - riemannSum f p₀| = |(riemannSum f pt - I) - (riemannSum f p₀ - I)| := by
        ring_nf
      _ ≤ |riemannSum f pt - I| + |riemannSum f p₀ - I| := abs_sub _ _
      _ < 1 + 1 := add_lt_add hpt_close hp₀_close
      _ = 2 := by norm_num
  rw [hdiff_sum, abs_mul, abs_of_pos hΔ_pos] at hdiff_lt
  have hft_diff : |f t - f (p₀.tags k₀)| < 2 / Δ := by
    rw [lt_div_iff₀ hΔ_pos]
    linarith [mul_comm Δ |f t - f (p₀.tags k₀)|]
  have hfk₀ : |f (p₀.tags k₀)| ≤ M₀ :=
    Finset.le_sup' (fun k ↦ |f (p₀.tags k)|) (Finset.mem_univ k₀)
  calc
    |f t| = |(f t - f (p₀.tags k₀)) + f (p₀.tags k₀)| := by ring_nf
    _ ≤ |f t - f (p₀.tags k₀)| + |f (p₀.tags k₀)| := abs_add_le _ _
    _ ≤ 2 / Δ + M₀ := by linarith
    _ ≤ M₀ + 2 / Δ + 1 := by linarith

/-- If every `A ∈ F` contains a `B ∈ F_{<δ}` and `f` is `F`-integrable, then `f` is strictly
bounded on `[a, b]`. -/
theorem bounded_of_filterIntegrable_of_le_riemannFilter {a b : ℝ} (hab : a < b)
    {F : Filter (TaggedPartition a b)}
    (hF : ∀ A ∈ F, ∃ B ∈ riemannFilter hab, B ⊆ A)
    {f : Set.Icc a b → ℝ} (hf : FilterIntegrable F f) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : Set.Icc a b, |f t| < C := by
  have hle : riemannFilter hab ≤ F := by
    intro A hA
    obtain ⟨B, hB, hsub⟩ := hF A hA
    exact Filter.mem_of_superset hB hsub
  obtain ⟨I, hI⟩ := hf
  obtain ⟨C, hC, hbdd⟩ := bounded_of_riemannFilterIntegrable hab ⟨I, hI.mono_left hle⟩
  exact ⟨C + 1, by linarith, fun t ↦ lt_of_le_of_lt (hbdd t) (by linarith)⟩

end Boundedness

section Linearity

/-- Additivity of limits along a filter on a non-empty type. -/
theorem tendsto_add_of_filter {X : Type*} {F : Filter X} {f g : X → ℝ} {x y : ℝ}
    (hf : Filter.Tendsto f F (nhds x)) (hg : Filter.Tendsto g F (nhds y)) :
    Filter.Tendsto (fun t ↦ f t + g t) F (nhds (x + y)) :=
  Filter.Tendsto.add hf hg

/-- Scalar multiplication of limits along a filter on a non-empty type. -/
theorem tendsto_const_mul_of_filter {X : Type*} {F : Filter X} {f : X → ℝ} {x : ℝ}
    (α : ℝ) (hf : Filter.Tendsto f F (nhds x)) :
    Filter.Tendsto (fun t ↦ α * f t) F (nhds (α * x)) :=
  Filter.Tendsto.const_mul α hf

/-- Linearity of `FilterIntegrableAt`: if `f` and `g` have `F`-integrals `I` and `J`, then
`α • f + β • g` has `F`-integral `α * I + β * J`. -/
theorem FilterIntegrableAt.linear_comb {a b : ℝ} {F : Filter (TaggedPartition a b)}
    {f g : Set.Icc a b → ℝ} {I J : ℝ} (α β : ℝ)
    (hf : FilterIntegrableAt F f I) (hg : FilterIntegrableAt F g J) :
    FilterIntegrableAt F (fun t ↦ α * f t + β * g t) (α * I + β * J) := by
  have hsum :
      riemannSum (fun t ↦ α * f t + β * g t) =
        fun p ↦ α * riemannSum f p + β * riemannSum g p := by
    ext p
    simp only [← smul_eq_mul, riemannSum_add, riemannSum_smul]
  rw [filterIntegrableAt_def, hsum]
  exact tendsto_add_of_filter (tendsto_const_mul_of_filter α hf) (tendsto_const_mul_of_filter β hg)

/-- Linearity of `FilterIntegrable` (`Theorem add_mult`). -/
theorem FilterIntegrable.linear_comb {a b : ℝ} {F : Filter (TaggedPartition a b)}
    {f g : Set.Icc a b → ℝ} (α β : ℝ)
    (hf : FilterIntegrable F f) (hg : FilterIntegrable F g) :
    FilterIntegrable F (fun t ↦ α * f t + β * g t) := by
  obtain ⟨I, hI⟩ := hf
  obtain ⟨J, hJ⟩ := hg
  exact ⟨α * I + β * J, hI.linear_comb α β hJ⟩

/-- Linearity of the `F`-integral value for a proper filter `F`. -/
theorem filterIntegral_linear_comb {a b : ℝ} {F : Filter (TaggedPartition a b)} [F.NeBot]
    {f g : Set.Icc a b → ℝ} (α β : ℝ)
    (hf : FilterIntegrable F f) (hg : FilterIntegrable F g) :
    filterIntegral F (fun t ↦ α * f t + β * g t) =
      α * filterIntegral F f + β * filterIntegral F g := by
  have hI := hf.filterIntegrableAt_filterIntegral
  have hJ := hg.filterIntegrableAt_filterIntegral
  exact (hI.linear_comb α β hJ).filterIntegral_eq

end Linearity

end Papers.arxiv_2309_10879
