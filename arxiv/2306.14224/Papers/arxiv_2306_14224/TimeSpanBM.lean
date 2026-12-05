module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Stettner, "Long run stochastic
   control problems with general discounting", arXiv:2306.14224,
   https://arxiv.org/abs/2306.14224. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14224.SpanBanach

/-!
# Quotient Banach Space `TimeSpanBM` ($B_{sp}$)

Quotient Banach space $B_{sp} = B(\mathbb{N} \times E) / {\sim}$ of bounded Borel measurable
time-dependent functions modulo time-slice additive constants under the span norm, used in
Corollary `\ref{cor2}` and Proposition `\ref{prop4}` of Łukasz Stettner, *Long run stochastic
control problems with general discounting* (`arXiv:2306.14224`).

## Main declarations

- `Papers.«arxiv-2306.14224».TimeSpanBM`: Banach space $B_{sp}$ of bounded measurable time
  sequences normalized at `Classical.arbitrary E` and normed by
  $\||w\|| = \sup_{i \in \mathbb{N}} \|w(i, \cdot)\|_{sp}$.

## Source correspondence

Corresponds to `Ge.tex` (`arXiv:2306.14224`, Section 2 lines
257–278 and Section 3 lines 555–575).

## Formalization notes

None in this module.
-/

@[expose] public section

noncomputable section

open Filter Finset Function MeasurableSpace MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2306_14224

namespace BoundedMeasurable

variable {E : Type*} [MeasurableSpace E]

@[simp]
lemma const_apply (c : ℝ) (x : E) : const E c x = c := rfl

@[simp]
lemma zero_apply (x : E) : (0 : BoundedMeasurable E) x = 0 := rfl

@[simp]
lemma add_apply (f g : BoundedMeasurable E) (x : E) : (f + g) x = f x + g x := rfl

@[simp]
lemma neg_apply (f : BoundedMeasurable E) (x : E) : (-f) x = -f x := rfl

@[simp]
lemma sub_apply (f g : BoundedMeasurable E) (x : E) : (f - g) x = f x - g x := by
  rw [sub_eq_add_neg, add_apply, neg_apply, sub_eq_add_neg]

@[simp]
lemma smul_apply (c : ℝ) (f : BoundedMeasurable E) (x : E) : (c • f) x = c * f x := rfl

end BoundedMeasurable

/-- Quotient Banach space $B_{sp} = B(\mathbb{N} \times E) / {\sim}$ of bounded Borel measurable
time-dependent functions modulo time-slice additive constants, realized via representatives
vanishing at `Classical.arbitrary E` and normed by
$\||w\|| = \sup_{i \in \mathbb{N}} \|w(i, \cdot)\|_{sp}$. -/
structure TimeSpanBM (E : Type*) [MeasurableSpace E] [Nonempty E] where
  /-- Canonical sequence of measurable time-slice representatives vanishing at
  `Classical.arbitrary E`. -/
  toSeq : ℕ → BoundedMeasurable E
  zero_at_base : ∀ i, toSeq i (Classical.arbitrary E) = 0
  bdd_span : BddAbove (Set.range fun i ↦ rawSpan (toSeq i))

section QuotientBanachBM

variable {E : Type*} [MeasurableSpace E] [Nonempty E]

namespace TimeSpanBM

@[ext]
lemma ext {w₁ w₂ : TimeSpanBM E} (h : ∀ i, w₁.toSeq i = w₂.toSeq i) : w₁ = w₂ := by
  cases w₁; cases w₂; simp only [mk.injEq]; exact funext h

/-- Project any bounded-span sequence $(f_i)_{i \in \mathbb{N}} \subset B(E)$ onto its
canonical representative in `TimeSpanBM E`. -/
def ofSeq (f : ℕ → BoundedMeasurable E) (hf : BddAbove (Set.range fun i ↦ rawSpan (f i))) :
    TimeSpanBM E where
  toSeq i := f i - BoundedMeasurable.const E (f i (Classical.arbitrary E))
  zero_at_base i := by simp
  bdd_span := by
    obtain ⟨M, hM⟩ := hf
    refine ⟨M, ?_⟩
    rintro _ ⟨i, rfl⟩
    dsimp only
    have hsp := rawSpan_sub_const_right (f i).bddAbove_range
      (f i).bddBelow_range (f i (Classical.arbitrary E))
    have hfun : ((f i - BoundedMeasurable.const E (f i (Classical.arbitrary E)) :
        BoundedMeasurable E) : E → ℝ) = fun x ↦ f i x - f i (Classical.arbitrary E) := by
      ext x; simp
    rw [hfun, hsp]
    exact hM ⟨i, rfl⟩

@[simp]
lemma ofSeq_toSeq (f : ℕ → BoundedMeasurable E) (hf : BddAbove (Set.range fun i ↦ rawSpan (f i)))
    (i : ℕ) :
    (ofSeq f hf).toSeq i = f i - BoundedMeasurable.const E (f i (Classical.arbitrary E)) := rfl

/-- Span norm $\||w\|| = \sup_{i \in \mathbb{N}} \|w(i, \cdot)\|_{sp}$ on `TimeSpanBM E`. -/
def spanSupNorm (w : TimeSpanBM E) : ℝ := ⨆ i : ℕ, rawSpan (w.toSeq i)

lemma spanSupNorm_nonneg (w : TimeSpanBM E) : 0 ≤ w.spanSupNorm :=
  (rawSpan_nonneg (w.toSeq 0).bddAbove_range (w.toSeq 0).bddBelow_range).trans
    (le_ciSup w.bdd_span 0)

lemma rawSpan_le_spanSupNorm (w : TimeSpanBM E) (i : ℕ) :
    rawSpan (w.toSeq i) ≤ w.spanSupNorm :=
  le_ciSup w.bdd_span i

lemma supNorm_toSeq_le_spanSupNorm (w : TimeSpanBM E) (i : ℕ) :
    (w.toSeq i).supNorm ≤ w.spanSupNorm := by
  refine (w.toSeq i).supNorm_le_of_abs_le w.spanSupNorm_nonneg fun x ↦ ?_
  have h1 := abs_sub_le_rawSpan (w.toSeq i).bddAbove_range (w.toSeq i).bddBelow_range
    x (Classical.arbitrary E)
  rw [w.zero_at_base i, sub_zero] at h1
  exact h1.trans (w.rawSpan_le_spanSupNorm i)

lemma spanSupNorm_le_of_forall_rawSpan_le (w : TimeSpanBM E) {C : ℝ}
    (h : ∀ i, rawSpan (w.toSeq i) ≤ C) : w.spanSupNorm ≤ C :=
  ciSup_le h

instance : Zero (TimeSpanBM E) where
  zero := {
    toSeq := fun _ ↦ 0
    zero_at_base := fun _ ↦ rfl
    bdd_span := ⟨0, by
      rintro _ ⟨i, rfl⟩
      change rawSpan (0 : E → ℝ) ≤ 0
      simp [rawSpan_def]⟩ }

instance : Add (TimeSpanBM E) where
  add w₁ w₂ := {
    toSeq := fun i ↦ w₁.toSeq i + w₂.toSeq i
    zero_at_base := fun i ↦ by simp [w₁.zero_at_base i, w₂.zero_at_base i]
    bdd_span := ⟨w₁.spanSupNorm + w₂.spanSupNorm, by
      rintro _ ⟨i, rfl⟩
      dsimp only
      have hfun : ((w₁.toSeq i + w₂.toSeq i : BoundedMeasurable E) : E → ℝ) =
          (w₁.toSeq i : E → ℝ) + (w₂.toSeq i : E → ℝ) := by ext x; simp
      rw [hfun]
      exact (rawSpan_add_le (w₁.toSeq i).bddAbove_range (w₁.toSeq i).bddBelow_range
        (w₂.toSeq i).bddAbove_range (w₂.toSeq i).bddBelow_range).trans
        (add_le_add (w₁.rawSpan_le_spanSupNorm i) (w₂.rawSpan_le_spanSupNorm i))⟩ }

instance : Neg (TimeSpanBM E) where
  neg w := {
    toSeq := fun i ↦ -w.toSeq i
    zero_at_base := fun i ↦ by simp [w.zero_at_base i]
    bdd_span := ⟨w.spanSupNorm, by
      rintro _ ⟨i, rfl⟩
      dsimp only
      have hfun : ((-w.toSeq i : BoundedMeasurable E) : E → ℝ) = -(w.toSeq i : E → ℝ) := by
        ext x; simp
      rw [hfun, rawSpan_neg (w.toSeq i).bddAbove_range (w.toSeq i).bddBelow_range]
      exact w.rawSpan_le_spanSupNorm i⟩ }

instance : SMul ℝ (TimeSpanBM E) where
  smul c w := {
    toSeq := fun i ↦ c • w.toSeq i
    zero_at_base := fun i ↦ by simp [w.zero_at_base i]
    bdd_span := ⟨|c| * w.spanSupNorm, by
      rintro _ ⟨i, rfl⟩
      dsimp only
      have hfun : ((c • w.toSeq i : BoundedMeasurable E) : E → ℝ) = c • (w.toSeq i : E → ℝ) := by
        ext x; simp
      rw [hfun, rawSpan_smul c (w.toSeq i).bddAbove_range (w.toSeq i).bddBelow_range]
      exact mul_le_mul_of_nonneg_left (w.rawSpan_le_spanSupNorm i) (abs_nonneg c)⟩ }

instance : Sub (TimeSpanBM E) where
  sub w₁ w₂ := w₁ + (-w₂)

@[simp] lemma zero_toSeq (i : ℕ) : (0 : TimeSpanBM E).toSeq i = 0 := rfl
@[simp] lemma add_toSeq (w₁ w₂ : TimeSpanBM E) (i : ℕ) :
    (w₁ + w₂).toSeq i = w₁.toSeq i + w₂.toSeq i := rfl
@[simp] lemma neg_toSeq (w : TimeSpanBM E) (i : ℕ) : (-w).toSeq i = -w.toSeq i := rfl
@[simp] lemma sub_toSeq (w₁ w₂ : TimeSpanBM E) (i : ℕ) :
    (w₁ - w₂).toSeq i = w₁.toSeq i - w₂.toSeq i := sub_eq_add_neg _ _
@[simp] lemma smul_toSeq (c : ℝ) (w : TimeSpanBM E) (i : ℕ) :
    (c • w).toSeq i = c • w.toSeq i := rfl

instance : Norm (TimeSpanBM E) where norm := spanSupNorm

lemma norm_def (w : TimeSpanBM E) : ‖w‖ = w.spanSupNorm := rfl

instance : NormedAddCommGroup (TimeSpanBM E) where
  add_assoc a b c := by ext i x; simp [add_assoc]
  zero_add a := by ext i x; simp
  add_zero a := by ext i x; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext i x; simp
  add_comm a b := by ext i x; simp [add_comm]
  sub_eq_add_neg _ _ := rfl
  dist w₁ w₂ := (w₁ - w₂).spanSupNorm
  dist_eq w₁ w₂ := by
    have hneg : -w₁ + w₂ = -(w₁ - w₂) := by
      ext i x; simp; ring
    change (w₁ - w₂).spanSupNorm = (-w₁ + w₂).spanSupNorm
    rw [hneg]
    simp only [spanSupNorm]; congr 1; ext i
    have hfun : ((-(w₁ - w₂)).toSeq i : E → ℝ) = -((w₁ - w₂).toSeq i : E → ℝ) := by
      ext x; simp
    rw [hfun]
    exact (rawSpan_neg ((w₁ - w₂).toSeq i).bddAbove_range
      ((w₁ - w₂).toSeq i).bddBelow_range).symm
  dist_self w := by
    have hsub : w - w = 0 := by ext i x; simp
    rw [hsub]
    exact le_antisymm (spanSupNorm_le_of_forall_rawSpan_le 0 fun _ ↦ by
        change rawSpan (0 : E → ℝ) ≤ 0
        simp [rawSpan_def])
      (spanSupNorm_nonneg 0)
  dist_comm w₁ w₂ := by
    have hneg : w₁ - w₂ = -(w₂ - w₁) := by
      ext i x; simp
    rw [hneg]
    simp only [spanSupNorm]; congr 1; ext i
    have hfun : ((-(w₂ - w₁)).toSeq i : E → ℝ) = -((w₂ - w₁).toSeq i : E → ℝ) := by
      ext x; simp
    rw [hfun]
    exact rawSpan_neg ((w₂ - w₁).toSeq i).bddAbove_range ((w₂ - w₁).toSeq i).bddBelow_range
  dist_triangle w₁ w₂ w₃ := by
    have hsplit : w₁ - w₃ = (w₁ - w₂) + (w₂ - w₃) := by
      ext i x; simp
    rw [hsplit]
    exact spanSupNorm_le_of_forall_rawSpan_le _ fun i ↦ by
      have hfun : (((w₁ - w₂) + (w₂ - w₃)).toSeq i : E → ℝ) =
          ((w₁ - w₂).toSeq i : E → ℝ) + ((w₂ - w₃).toSeq i : E → ℝ) := by ext x; simp
      rw [hfun]
      exact (rawSpan_add_le ((w₁ - w₂).toSeq i).bddAbove_range ((w₁ - w₂).toSeq i).bddBelow_range
        ((w₂ - w₃).toSeq i).bddAbove_range ((w₂ - w₃).toSeq i).bddBelow_range).trans
        (add_le_add ((w₁ - w₂).rawSpan_le_spanSupNorm i) ((w₂ - w₃).rawSpan_le_spanSupNorm i))
  edist_dist w₁ w₂ := (ENNReal.ofReal_eq_coe_nnreal (w₁ - w₂).spanSupNorm_nonneg).symm
  eq_of_dist_eq_zero {w₁ w₂} h0 := by
    have hsp : (w₁ - w₂).spanSupNorm = 0 := h0
    ext i x
    have hi := ((w₁ - w₂).supNorm_toSeq_le_spanSupNorm i).trans_eq hsp
    have hx := ((w₁ - w₂).toSeq i).abs_coe_le_supNorm x
    have hzero : ((w₁ - w₂).toSeq i) x = 0 :=
      abs_nonpos_iff.mp (hx.trans hi)
    simp only [sub_toSeq, BoundedMeasurable.sub_apply] at hzero
    exact sub_eq_zero.mp hzero

instance : NormedSpace ℝ (TimeSpanBM E) where
  one_smul a := by ext i x; simp
  mul_smul c d a := by ext i x; simp [mul_assoc]
  smul_zero c := by ext i x; simp
  smul_add c a b := by ext i x; simp
  add_smul c d a := by ext i x; simp [add_mul]
  zero_smul a := by ext i x; simp
  norm_smul_le c w := by
    refine spanSupNorm_le_of_forall_rawSpan_le (c • w) fun i ↦ ?_
    have hfun : ((c • w).toSeq i : E → ℝ) = c • (w.toSeq i : E → ℝ) := by ext x; simp
    rw [hfun, rawSpan_smul c (w.toSeq i).bddAbove_range (w.toSeq i).bddBelow_range,
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (w.rawSpan_le_spanSupNorm i) (abs_nonneg c)

instance : CompleteSpace (TimeSpanBM E) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  rw [Metric.cauchySeq_iff] at hu
  have hu_ix : ∀ (i : ℕ) (x : E), CauchySeq (fun n ↦ (u n).toSeq i x) := by
    intro i x
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 := ((u m - u n).toSeq i).abs_coe_le_supNorm x
    have h2 := (u m - u n).supNorm_toSeq_le_spanSupNorm i
    simp only [sub_toSeq, BoundedMeasurable.sub_apply] at h1
    exact (h1.trans h2).trans_lt (hN m hm n hn)
  have hex_ix : ∀ (i : ℕ) (x : E), ∃ r : ℝ, Tendsto (fun n ↦ (u n).toSeq i x) atTop (𝓝 r) :=
    fun i x ↦ cauchySeq_tendsto_of_complete (hu_ix i x)
  let limFn : ℕ → E → ℝ := fun i x ↦ (hex_ix i x).choose
  have hlim_ix : ∀ (i : ℕ) (x : E), Tendsto (fun n ↦ (u n).toSeq i x) atTop (𝓝 (limFn i x)) :=
    fun i x ↦ (hex_ix i x).choose_spec
  obtain ⟨N₀, hN₀⟩ := hu 1 zero_lt_one
  have hbound_lim : ∀ (i : ℕ) (x : E), |limFn i x| ≤ (u N₀).spanSupNorm + 1 := by
    intro i x
    refine le_of_tendsto_of_tendsto' ((hlim_ix i x).abs.comp (tendsto_add_atTop_nat N₀))
      tendsto_const_nhds fun m ↦ ?_
    dsimp only [Function.comp_def]
    have hd : (u (m + N₀) - u N₀).spanSupNorm ≤ 1 :=
      (hN₀ (m + N₀) (Nat.le_add_left N₀ m) N₀ le_rfl).le
    have h1 : |(u (m + N₀)).toSeq i x - (u N₀).toSeq i x| ≤ 1 :=
      (((u (m + N₀) - u N₀).toSeq i).abs_coe_le_supNorm x).trans
        (((u (m + N₀) - u N₀).supNorm_toSeq_le_spanSupNorm i).trans hd)
    have h2 : |(u N₀).toSeq i x| ≤ (u N₀).spanSupNorm :=
      (((u N₀).toSeq i).abs_coe_le_supNorm x).trans ((u N₀).supNorm_toSeq_le_spanSupNorm i)
    linarith [abs_sub_abs_le_abs_sub ((u (m + N₀)).toSeq i x) ((u N₀).toSeq i x)]
  let lim_i : ℕ → BoundedMeasurable E := fun i ↦ {
    toFun := limFn i
    measurable_toFun := measurable_of_tendsto_metrizable
      (fun n ↦ ((u n).toSeq i).measurable_toFun) (tendsto_pi_nhds.mpr (hlim_ix i))
    bdd_range := ⟨(u N₀).spanSupNorm + 1, hbound_lim i⟩ }
  have hbase : ∀ i : ℕ, lim_i i (Classical.arbitrary E) = 0 := by
    intro i
    have heval := hlim_ix i (Classical.arbitrary E)
    simp only [(u _).zero_at_base i] at heval
    exact tendsto_nhds_unique heval tendsto_const_nhds
  have hbdd_lim : BddAbove (Set.range fun i ↦ rawSpan (lim_i i)) := by
    refine ⟨2 * ((u N₀).spanSupNorm + 1), ?_⟩
    rintro _ ⟨i, rfl⟩
    exact rawSpan_le_two_mul_of_abs_le (hbound_lim i)
  let w : TimeSpanBM E := ⟨lim_i, hbase, hbdd_lim⟩
  refine ⟨w, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hu (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  change (u n - w).spanSupNorm < ε
  refine (spanSupNorm_le_of_forall_rawSpan_le (u n - w) fun i ↦ ?_).trans_lt (half_lt_self hε)
  refine rawSpan_le_of_forall_sub_le fun x y ↦ ?_
  have hpt : Tendsto (fun m ↦ ((u n).toSeq i x - (u m).toSeq i x) -
      ((u n).toSeq i y - (u m).toSeq i y)) atTop
      (𝓝 (((u n).toSeq i x - lim_i i x) - ((u n).toSeq i y - lim_i i y))) :=
    (tendsto_const_nhds.sub (hlim_ix i x)).sub (tendsto_const_nhds.sub (hlim_ix i y))
  refine le_of_tendsto_of_tendsto' (hpt.comp (tendsto_add_atTop_nat N))
    tendsto_const_nhds fun m ↦ ?_
  dsimp only [Function.comp_def]
  have hd : (u n - u (m + N)).spanSupNorm ≤ ε / 2 :=
    (hN n hn (m + N) (Nat.le_add_left N m)).le
  have hsub := sub_le_rawSpan ((u n - u (m + N)).toSeq i).bddAbove_range
    ((u n - u (m + N)).toSeq i).bddBelow_range x y
  exact hsub.trans (((u n - u (m + N)).rawSpan_le_spanSupNorm i).trans hd)

end TimeSpanBM

end QuotientBanachBM

end Papers.arxiv_2306_14224
