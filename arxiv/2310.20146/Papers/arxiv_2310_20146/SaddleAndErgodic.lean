module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hui Ouyang, "A Note on the Convergence of
   the OGAProx", arXiv:2310.20146 (v1), https://arxiv.org/abs/2310.20146v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.SaddlePoint
public import Mathlib.Topology.Defs.Filter
public import TauCeti.Analysis.Convex.EffectiveDomain
public import TauCeti.Data.EReal.Operations

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Saddle-Point Setup and Ergodic Average Duality Bounds

Formalizes the global saddle-point characterization, weighted ergodic averages, convex-set and
boundedness transfer properties, and Fact 3.1 (the extended-real and real-valued ergodic duality
bounds and squeeze convergence to the saddle value) of `arXiv:2310.20146v1` in Lean with standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2310_20146.isSaddlePointOn_univ_iff_forall_le`: equivalence between
  `IsSaddlePointOn Set.univ Set.univ f xStar yStar` and the two-sided saddle-point inequality.
* `Papers.arxiv_2310_20146.ergodicAvg`, `Papers.arxiv_2310_20146.sum_weights_pos`,
  `Papers.arxiv_2310_20146.ergodicAvg_mem_of_convex`,
  `Papers.arxiv_2310_20146.norm_ergodicAvg_le`,
  `Papers.arxiv_2310_20146.isBounded_range_ergodicAvg`: weighted ergodic averages, positivity
  of cumulative weights, and transfer of convex-set membership and norm boundedness.
* `Papers.arxiv_2310_20146.ereal_ergodic_sub_saddle_le`,
  `Papers.arxiv_2310_20146.ereal_saddle_sub_ergodic_le`,
  `Papers.arxiv_2310_20146.toReal_ergodic_sub_saddle_le`,
  `Papers.arxiv_2310_20146.toReal_saddle_sub_ergodic_le`,
  `Papers.arxiv_2310_20146.tendsto_ergodic_saddle_ereal`,
  `Papers.arxiv_2310_20146.ereal_ergodic_sub_saddle_le_univ`,
  `Papers.arxiv_2310_20146.ereal_saddle_sub_ergodic_le_univ`,
  `Papers.arxiv_2310_20146.toReal_ergodic_sub_saddle_le_univ`,
  `Papers.arxiv_2310_20146.toReal_saddle_sub_ergodic_le_univ`,
  `Papers.arxiv_2310_20146.tendsto_ergodic_saddle_ereal_univ`: extended-real and `.toReal` ergodic
  duality bounds and squeeze convergence to the saddle value (on convex domains and on `Set.univ`).
* `Papers.arxiv_2310_20146.ergodic_sub_saddle_le_real`,
  `Papers.arxiv_2310_20146.saddle_sub_ergodic_le_real`,
  `Papers.arxiv_2310_20146.tendsto_ergodic_saddle_real`: real-valued specializations.

## Source correspondence

Read against `fconvergence.tex`:

* Section 1 (`\label{eq:saddle-point}`, lines 239–315): `isSaddlePointOn_univ_iff_forall_le`.
* Section 3, Fact 3.1 (`\label{fact:fxkykx*y*}`, lines 578–619):
  `ergodicAvg`, `ereal_ergodic_sub_saddle_le`, `ereal_saddle_sub_ergodic_le`,
  `toReal_ergodic_sub_saddle_le`, `toReal_saddle_sub_ergodic_le`,
  `tendsto_ergodic_saddle_ereal`, `ereal_ergodic_sub_saddle_le_univ`,
  `ereal_saddle_sub_ergodic_le_univ`, `toReal_ergodic_sub_saddle_le_univ`,
  `toReal_saddle_sub_ergodic_le_univ`, `tendsto_ergodic_saddle_ereal_univ`,
  `ergodic_sub_saddle_le_real`, `saddle_sub_ergodic_le_real`,
  `tendsto_ergodic_saddle_real`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped BigOperators

namespace Papers.arxiv_2310_20146

/-! ### 1. Global saddle-point characterization -/

/-- On `Set.univ × Set.univ`, `(xStar, yStar)` is a saddle point of `f` if and only if
`f xStar y ≤ f xStar yStar` and `f xStar yStar ≤ f x yStar` hold for all `(x, y)`. -/
theorem isSaddlePointOn_univ_iff_forall_le {E F β : Type*} [Preorder β] {f : E → F → β}
    {xStar : E} {yStar : F} :
    IsSaddlePointOn Set.univ Set.univ f xStar yStar ↔
      ∀ x y, f xStar y ≤ f xStar yStar ∧ f xStar yStar ≤ f x yStar := by
  unfold IsSaddlePointOn
  refine ⟨fun h x y ↦ ⟨h xStar (mem_univ _) y (mem_univ _), h x (mem_univ _) yStar (mem_univ _)⟩,
    fun h x _ y _ ↦ (h x y).1.trans (h x y).2⟩

/-! ### 2. Weighted ergodic averages and boundedness transfer -/

/-- Weighted ergodic average `(∑_{i < k} t_i)⁻¹ • ∑_{j < k} t_j • z (j + 1)` of shifted iterates
`z 1, …, z k`. -/
def ergodicAvg {E : Type*} [AddCommGroup E] [Module ℝ E] (t : ℕ → ℝ) (z : ℕ → E) (k : ℕ) : E :=
  (∑ i ∈ Finset.range k, t i)⁻¹ • ∑ j ∈ Finset.range k, t j • z (j + 1)

/-- Definitional unfolding of `ergodicAvg`. -/
theorem ergodicAvg_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (t : ℕ → ℝ) (z : ℕ → E) (k : ℕ) :
    ergodicAvg t z k =
      (∑ i ∈ Finset.range k, t i)⁻¹ • ∑ j ∈ Finset.range k, t j • z (j + 1) :=
  rfl

/-- At `k = 0`, `ergodicAvg t z 0 = 0`. -/
@[simp, grind =]
theorem ergodicAvg_zero {E : Type*} [AddCommGroup E] [Module ℝ E] (t : ℕ → ℝ) (z : ℕ → E) :
    ergodicAvg t z 0 = 0 := by
  simp [ergodicAvg]

/-- At `k = 1` with `t 0 ≠ 0`, `ergodicAvg t z 1 = z 1`. -/
@[simp]
theorem ergodicAvg_one {E : Type*} [AddCommGroup E] [Module ℝ E] {t : ℕ → ℝ} (ht0 : t 0 ≠ 0)
    (z : ℕ → E) : ergodicAvg t z 1 = z 1 := by
  simp [ergodicAvg, inv_smul_smul₀ ht0]

/-- For constant nonzero weights `t ≡ c` (`c ≠ 0`), `ergodicAvg` reduces to the uniform average
`(k : ℝ)⁻¹ • ∑_{j < k} z (j + 1)`. -/
@[simp]
theorem ergodicAvg_const {E : Type*} [AddCommGroup E] [Module ℝ E] {c : ℝ} (hc : c ≠ 0)
    (z : ℕ → E) (k : ℕ) :
    ergodicAvg (fun _ ↦ c) z k = (k : ℝ)⁻¹ • ∑ j ∈ Finset.range k, z (j + 1) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [ergodicAvg, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.smul_sum,
      smul_smul, show ((k : ℝ) * c)⁻¹ * c = (k : ℝ)⁻¹ by field_simp [hc]]

/-- Positivity of the cumulative weight `∑_{i < k} t_i` when `t ≥ 0`, `t 0 > 0`, and `0 < k`. -/
theorem sum_weights_pos {t : ℕ → ℝ} (ht : ∀ i, 0 ≤ t i) (ht0 : 0 < t 0) {k : ℕ} (hk : 0 < k) :
    0 < ∑ i ∈ Finset.range k, t i :=
  Finset.sum_pos' (fun i _ ↦ ht i) ⟨0, Finset.mem_range.2 hk, ht0⟩

/-- Rewriting `ergodicAvg t z k` as a normalized convex combination with weights
`((∑_{i < k} t_i)⁻¹ * t j)`. -/
theorem ergodicAvg_eq_sum_normWeights {E : Type*} [AddCommGroup E] [Module ℝ E]
    (t : ℕ → ℝ) (z : ℕ → E) (k : ℕ) :
    ergodicAvg t z k =
      ∑ j ∈ Finset.range k, ((∑ i ∈ Finset.range k, t i)⁻¹ * t j) • z (j + 1) := by
  rw [ergodicAvg, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_smul]

/-- Normalized weights `(∑_{i < k} t_i)⁻¹ * t j` are nonnegative and sum to `1` for `0 < k`. -/
theorem sum_normWeights_eq_one {t : ℕ → ℝ} (ht : ∀ i, 0 ≤ t i) (ht0 : 0 < t 0) {k : ℕ}
    (hk : 0 < k) :
    (∀ j ∈ Finset.range k, 0 ≤ (∑ i ∈ Finset.range k, t i)⁻¹ * t j) ∧
      ∑ j ∈ Finset.range k, ((∑ i ∈ Finset.range k, t i)⁻¹ * t j) = 1 := by
  have hpos := sum_weights_pos ht ht0 hk
  refine ⟨fun j _ ↦ mul_nonneg (inv_nonneg.2 hpos.le) (ht j), ?_⟩
  rw [← Finset.mul_sum, inv_mul_cancel₀ hpos.ne']

/-- Convex-set membership transfers to `ergodicAvg t z k` for every `0 < k`. -/
theorem ergodicAvg_mem_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}
    (hS : Convex ℝ S) {t : ℕ → ℝ} (ht : ∀ i, 0 ≤ t i) (ht0 : 0 < t 0) {z : ℕ → E}
    (hz : ∀ j, z (j + 1) ∈ S) {k : ℕ} (hk : 0 < k) :
    ergodicAvg t z k ∈ S := by
  rw [ergodicAvg_eq_sum_normWeights]
  obtain ⟨hnn, hsum⟩ := sum_normWeights_eq_one ht ht0 hk
  exact hS.sum_mem hnn hsum fun j _ ↦ hz j

/-- Norm bound transfer to `ergodicAvg`: if `‖z (j + 1)‖ ≤ C` for all `j < k`, then
`‖ergodicAvg t z k‖ ≤ C`. -/
theorem norm_ergodicAvg_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {t : ℕ → ℝ} (ht : ∀ i, 0 ≤ t i) (ht0 : 0 < t 0) {z : ℕ → E} {C : ℝ} {k : ℕ} (hk : 0 < k)
    (hz : ∀ j < k, ‖z (j + 1)‖ ≤ C) :
    ‖ergodicAvg t z k‖ ≤ C := by
  rw [ergodicAvg_eq_sum_normWeights]
  obtain ⟨hnn, hsum⟩ := sum_normWeights_eq_one ht ht0 hk
  calc ‖∑ j ∈ Finset.range k, ((∑ i ∈ Finset.range k, t i)⁻¹ * t j) • z (j + 1)‖
      ≤ ∑ j ∈ Finset.range k, ‖((∑ i ∈ Finset.range k, t i)⁻¹ * t j) • z (j + 1)‖ :=
        norm_sum_le _ _
    _ = ∑ j ∈ Finset.range k, ((∑ i ∈ Finset.range k, t i)⁻¹ * t j) * ‖z (j + 1)‖ := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (hnn j hj)]
    _ ≤ ∑ j ∈ Finset.range k, ((∑ i ∈ Finset.range k, t i)⁻¹ * t j) * C :=
        Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hz j (Finset.mem_range.1 hj))
          (hnn j hj)
    _ = C := by rw [← Finset.sum_mul, hsum, one_mul]

/-- Boundedness transfer: if `Set.range z` is bounded, then `k ↦ ergodicAvg t z (k + 1)` has
bounded range. -/
theorem isBounded_range_ergodicAvg {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {t : ℕ → ℝ} (ht : ∀ i, 0 ≤ t i) (ht0 : 0 < t 0) {z : ℕ → E}
    (hbdd : Bornology.IsBounded (Set.range z)) :
    Bornology.IsBounded (Set.range (fun k : ℕ ↦ ergodicAvg t z (k + 1))) := by
  rw [isBounded_iff_forall_norm_le] at hbdd ⊢
  obtain ⟨C, hC⟩ := hbdd
  refine ⟨C, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact norm_ergodicAvg_le ht ht0 (Nat.succ_pos k) fun j _ ↦ hC _ ⟨j + 1, rfl⟩

/-! ### 3. Fact 3.1: Ergodic saddle-value bounds and squeeze convergence -/

private lemma coe_finset_sum {ι : Type*} (s : Finset ι) (φ : ι → ℝ) :
    ((∑ i ∈ s, φ i : ℝ) : EReal) = ∑ i ∈ s, (φ i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, EReal.coe_add, ih, Finset.sum_insert ha]

private lemma finset_sum_ne_bot {ι : Type*} {s : Finset ι} {φ : ι → EReal}
    (h : ∀ i ∈ s, φ i ≠ ⊥) : ∑ i ∈ s, φ i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact EReal.add_ne_bot_iff.2
      ⟨h a (Finset.mem_insert_self a s), ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)⟩

private lemma finset_sum_eq_top_of_mem {ι : Type*} {s : Finset ι} {φ : ι → EReal}
    (hbot : ∀ i ∈ s, φ i ≠ ⊥) {i₀ : ι} (hi₀ : i₀ ∈ s) (htop : φ i₀ = ⊤) :
    ∑ i ∈ s, φ i = ⊤ := by
  classical
  rw [← Finset.add_sum_erase s φ hi₀, htop]
  exact EReal.top_add_of_ne_bot
    (finset_sum_ne_bot fun i hi ↦ hbot i (Finset.mem_of_mem_erase hi))

private lemma coe_mul_ne_bot_of_nonneg {c : ℝ} (hc : 0 ≤ c) {a : EReal} (ha : a ≠ ⊥) :
    (c : EReal) * a ≠ ⊥ :=
  (EReal.mul_ne_bot _ _).2 ⟨.inl (EReal.coe_ne_bot _), .inr ha,
    .inl (EReal.coe_ne_top _), .inl (EReal.coe_nonneg.2 hc)⟩

private lemma finset_sum_sub_coe {ι : Type*} (s : Finset ι) (u : ι → EReal) (r : ι → ℝ) :
    (∑ i ∈ s, u i) - ((∑ i ∈ s, r i : ℝ) : EReal) = ∑ i ∈ s, (u i - (r i : EReal)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    set B := ∑ i ∈ s, u i
    set R := ∑ i ∈ s, r i
    induction u a with
    | bot => simp
    | top =>
      induction B with
      | bot => simp
      | top => simp
      | coe b =>
        rw [EReal.top_add_coe, EReal.top_sub_coe, EReal.top_sub_coe, ← EReal.coe_sub,
          EReal.top_add_coe]
    | coe x =>
      induction B with
      | bot => simp [← EReal.coe_sub]
      | top => simp [← EReal.coe_sub]
      | coe b =>
        simp only [← EReal.coe_add, ← EReal.coe_sub]
        congr 1
        ring

private lemma ereal_jensen_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {φ : E → EReal} (hbot : ∀ x, φ x ≠ ⊥) (hconv : Convex ℝ {p : E × ℝ | φ p.1 ≤ p.2})
    {t : ℕ → ℝ} (ht : ∀ i, 0 ≤ t i) (ht0 : 0 < t 0) {z : ℕ → E} {k : ℕ} (hk : 0 < k) :
    φ (ergodicAvg t z k) ≤
      (((∑ i ∈ Finset.range k, t i)⁻¹ : ℝ) : EReal) *
        ∑ j ∈ Finset.range k, (t j : EReal) * φ (z (j + 1)) := by
  classical
  have hSpos := sum_weights_pos ht ht0 hk
  have hSinv_pos : 0 < (∑ i ∈ Finset.range k, t i)⁻¹ := inv_pos.2 hSpos
  by_cases htop : ∃ j ∈ Finset.range k, t j ≠ 0 ∧ φ (z (j + 1)) = ⊤
  · obtain ⟨j₀, hj₀, htj₀, hφtop⟩ := htop
    have htj₀_pos : 0 < t j₀ := lt_of_le_of_ne (ht j₀) htj₀.symm
    have hterm_bot : ∀ j ∈ Finset.range k, (t j : EReal) * φ (z (j + 1)) ≠ ⊥ := fun j _ ↦
      coe_mul_ne_bot_of_nonneg (ht j) (hbot _)
    have hj₀_top : (t j₀ : EReal) * φ (z (j₀ + 1)) = ⊤ := by
      rw [hφtop, EReal.coe_mul_top_of_pos htj₀_pos]
    rw [finset_sum_eq_top_of_mem hterm_bot hj₀ hj₀_top, EReal.coe_mul_top_of_pos hSinv_pos]
    exact le_top
  · push Not at htop
    obtain ⟨hnn, hsum1⟩ := sum_normWeights_eq_one ht ht0 hk
    set S := ∑ i ∈ Finset.range k, t i
    set sPos := (Finset.range k).filter fun j ↦ t j ≠ 0
    have hPt_eq : ergodicAvg t z k = ∑ j ∈ sPos, (S⁻¹ * t j) • z (j + 1) := by
      rw [ergodicAvg_eq_sum_normWeights]
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot ↦ ?_
      have htj0 : t j = 0 := by simpa [sPos, hj] using hnot
      simp [htj0]
    have hw_sum : ∑ j ∈ sPos, (S⁻¹ * t j) = 1 := by
      rw [← hsum1]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot ↦ ?_
      have htj0 : t j = 0 := by simpa [sPos, hj] using hnot
      simp [htj0]
    have hmem : ∀ j ∈ sPos, (z (j + 1), (φ (z (j + 1))).toReal) ∈
        {p : E × ℝ | φ p.1 ≤ p.2} := fun j hj ↦ by
      obtain ⟨hj_range, htj_ne⟩ := Finset.mem_filter.1 hj
      exact EReal.le_coe_toReal (htop j hj_range htj_ne)
    have hepi := hconv.sum_mem (fun j hj ↦ hnn j (Finset.mem_of_mem_filter j hj)) hw_sum hmem
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.fst_sum, Prod.smul_snd, Prod.snd_sum,
      smul_eq_mul] at hepi
    rw [← hPt_eq] at hepi
    have hrhs : (((∑ j ∈ sPos, S⁻¹ * t j * (φ (z (j + 1))).toReal : ℝ)) : EReal) =
        ((S⁻¹ : ℝ) : EReal) * ∑ j ∈ Finset.range k, (t j : EReal) * φ (z (j + 1)) := by
      have hsum_real : ∑ j ∈ sPos, S⁻¹ * t j * (φ (z (j + 1))).toReal =
          S⁻¹ * ∑ j ∈ Finset.range k, t j * (φ (z (j + 1))).toReal := by
        rw [Finset.mul_sum, show (∑ x ∈ Finset.range k, S⁻¹ * (t x * (φ (z (x + 1))).toReal)) =
          ∑ x ∈ Finset.range k, S⁻¹ * t x * (φ (z (x + 1))).toReal from
          Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot ↦ ?_
        have htj0 : t j = 0 := by simpa [sPos, hj] using hnot
        simp [htj0]
      rw [hsum_real, EReal.coe_mul, coe_finset_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rcases eq_or_ne (t j) 0 with h0 | hne
      · simp [h0]
      · rw [EReal.coe_mul, EReal.coe_toReal (htop j hj hne) (hbot _)]
    exact hepi.trans_eq hrhs

private lemma saddle_ne_bot_ne_top {E F : Type*} {X : Set E} {Y : Set F} {f : E → F → EReal}
    {xStar : E} {yStar : F}
    (hX : ∀ y ∈ Y, TauCeti.IsProper (fun x ↦ f x y))
    (hY : ∀ x ∈ X, TauCeti.IsProper (fun y ↦ -f x y))
    (hsad : IsSaddlePointOn Set.univ Set.univ f xStar yStar)
    (hxStar : xStar ∈ X) (hyStar : yStar ∈ Y) :
    f xStar yStar ≠ ⊥ ∧ f xStar yStar ≠ ⊤ := by
  rw [isSaddlePointOn_univ_iff_forall_le] at hsad
  obtain ⟨x₀, hx₀⟩ := (hX yStar hyStar).exists_ne_top
  obtain ⟨y₀, hy₀⟩ := (hY xStar hxStar).exists_ne_top
  have hy₀' : f xStar y₀ ≠ ⊥ := by simpa using hy₀
  exact ⟨ne_bot_of_le_ne_bot hy₀' (hsad xStar y₀).1,
    ne_top_of_le_ne_top hx₀ (hsad x₀ yStar).2⟩

/-- **Fact 3.1(a), extended-real form**: upper bound on
`f (ergodicAvg t x k) (ergodicAvg t y k) - f xStar yStar` under Section 1's proper convex-concave
hypotheses on convex sets `X` and `Y`. -/
theorem ereal_ergodic_sub_saddle_le {H₁ H₂ : Type*} [AddCommGroup H₁] [Module ℝ H₁]
    [AddCommGroup H₂] [Module ℝ H₂] {X : Set H₁} {Y : Set H₂}
    (hY_conv : Convex ℝ Y) {f : H₁ → H₂ → EReal}
    (hfX : ∀ y ∈ Y, TauCeti.IsProper (fun x ↦ f x y) ∧
      Convex ℝ {p : H₁ × ℝ | f p.1 y ≤ p.2})
    (hfY : ∀ x ∈ X, TauCeti.IsProper (fun y ↦ -f x y) ∧
      Convex ℝ {p : H₂ × ℝ | -f x p.1 ≤ p.2})
    {xStar : H₁} {yStar : H₂} (hsad : IsSaddlePointOn Set.univ Set.univ f xStar yStar)
    (hxStar : xStar ∈ X) (hyStar : yStar ∈ Y)
    {t : ℕ → ℝ} (ht : ∀ i, 0 ≤ t i) (ht0 : 0 < t 0)
    {x : ℕ → H₁} {y : ℕ → H₂} (hxy : ∀ j, x (j + 1) ∈ X ∧ y (j + 1) ∈ Y)
    {k : ℕ} (hk : 0 < k) :
    f (ergodicAvg t x k) (ergodicAvg t y k) - f xStar yStar ≤
      (((∑ i ∈ Finset.range k, t i)⁻¹ : ℝ) : EReal) *
        ∑ j ∈ Finset.range k,
          (t j : EReal) * (f (x (j + 1)) (ergodicAvg t y k) - f xStar (y (j + 1))) := by
  have hy_hat : ergodicAvg t y k ∈ Y :=
    ergodicAvg_mem_of_convex hY_conv ht ht0 (fun j ↦ (hxy j).2) hk
  obtain ⟨hf_bot, hf_top⟩ :=
    saddle_ne_bot_ne_top (fun y hy ↦ (hfX y hy).1) (fun x hx ↦ (hfY x hx).1) hsad hxStar hyStar
  set vStar : ℝ := (f xStar yStar).toReal
  have hvStar : (vStar : EReal) = f xStar yStar := EReal.coe_toReal hf_top hf_bot
  have hsad' := isSaddlePointOn_univ_iff_forall_le.1 hsad
  have hSpos := sum_weights_pos ht ht0 hk
  set S := ∑ i ∈ Finset.range k, t i
  have hSinv_pos : 0 < S⁻¹ := inv_pos.2 hSpos
  have hbot_yhat : ∀ u, f u (ergodicAvg t y k) ≠ ⊥ := (hfX _ hy_hat).1.ne_bot
  have hjen := ereal_jensen_convex hbot_yhat (hfX _ hy_hat).2 ht ht0 (z := x) hk
  rw [← hvStar]
  refine (EReal.sub_le_sub hjen le_rfl).trans ?_
  have hpull : ((S⁻¹ : ℝ) : EReal) *
        (∑ j ∈ Finset.range k, (t j : EReal) * f (x (j + 1)) (ergodicAvg t y k)) -
      (vStar : EReal) =
      ((S⁻¹ : ℝ) : EReal) *
        ((∑ j ∈ Finset.range k, (t j : EReal) * f (x (j + 1)) (ergodicAvg t y k)) -
          ((S * vStar : ℝ) : EReal)) := by
    have hsum_bot : ∑ j ∈ Finset.range k, (t j : EReal) * f (x (j + 1)) (ergodicAvg t y k) ≠ ⊥ :=
      finset_sum_ne_bot fun j _ ↦ coe_mul_ne_bot_of_nonneg (ht j) (hbot_yhat _)
    set U := ∑ j ∈ Finset.range k, (t j : EReal) * f (x (j + 1)) (ergodicAvg t y k)
    induction hU : U with
    | bot => exact absurd hU hsum_bot
    | top =>
      rw [EReal.coe_mul_top_of_pos hSinv_pos, EReal.top_sub_coe, EReal.top_sub_coe,
        EReal.coe_mul_top_of_pos hSinv_pos]
    | coe u =>
      simp only [← EReal.coe_mul, ← EReal.coe_sub]
      congr 1
      field_simp [hSpos.ne']
  rw [hpull, show S * vStar = ∑ j ∈ Finset.range k, t j * vStar from Finset.sum_mul _ _ _,
    finset_sum_sub_coe]
  refine (EReal.coe_mul_le_coe_mul_iff hSinv_pos _ _).2 (Finset.sum_le_sum fun j _ ↦ ?_)
  rcases (ht j).eq_or_lt with h0 | hpos
  · simp [← h0]
  · have hle_y : f xStar (y (j + 1)) ≤ (vStar : EReal) := by
      rw [hvStar]; exact (hsad' xStar (y (j + 1))).1
    have hsub_le : f (x (j + 1)) (ergodicAvg t y k) - (vStar : EReal) ≤
        f (x (j + 1)) (ergodicAvg t y k) - f xStar (y (j + 1)) :=
      EReal.sub_le_sub le_rfl hle_y
    have hmul_eq : (t j : EReal) * (f (x (j + 1)) (ergodicAvg t y k) - (vStar : EReal)) =
        (t j : EReal) * f (x (j + 1)) (ergodicAvg t y k) - ((t j * vStar : ℝ) : EReal) := by
      induction hfx : f (x (j + 1)) (ergodicAvg t y k) with
      | bot => exact absurd hfx (hbot_yhat _)
      | top => rw [EReal.top_sub_coe, EReal.coe_mul_top_of_pos hpos, EReal.top_sub_coe]
      | coe r =>
        simp only [← EReal.coe_sub, ← EReal.coe_mul]
        congr 1
        ring
    rw [← hmul_eq]
    exact (EReal.coe_mul_le_coe_mul_iff hpos _ _).2 hsub_le

/-- **Fact 3.1(b), extended-real form**: upper bound on
`f xStar yStar - f (ergodicAvg t x k) (ergodicAvg t y k)` under Section 1's proper convex-concave
hypotheses on convex sets `X` and `Y`. -/
theorem ereal_saddle_sub_ergodic_le {H₁ H₂ : Type*} [AddCommGroup H₁] [Module ℝ H₁]
    [AddCommGroup H₂] [Module ℝ H₂] {X : Set H₁} {Y : Set H₂} (hX_conv : Convex ℝ X)
    {f : H₁ → H₂ → EReal}
    (hfX : ∀ y ∈ Y, TauCeti.IsProper (fun x ↦ f x y) ∧
      Convex ℝ {p : H₁ × ℝ | f p.1 y ≤ p.2})
    (hfY : ∀ x ∈ X, TauCeti.IsProper (fun y ↦ -f x y) ∧
      Convex ℝ {p : H₂ × ℝ | -f x p.1 ≤ p.2})
    {xStar : H₁} {yStar : H₂} (hsad : IsSaddlePointOn Set.univ Set.univ f xStar yStar)
    (hxStar : xStar ∈ X) (hyStar : yStar ∈ Y)
    {t : ℕ → ℝ} (ht : ∀ i, 0 ≤ t i) (ht0 : 0 < t 0)
    {x : ℕ → H₁} {y : ℕ → H₂} (hxy : ∀ j, x (j + 1) ∈ X ∧ y (j + 1) ∈ Y)
    {k : ℕ} (hk : 0 < k) :
    f xStar yStar - f (ergodicAvg t x k) (ergodicAvg t y k) ≤
      (((∑ i ∈ Finset.range k, t i)⁻¹ : ℝ) : EReal) *
        ∑ j ∈ Finset.range k,
          (t j : EReal) * (f (x (j + 1)) yStar - f (ergodicAvg t x k) (y (j + 1))) := by
  let fDual : H₂ → H₁ → EReal := fun b a ↦ -f a b
  have hsadDual : IsSaddlePointOn Set.univ Set.univ fDual yStar xStar := by
    rw [isSaddlePointOn_univ_iff_forall_le] at hsad ⊢
    exact fun b a ↦ ⟨EReal.neg_le_neg_iff.2 (hsad a b).2, EReal.neg_le_neg_iff.2 (hsad a b).1⟩
  have h := ereal_ergodic_sub_saddle_le hX_conv
    (f := fDual) hfY (fun a ha ↦ by simpa [fDual] using hfX a ha) hsadDual hyStar hxStar
    ht ht0 (x := y) (y := x) (fun j ↦ ⟨(hxy j).2, (hxy j).1⟩) hk
  obtain ⟨hf_bot, hf_top⟩ :=
    saddle_ne_bot_ne_top (fun y hy ↦ (hfX y hy).1) (fun x hx ↦ (hfY x hx).1) hsad hxStar hyStar
  have hneg_lhs : fDual (ergodicAvg t y k) (ergodicAvg t x k) - fDual yStar xStar =
      f xStar yStar - f (ergodicAvg t x k) (ergodicAvg t y k) := by
    dsimp [fDual]
    rw [← EReal.coe_toReal hf_top hf_bot]
    simp [sub_eq_add_neg, add_comm]
  rw [hneg_lhs] at h
  refine h.trans ?_
  have hSinv_pos : 0 < (∑ i ∈ Finset.range k, t i)⁻¹ := inv_pos.2 (sum_weights_pos ht ht0 hk)
  refine (EReal.coe_mul_le_coe_mul_iff hSinv_pos _ _).2 (Finset.sum_le_sum fun j _ ↦ ?_)
  rcases (ht j).eq_or_lt with h0 | hpos
  · simp [← h0]
  · refine (EReal.coe_mul_le_coe_mul_iff hpos _ _).2 ?_
    dsimp [fDual]
    have hx_hat : ergodicAvg t x k ∈ X :=
      ergodicAvg_mem_of_convex hX_conv ht ht0 (fun j ↦ (hxy j).1) hk
    have hbot_1 : f (x (j + 1)) yStar ≠ ⊥ := (hfX yStar hyStar).1.ne_bot _
    have htop_2 : f (ergodicAvg t x k) (y (j + 1)) ≠ ⊤ := by
      have := (hfY _ hx_hat).1.ne_bot (y (j + 1))
      simpa using this
    induction h1 : f (x (j + 1)) yStar with
    | bot => exact absurd h1 hbot_1
    | top => simp [sub_eq_add_neg, add_comm]
    | coe r =>
      induction h2 : f (ergodicAvg t x k) (y (j + 1)) with
      | bot => simp [sub_eq_add_neg]
      | top => exact absurd h2 htop_2
      | coe s => simp [← EReal.coe_neg, sub_eq_add_neg, add_comm]

/-- **Fact 3.1(a), `.toReal` form**: real-valued ergodic upper
bound when all evaluated terms along the sequence are finite. -/
theorem toReal_ergodic_sub_saddle_le {H₁ H₂ : Type*} [AddCommGroup H₁] [Module ℝ H₁]
    [AddCommGroup H₂] [Module ℝ H₂] {X : Set H₁} {Y : Set H₂} (hX_conv : Convex ℝ X)
    (hY_conv : Convex ℝ Y) {f : H₁ → H₂ → EReal}
    (hfX : ∀ y ∈ Y, TauCeti.IsProper (fun x ↦ f x y) ∧
      Convex ℝ {p : H₁ × ℝ | f p.1 y ≤ p.2})
    (hfY : ∀ x ∈ X, TauCeti.IsProper (fun y ↦ -f x y) ∧
      Convex ℝ {p : H₂ × ℝ | -f x p.1 ≤ p.2})
    {xStar : H₁} {yStar : H₂} (hsad : IsSaddlePointOn Set.univ Set.univ f xStar yStar)
    (hxStar : xStar ∈ X) (hyStar : yStar ∈ Y)
    {t : ℕ → ℝ} (ht : ∀ i, 0 ≤ t i) (ht0 : 0 < t 0)
    {x : ℕ → H₁} {y : ℕ → H₂} (hxy : ∀ j, x (j + 1) ∈ X ∧ y (j + 1) ∈ Y)
    {k : ℕ} (hk : 0 < k)
    (hfinX : ∀ j < k, f (x (j + 1)) (ergodicAvg t y k) ≠ ⊤)
    (hfinY : ∀ j < k, f xStar (y (j + 1)) ≠ ⊥) :
    (f (ergodicAvg t x k) (ergodicAvg t y k)).toReal - (f xStar yStar).toReal ≤
      (∑ i ∈ Finset.range k, t i)⁻¹ *
        ∑ j ∈ Finset.range k,
          t j * ((f (x (j + 1)) (ergodicAvg t y k)).toReal - (f xStar (y (j + 1))).toReal) := by
  have hx_hat : ergodicAvg t x k ∈ X :=
    ergodicAvg_mem_of_convex hX_conv ht ht0 (fun j ↦ (hxy j).1) hk
  have hy_hat : ergodicAvg t y k ∈ Y :=
    ergodicAvg_mem_of_convex hY_conv ht ht0 (fun j ↦ (hxy j).2) hk
  obtain ⟨hf_bot, hf_top⟩ :=
    saddle_ne_bot_ne_top (fun y hy ↦ (hfX y hy).1) (fun x hx ↦ (hfY x hx).1) hsad hxStar hyStar
  have hhat_bot : f (ergodicAvg t x k) (ergodicAvg t y k) ≠ ⊥ := (hfX _ hy_hat).1.ne_bot _
  have hhat_top : f (ergodicAvg t x k) (ergodicAvg t y k) ≠ ⊤ := by
    have := (hfY _ hx_hat).1.ne_bot (ergodicAvg t y k)
    simpa using this
  have hle := ereal_ergodic_sub_saddle_le hY_conv hfX hfY hsad hxStar hyStar ht ht0 hxy hk
  rw [← EReal.coe_toReal hhat_top hhat_bot, ← EReal.coe_toReal hf_top hf_bot, ← EReal.coe_sub]
    at hle
  have hrhs : (((∑ i ∈ Finset.range k, t i)⁻¹ : ℝ) : EReal) *
        ∑ j ∈ Finset.range k,
          (t j : EReal) * (f (x (j + 1)) (ergodicAvg t y k) - f xStar (y (j + 1))) =
      (((∑ i ∈ Finset.range k, t i)⁻¹ *
        ∑ j ∈ Finset.range k,
          t j * ((f (x (j + 1)) (ergodicAvg t y k)).toReal -
            (f xStar (y (j + 1))).toReal) : ℝ) : EReal) := by
    rw [EReal.coe_mul, coe_finset_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_range.1 hj
    have h1_bot : f (x (j + 1)) (ergodicAvg t y k) ≠ ⊥ := (hfX _ hy_hat).1.ne_bot _
    have h2_top : f xStar (y (j + 1)) ≠ ⊤ := by
      have := (hfY _ hxStar).1.ne_bot (y (j + 1))
      simpa using this
    conv_lhs =>
      rw [← EReal.coe_toReal (hfinX j hj') h1_bot, ← EReal.coe_toReal h2_top (hfinY j hj')]
    rw [← EReal.coe_sub, ← EReal.coe_mul]
  rwa [hrhs, EReal.coe_le_coe_iff] at hle

/-- **Fact 3.1(b), `.toReal` form**: real-valued ergodic lower
bound (stated as an upper bound on the negated gap) when all evaluated terms are finite. -/
theorem toReal_saddle_sub_ergodic_le {H₁ H₂ : Type*} [AddCommGroup H₁] [Module ℝ H₁]
    [AddCommGroup H₂] [Module ℝ H₂] {X : Set H₁} {Y : Set H₂} (hX_conv : Convex ℝ X)
    (hY_conv : Convex ℝ Y) {f : H₁ → H₂ → EReal}
    (hfX : ∀ y ∈ Y, TauCeti.IsProper (fun x ↦ f x y) ∧
      Convex ℝ {p : H₁ × ℝ | f p.1 y ≤ p.2})
    (hfY : ∀ x ∈ X, TauCeti.IsProper (fun y ↦ -f x y) ∧
      Convex ℝ {p : H₂ × ℝ | -f x p.1 ≤ p.2})
    {xStar : H₁} {yStar : H₂} (hsad : IsSaddlePointOn Set.univ Set.univ f xStar yStar)
    (hxStar : xStar ∈ X) (hyStar : yStar ∈ Y)
    {t : ℕ → ℝ} (ht : ∀ i, 0 ≤ t i) (ht0 : 0 < t 0)
    {x : ℕ → H₁} {y : ℕ → H₂} (hxy : ∀ j, x (j + 1) ∈ X ∧ y (j + 1) ∈ Y)
    {k : ℕ} (hk : 0 < k)
    (hfinX : ∀ j < k, f (x (j + 1)) yStar ≠ ⊤)
    (hfinY : ∀ j < k, f (ergodicAvg t x k) (y (j + 1)) ≠ ⊥) :
    (f xStar yStar).toReal - (f (ergodicAvg t x k) (ergodicAvg t y k)).toReal ≤
      (∑ i ∈ Finset.range k, t i)⁻¹ *
        ∑ j ∈ Finset.range k,
          t j * ((f (x (j + 1)) yStar).toReal - (f (ergodicAvg t x k) (y (j + 1))).toReal) := by
  have hx_hat : ergodicAvg t x k ∈ X :=
    ergodicAvg_mem_of_convex hX_conv ht ht0 (fun j ↦ (hxy j).1) hk
  have hy_hat : ergodicAvg t y k ∈ Y :=
    ergodicAvg_mem_of_convex hY_conv ht ht0 (fun j ↦ (hxy j).2) hk
  obtain ⟨hf_bot, hf_top⟩ :=
    saddle_ne_bot_ne_top (fun y hy ↦ (hfX y hy).1) (fun x hx ↦ (hfY x hx).1) hsad hxStar hyStar
  have hhat_bot : f (ergodicAvg t x k) (ergodicAvg t y k) ≠ ⊥ := (hfX _ hy_hat).1.ne_bot _
  have hhat_top : f (ergodicAvg t x k) (ergodicAvg t y k) ≠ ⊤ := by
    have := (hfY _ hx_hat).1.ne_bot (ergodicAvg t y k)
    simpa using this
  have hle := ereal_saddle_sub_ergodic_le hX_conv hfX hfY hsad hxStar hyStar ht ht0 hxy hk
  rw [← EReal.coe_toReal hhat_top hhat_bot, ← EReal.coe_toReal hf_top hf_bot, ← EReal.coe_sub]
    at hle
  have hrhs : (((∑ i ∈ Finset.range k, t i)⁻¹ : ℝ) : EReal) *
        ∑ j ∈ Finset.range k,
          (t j : EReal) * (f (x (j + 1)) yStar - f (ergodicAvg t x k) (y (j + 1))) =
      (((∑ i ∈ Finset.range k, t i)⁻¹ *
        ∑ j ∈ Finset.range k,
          t j * ((f (x (j + 1)) yStar).toReal -
            (f (ergodicAvg t x k) (y (j + 1))).toReal) : ℝ) : EReal) := by
    rw [EReal.coe_mul, coe_finset_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_range.1 hj
    have h1_bot : f (x (j + 1)) yStar ≠ ⊥ := (hfX _ hyStar).1.ne_bot _
    have h2_top : f (ergodicAvg t x k) (y (j + 1)) ≠ ⊤ := by
      have := (hfY _ hx_hat).1.ne_bot (y (j + 1))
      simpa using this
    conv_lhs =>
      rw [← EReal.coe_toReal (hfinX j hj') h1_bot, ← EReal.coe_toReal h2_top (hfinY j hj')]
    rw [← EReal.coe_sub, ← EReal.coe_mul]
  rwa [hrhs, EReal.coe_le_coe_iff] at hle

/-- **Fact 3.1 squeeze limit (`EReal`)**: if both weighted average bounds in `(3.2a)` and `(3.2b)`
converge to `0` along `k + 1`, then `f (ergodicAvg t x (k + 1)) (ergodicAvg t y (k + 1))` converges
to `f xStar yStar` in `EReal` and `.toReal` converges to `(f xStar yStar).toReal`. -/
theorem tendsto_ergodic_saddle_ereal {H₁ H₂ : Type*} [AddCommGroup H₁] [Module ℝ H₁]
    [AddCommGroup H₂] [Module ℝ H₂] {X : Set H₁} {Y : Set H₂} (hX_conv : Convex ℝ X)
    (hY_conv : Convex ℝ Y) {f : H₁ → H₂ → EReal}
    (hfX : ∀ y ∈ Y, TauCeti.IsProper (fun x ↦ f x y) ∧
      Convex ℝ {p : H₁ × ℝ | f p.1 y ≤ p.2})
    (hfY : ∀ x ∈ X, TauCeti.IsProper (fun y ↦ -f x y) ∧
      Convex ℝ {p : H₂ × ℝ | -f x p.1 ≤ p.2})
    {xStar : H₁} {yStar : H₂} (hsad : IsSaddlePointOn Set.univ Set.univ f xStar yStar)
    (hxStar : xStar ∈ X) (hyStar : yStar ∈ Y)
    {t : ℕ → ℝ} (ht : ∀ i, 0 ≤ t i) (ht0 : 0 < t 0)
    {x : ℕ → H₁} {y : ℕ → H₂} (hxy : ∀ j, x (j + 1) ∈ X ∧ y (j + 1) ∈ Y)
    (hlim1 : Tendsto (fun k : ℕ ↦
      (((∑ i ∈ Finset.range (k + 1), t i)⁻¹ : ℝ) : EReal) *
        ∑ j ∈ Finset.range (k + 1),
          (t j : EReal) * (f (x (j + 1)) (ergodicAvg t y (k + 1)) - f xStar (y (j + 1))))
      atTop (𝓝 (0 : EReal)))
    (hlim2 : Tendsto (fun k : ℕ ↦
      (((∑ i ∈ Finset.range (k + 1), t i)⁻¹ : ℝ) : EReal) *
        ∑ j ∈ Finset.range (k + 1),
          (t j : EReal) * (f (x (j + 1)) yStar - f (ergodicAvg t x (k + 1)) (y (j + 1))))
      atTop (𝓝 (0 : EReal))) :
    Tendsto (fun k : ℕ ↦ f (ergodicAvg t x (k + 1)) (ergodicAvg t y (k + 1)))
      atTop (𝓝 (f xStar yStar)) ∧
    Tendsto (fun k : ℕ ↦ (f (ergodicAvg t x (k + 1)) (ergodicAvg t y (k + 1))).toReal)
      atTop (𝓝 (f xStar yStar).toReal) := by
  obtain ⟨hf_bot, hf_top⟩ :=
    saddle_ne_bot_ne_top (fun y hy ↦ (hfX y hy).1) (fun x hx ↦ (hfY x hx).1) hsad hxStar hyStar
  have hfin_hat : ∀ k : ℕ, f (ergodicAvg t x (k + 1)) (ergodicAvg t y (k + 1)) ≠ ⊥ ∧
      f (ergodicAvg t x (k + 1)) (ergodicAvg t y (k + 1)) ≠ ⊤ := fun k ↦ by
    have hx_hat := ergodicAvg_mem_of_convex hX_conv ht ht0 (fun j ↦ (hxy j).1) (Nat.succ_pos k)
    have hy_hat := ergodicAvg_mem_of_convex hY_conv ht ht0 (fun j ↦ (hxy j).2) (Nat.succ_pos k)
    refine ⟨(hfX _ hy_hat).1.ne_bot _, ?_⟩
    have := (hfY _ hx_hat).1.ne_bot (ergodicAvg t y (k + 1))
    simpa using this
  have hreal : Tendsto (fun k : ℕ ↦
      (f (ergodicAvg t x (k + 1)) (ergodicAvg t y (k + 1))).toReal)
      atTop (𝓝 (f xStar yStar).toReal) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hIoo : Set.Ioo ((-(ε / 2) : ℝ) : EReal) ((ε / 2 : ℝ) : EReal) ∈ 𝓝 (0 : EReal) :=
      isOpen_Ioo.mem_nhds ⟨EReal.coe_lt_coe_iff.2 (by linarith),
        EReal.coe_lt_coe_iff.2 (by linarith)⟩
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 (hlim1.eventually hIoo)
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1 (hlim2.eventually hIoo)
    refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
    have hb1 := (ereal_ergodic_sub_saddle_le hY_conv hfX hfY hsad hxStar hyStar ht ht0 hxy
      (Nat.succ_pos k)).trans (hN₁ k ((le_max_left _ _).trans hk)).2.le
    have hb2 := (ereal_saddle_sub_ergodic_le hX_conv hfX hfY hsad hxStar hyStar ht ht0 hxy
      (Nat.succ_pos k)).trans (hN₂ k ((le_max_right _ _).trans hk)).2.le
    rw [← EReal.coe_toReal (hfin_hat k).2 (hfin_hat k).1, ← EReal.coe_toReal hf_top hf_bot,
      ← EReal.coe_sub, EReal.coe_le_coe_iff] at hb1 hb2
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  refine ⟨?_, hreal⟩
  have hcoe := EReal.tendsto_coe.2 hreal
  rw [EReal.coe_toReal hf_top hf_bot] at hcoe
  exact hcoe.congr fun k ↦ EReal.coe_toReal (hfin_hat k).2 (hfin_hat k).1

/-- **Fact 3.1(a), global (`Set.univ`) extended-real form**:
upper bound on `f (ergodicAvg t x k) (ergodicAvg t y k) - f xStar yStar` when `f` is proper
convex in `x` and proper concave in `y` on `Set.univ × Set.univ`. -/
theorem ereal_ergodic_sub_saddle_le_univ {H₁ H₂ : Type*} [AddCommGroup H₁] [Module ℝ H₁]
    [AddCommGroup H₂] [Module ℝ H₂] {f : H₁ → H₂ → EReal}
    (hfX : ∀ y, TauCeti.IsProper (fun x ↦ f x y) ∧
      Convex ℝ {p : H₁ × ℝ | f p.1 y ≤ p.2})
    (hfY : ∀ x, TauCeti.IsProper (fun y ↦ -f x y) ∧
      Convex ℝ {p : H₂ × ℝ | -f x p.1 ≤ p.2})
    {xStar : H₁} {yStar : H₂} (hsad : IsSaddlePointOn Set.univ Set.univ f xStar yStar)
    {t : ℕ → ℝ} (ht : ∀ i, 0 ≤ t i) (ht0 : 0 < t 0)
    {x : ℕ → H₁} {y : ℕ → H₂} {k : ℕ} (hk : 0 < k) :
    f (ergodicAvg t x k) (ergodicAvg t y k) - f xStar yStar ≤
      (((∑ i ∈ Finset.range k, t i)⁻¹ : ℝ) : EReal) *
        ∑ j ∈ Finset.range k,
          (t j : EReal) * (f (x (j + 1)) (ergodicAvg t y k) - f xStar (y (j + 1))) :=
  ereal_ergodic_sub_saddle_le convex_univ (fun y _ ↦ hfX y) (fun x _ ↦ hfY x) hsad
    (mem_univ _) (mem_univ _) ht ht0 (fun _ ↦ ⟨mem_univ _, mem_univ _⟩) hk

/-- **Fact 3.1(b), global (`Set.univ`) extended-real form**:
upper bound on `f xStar yStar - f (ergodicAvg t x k) (ergodicAvg t y k)` when `f` is proper
convex in `x` and proper concave in `y` on `Set.univ × Set.univ`. -/
theorem ereal_saddle_sub_ergodic_le_univ {H₁ H₂ : Type*} [AddCommGroup H₁] [Module ℝ H₁]
    [AddCommGroup H₂] [Module ℝ H₂] {f : H₁ → H₂ → EReal}
    (hfX : ∀ y, TauCeti.IsProper (fun x ↦ f x y) ∧
      Convex ℝ {p : H₁ × ℝ | f p.1 y ≤ p.2})
    (hfY : ∀ x, TauCeti.IsProper (fun y ↦ -f x y) ∧
      Convex ℝ {p : H₂ × ℝ | -f x p.1 ≤ p.2})
    {xStar : H₁} {yStar : H₂} (hsad : IsSaddlePointOn Set.univ Set.univ f xStar yStar)
    {t : ℕ → ℝ} (ht : ∀ i, 0 ≤ t i) (ht0 : 0 < t 0)
    {x : ℕ → H₁} {y : ℕ → H₂} {k : ℕ} (hk : 0 < k) :
    f xStar yStar - f (ergodicAvg t x k) (ergodicAvg t y k) ≤
      (((∑ i ∈ Finset.range k, t i)⁻¹ : ℝ) : EReal) *
        ∑ j ∈ Finset.range k,
          (t j : EReal) * (f (x (j + 1)) yStar - f (ergodicAvg t x k) (y (j + 1))) :=
  ereal_saddle_sub_ergodic_le convex_univ (fun y _ ↦ hfX y) (fun x _ ↦ hfY x) hsad
    (mem_univ _) (mem_univ _) ht ht0 (fun _ ↦ ⟨mem_univ _, mem_univ _⟩) hk

/-- **Fact 3.1(a), global (`Set.univ`) `.toReal` form**:
real-valued ergodic upper bound on `Set.univ × Set.univ` when all evaluated terms along the
sequence are finite. -/
theorem toReal_ergodic_sub_saddle_le_univ {H₁ H₂ : Type*} [AddCommGroup H₁] [Module ℝ H₁]
    [AddCommGroup H₂] [Module ℝ H₂] {f : H₁ → H₂ → EReal}
    (hfX : ∀ y, TauCeti.IsProper (fun x ↦ f x y) ∧
      Convex ℝ {p : H₁ × ℝ | f p.1 y ≤ p.2})
    (hfY : ∀ x, TauCeti.IsProper (fun y ↦ -f x y) ∧
      Convex ℝ {p : H₂ × ℝ | -f x p.1 ≤ p.2})
    {xStar : H₁} {yStar : H₂} (hsad : IsSaddlePointOn Set.univ Set.univ f xStar yStar)
    {t : ℕ → ℝ} (ht : ∀ i, 0 ≤ t i) (ht0 : 0 < t 0)
    {x : ℕ → H₁} {y : ℕ → H₂} {k : ℕ} (hk : 0 < k)
    (hfinX : ∀ j < k, f (x (j + 1)) (ergodicAvg t y k) ≠ ⊤)
    (hfinY : ∀ j < k, f xStar (y (j + 1)) ≠ ⊥) :
    (f (ergodicAvg t x k) (ergodicAvg t y k)).toReal - (f xStar yStar).toReal ≤
      (∑ i ∈ Finset.range k, t i)⁻¹ *
        ∑ j ∈ Finset.range k,
          t j * ((f (x (j + 1)) (ergodicAvg t y k)).toReal - (f xStar (y (j + 1))).toReal) :=
  toReal_ergodic_sub_saddle_le convex_univ convex_univ (fun y _ ↦ hfX y) (fun x _ ↦ hfY x) hsad
    (mem_univ _) (mem_univ _) ht ht0 (fun _ ↦ ⟨mem_univ _, mem_univ _⟩) hk hfinX hfinY

/-- **Fact 3.1(b), global (`Set.univ`) `.toReal` form**:
real-valued ergodic lower bound (stated as an upper bound on the negated gap) on `Set.univ ×
Set.univ` when all evaluated terms are finite. -/
theorem toReal_saddle_sub_ergodic_le_univ {H₁ H₂ : Type*} [AddCommGroup H₁] [Module ℝ H₁]
    [AddCommGroup H₂] [Module ℝ H₂] {f : H₁ → H₂ → EReal}
    (hfX : ∀ y, TauCeti.IsProper (fun x ↦ f x y) ∧
      Convex ℝ {p : H₁ × ℝ | f p.1 y ≤ p.2})
    (hfY : ∀ x, TauCeti.IsProper (fun y ↦ -f x y) ∧
      Convex ℝ {p : H₂ × ℝ | -f x p.1 ≤ p.2})
    {xStar : H₁} {yStar : H₂} (hsad : IsSaddlePointOn Set.univ Set.univ f xStar yStar)
    {t : ℕ → ℝ} (ht : ∀ i, 0 ≤ t i) (ht0 : 0 < t 0)
    {x : ℕ → H₁} {y : ℕ → H₂} {k : ℕ} (hk : 0 < k)
    (hfinX : ∀ j < k, f (x (j + 1)) yStar ≠ ⊤)
    (hfinY : ∀ j < k, f (ergodicAvg t x k) (y (j + 1)) ≠ ⊥) :
    (f xStar yStar).toReal - (f (ergodicAvg t x k) (ergodicAvg t y k)).toReal ≤
      (∑ i ∈ Finset.range k, t i)⁻¹ *
        ∑ j ∈ Finset.range k,
          t j * ((f (x (j + 1)) yStar).toReal - (f (ergodicAvg t x k) (y (j + 1))).toReal) :=
  toReal_saddle_sub_ergodic_le convex_univ convex_univ (fun y _ ↦ hfX y) (fun x _ ↦ hfY x) hsad
    (mem_univ _) (mem_univ _) ht ht0 (fun _ ↦ ⟨mem_univ _, mem_univ _⟩) hk hfinX hfinY

/-- **Fact 3.1 squeeze limit (`EReal`, global `Set.univ` form)**: if
both weighted average bounds in `(3.2a)` and `(3.2b)` converge to `0` along `k + 1` on
`Set.univ × Set.univ`, then `f (ergodicAvg t x (k + 1)) (ergodicAvg t y (k + 1))` converges to
`f xStar yStar` in `EReal` and `.toReal` converges to `(f xStar yStar).toReal`. -/
theorem tendsto_ergodic_saddle_ereal_univ {H₁ H₂ : Type*} [AddCommGroup H₁] [Module ℝ H₁]
    [AddCommGroup H₂] [Module ℝ H₂] {f : H₁ → H₂ → EReal}
    (hfX : ∀ y, TauCeti.IsProper (fun x ↦ f x y) ∧
      Convex ℝ {p : H₁ × ℝ | f p.1 y ≤ p.2})
    (hfY : ∀ x, TauCeti.IsProper (fun y ↦ -f x y) ∧
      Convex ℝ {p : H₂ × ℝ | -f x p.1 ≤ p.2})
    {xStar : H₁} {yStar : H₂} (hsad : IsSaddlePointOn Set.univ Set.univ f xStar yStar)
    {t : ℕ → ℝ} (ht : ∀ i, 0 ≤ t i) (ht0 : 0 < t 0)
    {x : ℕ → H₁} {y : ℕ → H₂}
    (hlim1 : Tendsto (fun k : ℕ ↦
      (((∑ i ∈ Finset.range (k + 1), t i)⁻¹ : ℝ) : EReal) *
        ∑ j ∈ Finset.range (k + 1),
          (t j : EReal) * (f (x (j + 1)) (ergodicAvg t y (k + 1)) - f xStar (y (j + 1))))
      atTop (𝓝 (0 : EReal)))
    (hlim2 : Tendsto (fun k : ℕ ↦
      (((∑ i ∈ Finset.range (k + 1), t i)⁻¹ : ℝ) : EReal) *
        ∑ j ∈ Finset.range (k + 1),
          (t j : EReal) * (f (x (j + 1)) yStar - f (ergodicAvg t x (k + 1)) (y (j + 1))))
      atTop (𝓝 (0 : EReal))) :
    Tendsto (fun k : ℕ ↦ f (ergodicAvg t x (k + 1)) (ergodicAvg t y (k + 1)))
      atTop (𝓝 (f xStar yStar)) ∧
    Tendsto (fun k : ℕ ↦ (f (ergodicAvg t x (k + 1)) (ergodicAvg t y (k + 1))).toReal)
      atTop (𝓝 (f xStar yStar).toReal) :=
  tendsto_ergodic_saddle_ereal convex_univ convex_univ (fun y _ ↦ hfX y) (fun x _ ↦ hfY x) hsad
    (mem_univ _) (mem_univ _) ht ht0 (fun _ ↦ ⟨mem_univ _, mem_univ _⟩) hlim1 hlim2

/-- **Fact 3.1(a), real-valued specialization**. -/
theorem ergodic_sub_saddle_le_real {H₁ H₂ : Type*} [AddCommGroup H₁] [Module ℝ H₁]
    [AddCommGroup H₂] [Module ℝ H₂] {f : H₁ → H₂ → ℝ}
    (hconv : ∀ y, ConvexOn ℝ Set.univ (fun x ↦ f x y))
    {xStar : H₁} {yStar : H₂} (hsad : IsSaddlePointOn Set.univ Set.univ f xStar yStar)
    {t : ℕ → ℝ} (ht : ∀ i, 0 ≤ t i) (ht0 : 0 < t 0)
    (x : ℕ → H₁) (y : ℕ → H₂) {k : ℕ} (hk : 0 < k) :
    f (ergodicAvg t x k) (ergodicAvg t y k) - f xStar yStar ≤
      (∑ i ∈ Finset.range k, t i)⁻¹ *
        ∑ j ∈ Finset.range k, t j * (f (x (j + 1)) (ergodicAvg t y k) - f xStar (y (j + 1))) := by
  obtain ⟨hnn, hsum1⟩ := sum_normWeights_eq_one ht ht0 hk
  have hsad' := isSaddlePointOn_univ_iff_forall_le.1 hsad
  have hjen := (hconv (ergodicAvg t y k)).map_sum_le hnn hsum1 (p := fun j ↦ x (j + 1))
    (fun _ _ ↦ mem_univ _)
  rw [← ergodicAvg_eq_sum_normWeights] at hjen
  simp only [smul_eq_mul] at hjen
  have hv : f xStar yStar =
      ∑ j ∈ Finset.range k, ((∑ i ∈ Finset.range k, t i)⁻¹ * t j) * f xStar yStar := by
    rw [← Finset.sum_mul, hsum1, one_mul]
  calc f (ergodicAvg t x k) (ergodicAvg t y k) - f xStar yStar
      ≤ (∑ j ∈ Finset.range k, ((∑ i ∈ Finset.range k, t i)⁻¹ * t j) *
          f (x (j + 1)) (ergodicAvg t y k)) -
        ∑ j ∈ Finset.range k, ((∑ i ∈ Finset.range k, t i)⁻¹ * t j) * f xStar yStar := by
        rw [← hv]; linarith
    _ = ∑ j ∈ Finset.range k, ((∑ i ∈ Finset.range k, t i)⁻¹ * t j) *
          (f (x (j + 1)) (ergodicAvg t y k) - f xStar yStar) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ (mul_sub _ _ _).symm
    _ ≤ ∑ j ∈ Finset.range k, ((∑ i ∈ Finset.range k, t i)⁻¹ * t j) *
          (f (x (j + 1)) (ergodicAvg t y k) - f xStar (y (j + 1))) :=
        Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
          (sub_le_sub_left (hsad' xStar (y (j + 1))).1 _) (hnn j hj)
    _ = (∑ i ∈ Finset.range k, t i)⁻¹ *
          ∑ j ∈ Finset.range k,
            t j * (f (x (j + 1)) (ergodicAvg t y k) - f xStar (y (j + 1))) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

/-- **Fact 3.1(b), real-valued specialization**. -/
theorem saddle_sub_ergodic_le_real {H₁ H₂ : Type*} [AddCommGroup H₁] [Module ℝ H₁]
    [AddCommGroup H₂] [Module ℝ H₂] {f : H₁ → H₂ → ℝ}
    (hconc : ∀ x, ConcaveOn ℝ Set.univ (fun y ↦ f x y))
    {xStar : H₁} {yStar : H₂} (hsad : IsSaddlePointOn Set.univ Set.univ f xStar yStar)
    {t : ℕ → ℝ} (ht : ∀ i, 0 ≤ t i) (ht0 : 0 < t 0)
    (x : ℕ → H₁) (y : ℕ → H₂) {k : ℕ} (hk : 0 < k) :
    f xStar yStar - f (ergodicAvg t x k) (ergodicAvg t y k) ≤
      (∑ i ∈ Finset.range k, t i)⁻¹ *
        ∑ j ∈ Finset.range k, t j * (f (x (j + 1)) yStar - f (ergodicAvg t x k) (y (j + 1))) := by
  let fDual : H₂ → H₁ → ℝ := fun b a ↦ -f a b
  have hsadDual : IsSaddlePointOn Set.univ Set.univ fDual yStar xStar := by
    rw [isSaddlePointOn_univ_iff_forall_le] at hsad ⊢
    exact fun b a ↦ ⟨neg_le_neg (hsad a b).2, neg_le_neg (hsad a b).1⟩
  have h := ergodic_sub_saddle_le_real (f := fDual) (fun a ↦ (hconc a).neg) hsadDual ht ht0 y x hk
  simpa [fDual, sub_eq_add_neg, add_comm] using h

/-- **Fact 3.1 squeeze limit, real-valued specialization**. -/
theorem tendsto_ergodic_saddle_real {H₁ H₂ : Type*} [AddCommGroup H₁] [Module ℝ H₁]
    [AddCommGroup H₂] [Module ℝ H₂] {f : H₁ → H₂ → ℝ}
    (hconv : ∀ y, ConvexOn ℝ Set.univ (fun x ↦ f x y))
    (hconc : ∀ x, ConcaveOn ℝ Set.univ (fun y ↦ f x y))
    {xStar : H₁} {yStar : H₂} (hsad : IsSaddlePointOn Set.univ Set.univ f xStar yStar)
    {t : ℕ → ℝ} (ht : ∀ i, 0 ≤ t i) (ht0 : 0 < t 0) (x : ℕ → H₁) (y : ℕ → H₂)
    (hlim1 : Tendsto (fun k : ℕ ↦
      (∑ i ∈ Finset.range (k + 1), t i)⁻¹ *
        ∑ j ∈ Finset.range (k + 1),
          t j * (f (x (j + 1)) (ergodicAvg t y (k + 1)) - f xStar (y (j + 1))))
      atTop (𝓝 0))
    (hlim2 : Tendsto (fun k : ℕ ↦
      (∑ i ∈ Finset.range (k + 1), t i)⁻¹ *
        ∑ j ∈ Finset.range (k + 1),
          t j * (f (x (j + 1)) yStar - f (ergodicAvg t x (k + 1)) (y (j + 1))))
      atTop (𝓝 0)) :
    Tendsto (fun k : ℕ ↦ f (ergodicAvg t x (k + 1)) (ergodicAvg t y (k + 1)))
      atTop (𝓝 (f xStar yStar)) := by
  have hdiff : Tendsto
      (fun k : ℕ ↦ f (ergodicAvg t x (k + 1)) (ergodicAvg t y (k + 1)) - f xStar yStar)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hlim2.neg) hlim1
      (fun k ↦ ?_) (fun k ↦ ?_)
    · linarith [saddle_sub_ergodic_le_real hconc hsad ht ht0 x y (Nat.succ_pos k)]
    · exact ergodic_sub_saddle_le_real hconv hsad ht ht0 x y (Nat.succ_pos k)
  simpa using hdiff.add_const (f xStar yStar)

end Papers.arxiv_2310_20146
