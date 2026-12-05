module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fernando León-Saavedra, M. del Carmen
   Listán-García, María Pilar Romero de la Rosa, "Classical theorems through convergence
   methods", arXiv:2307.02237, https://arxiv.org/abs/2307.02237. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SequenceSpace.Grothendieck
public import PaperLib.Analysis.WeakSeries.OrliczPettis
public import Papers.arxiv_2307_02237.SummabilityBasic
public import TauCeti.Analysis.Normed.Lp.Basic
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

/-!
# Section 4 Foundations: WUC Series Space, Multiplier Series, `(h1)–(h4)`, Theorem 4.2, Lemma 4.3

Foundational carrier spaces, summability-method hypotheses, closedness analysis, and multiplier
evaluation operators from Section 4 (`\label{seccion4}`, lines 422–532) of `arXiv:2307.02237v1`:

* `WucSeries X`: the Banach space $X(c_0)$ of weakly unconditionally Cauchy series in `X` equipped
  with `‖·‖_s`, coordinate/interval/dual-`ℓ¹` bounds, and completeness, plus `UcSeries X`,
  `MultiplierSeries X S`, `SummableMethodSeries X S R`, and `BoundedSummableMethodSeries`.
* `SatisfiesH1`, `SatisfiesH2Literal` (`satisfiesH2Literal_iff_const`), `SatisfiesH2Weak`,
  `SatisfiesH2OrdinaryWeak`, `SatisfiesH3`, `IsRCauchy`, `SatisfiesH4`, and concrete instances.
* `exists_h3_not_isClosed_summableMethodSeries`, `HasClosedBoundedGraph`, and
  `isClosed_summableMethodSeries_of_h3_closed`.
* `sigmaOp`, `rConvergesTo_sigmaOp`, `norm_sigmaOp_le`, `sigmaOp_apply_single`, and
  `sigmaOp_apply_single_of_h2Weak`.

## Source correspondence

* Section 4 (`\label{norma}`, `main.tex:422-472`): `WucSeries`, `instNormWucSeries`, `UcSeries`,
  `MultiplierSeries`, `SummableMethodSeries`, `BoundedSummableMethodSeries`, `SatisfiesH1`,
  `SatisfiesH2Literal`, `SatisfiesH2Weak`, `SatisfiesH2OrdinaryWeak`, `SatisfiesH3`, `IsRCauchy`,
  `SatisfiesH4`.
* Section 4, Theorem 4.2 (`\label{main1}`, `main.tex:474-516`):
  `exists_h3_not_isClosed_summableMethodSeries`, `HasClosedBoundedGraph`,
  `isClosed_summableMethodSeries_of_h3_closed`.
* Section 4, Lemma 4.3 (`\label{lemaprevio}`, `main.tex:520-526`): `sigmaOp`,
  `rConvergesTo_sigmaOp`, `norm_sigmaOp_le`, `sigmaOp_apply_single`,
  `sigmaOp_apply_single_of_h2Weak`.

## Formalization Notes

* Property `(h2)` (`main.tex:463`): literal equation forces bounded `R`-convergent sequences to be
  constant (`satisfiesH2Literal_iff_const`, `not_satisfiesH2Literal_of_isRegularMethod`); repaired
  via `SatisfiesH2Weak`.
* Theorem 4.2: requires `HasClosedBoundedGraph R` in addition to `SatisfiesH3 R`
  (counterexample: `exists_h3_not_isClosed_summableMethodSeries`).
-/

@[expose] public section

open Bornology Filter PaperLib Set Topology
open scoped ENNReal ZeroAtInfty

namespace Papers.arxiv_2307_02237

/-- Congruence of `RConvergesTo` under pointwise equality of sequences. -/
theorem rConvergesTo_congr {E : Type*} [AddCommGroup E] [Module ℝ E]
    {R : (ℕ → E) →ₗ.[ℝ] E} {x y : ℕ → E} {L : E}
    (h : RConvergesTo R x L) (hxy : ∀ n : ℕ, x n = y n) : RConvergesTo R y L :=
  funext hxy ▸ h

private lemma tendsto_of_unif_approx {Y : Type*} [SeminormedAddCommGroup Y] {F : Filter ℕ}
    {y : ℕ → ℕ → Y} {y₀ : ℕ → Y} {L : ℕ → Y} {L₀ : Y} (hy : ∀ m : ℕ, Tendsto (y m) F (𝓝 (L m)))
    (hunif : ∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, ∀ n : ℕ, ‖y m n - y₀ n‖ < ε)
    (hL : Tendsto L atTop (𝓝 L₀)) : Tendsto y₀ F (𝓝 L₀) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨M₁, hM₁⟩ := hunif (ε / 3) (by positivity)
  obtain ⟨M₂, hM₂⟩ := Metric.tendsto_atTop.mp hL (ε / 3) (by positivity)
  let m := max M₁ M₂
  refine (Metric.tendsto_nhds.mp (hy m) (ε / 3) (by positivity)).mono fun n hn ↦ ?_
  rw [dist_eq_norm] at hn ⊢
  have h1 : ‖y₀ n - y m n‖ < ε / 3 := by simpa [norm_sub_rev] using hM₁ m (le_max_left _ _) n
  have h3 : ‖L m - L₀‖ < ε / 3 := by simpa [dist_eq_norm] using hM₂ m (le_max_right _ _)
  rw [show y₀ n - L₀ = (y₀ n - y m n) + (y m n - L m) + (L m - L₀) by abel]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans_lt
    ((add_lt_add (add_lt_add h1 hn) h3).trans_eq (by ring))

/-! ### Weakly unconditionally Cauchy series space `WucSeries X` and norm `‖·‖_s` -/

/-- The space $X(c_0)$ of weakly unconditionally Cauchy (WUC) series in a real normed space `X`. -/
@[ext] structure WucSeries (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  /-- Underlying sequence of terms `ℕ → X`. -/
  val : ℕ → X
  /-- Proof that `val` is weakly unconditionally Cauchy over `ℝ`. -/
  property : NormedSpace.IsWeaklyUnconditionallyCauchy ℝ val

/-- The set $X(\ell_\infty)$ of unconditionally convergent series in a normed group `X`. -/
def UcSeries (X : Type*) [NormedAddCommGroup X] : Set (ℕ → X) := {x | Summable x}

@[simp, grind =] theorem mem_ucSeries_iff {X : Type*} [NormedAddCommGroup X] {x : ℕ → X} :
    x ∈ UcSeries X ↔ Summable x := Iff.rfl

/-- The set $X(S)$ of `S`-multiplier norm-convergent series in `X`. -/
def MultiplierSeries (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)) : Set (ℕ → X) :=
  {x | ∀ a ∈ S, Summable (fun k : ℕ ↦ a k • x k)}

/-- The set $X(S, \mathcal{R})$ of `(S, R)`-multiplier series in `X`. -/
def SummableMethodSeries (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)) (R : (ℕ → X) →ₗ.[ℝ] X) : Set (ℕ → X) :=
  {x | ∀ a ∈ S, ∃ L : X, RConvergesTo R (fun n : ℕ ↦ ∑ k ∈ Finset.range n, a k • x k) L}

/-- The set $X_b(S, \mathcal{R})$ of `(S, R)`-multiplier series with bounded partial sums. -/
def BoundedSummableMethodSeries (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)) (R : (ℕ → X) →ₗ.[ℝ] X) : Set (ℕ → X) :=
  {x | x ∈ SummableMethodSeries X S R ∧
    ∀ a ∈ S, BddAbove (Set.range fun n : ℕ ↦ ‖∑ k ∈ Finset.range n, a k • x k‖)}

section NormedSpaceCarrier
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Set of norms of finite unit-ball multiplier partial sums defining `‖·‖_s`. -/
def wucPartialNormSet (x : ℕ → X) : Set ℝ :=
  { ‖∑ i ∈ Finset.range n, a i • x i‖ | (n : ℕ) (a : ℕ → ℝ) (_ : ∀ i < n, |a i| ≤ 1) }

private lemma zero_mem_wucPartialNormSet (x : ℕ → X) : (0 : ℝ) ∈ wucPartialNormSet x :=
  ⟨0, 0, fun _ hi ↦ absurd hi (Nat.not_lt_zero _), by simp⟩

private lemma exists_dual_norm_sum_le {x : ℕ → X}
    (hx : NormedSpace.IsWeaklyUnconditionallyCauchy ℝ x) (n : ℕ) {a : ℕ → ℝ}
    (ha : ∀ i < n, |a i| ≤ 1) :
    ∃ g : StrongDual ℝ X, ‖g‖ ≤ 1 ∧ ‖∑ i ∈ Finset.range n, a i • x i‖ ≤ ∑' k : ℕ, |g (x k)| := by
  obtain ⟨g, hg_norm, hg_eq⟩ := exists_dual_vector'' ℝ (∑ i ∈ Finset.range n, a i • x i)
  have hgx : Summable (fun k : ℕ ↦ |g (x k)|) :=
    (NormedSpace.isWeaklyUnconditionallyCauchy_iff.mp hx g).congr fun _ ↦ Real.norm_eq_abs _
  refine ⟨g, hg_norm, ?_⟩
  rw [show ‖∑ i ∈ Finset.range n, a i • x i‖ = g (∑ i ∈ Finset.range n, a i • x i) by
    simpa using hg_eq.symm, map_sum]
  refine (Finset.sum_le_sum fun _ _ ↦ le_abs_self _).trans ((Finset.sum_le_sum fun i hi ↦ ?_).trans
    (hgx.sum_le_tsum _ fun _ _ ↦ abs_nonneg _))
  rw [map_smul, smul_eq_mul, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (ha i (Finset.mem_range.mp hi))

private lemma bddAbove_wucPartialNormSet_of_wuc {x : ℕ → X}
    (hx : NormedSpace.IsWeaklyUnconditionallyCauchy ℝ x) : BddAbove (wucPartialNormSet x) := by
  obtain ⟨C, hC0, hC⟩ := hx.exists_tsum_norm_apply_le; refine ⟨C, fun _ ⟨n, a, ha, heq⟩ ↦ ?_⟩
  obtain ⟨g, hg_norm, hg_le⟩ := exists_dual_norm_sum_le hx n ha
  exact heq ▸ hg_le.trans ((tsum_congr fun _ ↦ (Real.norm_eq_abs _).symm).le.trans ((hC g).trans
    ((mul_le_mul_of_nonneg_left hg_norm hC0).trans_eq (mul_one C))))

/-- Characterization of WUC series via boundedness of finite unit-ball multiplier partial sums. -/
theorem isWeaklyUnconditionallyCauchy_iff_bddAbove {x : ℕ → X} :
    NormedSpace.IsWeaklyUnconditionallyCauchy ℝ x ↔ BddAbove (wucPartialNormSet x) := by
  refine ⟨bddAbove_wucPartialNormSet_of_wuc, fun ⟨B, hB⟩ ↦
    NormedSpace.isWeaklyUnconditionallyCauchy_iff.mpr fun f ↦ ?_⟩
  refine summable_of_sum_range_le (c := ‖f‖ * B) (fun _ ↦ norm_nonneg _) fun N ↦ ?_
  let a : ℕ → ℝ := fun k ↦ if 0 ≤ f (x k) then 1 else -1
  have ha : ∀ k < N, |a k| ≤ 1 := fun _ _ ↦ by dsimp only [a]; split_ifs <;> norm_num
  have hsum_eq : ∑ k ∈ Finset.range N, ‖f (x k)‖ = f (∑ k ∈ Finset.range N, a k • x k) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul, Real.norm_eq_abs]; dsimp only [a]
    split_ifs with h <;> [rw [abs_of_nonneg h, one_mul]; rw [abs_of_neg (not_le.mp h), neg_one_mul]]
  exact hsum_eq ▸ (le_abs_self _).trans ((f.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hB ⟨N, a, ha, rfl⟩) (norm_nonneg f)))

/-- Linear combinations of WUC series remain WUC. -/
theorem isWeaklyUnconditionallyCauchy_linear_comb (c d : ℝ) {x y : ℕ → X}
    (hx : NormedSpace.IsWeaklyUnconditionallyCauchy ℝ x)
    (hy : NormedSpace.IsWeaklyUnconditionallyCauchy ℝ y) :
    NormedSpace.IsWeaklyUnconditionallyCauchy ℝ (c • x + d • y) :=
  NormedSpace.isWeaklyUnconditionallyCauchy_iff.mpr fun f ↦
    (((NormedSpace.isWeaklyUnconditionallyCauchy_iff.mp hx f).mul_left ‖c‖).add
      ((NormedSpace.isWeaklyUnconditionallyCauchy_iff.mp hy f).mul_left ‖d‖)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun k ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul, ← norm_smul]
        exact norm_add_le _ _

instance instZeroWucSeries : Zero (WucSeries X) :=
  ⟨⟨0, NormedSpace.isWeaklyUnconditionallyCauchy_iff.mpr fun _ ↦ by simp⟩⟩
instance instAddWucSeries : Add (WucSeries X) :=
  ⟨fun x y ↦ ⟨x.1 + y.1, by simpa using isWeaklyUnconditionallyCauchy_linear_comb 1 1 x.2 y.2⟩⟩
instance instNegWucSeries : Neg (WucSeries X) :=
  ⟨fun x ↦ ⟨-x.1, by simpa using isWeaklyUnconditionallyCauchy_linear_comb (-1) 0 x.2 x.2⟩⟩
instance instSubWucSeries : Sub (WucSeries X) :=
  ⟨fun x y ↦ ⟨x.1 - y.1, by
    simpa [sub_eq_add_neg] using isWeaklyUnconditionallyCauchy_linear_comb 1 (-1) x.2 y.2⟩⟩
instance instSMulNatWucSeries : SMul ℕ (WucSeries X) :=
  ⟨fun n x ↦ ⟨n • x.1, by
    simpa [Nat.cast_smul_eq_nsmul] using
      isWeaklyUnconditionallyCauchy_linear_comb (n : ℝ) 0 x.2 x.2⟩⟩
instance instSMulIntWucSeries : SMul ℤ (WucSeries X) :=
  ⟨fun z x ↦ ⟨z • x.1, by
    simpa [Int.cast_smul_eq_zsmul] using
      isWeaklyUnconditionallyCauchy_linear_comb (z : ℝ) 0 x.2 x.2⟩⟩
instance instSMulRealWucSeries : SMul ℝ (WucSeries X) :=
  ⟨fun c x ↦ ⟨c • x.1, by simpa using isWeaklyUnconditionallyCauchy_linear_comb c 0 x.2 x.2⟩⟩

@[simp] theorem WucSeries.val_zero : (0 : WucSeries X).val = 0 := rfl
@[simp] theorem WucSeries.val_add (x y : WucSeries X) : (x + y).val = x.val + y.val := rfl
@[simp] theorem WucSeries.val_neg (x : WucSeries X) : (-x).val = -x.val := rfl
@[simp] theorem WucSeries.val_sub (x y : WucSeries X) : (x - y).val = x.val - y.val := rfl
@[simp] theorem WucSeries.val_smul (c : ℝ) (x : WucSeries X) : (c • x).val = c • x.val := rfl

/-- Injectivity of `WucSeries.val`. -/
theorem WucSeries.val_injective : Function.Injective (WucSeries.val (X := X)) :=
  fun _ _ h ↦ WucSeries.ext h

instance instAddCommGroupWucSeries : AddCommGroup (WucSeries X) :=
  WucSeries.val_injective.addCommGroup WucSeries.val rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance instModuleRealWucSeries : Module ℝ (WucSeries X) :=
  WucSeries.val_injective.module ℝ ⟨⟨WucSeries.val, rfl⟩, fun _ _ ↦ rfl⟩ fun _ _ ↦ rfl

/-- The supremum partial-sum norm `‖·‖_s` on `WucSeries X`. -/
noncomputable instance instNormWucSeries : Norm (WucSeries X) where
  norm x := sSup { ‖∑ i ∈ Finset.range n, a i • x.1 i‖ |
    (n : ℕ) (a : ℕ → ℝ) (_ : ∀ i < n, |a i| ≤ 1) }

/-- Explicit formula for the `‖·‖_s` norm on `WucSeries X`. -/
theorem WucSeries.norm_def (x : WucSeries X) : ‖x‖ = sSup { ‖∑ i ∈ Finset.range n, a i • x.1 i‖ |
    (n : ℕ) (a : ℕ → ℝ) (_ : ∀ i < n, |a i| ≤ 1) } := rfl
/-- Nonnegativity of `‖·‖_s` on `WucSeries X`. -/
theorem WucSeries.norm_nonneg' (x : WucSeries X) : 0 ≤ ‖x‖ :=
  le_csSup (bddAbove_wucPartialNormSet_of_wuc x.2) (zero_mem_wucPartialNormSet x.1)
/-- Prefix partial-sum bound: `‖∑ i ∈ Finset.range n, a i • x.1 i‖ ≤ ‖x‖` when `|a i| ≤ 1`. -/
theorem WucSeries.norm_sum_range_le (x : WucSeries X) (n : ℕ) {a : ℕ → ℝ}
    (ha : ∀ i < n, |a i| ≤ 1) : ‖∑ i ∈ Finset.range n, a i • x.1 i‖ ≤ ‖x‖ :=
  le_csSup (bddAbove_wucPartialNormSet_of_wuc x.2) ⟨n, a, ha, rfl⟩
/-- Upper-bound characterization of `‖x‖` on `WucSeries X`. -/
theorem WucSeries.norm_le_iff {x : WucSeries X} {B : ℝ} :
    ‖x‖ ≤ B ↔ ∀ (n : ℕ) (a : ℕ → ℝ), (∀ i < n, |a i| ≤ 1) →
      ‖∑ i ∈ Finset.range n, a i • x.1 i‖ ≤ B :=
  ⟨fun h n a ha ↦ (x.norm_sum_range_le (a := a) n ha).trans h, fun h ↦
    csSup_le ⟨0, zero_mem_wucPartialNormSet x.1⟩ fun _ ⟨n, a, ha, heq⟩ ↦ heq ▸ h n a ha⟩

/-- Finite-set multiplier bound: `‖∑ i ∈ t, a i • x.1 i‖ ≤ ‖x‖` when `|a i| ≤ 1` on `t`. -/
theorem WucSeries.norm_sum_finset_le (x : WucSeries X) (t : Finset ℕ) {a : ℕ → ℝ}
    (ha : ∀ i ∈ t, |a i| ≤ 1) : ‖∑ i ∈ t, a i • x.1 i‖ ≤ ‖x‖ := by
  classical
  let N : ℕ := t.sup id + 1; let b : ℕ → ℝ := fun i ↦ if i ∈ t then a i else 0
  have hb : ∀ i < N, |b i| ≤ 1 := fun i _ ↦ by
    dsimp only [b]; split_ifs with hi <;> [exact ha i hi; norm_num]
  have hsub : t ⊆ Finset.range N := fun i hi ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  have hsum : ∑ i ∈ t, a i • x.1 i = ∑ i ∈ Finset.range N, b i • x.1 i := by
    rw [← Finset.sum_subset hsub]
    · exact Finset.sum_congr rfl fun i hi ↦ by simp [b, hi]
    · intro i _ hit; simp [b, hit]
  exact hsum ▸ x.norm_sum_range_le N hb
/-- Interval multiplier bound: `‖∑ i ∈ Finset.Icc m n, a i • x.1 i‖ ≤ ‖x‖` when `|a i| ≤ 1`. -/
theorem WucSeries.norm_sum_Icc_le (x : WucSeries X) (m n : ℕ) {a : ℕ → ℝ}
    (ha : ∀ i ∈ Finset.Icc m n, |a i| ≤ 1) : ‖∑ i ∈ Finset.Icc m n, a i • x.1 i‖ ≤ ‖x‖ :=
  x.norm_sum_finset_le (Finset.Icc m n) ha
/-- Coordinate norm bound: `‖x.1 k‖ ≤ ‖x‖` for every `k : ℕ`. -/
theorem WucSeries.norm_apply_le (x : WucSeries X) (k : ℕ) : ‖x.1 k‖ ≤ ‖x‖ := by
  simpa using x.norm_sum_finset_le {k} (a := fun _ ↦ 1) (fun _ _ ↦ by norm_num)

/-- Bounded-multiplier partial-sum bound: `‖∑ i ∈ Finset.range n, a i • x.1 i‖ ≤ ‖a‖ * ‖x‖`. -/
theorem WucSeries.norm_sum_range_lp_le (x : WucSeries X) (a : lp (fun _ : ℕ ↦ ℝ) ∞) (n : ℕ) :
    ‖∑ i ∈ Finset.range n, a i • x.1 i‖ ≤ ‖a‖ * ‖x‖ := by
  rcases eq_or_lt_of_le (norm_nonneg a) with ha0 | hapos
  · simp [norm_eq_zero.mp ha0.symm]
  · let b : ℕ → ℝ := fun i ↦ a i / ‖a‖
    have hb : ∀ i < n, |b i| ≤ 1 := fun i _ ↦ by
      dsimp only [b]; rw [abs_div, abs_of_pos hapos, div_le_one hapos, ← Real.norm_eq_abs]
      exact lp.norm_apply_le_norm ENNReal.top_ne_zero a i
    have hsum : ∑ i ∈ Finset.range n, a i • x.1 i = ‖a‖ • ∑ i ∈ Finset.range n, b i • x.1 i := by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [b]; rw [smul_smul, mul_div_cancel₀ _ hapos.ne']
    rw [hsum, norm_smul, Real.norm_of_nonneg hapos.le]
    exact mul_le_mul_of_nonneg_left (x.norm_sum_range_le n hb) hapos.le

/-- Dual `ℓ¹` bound: `∑' k, |f (x.1 k)| ≤ ‖f‖ * ‖x‖` for every `f : StrongDual ℝ X`. -/
theorem WucSeries.tsum_abs_apply_le (x : WucSeries X) (f : StrongDual ℝ X) :
    (∑' k : ℕ, |f (x.1 k)|) ≤ ‖f‖ * ‖x‖ := by
  have hsum : Summable (fun k : ℕ ↦ |f (x.1 k)|) :=
    (NormedSpace.isWeaklyUnconditionallyCauchy_iff.mp x.2 f).congr fun _ ↦ Real.norm_eq_abs _
  refine hsum.tsum_le_of_sum_range_le fun N ↦ ?_
  let a : ℕ → ℝ := fun k ↦ if 0 ≤ f (x.1 k) then 1 else -1
  have ha : ∀ k < N, |a k| ≤ 1 := fun _ _ ↦ by dsimp only [a]; split_ifs <;> norm_num
  have hfeq : ∑ k ∈ Finset.range N, |f (x.1 k)| = f (∑ k ∈ Finset.range N, a k • x.1 k) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul]; dsimp only [a]
    split_ifs with h <;> [rw [abs_of_nonneg h, one_mul]; rw [abs_of_neg (not_le.mp h), neg_one_mul]]
  exact hfeq ▸ (le_abs_self _).trans ((f.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (x.norm_sum_range_le N ha) (norm_nonneg f)))

/-- Dual-ball criterion: if `∑' k, |f (x.1 k)| ≤ B` for all `‖f‖ ≤ 1`, then `‖x‖ ≤ B`. -/
theorem WucSeries.norm_le_of_forall_dual_tsum_le {x : WucSeries X} {B : ℝ}
    (h : ∀ f : StrongDual ℝ X, ‖f‖ ≤ 1 → (∑' k : ℕ, |f (x.1 k)|) ≤ B) : ‖x‖ ≤ B :=
  WucSeries.norm_le_iff.mpr fun n a ha ↦
    let ⟨f, hf_norm, hf_le⟩ := exists_dual_norm_sum_le (a := a) x.2 n ha
    hf_le.trans (h f hf_norm)

/-- `NormedSpace.Core` witness equipping `WucSeries X` with the `‖·‖_s` norm. -/
theorem WucSeries.normedSpaceCore : NormedSpace.Core ℝ (WucSeries X) where
  norm_nonneg := WucSeries.norm_nonneg'
  norm_smul c x := by
    have hle : ∀ (r : ℝ) (y : WucSeries X), ‖r • y‖ ≤ ‖r‖ * ‖y‖ := fun r y ↦
      WucSeries.norm_le_iff.mpr fun n a ha ↦ by
        have hrew : ∑ i ∈ Finset.range n, a i • (r • y).val i =
            r • ∑ i ∈ Finset.range n, a i • y.val i := by
          rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ smul_comm (a i) r (y.val i)
        rw [hrew, norm_smul]
        exact mul_le_mul_of_nonneg_left (y.norm_sum_range_le n ha) (norm_nonneg r)
    rcases eq_or_ne c 0 with rfl | hc
    · rw [zero_smul, norm_zero, zero_mul, le_antisymm
        (WucSeries.norm_le_iff.mpr fun _ _ _ ↦ by simp) (WucSeries.norm_nonneg' 0)]
    · refine le_antisymm (hle c x) ((le_inv_mul_iff₀ (norm_pos_iff.mpr hc)).mp ?_)
      simpa [inv_smul_smul₀ hc x, norm_inv] using hle c⁻¹ (c • x)
  norm_triangle x y := WucSeries.norm_le_iff.mpr fun n a ha ↦ by
    have hrew : ∑ i ∈ Finset.range n, a i • (x + y).val i =
        (∑ i ∈ Finset.range n, a i • x.val i) + ∑ i ∈ Finset.range n, a i • y.val i := by
      simp [smul_add, Finset.sum_add_distrib]
    exact hrew ▸ (norm_add_le _ _).trans
      (add_le_add (x.norm_sum_range_le n ha) (y.norm_sum_range_le n ha))
  norm_eq_zero_iff x := ⟨fun hx ↦ WucSeries.ext (funext fun k ↦
      norm_le_zero_iff.mp ((x.norm_apply_le k).trans hx.le)),
    fun hx ↦ hx ▸ le_antisymm (WucSeries.norm_le_iff.mpr fun _ _ _ ↦ by simp)
      (WucSeries.norm_nonneg' 0)⟩

noncomputable instance instNormedAddCommGroupWucSeries : NormedAddCommGroup (WucSeries X) :=
  NormedAddCommGroup.ofCore WucSeries.normedSpaceCore
noncomputable instance instNormedSpaceWucSeries : NormedSpace ℝ (WucSeries X) :=
  NormedSpace.ofCore WucSeries.normedSpaceCore

/-- When `X` is a real Banach space, `WucSeries X` (`X(c₀)` with `‖·‖_s`) is a Banach space. -/
instance instCompleteSpaceWucSeries [CompleteSpace X] : CompleteSpace (WucSeries X) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcoord : ∀ k : ℕ, CauchySeq (fun m ↦ (u m).1 k) := fun k ↦ Metric.cauchySeq_iff.mpr
    fun ε hε ↦ let ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
      ⟨N, fun p hp q hq ↦ (dist_eq_norm _ _).trans_lt (((u p - u q).norm_apply_le k).trans_lt
        (by simpa [dist_eq_norm] using hN p hp q hq))⟩
  choose x₀ hx₀_lim using fun k ↦ cauchySeq_tendsto_of_complete (hcoord k)
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hu 1 zero_lt_one
  let M : ℝ := (∑ j ∈ Finset.range N₀, ‖u j‖) + (‖u N₀‖ + 1)
  have hM (m : ℕ) : ‖u m‖ ≤ M := by
    by_cases hm : m < N₀
    · linarith [Finset.single_le_sum (fun j _ ↦ norm_nonneg (u j)) (Finset.mem_range.mpr hm),
        norm_nonneg (u N₀)]
    · linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.range N₀) ↦ norm_nonneg (u j),
        norm_le_insert' (u m) (u N₀),
        show ‖u m - u N₀‖ ≤ 1 by simpa [dist_eq_norm] using (hN₀ m (not_lt.mp hm) N₀ le_rfl).le]
  have hx₀_wuc : NormedSpace.IsWeaklyUnconditionallyCauchy ℝ x₀ :=
    isWeaklyUnconditionallyCauchy_iff_bddAbove.mpr ⟨M, fun _ ⟨n, a, ha, heq⟩ ↦ heq ▸
      le_of_tendsto ((tendsto_finsetSum (Finset.range n) fun i _ ↦
        (hx₀_lim i).const_smul (a i)).norm) (Eventually.of_forall fun m ↦
          ((u m).norm_sum_range_le n ha).trans (hM m))⟩
  refine ⟨⟨x₀, hx₀_wuc⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
  refine ⟨N, fun p hp ↦ (dist_eq_norm _ _).trans_lt
    ((WucSeries.norm_le_iff.mpr fun n a ha ↦ le_of_tendsto ((tendsto_finsetSum (Finset.range n)
      fun i _ ↦ (tendsto_const_nhds.sub (hx₀_lim i)).const_smul (a i)).norm)
      ((eventually_ge_atTop N).mono fun q hq ↦ ((u p - u q).norm_sum_range_le n ha).trans
        (by simpa [dist_eq_norm] using (hN p hp q hq).le))).trans_lt (half_lt_self hε))⟩

/-- Every unconditionally convergent series in `X` is weakly unconditionally Cauchy. -/
theorem UcSeries.isWeaklyUnconditionallyCauchy {x : ℕ → X} (hx : x ∈ UcSeries X) :
    NormedSpace.IsWeaklyUnconditionallyCauchy ℝ x :=
  NormedSpace.isWeaklyUnconditionallyCauchy_iff.mpr fun f ↦
    summable_norm_iff.mpr (f.hasSum hx.hasSum).summable

/-! ### Multiplier series `X(S)`, `R`-multiplier series `X(S, R)`, and bounded `X_b(S, R)` -/

@[simp, grind =] theorem mem_multiplierSeries_iff {S : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}
    {x : ℕ → X} : x ∈ MultiplierSeries X S ↔ ∀ a ∈ S, Summable (fun k : ℕ ↦ a k • x k) := Iff.rfl

@[simp, grind =] theorem mem_summableMethodSeries_iff {S : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}
    {R : (ℕ → X) →ₗ.[ℝ] X} {x : ℕ → X} : x ∈ SummableMethodSeries X S R ↔
      ∀ a ∈ S, ∃ L : X, RConvergesTo R (fun n : ℕ ↦ ∑ k ∈ Finset.range n, a k • x k) L := Iff.rfl

@[simp, grind =] theorem mem_boundedSummableMethodSeries_iff
    {S : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)} {R : (ℕ → X) →ₗ.[ℝ] X} {x : ℕ → X} :
    x ∈ BoundedSummableMethodSeries X S R ↔ x ∈ SummableMethodSeries X S R ∧
      ∀ a ∈ S, BddAbove (Set.range fun n : ℕ ↦ ‖∑ k ∈ Finset.range n, a k • x k‖) := Iff.rfl

/-- Every WUC series in `SummableMethodSeries X S R` belongs to `BoundedSummableMethodSeries X S R`
with multiplier partial sums bounded by `‖a‖ * ‖x‖`. -/
theorem summableMethodSeries_inter_wuc_subset_bounded {S : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}
    {R : (ℕ → X) →ₗ.[ℝ] X} (x : WucSeries X) (hx : x.1 ∈ SummableMethodSeries X S R) :
    x.1 ∈ BoundedSummableMethodSeries X S R ∧
      ∀ a ∈ S, ∀ n : ℕ, ‖∑ k ∈ Finset.range n, a k • x.1 k‖ ≤ ‖a‖ * ‖x‖ :=
  ⟨⟨hx, fun a _ ↦ ⟨‖a‖ * ‖x‖, by rintro _ ⟨n, rfl⟩; exact x.norm_sum_range_lp_le a n⟩⟩,
    fun a _ n ↦ x.norm_sum_range_lp_le a n⟩

/-- For any regular method `R`, `MultiplierSeries X S ⊆ SummableMethodSeries X S R`. -/
theorem multiplierSeries_subset_summableMethodSeries {S : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}
    {R : (ℕ → X) →ₗ.[ℝ] X} (hR : IsRegularMethod R) :
    MultiplierSeries X S ⊆ SummableMethodSeries X S R :=
  fun x hx a ha ↦ ⟨∑' k : ℕ, a k • x k, hR _ _ (hx a ha).hasSum.tendsto_sum_nat⟩

/-! ### Summability-method properties `(h1)–(h4)` and concrete instances -/

/-- Property **(h1)**: regularity (`IsRegularMethod R`). -/
def SatisfiesH1 (R : (ℕ → X) →ₗ.[ℝ] X) : Prop := IsRegularMethod R

@[simp, grind =] theorem satisfiesH1_iff (R : (ℕ → X) →ₗ.[ℝ] X) :
    SatisfiesH1 R ↔ ∀ (x : ℕ → X) (L : X), Tendsto x atTop (𝓝 L) → RConvergesTo R x L := Iff.rfl

/-- Literal property **(h2)** (line 463): `∀ f ∈ B_{X*}, ∀ n, |f (x n) - f L| = 0` on bounded
`R`-convergent sequences. -/
def SatisfiesH2Literal (R : (ℕ → X) →ₗ.[ℝ] X) : Prop :=
  ∀ (x : ℕ → X) (L : X), x ∈ R.domain → BddAbove (Set.range fun n : ℕ ↦ ‖x n‖) →
    RConvergesTo R x L → ∀ f : StrongDual ℝ X, ‖f‖ ≤ 1 → ∀ n : ℕ, |f (x n) - f L| = 0

/-- By Hahn–Banach, `SatisfiesH2Literal R` forces every bounded `R`-convergent sequence to be
constant equal to its `R`-limit `L`. -/
theorem satisfiesH2Literal_iff_const (R : (ℕ → X) →ₗ.[ℝ] X) :
    SatisfiesH2Literal R ↔ ∀ (x : ℕ → X) (L : X), BddAbove (Set.range fun n : ℕ ↦ ‖x n‖) →
      RConvergesTo R x L → ∀ n : ℕ, x n = L := by
  refine ⟨fun h x L hbdd hconv n ↦ ?_, fun h x L _ hbdd hconv f _ n ↦ ?_⟩
  · obtain ⟨f, hf_norm, hf_eq⟩ := exists_dual_vector'' ℝ (x n - L)
    have hzero := h x L hconv.mem_domain hbdd hconv f hf_norm n; rw [← map_sub] at hzero
    exact sub_eq_zero.mp (norm_eq_zero.mp (by simpa [hf_eq] using hzero))
  · rw [h x L hbdd hconv n, sub_self, abs_zero]

/-- On any nontrivial real normed space, no regular method satisfies `SatisfiesH2Literal`. -/
theorem not_satisfiesH2Literal_of_isRegularMethod [Nontrivial X] {R : (ℕ → X) →ₗ.[ℝ] X}
    (hR : IsRegularMethod R) : ¬ SatisfiesH2Literal R := by
  intro hlit; obtain ⟨v, hv⟩ := exists_ne (0 : X)
  let x : ℕ → X := fun n ↦ if n = 0 then v else 0
  have hbdd : BddAbove (Set.range fun n : ℕ ↦ ‖x n‖) :=
    ⟨‖v‖, by rintro _ ⟨n, rfl⟩; dsimp only [x]; split_ifs <;> simp⟩
  have htend : Tendsto x atTop (𝓝 0) :=
    tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ by simp [x, hn.ne'])
  exact hv (by simpa [x] using (satisfiesH2Literal_iff_const R).mp hlit x 0 hbdd (hR x 0 htend) 0)

/-- Intended weak compatibility **(h2)** with respect to scalar method `ρ : (ℕ → ℝ) →ₗ.[ℝ] ℝ`. -/
def SatisfiesH2Weak (ρ : (ℕ → ℝ) →ₗ.[ℝ] ℝ) (R : (ℕ → X) →ₗ.[ℝ] X) : Prop :=
  ∀ (x : ℕ → X) (L : X), BddAbove (Set.range fun n : ℕ ↦ ‖x n‖) →
    RConvergesTo R x L → InducedWeakConvergesTo ρ x L

/-- Ordinary-weak specialization of **(h2)** (`ρ = ordinaryMethod ℝ`). -/
def SatisfiesH2OrdinaryWeak (R : (ℕ → X) →ₗ.[ℝ] X) : Prop := SatisfiesH2Weak (ordinaryMethod ℝ) R

/-- `ordinaryMethod X` satisfies `SatisfiesH2Weak` with respect to `ordinaryMethod ℝ`. -/
theorem satisfiesH2Weak_ordinaryMethod : SatisfiesH2Weak (ordinaryMethod ℝ) (ordinaryMethod X) :=
  fun x L _ hx f ↦ (rConvergesTo_ordinaryMethod_iff _ _).mpr
    ((f.continuous.tendsto L).comp ((rConvergesTo_ordinaryMethod_iff x L).mp hx))
/-- `idealMethod I hI X` satisfies `SatisfiesH2Weak` with respect to `idealMethod I hI ℝ`. -/
theorem satisfiesH2Weak_idealMethod {I : Order.Ideal (Set ℕ)} (hI : I.IsProper) :
    SatisfiesH2Weak (idealMethod I hI ℝ) (idealMethod I hI X) :=
  fun x L _ hx f ↦ (rConvergesTo_idealMethod_iff hI _ _).mpr
    ((f.continuous.tendsto L).comp ((rConvergesTo_idealMethod_iff hI x L).mp hx))
/-- `statisticalMethod X` satisfies `SatisfiesH2Weak` with respect to `statisticalMethod ℝ`. -/
theorem satisfiesH2Weak_statisticalMethod :
    SatisfiesH2Weak (statisticalMethod ℝ) (statisticalMethod X) :=
  satisfiesH2Weak_idealMethod Order.Ideal.instIsProperStatisticalIdeal
/-- `almostMethod X` satisfies `SatisfiesH2Weak` with respect to `almostMethod ℝ`. -/
theorem satisfiesH2Weak_almostMethod : SatisfiesH2Weak (almostMethod ℝ) (almostMethod X) :=
  fun x L _ hx f ↦ (rConvergesTo_almostMethod_iff _ _).mpr
    (((rConvergesTo_almostMethod_iff x L).mp hx).map f)
/-- `matrixMethod A X` satisfies `SatisfiesH2Weak` with respect to `matrixMethod A ℝ`. -/
theorem satisfiesH2Weak_matrixMethod (A : ℕ → ℕ → ℝ) :
    SatisfiesH2Weak (matrixMethod A ℝ) (matrixMethod A X) := fun x L _ hx f ↦ by
  rw [rConvergesTo_matrixMethod_iff] at hx ⊢; obtain ⟨σ, hσ, hL⟩ := hx
  exact ⟨fun i ↦ f (σ i), fun i ↦ ((f.continuous.tendsto (σ i)).comp (hσ i)).congr fun _ ↦ by
    simp [map_sum, map_smul], (f.continuous.tendsto L).comp hL⟩

/-- Property **(h3)**: boundedness on `D_R ∩ ℓ_∞(X)`. -/
def SatisfiesH3 (R : (ℕ → X) →ₗ.[ℝ] X) : Prop :=
  ∃ M > 0, ∀ (x : ℕ → X) (hx : x ∈ R.domain) (B : ℝ), (∀ n : ℕ, ‖x n‖ ≤ B) → ‖R ⟨x, hx⟩‖ ≤ M * B

/-- Equivalence of `SatisfiesH3 R` with `‖R x‖ ≤ M * ‖x‖` on `lp (fun _ : ℕ ↦ X) ∞`. -/
theorem satisfiesH3_iff_lp (R : (ℕ → X) →ₗ.[ℝ] X) :
    SatisfiesH3 R ↔ ∃ M > 0, ∀ (x : lp (fun _ : ℕ ↦ X) ∞) (hx : (x : ℕ → X) ∈ R.domain),
      ‖R ⟨x, hx⟩‖ ≤ M * ‖x‖ := by
  refine ⟨fun ⟨M, hM, h⟩ ↦ ⟨M, hM, fun x hx ↦
      h x hx ‖x‖ fun n ↦ lp.norm_apply_le_norm ENNReal.top_ne_zero x n⟩,
    fun ⟨M, hM, h⟩ ↦ ⟨M, hM, fun x hx B hB ↦ ?_⟩⟩
  let xlp : lp (fun _ : ℕ ↦ X) ∞ := ⟨x, memℓp_infty ⟨B, by rintro _ ⟨n, rfl⟩; exact hB n⟩⟩
  exact (h xlp hx).trans (mul_le_mul_of_nonneg_left
    (lp.norm_le_of_forall_le ((norm_nonneg (x 0)).trans (hB 0)) hB) hM.le)

/-- `ordinaryMethod X` satisfies `SatisfiesH3` (with `M = 1`). -/
theorem satisfiesH3_ordinaryMethod : SatisfiesH3 (ordinaryMethod X) :=
  ⟨1, zero_lt_one, fun x hx B hB ↦ by
    simpa only [one_mul] using le_of_tendsto
      ((rConvergesTo_ordinaryMethod_iff x (ordinaryMethod X ⟨x, hx⟩)).mp ⟨hx, rfl⟩).norm
      (Eventually.of_forall hB)⟩
/-- `idealMethod I hI X` satisfies `SatisfiesH3` (with `M = 1`) for any proper ideal `I`. -/
theorem satisfiesH3_idealMethod {I : Order.Ideal (Set ℕ)} (hI : I.IsProper) :
    SatisfiesH3 (idealMethod I hI X) :=
  ⟨1, zero_lt_one, fun x hx B hB ↦ by
    have : I.toFilter.NeBot := hI.neBot_toFilter
    simpa only [one_mul] using le_of_tendsto
      ((rConvergesTo_idealMethod_iff hI x (idealMethod I hI X ⟨x, hx⟩)).mp ⟨hx, rfl⟩).norm
      (Eventually.of_forall hB)⟩
/-- `statisticalMethod X` satisfies `SatisfiesH3` (with `M = 1`). -/
theorem satisfiesH3_statisticalMethod : SatisfiesH3 (statisticalMethod X) :=
  satisfiesH3_idealMethod Order.Ideal.instIsProperStatisticalIdeal

private lemma norm_cesaroShiftAvg_le {x : ℕ → X} {B : ℝ} (hB : ∀ k : ℕ, ‖x k‖ ≤ B) (n m : ℕ) :
    ‖SequenceSpace.cesaroShiftAvg x n m‖ ≤ B := by
  have hm_pos : (0 : ℝ) < m + 1 := by positivity
  rw [SequenceSpace.cesaroShiftAvg_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le)]
  refine ((mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hm_pos.le)).trans
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hB (n + i))
      (inv_nonneg.mpr hm_pos.le))).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
    inv_mul_cancel_left₀ hm_pos.ne']

/-- `almostMethod X` satisfies `SatisfiesH3` (with `M = 1`). -/
theorem satisfiesH3_almostMethod : SatisfiesH3 (almostMethod X) :=
  ⟨1, zero_lt_one, fun x hx B hB ↦ by
    rw [one_mul]; set L : X := almostMethod X ⟨x, hx⟩
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨M₀, hM₀⟩ := (rConvergesTo_almostMethod_iff x L).mp ⟨hx, rfl⟩ ε hε
    rw [show L = SequenceSpace.cesaroShiftAvg x 0 M₀ -
      (SequenceSpace.cesaroShiftAvg x 0 M₀ - L) by abel]
    exact (norm_sub_le _ _).trans_lt
      (add_lt_add_of_le_of_lt (norm_cesaroShiftAvg_le hB 0 M₀) (hM₀ M₀ le_rfl 0))⟩

/-- For every regular real summability matrix `A`, `matrixMethod A X` satisfies `SatisfiesH3`. -/
theorem satisfiesH3_matrixMethod {A : ℕ → ℕ → ℝ} (hA : IsRegularRealMatrix A) :
    SatisfiesH3 (matrixMethod A X) := by
  obtain ⟨-, ⟨C, hC⟩, -⟩ := (isRegularRealMatrix_iff A).mp hA
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right C 1), fun x hx B hB ↦ ?_⟩
  have hB0 : 0 ≤ B := (norm_nonneg (x 0)).trans (hB 0)
  obtain ⟨σ, hσ, hL⟩ := (rConvergesTo_matrixMethod_iff A x (matrixMethod A X ⟨x, hx⟩)).mp ⟨hx, rfl⟩
  refine le_of_tendsto hL.norm (Eventually.of_forall fun i ↦ le_of_tendsto (hσ i).norm
    (Eventually.of_forall fun N ↦ ?_))
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum (g := fun j ↦ |A i j| * B) fun j _ ↦ ?_)).trans
    ?_
  · rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hB j) (abs_nonneg _)
  · rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right
      (((hC i).1.sum_le_tsum _ fun _ _ ↦ abs_nonneg _).trans ((hC i).2.trans (le_max_left C 1))) hB0

/-- A sequence `x : ℕ → X` is *`R`-Cauchy* if its shifted tail differences have arbitrarily small
`R`-limits in `R.domain ∩ ℓ_∞(X)`. -/
def IsRCauchy (R : (ℕ → X) →ₗ.[ℝ] X) (x : ℕ → X) : Prop :=
  ∀ ε > 0, ∃ n₀ : ℕ, BddAbove (Set.range fun n : ℕ ↦ ‖x (n + n₀) - x n₀‖) ∧
    ∃ hx : (fun n : ℕ ↦ x (n + n₀) - x n₀) ∈ R.domain, ‖R ⟨fun n : ℕ ↦ x (n + n₀) - x n₀, hx⟩‖ < ε

/-- Property **(h4)** (`R`-completeness): `x ∈ R.domain ∩ ℓ_∞(X)` iff `IsRCauchy R x`. -/
def SatisfiesH4 (R : (ℕ → X) →ₗ.[ℝ] X) : Prop :=
  ∀ x : ℕ → X, (x ∈ R.domain ∧ BddAbove (Set.range fun n : ℕ ↦ ‖x n‖)) ↔ IsRCauchy R x

end NormedSpaceCarrier

/-! ### Theorem 4.2: Counterexample under `(h3)` alone and repaired closed-subspace theorem -/

/-- Zero linear summability method on eventually constant real sequences. -/
def eventuallyConstZeroMethod : (ℕ → ℝ) →ₗ.[ℝ] ℝ where
  domain := {
    carrier := {y : ℕ → ℝ | ∃ N : ℕ, ∀ n ≥ N, y n = y N}
    zero_mem' := ⟨0, fun _ _ ↦ rfl⟩
    add_mem' := fun {y₁ y₂} ⟨N₁, h₁⟩ ⟨N₂, h₂⟩ ↦ ⟨max N₁ N₂, fun n hn ↦ by
      change y₁ n + y₂ n = y₁ (max N₁ N₂) + y₂ (max N₁ N₂)
      rw [h₁ n ((le_max_left _ _).trans hn), h₁ _ (le_max_left _ _),
        h₂ n ((le_max_right _ _).trans hn), h₂ _ (le_max_right _ _)]⟩
    smul_mem' := fun c {y} ⟨N, h⟩ ↦ ⟨N, fun n hn ↦ by change c * y n = c * y N; rw [h n hn]⟩ }
  toFun := 0

/-- `eventuallyConstZeroMethod` satisfies `SatisfiesH3` (with `M = 1`). -/
theorem satisfiesH3_eventuallyConstZeroMethod : SatisfiesH3 eventuallyConstZeroMethod :=
  ⟨1, zero_lt_one, fun x _ B hB ↦ by
    simpa [eventuallyConstZeroMethod] using (norm_nonneg (x 0)).trans (hB 0)⟩

/-- Counterexample showing that under `SatisfiesH3` alone, `{x : WucSeries ℝ | x.1 ∈
SummableMethodSeries ℝ S R}` need not be closed in `WucSeries ℝ`. -/
theorem exists_h3_not_isClosed_summableMethodSeries :
    ∃ (S : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)) (R : (ℕ → ℝ) →ₗ.[ℝ] ℝ),
      IsClosed (S : Set (lp (fun _ : ℕ ↦ ℝ) ∞)) ∧
      Set.range (ZeroAtInftyContinuousMap.toLpInfty ℝ (α := ℕ) (E := ℝ)) ⊆ S ∧
      SatisfiesH3 R ∧ ¬ IsClosed {x : WucSeries ℝ | x.1 ∈ SummableMethodSeries ℝ S R} := by
  refine ⟨⊤, eventuallyConstZeroMethod, isClosed_univ, Set.subset_univ _,
    satisfiesH3_eventuallyConstZeroMethod, fun hclosed ↦ ?_⟩
  let g : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
  have hg_sum : Summable g := summable_geometric_two
  let w₀ : WucSeries ℝ := ⟨g, UcSeries.isWeaklyUnconditionallyCauchy hg_sum⟩
  let u : ℕ → WucSeries ℝ := fun m ↦ ⟨fun k ↦ if k < m then g k else 0,
    UcSeries.isWeaklyUnconditionallyCauchy (hg_sum.of_nonneg_of_le
      (fun _ ↦ by split_ifs <;> positivity) fun _ ↦ by split_ifs <;> [exact le_rfl; positivity])⟩
  have hu_mem : ∀ m : ℕ, (u m).1 ∈ SummableMethodSeries ℝ ⊤ eventuallyConstZeroMethod := by
    intro m a _; refine ⟨0, ⟨⟨m, fun n hn ↦ ?_⟩, rfl⟩⟩
    change (∑ k ∈ Finset.range n, (a : ℕ → ℝ) k • (u m).1 k) =
      ∑ k ∈ Finset.range m, (a : ℕ → ℝ) k • (u m).1 k
    refine (Finset.sum_subset (Finset.range_mono hn) fun k _ hkm ↦ ?_).symm
    have hk : ¬ k < m := fun h ↦ hkm (Finset.mem_range.mpr h); simp [u, hk]
  have hu_lim : Tendsto u atTop (𝓝 w₀) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    have hpow_lim : Tendsto (fun m : ℕ ↦ 2 * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by positivity) (by norm_num)).const_mul 2
    obtain ⟨M, hM⟩ := (hpow_lim.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
    refine ⟨M, fun m hm ↦ ?_⟩; rw [dist_eq_norm]
    refine (WucSeries.norm_le_iff.mpr fun n b hb ↦ ?_).trans_lt (hM m hm)
    let d : ℕ → ℝ := fun i ↦ if m ≤ i then g i else 0
    have hd_sum : Summable d := hg_sum.of_nonneg_of_le
      (fun _ ↦ by dsimp [d]; split_ifs <;> positivity)
      fun _ ↦ by dsimp [d]; split_ifs <;> [exact le_rfl; positivity]
    have hd_tsum : ∑' i : ℕ, d i = 2 * (1 / 2 : ℝ) ^ m := by
      rw [← hd_sum.sum_add_tsum_nat_add m,
        Finset.sum_eq_zero fun i hi ↦ by simp [d, not_le.mpr (Finset.mem_range.mp hi)], zero_add]
      have hrew : (fun i : ℕ ↦ d (i + m)) = fun i : ℕ ↦ (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ i :=
        funext fun i ↦ by simp [d, g, Nat.le_add_left m i, pow_add, mul_comm]
      rw [hrew, tsum_mul_left, tsum_geometric_two, mul_comm]
    have hterm : ∀ i : ℕ, ‖(u m - w₀).1 i‖ = d i := fun i ↦ by
      change ‖(if i < m then g i else 0) - g i‖ = if m ≤ i then g i else 0
      by_cases hi : i < m <;>
        simp [hi, not_le.mpr, not_lt.mp, Real.norm_of_nonneg (by positivity : 0 ≤ g i)]
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)).trans
      ((hd_sum.sum_le_tsum _ fun _ _ ↦ by dsimp [d]; split_ifs <;> positivity).trans hd_tsum.le)
    rw [norm_smul, Real.norm_eq_abs, hterm i]
    exact mul_le_of_le_one_left (by dsimp [d]; split_ifs <;> positivity)
      (hb i (Finset.mem_range.mp hi))
  have hw₀_mem := hclosed.mem_of_tendsto hu_lim (Eventually.of_forall hu_mem)
  let ones : lp (fun _ : ℕ ↦ ℝ) ∞ := ⟨fun _ ↦ 1, memℓp_infty ⟨1, by rintro _ ⟨_, rfl⟩; simp⟩⟩
  obtain ⟨_, ⟨⟨N, hN⟩, -⟩⟩ := hw₀_mem ones trivial
  have heq := hN (N + 1) (Nat.le_succ N)
  simp only [Finset.sum_range_succ, ones, w₀, g, one_smul] at heq
  exact pow_ne_zero N (by norm_num) (by linarith : (1 / 2 : ℝ) ^ N = 0)

section ClosednessAndSigma

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Closedness of the graph of `R` on `ℓ_∞(X)`. -/
def HasClosedBoundedGraph (R : (ℕ → X) →ₗ.[ℝ] X) : Prop :=
  ∀ (y : ℕ → ℕ → X) (y₀ : ℕ → X) (L : ℕ → X) (L₀ : X),
    (∀ m : ℕ, BddAbove (Set.range fun n : ℕ ↦ ‖y m n‖)) →
    BddAbove (Set.range fun n : ℕ ↦ ‖y₀ n‖) → (∀ m : ℕ, RConvergesTo R (y m) (L m)) →
    (∀ ε > 0, ∃ M : ℕ, ∀ m ≥ M, ∀ n : ℕ, ‖y m n - y₀ n‖ < ε) →
    Tendsto L atTop (𝓝 L₀) → RConvergesTo R y₀ L₀

/-- `ordinaryMethod X` has closed bounded graph on `ℓ_∞(X)`. -/
theorem hasClosedBoundedGraph_ordinaryMethod : HasClosedBoundedGraph (ordinaryMethod X) :=
  fun _ _ _ _ _ _ hy hunif hL ↦ (rConvergesTo_ordinaryMethod_iff _ _).mpr
    (tendsto_of_unif_approx (fun m ↦ (rConvergesTo_ordinaryMethod_iff _ _).mp (hy m)) hunif hL)
/-- `idealMethod I hI X` has closed bounded graph on `ℓ_∞(X)` for any proper ideal `I`. -/
theorem hasClosedBoundedGraph_idealMethod {I : Order.Ideal (Set ℕ)} (hI : I.IsProper) :
    HasClosedBoundedGraph (idealMethod I hI X) :=
  fun _ _ _ _ _ _ hy hunif hL ↦ (rConvergesTo_idealMethod_iff hI _ _).mpr
    (tendsto_of_unif_approx (fun m ↦ (rConvergesTo_idealMethod_iff hI _ _).mp (hy m)) hunif hL)
/-- `statisticalMethod X` has closed bounded graph on `ℓ_∞(X)`. -/
theorem hasClosedBoundedGraph_statisticalMethod : HasClosedBoundedGraph (statisticalMethod X) :=
  hasClosedBoundedGraph_idealMethod Order.Ideal.instIsProperStatisticalIdeal
/-- `almostMethod X` has closed bounded graph on `ℓ_∞(X)`. -/
theorem hasClosedBoundedGraph_almostMethod : HasClosedBoundedGraph (almostMethod X) := by
  intro y y₀ L L₀ _ _ hy hunif hL; rw [rConvergesTo_almostMethod_iff]; intro ε hε
  obtain ⟨M₁, hM₁⟩ := hunif (ε / 3) (by positivity)
  obtain ⟨M₂, hM₂⟩ := Metric.tendsto_atTop.mp hL (ε / 3) (by positivity)
  let k := max M₁ M₂
  obtain ⟨M₀, hM₀⟩ := (rConvergesTo_almostMethod_iff _ _).mp (hy k) (ε / 3) (by positivity)
  refine ⟨M₀, fun m hm n ↦ ?_⟩
  have havg : ‖SequenceSpace.cesaroShiftAvg y₀ n m - SequenceSpace.cesaroShiftAvg (y k) n m‖ ≤
      ε / 3 := SequenceSpace.cesaroShiftAvg_sub y₀ (y k) n m ▸ norm_cesaroShiftAvg_le
    (fun j ↦ by simpa [Pi.sub_apply, norm_sub_rev] using (hM₁ k (le_max_left _ _) j).le) n m
  have h3 : ‖L k - L₀‖ < ε / 3 := by simpa [dist_eq_norm] using hM₂ k (le_max_right _ _)
  rw [show SequenceSpace.cesaroShiftAvg y₀ n m - L₀ =
      (SequenceSpace.cesaroShiftAvg y₀ n m - SequenceSpace.cesaroShiftAvg (y k) n m) +
        (SequenceSpace.cesaroShiftAvg (y k) n m - L k) + (L k - L₀) by abel]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans_lt
    ((add_lt_add (add_lt_add_of_le_of_lt havg (hM₀ m hm n)) h3).trans_eq (by ring))

/-- In a real Banach space `X`, under `SatisfiesH3 R` and `HasClosedBoundedGraph R`, the set
`{x : WucSeries X | x.1 ∈ SummableMethodSeries X S R}` is closed in `WucSeries X`. -/
theorem isClosed_summableMethodSeries_of_h3_closed [CompleteSpace X]
    {S : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)} {R : (ℕ → X) →ₗ.[ℝ] X}
    (h3 : SatisfiesH3 R) (hclosed : HasClosedBoundedGraph R) :
    IsClosed {x : WucSeries X | x.1 ∈ SummableMethodSeries X S R} := by
  rw [← isSeqClosed_iff_isClosed]; intro u x₀ hu hlim a ha; obtain ⟨M, hM, hMb⟩ := h3
  let s : ℕ → ℕ → X := fun m n ↦ ∑ k ∈ Finset.range n, a k • (u m).1 k
  let s₀ : ℕ → X := fun n ↦ ∑ k ∈ Finset.range n, a k • x₀.1 k
  choose y hy using fun m ↦ hu m a ha
  have hs_bdd (m : ℕ) : BddAbove (Set.range fun n : ℕ ↦ ‖s m n‖) :=
    ⟨‖a‖ * ‖u m‖, by rintro _ ⟨n, rfl⟩; exact (u m).norm_sum_range_lp_le a n⟩
  have hs₀_bdd : BddAbove (Set.range fun n : ℕ ↦ ‖s₀ n‖) :=
    ⟨‖a‖ * ‖x₀‖, by rintro _ ⟨n, rfl⟩; exact x₀.norm_sum_range_lp_le a n⟩
  have hy_cauchy : CauchySeq y := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    have hpos : 0 < M * (‖a‖ + 1) := by positivity
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (ε / (M * (‖a‖ + 1))) (div_pos hε hpos)
    refine ⟨N, fun p hp q hq ↦ ?_⟩; rw [dist_eq_norm]
    have hdiff := (hy p).sub (hy q)
    have hy_le : ‖y p - y q‖ ≤ M * (‖a‖ * ‖u p - u q‖) := hdiff.apply_eq ▸
      hMb (s p - s q) hdiff.mem_domain (‖a‖ * ‖u p - u q‖) fun n ↦ by
        simpa [s, smul_sub, Finset.sum_sub_distrib] using (u p - u q).norm_sum_range_lp_le a n
    have hu_lt : ‖u p - u q‖ < ε / (M * (‖a‖ + 1)) := by simpa [dist_eq_norm] using hN p hp q hq
    refine (hy_le.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (lt_add_one ‖a‖).le (norm_nonneg _)) hM.le)).trans_lt ?_
    simpa only [← mul_assoc, mul_div_cancel₀ ε hpos.ne'] using mul_lt_mul_of_pos_left hu_lt hpos
  obtain ⟨y₀, hy₀_lim⟩ := cauchySeq_tendsto_of_complete hy_cauchy
  have hunif : ∀ ε > 0, ∃ K : ℕ, ∀ m ≥ K, ∀ n : ℕ, ‖s m n - s₀ n‖ < ε := fun ε hε ↦ by
    have hpos : 0 < ‖a‖ + 1 := by positivity
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hlim (ε / (‖a‖ + 1)) (div_pos hε hpos)
    refine ⟨K, fun m hm n ↦ ?_⟩
    have hu_lt : ‖u m - x₀‖ < ε / (‖a‖ + 1) := by simpa [dist_eq_norm] using hK m hm
    have h1 : ‖s m n - s₀ n‖ ≤ ‖a‖ * ‖u m - x₀‖ := by
      simpa [s, s₀, smul_sub, Finset.sum_sub_distrib] using (u m - x₀).norm_sum_range_lp_le a n
    exact (h1.trans (mul_le_mul_of_nonneg_right (lt_add_one ‖a‖).le (norm_nonneg _))).trans_lt
      ((mul_lt_mul_of_pos_left hu_lt hpos).trans_eq (mul_div_cancel₀ ε hpos.ne'))
  exact ⟨y₀, hclosed s s₀ y y₀ hs_bdd hs₀_bdd hy hunif hy₀_lim⟩

/-! ### Lemma 4.3: Bounded multiplier evaluation operator `Σ_x : S →L[ℝ] X` -/

/-- Bounded linear multiplier evaluation operator `Σ_x : S →L[ℝ] X` associated to `x : WucSeries X`
with `x.1 ∈ SummableMethodSeries X S R` under `SatisfiesH3 R`. -/
noncomputable def sigmaOp (R : (ℕ → X) →ₗ.[ℝ] X) (h3 : SatisfiesH3 R)
    {S : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}
    (x : WucSeries X) (hx : x.1 ∈ SummableMethodSeries X S R) : S →L[ℝ] X :=
  let rConv (a : S) : RConvergesTo R (fun n : ℕ ↦ ∑ k ∈ Finset.range n, (a.1 k) • x.1 k)
      (R ⟨_, (hx a.1 a.2).choose_spec.mem_domain⟩) := ⟨_, rfl⟩
  LinearMap.mkContinuous
    { toFun := fun a ↦ R ⟨fun n ↦ ∑ k ∈ Finset.range n, (a.1 k) • x.1 k,
        (hx a.1 a.2).choose_spec.mem_domain⟩
      map_add' := fun a b ↦ (rConv (a + b)).unique (rConvergesTo_congr ((rConv a).add (rConv b))
        fun _ ↦ by simp [add_smul, Finset.sum_add_distrib])
      map_smul' := fun c a ↦ by
        simpa only [RingHom.id_apply] using (rConv (c • a)).unique
          (rConvergesTo_congr ((rConv a).smul c) fun _ ↦ by simp [mul_smul, Finset.smul_sum]) }
    (Classical.choose h3 * ‖x‖) fun a ↦
      ((Classical.choose_spec h3).2 _ (hx a.1 a.2).choose_spec.mem_domain (‖a.1‖ * ‖x‖)
        fun n ↦ x.norm_sum_range_lp_le a.1 n).trans_eq (by rw [Submodule.norm_coe]; ring)

/-- For every `a : S`, the multiplier partial sums `n ↦ ∑ k ∈ Finset.range n, (a.1 k) • x.1 k`
`R`-converge to `sigmaOp R h3 x hx a`. -/
theorem rConvergesTo_sigmaOp (R : (ℕ → X) →ₗ.[ℝ] X) (h3 : SatisfiesH3 R)
    {S : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)} (x : WucSeries X)
    (hx : x.1 ∈ SummableMethodSeries X S R) (a : S) :
    RConvergesTo R (fun n : ℕ ↦ ∑ k ∈ Finset.range n, (a.1 k) • x.1 k) (sigmaOp R h3 x hx a) :=
  ⟨(hx a.1 a.2).choose_spec.mem_domain, rfl⟩

/-- Uniqueness characterization of `sigmaOp`. -/
theorem sigmaOp_apply_eq_of_rConvergesTo {R : (ℕ → X) →ₗ.[ℝ] X} (h3 : SatisfiesH3 R)
    {S : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)} {x : WucSeries X}
    {hx : x.1 ∈ SummableMethodSeries X S R} {a : S} {L : X}
    (hL : RConvergesTo R (fun n : ℕ ↦ ∑ k ∈ Finset.range n, (a.1 k) • x.1 k) L) :
    sigmaOp R h3 x hx a = L :=
  (rConvergesTo_sigmaOp R h3 x hx a).unique hL

/-- Operator norm bound `‖sigmaOp R h3 x hx‖ ≤ M * ‖x‖` for any `(h3)` constant `M ≥ 0`. -/
theorem norm_sigmaOp_le {R : (ℕ → X) →ₗ.[ℝ] X} (h3 : SatisfiesH3 R) {M : ℝ} (hM : 0 ≤ M)
    (hMb : ∀ (y : ℕ → X) (hy : y ∈ R.domain) (B : ℝ), (∀ n : ℕ, ‖y n‖ ≤ B) → ‖R ⟨y, hy⟩‖ ≤ M * B)
    {S : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)} (x : WucSeries X)
    (hx : x.1 ∈ SummableMethodSeries X S R) : ‖sigmaOp R h3 x hx‖ ≤ M * ‖x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM (norm_nonneg x)) fun a ↦ ?_
  have hconv := rConvergesTo_sigmaOp R h3 x hx a; rw [← hconv.apply_eq]
  exact (hMb _ hconv.mem_domain (‖a.1‖ * ‖x‖) fun n ↦ x.norm_sum_range_lp_le a.1 n).trans_eq
    (by rw [Submodule.norm_coe]; ring)

/-- Subtraction of `sigmaOp` in the WUC series variable `x`. -/
theorem sigmaOp_sub (R : (ℕ → X) →ₗ.[ℝ] X) (h3 : SatisfiesH3 R)
    {S : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)} (x y : WucSeries X)
    (hx : x.1 ∈ SummableMethodSeries X S R) (hy : y.1 ∈ SummableMethodSeries X S R)
    (hxy : (x - y).1 ∈ SummableMethodSeries X S R) :
    sigmaOp R h3 (x - y) hxy = sigmaOp R h3 x hx - sigmaOp R h3 y hy := by
  ext a; exact sigmaOp_apply_eq_of_rConvergesTo h3 (rConvergesTo_congr
    ((rConvergesTo_sigmaOp R h3 x hx a).sub (rConvergesTo_sigmaOp R h3 y hy a)) fun _ ↦ by
      simp only [Pi.sub_apply, WucSeries.val_sub, smul_sub, Finset.sum_sub_distrib])

/-- When `R` is regular and `S` contains `c₀`, `sigmaOp` maps `lp.single ∞ k 1` to `x.1 k`. -/
theorem sigmaOp_apply_single {R : (ℕ → X) →ₗ.[ℝ] X} (h1 : IsRegularMethod R) (h3 : SatisfiesH3 R)
    {S : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}
    (hc0 : Set.range (ZeroAtInftyContinuousMap.toLpInfty ℝ (α := ℕ) (E := ℝ)) ⊆ S)
    (x : WucSeries X) (hx : x.1 ∈ SummableMethodSeries X S R) (k : ℕ) :
    sigmaOp R h3 x hx ⟨lp.single ∞ k 1, SequenceSpace.lp_single_mem_of_c0_subset hc0 k⟩ =
      x.1 k := by
  refine sigmaOp_apply_eq_of_rConvergesTo h3 (h1 _ (x.1 k) ?_)
  refine tendsto_const_nhds.congr' ((eventually_gt_atTop k).mono fun n hn ↦ ?_); symm
  change ∑ j ∈ Finset.range n, (lp.single (E := fun _ : ℕ ↦ ℝ) ∞ k 1 j) • x.1 j = x.1 k
  rw [Finset.sum_eq_single k]
  · simp [lp.single_apply]
  · intro j _ hjk; simp [lp.single_apply, Ne.symm hjk]
  · intro hnot; exact absurd (Finset.mem_range.mpr hn) hnot

/-- Under weak compatibility `SatisfiesH2Weak ρ R` for a regular scalar method `ρ`, `sigmaOp` maps
`lp.single ∞ k 1` to `x.1 k` without assuming `IsRegularMethod R`. -/
theorem sigmaOp_apply_single_of_h2Weak {ρ : (ℕ → ℝ) →ₗ.[ℝ] ℝ} (hρ : IsRegularMethod ρ)
    {R : (ℕ → X) →ₗ.[ℝ] X} (h2 : SatisfiesH2Weak ρ R) (h3 : SatisfiesH3 R)
    {S : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)}
    (hc0 : Set.range (ZeroAtInftyContinuousMap.toLpInfty ℝ (α := ℕ) (E := ℝ)) ⊆ S)
    (x : WucSeries X) (hx : x.1 ∈ SummableMethodSeries X S R) (k : ℕ) :
    sigmaOp R h3 x hx ⟨lp.single ∞ k 1, SequenceSpace.lp_single_mem_of_c0_subset hc0 k⟩ =
      x.1 k := by
  let ek : S := ⟨lp.single ∞ k 1, SequenceSpace.lp_single_mem_of_c0_subset hc0 k⟩
  let u : ℕ → X := fun n ↦ ∑ j ∈ Finset.range n, (ek.1 j) • x.1 j
  have hu_bdd : BddAbove (Set.range fun n : ℕ ↦ ‖u n‖) :=
    ⟨‖ek.1‖ * ‖x‖, by rintro _ ⟨n, rfl⟩; exact x.norm_sum_range_lp_le ek.1 n⟩
  have hu_tendsto : Tendsto u atTop (𝓝 (x.1 k)) := by
    refine tendsto_const_nhds.congr' ((eventually_gt_atTop k).mono fun n hn ↦ ?_); symm
    change ∑ j ∈ Finset.range n, (lp.single (E := fun _ : ℕ ↦ ℝ) ∞ k 1 j) • x.1 j = x.1 k
    rw [Finset.sum_eq_single k]
    · simp [lp.single_apply]
    · intro j _ hjk; simp [lp.single_apply, Ne.symm hjk]
    · intro hnot; exact absurd (Finset.mem_range.mpr hn) hnot
  have hweak₁ : InducedWeakConvergesTo ρ u (sigmaOp R h3 x hx ek) :=
    h2 u (sigmaOp R h3 x hx ek) hu_bdd (rConvergesTo_sigmaOp R h3 x hx ek)
  have hweak₂ : InducedWeakConvergesTo ρ u (x.1 k) := fun f ↦
    hρ _ _ ((f.continuous.tendsto (x.1 k)).comp hu_tendsto)
  exact hweak₁.unique hweak₂

/-- When `R` is regular and `∑ k, (a.1 k) • x.1 k` is summable, `sigmaOp` equals its `tsum`. -/
theorem sigmaOp_apply_eq_tsum {R : (ℕ → X) →ₗ.[ℝ] X} (h1 : IsRegularMethod R) (h3 : SatisfiesH3 R)
    {S : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞)} (x : WucSeries X)
    (hx : x.1 ∈ SummableMethodSeries X S R) (a : S)
    (hsum : Summable (fun k : ℕ ↦ (a.1 k) • x.1 k)) :
    sigmaOp R h3 x hx a = ∑' k : ℕ, (a.1 k) • x.1 k :=
  sigmaOp_apply_eq_of_rConvergesTo h3 (h1 _ _ hsum.hasSum.tendsto_sum_nat)

end ClosednessAndSigma

end Papers.arxiv_2307_02237
