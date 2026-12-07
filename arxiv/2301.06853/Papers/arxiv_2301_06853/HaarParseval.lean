module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedrich Pillichshammer, "The
   BMO-discrepancy suffers from the curse of dimensionality", arXiv:2301.06853,
   https://arxiv.org/abs/2301.06853v3, DOI: https://doi.org/10.1016/j.jco.2023.101739. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_06853.BasicDiscrepancy
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Dyadic Haar Orthonormality and Multidimensional Parseval Identity

Multidimensional dyadic Haar basis normalization $2^{|\mathbf{j}| / 2} h_{\mathbf{j}, \mathbf{m}}$,
$L^2([0, 1)^d)$ orthonormality, level-wise Bessel summability, and multidimensional as well as
one-dimensional Parseval identities on $[0, 1)^d$ and $[0, 1)$, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_06853.normDyadicHaarFun`,
  `Papers.arxiv_2301_06853.normDyadicHaarFun_def`,
  `Papers.arxiv_2301_06853.normDyadicHaarFun_apply`:
  normalized dyadic Haar basis functions $2^{|\mathbf{j}| / 2} h_{\mathbf{j}, \mathbf{m}}$ on
  $[0, 1)^d$.
* `Papers.arxiv_2301_06853.levelEquivShape`,
  `Papers.arxiv_2301_06853.levelEquivShape_apply`,
  `Papers.arxiv_2301_06853.levelEquivShape_symm_zero`,
  `Papers.arxiv_2301_06853.levelEquivShape_symm_succ`:
  equivalence between $\mathbb{N}_{-1} = \{k \in \mathbb{Z} : k \ge -1\}$ and $\mathbb{N}$.
* `Papers.arxiv_2301_06853.setIntegral_unitCube_normDyadicHaarFun_mul_self`,
  `Papers.arxiv_2301_06853.setIntegral_unitCube_normDyadicHaarFun_mul_of_ne`:
  orthonormality of $\{2^{|\mathbf{j}| / 2} h_{\mathbf{j}, \mathbf{m}}\}$ in $L^2([0, 1)^d)$.
* `Papers.arxiv_2301_06853.haarParsevalLevelTerm`,
  `Papers.arxiv_2301_06853.haarParsevalLevelTerm_def`,
  `Papers.arxiv_2301_06853.haarParsevalLevelTerm_nonneg`,
  `Papers.arxiv_2301_06853.summable_haarParsevalLevel`,
  `Papers.arxiv_2301_06853.parseval_dyadicHaar`,
  `Papers.arxiv_2301_06853.setIntegral_unitCube_prod_eq`,
  `Papers.arxiv_2301_06853.parseval_dyadicHaar1D`:
  level-wise energy summability, multidimensional Parseval identity on $[0, 1)^d$, Fubini
  product factorization on $[0, 1)^d$, and one-dimensional Parseval identity on $[0, 1)$.

## Source correspondence

* `main.tex` (`arXiv:2301.06853v3`), lines 139–142.

## Formalization notes

None in this module; see `Papers/arxiv_2301_06853/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2301_06853

open MeasureTheory PaperLib.MeasureTheory Set NumberTheory.Discrepancy
open scoped BigOperators ENNReal BoundedContinuousFunction

/-! ### 1. Normalized Dyadic Haar Basis and Orthonormality -/

/-- Normalized dyadic Haar basis function $2^{|\mathbf{j}| / 2} h_{\mathbf{j}, \mathbf{m}}(x)$ on
$[0, 1)^d$. -/
@[expose] noncomputable def normDyadicHaarFun {d : ℕ} (j : Fin d → ℤ) (m : Fin d → ℕ)
    (x : Fin d → ℝ) : ℝ :=
  Real.sqrt ((2 : ℝ) ^ haarLevelOrder j) * dyadicHaarFun j m x

/-- Definitional unfolding of `normDyadicHaarFun`. -/
theorem normDyadicHaarFun_def {d : ℕ} (j : Fin d → ℤ) (m : Fin d → ℕ) :
    normDyadicHaarFun j m =
      fun x ↦ Real.sqrt ((2 : ℝ) ^ haarLevelOrder j) * dyadicHaarFun j m x := rfl

@[simp, grind =] theorem normDyadicHaarFun_apply {d : ℕ} (j : Fin d → ℤ) (m : Fin d → ℕ)
    (x : Fin d → ℝ) :
    normDyadicHaarFun j m x =
      Real.sqrt ((2 : ℝ) ^ haarLevelOrder j) * dyadicHaarFun j m x := rfl

/-- Order equivalence between `{-1, 0, 1, ...}` and `ℕ` matching `levelToShape`. -/
@[expose] def levelEquivShape : {k : ℤ // -1 ≤ k} ≃ ℕ where
  toFun k := levelToShape k.1
  invFun s := ⟨(s : ℤ) - 1, by omega⟩
  left_inv k := by
    rcases k with ⟨k, hk⟩; rcases eq_or_lt_of_le hk with rfl | hk'
    · rfl
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k)
      ext; change (((levelToShape (n : ℤ) : ℕ) : ℤ) - 1) = (n : ℤ)
      rw [levelToShape_natCast]; push_cast; ring
  right_inv s := by
    cases s with
    | zero => rfl
    | succ n =>
      have h : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
      change levelToShape (((n + 1 : ℕ) : ℤ) - 1) = n + 1
      rw [h, levelToShape_natCast]

@[simp] theorem levelEquivShape_apply (k : {k : ℤ // -1 ≤ k}) :
    levelEquivShape k = levelToShape k.1 := rfl

@[simp] theorem levelEquivShape_symm_zero :
    (levelEquivShape.symm 0 : ℤ) = -1 := rfl

@[simp] theorem levelEquivShape_symm_succ (j : ℕ) :
    (levelEquivShape.symm (j + 1) : ℤ) = (j : ℤ) := by
  change (((j + 1 : ℕ) : ℤ) - 1) = (j : ℤ); push_cast; ring

private lemma toHaarIndex_inj_on_valid {d : ℕ}
    {j j' : Fin d → {k : ℤ // -1 ≤ k}} {m m' : Fin d → ℕ}
    (hEq : toHaarIndex (fun i ↦ (j i : ℤ)) m = toHaarIndex (fun i ↦ (j' i : ℤ)) m') :
    j = j' ∧ m = m' :=
  ⟨funext fun i ↦ levelEquivShape.injective
      (by simpa [levelEquivShape] using congrFun (congrArg HaarIndex.shape hEq) i),
    by simpa using congrArg HaarIndex.pos hEq⟩

/-- Every normalized dyadic Haar basis function on $[0, 1)^d$ has unit $L^2([0, 1)^d)$ norm. -/
theorem setIntegral_unitCube_normDyadicHaarFun_mul_self {d : ℕ}
    {j : Fin d → {k : ℤ // -1 ≤ k}} {m : Fin d → ℕ}
    (hm : m ∈ dyadicPosFinset (fun i ↦ (j i : ℤ))) :
    ∫ x in unitCube d,
      normDyadicHaarFun (fun i ↦ (j i : ℤ)) m x *
        normDyadicHaarFun (fun i ↦ (j i : ℤ)) m x = 1 := by
  set J : Fin d → ℤ := fun i ↦ (j i : ℤ)
  have hmul (x : Fin d → ℝ) :
      normDyadicHaarFun J m x * normDyadicHaarFun J m x =
        (2 : ℝ) ^ haarLevelOrder J *
          ((toHaarIndex J m).haarFun x * (toHaarIndex J m).haarFun x) := by
    rw [normDyadicHaarFun_apply, dyadicHaarFun_eq_haarFun]
    nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ (2 : ℝ) ^ haarLevelOrder J by positivity)]
  simp_rw [hmul]
  rw [integral_const_mul, ← haarInner_def, ← haarNormSq_def, haarNormSq_toHaarIndex hm,
    mul_inv_cancel₀ (by positivity)]

/-- Distinct normalized dyadic Haar basis functions on $[0, 1)^d$ are orthogonal in
$L^2([0, 1)^d)$. -/
theorem setIntegral_unitCube_normDyadicHaarFun_mul_of_ne {d : ℕ}
    {j j' : Fin d → {k : ℤ // -1 ≤ k}} {m m' : Fin d → ℕ}
    (hm : m ∈ dyadicPosFinset (fun i ↦ (j i : ℤ)))
    (hm' : m' ∈ dyadicPosFinset (fun i ↦ (j' i : ℤ)))
    (hne : (j, m) ≠ (j', m')) :
    ∫ x in unitCube d,
      normDyadicHaarFun (fun i ↦ (j i : ℤ)) m x *
        normDyadicHaarFun (fun i ↦ (j' i : ℤ)) m' x = 0 := by
  set J : Fin d → ℤ := fun i ↦ (j i : ℤ)
  set J' : Fin d → ℤ := fun i ↦ (j' i : ℤ)
  have hHne : toHaarIndex J m ≠ toHaarIndex J' m' := fun hEq ↦
    hne (Prod.ext (toHaarIndex_inj_on_valid hEq).1 (toHaarIndex_inj_on_valid hEq).2)
  have hmul (x : Fin d → ℝ) :
      normDyadicHaarFun J m x * normDyadicHaarFun J' m' x =
        (Real.sqrt ((2 : ℝ) ^ haarLevelOrder J) * Real.sqrt ((2 : ℝ) ^ haarLevelOrder J')) *
          ((toHaarIndex J m).haarFun x * (toHaarIndex J' m').haarFun x) := by
    rw [normDyadicHaarFun_apply, normDyadicHaarFun_apply, dyadicHaarFun_eq_haarFun,
      dyadicHaarFun_eq_haarFun]; ring
  simp_rw [hmul]
  rw [integral_const_mul,
    setIntegral_haarFun_mul_haarFun_of_ne (toHaarIndex_inUnitCube_iff.mpr hm)
      (toHaarIndex_inUnitCube_iff.mpr hm') hHne, mul_zero]

/-! ### 2. Multidimensional and One-Dimensional Parseval Identities -/

/-- Haar Parseval energy contribution at dyadic level $\mathbf{j} \in \mathbb{N}_{-1}^d$. -/
noncomputable def haarParsevalLevelTerm {d : ℕ} (f : (Fin d → ℝ) → ℝ)
    (j : Fin d → {k : ℤ // -1 ≤ k}) : ℝ :=
  (2 : ℝ) ^ haarLevelOrder (fun i ↦ (j i : ℤ)) *
    ∑ m ∈ dyadicPosFinset (fun i ↦ (j i : ℤ)),
      |haarCoeffPair f (fun i ↦ (j i : ℤ)) m| ^ 2

/-- Definitional unfolding of `haarParsevalLevelTerm`. -/
theorem haarParsevalLevelTerm_def {d : ℕ} (f : (Fin d → ℝ) → ℝ)
    (j : Fin d → {k : ℤ // -1 ≤ k}) :
    haarParsevalLevelTerm f j =
      (2 : ℝ) ^ haarLevelOrder (fun i ↦ (j i : ℤ)) *
        ∑ m ∈ dyadicPosFinset (fun i ↦ (j i : ℤ)),
          |haarCoeffPair f (fun i ↦ (j i : ℤ)) m| ^ 2 := by
  rw [haarParsevalLevelTerm]

/-- Nonnegativity of each dyadic Haar Parseval level energy term. -/
theorem haarParsevalLevelTerm_nonneg {d : ℕ} (f : (Fin d → ℝ) → ℝ)
    (j : Fin d → {k : ℤ // -1 ≤ k}) : 0 ≤ haarParsevalLevelTerm f j :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private def levelHaarEmb {d : ℕ} (j : Fin d → {k : ℤ // -1 ≤ k}) :
    (Fin d → ℕ) ↪ HaarIndex d :=
  ⟨fun m ↦ toHaarIndex (fun i ↦ (j i : ℤ)) m, fun _ _ h ↦ (toHaarIndex_inj_on_valid h).2⟩

private lemma haarParsevalLevelTerm_eq_sum_haarInner {d : ℕ} (f : (Fin d → ℝ) → ℝ)
    (j : Fin d → {k : ℤ // -1 ≤ k}) :
    haarParsevalLevelTerm f j =
      ∑ H ∈ (dyadicPosFinset (fun i ↦ (j i : ℤ))).map (levelHaarEmb j),
        (haarInner f H) ^ 2 / haarNormSq H := by
  rw [haarParsevalLevelTerm, Finset.sum_map, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  change _ = (haarInner f (toHaarIndex (fun i ↦ (j i : ℤ)) m)) ^ 2 /
    haarNormSq (toHaarIndex (fun i ↦ (j i : ℤ)) m)
  rw [haarNormSq_toHaarIndex hm, ← haarCoeffPair_eq_haarInner, sq_abs, div_inv_eq_mul, mul_comm]

private lemma levelHaarEmb_pairwiseDisjoint {d : ℕ}
    (S : Finset (Fin d → {k : ℤ // -1 ≤ k})) :
    (S : Set (Fin d → {k : ℤ // -1 ≤ k})).PairwiseDisjoint
      fun j ↦ (dyadicPosFinset (fun i ↦ (j i : ℤ))).map (levelHaarEmb j) := by
  intro j₁ _ j₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
  intro H h1 h2; rw [Finset.mem_map] at h1 h2
  rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, hEq⟩
  exact hne (toHaarIndex_inj_on_valid hEq).1.symm

private lemma sum_haarParsevalLevelTerm_le {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : MemLp f 2 (volume.restrict (unitCube d)))
    (S : Finset (Fin d → {k : ℤ // -1 ≤ k})) :
    ∑ j ∈ S, haarParsevalLevelTerm f j ≤ ∫ x in unitCube d, (f x) ^ 2 := by
  let F : Finset (HaarIndex d) :=
    S.biUnion fun j ↦ (dyadicPosFinset (fun i ↦ (j i : ℤ))).map (levelHaarEmb j)
  have hF : ∀ H ∈ F, H.InUnitCube := fun H hH ↦ by
    rcases Finset.mem_biUnion.mp hH with ⟨j, _, hHm⟩
    rcases Finset.mem_map.mp hHm with ⟨m, hm, rfl⟩
    exact toHaarIndex_inUnitCube_iff.mpr hm
  rw [show ∑ j ∈ S, haarParsevalLevelTerm f j = ∑ H ∈ F, (haarInner f H) ^ 2 / haarNormSq H by
    rw [Finset.sum_biUnion (levelHaarEmb_pairwiseDisjoint S)]
    exact Finset.sum_congr rfl fun j _ ↦ haarParsevalLevelTerm_eq_sum_haarInner f j]
  exact haar_bessel_inequality hF hf.integrable_sq hf.aestronglyMeasurable

/-- Summability over levels $\mathbf{j} \in \mathbb{N}_{-1}^d$ of the dyadic Haar Parseval
level energies of any $f \in L^2([0, 1)^d)$. -/
theorem summable_haarParsevalLevel {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : MemLp f 2 (volume.restrict (unitCube d))) :
    Summable (fun j : Fin d → {k : ℤ // -1 ≤ k} ↦
      (2 : ℝ) ^ haarLevelOrder (fun i ↦ (j i : ℤ)) *
        ∑ m ∈ dyadicPosFinset (fun i ↦ (j i : ℤ)),
          |haarCoeffPair f (fun i ↦ (j i : ℤ)) m| ^ 2) :=
  summable_of_sum_le (haarParsevalLevelTerm_nonneg f) (sum_haarParsevalLevelTerm_le hf)

private lemma integrableOn_mul_haarFun_of_memLp {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : MemLp f 2 (volume.restrict (unitCube d))) (H : HaarIndex d) :
    IntegrableOn (fun y ↦ f y * H.haarFun y) (unitCube d) volume := by
  have hdom : IntegrableOn (fun y ↦ (f y) ^ 2 + 1) (unitCube d) volume :=
    hf.integrable_sq.add (integrableOn_const (by rw [volume_unitCube]; exact ENNReal.one_ne_top))
  refine hdom.mono' (hf.aestronglyMeasurable.mul H.measurable_haarFun.aestronglyMeasurable) ?_
  filter_upwards with y; rw [Real.norm_eq_abs, abs_mul]
  have h1 : |f y| * |H.haarFun y| ≤ |f y| := by
    simpa using mul_le_mul_of_nonneg_left (H.abs_haarFun_le_one y) (abs_nonneg (f y))
  exact h1.trans (by nlinarith [sq_nonneg (|f y| - 1), sq_abs (f y), abs_nonneg (f y)])

private lemma integrableOn_haarFun_mul {d : ℕ} (H₁ H₂ : HaarIndex d) :
    IntegrableOn (fun y ↦ H₁.haarFun y * H₂.haarFun y) (unitCube d) volume := by
  refine IntegrableOn.of_bound (by rw [volume_unitCube]; exact ENNReal.one_lt_top)
    (H₁.measurable_haarFun.mul H₂.measurable_haarFun).aestronglyMeasurable 1 ?_
  filter_upwards with y; rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul (H₁.abs_haarFun_le_one y) (H₂.abs_haarFun_le_one y) (abs_nonneg _)
    zero_le_one).trans_eq (one_mul 1)

private lemma haar_proj_error_le_span {d : ℕ} {F : Finset (HaarIndex d)}
    (hF : ∀ H ∈ F, H.InUnitCube) {f : (Fin d → ℝ) → ℝ}
    (hf : MemLp f 2 (volume.restrict (unitCube d))) (a : HaarIndex d → ℝ) :
    (∫ y in unitCube d, (f y) ^ 2) - ∑ H ∈ F, (haarInner f H) ^ 2 / haarNormSq H ≤
      ∫ y in unitCube d, (f y - ∑ H ∈ F, a H * H.haarFun y) ^ 2 := by
  let g (y : Fin d → ℝ) : ℝ := ∑ H ∈ F, a H * H.haarFun y
  have hfg_eq : (fun y ↦ 2 * (f y * g y)) =
      fun y ↦ 2 * ∑ H ∈ F, a H * (f y * H.haarFun y) := by
    ext y; dsimp only [g]; rw [Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hg2_eq : (fun y ↦ (g y) ^ 2) =
      fun y ↦ ∑ H₁ ∈ F, ∑ H₂ ∈ F, (a H₁ * a H₂) * (H₁.haarFun y * H₂.haarFun y) := by
    ext y; dsimp only [g]; rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hfg : IntegrableOn (fun y ↦ 2 * (f y * g y)) (unitCube d) volume := by
    rw [hfg_eq]
    exact (integrable_finsetSum F fun H _ ↦
      (integrableOn_mul_haarFun_of_memLp hf H).const_mul (a H)).const_mul 2
  have hg2 : IntegrableOn (fun y ↦ (g y) ^ 2) (unitCube d) volume := by
    rw [hg2_eq]
    exact integrable_finsetSum F fun H₁ _ ↦ integrable_finsetSum F fun H₂ _ ↦
      (integrableOn_haarFun_mul H₁ H₂).const_mul (a H₁ * a H₂)
  have hcross : ∫ y in unitCube d, 2 * (f y * g y) = 2 * ∑ H ∈ F, a H * haarInner f H := by
    rw [hfg_eq, integral_const_mul,
      integral_finsetSum F fun H _ ↦ (integrableOn_mul_haarFun_of_memLp hf H).const_mul (a H)]
    congr 1; exact Finset.sum_congr rfl fun H _ ↦ by rw [integral_const_mul, ← haarInner_def]
  have hdiag : ∫ y in unitCube d, (g y) ^ 2 = ∑ H ∈ F, (a H) ^ 2 * haarNormSq H := by
    rw [hg2_eq, integral_finsetSum F fun H₁ _ ↦ integrable_finsetSum F fun H₂ _ ↦
      (integrableOn_haarFun_mul H₁ H₂).const_mul (a H₁ * a H₂)]
    refine Finset.sum_congr rfl fun H₁ hH₁ ↦ ?_
    rw [integral_finsetSum F fun H₂ _ ↦
      (integrableOn_haarFun_mul H₁ H₂).const_mul (a H₁ * a H₂), Finset.sum_eq_single H₁]
    · rw [integral_const_mul, ← haarInner_def, ← haarNormSq_def]; ring
    · intro H₂ hH₂ hne
      rw [integral_const_mul,
        setIntegral_haarFun_mul_haarFun_of_ne (hF H₁ hH₁) (hF H₂ hH₂) hne.symm, mul_zero]
    · exact fun hnot ↦ (hnot hH₁).elim
  have hsplit : ∫ y in unitCube d, (f y - g y) ^ 2 =
      (∫ y in unitCube d, (f y) ^ 2) - (∫ y in unitCube d, 2 * (f y * g y)) +
        ∫ y in unitCube d, (g y) ^ 2 := by
    have hf2_int : IntegrableOn (fun y ↦ f y ^ 2) (unitCube d) volume := hf.integrable_sq
    have hf_sub : IntegrableOn (fun y ↦ f y ^ 2 - 2 * (f y * g y)) (unitCube d) volume :=
      hf2_int.sub hfg
    calc ∫ y in unitCube d, (f y - g y) ^ 2
        = ∫ y in unitCube d, (f y ^ 2 - 2 * (f y * g y)) + g y ^ 2 :=
          setIntegral_congr_fun (measurableSet_unitCube d) fun y _ ↦ by ring
      _ = (∫ y in unitCube d, (f y ^ 2 - 2 * (f y * g y))) + ∫ y in unitCube d, g y ^ 2 :=
          integral_add hf_sub hg2
      _ = (∫ y in unitCube d, f y ^ 2) - (∫ y in unitCube d, 2 * (f y * g y)) +
            ∫ y in unitCube d, g y ^ 2 := by
          rw [integral_sub hf2_int hfg]
  change _ ≤ ∫ y in unitCube d, (f y - g y) ^ 2
  rw [hsplit, hcross, hdiag]
  have hle : ∑ H ∈ F, (2 * (a H * haarInner f H) - (a H) ^ 2 * haarNormSq H) ≤
      ∑ H ∈ F, (haarInner f H) ^ 2 / haarNormSq H :=
    Finset.sum_le_sum fun H hH ↦ by
      rw [le_div_iff₀ (haarNormSq_pos (hF H hH))]
      nlinarith [sq_nonneg (a H * haarNormSq H - haarInner f H)]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hle; linarith

private lemma indicator_dyadicInterval1D_eq_sum_haar1D (ℓ : ℕ) :
    ∀ (a : ℤ), 0 ≤ a → a < (2 : ℤ) ^ ℓ →
      ∃ c : ℕ → ℕ → ℝ, ∀ x : ℝ,
        (dyadicInterval1D (ℓ : ℤ) a).indicator (1 : ℝ → ℝ) x =
          ∑ s ∈ Finset.range (ℓ + 1),
            ∑ p ∈ Finset.range (haarPosBound s), c s p * haar1D s p x := by
  induction ℓ with
  | zero =>
    intro a ha0 ha1
    have ha : a = 0 := by omega
    subst ha
    refine ⟨fun _ _ ↦ 1, fun x ↦ ?_⟩
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, haarPosBound_zero, one_mul,
      haar1D_zero, Nat.cast_zero]
    have hset : dyadicInterval1D (0 : ℤ) 0 = Set.Ico (0 : ℝ) 1 := by
      ext y; simp [dyadicInterval1D_def]
    rw [hset]
  | succ ℓ ih =>
    intro a ha0 ha1
    let b : ℤ := a / 2
    have hb0 : 0 ≤ b := Int.ediv_nonneg ha0 (by norm_num)
    have hb1 : b < (2 : ℤ) ^ ℓ := by
      have : (2 : ℤ) ^ (ℓ + 1) = 2 * (2 : ℤ) ^ ℓ := by ring
      omega
    obtain ⟨c₀, hc₀⟩ := ih b hb0 hb1
    have hbnat : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb0
    have hb_lt : b.toNat < 2 ^ ℓ := by
      have hlt : (b.toNat : ℤ) < (2 : ℤ) ^ ℓ := by rwa [hbnat]
      exact_mod_cast hlt
    have hstep (x : ℝ) :
        (dyadicInterval1D (ℓ : ℤ) b).indicator (1 : ℝ → ℝ) x =
          (dyadicInterval1D ((ℓ : ℤ) + 1) (2 * b)).indicator (1 : ℝ → ℝ) x +
            (dyadicInterval1D ((ℓ : ℤ) + 1) (2 * b + 1)).indicator (1 : ℝ → ℝ) x := by
      rw [dyadicInterval1D_eq_even_union_odd,
        Set.indicator_union_of_disjoint (disjoint_dyadicInterval1DEven_odd (ℓ : ℤ) b),
        dyadicInterval1DEven_def, dyadicInterval1DOdd_def]
    have hhaar (x : ℝ) :
        haar1D (ℓ + 1) b.toNat x =
          (dyadicInterval1D ((ℓ : ℤ) + 1) (2 * b)).indicator (1 : ℝ → ℝ) x -
            (dyadicInterval1D ((ℓ : ℤ) + 1) (2 * b + 1)).indicator (1 : ℝ → ℝ) x := by
      rw [haar1D_succ, hbnat]
    have hmod : a = 2 * b ∨ a = 2 * b + 1 := by omega
    rcases hmod with ha_eq | ha_eq
    · refine ⟨fun s p ↦ if s = ℓ + 1 then (if p = b.toNat then (1 / 2 : ℝ) else 0)
        else (1 / 2 : ℝ) * c₀ s p, fun x ↦ ?_⟩
      rw [Finset.sum_range_succ]
      dsimp only
      simp only [↓reduceIte]
      have hlast : ∑ p ∈ Finset.range (haarPosBound (ℓ + 1)),
          (if p = b.toNat then (1 / 2 : ℝ) else 0) * haar1D (ℓ + 1) p x =
          (1 / 2 : ℝ) * haar1D (ℓ + 1) b.toNat x := by
        rw [Finset.sum_eq_single b.toNat]
        · simp
        · intro p _ hp; simp [hp]
        · intro hnot; rw [haarPosBound_succ, Finset.mem_range] at hnot; exact (hnot hb_lt).elim
      rw [hlast]
      have hprev : ∑ s ∈ Finset.range (ℓ + 1), ∑ p ∈ Finset.range (haarPosBound s),
          (if s = ℓ + 1 then (if p = b.toNat then (1 / 2 : ℝ) else 0)
            else (1 / 2 : ℝ) * c₀ s p) * haar1D s p x =
          (1 / 2 : ℝ) * (dyadicInterval1D (ℓ : ℤ) b).indicator (1 : ℝ → ℝ) x := by
        rw [hc₀ x, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hne : s ≠ ℓ + 1 := (Finset.mem_range.mp hs).ne
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp [hne, mul_assoc]
      rw [hprev, ha_eq, hstep x, hhaar x, Nat.cast_add, Nat.cast_one]; ring
    · refine ⟨fun s p ↦ if s = ℓ + 1 then (if p = b.toNat then -(1 / 2 : ℝ) else 0)
        else (1 / 2 : ℝ) * c₀ s p, fun x ↦ ?_⟩
      rw [Finset.sum_range_succ]
      dsimp only
      simp only [↓reduceIte]
      have hlast : ∑ p ∈ Finset.range (haarPosBound (ℓ + 1)),
          (if p = b.toNat then -(1 / 2 : ℝ) else 0) * haar1D (ℓ + 1) p x =
          -(1 / 2 : ℝ) * haar1D (ℓ + 1) b.toNat x := by
        rw [Finset.sum_eq_single b.toNat]
        · simp
        · intro p _ hp; simp [hp]
        · intro hnot; rw [haarPosBound_succ, Finset.mem_range] at hnot; exact (hnot hb_lt).elim
      rw [hlast]
      have hprev : ∑ s ∈ Finset.range (ℓ + 1), ∑ p ∈ Finset.range (haarPosBound s),
          (if s = ℓ + 1 then (if p = b.toNat then -(1 / 2 : ℝ) else 0)
            else (1 / 2 : ℝ) * c₀ s p) * haar1D s p x =
          (1 / 2 : ℝ) * (dyadicInterval1D (ℓ : ℤ) b).indicator (1 : ℝ → ℝ) x := by
        rw [hc₀ x, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hne : s ≠ ℓ + 1 := (Finset.mem_range.mp hs).ne
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp [hne, mul_assoc]
      rw [hprev, ha_eq, hstep x, hhaar x, Nat.cast_add, Nat.cast_one]; ring

private lemma indicator_dyadicBox_eq_sum_haarFinset {d h : ℕ} {B : DyadicBox d}
    (hB : B.SubUnitCube) (hord : B.totalOrder ≤ h) (x : Fin d → ℝ) :
    B.toSet.indicator (1 : (Fin d → ℝ) → ℝ) x =
      ∑ H ∈ haarFinset d 0 h, haarCoeff (B.toSet.indicator 1) H * H.haarFun x := by
  have h1d (i : Fin d) :=
    indicator_dyadicInterval1D_eq_sum_haar1D (B.order i) (B.pos i) (hB i).1 (hB i).2
  choose c₁ hc₁ using h1d
  let c (H : HaarIndex d) : ℝ :=
    if ∀ i, H.shape i ≤ B.order i then ∏ i, c₁ i (H.shape i) (H.pos i) else 0
  have hexp (y : Fin d → ℝ) :
      B.toSet.indicator (1 : (Fin d → ℝ) → ℝ) y =
        ∑ H ∈ haarFinset d 0 h, c H * H.haarFun y := by
    have hind : B.toSet.indicator (1 : (Fin d → ℝ) → ℝ) y =
        ∏ i : Fin d,
          (dyadicInterval1D (B.order i) (B.pos i)).indicator (1 : ℝ → ℝ) (y i) := by
      by_cases hy : y ∈ B.toSet
      · rw [Set.indicator_of_mem hy, Pi.one_apply]
        exact (Finset.prod_eq_one fun i _ ↦ by
          rw [Set.indicator_of_mem (DyadicBox.mem_toSet.mp hy i), Pi.one_apply]).symm
      · rw [Set.indicator_of_notMem hy]
        rw [DyadicBox.mem_toSet, not_forall] at hy; obtain ⟨i, hi⟩ := hy
        exact (Finset.prod_eq_zero (Finset.mem_univ i)
          (Set.indicator_of_notMem hi (1 : ℝ → ℝ))).symm
    rw [hind]
    simp_rw [hc₁]
    let S : Finset (Fin d → ℕ) :=
      Fintype.piFinset fun i : Fin d ↦ Finset.range (B.order i + 1)
    let P (s : Fin d → ℕ) : Finset (Fin d → ℕ) :=
      Fintype.piFinset fun i : Fin d ↦ Finset.range (haarPosBound (s i))
    have hprod_eq : (∏ i : Fin d, ∑ s ∈ Finset.range (B.order i + 1),
        ∑ p ∈ Finset.range (haarPosBound s), c₁ i s p * haar1D s p (y i)) =
        ∑ s ∈ S, ∑ p ∈ P s,
          (∏ i : Fin d, c₁ i (s i) (p i)) * (⟨s, p⟩ : HaarIndex d).haarFun y := by
      rw [Finset.prod_univ_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.prod_univ_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [HaarIndex.haarFun_def, ← Finset.prod_mul_distrib]
    rw [hprod_eq]
    have hsigma : ∑ s ∈ S, ∑ p ∈ P s,
          (∏ i : Fin d, c₁ i (s i) (p i)) * (⟨s, p⟩ : HaarIndex d).haarFun y =
        ∑ sp ∈ S.sigma P,
          (∏ i : Fin d, c₁ i (sp.1 i) (sp.2 i)) * (⟨sp.1, sp.2⟩ : HaarIndex d).haarFun y :=
      (Finset.sum_sigma S P fun sp ↦
        (∏ i : Fin d, c₁ i (sp.1 i) (sp.2 i)) * (⟨sp.1, sp.2⟩ : HaarIndex d).haarFun y).symm
    rw [hsigma]
    let emb : (Σ _ : Fin d → ℕ, Fin d → ℕ) ↪ HaarIndex d :=
      ⟨fun sp ↦ ⟨sp.1, sp.2⟩, fun ⟨s₁, p₁⟩ ⟨s₂, p₂⟩ h ↦ by cases h; rfl⟩
    have hsub : (S.sigma P).map emb ⊆ haarFinset d 0 h := by
      intro H hH
      rcases Finset.mem_map.mp hH with ⟨sp, hsp, rfl⟩
      rw [Finset.mem_sigma] at hsp
      have hs : ∀ i, sp.1 i ≤ B.order i := fun i ↦
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hsp.1 i))
      have hp : ∀ i, sp.2 i < haarPosBound (sp.1 i) := fun i ↦
        Finset.mem_range.mp (Fintype.mem_piFinset.mp hsp.2 i)
      rw [mem_haarFinset_iff]
      refine ⟨hp, Nat.zero_le _, ?_⟩
      rw [HaarIndex.totalOrder_def]
      exact (Finset.sum_le_sum fun i _ ↦ hs i).trans (by rwa [← DyadicBox.totalOrder_def])
    calc ∑ sp ∈ S.sigma P,
            (∏ i : Fin d, c₁ i (sp.1 i) (sp.2 i)) * (⟨sp.1, sp.2⟩ : HaarIndex d).haarFun y
        = ∑ H ∈ (S.sigma P).map emb, c H * H.haarFun y := by
          rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun sp hsp ↦ ?_
          rw [Finset.mem_sigma] at hsp
          have hs : ∀ i, sp.1 i ≤ B.order i := fun i ↦
            Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hsp.1 i))
          change (∏ i, c₁ i (sp.1 i) (sp.2 i)) * (⟨sp.1, sp.2⟩ : HaarIndex d).haarFun y =
            c ⟨sp.1, sp.2⟩ * (⟨sp.1, sp.2⟩ : HaarIndex d).haarFun y
          simp [c, hs]
      _ = ∑ H ∈ haarFinset d 0 h, c H * H.haarFun y := by
          refine Finset.sum_subset hsub fun H hH hnot ↦ ?_
          have hnot_le : ¬ ∀ i, H.shape i ≤ B.order i := by
            intro hle
            apply hnot
            refine Finset.mem_map.mpr
              ⟨⟨H.shape, H.pos⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, rfl⟩
            · exact Fintype.mem_piFinset.mpr fun i ↦
                Finset.mem_range.mpr (Nat.lt_succ_of_le (hle i))
            · exact Fintype.mem_piFinset.mpr fun i ↦
                Finset.mem_range.mpr ((mem_haarFinset_iff.mp hH).1 i)
          simp [c, hnot_le]
  have hcoeff (H₀ : HaarIndex d) (hH₀ : H₀ ∈ haarFinset d 0 h) :
      c H₀ = haarCoeff (B.toSet.indicator 1) H₀ := by
    have hH₀_in : H₀.InUnitCube := (mem_haarFinset_iff.mp hH₀).1
    have hinner : haarInner (B.toSet.indicator 1) H₀ = c H₀ * haarNormSq H₀ := by
      rw [haarInner_def]
      have hfun : (fun y ↦ B.toSet.indicator (1 : (Fin d → ℝ) → ℝ) y * H₀.haarFun y) =
          fun y ↦ ∑ H ∈ haarFinset d 0 h, c H * (H.haarFun y * H₀.haarFun y) := by
        ext y; rw [hexp y, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hfun, integral_finsetSum (haarFinset d 0 h) fun H _ ↦
        (integrableOn_haarFun_mul H H₀).const_mul (c H), Finset.sum_eq_single H₀]
      · rw [integral_const_mul, ← haarInner_def, ← haarNormSq_def]
      · intro H hH hne
        rw [integral_const_mul,
          setIntegral_haarFun_mul_haarFun_of_ne (mem_haarFinset_iff.mp hH).1 hH₀_in hne, mul_zero]
      · intro hnot; exact (hnot hH₀).elim
    rw [haarCoeff_def, hinner, mul_div_cancel_right₀ _ (haarNormSq_pos hH₀_in).ne']
  rw [hexp x]
  exact Finset.sum_congr rfl fun H hH ↦ by rw [hcoeff H hH]

private lemma exists_haarFinset_approx_continuous {d : ℕ} (φ : (Fin d → ℝ) → ℝ)
    (hφ : Continuous φ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (h : ℕ) (a : HaarIndex d → ℝ),
      (∀ x ∈ unitCube d, |φ x - ∑ H ∈ haarFinset d 0 h, a H * H.haarFun x| ≤ δ) ∧
      IntegrableOn (fun x ↦ (φ x - ∑ H ∈ haarFinset d 0 h, a H * H.haarFun x) ^ 2)
        (unitCube d) volume := by
  obtain ⟨r, hr, hrφ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hφ.continuousOn) δ hδ
  obtain ⟨ℓ, hℓ⟩ := exists_nat_gt r⁻¹
  have hr2 : (2 : ℝ) ^ (-(ℓ : ℤ)) < r := by
    have h2gt : (ℓ : ℝ) < (2 : ℝ) ^ ℓ := by exact_mod_cast Nat.lt_two_pow_self
    rw [zpow_neg, zpow_natCast, inv_lt_comm₀ (by positivity) hr]; exact hℓ.trans h2gt
  let grid : Finset (Fin d → ℕ) := Fintype.piFinset fun _ : Fin d ↦ Finset.range (2 ^ ℓ)
  let box (q : Fin d → ℕ) : DyadicBox d := ⟨fun _ ↦ ℓ, fun i ↦ (q i : ℤ)⟩
  let corner (q : Fin d → ℕ) : Fin d → ℝ := fun i ↦ (q i : ℝ) * (2 : ℝ) ^ (-(ℓ : ℤ))
  have hbox_sub {q : Fin d → ℕ} (hq : q ∈ grid) : (box q).SubUnitCube := fun i ↦
    ⟨Int.natCast_nonneg _, by
      have hqi := Finset.mem_range.mp (Fintype.mem_piFinset.mp hq i)
      simpa [box] using (by exact_mod_cast hqi : (q i : ℤ) < 2 ^ ℓ)⟩
  let a (H : HaarIndex d) : ℝ :=
    ∑ q ∈ grid, φ (corner q) * haarCoeff ((box q).toSet.indicator 1) H
  have hstep_eq (x : Fin d → ℝ) :
      ∑ H ∈ haarFinset d 0 (d * ℓ), a H * H.haarFun x =
        ∑ q ∈ grid, φ (corner q) * (box q).toSet.indicator (1 : (Fin d → ℝ) → ℝ) x := by
    calc ∑ H ∈ haarFinset d 0 (d * ℓ),
            (∑ q ∈ grid, φ (corner q) * haarCoeff ((box q).toSet.indicator 1) H) * H.haarFun x
        = ∑ H ∈ haarFinset d 0 (d * ℓ), ∑ q ∈ grid,
            φ (corner q) * (haarCoeff ((box q).toSet.indicator 1) H * H.haarFun x) :=
          Finset.sum_congr rfl fun _ _ ↦ by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ q ∈ grid, φ (corner q) *
            ∑ H ∈ haarFinset d 0 (d * ℓ),
              haarCoeff ((box q).toSet.indicator 1) H * H.haarFun x := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ q ∈ grid, φ (corner q) * (box q).toSet.indicator (1 : (Fin d → ℝ) → ℝ) x :=
          Finset.sum_congr rfl fun q hq ↦ by
            rw [← indicator_dyadicBox_eq_sum_haarFinset (hbox_sub hq)
              (by simp [box, DyadicBox.totalOrder_def]) x]
  have hbd : ∀ x ∈ unitCube d,
      |φ x - ∑ H ∈ haarFinset d 0 (d * ℓ), a H * H.haarFun x| ≤ δ := by
    intro x hx; rw [hstep_eq x]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
    let qx : Fin d → ℕ := fun i ↦ ⌊x i * (2 : ℝ) ^ ℓ⌋₊
    have hqx_grid : qx ∈ grid := Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr <| by
      have hxi := mem_unitCube.mp hx i
      rw [Nat.floor_lt (mul_nonneg hxi.1 h2pos.le)]
      simpa using mul_lt_mul_of_pos_right hxi.2 h2pos
    have hx_mem : x ∈ (box qx).toSet := DyadicBox.mem_toSet.mpr fun i ↦ by
      have hxi := mem_unitCube.mp hx i
      change x i ∈ dyadicInterval1D (ℓ : ℤ) (qx i : ℤ)
      rw [mem_dyadicInterval1D, zpow_neg, zpow_natCast, ← div_eq_mul_inv, ← div_eq_mul_inv,
        div_le_iff₀ h2pos, lt_div_iff₀ h2pos]
      exact ⟨Nat.floor_le (mul_nonneg hxi.1 h2pos.le), Nat.lt_floor_add_one _⟩
    have hsum_single :
        ∑ q ∈ grid, φ (corner q) * (box q).toSet.indicator (1 : (Fin d → ℝ) → ℝ) x =
          φ (corner qx) := by
      rw [Finset.sum_eq_single qx]
      · rw [Set.indicator_of_mem hx_mem, Pi.one_apply, mul_one]
      · intro q _ hne
        have ⟨i, hi⟩ : ∃ i, q i ≠ qx i := by
          by_contra hall; push Not at hall; exact hne (funext hall)
        have hnot : x ∉ (box q).toSet := fun hmem ↦
          Set.disjoint_left.mp
            (disjoint_dyadicInterval1D_of_ne (ℓ := (ℓ : ℤ))
              (a := (q i : ℤ)) (b := (qx i : ℤ)) (by exact_mod_cast hi))
            (DyadicBox.mem_toSet.mp hmem i) (DyadicBox.mem_toSet.mp hx_mem i)
        rw [Set.indicator_of_notMem hnot, mul_zero]
      · exact fun hnot ↦ (hnot hqx_grid).elim
    rw [hsum_single]
    have hxIcc : x ∈ Set.Icc (0 : Fin d → ℝ) 1 :=
      ⟨fun i ↦ (mem_unitCube.mp hx i).1, fun i ↦ (mem_unitCube.mp hx i).2.le⟩
    have hc_mem : corner qx ∈ (box qx).toSet := DyadicBox.mem_toSet.mpr fun i ↦ by
      change corner qx i ∈ dyadicInterval1D (ℓ : ℤ) (qx i : ℤ)
      rw [mem_dyadicInterval1D]; dsimp only [corner]; push_cast
      have hp : (0 : ℝ) < (2 : ℝ) ^ (-(ℓ : ℤ)) := zpow_pos two_pos _
      exact ⟨le_rfl, by nlinarith⟩
    have hcu := (box qx).toSet_subset_unitCube (hbox_sub hqx_grid) hc_mem
    have hcIcc : corner qx ∈ Set.Icc (0 : Fin d → ℝ) 1 :=
      ⟨fun i ↦ (mem_unitCube.mp hcu i).1, fun i ↦ (mem_unitCube.mp hcu i).2.le⟩
    have hdist : dist x (corner qx) < r := (dist_pi_lt_iff hr).mpr fun i ↦ by
      have hmem_i : x i ∈ dyadicInterval1D (ℓ : ℤ) (qx i : ℤ) := DyadicBox.mem_toSet.mp hx_mem i
      rw [mem_dyadicInterval1D] at hmem_i; push_cast at hmem_i; dsimp only [corner]
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hmem_i.1)]
      exact (sub_lt_iff_lt_add'.mpr (by simpa [add_mul, one_mul] using hmem_i.2)).trans hr2
    exact (Real.dist_eq (φ x) (φ (corner qx)) ▸ hrφ x hxIcc (corner qx) hcIcc hdist).le
  refine ⟨d * ℓ, a, hbd, ?_⟩
  refine IntegrableOn.of_bound (by rw [volume_unitCube]; exact ENNReal.one_lt_top)
    ((hφ.measurable.sub (Finset.measurable_sum _ fun H _ ↦
      measurable_const.mul H.measurable_haarFun)).pow_const 2).aestronglyMeasurable (δ ^ 2) ?_
  filter_upwards [ae_restrict_mem (measurableSet_unitCube d)] with x hx
  rw [Real.norm_eq_abs, abs_sq]; exact sq_le_sq.mpr ((hbd x hx).trans (le_abs_self δ))

/-- Multidimensional Parseval identity on $[0, 1)^d$ for the dyadic Haar system:
$\int_{[0, 1)^d} f(x)^2\,dx = \sum_{\mathbf{j} \in \mathbb{N}_{-1}^d} 2^{|\mathbf{j}|}
\sum_{\mathbf{m} \in \mathbb{D}_{\mathbf{j}}} |\langle f, h_{\mathbf{j}, \mathbf{m}} \rangle|^2$. -/
theorem parseval_dyadicHaar {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : MemLp f 2 (volume.restrict (unitCube d))) :
    ∫ x in unitCube d, (f x) ^ 2 =
      ∑' j : Fin d → {k : ℤ // -1 ≤ k},
        (2 : ℝ) ^ haarLevelOrder (fun i ↦ (j i : ℤ)) *
          ∑ m ∈ dyadicPosFinset (fun i ↦ (j i : ℤ)),
            |haarCoeffPair f (fun i ↦ (j i : ℤ)) m| ^ 2 := by
  have hsum := summable_haarParsevalLevel hf
  refine le_antisymm ?_ (Real.tsum_le_of_sum_le (haarParsevalLevelTerm_nonneg f)
    (sum_haarParsevalLevelTerm_le hf))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let μ : Measure (Fin d → ℝ) := volume.restrict (unitCube d)
  have hfin : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ, volume_unitCube]; simp⟩
  have hf' : MemLp f (ENNReal.ofReal 2) μ := by simpa using hf
  obtain ⟨φ, hφ_int, hφ_mem⟩ :=
    hf'.exists_boundedContinuous_integral_rpow_sub_le two_pos (ε := ε / 4) (by positivity)
  have hφ_sq : ∫ x in unitCube d, (f x - φ x) ^ 2 ≤ ε / 4 := by
    refine le_trans (le_of_eq (setIntegral_congr_fun (measurableSet_unitCube d) fun x _ ↦ ?_))
      hφ_int
    simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs]
  obtain ⟨h, a, hstep_bd, hstep_int⟩ :=
    exists_haarFinset_approx_continuous φ φ.continuous (δ := Real.sqrt (ε / 4)) (by positivity)
  have hstep_sq :
      ∫ x in unitCube d, (φ x - ∑ H ∈ haarFinset d 0 h, a H * H.haarFun x) ^ 2 ≤ ε / 4 := by
    have hconst : IntegrableOn (fun _ : Fin d → ℝ ↦ ε / 4) (unitCube d) volume :=
      integrableOn_const (by rw [volume_unitCube]; exact ENNReal.one_ne_top)
    refine (setIntegral_mono_on hstep_int hconst (measurableSet_unitCube d) fun x hx ↦ ?_).trans_eq
      (by rw [setIntegral_const, volume_real_unitCube, smul_eq_mul, one_mul])
    calc (φ x - ∑ H ∈ haarFinset d 0 h, a H * H.haarFun x) ^ 2
        = |φ x - ∑ H ∈ haarFinset d 0 h, a H * H.haarFun x| ^ 2 := (sq_abs _).symm
      _ ≤ (Real.sqrt (ε / 4)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hstep_bd x hx) 2
      _ = ε / 4 := Real.sq_sqrt (by positivity)
  have hfφ_int : IntegrableOn (fun x ↦ (f x - φ x) ^ 2) (unitCube d) volume := by
    have hsub_mem : MemLp (f - (φ : (Fin d → ℝ) → ℝ)) 2 μ := by simpa using hf'.sub hφ_mem
    exact hsub_mem.integrable_sq
  let g (x : Fin d → ℝ) : ℝ := ∑ H ∈ haarFinset d 0 h, a H * H.haarFun x
  have hfg_int : IntegrableOn (fun x ↦ (f x - g x) ^ 2) (unitCube d) volume := by
    have hg_mem : MemLp g 2 μ := by
      refine MemLp.of_bound (Finset.measurable_sum _ fun H _ ↦
        measurable_const.mul H.measurable_haarFun).aestronglyMeasurable
        (∑ H ∈ haarFinset d 0 h, |a H|) ?_
      filter_upwards with x; rw [Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun H _ ↦ ?_)
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (H.abs_haarFun_le_one x) (abs_nonneg _)).trans_eq
        (mul_one |a H|)
    exact (hf.sub hg_mem).integrable_sq
  have hfg_le : ∫ x in unitCube d, (f x - g x) ^ 2 ≤ ε := by
    have hmono := setIntegral_mono_on hfg_int
      ((hfφ_int.const_mul 2).add (hstep_int.const_mul 2)) (measurableSet_unitCube d) fun x _ ↦
        show (f x - g x) ^ 2 ≤ 2 * (f x - φ x) ^ 2 + 2 * (φ x - g x) ^ 2 by
          nlinarith [sq_nonneg ((f x - φ x) - (φ x - g x))]
    change _ ≤ ∫ x in unitCube d, (2 * (f x - φ x) ^ 2 + 2 * (φ x - g x) ^ 2) at hmono
    rw [integral_add (hfφ_int.const_mul 2) (hstep_int.const_mul 2), integral_const_mul,
      integral_const_mul] at hmono
    linarith
  have hF_valid : ∀ H ∈ haarFinset d 0 h, H.InUnitCube :=
    fun _ hH ↦ (mem_haarFinset_iff.mp hH).1
  have hproj := haar_proj_error_le_span hF_valid hf a
  let jOfH (H : HaarIndex d) : Fin d → {k : ℤ // -1 ≤ k} :=
    fun i ↦ levelEquivShape.symm (H.shape i)
  let S : Finset (Fin d → {k : ℤ // -1 ≤ k}) := (haarFinset d 0 h).image jOfH
  let F_S : Finset (HaarIndex d) :=
    S.biUnion fun j ↦ (dyadicPosFinset (fun i ↦ (j i : ℤ))).map (levelHaarEmb j)
  have hsub_F : haarFinset d 0 h ⊆ F_S := fun H hH ↦ by
    have hHu := (mem_haarFinset_iff.mp hH).1
    refine Finset.mem_biUnion.mpr ⟨jOfH H, Finset.mem_image_of_mem jOfH hH,
      Finset.mem_map.mpr ⟨H.pos, mem_dyadicPosFinset.mpr fun i ↦ ?_, ?_⟩⟩
    · have hsh : levelToShape ((jOfH H i : ℤ)) = H.shape i :=
        levelEquivShape.apply_symm_apply (H.shape i)
      simpa [← haarPosBound_levelToShape, hsh] using hHu i
    · ext i
      · exact levelEquivShape.apply_symm_apply (H.shape i)
      · exact rfl
  have hsum_F_le :
      ∑ H ∈ haarFinset d 0 h, (haarInner f H) ^ 2 / haarNormSq H ≤
        ∑' j : Fin d → {k : ℤ // -1 ≤ k}, haarParsevalLevelTerm f j := by
    calc ∑ H ∈ haarFinset d 0 h, (haarInner f H) ^ 2 / haarNormSq H
        ≤ ∑ H ∈ F_S, (haarInner f H) ^ 2 / haarNormSq H :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_F fun H hHS _ ↦ by
            rcases Finset.mem_biUnion.mp hHS with ⟨j, _, hHm⟩
            rcases Finset.mem_map.mp hHm with ⟨m, hm, rfl⟩
            exact div_nonneg (sq_nonneg _)
              (haarNormSq_pos (toHaarIndex_inUnitCube_iff.mpr hm)).le
      _ = ∑ j ∈ S, haarParsevalLevelTerm f j := by
          rw [Finset.sum_biUnion (levelHaarEmb_pairwiseDisjoint S)]
          exact Finset.sum_congr rfl fun j _ ↦ (haarParsevalLevelTerm_eq_sum_haarInner f j).symm
      _ ≤ _ := hsum.sum_le_tsum S fun j _ ↦ haarParsevalLevelTerm_nonneg f j
  change ∫ x in unitCube d, (f x) ^ 2 ≤
    (∑' j : Fin d → {k : ℤ // -1 ≤ k}, haarParsevalLevelTerm f j) + ε
  linarith [hproj, hfg_le, hsum_F_le]

/-- Factorizes the integral of a coordinatewise product over `[0, 1)^d` into a product of 1D
integrals over `[0, 1)`. -/
theorem setIntegral_unitCube_prod_eq {d : ℕ} (g : Fin d → ℝ → ℝ) :
    ∫ x in unitCube d, ∏ i, g i (x i) = ∏ i, ∫ t in Set.Ico (0 : ℝ) 1, g i t := by
  have hmeas : (volume : Measure (Fin d → ℝ)).restrict (unitCube d) =
      Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) := by
    rw [unitCube_def, volume_pi, Measure.restrict_pi_pi]
  rw [hmeas, integral_fintype_prod_eq_prod]

private lemma setIntegral_unitCube_one (h : ℝ → ℝ) :
    ∫ x in unitCube 1, h (x 0) = ∫ t in Set.Ico (0 : ℝ) 1, h t := by
  simpa [Fin.prod_univ_one] using setIntegral_unitCube_prod_eq (fun _ : Fin 1 ↦ h)

private lemma measurePreserving_eval_zero_unitCube :
    MeasurePreserving (fun x : Fin 1 → ℝ ↦ x 0)
      (volume.restrict (unitCube 1)) (volume.restrict (Set.Ico (0 : ℝ) 1)) := by
  refine ⟨measurable_pi_apply 0, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_pi_apply 0) hs, Measure.restrict_apply hs,
    Measure.restrict_apply (hs.preimage (measurable_pi_apply 0))]
  have hset : ((fun x : Fin 1 → ℝ ↦ x 0) ⁻¹' s) ∩ unitCube 1 =
      Set.pi Set.univ (fun _ : Fin 1 ↦ s ∩ Set.Ico (0 : ℝ) 1) := by
    ext x; simp [Fin.forall_fin_one]
  rw [hset, volume_pi_pi, Fin.prod_univ_one]

private lemma parseval_dyadicHaar1D_shift_aux (f : ℕ → ℝ) (S c : ℝ)
    (hf : HasSum f S) (hf0 : f 0 = c) :
    HasSum (fun j : ℕ ↦ f (j + 1)) (S - c) := by
  have h := (hasSum_nat_add_iff' 1).mpr hf
  rw [Finset.sum_range_one, hf0] at h
  exact h.congr_fun fun j ↦ by rw [add_comm j 1]

private def fin1LevelEquiv : (Fin 1 → {k : ℤ // -1 ≤ k}) ≃ ℕ :=
  (Equiv.funUnique (Fin 1) {k : ℤ // -1 ≤ k}).trans levelEquivShape

private lemma fin1LevelEquiv_symm_zero :
    (fun i : Fin 1 ↦ ((fin1LevelEquiv.symm 0 i) : ℤ)) = fun _ ↦ -1 := by
  ext i; fin_cases i; exact levelEquivShape_symm_zero

private lemma fin1LevelEquiv_symm_succ (j : ℕ) :
    (fun i : Fin 1 ↦ ((fin1LevelEquiv.symm (j + 1) i) : ℤ)) = fun _ ↦ (j : ℤ) := by
  ext i; fin_cases i; exact levelEquivShape_symm_succ j

private lemma parseval_dyadicHaar1D_fin1_eq {G : (Fin 1 → ℝ) → ℝ}
    (hG : MemLp G 2 (volume.restrict (unitCube 1))) :
    HasSum (fun n : ℕ ↦ haarParsevalLevelTerm G (fin1LevelEquiv.symm n))
      (∫ x in unitCube 1, (G x) ^ 2) := by
  have hsumG : Summable (haarParsevalLevelTerm G) := summable_haarParsevalLevel hG
  have hparseval :
      ∫ x in unitCube 1, (G x) ^ 2 = ∑' j, haarParsevalLevelTerm G j := by
    simpa only [haarParsevalLevelTerm] using parseval_dyadicHaar hG
  have hsum' := fin1LevelEquiv.symm.hasSum_iff.mpr hsumG.hasSum
  exact hparseval ▸ hsum'

/-- One-dimensional dyadic Haar Parseval identity separating the constant $h_{-1, 0}$ mode from
the levels $j \in \mathbb{N}_0$. -/
theorem parseval_dyadicHaar1D {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Set.Ico (0 : ℝ) 1))) :
    HasSum (fun j : ℕ ↦ (2 : ℝ) ^ j * ∑ m ∈ Finset.range (2 ^ j),
        |∫ x in Set.Ico (0 : ℝ) 1, g x * dyadicHaar1D (j : ℤ) m x| ^ 2)
      ((∫ x in Set.Ico (0 : ℝ) 1, (g x) ^ 2) -
        (∫ x in Set.Ico (0 : ℝ) 1, g x * dyadicHaar1D (-1) 0 x) ^ 2) := by
  let G : (Fin 1 → ℝ) → ℝ := fun x ↦ g (x 0)
  have hG : MemLp G 2 (volume.restrict (unitCube 1)) :=
    hg.comp_measurePreserving measurePreserving_eval_zero_unitCube
  have hsq : ∫ x in unitCube 1, (G x) ^ 2 = ∫ t in Set.Ico (0 : ℝ) 1, (g t) ^ 2 :=
    setIntegral_unitCube_one fun t ↦ (g t) ^ 2
  have hcoeff (k : ℤ) (m : ℕ) :
      haarCoeffPair G (fun _ : Fin 1 ↦ k) (fun _ : Fin 1 ↦ m) =
        ∫ t in Set.Ico (0 : ℝ) 1, g t * dyadicHaar1D k m t := by
    rw [haarCoeffPair_def]
    have hfun : (fun x : Fin 1 → ℝ ↦ G x * dyadicHaarFun (fun _ ↦ k) (fun _ ↦ m) x) =
        fun x ↦ g (x 0) * dyadicHaar1D k m (x 0) := by
      ext x; simp [G, dyadicHaarFun_def]
    rw [hfun]; exact setIntegral_unitCube_one fun t ↦ g t * dyadicHaar1D k m t
  have hsumNat : HasSum (fun n : ℕ ↦ haarParsevalLevelTerm G (fin1LevelEquiv.symm n))
      (∫ t in Set.Ico (0 : ℝ) 1, (g t) ^ 2) := by
    rw [← hsq]; exact parseval_dyadicHaar1D_fin1_eq hG
  have hzero : haarParsevalLevelTerm G (fin1LevelEquiv.symm 0) =
      (∫ x in Set.Ico (0 : ℝ) 1, g x * dyadicHaar1D (-1) 0 x) ^ 2 := by
    have hpos0 : dyadicPosFinset (fun _ : Fin 1 ↦ (-1 : ℤ)) = {fun _ ↦ 0} := by
      ext m
      simp only [mem_dyadicPosFinset, Fin.forall_fin_one, dyadicLevelBound_neg_one,
        Finset.mem_singleton]
      exact ⟨fun hm ↦ funext fun i ↦ by rw [Fin.eq_zero i]; omega,
        fun h ↦ by rw [h]; exact zero_lt_one⟩
    rw [haarParsevalLevelTerm, fin1LevelEquiv_symm_zero, hpos0, Finset.sum_singleton,
      haarLevelOrder_def, Fin.sum_univ_one, coordOrder_neg_one, pow_zero, one_mul, hcoeff (-1) 0,
      sq_abs]
  have hsucc (j : ℕ) : haarParsevalLevelTerm G (fin1LevelEquiv.symm (j + 1)) =
      (2 : ℝ) ^ j * ∑ m ∈ Finset.range (2 ^ j),
        |∫ x in Set.Ico (0 : ℝ) 1, g x * dyadicHaar1D (j : ℤ) m x| ^ 2 := by
    rw [haarParsevalLevelTerm, fin1LevelEquiv_symm_succ j, haarLevelOrder_natCast, Fin.sum_univ_one]
    congr 1
    let emb : ℕ ↪ (Fin 1 → ℕ) := ⟨fun m _ ↦ m, fun _ _ h ↦ congrFun h 0⟩
    have hpos_eq : dyadicPosFinset (fun _ : Fin 1 ↦ (j : ℤ)) =
        (Finset.range (2 ^ j)).map emb := by
      ext m
      simp only [mem_dyadicPosFinset, dyadicLevelBound_natCast, Fin.forall_fin_one,
        Finset.mem_map, Finset.mem_range]
      exact ⟨fun hm ↦ ⟨m 0, hm, funext fun i ↦ by fin_cases i; rfl⟩,
        fun ⟨a, ha, hEq⟩ ↦ hEq ▸ ha⟩
    rw [hpos_eq, Finset.sum_map]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    change |haarCoeffPair G (fun _ ↦ (j : ℤ)) (fun _ ↦ m)| ^ 2 = _
    rw [hcoeff]
  exact (parseval_dyadicHaar1D_shift_aux _ _ _ hsumNat hzero).congr_fun fun j ↦ (hsucc j).symm

end Papers.arxiv_2301_06853
