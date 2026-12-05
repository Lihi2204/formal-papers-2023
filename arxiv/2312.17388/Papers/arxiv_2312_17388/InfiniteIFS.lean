module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerardo González Robert, Mumtaz Hussain,
   Nikita Shulga, Hiroki Takahasi, "Restricted slowly growing digits for infinite iterated
   function systems", arXiv:2312.17388, https://arxiv.org/abs/2312.17388. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Papers.arxiv_2312_17388.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries

/-!
# Theory of Infinite Iterated Function Systems and Hausdorff Dimension Upper Bound

This module develops the `[0, 1]`-intrinsic differential calculus, cylinder interval geometry,
symbolic projection theory, distortion bounds, weight summability, and Hausdorff dimension upper
bound for autonomous infinite iterated function systems (`Dynamics.IsInfiniteIFS`,
`Dynamics.IsXiRegularIFS`, `Dynamics.IsDecayIFS`, and `Dynamics.IsBoundedDistortionIFS`).

1. **Word calculus, monotonicity, and Open Set Condition consequences**: smoothness, continuity,
   differentiability, and chain rules for `Dynamics.ifsWord` on `[0, 1]`; nonvanishing derivatives;
   strict monotonicity or antitonicity; exact compact/open cylinder interval structure; disjointness
   of cylinders of equal length; and uniqueness of branches hitting `0` or `1`.
2. **Block contraction, symbolic projection, and coding uniqueness**: `m`-block derivative and
   diameter contraction; convergence and shift compatibility of `Dynamics.ifsProj`; countability of
   the non-unique coding locus in `Dynamics.ifsAttractor`; and global coding uniqueness for digit
   sequences diverging to `∞`.
3. **Mean-value and bounded-distortion cylinder bounds**: exact mean-value attainment of cylinder
   diameters and multiplicative cylinder diameter comparison under
   `Dynamics.IsBoundedDistortionIFS`.
4. **Regularity weights, convergence exponents, and Cao–Wang–Wu upper bound**: summability of
   branch cylinder diameters, divergence `ξₙ → ∞`, nonemptiness and `[0, 1]` bounds for
   `Dynamics.convergenceExponent`, power-weight identity with `Dynamics.hirstExponent`, and the
   Hausdorff dimension upper bound
   `dimH (divergentDigitSet f D) ≤ ENNReal.ofReal (convergenceExponent D ξ)`.

## Main declarations

- **Word calculus & cylinder geometry**: `Dynamics.ifsPrefixWord_add`,
  `Dynamics.ifsPrefixWord_ne_of_ne`, `Dynamics.IsInfiniteIFS.mapsTo_ifsWord`,
  `Dynamics.IsInfiniteIFS.contDiffOn_ifsWord`, `Dynamics.IsInfiniteIFS.continuousOn_ifsWord`,
  `Dynamics.IsInfiniteIFS.differentiableOn_ifsWord`,
  `Dynamics.IsInfiniteIFS.derivWithin_ifsWord_cons`,
  `Dynamics.IsInfiniteIFS.derivWithin_ifsWord_append`,
  `Dynamics.IsInfiniteIFS.abs_derivWithin_ifsWord_le_prod`,
  `Dynamics.IsInfiniteIFS.prod_le_abs_derivWithin_ifsWord`,
  `Dynamics.IsInfiniteIFS.derivWithin_ne_zero`,
  `Dynamics.IsInfiniteIFS.derivWithin_ifsWord_ne_zero`,
  `Dynamics.IsInfiniteIFS.strictMonoOn_or_strictAntiOn_ifsWord`,
  `Dynamics.IsInfiniteIFS.injOn_ifsWord`, `Dynamics.IsInfiniteIFS.image_Icc_ifsWord_eq_uIcc`,
  `Dynamics.IsInfiniteIFS.exists_Icc_Ioo_image_ifsWord`,
  `Dynamics.IsInfiniteIFS.diam_image_Icc_ifsWord`,
  `Dynamics.IsInfiniteIFS.diam_image_Icc_ifsWord_pos`,
  `Dynamics.IsInfiniteIFS.closure_image_Ioo_ifsWord`,
  `Dynamics.IsInfiniteIFS.disjoint_image_Ioo_Icc`,
  `Dynamics.IsInfiniteIFS.disjoint_image_Ioo_ifsWord`,
  `Dynamics.IsInfiniteIFS.disjoint_image_Ioo_Icc_ifsWord`,
  `Dynamics.IsInfiniteIFS.eq_of_zero_mem_image_Icc`,
  `Dynamics.IsInfiniteIFS.eq_of_one_mem_image_Icc`.
- **Contraction & symbolic projection**: `Dynamics.IsInfiniteIFS.abs_derivWithin_ifsWord_le_pow`,
  `Dynamics.IsInfiniteIFS.abs_ifsWord_sub_le_pow_mul`,
  `Dynamics.IsInfiniteIFS.diam_image_Icc_ifsWord_le_pow`,
  `Dynamics.IsInfiniteIFS.diam_image_Icc_ifsWord_le_pow_of_le`,
  `Dynamics.IsInfiniteIFS.tendsto_diam_image_Icc_ifsPrefixWord`,
  `Dynamics.IsInfiniteIFS.tendsto_ifsWord_ifsPrefixWord_one`,
  `Dynamics.IsInfiniteIFS.tendsto_ifsWord_ifsPrefixWord`,
  `Dynamics.IsInfiniteIFS.ifsProj_mem_image_ifsPrefixWord`,
  `Dynamics.IsInfiniteIFS.ifsProj_mem_Icc`, `Dynamics.IsInfiniteIFS.ifsAttractor_subset_Icc`,
  `Dynamics.IsInfiniteIFS.ifsProj_eq_apply_shift`,
  `Dynamics.IsInfiniteIFS.ifsProj_eq_ifsWord_ifsPrefixWord`,
  `Dynamics.IsInfiniteIFS.ifsProj_eq_of_forall_mem`,
  `Dynamics.IsInfiniteIFS.countable_nonUnique_ifsProj`,
  `Dynamics.IsInfiniteIFS.ifsProj_unique_of_tendsto_atTop`,
  `Dynamics.IsInfiniteIFS.ifsDigit_ifsProj_of_tendsto_atTop`,
  `Dynamics.IsInfiniteIFS.mem_divergentDigitSet_iff_exists`,
  `Dynamics.IsInfiniteIFS.mem_slowlyGrowingDigitSet_iff_exists`,
  `Dynamics.IsInfiniteIFS.mem_weightedProductDigitSet_iff_exists`.
- **MVT & bounded distortion**: `Dynamics.IsInfiniteIFS.exists_abs_derivWithin_ifsWord_eq_diam`,
  `Dynamics.IsInfiniteIFS.le_diam_image_Icc_ifsWord`,
  `Dynamics.IsInfiniteIFS.diam_image_Icc_ifsWord_le`,
  `Dynamics.IsInfiniteIFS.diam_image_Icc_ifsWord_mul_le_append`,
  `Dynamics.IsInfiniteIFS.lipschitzOnWith_ifsWord`, `Dynamics.exists_bdp_diam_append`.
- **Exponents & Hausdorff dimension upper bound**:
  `Dynamics.IsInfiniteIFS.summable_diam_image_Icc`,
  `Dynamics.IsInfiniteIFS.tsum_diam_image_Icc_le_one`,
  `Dynamics.IsXiRegularIFS.summable_one_div_xi_rpow`,
  `Dynamics.IsXiRegularIFS.tendsto_xi_atTop`,
  `Dynamics.IsXiRegularIFS.nonempty_convergenceExponentSet`,
  `Dynamics.IsXiRegularIFS.convergenceExponent_le_one`,
  `Dynamics.IsXiRegularIFS.summable_of_convergenceExponent_lt`,
  `Dynamics.IsDecayIFS.decay_pos`, `Dynamics.convergenceExponent_pow_eq_hirstExponent_div`,
  `Dynamics.hirstExponent_univ`, `Dynamics.dimH_divergentDigitSet_le`.

## Source correspondence

In `main.tex`:
- Section 1.1, lines 602–621 (`\bff`, contraction, `\Pi_{\bff}`, `\Lambda(\bff)`):
  word calculus, cylinder interval structure, block contraction, and convergence of
  `Dynamics.ifsProj`.
- Section 1.1, lines 630–637 (uniqueness of digits away from a countable set):
  `Dynamics.IsInfiniteIFS.countable_nonUnique_ifsProj`,
  `Dynamics.IsInfiniteIFS.ifsProj_unique_of_tendsto_atTop`,
  `Dynamics.IsInfiniteIFS.ifsDigit_ifsProj_of_tendsto_atTop`.
- Section 1.2, lines 675–690 (`\label{exponent}` `s_0(D; \boldsymbol{\xi})`, `\tau(D)`,
  Cao–Wang–Wu upper bound): `Dynamics.IsXiRegularIFS.tendsto_xi_atTop`,
  `Dynamics.IsXiRegularIFS.convergenceExponent_le_one`,
  `Dynamics.convergenceExponent_pow_eq_hirstExponent_div`, `Dynamics.hirstExponent_univ`,
  `Dynamics.dimH_divergentDigitSet_le`.
- Section 3.1, lines 1121–1124 and 1290–1315 (`\label{Section:ProofOfOneDigit}` upper bound and
  BDP cylinder diameter estimates): `Dynamics.dimH_divergentDigitSet_le`,
  `Dynamics.IsInfiniteIFS.diam_image_Icc_ifsWord_mul_le_append`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace Dynamics

/-! ### Section 1: Prefix Word Decomposition Helpers -/

section PrefixWords

/-- Addition formula decomposing `ifsPrefixWord a (n + m)` into its length-`n` prefix followed by
the length-`m` prefix of the shifted sequence `k ↦ a (n + k)`. -/
theorem ifsPrefixWord_add (a : ℕ+ → ℕ+) (n m : ℕ) :
    ifsPrefixWord a (n + m) =
      ifsPrefixWord a n ++
        ifsPrefixWord (fun k ↦ a ⟨n + k.1, Nat.add_pos_right n k.2⟩) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_succ, ifsPrefixWord_succ_concat, ih, ifsPrefixWord_succ_concat, List.append_assoc]
    congr 2

/-- If two digit sequences disagree at index `k : ℕ+`, their prefix words of length `(k : ℕ)` are
distinct. -/
theorem ifsPrefixWord_ne_of_ne {a b : ℕ+ → ℕ+} {k : ℕ+} (hk : a k ≠ b k) :
    ifsPrefixWord a (k : ℕ) ≠ ifsPrefixWord b (k : ℕ) := by
  intro heq
  have hlt : (k : ℕ) - 1 < (k : ℕ) := Nat.sub_one_lt k.2.ne'
  have hget := congrArg (fun l : List ℕ+ ↦ l[(k : ℕ) - 1]?) heq
  simp only [ifsPrefixWord_def, List.getElem?_ofFn, hlt, ↓reduceDIte, Option.some.injEq] at hget
  have hk_eq : (⟨(k : ℕ) - 1 + 1, Nat.succ_pos _⟩ : ℕ+) = k :=
    Subtype.ext (Nat.sub_add_cancel k.2)
  rw [hk_eq] at hget
  exact hk hget

end PrefixWords

/-! ### Section 2: Word Calculus, Monotonicity, and Open Set Condition Consequences -/

namespace IsInfiniteIFS

/-- On `[0, 1]`, the derivative within `[0, 1]` of `ifsWord f []` is `1`. -/
theorem derivWithin_ifsWord_nil (f : ℕ+ → ℝ → ℝ) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    derivWithin (ifsWord f []) (Set.Icc 0 1) x = 1 := by
  rw [ifsWord_nil]
  exact derivWithin_id x (Set.Icc 0 1) (uniqueDiffOn_Icc_zero_one x hx)

section WordCalculus

variable {f : ℕ+ → ℝ → ℝ} [IsInfiniteIFS f]

/-- Every finite word composition `ifsWord f w` maps `[0, 1]` into `[0, 1]`. -/
theorem mapsTo_ifsWord (w : List ℕ+) :
    Set.MapsTo (ifsWord f w) (Set.Icc 0 1) (Set.Icc 0 1) :=
  ifsWord_mapsTo fun a _ ↦ mapsTo a

/-- For `x ∈ [0, 1]`, `ifsWord f w x` belongs to `[0, 1]`. -/
theorem ifsWord_mem_Icc (w : List ℕ+) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    ifsWord f w x ∈ Set.Icc 0 1 :=
  mapsTo_ifsWord w hx

/-- Every branch `f n` is continuous on `[0, 1]`. -/
theorem continuousOn (n : ℕ+) : ContinuousOn (f n) (Set.Icc 0 1) :=
  (contDiffOn n).continuousOn

/-- Every branch `f n` is differentiable on `[0, 1]`. -/
theorem differentiableOn (n : ℕ+) : DifferentiableOn ℝ (f n) (Set.Icc 0 1) :=
  (contDiffOn n).differentiableOn one_ne_zero

/-- Every finite word composition `ifsWord f w` is `C¹` on `[0, 1]`. -/
theorem contDiffOn_ifsWord (w : List ℕ+) :
    ContDiffOn ℝ 1 (ifsWord f w) (Set.Icc 0 1) := by
  induction w with
  | nil => rw [ifsWord_nil]; exact contDiffOn_id
  | cons a u ih => rw [ifsWord_cons_comp]; exact (contDiffOn a).comp ih (mapsTo_ifsWord u)

/-- Every finite word composition `ifsWord f w` is continuous on `[0, 1]`. -/
theorem continuousOn_ifsWord (w : List ℕ+) :
    ContinuousOn (ifsWord f w) (Set.Icc 0 1) :=
  (contDiffOn_ifsWord w).continuousOn

/-- Every finite word composition `ifsWord f w` is differentiable on `[0, 1]`. -/
theorem differentiableOn_ifsWord (w : List ℕ+) :
    DifferentiableOn ℝ (ifsWord f w) (Set.Icc 0 1) :=
  (contDiffOn_ifsWord w).differentiableOn one_ne_zero

/-- For every finite word `w`, `derivWithin (ifsWord f w) (Set.Icc 0 1)` is continuous on `[0, 1]`.
-/
theorem continuousOn_derivWithin_ifsWord (w : List ℕ+) :
    ContinuousOn (derivWithin (ifsWord f w) (Set.Icc 0 1)) (Set.Icc 0 1) :=
  (contDiffOn_ifsWord w).continuousOn_derivWithin uniqueDiffOn_Icc_zero_one le_rfl

/-- Chain rule on `[0, 1]` for prepending a branch `a` to a finite word `w`. -/
theorem derivWithin_ifsWord_cons (a : ℕ+) (w : List ℕ+) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    derivWithin (ifsWord f (a :: w)) (Set.Icc 0 1) x =
      derivWithin (f a) (Set.Icc 0 1) (ifsWord f w x) *
        derivWithin (ifsWord f w) (Set.Icc 0 1) x := by
  rw [ifsWord_cons_comp]
  exact derivWithin_comp x (differentiableOn a _ (ifsWord_mem_Icc w hx))
    (differentiableOn_ifsWord w x hx) (mapsTo_ifsWord w)

/-- Chain rule on `[0, 1]` for concatenating two finite words `u` and `v`. -/
theorem derivWithin_ifsWord_append (u v : List ℕ+) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    derivWithin (ifsWord f (u ++ v)) (Set.Icc 0 1) x =
      derivWithin (ifsWord f u) (Set.Icc 0 1) (ifsWord f v x) *
        derivWithin (ifsWord f v) (Set.Icc 0 1) x := by
  rw [ifsWord_append_comp]
  exact derivWithin_comp x (differentiableOn_ifsWord u _ (ifsWord_mem_Icc v hx))
    (differentiableOn_ifsWord v x hx) (mapsTo_ifsWord v)

/-- Chain rule on `[0, 1]` for appending a single branch `a` on the right of `w`. -/
theorem derivWithin_ifsWord_concat (w : List ℕ+) (a : ℕ+) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    derivWithin (ifsWord f (w ++ [a])) (Set.Icc 0 1) x =
      derivWithin (ifsWord f w) (Set.Icc 0 1) (f a x) *
        derivWithin (f a) (Set.Icc 0 1) x := by
  rw [derivWithin_ifsWord_append w [a] hx, ifsWord_singleton]

/-- Iterated upper bound on `|derivWithin (ifsWord f w) (Set.Icc 0 1) x|` along `w`. -/
theorem abs_derivWithin_ifsWord_le_prod {w : List ℕ+} {g : ℕ+ → ℝ}
    (hg : ∀ a ∈ w, ∀ y ∈ Set.Icc (0 : ℝ) 1, |derivWithin (f a) (Set.Icc 0 1) y| ≤ g a)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    |derivWithin (ifsWord f w) (Set.Icc 0 1) x| ≤ (w.map g).prod := by
  induction w with
  | nil => rw [derivWithin_ifsWord_nil f hx, abs_one, List.map_nil, List.prod_nil]
  | cons a u ih =>
    rw [derivWithin_ifsWord_cons a u hx, abs_mul, List.map_cons, List.prod_cons]
    have ha := hg a List.mem_cons_self _ (ifsWord_mem_Icc (f := f) u hx)
    exact mul_le_mul ha (ih fun b hb ↦ hg b (List.mem_cons_of_mem a hb))
      (abs_nonneg _) ((abs_nonneg _).trans ha)

/-- Iterated lower bound on `|derivWithin (ifsWord f w) (Set.Icc 0 1) x|` along `w`. -/
theorem prod_le_abs_derivWithin_ifsWord {w : List ℕ+} {g : ℕ+ → ℝ}
    (hg0 : ∀ a ∈ w, 0 ≤ g a)
    (hg : ∀ a ∈ w, ∀ y ∈ Set.Icc (0 : ℝ) 1, g a ≤ |derivWithin (f a) (Set.Icc 0 1) y|)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    (w.map g).prod ≤ |derivWithin (ifsWord f w) (Set.Icc 0 1) x| := by
  induction w with
  | nil => rw [derivWithin_ifsWord_nil f hx, abs_one, List.map_nil, List.prod_nil]
  | cons a u ih =>
    rw [derivWithin_ifsWord_cons a u hx, abs_mul, List.map_cons, List.prod_cons]
    have ha := hg a List.mem_cons_self _ (ifsWord_mem_Icc (f := f) u hx)
    have hu0 : 0 ≤ (u.map g).prod := List.prod_nonneg fun r hr ↦ by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hr
      exact hg0 b (List.mem_cons_of_mem a hb)
    exact mul_le_mul ha
      (ih (fun b hb ↦ hg0 b (List.mem_cons_of_mem a hb))
        (fun b hb ↦ hg b (List.mem_cons_of_mem a hb))) hu0 (abs_nonneg _)

/-- Tuple-indexed upper bound on `|derivWithin (ifsWord f (List.ofFn w)) (Set.Icc 0 1) x|`. -/
theorem abs_derivWithin_ifsWord_ofFn_le_prod {n : ℕ} (w : Fin n → ℕ+) {g : ℕ+ → ℝ}
    (hg : ∀ i : Fin n, ∀ y ∈ Set.Icc (0 : ℝ) 1, |derivWithin (f (w i)) (Set.Icc 0 1) y| ≤ g (w i))
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    |derivWithin (ifsWord f (List.ofFn w)) (Set.Icc 0 1) x| ≤ ∏ i : Fin n, g (w i) := by
  have h := abs_derivWithin_ifsWord_le_prod (f := f) (w := List.ofFn w) (g := g)
    (fun a ha y hy ↦ by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha; exact hg i y hy) hx
  rwa [List.map_ofFn, List.prod_ofFn] at h

/-- Tuple-indexed lower bound on `|derivWithin (ifsWord f (List.ofFn w)) (Set.Icc 0 1) x|`. -/
theorem prod_le_abs_derivWithin_ifsWord_ofFn {n : ℕ} (w : Fin n → ℕ+) {g : ℕ+ → ℝ}
    (hg0 : ∀ i : Fin n, 0 ≤ g (w i))
    (hg : ∀ i : Fin n, ∀ y ∈ Set.Icc (0 : ℝ) 1, g (w i) ≤ |derivWithin (f (w i)) (Set.Icc 0 1) y|)
    {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    (∏ i : Fin n, g (w i)) ≤ |derivWithin (ifsWord f (List.ofFn w)) (Set.Icc 0 1) x| := by
  have h := prod_le_abs_derivWithin_ifsWord (f := f) (w := List.ofFn w) (g := g)
    (fun a ha ↦ by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha; exact hg0 i)
    (fun a ha y hy ↦ by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha; exact hg i y hy) hx
  rwa [List.map_ofFn, List.prod_ofFn] at h

/-- Every branch `f n` has nonvanishing derivative within `[0, 1]` at every point of `[0, 1]`. -/
theorem derivWithin_ne_zero (n : ℕ+) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    derivWithin (f n) (Set.Icc 0 1) x ≠ 0 := by
  obtain ⟨m, ρ, -, -, hcontr⟩ := contraction (f := f)
  let w : Fin m → ℕ+ := fun _ ↦ n
  have hpos : 0 < |derivWithin (ifsWord f (List.ofFn w)) (Set.Icc 0 1) x| := (hcontr w x hx).1
  have hm_eq : (m : ℕ) = (m : ℕ) - 1 + 1 := (Nat.sub_add_cancel m.2).symm
  have hw : List.ofFn w = List.replicate ((m : ℕ) - 1) n ++ [n] := by
    rw [List.ofFn_const]
    conv_lhs => rw [hm_eq, List.replicate_succ']
  rw [hw, derivWithin_ifsWord_concat _ _ hx] at hpos
  exact right_ne_zero_of_mul (abs_pos.mp hpos)

/-- Strict positivity `0 < |derivWithin (f n) (Set.Icc 0 1) x|` for `n : ℕ+` and `x ∈ [0, 1]`. -/
theorem abs_derivWithin_pos (n : ℕ+) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    0 < |derivWithin (f n) (Set.Icc 0 1) x| :=
  abs_pos.mpr (derivWithin_ne_zero n hx)

/-- Every finite word composition `ifsWord f w` has nonvanishing derivative within `[0, 1]` at
every point of `[0, 1]`. -/
theorem derivWithin_ifsWord_ne_zero (w : List ℕ+) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    derivWithin (ifsWord f w) (Set.Icc 0 1) x ≠ 0 := by
  induction w with
  | nil => rw [derivWithin_ifsWord_nil f hx]; exact one_ne_zero
  | cons a u ih =>
    rw [derivWithin_ifsWord_cons a u hx]
    exact mul_ne_zero (derivWithin_ne_zero a (ifsWord_mem_Icc u hx)) ih

/-- Strict positivity `0 < |derivWithin (ifsWord f w) (Set.Icc 0 1) x|` on `[0, 1]`. -/
theorem abs_derivWithin_ifsWord_pos (w : List ℕ+) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    0 < |derivWithin (ifsWord f w) (Set.Icc 0 1) x| :=
  abs_pos.mpr (derivWithin_ifsWord_ne_zero w hx)

/-- On `[0, 1]`, `derivWithin (ifsWord f w) (Set.Icc 0 1)` is either strictly positive everywhere
or strictly negative everywhere. -/
theorem derivWithin_ifsWord_pos_or_neg (w : List ℕ+) :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < derivWithin (ifsWord f w) (Set.Icc 0 1) x) ∨
      (∀ x ∈ Set.Icc (0 : ℝ) 1, derivWithin (ifsWord f w) (Set.Icc 0 1) x < 0) := by
  let d : ℝ → ℝ := derivWithin (ifsWord f w) (Set.Icc 0 1)
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := Set.left_mem_Icc.mpr zero_le_one
  rcases lt_or_gt_of_ne (derivWithin_ifsWord_ne_zero (f := f) w h0_mem) with hneg | hpos
  · refine Or.inr fun x hx ↦ ?_
    by_contra! hge
    have hx_pos : 0 < d x := lt_of_le_of_ne hge (derivWithin_ifsWord_ne_zero w hx).symm
    obtain ⟨c, hc, hc0⟩ := isPreconnected_Icc.intermediate_value h0_mem hx
      (continuousOn_derivWithin_ifsWord w) ⟨hneg.le, hx_pos.le⟩
    exact derivWithin_ifsWord_ne_zero w hc hc0
  · refine Or.inl fun x hx ↦ ?_
    by_contra! hle
    have hx_neg : d x < 0 := lt_of_le_of_ne hle (derivWithin_ifsWord_ne_zero w hx)
    obtain ⟨c, hc, hc0⟩ := isPreconnected_Icc.intermediate_value hx h0_mem
      (continuousOn_derivWithin_ifsWord w) ⟨hx_neg.le, hpos.le⟩
    exact derivWithin_ifsWord_ne_zero w hc hc0

/-- Every finite word composition `ifsWord f w` is injective on `[0, 1]`. -/
theorem injOn_ifsWord (w : List ℕ+) : Set.InjOn (ifsWord f w) (Set.Icc 0 1) := by
  have haux : ∀ {x y : ℝ}, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 → x < y →
      ifsWord f w x ≠ ifsWord f w y := by
    intro x y hx hy hxy heq
    obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (ifsWord f w) hxy
      ((continuousOn_ifsWord w).mono (Set.Icc_subset_Icc hx.1 hy.2))
      ((differentiableOn_ifsWord w).mono fun z hz ↦ ⟨hx.1.trans hz.1.le, hz.2.le.trans hy.2⟩)
    have hc_Ioo : c ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1.trans_lt hc.1, hc.2.trans_le hy.2⟩
    have hdw : derivWithin (ifsWord f w) (Set.Icc 0 1) c = deriv (ifsWord f w) c :=
      derivWithin_of_mem_nhds (Icc_mem_nhds hc_Ioo.1 hc_Ioo.2)
    rw [heq, sub_self, zero_div] at hslope
    exact derivWithin_ifsWord_ne_zero w (Set.Ioo_subset_Icc_self hc_Ioo) (hdw.trans hslope)
  intro x hx y hy heq
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact (haux hx hy hlt heq).elim
  · rfl
  · exact (haux hy hx hgt heq.symm).elim

/-- Every single branch `f n` is injective on `[0, 1]`. -/
theorem injOn (n : ℕ+) : Set.InjOn (f n) (Set.Icc 0 1) := by
  simpa only [ifsWord_singleton] using injOn_ifsWord (f := f) [n]

/-- Every finite word composition `ifsWord f w` is strictly monotone or strictly antitone on
`[0, 1]`. -/
theorem strictMonoOn_or_strictAntiOn_ifsWord (w : List ℕ+) :
    StrictMonoOn (ifsWord f w) (Set.Icc 0 1) ∨ StrictAntiOn (ifsWord f w) (Set.Icc 0 1) :=
  ContinuousOn.strictMonoOn_of_injOn_Icc' zero_le_one (continuousOn_ifsWord w) (injOn_ifsWord w)

/-- Every single branch `f n` is strictly monotone or strictly antitone on `[0, 1]`. -/
theorem strictMonoOn_or_strictAntiOn (n : ℕ+) :
    StrictMonoOn (f n) (Set.Icc 0 1) ∨ StrictAntiOn (f n) (Set.Icc 0 1) := by
  simpa only [ifsWord_singleton] using strictMonoOn_or_strictAntiOn_ifsWord (f := f) [n]

/-- The closed cylinder `ifsWord f w '' Set.Icc 0 1` equals
`Set.uIcc (ifsWord f w 0) (ifsWord f w 1)`. -/
theorem image_Icc_ifsWord_eq_uIcc (w : List ℕ+) :
    ifsWord f w '' Set.Icc 0 1 = Set.uIcc (ifsWord f w 0) (ifsWord f w 1) := by
  have h01 : Set.Icc (0 : ℝ) 1 = Set.uIcc 0 1 := (Set.uIcc_of_le zero_le_one).symm
  rcases strictMonoOn_or_strictAntiOn_ifsWord (f := f) w with hmono | hanti
  · rw [h01] at hmono ⊢
    exact (h01 ▸ continuousOn_ifsWord w).image_uIcc_of_monotoneOn hmono.monotoneOn
  · rw [h01] at hanti ⊢
    exact (h01 ▸ continuousOn_ifsWord w).image_uIcc_of_antitoneOn hanti.antitoneOn

/-- For each branch `f n`, `f n '' Set.Icc 0 1 = Set.uIcc (f n 0) (f n 1)`. -/
theorem image_Icc_eq_uIcc (n : ℕ+) :
    f n '' Set.Icc 0 1 = Set.uIcc (f n 0) (f n 1) := by
  simpa only [ifsWord_singleton] using image_Icc_ifsWord_eq_uIcc (f := f) [n]

/-- Exact interval representation of closed and open word cylinders: there exist `a, b ∈ ℝ` with
`0 ≤ a < b ≤ 1` such that `ifsWord f w '' Set.Icc 0 1 = Set.Icc a b` and
`ifsWord f w '' Set.Ioo 0 1 = Set.Ioo a b`. -/
theorem exists_Icc_Ioo_image_ifsWord (w : List ℕ+) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
      ifsWord f w '' Set.Icc 0 1 = Set.Icc a b ∧
      ifsWord f w '' Set.Ioo 0 1 = Set.Ioo a b := by
  have h0 : ifsWord f w 0 ∈ Set.Icc (0 : ℝ) 1 :=
    ifsWord_mem_Icc w (Set.left_mem_Icc.mpr zero_le_one)
  have h1 : ifsWord f w 1 ∈ Set.Icc (0 : ℝ) 1 :=
    ifsWord_mem_Icc w (Set.right_mem_Icc.mpr zero_le_one)
  rcases strictMonoOn_or_strictAntiOn_ifsWord (f := f) w with hmono | hanti
  · refine ⟨ifsWord f w 0, ifsWord f w 1, h0.1,
      hmono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_lt_one,
      h1.2, (continuousOn_ifsWord w).image_Icc_of_monotoneOn zero_le_one hmono.monotoneOn,
      (continuousOn_ifsWord w).image_Ioo_of_strictMonoOn zero_le_one hmono⟩
  · refine ⟨ifsWord f w 1, ifsWord f w 0, h1.1,
      hanti (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_lt_one,
      h0.2, (continuousOn_ifsWord w).image_Icc_of_antitoneOn zero_le_one hanti.antitoneOn,
      (continuousOn_ifsWord w).image_Ioo_of_strictAntiOn zero_le_one hanti⟩

/-- Exact interval representation of closed and open single-branch cylinders. -/
theorem exists_Icc_Ioo_image (n : ℕ+) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
      f n '' Set.Icc 0 1 = Set.Icc a b ∧
      f n '' Set.Ioo 0 1 = Set.Ioo a b := by
  simpa only [ifsWord_singleton] using exists_Icc_Ioo_image_ifsWord (f := f) [n]

/-- Every finite word composition `ifsWord f w` maps `(0, 1)` into `(0, 1)`. -/
theorem mapsTo_ifsWord_Ioo (w : List ℕ+) :
    Set.MapsTo (ifsWord f w) (Set.Ioo 0 1) (Set.Ioo 0 1) := by
  obtain ⟨a, b, ha, -, hb, -, hIoo⟩ := exists_Icc_Ioo_image_ifsWord (f := f) w
  intro x hx
  have hmem : ifsWord f w x ∈ Set.Ioo a b := hIoo ▸ Set.mem_image_of_mem _ hx
  exact ⟨ha.trans_lt hmem.1, hmem.2.trans_le hb⟩

/-- Every single branch `f n` maps `(0, 1)` into `(0, 1)`. -/
theorem mapsTo_Ioo (n : ℕ+) : Set.MapsTo (f n) (Set.Ioo 0 1) (Set.Ioo 0 1) := by
  simpa only [ifsWord_singleton] using mapsTo_ifsWord_Ioo (f := f) [n]

/-- Every closed word cylinder `ifsWord f w '' Set.Icc 0 1` is compact. -/
theorem isCompact_image_Icc_ifsWord (w : List ℕ+) :
    IsCompact (ifsWord f w '' Set.Icc 0 1) :=
  isCompact_Icc.image_of_continuousOn (continuousOn_ifsWord w)

/-- Every closed word cylinder `ifsWord f w '' Set.Icc 0 1` is bounded. -/
theorem isBounded_image_Icc_ifsWord (w : List ℕ+) :
    Bornology.IsBounded (ifsWord f w '' Set.Icc 0 1) :=
  (isCompact_image_Icc_ifsWord w).isBounded

/-- Every closed word cylinder `ifsWord f w '' Set.Icc 0 1` is closed in `ℝ`. -/
theorem isClosed_image_Icc_ifsWord (w : List ℕ+) :
    IsClosed (ifsWord f w '' Set.Icc 0 1) :=
  (isCompact_image_Icc_ifsWord w).isClosed

/-- Every open word cylinder `ifsWord f w '' Set.Ioo 0 1` is open in `ℝ`. -/
theorem isOpen_image_Ioo_ifsWord (w : List ℕ+) :
    IsOpen (ifsWord f w '' Set.Ioo 0 1) := by
  obtain ⟨a, b, -, -, -, -, hIoo⟩ := exists_Icc_Ioo_image_ifsWord (f := f) w
  exact hIoo ▸ isOpen_Ioo

/-- Every open single-branch cylinder `f n '' Set.Ioo 0 1` is open in `ℝ`. -/
theorem isOpen_image_Ioo (n : ℕ+) : IsOpen (f n '' Set.Ioo 0 1) := by
  simpa only [ifsWord_singleton] using isOpen_image_Ioo_ifsWord (f := f) [n]

/-- The closure of `ifsWord f w '' Set.Ioo 0 1` is `ifsWord f w '' Set.Icc 0 1`. -/
theorem closure_image_Ioo_ifsWord (w : List ℕ+) :
    closure (ifsWord f w '' Set.Ioo 0 1) = ifsWord f w '' Set.Icc 0 1 := by
  obtain ⟨a, b, -, hab, -, hIcc, hIoo⟩ := exists_Icc_Ioo_image_ifsWord (f := f) w
  rw [hIoo, hIcc, closure_Ioo hab.ne]

/-- The closure of `f n '' Set.Ioo 0 1` is `f n '' Set.Icc 0 1`. -/
theorem closure_image_Ioo (n : ℕ+) :
    closure (f n '' Set.Ioo 0 1) = f n '' Set.Icc 0 1 := by
  simpa only [ifsWord_singleton] using closure_image_Ioo_ifsWord (f := f) [n]

/-- The metric diameter of `ifsWord f w '' Set.Icc 0 1` equals `|ifsWord f w 1 - ifsWord f w 0|`. -/
theorem diam_image_Icc_ifsWord (w : List ℕ+) :
    Metric.diam (ifsWord f w '' Set.Icc 0 1) = |ifsWord f w 1 - ifsWord f w 0| := by
  rcases strictMonoOn_or_strictAntiOn_ifsWord (f := f) w with hmono | hanti
  · have hlt := hmono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
      zero_lt_one
    rw [(continuousOn_ifsWord w).image_Icc_of_monotoneOn zero_le_one hmono.monotoneOn,
      Real.diam_Icc hlt.le, abs_of_pos (sub_pos.mpr hlt)]
  · have hlt := hanti (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
      zero_lt_one
    rw [(continuousOn_ifsWord w).image_Icc_of_antitoneOn zero_le_one hanti.antitoneOn,
      Real.diam_Icc hlt.le, abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]

/-- The metric diameter of `f n '' Set.Icc 0 1` equals `|f n 1 - f n 0|`. -/
theorem diam_image_Icc (n : ℕ+) :
    Metric.diam (f n '' Set.Icc 0 1) = |f n 1 - f n 0| := by
  simpa only [ifsWord_singleton] using diam_image_Icc_ifsWord (f := f) [n]

/-- Every closed word cylinder `ifsWord f w '' Set.Icc 0 1` has strictly positive diameter. -/
theorem diam_image_Icc_ifsWord_pos (w : List ℕ+) :
    0 < Metric.diam (ifsWord f w '' Set.Icc 0 1) := by
  obtain ⟨a, b, -, hab, -, hIcc, -⟩ := exists_Icc_Ioo_image_ifsWord (f := f) w
  rw [hIcc, Real.diam_Icc hab.le]
  exact sub_pos.mpr hab

/-- Every single-branch cylinder `f n '' Set.Icc 0 1` has strictly positive diameter. -/
theorem diam_image_Icc_pos (n : ℕ+) :
    0 < Metric.diam (f n '' Set.Icc 0 1) := by
  simpa only [ifsWord_singleton] using diam_image_Icc_ifsWord_pos (f := f) [n]

/-- For distinct branch indices `i ≠ j`, `f i '' Set.Ioo 0 1` and `f j '' Set.Icc 0 1` are
disjoint. -/
theorem disjoint_image_Ioo_Icc {i j : ℕ+} (hij : i ≠ j) :
    Disjoint (f i '' Set.Ioo 0 1) (f j '' Set.Icc 0 1) := by
  rw [← closure_image_Ioo j]
  exact (osc hij).closure_right (isOpen_image_Ioo i)

/-- Distinct finite words `u ≠ v` of equal length have disjoint open cylinders. -/
theorem disjoint_image_Ioo_ifsWord {u v : List ℕ+} (hlen : u.length = v.length) (huv : u ≠ v) :
    Disjoint (ifsWord f u '' Set.Ioo 0 1) (ifsWord f v '' Set.Ioo 0 1) := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact (huv rfl).elim
    | cons _ _ => simp at hlen
  | cons a u' ih =>
    cases v with
    | nil => simp at hlen
    | cons b v' =>
      have hlen' : u'.length = v'.length := Nat.succ.inj hlen
      rw [ifsWord_cons_comp, ifsWord_cons_comp, Set.image_comp, Set.image_comp]
      rcases eq_or_ne a b with rfl | hab
      · have huv' : u' ≠ v' := fun h ↦ huv (congrArg (List.cons a) h)
        rw [Set.disjoint_left]
        rintro _ ⟨x, ⟨s, hs, rfl⟩, rfl⟩ ⟨y, ⟨t, ht, rfl⟩, hxy⟩
        have hxeq : ifsWord f u' s = ifsWord f v' t :=
          injOn a (Set.Ioo_subset_Icc_self (mapsTo_ifsWord_Ioo u' hs))
            (Set.Ioo_subset_Icc_self (mapsTo_ifsWord_Ioo v' ht)) hxy.symm
        exact Set.disjoint_left.mp (ih hlen' huv') ⟨s, hs, rfl⟩ ⟨t, ht, hxeq.symm⟩
      · exact (osc hab).mono
          (Set.image_mono (mapsTo_ifsWord_Ioo u').image_subset)
          (Set.image_mono (mapsTo_ifsWord_Ioo v').image_subset)

/-- Distinct finite words `u ≠ v` of equal length satisfy
`Disjoint (ifsWord f u '' Set.Ioo 0 1) (ifsWord f v '' Set.Icc 0 1)`. -/
theorem disjoint_image_Ioo_Icc_ifsWord {u v : List ℕ+} (hlen : u.length = v.length)
    (huv : u ≠ v) :
    Disjoint (ifsWord f u '' Set.Ioo 0 1) (ifsWord f v '' Set.Icc 0 1) := by
  rw [← closure_image_Ioo_ifsWord v]
  exact (disjoint_image_Ioo_ifsWord hlen huv).closure_right (isOpen_image_Ioo_ifsWord u)

/-- At most one branch image `f i '' Set.Icc 0 1` contains `0`. -/
theorem eq_of_zero_mem_image_Icc {i j : ℕ+}
    (hi : 0 ∈ f i '' Set.Icc 0 1) (hj : 0 ∈ f j '' Set.Icc 0 1) : i = j := by
  by_contra hij
  obtain ⟨a₁, b₁, ha₁, hab₁, -, hIcc₁, hIoo₁⟩ := exists_Icc_Ioo_image (f := f) i
  obtain ⟨a₂, b₂, ha₂, hab₂, -, hIcc₂, hIoo₂⟩ := exists_Icc_Ioo_image (f := f) j
  rw [hIcc₁] at hi
  rw [hIcc₂] at hj
  have ha₁0 : a₁ = 0 := le_antisymm hi.1 ha₁
  have ha₂0 : a₂ = 0 := le_antisymm hj.1 ha₂
  subst ha₁0 ha₂0
  have hc_pos : 0 < min b₁ b₂ := lt_min hab₁ hab₂
  have hc₁ : min b₁ b₂ / 2 ∈ f i '' Set.Ioo 0 1 := by
    rw [hIoo₁]; exact ⟨by linarith, by linarith [min_le_left b₁ b₂]⟩
  have hc₂ : min b₁ b₂ / 2 ∈ f j '' Set.Ioo 0 1 := by
    rw [hIoo₂]; exact ⟨by linarith, by linarith [min_le_right b₁ b₂]⟩
  exact Set.disjoint_left.mp (osc hij) hc₁ hc₂

/-- At most one branch image `f i '' Set.Icc 0 1` contains `1`. -/
theorem eq_of_one_mem_image_Icc {i j : ℕ+}
    (hi : 1 ∈ f i '' Set.Icc 0 1) (hj : 1 ∈ f j '' Set.Icc 0 1) : i = j := by
  by_contra hij
  obtain ⟨a₁, b₁, -, hab₁, hb₁, hIcc₁, hIoo₁⟩ := exists_Icc_Ioo_image (f := f) i
  obtain ⟨a₂, b₂, -, hab₂, hb₂, hIcc₂, hIoo₂⟩ := exists_Icc_Ioo_image (f := f) j
  rw [hIcc₁] at hi
  rw [hIcc₂] at hj
  have hb₁1 : b₁ = 1 := le_antisymm hb₁ hi.2
  have hb₂1 : b₂ = 1 := le_antisymm hb₂ hj.2
  subst hb₁1 hb₂1
  have hc_lt : max a₁ a₂ < 1 := max_lt hab₁ hab₂
  have hc₁ : (max a₁ a₂ + 1) / 2 ∈ f i '' Set.Ioo 0 1 := by
    rw [hIoo₁]; exact ⟨by linarith [le_max_left a₁ a₂], by linarith⟩
  have hc₂ : (max a₁ a₂ + 1) / 2 ∈ f j '' Set.Ioo 0 1 := by
    rw [hIoo₂]; exact ⟨by linarith [le_max_right a₁ a₂], by linarith⟩
  exact Set.disjoint_left.mp (osc hij) hc₁ hc₂

end WordCalculus

/-! ### Section 3: Contraction, Symbolic Projection, and Coding Uniqueness -/

section SymbolicProjection

variable {f : ℕ+ → ℝ → ℝ} [IsInfiniteIFS f]

/-- Iterated `m`-block derivative bound: if every `m`-letter word has derivative bounded in
absolute value by `ρ ≥ 0` on `[0, 1]`, then every word of length `q * m` has derivative bounded in
absolute value by `ρ ^ q` on `[0, 1]`. -/
theorem abs_derivWithin_ifsWord_le_pow {m : ℕ+} {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hcontr : ∀ w : Fin m → ℕ+, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |derivWithin (ifsWord f (List.ofFn w)) (Set.Icc 0 1) x| ≤ ρ)
    {q : ℕ} {w : List ℕ+} (hw : w.length = q * (m : ℕ)) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    |derivWithin (ifsWord f w) (Set.Icc 0 1) x| ≤ ρ ^ q := by
  induction q generalizing w x with
  | zero =>
    rw [Nat.zero_mul, List.length_eq_zero_iff] at hw
    rw [hw, derivWithin_ifsWord_nil f hx, abs_one, pow_zero]
  | succ q ih =>
    let u : List ℕ+ := w.take m
    let v : List ℕ+ := w.drop m
    have hu_len : u.length = (m : ℕ) :=
      List.length_take_of_le (hw ▸ Nat.succ_mul q m ▸ Nat.le_add_left _ _)
    have hv_len : v.length = q * (m : ℕ) := by
      rw [List.length_drop, hw, Nat.succ_mul, Nat.add_sub_cancel]
    let uFn : Fin m → ℕ+ := fun i ↦ u[i.1]'(by rw [hu_len]; exact i.2)
    have hu_ofFn : List.ofFn uFn = u :=
      List.ext_getElem (by rw [List.length_ofFn, hu_len]) fun i _ _ ↦ by simp [uFn]
    rw [(List.take_append_drop (m : ℕ) w).symm, derivWithin_ifsWord_append u v hx, abs_mul,
      pow_succ']
    have hu_le : |derivWithin (ifsWord f u) (Set.Icc 0 1) (ifsWord f v x)| ≤ ρ := by
      rw [← hu_ofFn]; exact hcontr uFn _ (ifsWord_mem_Icc v hx)
    exact mul_le_mul hu_le (ih hv_len hx) (abs_nonneg _) hρ0

/-- Iterated `m`-block Lipschitz bound on `[0, 1]` for words of length `q * m`. -/
theorem abs_ifsWord_sub_le_pow_mul {m : ℕ+} {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hcontr : ∀ w : Fin m → ℕ+, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |derivWithin (ifsWord f (List.ofFn w)) (Set.Icc 0 1) x| ≤ ρ)
    {q : ℕ} {w : List ℕ+} (hw : w.length = q * (m : ℕ))
    {x y : ℝ} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    |ifsWord f w x - ifsWord f w y| ≤ ρ ^ q * |x - y| := by
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_derivWithin_le
      (differentiableOn_ifsWord (f := f) w)
      (fun z hz ↦ by
        rw [Real.norm_eq_abs]
        exact abs_derivWithin_ifsWord_le_pow hρ0 hcontr hw hz) hy hx

/-- Iterated `m`-block cylinder diameter bound `Metric.diam (ifsWord f w '' Set.Icc 0 1) ≤ ρ ^ q`
for words of length `q * m`. -/
theorem diam_image_Icc_ifsWord_le_pow {m : ℕ+} {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hcontr : ∀ w : Fin m → ℕ+, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |derivWithin (ifsWord f (List.ofFn w)) (Set.Icc 0 1) x| ≤ ρ)
    {q : ℕ} {w : List ℕ+} (hw : w.length = q * (m : ℕ)) :
    Metric.diam (ifsWord f w '' Set.Icc 0 1) ≤ ρ ^ q := by
  rw [diam_image_Icc_ifsWord]
  simpa only [sub_zero, abs_one, mul_one] using abs_ifsWord_sub_le_pow_mul hρ0 hcontr hw
    (Set.right_mem_Icc.mpr zero_le_one) (Set.left_mem_Icc.mpr zero_le_one)

/-- Appending a word `v` on the right shrinks the closed cylinder. -/
theorem image_Icc_ifsWord_append_subset (u v : List ℕ+) :
    ifsWord f (u ++ v) '' Set.Icc 0 1 ⊆ ifsWord f u '' Set.Icc 0 1 := by
  rw [ifsWord_append_comp, Set.image_comp]
  exact Set.image_mono (mapsTo_ifsWord v).image_subset

/-- Appending a word `v` on the right does not increase the cylinder diameter. -/
theorem diam_image_Icc_ifsWord_append_le (u v : List ℕ+) :
    Metric.diam (ifsWord f (u ++ v) '' Set.Icc 0 1) ≤
      Metric.diam (ifsWord f u '' Set.Icc 0 1) :=
  Metric.diam_mono (image_Icc_ifsWord_append_subset u v) (isBounded_image_Icc_ifsWord u)

/-- For every word `w` with `q * m ≤ w.length`, the cylinder diameter is bounded by `ρ ^ q`. -/
theorem diam_image_Icc_ifsWord_le_pow_of_le {m : ℕ+} {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hcontr : ∀ w : Fin m → ℕ+, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |derivWithin (ifsWord f (List.ofFn w)) (Set.Icc 0 1) x| ≤ ρ)
    {q : ℕ} {w : List ℕ+} (hw : q * (m : ℕ) ≤ w.length) :
    Metric.diam (ifsWord f w '' Set.Icc 0 1) ≤ ρ ^ q := by
  rw [(List.take_append_drop (q * (m : ℕ)) w).symm]
  exact (diam_image_Icc_ifsWord_append_le _ _).trans
    (diam_image_Icc_ifsWord_le_pow hρ0 hcontr (List.length_take_of_le hw))

/-- Along any digit sequence `a : ℕ+ → ℕ+`, the closed prefix cylinders form a nested antitone
sequence of sets. -/
theorem antitone_image_Icc_ifsPrefixWord (a : ℕ+ → ℕ+) :
    Antitone fun n : ℕ ↦ ifsWord f (ifsPrefixWord a n) '' Set.Icc 0 1 :=
  antitone_nat_of_succ_le fun n ↦ by
    rw [ifsPrefixWord_succ_concat]
    exact image_Icc_ifsWord_append_subset _ _

/-- Along any digit sequence `a : ℕ+ → ℕ+`, the prefix cylinder diameters tend to `0`. -/
theorem tendsto_diam_image_Icc_ifsPrefixWord (a : ℕ+ → ℕ+) :
    Tendsto (fun n : ℕ ↦ Metric.diam (ifsWord f (ifsPrefixWord a n) '' Set.Icc 0 1))
      atTop (𝓝 0) := by
  obtain ⟨m, ρ, hρ0, hρ1, hcontr⟩ := contraction (f := f)
  have hupper : ∀ n : ℕ,
      Metric.diam (ifsWord f (ifsPrefixWord a n) '' Set.Icc 0 1) ≤ ρ ^ (n / (m : ℕ)) := fun n ↦
    diam_image_Icc_ifsWord_le_pow_of_le hρ0.le (fun w x hx ↦ (hcontr w x hx).2)
      (by rw [length_ifsPrefixWord]; exact Nat.div_mul_le_self n m)
  have hdiv_nat : Tendsto (fun n : ℕ ↦ n / (m : ℕ)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b * (m : ℕ), fun _ hn ↦ (Nat.le_div_iff_mul_le m.2).mpr hn⟩
  exact squeeze_zero (fun _ ↦ Metric.diam_nonneg) hupper
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).comp hdiv_nat)

/-- Convergence of `n ↦ ifsWord f (ifsPrefixWord a n) 1` to `ifsProj f a`. -/
theorem tendsto_ifsWord_ifsPrefixWord_one (a : ℕ+ → ℕ+) :
    Tendsto (fun n : ℕ ↦ ifsWord f (ifsPrefixWord a n) 1) atTop (𝓝 (ifsProj f a)) := by
  have hcauchy : CauchySeq fun n : ℕ ↦ ifsWord f (ifsPrefixWord a n) 1 := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ :=
      (Metric.tendsto_atTop.mp (tendsto_diam_image_Icc_ifsPrefixWord (f := f) a)) ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdist : dist (ifsWord f (ifsPrefixWord a n) 1) (ifsWord f (ifsPrefixWord a N) 1) ≤
        Metric.diam (ifsWord f (ifsPrefixWord a N) '' Set.Icc 0 1) :=
      Metric.dist_le_diam_of_mem (isBounded_image_Icc_ifsWord _)
        (antitone_image_Icc_ifsPrefixWord a hn
          (Set.mem_image_of_mem _ (Set.right_mem_Icc.mpr zero_le_one)))
        (Set.mem_image_of_mem _ (Set.right_mem_Icc.mpr zero_le_one))
    have hdN : Metric.diam (ifsWord f (ifsPrefixWord a N) '' Set.Icc 0 1) < ε := by
      simpa [Real.dist_eq, abs_of_nonneg Metric.diam_nonneg] using hN N le_rfl
    exact hdist.trans_lt hdN
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcauchy
  rwa [ifsProj_eq_of_tendsto hx]

/-- For any sequence `z : ℕ → ℝ` in `[0, 1]`, `n ↦ ifsWord f (ifsPrefixWord a n) (z n)` converges
to `ifsProj f a`. -/
theorem tendsto_ifsWord_ifsPrefixWord (a : ℕ+ → ℕ+) {z : ℕ → ℝ}
    (hz : ∀ n : ℕ, z n ∈ Set.Icc 0 1) :
    Tendsto (fun n : ℕ ↦ ifsWord f (ifsPrefixWord a n) (z n)) atTop (𝓝 (ifsProj f a)) := by
  have hdiff : Tendsto (fun n : ℕ ↦
      dist (ifsWord f (ifsPrefixWord a n) (z n)) (ifsWord f (ifsPrefixWord a n) 1))
      atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ Metric.dist_le_diam_of_mem (isBounded_image_Icc_ifsWord _)
        (Set.mem_image_of_mem _ (hz n))
        (Set.mem_image_of_mem _ (Set.right_mem_Icc.mpr zero_le_one)))
      (tendsto_diam_image_Icc_ifsPrefixWord (f := f) a)
  refine tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ dist_triangle _ (ifsWord f (ifsPrefixWord a n) 1) _) ?_)
  simpa using hdiff.add (tendsto_iff_dist_tendsto_zero.mp (tendsto_ifsWord_ifsPrefixWord_one a))

/-- For every `n : ℕ`, `ifsProj f a` belongs to `ifsWord f (ifsPrefixWord a n) '' Set.Icc 0 1`. -/
theorem ifsProj_mem_image_ifsPrefixWord (a : ℕ+ → ℕ+) (n : ℕ) :
    ifsProj f a ∈ ifsWord f (ifsPrefixWord a n) '' Set.Icc 0 1 := by
  refine (isClosed_image_Icc_ifsWord _).mem_of_tendsto (tendsto_ifsWord_ifsPrefixWord_one a) ?_
  filter_upwards [eventually_ge_atTop n] with k hk
  exact antitone_image_Icc_ifsPrefixWord a hk
    (Set.mem_image_of_mem _ (Set.right_mem_Icc.mpr zero_le_one))

/-- Every symbolic projection `ifsProj f a` lies in `[0, 1]`. -/
theorem ifsProj_mem_Icc (a : ℕ+ → ℕ+) : ifsProj f a ∈ Set.Icc 0 1 := by
  simpa using ifsProj_mem_image_ifsPrefixWord (f := f) a 0

/-- The attractor `ifsAttractor f` is contained in `[0, 1]`. -/
theorem ifsAttractor_subset_Icc : ifsAttractor f ⊆ Set.Icc 0 1 := by
  intro x hx
  obtain ⟨a, rfl⟩ := mem_ifsAttractor_iff.mp hx
  exact ifsProj_mem_Icc a

/-- Unique intersection characterization: if `x ∈ ifsWord f (ifsPrefixWord a n) '' Set.Icc 0 1` for
every `n : ℕ`, then `ifsProj f a = x`. -/
theorem ifsProj_eq_of_forall_mem {a : ℕ+ → ℕ+} {x : ℝ}
    (hx : ∀ n : ℕ, x ∈ ifsWord f (ifsPrefixWord a n) '' Set.Icc 0 1) :
    ifsProj f a = x := by
  apply eq_of_dist_eq_zero
  refine le_antisymm ?_ dist_nonneg
  exact le_of_tendsto_of_tendsto tendsto_const_nhds
    (tendsto_diam_image_Icc_ifsPrefixWord (f := f) a)
    (Eventually.of_forall fun n ↦ Metric.dist_le_diam_of_mem (isBounded_image_Icc_ifsWord _)
      (ifsProj_mem_image_ifsPrefixWord a n) (hx n))

/-- One-step shift compatibility `ifsProj f a = f (a 1) (ifsProj f (fun k ↦ a (k + 1)))`. -/
theorem ifsProj_eq_apply_shift (a : ℕ+ → ℕ+) :
    ifsProj f a = f (a 1) (ifsProj f (fun k ↦ a (k + 1))) := by
  let a' : ℕ+ → ℕ+ := fun k ↦ a (k + 1)
  have h1 : Tendsto (fun n : ℕ ↦ ifsWord f (ifsPrefixWord a (n + 1)) 1) atTop (𝓝 (ifsProj f a)) :=
    (tendsto_add_atTop_iff_nat 1).mpr (tendsto_ifsWord_ifsPrefixWord_one a)
  have h2 : Tendsto (fun n : ℕ ↦ f (a 1) (ifsWord f (ifsPrefixWord a' n) 1))
      atTop (𝓝 (f (a 1) (ifsProj f a'))) :=
    ((continuousOn (a 1)).continuousWithinAt (ifsProj_mem_Icc a')).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_ifsWord_ifsPrefixWord_one a')
        (Eventually.of_forall fun _ ↦ ifsWord_mem_Icc _ (Set.right_mem_Icc.mpr zero_le_one)))
  have heq : (fun n : ℕ ↦ ifsWord f (ifsPrefixWord a (n + 1)) 1) =
      fun n : ℕ ↦ f (a 1) (ifsWord f (ifsPrefixWord a' n) 1) := by
    ext n; rw [ifsPrefixWord_succ_cons, ifsWord_cons]
  exact tendsto_nhds_unique h1 (heq ▸ h2)

/-- `n`-step prefix compatibility:
`ifsProj f a = ifsWord f (ifsPrefixWord a n) (ifsProj f (fun k ↦ a (n + k)))`. -/
theorem ifsProj_eq_ifsWord_ifsPrefixWord (a : ℕ+ → ℕ+) (n : ℕ) :
    ifsProj f a =
      ifsWord f (ifsPrefixWord a n)
        (ifsProj f (fun k ↦ a ⟨n + k.1, Nat.add_pos_right n k.2⟩)) := by
  let b : ℕ+ → ℕ+ := fun k ↦ a ⟨n + k.1, Nat.add_pos_right n k.2⟩
  have h1 : Tendsto (fun m : ℕ ↦ ifsWord f (ifsPrefixWord a (m + n)) 1) atTop (𝓝 (ifsProj f a)) :=
    (tendsto_add_atTop_iff_nat n).mpr (tendsto_ifsWord_ifsPrefixWord_one a)
  have h2 : Tendsto (fun m : ℕ ↦ ifsWord f (ifsPrefixWord a n) (ifsWord f (ifsPrefixWord b m) 1))
      atTop (𝓝 (ifsWord f (ifsPrefixWord a n) (ifsProj f b))) :=
    ((continuousOn_ifsWord (ifsPrefixWord a n)).continuousWithinAt
      (ifsProj_mem_Icc b)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_ifsWord_ifsPrefixWord_one b)
        (Eventually.of_forall fun _ ↦ ifsWord_mem_Icc _ (Set.right_mem_Icc.mpr zero_le_one)))
  have heq : (fun m : ℕ ↦ ifsWord f (ifsPrefixWord a (m + n)) 1) =
      fun m : ℕ ↦ ifsWord f (ifsPrefixWord a n) (ifsWord f (ifsPrefixWord b m) 1) := by
    ext m; rw [Nat.add_comm m n, ifsPrefixWord_add, ifsWord_append]
  exact tendsto_nhds_unique h1 (heq ▸ h2)

/-- The set of points in `ifsAttractor f` admitting two distinct digit sequences is countable. -/
theorem countable_nonUnique_ifsProj :
    {x ∈ ifsAttractor f |
      ∃ a b : ℕ+ → ℕ+, a ≠ b ∧ ifsProj f a = x ∧ ifsProj f b = x}.Countable := by
  refine ((Set.countable_range fun u : List ℕ+ ↦ ifsWord f u 0).union
    (Set.countable_range fun u : List ℕ+ ↦ ifsWord f u 1)).mono ?_
  rintro x ⟨-, a, b, hab, rfl, hbx⟩
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hab
  let u : List ℕ+ := ifsPrefixWord a (k : ℕ)
  let v : List ℕ+ := ifsPrefixWord b (k : ℕ)
  have hnot_Ioo : ifsProj f a ∉ ifsWord f u '' Set.Ioo 0 1 :=
    Set.disjoint_right.mp (disjoint_image_Ioo_Icc_ifsWord (by simp)
      (ifsPrefixWord_ne_of_ne hk)) (hbx ▸ ifsProj_mem_image_ifsPrefixWord b k)
  obtain ⟨t, ht, htu⟩ := ifsProj_mem_image_ifsPrefixWord (f := f) a k
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · exact Or.inl ⟨u, htu⟩
  · rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · exact Or.inr ⟨u, htu⟩
    · exact (hnot_Ioo ⟨t, ⟨ht0, ht1⟩, htu⟩).elim

/-- If a digit sequence `a : ℕ+ → ℕ+` tends to `∞`, then `ifsProj f a ∉ ({0, 1} : Set ℝ)`. -/
theorem ifsProj_notMem_zero_one_of_tendsto_atTop {a : ℕ+ → ℕ+} (ha : Tendsto a atTop atTop) :
    ifsProj f a ∉ ({0, 1} : Set ℝ) := by
  intro h01
  let y : ℕ → ℝ := fun k ↦ ifsProj f (fun j ↦ a ⟨k + j.1, Nat.add_pos_right k j.2⟩)
  have hy_step : ∀ k : ℕ, y k = f (a ⟨k + 1, Nat.succ_pos k⟩) (y (k + 1)) := fun k ↦ by
    have hshift := ifsProj_eq_apply_shift (f := f) (fun j ↦ a ⟨k + j.1, Nat.add_pos_right k j.2⟩)
    have h1 : (⟨k + (1 : ℕ+).1, Nat.add_pos_right k (1 : ℕ+).2⟩ : ℕ+) =
        ⟨k + 1, Nat.succ_pos k⟩ := rfl
    have htail : (fun j : ℕ+ ↦ a ⟨k + (j + 1).1, Nat.add_pos_right k (j + 1).2⟩) =
        fun j : ℕ+ ↦ a ⟨(k + 1) + j.1, Nat.add_pos_right (k + 1) j.2⟩ := by
      ext j
      exact congrArg a (Subtype.ext (by change k + (j.1 + 1) = (k + 1) + j.1; omega))
    rw [h1, htail] at hshift
    exact hshift
  have hy_01 : ∀ k : ℕ, y k = 0 ∨ y k = 1 := fun k ↦ by
    induction k with
    | zero =>
      have hy0 : y 0 = ifsProj f a :=
        congrArg (ifsProj f) (funext fun j ↦ congrArg a (Subtype.ext (Nat.zero_add j.1)))
      simpa [hy0] using h01
    | succ k ih =>
      have hy_mem : y (k + 1) ∈ Set.Icc (0 : ℝ) 1 := ifsProj_mem_Icc _
      rcases eq_or_lt_of_le hy_mem.1 with h0 | hpos
      · exact Or.inl h0.symm
      · rcases eq_or_lt_of_le hy_mem.2 with h1 | hlt1
        · exact Or.inr h1
        · have hin : y k ∈ Set.Ioo (0 : ℝ) 1 := by
            rw [hy_step k]; exact mapsTo_Ioo _ ⟨hpos, hlt1⟩
          rcases ih with hk0 | hk1 <;> linarith [hin.1, hin.2]
  let S₀ : Set ℕ+ := {i : ℕ+ | 0 ∈ f i '' Set.Icc 0 1}
  let S₁ : Set ℕ+ := {i : ℕ+ | 1 ∈ f i '' Set.Icc 0 1}
  have hS₀ : S₀.Subsingleton := fun _ hi _ hj ↦ eq_of_zero_mem_image_Icc hi hj
  have hS₁ : S₁.Subsingleton := fun _ hi _ hj ↦ eq_of_one_mem_image_Icc hi hj
  obtain ⟨M, hM⟩ := (hS₀.finite.union hS₁.finite).bddAbove
  have ha_mem : ∀ n : ℕ+, a n ∈ S₀ ∪ S₁ := fun n ↦ by
    let k : ℕ := (n : ℕ) - 1
    have hnk : (⟨k + 1, Nat.succ_pos k⟩ : ℕ+) = n := Subtype.ext (Nat.sub_add_cancel n.2)
    have himg : y k ∈ f (a n) '' Set.Icc 0 1 := by
      rw [hy_step k, hnk]; exact Set.mem_image_of_mem _ (ifsProj_mem_Icc _)
    rcases hy_01 k with hk0 | hk1
    · rw [hk0] at himg; exact Or.inl himg
    · rw [hk1] at himg; exact Or.inr himg
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp ha) (M + 1)
  have hle : (a N : ℕ) ≤ (M : ℕ) := hM (ha_mem N)
  have hge : (M : ℕ) + 1 ≤ (a N : ℕ) := hN N le_rfl
  omega

/-- If `a : ℕ+ → ℕ+` tends to `∞`, then `ifsProj f a ∈ Set.Ioo 0 1`. -/
theorem ifsProj_mem_Ioo_of_tendsto_atTop {a : ℕ+ → ℕ+} (ha : Tendsto a atTop atTop) :
    ifsProj f a ∈ Set.Ioo 0 1 := by
  have hIcc := ifsProj_mem_Icc (f := f) a
  have hnot := ifsProj_notMem_zero_one_of_tendsto_atTop (f := f) ha
  exact ⟨lt_of_le_of_ne hIcc.1 fun h0 ↦ hnot (Or.inl h0.symm),
    lt_of_le_of_ne hIcc.2 fun h1 ↦ hnot (Or.inr h1)⟩

/-- If `a : ℕ+ → ℕ+` tends to `∞`, then for every shift `k : ℕ` the shifted projection belongs to
`(0, 1)`. -/
theorem ifsProj_shift_mem_Ioo_of_tendsto_atTop {a : ℕ+ → ℕ+} (ha : Tendsto a atTop atTop)
    (k : ℕ) :
    ifsProj f (fun j ↦ a ⟨k + j.1, Nat.add_pos_right k j.2⟩) ∈ Set.Ioo 0 1 := by
  refine ifsProj_mem_Ioo_of_tendsto_atTop (tendsto_atTop_atTop.mpr fun b ↦ ?_)
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp ha b
  exact ⟨N, fun j hj ↦ hN ⟨k + j.1, Nat.add_pos_right k j.2⟩ (hj.trans (Nat.le_add_left j.1 k))⟩

/-- If `a : ℕ+ → ℕ+` tends to `∞`, then `ifsProj f a` belongs to the open prefix cylinder
`ifsWord f (ifsPrefixWord a n) '' Set.Ioo 0 1` for every `n : ℕ`. -/
theorem ifsProj_mem_image_Ioo_ifsPrefixWord_of_tendsto_atTop {a : ℕ+ → ℕ+}
    (ha : Tendsto a atTop atTop) (n : ℕ) :
    ifsProj f a ∈ ifsWord f (ifsPrefixWord a n) '' Set.Ioo 0 1 := by
  rw [ifsProj_eq_ifsWord_ifsPrefixWord a n]
  exact Set.mem_image_of_mem _ (ifsProj_shift_mem_Ioo_of_tendsto_atTop ha n)

/-- Global coding uniqueness for divergent digit sequences: if `Tendsto a atTop atTop` and
`ifsProj f b = ifsProj f a`, then `b = a`. -/
theorem ifsProj_unique_of_tendsto_atTop {a : ℕ+ → ℕ+} (ha : Tendsto a atTop atTop)
    (b : ℕ+ → ℕ+) (hb : ifsProj f b = ifsProj f a) : b = a := by
  by_contra hne
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  exact Set.disjoint_left.mp
    (disjoint_image_Ioo_Icc_ifsWord (by simp) (ifsPrefixWord_ne_of_ne hk.symm))
    (ifsProj_mem_image_Ioo_ifsPrefixWord_of_tendsto_atTop ha k)
    (hb ▸ ifsProj_mem_image_ifsPrefixWord b k)

/-- For any digit sequence `a : ℕ+ → ℕ+` tending to `∞`, `ifsDigit f (ifsProj f a) = a`. -/
theorem ifsDigit_ifsProj_of_tendsto_atTop {a : ℕ+ → ℕ+} (ha : Tendsto a atTop atTop) :
    ifsDigit f (ifsProj f a) = a :=
  ifsDigit_eq_of_unique rfl (ifsProj_unique_of_tendsto_atTop ha)

/-- Existential characterization of `divergentDigitSet f D` via divergent codings. -/
theorem mem_divergentDigitSet_iff_exists {D : Set ℕ+} {x : ℝ} :
    x ∈ divergentDigitSet f D ↔
      ∃ a : ℕ+ → ℕ+, (∀ n : ℕ+, a n ∈ D) ∧ Tendsto a atTop atTop ∧ ifsProj f a = x := by
  rw [mem_divergentDigitSet_iff]
  refine ⟨fun ⟨hx, hd, ht⟩ ↦ ⟨ifsDigit f x, hd, ht, ifsProj_ifsDigit hx⟩, ?_⟩
  rintro ⟨a, haD, ha_top, rfl⟩
  rw [ifsDigit_ifsProj_of_tendsto_atTop ha_top]
  exact ⟨ifsProj_mem_ifsAttractor f a, haD, ha_top⟩

/-- Existential characterization of `slowlyGrowingDigitSet f D φ` via divergent codings. -/
theorem mem_slowlyGrowingDigitSet_iff_exists {D : Set ℕ+} {φ : ℕ+ → ℝ} {x : ℝ} :
    x ∈ slowlyGrowingDigitSet f D φ ↔
      ∃ a : ℕ+ → ℕ+,
        (∀ n : ℕ+, a n ∈ D) ∧ Tendsto a atTop atTop ∧
          (∀ n : ℕ+, (a n : ℝ) ≤ φ n) ∧ ifsProj f a = x := by
  rw [mem_slowlyGrowingDigitSet_iff, mem_divergentDigitSet_iff_exists]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨a, haD, ha_top, rfl⟩, hφ⟩
    rw [ifsDigit_ifsProj_of_tendsto_atTop ha_top] at hφ
    exact ⟨a, haD, ha_top, hφ, rfl⟩
  · rintro ⟨a, haD, ha_top, hφ, rfl⟩
    rw [ifsDigit_ifsProj_of_tendsto_atTop ha_top]
    exact ⟨⟨a, haD, ha_top, rfl⟩, hφ⟩

/-- Existential characterization of `weightedProductDigitSet f D φ t g` via divergent codings. -/
theorem mem_weightedProductDigitSet_iff_exists {m : ℕ+} {D : Set ℕ+} {φ : ℕ+ → ℝ}
    {t : Fin m → ℝ} {g : Fin m → ℕ+ → ℕ+} {x : ℝ} :
    x ∈ weightedProductDigitSet f D φ t g ↔
      ∃ a : ℕ+ → ℕ+,
        (∀ n : ℕ+, a n ∈ D) ∧ Tendsto a atTop atTop ∧
          (∀ n : ℕ+, (∏ i : Fin m, (a (g i n) : ℝ) ^ (t i)) ≤ φ n) ∧ ifsProj f a = x := by
  rw [mem_weightedProductDigitSet_iff, mem_divergentDigitSet_iff_exists]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨a, haD, ha_top, rfl⟩, hφ⟩
    rw [ifsDigit_ifsProj_of_tendsto_atTop ha_top] at hφ
    exact ⟨a, haD, ha_top, hφ, rfl⟩
  · rintro ⟨a, haD, ha_top, hφ, rfl⟩
    rw [ifsDigit_ifsProj_of_tendsto_atTop ha_top]
    exact ⟨⟨a, haD, ha_top, rfl⟩, hφ⟩

end SymbolicProjection

/-! ### Section 4: Mean-Value and Bounded-Distortion Cylinder Bounds -/

section CylinderDistortion

variable {f : ℕ+ → ℝ → ℝ} [IsInfiniteIFS f]

/-- Mean-value theorem for word cylinders: there exists `c ∈ (0, 1)` such that
`|derivWithin (ifsWord f w) (Set.Icc 0 1) c| = Metric.diam (ifsWord f w '' Set.Icc 0 1)`. -/
theorem exists_abs_derivWithin_ifsWord_eq_diam (w : List ℕ+) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1,
      |derivWithin (ifsWord f w) (Set.Icc 0 1) c| = Metric.diam (ifsWord f w '' Set.Icc 0 1) := by
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (ifsWord f w) zero_lt_one
    (continuousOn_ifsWord w) ((differentiableOn_ifsWord w).mono Set.Ioo_subset_Icc_self)
  refine ⟨c, hc, ?_⟩
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hc.1 hc.2), hslope, sub_zero, div_one,
    diam_image_Icc_ifsWord]

/-- If `L ≤ |derivWithin (ifsWord f w) (Set.Icc 0 1) x|` on `[0, 1]`, then
`L ≤ Metric.diam (ifsWord f w '' Set.Icc 0 1)`. -/
theorem le_diam_image_Icc_ifsWord {w : List ℕ+} {L : ℝ}
    (hL : ∀ x ∈ Set.Icc (0 : ℝ) 1, L ≤ |derivWithin (ifsWord f w) (Set.Icc 0 1) x|) :
    L ≤ Metric.diam (ifsWord f w '' Set.Icc 0 1) := by
  obtain ⟨c, hc, hcdiam⟩ := exists_abs_derivWithin_ifsWord_eq_diam (f := f) w
  exact hcdiam ▸ hL c (Set.Ioo_subset_Icc_self hc)

/-- If `|derivWithin (ifsWord f w) (Set.Icc 0 1) x| ≤ U` on `[0, 1]`, then
`Metric.diam (ifsWord f w '' Set.Icc 0 1) ≤ U`. -/
theorem diam_image_Icc_ifsWord_le {w : List ℕ+} {U : ℝ}
    (hU : ∀ x ∈ Set.Icc (0 : ℝ) 1, |derivWithin (ifsWord f w) (Set.Icc 0 1) x| ≤ U) :
    Metric.diam (ifsWord f w '' Set.Icc 0 1) ≤ U := by
  obtain ⟨c, hc, hcdiam⟩ := exists_abs_derivWithin_ifsWord_eq_diam (f := f) w
  exact hcdiam ▸ hU c (Set.Ioo_subset_Icc_self hc)

/-- Bounded-distortion cylinder diameter lower bound: if `κ ≥ 1` bounds word derivative distortion
and `0 ≤ L` lower-bounds `|derivWithin (ifsWord f v) (Set.Icc 0 1)|` on `[0, 1]`, then
`Metric.diam (ifsWord f u '' Set.Icc 0 1) * (κ⁻¹ * L) ≤
  Metric.diam (ifsWord f (u ++ v) '' Set.Icc 0 1)`. -/
theorem diam_image_Icc_ifsWord_mul_le_append {κ L : ℝ} (hκ : 1 ≤ κ)
    (hbdp : ∀ w : List ℕ+, ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |derivWithin (ifsWord f w) (Set.Icc 0 1) x| ≤
        κ * |derivWithin (ifsWord f w) (Set.Icc 0 1) y|)
    {v : List ℕ+} (hL0 : 0 ≤ L)
    (hL : ∀ x ∈ Set.Icc (0 : ℝ) 1, L ≤ |derivWithin (ifsWord f v) (Set.Icc 0 1) x|)
    (u : List ℕ+) :
    Metric.diam (ifsWord f u '' Set.Icc 0 1) * (κ⁻¹ * L) ≤
      Metric.diam (ifsWord f (u ++ v) '' Set.Icc 0 1) := by
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  obtain ⟨θ₁, hθ₁, hd_uv⟩ := exists_abs_derivWithin_ifsWord_eq_diam (f := f) (u ++ v)
  obtain ⟨θ₂, hθ₂, hd_u⟩ := exists_abs_derivWithin_ifsWord_eq_diam (f := f) u
  have hθ₁_Icc : θ₁ ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hθ₁
  have hdist : Metric.diam (ifsWord f u '' Set.Icc 0 1) * κ⁻¹ ≤
      |derivWithin (ifsWord f u) (Set.Icc 0 1) (ifsWord f v θ₁)| := by
    rw [← hd_u, mul_comm, inv_mul_le_iff₀ hκ_pos]
    exact hbdp u θ₂ (Set.Ioo_subset_Icc_self hθ₂) (ifsWord f v θ₁) (ifsWord_mem_Icc v hθ₁_Icc)
  rw [← hd_uv, derivWithin_ifsWord_append u v hθ₁_Icc, abs_mul, ← mul_assoc]
  exact mul_le_mul hdist (hL θ₁ hθ₁_Icc) hL0 (abs_nonneg _)

/-- Every finite word composition `ifsWord f w` is Lipschitz on `[0, 1]`. -/
theorem lipschitzOnWith_ifsWord (w : List ℕ+) :
    ∃ K : ℝ≥0, LipschitzOnWith K (ifsWord f w) (Set.Icc 0 1) := by
  obtain ⟨x₀, -, hx₀⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one)
    (continuousOn_derivWithin_ifsWord (f := f) w).nnNorm
  exact ⟨‖derivWithin (ifsWord f w) (Set.Icc 0 1) x₀‖₊,
    (convex_Icc (0 : ℝ) 1).lipschitzOnWith_of_nnNorm_derivWithin_le
      (differentiableOn_ifsWord w) fun _ hx ↦ hx₀ hx⟩

private lemma sum_diam_image_Icc_le_one (s : Finset ℕ+) :
    (∑ n ∈ s, Metric.diam (f n '' Set.Icc 0 1)) ≤ 1 := by
  have hvol_eq : ∀ n : ℕ+,
      ENNReal.ofReal (Metric.diam (f n '' Set.Icc 0 1)) = volume (f n '' Set.Ioo 0 1) := fun n ↦ by
    obtain ⟨a, b, -, hab, -, hIcc, hIoo⟩ := exists_Icc_Ioo_image (f := f) n
    rw [hIcc, hIoo, Real.diam_Icc hab.le, Real.volume_Ioo]
  have henn : ENNReal.ofReal (∑ n ∈ s, Metric.diam (f n '' Set.Icc 0 1)) ≤ 1 := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Metric.diam_nonneg]
    calc
      (∑ n ∈ s, ENNReal.ofReal (Metric.diam (f n '' Set.Icc 0 1)))
          = ∑ n ∈ s, volume (f n '' Set.Ioo 0 1) := Finset.sum_congr rfl fun n _ ↦ hvol_eq n
      _ = volume (⋃ n ∈ s, f n '' Set.Ioo 0 1) :=
        (measure_biUnion_finset (fun i _ j _ hij ↦ osc hij)
          fun n _ ↦ (isOpen_image_Ioo n).measurableSet).symm
      _ ≤ volume (Set.Ioo (0 : ℝ) 1) :=
        measure_mono (Set.iUnion₂_subset fun n _ ↦ (mapsTo_Ioo n).image_subset)
      _ = 1 := by simp [Real.volume_Ioo]
  exact ENNReal.ofReal_le_one.mp henn

/-- The single-branch cylinder diameters `n ↦ Metric.diam (f n '' Set.Icc 0 1)` are summable. -/
theorem summable_diam_image_Icc :
    Summable fun n : ℕ+ ↦ Metric.diam (f n '' Set.Icc 0 1) :=
  summable_of_sum_le (fun _ ↦ Metric.diam_nonneg) sum_diam_image_Icc_le_one

/-- The sum of all single-branch cylinder diameters is at most `1`. -/
theorem tsum_diam_image_Icc_le_one :
    (∑' n : ℕ+, Metric.diam (f n '' Set.Icc 0 1)) ≤ 1 :=
  summable_diam_image_Icc.tsum_le_of_sum_le sum_diam_image_Icc_le_one

end CylinderDistortion

end IsInfiniteIFS

/-- Two-sided multiplicative comparability of cylinder diameters under
`[IsInfiniteIFS f] [IsBoundedDistortionIFS f]`. -/
theorem exists_bdp_diam_append {f : ℕ+ → ℝ → ℝ} [IsInfiniteIFS f] [IsBoundedDistortionIFS f] :
    ∃ κ : ℝ, 1 ≤ κ ∧ ∀ u v : List ℕ+,
      κ⁻¹ * (Metric.diam (ifsWord f u '' Set.Icc 0 1) *
          Metric.diam (ifsWord f v '' Set.Icc 0 1)) ≤
        Metric.diam (ifsWord f (u ++ v) '' Set.Icc 0 1) ∧
      Metric.diam (ifsWord f (u ++ v) '' Set.Icc 0 1) ≤
        κ * (Metric.diam (ifsWord f u '' Set.Icc 0 1) *
          Metric.diam (ifsWord f v '' Set.Icc 0 1)) := by
  obtain ⟨κ, hκ, hbdp⟩ := exists_bdp_all_words (f := f)
  have hκ_pos : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  refine ⟨κ ^ 2, by nlinarith, fun u v ↦ ?_⟩
  obtain ⟨θ_u, hθ_u, hd_u⟩ := IsInfiniteIFS.exists_abs_derivWithin_ifsWord_eq_diam (f := f) u
  obtain ⟨θ_v, hθ_v, hd_v⟩ := IsInfiniteIFS.exists_abs_derivWithin_ifsWord_eq_diam (f := f) v
  obtain ⟨θ_uv, hθ_uv, hd_uv⟩ :=
    IsInfiniteIFS.exists_abs_derivWithin_ifsWord_eq_diam (f := f) (u ++ v)
  have hu_Icc : θ_u ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hθ_u
  have hv_Icc : θ_v ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hθ_v
  have huv_Icc : θ_uv ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hθ_uv
  rw [← hd_uv, IsInfiniteIFS.derivWithin_ifsWord_append u v huv_Icc, abs_mul]
  refine ⟨?_, ?_⟩
  · have h1 : Metric.diam (ifsWord f u '' Set.Icc 0 1) * κ⁻¹ ≤
        |derivWithin (ifsWord f u) (Set.Icc 0 1) (ifsWord f v θ_uv)| := by
      rw [← hd_u, mul_comm, inv_mul_le_iff₀ hκ_pos]
      exact hbdp u θ_u hu_Icc _ (IsInfiniteIFS.ifsWord_mem_Icc v huv_Icc)
    have h2 : Metric.diam (ifsWord f v '' Set.Icc 0 1) * κ⁻¹ ≤
        |derivWithin (ifsWord f v) (Set.Icc 0 1) θ_uv| := by
      rw [← hd_v, mul_comm, inv_mul_le_iff₀ hκ_pos]
      exact hbdp v θ_v hv_Icc θ_uv huv_Icc
    exact (by ring : (κ ^ 2)⁻¹ * _ = (_ * κ⁻¹) * (_ * κ⁻¹)).trans_le
      (mul_le_mul h1 h2 (mul_nonneg Metric.diam_nonneg (inv_nonneg.mpr hκ_pos.le)) (abs_nonneg _))
  · have h1 : |derivWithin (ifsWord f u) (Set.Icc 0 1) (ifsWord f v θ_uv)| ≤
        κ * Metric.diam (ifsWord f u '' Set.Icc 0 1) :=
      hd_u ▸ hbdp u _ (IsInfiniteIFS.ifsWord_mem_Icc v huv_Icc) θ_u hu_Icc
    have h2 : |derivWithin (ifsWord f v) (Set.Icc 0 1) θ_uv| ≤
        κ * Metric.diam (ifsWord f v '' Set.Icc 0 1) :=
      hd_v ▸ hbdp v θ_uv huv_Icc θ_v hv_Icc
    exact (mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hκ_pos.le Metric.diam_nonneg)).trans_eq
      (by ring)

/-! ### Section 5: `ξ`-Regularity, Convergence Exponents, and Hausdorff Dimension Upper Bound -/

namespace IsXiRegularIFS

/-- Under `[IsXiRegularIFS f ξ]`, for every `ε > 0`, `∑_{n ∈ ℕ+} 1 / (ξ n) ^ (1 + ε)` converges. -/
theorem summable_one_div_xi_rpow {f : ℕ+ → ℝ → ℝ} {ξ : ℕ+ → ℝ} [IsXiRegularIFS f ξ]
    {ε : ℝ} (hε : 0 < ε) :
    Summable fun n : ℕ+ ↦ 1 / (ξ n) ^ (1 + ε) := by
  obtain ⟨c₁, hc₁, _, _, hreg⟩ := regularity (f := f) (ξ := ξ) ε hε
  refine Summable.of_nonneg_of_le
    (fun n ↦ div_nonneg zero_le_one (Real.rpow_nonneg (xi_pos (f := f) n).le _))
    (fun n ↦ ?_) ((IsInfiniteIFS.summable_diam_image_Icc (f := f)).mul_left c₁⁻¹)
  have hle : c₁ / (ξ n) ^ (1 + ε) ≤ Metric.diam (f n '' Set.Icc 0 1) := by
    have hw := IsInfiniteIFS.le_diam_image_Icc_ifsWord (f := f) (w := [n]) fun x hx ↦ by
      rw [ifsWord_singleton]
      exact (hreg n x hx).1
    simpa only [ifsWord_singleton] using hw
  calc
    1 / (ξ n) ^ (1 + ε) = c₁⁻¹ * (c₁ / (ξ n) ^ (1 + ε)) := by field_simp
    _ ≤ c₁⁻¹ * Metric.diam (f n '' Set.Icc 0 1) :=
      mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hc₁.le)

/-- For any `ξ`-regular iIFS, the weight sequence satisfies `Tendsto ξ atTop atTop`. -/
theorem tendsto_xi_atTop {f : ℕ+ → ℝ → ℝ} {ξ : ℕ+ → ℝ} [IsXiRegularIFS f ξ] :
    Tendsto ξ atTop atTop := by
  have hsum := summable_one_div_xi_rpow (f := f) (ξ := ξ) zero_lt_one
  have hzero : Tendsto (fun n : ℕ+ ↦ 1 / (ξ n) ^ (2 : ℝ)) atTop (𝓝 0) := by
    have hcof := hsum.tendsto_cofinite_zero
    rw [show (1 : ℝ) + 1 = 2 from one_add_one_eq_two] at hcof
    refine hcof.mono_left fun s hs ↦ ?_
    obtain ⟨M, hM⟩ := (mem_cofinite.mp hs).bddAbove
    refine mem_atTop_sets.mpr ⟨M + 1, fun n hn ↦ ?_⟩
    by_contra hns
    have h1 : (n : ℕ) ≤ (M : ℕ) := hM hns
    have h2 : (M : ℕ) + 1 ≤ (n : ℕ) := hn
    omega
  rw [tendsto_atTop_atTop]
  intro b
  let B : ℝ := max b 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right b 1)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hzero) (1 / B ^ (2 : ℝ))
    (div_pos zero_lt_one (Real.rpow_pos_of_pos hB_pos 2))
  refine ⟨N, fun n hn ↦ ?_⟩
  have hxn_pos : 0 < ξ n := xi_pos (f := f) n
  have hlt := hN n hn
  rw [Real.dist_eq, sub_zero,
    abs_of_pos (div_pos zero_lt_one (Real.rpow_pos_of_pos hxn_pos 2)),
    one_div_lt_one_div (Real.rpow_pos_of_pos hxn_pos 2) (Real.rpow_pos_of_pos hB_pos 2)] at hlt
  have hBlt : B < ξ n := by
    by_contra! hle
    exact hlt.not_ge (Real.rpow_le_rpow hxn_pos.le hle zero_le_two)
  exact (le_max_left b 1).trans hBlt.le

/-- The set of nonnegative summability exponents defining `convergenceExponent D ξ` is nonempty
under `[IsXiRegularIFS f ξ]`. -/
theorem nonempty_convergenceExponentSet {f : ℕ+ → ℝ → ℝ} {ξ : ℕ+ → ℝ} [IsXiRegularIFS f ξ]
    (D : Set ℕ+) :
    {s : ℝ | 0 ≤ s ∧ Summable fun n : D ↦ 1 / (ξ n.1) ^ s}.Nonempty :=
  ⟨1 + 1, by norm_num,
    (summable_one_div_xi_rpow (f := f) zero_lt_one).comp_injective Subtype.coe_injective⟩

/-- Under `[IsXiRegularIFS f ξ]`, `convergenceExponent D ξ ≤ 1` for every `D ⊆ ℕ+`. -/
theorem convergenceExponent_le_one {f : ℕ+ → ℝ → ℝ} {ξ : ℕ+ → ℝ} [IsXiRegularIFS f ξ]
    (D : Set ℕ+) :
    convergenceExponent D ξ ≤ 1 :=
  le_of_forall_pos_le_add fun ε hε ↦
    convergenceExponent_le_of_summable (by linarith)
      ((summable_one_div_xi_rpow (f := f) hε).comp_injective Subtype.coe_injective)

/-- Monotonicity of `D`-series summability in the exponent `s` under `[IsXiRegularIFS f ξ]`. -/
theorem summable_of_le {f : ℕ+ → ℝ → ℝ} {ξ : ℕ+ → ℝ} [IsXiRegularIFS f ξ]
    {D : Set ℕ+} {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂)
    (hsum : Summable fun n : D ↦ 1 / (ξ n.1) ^ s₁) :
    Summable fun n : D ↦ 1 / (ξ n.1) ^ s₂ := by
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp (tendsto_xi_atTop (f := f) (ξ := ξ))) (1 : ℝ)
  refine Summable.of_norm_bounded_eventually hsum ?_
  rw [eventually_cofinite]
  have hfin : ({m : ℕ+ | m < N}).Finite :=
    ((Finset.range (N : ℕ)).finite_toSet.preimage PNat.coe_injective.injOn).subset
      fun m hm ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr hm)
  refine (hfin.preimage Subtype.coe_injective.injOn).subset fun n hn ↦ ?_
  simp only [Set.mem_ofPred_eq, not_le] at hn
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  by_contra! hge
  have hxi1 : 1 ≤ ξ n.1 := hN n.1 hge
  have hxi_pos : 0 < ξ n.1 := lt_of_lt_of_le zero_lt_one hxi1
  have hbound : ‖1 / (ξ n.1) ^ s₂‖ ≤ 1 / (ξ n.1) ^ s₁ := by
    rw [Real.norm_of_nonneg (div_nonneg zero_le_one (Real.rpow_nonneg hxi_pos.le _))]
    exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hxi_pos s₁)
      (Real.rpow_le_rpow_of_exponent_le hxi1 hs)
  exact hn.not_ge hbound

/-- For every `s > convergenceExponent D ξ`, `∑_{n ∈ D} 1 / (ξ n) ^ s` converges. -/
theorem summable_of_convergenceExponent_lt {f : ℕ+ → ℝ → ℝ} {ξ : ℕ+ → ℝ} [IsXiRegularIFS f ξ]
    {D : Set ℕ+} {s : ℝ} (hs : convergenceExponent D ξ < s) :
    Summable fun n : D ↦ 1 / (ξ n.1) ^ s := by
  rw [convergenceExponent_def] at hs
  obtain ⟨s₁, hs₁, hlt⟩ :=
    (csInf_lt_iff (bddBelow_convergenceExponentSet D ξ)
      (nonempty_convergenceExponentSet (f := f) D)).mp hs
  exact summable_of_le (f := f) hlt.le hs₁.2

end IsXiRegularIFS

namespace IsDecayIFS

/-- Every `d`-decaying iIFS has strictly positive decay exponent `0 < d`. -/
theorem decay_pos {f : ℕ+ → ℝ → ℝ} {d : ℝ} [IsDecayIFS f d] : 0 < d := by
  by_contra! hd
  obtain ⟨N, hN⟩ :=
    (tendsto_atTop_atTop.mp (IsXiRegularIFS.tendsto_xi_atTop (f := f)
      (ξ := fun n : ℕ+ ↦ ((n : ℕ) : ℝ) ^ d))) (2 : ℝ)
  have hge2 : (2 : ℝ) ≤ ((N : ℕ) : ℝ) ^ d := hN N le_rfl
  have h1 : (1 : ℝ) ≤ ((N : ℕ) : ℝ) := by exact_mod_cast N.2
  have hle1 : ((N : ℕ) : ℝ) ^ d ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_le h1 hd
  linarith

end IsDecayIFS

section PureExponentIdentities

/-- For power weights `ξₙ = n ^ d` with `0 < d`, `convergenceExponent D (fun n ↦ n ^ d)` equals
`hirstExponent D / d`. -/
theorem convergenceExponent_pow_eq_hirstExponent_div {D : Set ℕ+} {d : ℝ} (hd : 0 < d) :
    convergenceExponent D (fun n : ℕ+ ↦ ((n : ℕ) : ℝ) ^ d) = hirstExponent D / d := by
  let ξ : ℕ+ → ℝ := fun n ↦ ((n : ℕ) : ℝ) ^ d
  let S₁ : Set ℝ := {t : ℝ | 0 ≤ t ∧ Summable fun n : D ↦ ((n.1 : ℕ) : ℝ) ^ (-t)}
  let S₂ : Set ℝ := {s : ℝ | 0 ≤ s ∧ Summable fun n : D ↦ 1 / (ξ n.1) ^ s}
  have hterm : ∀ (s : ℝ) (n : D), 1 / (ξ n.1) ^ s = ((n.1 : ℕ) : ℝ) ^ (-(d * s)) := fun s n ↦ by
    have hnn : (0 : ℝ) ≤ ((n.1 : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [one_div, ← Real.rpow_mul hnn d s, ← Real.rpow_neg hnn (d * s)]
  have hmem : ∀ s : ℝ, s ∈ S₂ ↔ d * s ∈ S₁ := fun s ↦ by
    simp only [S₁, S₂, Set.mem_ofPred_eq, hterm s]
    exact ⟨fun ⟨hs, hsum⟩ ↦ ⟨mul_nonneg hd.le hs, hsum⟩,
      fun ⟨hds, hsum⟩ ↦ ⟨nonneg_of_mul_nonneg_right hds hd, hsum⟩⟩
  have h2_sum : Summable fun n : D ↦ ((n.1 : ℕ) : ℝ) ^ (-(2 : ℝ)) :=
    (Real.summable_nat_rpow.mpr (by norm_num)).comp_injective
      fun a b h ↦ Subtype.ext (PNat.coe_inj.mp h)
  have hS₁_ne : S₁.Nonempty := ⟨2, by norm_num, h2_sum⟩
  have hS₂_ne : S₂.Nonempty := ⟨2 / d, (hmem (2 / d)).mpr
    (by rw [mul_div_cancel₀ 2 hd.ne']; exact ⟨by norm_num, h2_sum⟩)⟩
  rw [convergenceExponent_def, hirstExponent_def]
  change sInf S₂ = sInf S₁ / d
  refine le_antisymm ?_ ?_
  · rw [le_div_iff₀ hd]
    refine le_csInf hS₁_ne fun t ht ↦ ?_
    have htd : t / d ∈ S₂ := (hmem (t / d)).mpr (by rwa [mul_div_cancel₀ t hd.ne'])
    exact (le_div_iff₀ hd).mp (csInf_le (bddBelow_convergenceExponentSet D ξ) htd)
  · refine le_csInf hS₂_ne fun s hs ↦ ?_
    rw [div_le_iff₀ hd, mul_comm]
    exact csInf_le (bddBelow_hirstExponentSet D) ((hmem s).mp hs)

/-- On the full positive-integer set `Set.univ`, Hirst's exponent equals `1`. -/
@[simp]
theorem hirstExponent_univ : hirstExponent Set.univ = 1 := by
  refine le_antisymm (hirstExponent_le_one Set.univ) ?_
  rw [hirstExponent_def]
  have hne : {s : ℝ | 0 ≤ s ∧ Summable fun n : (Set.univ : Set ℕ+) ↦
      ((n.1 : ℕ) : ℝ) ^ (-s)}.Nonempty :=
    ⟨2, by norm_num, (Real.summable_nat_rpow.mpr (by norm_num)).comp_injective
      fun a b h ↦ Subtype.ext (PNat.coe_inj.mp h)⟩
  refine le_csInf hne fun s ⟨_, hsum⟩ ↦ ?_
  have hsum_pnat : Summable fun n : ℕ+ ↦ ((n : ℕ) : ℝ) ^ (-s) :=
    (Equiv.Set.univ ℕ+).summable_iff.mp hsum
  have hsum_shift : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-s) :=
    (Equiv.pnatEquivNat.symm.summable_iff.mpr hsum_pnat).congr fun k ↦ by simp [Equiv.pnatEquivNat]
  have hlt : -s < -1 := Real.summable_nat_rpow.mp ((_root_.summable_nat_add_iff 1).mp hsum_shift)
  linarith

end PureExponentIdentities

section UpperBound

private lemma ennreal_tsum_fin_prod_le_one {α : Type*} {g : α → ℝ≥0∞}
    (hg : (∑' a : α, g a) ≤ 1) (k : ℕ) :
    (∑' w : Fin k → α, ∏ i : Fin k, g (w i)) ≤ 1 := by
  induction k with
  | zero => rw [tsum_fintype]; simp
  | succ k ih =>
    let e : α × (Fin k → α) ≃ (Fin (k + 1) → α) := Fin.consEquiv fun _ ↦ α
    rw [← e.tsum_eq]
    have hcons : ∀ p : α × (Fin k → α),
        (∏ i : Fin (k + 1), g (e p i)) = g p.1 * ∏ i : Fin k, g (p.2 i) := fun _ ↦ by
      rw [Fin.prod_univ_succ]; rfl
    rw [tsum_congr hcons, tsum_prod', tsum_congr fun _ ↦ ENNReal.tsum_mul_left]
    calc
      (∑' a : α, g a * ∑' u : Fin k → α, ∏ i : Fin k, g (u i))
          ≤ ∑' a : α, g a * 1 := tsum_le_tsum fun a ↦ by gcongr
      _ = ∑' a : α, g a := by simp
      _ ≤ 1 := hg

private lemma dimH_divergentDigitSet_le_tail {f : ℕ+ → ℝ → ℝ} [IsInfiniteIFS f]
    (D : Set ℕ+) (M : ℕ+) :
    dimH (divergentDigitSet f D) ≤
      dimH {y : ℝ | ∃ b : ℕ+ → ℕ+, (∀ j : ℕ+, b j ∈ D ∧ M ≤ b j) ∧ ifsProj f b = y} := by
  let T : Set ℝ := {y : ℝ | ∃ b : ℕ+ → ℕ+, (∀ j : ℕ+, b j ∈ D ∧ M ≤ b j) ∧ ifsProj f b = y}
  have hT_sub : T ⊆ Set.Icc 0 1 := by rintro y ⟨b, -, rfl⟩; exact IsInfiniteIFS.ifsProj_mem_Icc b
  have hcov : divergentDigitSet f D ⊆ ⋃ u : List ℕ+, ifsWord f u '' T := by
    intro x hx
    obtain ⟨a, haD, ha_top, rfl⟩ := (IsInfiniteIFS.mem_divergentDigitSet_iff_exists (f := f)).mp hx
    obtain ⟨K, hK⟩ := (tendsto_atTop_atTop.mp ha_top) M
    let b : ℕ+ → ℕ+ := fun j ↦ a ⟨(K : ℕ) + j.1, Nat.add_pos_right (K : ℕ) j.2⟩
    refine Set.mem_iUnion.mpr ⟨ifsPrefixWord a (K : ℕ), ifsProj f b, ⟨b, fun j ↦ ?_, rfl⟩,
      (IsInfiniteIFS.ifsProj_eq_ifsWord_ifsPrefixWord a (K : ℕ)).symm⟩
    refine ⟨haD _, hK _ ?_⟩
    change (K : ℕ) ≤ (K : ℕ) + j.1
    exact Nat.le_add_right _ _
  refine (dimH_mono hcov).trans ?_
  rw [dimH_iUnion]
  refine iSup_le fun u ↦ ?_
  obtain ⟨K_u, hLip⟩ := IsInfiniteIFS.lipschitzOnWith_ifsWord (f := f) u
  exact (hLip.mono hT_sub).dimH_image_le

private lemma dimH_tailSet_le_of_bounds {f : ℕ+ → ℝ → ℝ} [IsInfiniteIFS f]
    (S : Set ℕ+) (wgt : ℕ+ → ℝ) (t : ℝ≥0)
    (hwgt0 : ∀ n ∈ S, 0 ≤ wgt n)
    (hderiv : ∀ n ∈ S, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |derivWithin (f n) (Set.Icc 0 1) x| ≤ wgt n ∧
        |derivWithin (f n) (Set.Icc 0 1) x| ≤ 1 / 2)
    (hsum : (∑' d : S, ENNReal.ofReal (wgt d.1 ^ (t : ℝ))) ≤ 1) :
    dimH {y : ℝ | ∃ b : ℕ+ → ℕ+, (∀ j : ℕ+, b j ∈ S) ∧ ifsProj f b = y} ≤ (t : ℝ≥0∞) := by
  let T : Set ℝ := {y : ℝ | ∃ b : ℕ+ → ℕ+, (∀ j : ℕ+, b j ∈ S) ∧ ifsProj f b = y}
  refine dimH_le_of_hausdorffMeasure_ne_top ?_
  suffices hmeas : μH[(t : ℝ)] T ≤ 1 from (hmeas.trans_lt ENNReal.one_lt_top).ne
  let C : ∀ k : ℕ, (Fin k → S) → Set ℝ :=
    fun k w ↦ ifsWord f (List.ofFn fun i : Fin k ↦ (w i).1) '' Set.Icc 0 1
  let r : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ k)
  have hr_zero : Tendsto r atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have hediam_le : ∀ (k : ℕ) (w : Fin k → S), Metric.ediam (C k w) ≤ r k := fun k w ↦ by
    have hbdd := IsInfiniteIFS.isBounded_image_Icc_ifsWord
      (f := f) (List.ofFn fun i : Fin k ↦ (w i).1)
    have hdiam_le : Metric.diam (C k w) ≤ (1 / 2 : ℝ) ^ k := by
      refine IsInfiniteIFS.diam_image_Icc_ifsWord_le fun x hx ↦ ?_
      simpa using IsInfiniteIFS.abs_derivWithin_ifsWord_ofFn_le_prod
        (f := f) (fun i : Fin k ↦ (w i).1) (g := fun _ ↦ (1 / 2 : ℝ))
        (fun i y hy ↦ (hderiv (w i).1 (w i).2 y hy).2) hx
    rw [← ENNReal.ofReal_toReal hbdd.ediam_ne_top]
    exact ENNReal.ofReal_le_ofReal hdiam_le
  have hcover_k : ∀ k : ℕ, T ⊆ ⋃ w : Fin k → S, C k w := by
    rintro k _ ⟨b, hb, rfl⟩
    let w : Fin k → S := fun i ↦ ⟨b ⟨i.1 + 1, Nat.succ_pos i.1⟩, hb _⟩
    refine Set.mem_iUnion.mpr ⟨w, ?_⟩
    change ifsProj f b ∈ ifsWord f (List.ofFn fun i : Fin k ↦ (w i).1) '' Set.Icc 0 1
    rw [← ifsPrefixWord_def b k]
    exact IsInfiniteIFS.ifsProj_mem_image_ifsPrefixWord b k
  have ht_nn : 0 ≤ (t : ℝ) := NNReal.coe_nonneg t
  have hlevel_le : ∀ k : ℕ, (∑' w : Fin k → S, Metric.ediam (C k w) ^ (t : ℝ)) ≤ 1 := fun k ↦ by
    refine (tsum_le_tsum fun w ↦ ?_).trans (ennreal_tsum_fin_prod_le_one hsum k)
    have hbdd := IsInfiniteIFS.isBounded_image_Icc_ifsWord
      (f := f) (List.ofFn fun i : Fin k ↦ (w i).1)
    have hdiam_le : Metric.diam (C k w) ≤ ∏ i : Fin k, wgt (w i).1 :=
      IsInfiniteIFS.diam_image_Icc_ifsWord_le fun x hx ↦
        IsInfiniteIFS.abs_derivWithin_ifsWord_ofFn_le_prod
          (f := f) (fun i : Fin k ↦ (w i).1) (g := wgt)
          (fun i y hy ↦ (hderiv (w i).1 (w i).2 y hy).1) hx
    have htoReal : (Metric.ediam (C k w)).toReal ≤ ∏ i : Fin k, wgt (w i).1 := hdiam_le
    calc
      Metric.ediam (C k w) ^ (t : ℝ)
          = ENNReal.ofReal (Metric.ediam (C k w)).toReal ^ (t : ℝ) := by
        rw [ENNReal.ofReal_toReal hbdd.ediam_ne_top]
      _ ≤ ENNReal.ofReal (∏ i : Fin k, wgt (w i).1) ^ (t : ℝ) :=
        ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal htoReal) ht_nn
      _ = (∏ i : Fin k, ENNReal.ofReal (wgt (w i).1)) ^ (t : ℝ) := by
        rw [ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hwgt0 (w i).1 (w i).2]
      _ = ∏ i : Fin k, ENNReal.ofReal (wgt (w i).1) ^ (t : ℝ) :=
        (ENNReal.prod_rpow_of_nonneg ht_nn).symm
      _ = ∏ i : Fin k, ENNReal.ofReal (wgt (w i).1 ^ (t : ℝ)) :=
        Finset.prod_congr rfl fun i _ ↦
          ENNReal.ofReal_rpow_of_nonneg (hwgt0 (w i).1 (w i).2) ht_nn
  exact (MeasureTheory.Measure.hausdorffMeasure_le_liminf_tsum (t : ℝ) T r hr_zero C
    (Eventually.of_forall hediam_le) (Eventually.of_forall hcover_k)).trans
    (liminf_le_of_le (by isBoundedDefault) fun b hb ↦
      let ⟨k, hk⟩ := hb.exists; hk.trans (hlevel_le k))

private lemma ennreal_tsum_subset_le_one {D S : Set ℕ+} (hSD : S ⊆ D) {ξ : ℕ+ → ℝ}
    (hξ : ∀ n : ℕ+, 0 < ξ n) {η α t : ℝ} (hη : 0 < η)
    (hsum_D : Summable fun d : D ↦ 1 / (ξ d.1) ^ (t * α))
    (hη_pow : η ^ t ≤ ((∑' d : D, 1 / (ξ d.1) ^ (t * α)) + 1)⁻¹) :
    (∑' d : S, ENNReal.ofReal ((η * (1 / (ξ d.1) ^ α)) ^ t)) ≤ 1 := by
  let incl : S → D := fun d ↦ ⟨d.1, hSD d.2⟩
  have hinj : Function.Injective incl := fun a b h ↦ Subtype.ext (Subtype.mk.inj h)
  have hsum_S : Summable fun d : S ↦ 1 / (ξ d.1) ^ (t * α) :=
    Summable.comp_injective (i := incl) hsum_D hinj
  have hsum_scaled : Summable fun d : S ↦ (η * (1 / (ξ d.1) ^ α)) ^ t := by
    refine (hsum_S.mul_left (η ^ t)).congr fun d ↦ ?_
    have hxi_pos : 0 < ξ d.1 := hξ d.1
    rw [Real.mul_rpow hη.le (div_nonneg zero_le_one (Real.rpow_nonneg hxi_pos.le _)),
      Real.div_rpow zero_le_one (Real.rpow_nonneg hxi_pos.le _) _, Real.one_rpow,
      ← Real.rpow_mul hxi_pos.le, mul_comm α t]
  have hnn : ∀ d : S, 0 ≤ (η * (1 / (ξ d.1) ^ α)) ^ t := fun d ↦
    Real.rpow_nonneg
      (mul_nonneg hη.le (div_nonneg zero_le_one (Real.rpow_nonneg (hξ d.1).le _))) _
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum_scaled, ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have hterm : (fun d : S ↦ (η * (1 / (ξ d.1) ^ α)) ^ t) =
      fun d : S ↦ η ^ t * (1 / (ξ d.1) ^ (t * α)) := by
    ext d
    have hxi_pos : 0 < ξ d.1 := hξ d.1
    rw [Real.mul_rpow hη.le (div_nonneg zero_le_one (Real.rpow_nonneg hxi_pos.le _)),
      Real.div_rpow zero_le_one (Real.rpow_nonneg hxi_pos.le _) _, Real.one_rpow,
      ← Real.rpow_mul hxi_pos.le, mul_comm α t]
  rw [hterm, tsum_mul_left]
  have hS_le_D : (∑' d : S, 1 / (ξ d.1) ^ (t * α)) ≤ ∑' d : D, 1 / (ξ d.1) ^ (t * α) := by
    refine hsum_S.tsum_le_of_sum_le fun F ↦ ?_
    classical
    let emb : S ↪ D := ⟨incl, hinj⟩
    calc
      (∑ d ∈ F, 1 / (ξ d.1) ^ (t * α))
          = ∑ d ∈ F.map emb, 1 / (ξ d.1) ^ (t * α) :=
        (Finset.sum_map F emb fun d : D ↦ 1 / (ξ d.1) ^ (t * α)).symm
      _ ≤ ∑' d : D, 1 / (ξ d.1) ^ (t * α) :=
        hsum_D.sum_le_tsum (F.map emb) fun d _ ↦
          div_nonneg zero_le_one (Real.rpow_nonneg (hξ d.1).le _)
  have hD_nn : 0 ≤ ∑' d : D, 1 / (ξ d.1) ^ (t * α) :=
    tsum_nonneg fun d ↦ div_nonneg zero_le_one (Real.rpow_nonneg (hξ d.1).le _)
  calc
    η ^ t * (∑' d : S, 1 / (ξ d.1) ^ (t * α))
        ≤ ((∑' d : D, 1 / (ξ d.1) ^ (t * α)) + 1)⁻¹ * (∑' d : D, 1 / (ξ d.1) ^ (t * α)) :=
      mul_le_mul hη_pow hS_le_D
        (tsum_nonneg fun d ↦ div_nonneg zero_le_one (Real.rpow_nonneg (hξ d.1).le _))
        (inv_nonneg.mpr (by linarith))
    _ ≤ 1 := (inv_mul_le_iff₀ (by linarith)).mpr (by linarith)

/-- Cao–Wang–Wu Hausdorff dimension upper bound: for every `ξ`-regular iIFS `f` on `[0, 1]` and
every subset `D ⊆ ℕ+` (without assuming the Bounded Distortion Property),
`dimH (divergentDigitSet f D) ≤ ENNReal.ofReal (convergenceExponent D ξ)`. -/
theorem dimH_divergentDigitSet_le {f : ℕ+ → ℝ → ℝ} {ξ : ℕ+ → ℝ} [IsXiRegularIFS f ξ]
    (D : Set ℕ+) :
    dimH (divergentDigitSet f D) ≤ ENNReal.ofReal (convergenceExponent D ξ) := by
  have hs₀_nn : 0 ≤ convergenceExponent D ξ := convergenceExponent_nonneg D ξ
  suffices hmain : ∀ t : ℝ≥0, convergenceExponent D ξ < (t : ℝ) →
      dimH (divergentDigitSet f D) ≤ (t : ℝ≥0∞) by
    refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
    rcases eq_or_ne r ⊤ with rfl | hr_top
    · exact le_top
    · lift r to ℝ≥0 using hr_top
      refine hmain r ?_
      by_contra! hle
      exact hr.not_ge (ENNReal.ofReal_coe_nnreal ▸ ENNReal.ofReal_le_ofReal hle)
  intro t ht
  have ht_pos : 0 < (t : ℝ) := hs₀_nn.trans_lt ht
  let ε : ℝ := min (1 / 4) (((t : ℝ) - convergenceExponent D ξ) / (4 * (t : ℝ)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (sub_pos.mpr ht) (by linarith))
  have hε_le : ε ≤ 1 / 4 := min_le_left _ _
  have h12ε_pos : 0 < 1 - 2 * ε := by linarith
  have hs₀_lt : convergenceExponent D ξ < (t : ℝ) * (1 - 2 * ε) := by
    have hmul : 2 * (t : ℝ) * ε ≤ ((t : ℝ) - convergenceExponent D ξ) / 2 := by
      calc
        2 * (t : ℝ) * ε ≤
            2 * (t : ℝ) * (((t : ℝ) - convergenceExponent D ξ) / (4 * (t : ℝ))) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = ((t : ℝ) - convergenceExponent D ξ) / 2 := by field_simp; ring
    nlinarith
  have hsum_D : Summable fun d : D ↦ 1 / (ξ d.1) ^ ((t : ℝ) * (1 - 2 * ε)) :=
    IsXiRegularIFS.summable_of_convergenceExponent_lt (f := f) hs₀_lt
  let S_sum : ℝ := ∑' d : D, 1 / (ξ d.1) ^ ((t : ℝ) * (1 - 2 * ε))
  have hS_nn : 0 ≤ S_sum :=
    tsum_nonneg fun d ↦ div_nonneg zero_le_one
      (Real.rpow_nonneg (IsXiRegularIFS.xi_pos (f := f) d.1).le _)
  obtain ⟨_, _, c₂, _, hreg⟩ := IsXiRegularIFS.regularity (f := f) (ξ := ξ) ε hε_pos
  let η : ℝ := min (1 / 2) ((S_sum + 1) ^ (-(1 / (t : ℝ))))
  have hη_pos : 0 < η := lt_min (by norm_num) (Real.rpow_pos_of_pos (by linarith) _)
  have hη_pow : η ^ (t : ℝ) ≤ (S_sum + 1)⁻¹ := by
    refine (Real.rpow_le_rpow hη_pos.le (min_le_right _ _) ht_pos.le).trans_eq ?_
    rw [← Real.rpow_mul (by linarith), neg_mul, one_div_mul_cancel ht_pos.ne', Real.rpow_neg_one]
  obtain ⟨M₁, hM₁⟩ :=
    (tendsto_atTop_atTop.mp (IsXiRegularIFS.tendsto_xi_atTop (f := f) (ξ := ξ))) (1 : ℝ)
  obtain ⟨M₂, hM₂⟩ := (tendsto_atTop_atTop.mp ((tendsto_rpow_atTop hε_pos).comp
    (IsXiRegularIFS.tendsto_xi_atTop (f := f) (ξ := ξ)))) (c₂ / η)
  let M : ℕ+ := max M₁ M₂
  let S : Set ℕ+ := {n : ℕ+ | n ∈ D ∧ M ≤ n}
  have hSD : S ⊆ D := fun _ h ↦ h.1
  refine (dimH_divergentDigitSet_le_tail D M).trans
    (dimH_tailSet_le_of_bounds S (fun n ↦ η * (1 / (ξ n) ^ (1 - 2 * ε))) t ?_ ?_ ?_)
  · intro n _
    exact mul_nonneg hη_pos.le
      (div_nonneg zero_le_one (Real.rpow_nonneg (IsXiRegularIFS.xi_pos (f := f) n).le _))
  · rintro n ⟨-, hn⟩ x hx
    have hxi1 : 1 ≤ ξ n := hM₁ n ((le_max_left M₁ M₂).trans hn)
    have hxi_pos : 0 < ξ n := lt_of_lt_of_le zero_lt_one hxi1
    have hc₂_le : c₂ / (ξ n) ^ ε ≤ η := by
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hxi_pos ε), mul_comm]
      exact (div_le_iff₀ hη_pos).mp (hM₂ n ((le_max_right M₁ M₂).trans hn))
    have hrpow_split : (ξ n) ^ (1 - ε) = (ξ n) ^ ε * (ξ n) ^ (1 - 2 * ε) := by
      rw [← Real.rpow_add hxi_pos]; ring_nf
    have h1 : |derivWithin (f n) (Set.Icc 0 1) x| ≤ η * (1 / (ξ n) ^ (1 - 2 * ε)) := by
      calc
        |derivWithin (f n) (Set.Icc 0 1) x| ≤ c₂ / (ξ n) ^ (1 - ε) := (hreg n x hx).2
        _ = (c₂ / (ξ n) ^ ε) * (1 / (ξ n) ^ (1 - 2 * ε)) := by rw [hrpow_split]; ring
        _ ≤ η * (1 / (ξ n) ^ (1 - 2 * ε)) :=
          mul_le_mul_of_nonneg_right hc₂_le
            (div_nonneg zero_le_one (Real.rpow_nonneg hxi_pos.le _))
    refine ⟨h1, ?_⟩
    have hdiv_le : 1 / (ξ n) ^ (1 - 2 * ε) ≤ 1 :=
      div_le_one_of_le₀ (Real.one_le_rpow hxi1 h12ε_pos.le) (Real.rpow_nonneg hxi_pos.le _)
    have hη_half : η ≤ 1 / 2 := min_le_left _ _
    exact h1.trans ((mul_le_mul_of_nonneg_left hdiv_le hη_pos.le).trans (by linarith))
  · exact ennreal_tsum_subset_le_one hSD (IsXiRegularIFS.xi_pos (f := f)) hη_pos hsum_D hη_pow

end UpperBound

end Dynamics
