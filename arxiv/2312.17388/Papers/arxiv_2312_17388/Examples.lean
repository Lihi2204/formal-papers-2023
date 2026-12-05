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

public import Papers.arxiv_2312_17388.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Examples of `ξ`-Regular Infinite Iterated Function Systems

Canonical families of `ξ`-regular infinite iterated function systems (iIFSs) on `[0, 1]` satisfying
the Bounded Distortion Property (BDP), together with general Koebe–Rényi second-derivative and
affine criteria for BDP, dynamical branch-inversion laws, and a compiling counterexample + repair
for the Generalised Lüroth Series sign typo in the source paper:

1. **Koebe–Rényi second-derivative and affine BDP criteria**:
   `Dynamics.isBoundedDistortionIFS_of_second_deriv_bound` derives `IsBoundedDistortionIFS f` for
   any `[IsInfiniteIFS f]` whose branches admit nonvanishing uniformly bounded first derivatives
   `|f' n x| ≤ M` and logarithmic second-derivative control `|f'' n x| ≤ C * |f' n x|` on `[0, 1]`;
   `Dynamics.isBoundedDistortionIFS_of_affine` establishes `IsBoundedDistortionIFS f` (with
   distortion constant `κ = 1`) for affine branch families.
2. **Regular continued fractions (`2`-decaying)**: `Dynamics.rcfIFS` (`f_n(x) = 1 / (x + n)`),
   explicit contraction with `m = 2` and `ρ = 1 / 2`, instances `IsInfiniteIFS`, `IsDecayIFS _ 2`,
   and `IsBoundedDistortionIFS`, and Gauss-map inversion `Dynamics.gaussMap_rcfIFS`.
3. **Lüroth expansions (`2`-decaying)**: `Dynamics.lurothIFS`
   (`f_n(x) = x / (n (n + 1)) + 1 / (n + 1)`), digit `Dynamics.lurothDigit`, map
   `Dynamics.lurothMap`, explicit contraction (`m = 1, ρ = 1 / 2`), BDP (`κ = 1`), instances
   `IsInfiniteIFS`, `IsDecayIFS _ 2`, and `IsBoundedDistortionIFS`, and exact branch inversion
   `Dynamics.lurothMap_lurothIFS` across `(0, 1]`.
4. **Quadratic Gauss map (`3`-decaying)**: `Dynamics.quadGaussIFS` (`f_n(x) = 1 / (x + n)²`) and
   `Dynamics.quadGaussMap`, sharp contraction (`m = 2, ρ = 1 / 2`), instances `IsInfiniteIFS`,
   `IsDecayIFS _ 3`, and `IsBoundedDistortionIFS`, and branch inversion
   `Dynamics.quadGaussMap_quadGaussIFS` on `[0, 1)`.
5. **Generalised Lüroth Series (GLS), erratum disproof, repair, and non-`d`-decaying witness**:
   interval partition class `Dynamics.IsGLSPartition`, verbatim formula `Dynamics.glsVerbatimIFS`
   with compiling disproof `Dynamics.not_isInfiniteIFS_glsVerbatimIFS`, repaired maps
   `Dynamics.glsMapT`, `Dynamics.glsMapS`, `Dynamics.glsEpsMap`, `Dynamics.glsMap`, and
   `Dynamics.glsIFS` with `IsInfiniteIFS` (`m = 1, ρ = r 1 - l 1`), `IsBoundedDistortionIFS`
   (`κ = 1`), `IsXiRegularIFS _ (fun n ↦ 1 / (r n - l n))`, branch inversion
   `Dynamics.glsMap_glsIFS`, and the dyadic partition `Dynamics.dyadicGLSL` / `Dynamics.dyadicGLSR`
   witnessing `Dynamics.not_isDecayIFS_dyadicGLS` for all `ε : ℕ+ → ℕ` and `d : ℝ`.

## Main declarations

- **BDP criteria**: `Dynamics.isBoundedDistortionIFS_of_second_deriv_bound`,
  `Dynamics.isBoundedDistortionIFS_of_affine`.
- **Regular continued fractions**: `Dynamics.rcfIFS`, `Dynamics.rcfIFS_contraction_two_one_half`,
  `Dynamics.instIsInfiniteIFSRcfIFS`, `Dynamics.instIsDecayIFSRcfIFSTwo`,
  `Dynamics.instIsBoundedDistortionIFSRcfIFS`, `Dynamics.rcfIFS_eq_gaussBranch`,
  `Dynamics.gaussMap_rcfIFS`.
- **Lüroth expansions**: `Dynamics.lurothIFS`, `Dynamics.lurothDigit`, `Dynamics.lurothMap`,
  `Dynamics.lurothIFS_contraction_one_half`, `Dynamics.lurothIFS_bdp_one`,
  `Dynamics.instIsInfiniteIFSLurothIFS`, `Dynamics.instIsDecayIFSLurothIFSTwo`,
  `Dynamics.instIsBoundedDistortionIFSLurothIFS`, `Dynamics.lurothMap_lurothIFS`.
- **Quadratic Gauss map**: `Dynamics.quadGaussIFS`, `Dynamics.quadGaussMap`,
  `Dynamics.quadGaussIFS_contraction_two_one_half`, `Dynamics.instIsInfiniteIFSQuadGaussIFS`,
  `Dynamics.instIsDecayIFSQuadGaussIFSThree`, `Dynamics.instIsBoundedDistortionIFSQuadGaussIFS`,
  `Dynamics.quadGaussMap_quadGaussIFS`.
- **Generalised Lüroth Series & dyadic witness**: `Dynamics.IsGLSPartition`,
  `Dynamics.glsVerbatimIFS`, `Dynamics.not_isInfiniteIFS_glsVerbatimIFS`, `Dynamics.glsMapT`,
  `Dynamics.glsMapS`, `Dynamics.glsEpsMap`, `Dynamics.glsMap`, `Dynamics.glsIFS`,
  `Dynamics.glsIFS_contraction`, `Dynamics.isInfiniteIFS_glsIFS`,
  `Dynamics.instIsInfiniteIFSGlsIFS`, `Dynamics.glsIFS_bdp_one`,
  `Dynamics.isBoundedDistortionIFS_glsIFS`, `Dynamics.instIsBoundedDistortionIFSGlsIFS`,
  `Dynamics.isXiRegularIFS_glsIFS`, `Dynamics.instIsXiRegularIFSGlsIFS`, `Dynamics.glsMap_glsIFS`,
  `Dynamics.dyadicGLSL`, `Dynamics.dyadicGLSR`, `Dynamics.instIsGLSPartitionDyadic`,
  `Dynamics.not_isDecayIFS_dyadicGLS`.

## Source correspondence

In `main.tex` (`\label{sec:examples}`, Section 1.3, lines 788–977):
- Lines 806 & 893 (`[NakajimaTakahasi2023, Lemma 2.4]` and affine `κ = 1` on lines 864 & 955):
  `Dynamics.isBoundedDistortionIFS_of_second_deriv_bound`,
  `Dynamics.isBoundedDistortionIFS_of_affine`.
- Lines 798–806 (Regular continued fractions): `Dynamics.rcfIFS`,
  `Dynamics.rcfIFS_contraction_two_one_half`, `Dynamics.instIsInfiniteIFSRcfIFS`,
  `Dynamics.instIsDecayIFSRcfIFSTwo`, `Dynamics.instIsBoundedDistortionIFSRcfIFS`,
  `Dynamics.rcfIFS_eq_gaussBranch`, `Dynamics.gaussMap_rcfIFS`.
- Lines 807–816, 864 (`\label{lurothmap}`, Lüroth expansions): `Dynamics.lurothIFS`,
  `Dynamics.lurothDigit`, `Dynamics.lurothMap`, `Dynamics.lurothIFS_contraction_one_half`,
  `Dynamics.lurothIFS_bdp_one`, `Dynamics.instIsInfiniteIFSLurothIFS`,
  `Dynamics.instIsDecayIFSLurothIFSTwo`, `Dynamics.instIsBoundedDistortionIFSLurothIFS`,
  `Dynamics.lurothMap_lurothIFS`.
- Lines 880–895 (Quadratic Gauss map): `Dynamics.quadGaussIFS`, `Dynamics.quadGaussMap`,
  `Dynamics.quadGaussIFS_contraction_two_one_half`, `Dynamics.instIsInfiniteIFSQuadGaussIFS`,
  `Dynamics.instIsDecayIFSQuadGaussIFSThree`, `Dynamics.instIsBoundedDistortionIFSQuadGaussIFS`,
  `Dynamics.quadGaussMap_quadGaussIFS`.
- Lines 912–958 (Generalised Lüroth series & dyadic non-`d`-decaying example):
  `Dynamics.IsGLSPartition`, `Dynamics.glsVerbatimIFS`,
  `Dynamics.not_isInfiniteIFS_glsVerbatimIFS`, `Dynamics.glsMapT`, `Dynamics.glsMapS`,
  `Dynamics.glsEpsMap`, `Dynamics.glsMap`, `Dynamics.glsIFS`, `Dynamics.glsIFS_contraction`,
  `Dynamics.isInfiniteIFS_glsIFS`, `Dynamics.glsIFS_bdp_one`,
  `Dynamics.isBoundedDistortionIFS_glsIFS`, `Dynamics.isXiRegularIFS_glsIFS`,
  `Dynamics.glsMap_glsIFS`, `Dynamics.dyadicGLSL`, `Dynamics.dyadicGLSR`,
  `Dynamics.instIsGLSPartitionDyadic`, `Dynamics.not_isDecayIFS_dyadicGLS`.

## Formalization Notes

1. **Substantive sign error in Generalised Lüroth Series branch (`main.tex` line 952)**:
   Line 952 defines the orientation-preserving GLS branch (`ε_n = 0`) as
   `f_n(x) = (r_n - l_n) x - l_n`. For every GLS partition `{(l_n, r_n] : n ∈ ℕ+}` of `[0, 1]`,
   at most one index `n` can have `l_n = 0` (since `(0, r_i]` and `(0, r_j]` overlap when
   `r_i, r_j > 0`), so some `n` has `l_n > 0`; at `ε = 0` and `x = 0 ∈ [0, 1]`,
   `f_n(0) = -l_n < 0 ∉ [0, 1]`, refuting `IsInfiniteIFS`
   (`Dynamics.not_isInfiniteIFS_glsVerbatimIFS`). Inverting `T(y) = (y - l_n) / (r_n - l_n)`
   requires `+ l_n`, formalized in `Dynamics.glsIFS`.
2. **Typographical argument in `T_ε` (`main.tex` line 944)**:
   Line 944 writes `T_ε(x) = ε(x) S(x) + (1 - ε(x)) T(ε)` with `T(ε)` in place of `T(x)`;
   `Dynamics.glsMap` evaluates `T` at `x`.
-/

public section

namespace Dynamics

/-! ### Section 1: Koebe–Rényi Second-Derivative Criterion and Affine Criterion for BDP -/

section BDPCriteria

private lemma one_le_cast_pnat (n : ℕ+) : (1 : ℝ) ≤ (n : ℝ) := by
  exact_mod_cast (one_le : (1 : ℕ+) ≤ n)

private lemma cast_pnat_pos (n : ℕ+) : (0 : ℝ) < (n : ℝ) := by
  exact_mod_cast n.pos

private lemma hasDerivWithinAt_affine (a b : ℝ) (s : Set ℝ) (x : ℝ) :
    HasDerivWithinAt (fun y ↦ a * y + b) a s x :=
  ((((hasDerivWithinAt_id x s).const_mul a).add_const b).congr
    (fun _ _ ↦ rfl) rfl).congr_deriv (mul_one a)

private lemma hasDerivWithinAt_const_div_add_pow (c d : ℝ) (m : ℕ) {x : ℝ} (hne : x + d ≠ 0) :
    HasDerivWithinAt (fun y ↦ c / (y + d) ^ (m + 1))
      (-c * ((m + 1 : ℕ) : ℝ) / (x + d) ^ (m + 2)) (Set.Icc 0 1) x := by
  have hlin : HasDerivWithinAt (fun y ↦ y + d) 1 (Set.Icc 0 1) x :=
    (hasDerivWithinAt_id x (Set.Icc 0 1)).add_const d
  have hraw := ((hlin.pow (m + 1)).inv (pow_ne_zero (m + 1) hne)).const_mul c
  refine (hraw.congr (fun y _ ↦ ?_) ?_).congr_deriv ?_
  · simp [div_eq_mul_inv]
  · simp [div_eq_mul_inv]
  · have hpow : ((x + d) ^ (m + 1)) ^ 2 = (x + d) ^ (m + 2) * (x + d) ^ m := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    simp only [Pi.pow_apply, Nat.add_sub_cancel]
    rw [hpow, mul_one, neg_div,
      mul_div_mul_right ((m + 1 : ℕ) : ℝ) ((x + d) ^ (m + 2)) (pow_ne_zero m hne)]
    ring

private def wordDeriv (f f' : ℕ+ → ℝ → ℝ) : List ℕ+ → ℝ → ℝ
  | [], _ => 1
  | a :: u, x => f' a (ifsWord f u x) * wordDeriv f f' u x

private lemma hasDerivWithinAt_ifsWord_wordDeriv {f f' : ℕ+ → ℝ → ℝ}
    (hmaps : ∀ n : ℕ+, Set.MapsTo (f n) (Set.Icc 0 1) (Set.Icc 0 1))
    (hf' : ∀ (n : ℕ+), ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (f n) (f' n x) (Set.Icc 0 1) x) :
    ∀ (w : List ℕ+), ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (ifsWord f w) (wordDeriv f f' w x) (Set.Icc 0 1) x
  | [], x, _ => by
    rw [ifsWord_nil]
    exact hasDerivWithinAt_id x (Set.Icc 0 1)
  | a :: u, x, hx => by
    rw [ifsWord_cons_comp]
    have hu_maps : Set.MapsTo (ifsWord f u) (Set.Icc 0 1) (Set.Icc 0 1) :=
      ifsWord_mapsTo fun b _ ↦ hmaps b
    exact HasDerivWithinAt.comp x (hf' a (ifsWord f u x) (hu_maps hx))
      (hasDerivWithinAt_ifsWord_wordDeriv hmaps hf' u x hx) hu_maps

private lemma wordDeriv_ne_zero {f f' : ℕ+ → ℝ → ℝ}
    (hmaps : ∀ n : ℕ+, Set.MapsTo (f n) (Set.Icc 0 1) (Set.Icc 0 1))
    (hne : ∀ (n : ℕ+), ∀ x ∈ Set.Icc (0 : ℝ) 1, f' n x ≠ 0) :
    ∀ (w : List ℕ+), ∀ x ∈ Set.Icc (0 : ℝ) 1, wordDeriv f f' w x ≠ 0
  | [], _, _ => one_ne_zero
  | a :: u, x, hx => by
    have hu_maps : Set.MapsTo (ifsWord f u) (Set.Icc 0 1) (Set.Icc 0 1) :=
      ifsWord_mapsTo fun b _ ↦ hmaps b
    exact mul_ne_zero (hne a (ifsWord f u x) (hu_maps hx)) (wordDeriv_ne_zero hmaps hne u x hx)

private lemma abs_ifsWord_sub_le_pow_max {f f' : ℕ+ → ℝ → ℝ} {M : ℝ}
    (hmaps : ∀ n : ℕ+, Set.MapsTo (f n) (Set.Icc 0 1) (Set.Icc 0 1))
    (hf' : ∀ (n : ℕ+), ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (f n) (f' n x) (Set.Icc 0 1) x)
    (hM : ∀ (n : ℕ+), ∀ x ∈ Set.Icc (0 : ℝ) 1, |f' n x| ≤ M) :
    ∀ (w : List ℕ+), ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |ifsWord f w x - ifsWord f w y| ≤ (max 1 M) ^ w.length * |x - y|
  | [], x, _, y, _ => by
    simp
  | a :: u, x, hx, y, hy => by
    have hu_maps : Set.MapsTo (ifsWord f u) (Set.Icc 0 1) (Set.Icc 0 1) :=
      ifsWord_mapsTo fun b _ ↦ hmaps b
    have hstep : |f a (ifsWord f u x) - f a (ifsWord f u y)| ≤
        (max 1 M) * |ifsWord f u x - ifsWord f u y| := by
      have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun z hz ↦ hf' a z hz)
        (fun z hz ↦ (Real.norm_eq_abs _).trans_le ((hM a z hz).trans (le_max_right 1 M)))
        (hu_maps hy) (hu_maps hx)
      simpa only [Real.norm_eq_abs] using hmvt
    have ih := abs_ifsWord_sub_le_pow_max hmaps hf' hM u x hx y hy
    rw [ifsWord_cons, ifsWord_cons, List.length_cons, pow_succ', mul_assoc]
    exact hstep.trans (mul_le_mul_of_nonneg_left ih (by positivity))

private lemma abs_ifsWord_sub_le_contraction {f f' : ℕ+ → ℝ → ℝ} {M ρ : ℝ} {m : ℕ+}
    (hρ0 : 0 < ρ)
    (hmaps : ∀ n : ℕ+, Set.MapsTo (f n) (Set.Icc 0 1) (Set.Icc 0 1))
    (hf' : ∀ (n : ℕ+), ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (f n) (f' n x) (Set.Icc 0 1) x)
    (hM : ∀ (n : ℕ+), ∀ x ∈ Set.Icc (0 : ℝ) 1, |f' n x| ≤ M)
    (hcontr : ∀ (w : Fin m → ℕ+), ∀ x ∈ Set.Icc (0 : ℝ) 1,
      0 < |derivWithin (ifsWord f (List.ofFn w)) (Set.Icc 0 1) x| ∧
        |derivWithin (ifsWord f (List.ofFn w)) (Set.Icc 0 1) x| ≤ ρ) :
    ∀ (u : List ℕ+), ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |ifsWord f u x - ifsWord f u y| ≤
        (max 1 M) ^ ((m : ℕ) - 1) * ρ ^ (u.length / (m : ℕ)) * |x - y| := by
  intro u
  induction hlen : u.length using Nat.strong_induction_on generalizing u with
  | ind k ih =>
    intro x hx y hy
    by_cases hlt : k < (m : ℕ)
    · have hdiv : k / (m : ℕ) = 0 := Nat.div_eq_of_lt hlt
      rw [hdiv, pow_zero, mul_one]
      have hshort := abs_ifsWord_sub_le_pow_max hmaps hf' hM u x hx y hy
      rw [hlen] at hshort
      have hpow : (max 1 M) ^ k ≤ (max 1 M) ^ ((m : ℕ) - 1) :=
        pow_le_pow_right₀ (le_max_left 1 M) (by omega)
      exact hshort.trans (mul_le_mul_of_nonneg_right hpow (abs_nonneg _))
    · have hle : (m : ℕ) ≤ u.length := by omega
      let v : List ℕ+ := u.take (m : ℕ)
      let u' : List ℕ+ := u.drop (m : ℕ)
      have hv_len : v.length = (m : ℕ) := List.length_take_of_le hle
      have hu'_len : u'.length = k - (m : ℕ) := by simp [u', hlen]
      let w : Fin m → ℕ+ := fun i ↦ v[i.1]'(by rw [hv_len]; exact i.2)
      have hofFn : List.ofFn w = v := by
        apply List.ext_getElem
        · simp [hv_len]
        · intro i _ _; simp [w]
      have hv_diff : DifferentiableOn ℝ (ifsWord f v) (Set.Icc 0 1) := fun z hz ↦
        (hasDerivWithinAt_ifsWord_wordDeriv hmaps hf' v z hz).differentiableWithinAt
      have hv_lip : ∀ x' ∈ Set.Icc (0 : ℝ) 1, ∀ y' ∈ Set.Icc (0 : ℝ) 1,
          |ifsWord f v x' - ifsWord f v y'| ≤ ρ * |x' - y'| := fun x' hx' y' hy' ↦ by
        have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_derivWithin_le hv_diff
          (fun z hz ↦ by
            rw [Real.norm_eq_abs, ← hofFn]
            exact (hcontr w z hz).2)
          hy' hx'
        simpa only [Real.norm_eq_abs] using hmvt
      have hu'_maps : Set.MapsTo (ifsWord f u') (Set.Icc 0 1) (Set.Icc 0 1) :=
        ifsWord_mapsTo fun b _ ↦ hmaps b
      have hu_split : u = v ++ u' := (List.take_append_drop (m : ℕ) u).symm
      have hrec := ih (k - (m : ℕ)) (Nat.sub_lt (lt_of_lt_of_le m.pos (by omega)) m.pos)
        u' hu'_len x hx y hy
      have hdiv : k / (m : ℕ) = (k - (m : ℕ)) / (m : ℕ) + 1 := by
        have hadd : k = (k - (m : ℕ)) + (m : ℕ) := (Nat.sub_add_cancel (by omega)).symm
        conv_lhs => rw [hadd]
        exact Nat.add_div_right (k - (m : ℕ)) m.pos
      rw [hu_split, ifsWord_append, ifsWord_append, hdiv, pow_succ]
      calc
        (|ifsWord f v (ifsWord f u' x) - ifsWord f v (ifsWord f u' y)|)
          ≤ ρ * |ifsWord f u' x - ifsWord f u' y| := hv_lip _ (hu'_maps hx) _ (hu'_maps hy)
        _ ≤ ρ * ((max 1 M) ^ ((m : ℕ) - 1) * ρ ^ ((k - (m : ℕ)) / (m : ℕ)) * |x - y|) :=
          mul_le_mul_of_nonneg_left hrec hρ0.le
        _ = (max 1 M) ^ ((m : ℕ) - 1) *
            (ρ ^ ((k - (m : ℕ)) / (m : ℕ)) * ρ) * |x - y| := by ring

private lemma abs_log_branch_deriv_sub_le {f' f'' : ℕ+ → ℝ → ℝ} {C : ℝ}
    (hf'' : ∀ (n : ℕ+), ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (f' n) (f'' n x) (Set.Icc 0 1) x)
    (hne : ∀ (n : ℕ+), ∀ x ∈ Set.Icc (0 : ℝ) 1, f' n x ≠ 0)
    (hC : ∀ (n : ℕ+), ∀ x ∈ Set.Icc (0 : ℝ) 1, |f'' n x| ≤ C * |f' n x|)
    (n : ℕ+) {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |Real.log |f' n x| - Real.log (|f' n y|)| ≤ C * |x - y| := by
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz ↦ (hf'' n z hz).log (hne n z hz))
    (fun z hz ↦ by
      rw [Real.norm_eq_abs, abs_div]
      exact (div_le_iff₀ (abs_pos.mpr (hne n z hz))).mpr (hC n z hz))
    hy hx
  simpa only [Real.norm_eq_abs, Real.log_abs] using hmvt

private lemma sum_range_pow_div_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (m : ℕ+) (N : ℕ) :
    (∑ j ∈ Finset.range N, ρ ^ (j / (m : ℕ))) ≤ (m : ℝ) / (1 - ρ) := by
  have hblock : ∀ K : ℕ,
      (∑ j ∈ Finset.range (K * (m : ℕ)), ρ ^ (j / (m : ℕ))) =
        (m : ℝ) * ∑ q ∈ Finset.range K, ρ ^ q := by
    intro K
    induction K with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
      congr 1
      have hconst : ∀ r ∈ Finset.range (m : ℕ), ρ ^ ((k * (m : ℕ) + r) / (m : ℕ)) = ρ ^ k := by
        intro r hr
        have hlt : r < (m : ℕ) := Finset.mem_range.mp hr
        have hdiv : (k * (m : ℕ) + r) / (m : ℕ) = k := by
          rw [add_comm, mul_comm, Nat.add_mul_div_left r k m.pos, Nat.div_eq_of_lt hlt, zero_add]
        rw [hdiv]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hsub : (∑ j ∈ Finset.range N, ρ ^ (j / (m : ℕ))) ≤
      ∑ j ∈ Finset.range (N * (m : ℕ)), ρ ^ (j / (m : ℕ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.le_mul_of_pos_right N m.pos)) fun _ _ _ ↦ pow_nonneg hρ0 _
  have hgeom : (∑ q ∈ Finset.range N, ρ ^ q) ≤ 1 / (1 - ρ) := by
    have h1 : 0 < 1 - ρ := sub_pos.mpr hρ1
    rw [le_div_iff₀ h1]
    have hid := geom_sum_mul_neg ρ N
    have hpow : 0 ≤ ρ ^ N := pow_nonneg hρ0 N
    linarith
  calc
    (∑ j ∈ Finset.range N, ρ ^ (j / (m : ℕ)))
      ≤ (m : ℝ) * ∑ q ∈ Finset.range N, ρ ^ q := hsub.trans_eq (hblock N)
    _ ≤ (m : ℝ) * (1 / (1 - ρ)) := mul_le_mul_of_nonneg_left hgeom (Nat.cast_nonneg _)
    _ = (m : ℝ) / (1 - ρ) := mul_one_div _ _

/-- **Koebe–Rényi second-derivative criterion for BDP**: if an infinite IFS `f` on `[0, 1]` admits
first and second branch derivatives `f' n` and `f'' n` within `[0, 1]` such that `f' n` is
everywhere nonzero, uniformly bounded (`|f' n x| ≤ M`), and satisfies `|f'' n x| ≤ C * |f' n x|`
across `[0, 1]`, then `f` satisfies `IsBoundedDistortionIFS f`. -/
theorem isBoundedDistortionIFS_of_second_deriv_bound {f : ℕ+ → ℝ → ℝ} [IsInfiniteIFS f]
    {f' f'' : ℕ+ → ℝ → ℝ} {M C : ℝ}
    (hf' : ∀ (n : ℕ+), ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (f n) (f' n x) (Set.Icc 0 1) x)
    (hf'' : ∀ (n : ℕ+), ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (f' n) (f'' n x) (Set.Icc 0 1) x)
    (hne : ∀ (n : ℕ+), ∀ x ∈ Set.Icc (0 : ℝ) 1, f' n x ≠ 0)
    (hM : ∀ (n : ℕ+), ∀ x ∈ Set.Icc (0 : ℝ) 1, |f' n x| ≤ M)
    (hC : ∀ (n : ℕ+), ∀ x ∈ Set.Icc (0 : ℝ) 1, |f'' n x| ≤ C * |f' n x|) :
    IsBoundedDistortionIFS f := by
  obtain ⟨hmaps, -, ⟨m, ρ, hρ0, hρ1, hcontr⟩, -⟩ := isInfiniteIFS_iff.mp ‹IsInfiniteIFS f›
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left
    ((abs_nonneg _).trans (hC 1 0 h0_mem)) (abs_pos.mpr (hne 1 0 h0_mem))
  let B : ℝ := (max 1 M) ^ ((m : ℕ) - 1)
  have hB0 : 0 ≤ B := pow_nonneg (zero_le_one.trans (le_max_left 1 M)) _
  have hlog_sum : ∀ (w : List ℕ+), ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |Real.log |wordDeriv f f' w x| - Real.log (|wordDeriv f f' w y|)| ≤
        C * B * (∑ j ∈ Finset.range w.length, ρ ^ (j / (m : ℕ))) * |x - y| := by
    intro w
    induction w with
    | nil =>
      intro x _ y _
      simp [wordDeriv]
    | cons a u ih =>
      intro x hx y hy
      have hu_maps : Set.MapsTo (ifsWord f u) (Set.Icc 0 1) (Set.Icc 0 1) :=
        ifsWord_mapsTo fun b _ ↦ hmaps b
      have hfa_x : f' a (ifsWord f u x) ≠ 0 := hne a _ (hu_maps hx)
      have hfa_y : f' a (ifsWord f u y) ≠ 0 := hne a _ (hu_maps hy)
      have hdu_x : wordDeriv f f' u x ≠ 0 := wordDeriv_ne_zero hmaps hne u x hx
      have hdu_y : wordDeriv f f' u y ≠ 0 := wordDeriv_ne_zero hmaps hne u y hy
      have hsplit : Real.log |wordDeriv f f' (a :: u) x| - Real.log |wordDeriv f f' (a :: u) y| =
          (Real.log |f' a (ifsWord f u x)| - Real.log |f' a (ifsWord f u y)|) +
            (Real.log |wordDeriv f f' u x| - Real.log |wordDeriv f f' u y|) := by
        simp only [wordDeriv, abs_mul]
        rw [Real.log_mul (abs_ne_zero.mpr hfa_x) (abs_ne_zero.mpr hdu_x),
          Real.log_mul (abs_ne_zero.mpr hfa_y) (abs_ne_zero.mpr hdu_y)]
        ring
      have hhead : |Real.log |f' a (ifsWord f u x)| - Real.log (|f' a (ifsWord f u y)|)| ≤
          C * (B * ρ ^ (u.length / (m : ℕ)) * |x - y|) :=
        (abs_log_branch_deriv_sub_le hf'' hne hC a (hu_maps hx) (hu_maps hy)).trans
          (mul_le_mul_of_nonneg_left
            (abs_ifsWord_sub_le_contraction hρ0 hmaps hf' hM hcontr u x hx y hy) hC0)
      rw [hsplit, List.length_cons, Finset.sum_range_succ]
      calc
        (|(Real.log |f' a (ifsWord f u x)| - Real.log |f' a (ifsWord f u y)|) +
            (Real.log |wordDeriv f f' u x| - Real.log |wordDeriv f f' u y|)|)
          ≤ |Real.log |f' a (ifsWord f u x)| - Real.log (|f' a (ifsWord f u y)|)| +
              |Real.log |wordDeriv f f' u x| - Real.log (|wordDeriv f f' u y|)| := abs_add_le _ _
        _ ≤ C * (B * ρ ^ (u.length / (m : ℕ)) * |x - y|) +
              C * B * (∑ j ∈ Finset.range u.length, ρ ^ (j / (m : ℕ))) * |x - y| :=
          add_le_add hhead (ih x hx y hy)
        _ = C * B *
            ((∑ j ∈ Finset.range u.length, ρ ^ (j / (m : ℕ))) + ρ ^ (u.length / (m : ℕ))) *
            |x - y| := by ring
  let K : ℝ := C * B * ((m : ℝ) / (1 - ρ))
  have hK0 : 0 ≤ K := mul_nonneg (mul_nonneg hC0 hB0)
    (div_nonneg (Nat.cast_nonneg _) (sub_pos.mpr hρ1).le)
  refine isBoundedDistortionIFS_iff.mpr ⟨Real.exp K, Real.one_le_exp hK0, fun w _ x hx y hy ↦ ?_⟩
  have hdx : derivWithin (ifsWord f w) (Set.Icc 0 1) x = wordDeriv f f' w x :=
    (hasDerivWithinAt_ifsWord_wordDeriv hmaps hf' w x hx).derivWithin
      (uniqueDiffOn_Icc_zero_one x hx)
  have hdy : derivWithin (ifsWord f w) (Set.Icc 0 1) y = wordDeriv f f' w y :=
    (hasDerivWithinAt_ifsWord_wordDeriv hmaps hf' w y hy).derivWithin
      (uniqueDiffOn_Icc_zero_one y hy)
  rw [hdx, hdy]
  have hxy_le : |x - y| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
  have hsum_le := sum_range_pow_div_le hρ0.le hρ1 m w.length
  have hdiff : Real.log |wordDeriv f f' w x| - Real.log |wordDeriv f f' w y| ≤ K := by
    have habs := (hlog_sum w x hx y hy).trans <|
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hC0 hB0)) (abs_nonneg _)).trans <|
      (mul_le_mul_of_nonneg_left hxy_le hK0).trans_eq (mul_one K)
    exact (le_abs_self _).trans habs
  have hpos_x : 0 < |wordDeriv f f' w x| := abs_pos.mpr (wordDeriv_ne_zero hmaps hne w x hx)
  have hpos_y : 0 < |wordDeriv f f' w y| := abs_pos.mpr (wordDeriv_ne_zero hmaps hne w y hy)
  have hexp := Real.exp_le_exp.mpr (show Real.log |wordDeriv f f' w x| ≤
      K + Real.log |wordDeriv f f' w y| by linarith)
  rwa [Real.exp_log hpos_x, Real.exp_add, Real.exp_log hpos_y] at hexp

private lemma exists_hasDerivWithinAt_ifsWord_of_affine {f : ℕ+ → ℝ → ℝ}
    (hmaps : ∀ n : ℕ+, Set.MapsTo (f n) (Set.Icc 0 1) (Set.Icc 0 1))
    (haff : ∀ n : ℕ+, ∃ a b : ℝ, a ≠ 0 ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, f n x = a * x + b) :
    ∀ w : List ℕ+, ∃ c : ℝ, c ≠ 0 ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (ifsWord f w) c (Set.Icc 0 1) x
  | [] =>
    ⟨1, one_ne_zero, fun x _ ↦ by
      rw [ifsWord_nil]
      exact hasDerivWithinAt_id x (Set.Icc 0 1)⟩
  | n :: u => by
    obtain ⟨c, hc, hdu⟩ := exists_hasDerivWithinAt_ifsWord_of_affine hmaps haff u
    obtain ⟨a, b, ha, hfn⟩ := haff n
    have hu_maps : Set.MapsTo (ifsWord f u) (Set.Icc 0 1) (Set.Icc 0 1) :=
      ifsWord_mapsTo fun k _ ↦ hmaps k
    refine ⟨a * c, mul_ne_zero ha hc, fun x hx ↦ ?_⟩
    have hlin := hasDerivWithinAt_affine a b (Set.Icc 0 1) (ifsWord f u x)
    have hcomp := HasDerivWithinAt.comp x hlin (hdu x hx) hu_maps
    refine hcomp.congr (fun z hz ↦ ?_) ?_
    · rw [ifsWord_cons, Function.comp_apply, hfn _ (hu_maps hz)]
    · rw [ifsWord_cons, Function.comp_apply, hfn _ (hu_maps hx)]

/-- **Affine criterion for BDP**: if every branch of an infinite IFS `f` on `[0, 1]` agrees on
`[0, 1]` with an affine map `x ↦ a * x + b` with `a ≠ 0`, then `f` has constant nonzero word
derivatives on `[0, 1]` and satisfies `IsBoundedDistortionIFS f` with distortion constant `κ = 1`.
-/
theorem isBoundedDistortionIFS_of_affine {f : ℕ+ → ℝ → ℝ} [IsInfiniteIFS f]
    (haff : ∀ n : ℕ+, ∃ a b : ℝ, a ≠ 0 ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, f n x = a * x + b) :
    IsBoundedDistortionIFS f := by
  have hmaps := (isInfiniteIFS_iff.mp ‹IsInfiniteIFS f›).1
  refine isBoundedDistortionIFS_iff.mpr ⟨1, le_rfl, fun w _ x hx y hy ↦ ?_⟩
  obtain ⟨c, -, hdc⟩ := exists_hasDerivWithinAt_ifsWord_of_affine hmaps haff w
  rw [(hdc x hx).derivWithin (uniqueDiffOn_Icc_zero_one x hx),
    (hdc y hy).derivWithin (uniqueDiffOn_Icc_zero_one y hy), one_mul]

private lemma isXiRegularIFS_of_pinch {f : ℕ+ → ℝ → ℝ} [IsInfiniteIFS f] {ξ : ℕ+ → ℝ}
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hξ : ∀ n : ℕ+, 1 ≤ ξ n)
    (hpinch : ∀ (n : ℕ+), ∀ x ∈ Set.Icc (0 : ℝ) 1,
      c₁ / ξ n ≤ |derivWithin (f n) (Set.Icc 0 1) x| ∧
        |derivWithin (f n) (Set.Icc 0 1) x| ≤ c₂ / ξ n) :
    IsXiRegularIFS f ξ := by
  refine isXiRegularIFS_iff.mpr ⟨‹IsInfiniteIFS f›, fun n ↦ zero_lt_one.trans_le (hξ n),
    fun ε hε ↦ ⟨c₁, hc₁, c₂, hc₂, fun n x hx ↦ ?_⟩⟩
  have hξ_pos : 0 < ξ n := zero_lt_one.trans_le (hξ n)
  obtain ⟨hlo, hhi⟩ := hpinch n x hx
  refine ⟨?_, ?_⟩
  · have hpow : ξ n ≤ (ξ n) ^ (1 + ε) := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (hξ n) (by linarith : (1 : ℝ) ≤ 1 + ε)
    exact (div_le_div_of_nonneg_left hc₁.le hξ_pos hpow).trans hlo
  · have hpow : (ξ n) ^ (1 - ε) ≤ ξ n := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (hξ n) (by linarith : 1 - ε ≤ (1 : ℝ))
    exact hhi.trans
      (div_le_div_of_nonneg_left hc₂.le (Real.rpow_pos_of_pos hξ_pos (1 - ε)) hpow)

private lemma list_ofFn_fin_one {α : Type*} (w : Fin 1 → α) : List.ofFn w = [w 0] := by
  simp

private lemma list_ofFn_fin_two {α : Type*} (w : Fin 2 → α) : List.ofFn w = [w 0, w 1] := by
  simp [List.ofFn_succ]

private lemma disjoint_Ioo_inv_pow (m : ℕ) {i j : ℕ+} (hij : i ≠ j) :
    Disjoint (Set.Ioo (1 / ((i : ℝ) + 1) ^ m) (1 / (i : ℝ) ^ m))
      (Set.Ioo (1 / ((j : ℝ) + 1) ^ m) (1 / (j : ℝ) ^ m)) := by
  rw [Set.disjoint_left]
  intro y hyi hyj
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hij_le : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (show (i : ℕ) + 1 ≤ j from hlt)
    have hle : 1 / (j : ℝ) ^ m ≤ 1 / ((i : ℝ) + 1) ^ m :=
      div_le_div_of_nonneg_left zero_le_one (pow_pos (by positivity) m)
        (pow_le_pow_left₀ (by positivity) hij_le m)
    linarith [hyi.1, hyj.2]
  · exact hij rfl
  · have hji_le : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast (show (j : ℕ) + 1 ≤ i from hgt)
    have hle : 1 / (i : ℝ) ^ m ≤ 1 / ((j : ℝ) + 1) ^ m :=
      div_le_div_of_nonneg_left zero_le_one (pow_pos (by positivity) m)
        (pow_le_pow_left₀ (by positivity) hji_le m)
    linarith [hyj.1, hyi.2]

end BDPCriteria

/-! ### Section 2: Regular Continued Fractions (`2`-Decaying) -/

section RegularContinuedFractions

/-- The regular continued-fraction infinite IFS `f_n(x) = 1 / (x + n)` for `n ∈ ℕ+` and `x ∈ ℝ`. -/
noncomputable def rcfIFS (n : ℕ+) (x : ℝ) : ℝ :=
  1 / (x + (n : ℝ))

/-- Function-level definitional unfolding of `Dynamics.rcfIFS`. -/
theorem rcfIFS_def (n : ℕ+) : rcfIFS n = fun x ↦ 1 / (x + (n : ℝ)) := by
  rfl

@[simp, grind =]
theorem rcfIFS_apply (n : ℕ+) (x : ℝ) : rcfIFS n x = 1 / (x + (n : ℝ)) := by
  rfl

/-- `Dynamics.rcfIFS n x` coincides with the inverse Gauss branch `GenContFract.gaussBranch n x`. -/
theorem rcfIFS_eq_gaussBranch (n : ℕ+) (x : ℝ) :
    rcfIFS n x = GenContFract.gaussBranch (n : ℝ) x := by
  rw [rcfIFS_apply, GenContFract.gaussBranch_def, GenContFract.genGaussBranch_def, add_comm]

/-- Right-inverse property of `Dynamics.rcfIFS` for `GenContFract.gaussMap` on `[0, 1)`. -/
theorem gaussMap_rcfIFS (n : ℕ+) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    GenContFract.gaussMap (rcfIFS n x) = x := by
  rw [rcfIFS_eq_gaussBranch]
  simpa using GenContFract.gaussMap_gaussBranch ((n : ℕ) : ℤ) hx.1 hx.2

private lemma rcfIFS_mapsTo (n : ℕ+) : Set.MapsTo (rcfIFS n) (Set.Icc 0 1) (Set.Icc 0 1) := by
  intro x hx
  have hn := one_le_cast_pnat n
  have hden : 1 ≤ x + (n : ℝ) := by linarith [hx.1]
  rw [rcfIFS_apply]
  exact ⟨by positivity, div_le_one_of_le₀ hden (by positivity)⟩

private lemma hasDerivWithinAt_rcfIFS (n : ℕ+) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (rcfIFS n) (-1 / (x + (n : ℝ)) ^ 2) (Set.Icc 0 1) x := by
  have hn := one_le_cast_pnat n
  have hraw := hasDerivWithinAt_const_div_add_pow 1 (n : ℝ) 0 (x := x) (by linarith [hx.1])
  exact (hraw.congr (fun y _ ↦ by rw [rcfIFS_apply, pow_one])
    (by rw [rcfIFS_apply, pow_one])).congr_deriv (by norm_num)

private lemma hasDerivWithinAt_rcfIFS_deriv (n : ℕ+) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun y ↦ -1 / (y + (n : ℝ)) ^ 2)
      (2 / (x + (n : ℝ)) ^ 3) (Set.Icc 0 1) x := by
  have hn := one_le_cast_pnat n
  have hraw := hasDerivWithinAt_const_div_add_pow (-1) (n : ℝ) 1 (x := x) (by linarith [hx.1])
  exact hraw.congr_deriv (by norm_num)

/-- Explicit two-step contraction bound (`m = 2`, `ρ = 1 / 2`) for `Dynamics.rcfIFS` across
`[0, 1]`. -/
theorem rcfIFS_contraction_two_one_half (w : Fin 2 → ℕ+) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < |derivWithin (ifsWord rcfIFS (List.ofFn w)) (Set.Icc 0 1) x| ∧
      |derivWithin (ifsWord rcfIFS (List.ofFn w)) (Set.Icc 0 1) x| ≤ 1 / 2 := by
  rw [list_ofFn_fin_two, ifsWord_cons_comp, ifsWord_singleton]
  have hmaps1 := rcfIFS_mapsTo (w 1)
  have hcomp := HasDerivWithinAt.comp x
    (hasDerivWithinAt_rcfIFS (w 0) (hmaps1 hx)) (hasDerivWithinAt_rcfIFS (w 1) hx) hmaps1
  rw [hcomp.derivWithin (uniqueDiffOn_Icc_zero_one x hx)]
  have ha := one_le_cast_pnat (w 0)
  have hb := one_le_cast_pnat (w 1)
  set u : ℝ := x + (w 1 : ℝ)
  have hu : 1 ≤ u := by linarith [hx.1]
  have hu0 : 0 < u := by linarith
  have hprod : (-1 / (rcfIFS (w 1) x + (w 0 : ℝ)) ^ 2) * (-1 / u ^ 2) =
      1 / (1 + (w 0 : ℝ) * u) ^ 2 := by
    rw [rcfIFS_apply, show x + (w 1 : ℝ) = u from rfl]
    have hden : 1 / u + (w 0 : ℝ) ≠ 0 := by positivity
    field_simp [hu0.ne', hden]
  rw [hprod, abs_of_pos (by positivity)]
  have hwu : 1 ≤ (w 0 : ℝ) * u := one_le_mul_of_one_le_of_one_le ha hu
  have hge4 : (4 : ℝ) ≤ (1 + (w 0 : ℝ) * u) ^ 2 := by nlinarith
  exact ⟨by positivity, (div_le_div_of_nonneg_left zero_le_one (by norm_num) hge4).trans
    (by norm_num)⟩

/-- `Dynamics.rcfIFS` forms an infinite iterated function system on `[0, 1]`. -/
instance instIsInfiniteIFSRcfIFS : IsInfiniteIFS rcfIFS := by
  refine isInfiniteIFS_iff.mpr ⟨rcfIFS_mapsTo, fun n ↦ ?_,
    ⟨2, 1 / 2, by norm_num, by norm_num, fun w x hx ↦ rcfIFS_contraction_two_one_half w hx⟩, ?_⟩
  · rw [rcfIFS_def]
    refine contDiffOn_const.div (contDiffOn_id.add contDiffOn_const) fun x hx ↦ ?_
    have hn := one_le_cast_pnat n
    linarith [hx.1]
  · intro i j hij
    have himg : ∀ k : ℕ+, rcfIFS k '' Set.Ioo 0 1 =
        Set.Ioo (1 / ((k : ℝ) + 1)) (1 / (k : ℝ)) := fun k ↦ by
      have hk := cast_pnat_pos k
      have heq : rcfIFS k = GenContFract.genGaussBranch 1 (k : ℝ) := by
        ext x
        rw [rcfIFS_eq_gaussBranch, GenContFract.gaussBranch_def]
      rw [heq, GenContFract.image_genGaussBranch_Ioo zero_lt_one hk]
    change Disjoint (rcfIFS i '' Set.Ioo 0 1) (rcfIFS j '' Set.Ioo 0 1)
    rw [himg i, himg j]
    simpa only [pow_one] using disjoint_Ioo_inv_pow 1 hij

/-- `Dynamics.rcfIFS` is a `2`-decaying infinite iterated function system on `[0, 1]`. -/
instance instIsDecayIFSRcfIFSTwo : IsDecayIFS rcfIFS 2 := by
  refine isDecayIFS_iff.mpr (isXiRegularIFS_of_pinch (c₁ := 1 / 4) (c₂ := 1)
    (by norm_num) zero_lt_one (fun n ↦ ?_) (fun n x hx ↦ ?_))
  · exact Real.one_le_rpow (one_le_cast_pnat n) (by norm_num)
  · rw [(hasDerivWithinAt_rcfIFS n hx).derivWithin (uniqueDiffOn_Icc_zero_one x hx)]
    have hn := one_le_cast_pnat n
    have hpos : 0 < x + (n : ℝ) := by linarith [hx.1]
    have hrpow : (((n : ℕ) : ℝ) ^ (2 : ℝ)) = (n : ℝ) ^ 2 := Real.rpow_two _
    rw [hrpow, abs_div, abs_neg, abs_one, abs_of_pos (pow_pos hpos 2)]
    have hsq_lo : (n : ℝ) ^ 2 ≤ (x + (n : ℝ)) ^ 2 := by nlinarith [hx.1]
    have hsq_hi : (x + (n : ℝ)) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by nlinarith [hx.2]
    refine ⟨?_, div_le_div_of_nonneg_left zero_le_one (by positivity) hsq_lo⟩
    calc
      (1 / 4 : ℝ) / (n : ℝ) ^ 2 = 1 / (4 * (n : ℝ) ^ 2) := by ring
      _ ≤ 1 / (x + (n : ℝ)) ^ 2 := div_le_div_of_nonneg_left zero_le_one (by positivity) hsq_hi

/-- `Dynamics.rcfIFS` satisfies the Bounded Distortion Property on `[0, 1]`. -/
instance instIsBoundedDistortionIFSRcfIFS : IsBoundedDistortionIFS rcfIFS := by
  refine isBoundedDistortionIFS_of_second_deriv_bound (M := 1) (C := 2)
    (fun n x hx ↦ hasDerivWithinAt_rcfIFS n hx)
    (fun n x hx ↦ hasDerivWithinAt_rcfIFS_deriv n hx)
    (fun n x hx ↦ ?_) (fun n x hx ↦ ?_) (fun n x hx ↦ ?_)
  · have hn := one_le_cast_pnat n
    have hpos : 0 < x + (n : ℝ) := by linarith [hx.1]
    exact div_ne_zero (by norm_num) (pow_ne_zero 2 hpos.ne')
  · have hn := one_le_cast_pnat n
    have hge1 : 1 ≤ (x + (n : ℝ)) ^ 2 := by nlinarith [hx.1]
    rw [abs_div, abs_neg, abs_one, abs_of_pos (by linarith)]
    exact div_le_one_of_le₀ hge1 (by linarith)
  · have hn := one_le_cast_pnat n
    have h1 : 1 ≤ x + (n : ℝ) := by linarith [hx.1]
    have hpow : (x + (n : ℝ)) ^ 2 ≤ (x + (n : ℝ)) ^ 3 := pow_le_pow_right₀ h1 (by omega)
    rw [abs_of_pos (by positivity), abs_div, abs_neg, abs_one, abs_of_pos (by positivity)]
    calc
      2 / (x + (n : ℝ)) ^ 3 ≤ 2 / (x + (n : ℝ)) ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
      _ = 2 * (1 / (x + (n : ℝ)) ^ 2) := (mul_one_div 2 _).symm

end RegularContinuedFractions

/-! ### Section 3: Lüroth Expansions (`2`-Decaying) -/

section LurothExpansions

/-- The Lüroth infinite IFS `f_n(x) = x / (n (n + 1)) + 1 / (n + 1)` for `n ∈ ℕ+` and `x ∈ ℝ`. -/
noncomputable def lurothIFS (n : ℕ+) (x : ℝ) : ℝ :=
  x / ((n : ℝ) * ((n : ℝ) + 1)) + 1 / ((n : ℝ) + 1)

/-- Function-level definitional unfolding of `Dynamics.lurothIFS`. -/
theorem lurothIFS_def (n : ℕ+) :
    lurothIFS n = fun x ↦ x / ((n : ℝ) * ((n : ℝ) + 1)) + 1 / ((n : ℝ) + 1) := by
  rfl

@[simp, grind =]
theorem lurothIFS_apply (n : ℕ+) (x : ℝ) :
    lurothIFS n x = x / ((n : ℝ) * ((n : ℝ) + 1)) + 1 / ((n : ℝ) + 1) := by
  rfl

/-- First Lüroth digit `d₁(x) = ⌊1 / x⌋ + 1` of `x ∈ ℝ` (equal to `1` at `x = 0`). -/
noncomputable def lurothDigit (x : ℝ) : ℤ :=
  ⌊1 / x⌋ + 1

/-- Definitional unfolding of `Dynamics.lurothDigit`. -/
theorem lurothDigit_def (x : ℝ) : lurothDigit x = ⌊1 / x⌋ + 1 := by
  rfl

@[simp, grind =]
theorem lurothDigit_zero : lurothDigit 0 = 1 := by
  simp [lurothDigit_def]

/-- The Lüroth map `T(x) = d₁(x) (d₁(x) - 1) (x - 1 / d₁(x))` on `ℝ`. -/
noncomputable def lurothMap (x : ℝ) : ℝ :=
  (lurothDigit x : ℝ) * ((lurothDigit x : ℝ) - 1) * (x - 1 / (lurothDigit x : ℝ))

/-- Definitional unfolding of `Dynamics.lurothMap`. -/
theorem lurothMap_def (x : ℝ) :
    lurothMap x =
      (lurothDigit x : ℝ) * ((lurothDigit x : ℝ) - 1) * (x - 1 / (lurothDigit x : ℝ)) := by
  rfl

@[simp, grind =]
theorem lurothMap_zero : lurothMap 0 = 0 := by
  simp [lurothMap_def]

private lemma hasDerivWithinAt_lurothIFS (n : ℕ+) (x : ℝ) :
    HasDerivWithinAt (lurothIFS n) (1 / ((n : ℝ) * ((n : ℝ) + 1))) (Set.Icc 0 1) x := by
  have hd := hasDerivWithinAt_affine (1 / ((n : ℝ) * ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1))
    (Set.Icc 0 1) x
  exact hd.congr (fun y _ ↦ by rw [lurothIFS_apply]; ring) (by rw [lurothIFS_apply]; ring)

/-- Explicit one-step contraction bound (`m = 1`, `ρ = 1 / 2`) for `Dynamics.lurothIFS` across
`[0, 1]`. -/
theorem lurothIFS_contraction_one_half (w : Fin 1 → ℕ+) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < |derivWithin (ifsWord lurothIFS (List.ofFn w)) (Set.Icc 0 1) x| ∧
      |derivWithin (ifsWord lurothIFS (List.ofFn w)) (Set.Icc 0 1) x| ≤ 1 / 2 := by
  rw [list_ofFn_fin_one, ifsWord_singleton,
    (hasDerivWithinAt_lurothIFS (w 0) x).derivWithin (uniqueDiffOn_Icc_zero_one x hx)]
  have hn := one_le_cast_pnat (w 0)
  have hprod : (2 : ℝ) ≤ (w 0 : ℝ) * ((w 0 : ℝ) + 1) := by nlinarith
  rw [abs_of_pos (by positivity)]
  exact ⟨by positivity, div_le_div_of_nonneg_left zero_le_one (by norm_num) hprod⟩

/-- `Dynamics.lurothIFS` forms an infinite iterated function system on `[0, 1]`. -/
instance instIsInfiniteIFSLurothIFS : IsInfiniteIFS lurothIFS := by
  refine isInfiniteIFS_iff.mpr ⟨fun n x hx ↦ ?_, fun n ↦ ?_,
    ⟨1, 1 / 2, by norm_num, by norm_num, fun w x hx ↦ lurothIFS_contraction_one_half w hx⟩, ?_⟩
  · have hn := one_le_cast_pnat n
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    rw [lurothIFS_apply]
    refine ⟨add_nonneg (div_nonneg hx.1 (by positivity)) (by positivity), ?_⟩
    have htop : x / ((n : ℝ) * ((n : ℝ) + 1)) + 1 / ((n : ℝ) + 1) ≤ 1 / (n : ℝ) := by
      calc
        x / ((n : ℝ) * ((n : ℝ) + 1)) + 1 / ((n : ℝ) + 1)
          ≤ 1 / ((n : ℝ) * ((n : ℝ) + 1)) + 1 / ((n : ℝ) + 1) := by gcongr; exact hx.2
        _ = 1 / (n : ℝ) := by field_simp [hn0.ne', hn1.ne']; ring
    exact htop.trans (div_le_one_of_le₀ hn hn0.le)
  · rw [lurothIFS_def]
    exact (contDiffOn_id.div_const _).add contDiffOn_const
  · intro i j hij
    have hsub : ∀ k : ℕ+, lurothIFS k '' Set.Ioo 0 1 ⊆
        Set.Ioo (1 / ((k : ℝ) + 1)) (1 / (k : ℝ)) := by
      rintro k _ ⟨x, ⟨hx0, hx1⟩, rfl⟩
      have hk := one_le_cast_pnat k
      have hk0 : (0 : ℝ) < (k : ℝ) := by linarith
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by linarith
      rw [lurothIFS_apply]
      refine ⟨by linarith [div_pos hx0 (mul_pos hk0 hk1)], ?_⟩
      calc
        x / ((k : ℝ) * ((k : ℝ) + 1)) + 1 / ((k : ℝ) + 1)
          < 1 / ((k : ℝ) * ((k : ℝ) + 1)) + 1 / ((k : ℝ) + 1) := by gcongr
        _ = 1 / (k : ℝ) := by field_simp [hk0.ne', hk1.ne']; ring
    exact Disjoint.mono (hsub i) (hsub j) (by simpa only [pow_one] using disjoint_Ioo_inv_pow 1 hij)

private lemma lurothIFS_affine (n : ℕ+) :
    ∃ a b : ℝ, a ≠ 0 ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, lurothIFS n x = a * x + b := by
  refine ⟨1 / ((n : ℝ) * ((n : ℝ) + 1)), 1 / ((n : ℝ) + 1), ?_, fun x _ ↦ ?_⟩
  · have hn0 := cast_pnat_pos n
    exact one_div_ne_zero (mul_pos hn0 (by linarith)).ne'
  · rw [lurothIFS_apply]
    ring

/-- Explicit distortion constant `κ = 1` for `Dynamics.lurothIFS` across all finite words and
`x, y ∈ [0, 1]`. -/
theorem lurothIFS_bdp_one (w : List ℕ+) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |derivWithin (ifsWord lurothIFS w) (Set.Icc 0 1) x| ≤
      1 * |derivWithin (ifsWord lurothIFS w) (Set.Icc 0 1) y| := by
  obtain ⟨c, -, hdc⟩ := exists_hasDerivWithinAt_ifsWord_of_affine
    (isInfiniteIFS_iff.mp instIsInfiniteIFSLurothIFS).1 lurothIFS_affine w
  rw [(hdc x hx).derivWithin (uniqueDiffOn_Icc_zero_one x hx),
    (hdc y hy).derivWithin (uniqueDiffOn_Icc_zero_one y hy), one_mul]

/-- `Dynamics.lurothIFS` satisfies the Bounded Distortion Property on `[0, 1]`. -/
instance instIsBoundedDistortionIFSLurothIFS : IsBoundedDistortionIFS lurothIFS :=
  isBoundedDistortionIFS_of_affine lurothIFS_affine

/-- `Dynamics.lurothIFS` is a `2`-decaying infinite iterated function system on `[0, 1]`. -/
instance instIsDecayIFSLurothIFSTwo : IsDecayIFS lurothIFS 2 := by
  refine isDecayIFS_iff.mpr (isXiRegularIFS_of_pinch (c₁ := 1 / 2) (c₂ := 1)
    (by norm_num) zero_lt_one (fun n ↦ ?_) (fun n x hx ↦ ?_))
  · exact Real.one_le_rpow (one_le_cast_pnat n) (by norm_num)
  · rw [(hasDerivWithinAt_lurothIFS n x).derivWithin (uniqueDiffOn_Icc_zero_one x hx)]
    have hn := one_le_cast_pnat n
    have hrpow : (((n : ℕ) : ℝ) ^ (2 : ℝ)) = (n : ℝ) ^ 2 := Real.rpow_two _
    rw [hrpow, abs_of_pos (by positivity)]
    have hlo : (n : ℝ) * ((n : ℝ) + 1) ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
    have hhi : (n : ℝ) ^ 2 ≤ (n : ℝ) * ((n : ℝ) + 1) := by nlinarith
    refine ⟨?_, div_le_div_of_nonneg_left zero_le_one (by positivity) hhi⟩
    calc
      (1 / 2 : ℝ) / (n : ℝ) ^ 2 = 1 / (2 * (n : ℝ) ^ 2) := by ring
      _ ≤ 1 / ((n : ℝ) * ((n : ℝ) + 1)) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) hlo

/-- On `(0, 1]`, the first Lüroth digit of `lurothIFS n x` equals `n + 1`. -/
theorem lurothDigit_lurothIFS (n : ℕ+) {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    lurothDigit (lurothIFS n x) = ((n : ℕ) : ℤ) + 1 := by
  have hn := one_le_cast_pnat n
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  set y : ℝ := lurothIFS n x
  have hy_gt : 1 / ((n : ℝ) + 1) < y := by
    rw [show y = x / ((n : ℝ) * ((n : ℝ) + 1)) + 1 / ((n : ℝ) + 1) from rfl]
    linarith [div_pos hx.1 (mul_pos hn0 hn1)]
  have hy_pos : 0 < y := lt_trans (by positivity) hy_gt
  have hy_le : y ≤ 1 / (n : ℝ) := by
    calc
      y ≤ 1 / ((n : ℝ) * ((n : ℝ) + 1)) + 1 / ((n : ℝ) + 1) := by
        rw [show y = x / ((n : ℝ) * ((n : ℝ) + 1)) + 1 / ((n : ℝ) + 1) from rfl]
        gcongr
        exact hx.2
      _ = 1 / (n : ℝ) := by field_simp [hn0.ne', hn1.ne']; ring
  have hfloor : ⌊1 / y⌋ = ((n : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff, Int.cast_natCast]
    refine ⟨?_, ?_⟩
    · exact (le_div_iff₀ hy_pos).mpr ((mul_le_mul_of_nonneg_left hy_le hn0.le).trans_eq
        (mul_one_div_cancel hn0.ne'))
    · exact (div_lt_iff₀ hy_pos).mpr ((mul_one_div_cancel hn1.ne').symm.trans_lt
        (mul_lt_mul_of_pos_left hy_gt hn1))
  rw [lurothDigit_def, hfloor]

/-- Exact right-inverse property `lurothMap (lurothIFS n x) = x` for every `n ∈ ℕ+` and
`x ∈ (0, 1]` (including the right endpoint `x = 1`). -/
theorem lurothMap_lurothIFS (n : ℕ+) {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    lurothMap (lurothIFS n x) = x := by
  rw [lurothMap_def, lurothDigit_lurothIFS n hx]
  have hn0 := cast_pnat_pos n
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  rw [lurothIFS_apply]
  push_cast
  field_simp [hn0.ne', hn1.ne']
  ring

end LurothExpansions

/-! ### Section 4: Quadratic Gauss Map (`3`-Decaying) -/

section QuadraticGaussMap

/-- The quadratic Gauss infinite IFS `f_n(x) = 1 / (x + n)²` for `n ∈ ℕ+` and `x ∈ ℝ`. -/
noncomputable def quadGaussIFS (n : ℕ+) (x : ℝ) : ℝ :=
  1 / (x + (n : ℝ)) ^ 2

/-- Function-level definitional unfolding of `Dynamics.quadGaussIFS`. -/
theorem quadGaussIFS_def (n : ℕ+) : quadGaussIFS n = fun x ↦ 1 / (x + (n : ℝ)) ^ 2 := by
  rfl

@[simp, grind =]
theorem quadGaussIFS_apply (n : ℕ+) (x : ℝ) : quadGaussIFS n x = 1 / (x + (n : ℝ)) ^ 2 := by
  rfl

/-- The quadratic Gauss map `T(x) = Int.fract (1 / √x)` for `x ≠ 0`, with `T(0) = 0`. -/
noncomputable def quadGaussMap (x : ℝ) : ℝ :=
  if x = 0 then 0 else Int.fract (1 / √x)

/-- Definitional unfolding of `Dynamics.quadGaussMap`. -/
theorem quadGaussMap_def (x : ℝ) :
    quadGaussMap x = if x = 0 then 0 else Int.fract (1 / √x) := by
  rfl

@[simp, grind =]
theorem quadGaussMap_zero : quadGaussMap 0 = 0 := by
  simp [quadGaussMap_def]

/-- Evaluation of `Dynamics.quadGaussMap` away from `0`. -/
theorem quadGaussMap_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    quadGaussMap x = Int.fract (1 / √x) := by
  simp [quadGaussMap_def, hx]

private lemma quadGaussIFS_mapsTo (n : ℕ+) :
    Set.MapsTo (quadGaussIFS n) (Set.Icc 0 1) (Set.Icc 0 1) := by
  intro x hx
  have hn := one_le_cast_pnat n
  have hden : 1 ≤ (x + (n : ℝ)) ^ 2 := by nlinarith [hx.1]
  rw [quadGaussIFS_apply]
  exact ⟨by positivity, div_le_one_of_le₀ hden (by linarith)⟩

private lemma hasDerivWithinAt_quadGaussIFS (n : ℕ+) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (quadGaussIFS n) (-2 / (x + (n : ℝ)) ^ 3) (Set.Icc 0 1) x := by
  have hn := one_le_cast_pnat n
  have hraw := hasDerivWithinAt_const_div_add_pow 1 (n : ℝ) 1 (x := x) (by linarith [hx.1])
  exact (hraw.congr (fun y _ ↦ rfl) rfl).congr_deriv (by norm_num)

private lemma hasDerivWithinAt_quadGaussIFS_deriv (n : ℕ+) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun y ↦ -2 / (y + (n : ℝ)) ^ 3)
      (6 / (x + (n : ℝ)) ^ 4) (Set.Icc 0 1) x := by
  have hn := one_le_cast_pnat n
  have hraw := hasDerivWithinAt_const_div_add_pow (-2) (n : ℝ) 2 (x := x) (by linarith [hx.1])
  exact hraw.congr_deriv (by norm_num)

/-- Sharp two-step contraction bound (`m = 2`, `ρ = 1 / 2`) for `Dynamics.quadGaussIFS` across
`[0, 1]`. -/
theorem quadGaussIFS_contraction_two_one_half (w : Fin 2 → ℕ+) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < |derivWithin (ifsWord quadGaussIFS (List.ofFn w)) (Set.Icc 0 1) x| ∧
      |derivWithin (ifsWord quadGaussIFS (List.ofFn w)) (Set.Icc 0 1) x| ≤ 1 / 2 := by
  rw [list_ofFn_fin_two, ifsWord_cons_comp, ifsWord_singleton]
  have hmaps1 := quadGaussIFS_mapsTo (w 1)
  have hcomp := HasDerivWithinAt.comp x
    (hasDerivWithinAt_quadGaussIFS (w 0) (hmaps1 hx))
    (hasDerivWithinAt_quadGaussIFS (w 1) hx) hmaps1
  rw [hcomp.derivWithin (uniqueDiffOn_Icc_zero_one x hx)]
  have ha := one_le_cast_pnat (w 0)
  have hb := one_le_cast_pnat (w 1)
  set u : ℝ := x + (w 1 : ℝ)
  have hu : 1 ≤ u := by linarith [hx.1]
  have hu0 : 0 < u := by linarith
  have hprod : (-2 / (quadGaussIFS (w 1) x + (w 0 : ℝ)) ^ 3) * (-2 / u ^ 3) =
      4 * u ^ 3 / (1 + (w 0 : ℝ) * u ^ 2) ^ 3 := by
    rw [quadGaussIFS_apply, show x + (w 1 : ℝ) = u from rfl]
    have hden : 1 / u ^ 2 + (w 0 : ℝ) ≠ 0 := by positivity
    have hden2 : 1 + (w 0 : ℝ) * u ^ 2 ≠ 0 := by positivity
    field_simp [hu0.ne', hden, hden2]
    ring
  rw [hprod, abs_of_pos (by positivity)]
  have h2u : 2 * u ≤ 1 + (w 0 : ℝ) * u ^ 2 := by nlinarith [sq_nonneg (u - 1)]
  have hcube : (2 * u) ^ 3 ≤ (1 + (w 0 : ℝ) * u ^ 2) ^ 3 := by gcongr
  refine ⟨by positivity, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- `Dynamics.quadGaussIFS` forms an infinite iterated function system on `[0, 1]`. -/
instance instIsInfiniteIFSQuadGaussIFS : IsInfiniteIFS quadGaussIFS := by
  refine isInfiniteIFS_iff.mpr ⟨quadGaussIFS_mapsTo, fun n ↦ ?_,
    ⟨2, 1 / 2, by norm_num, by norm_num,
      fun w x hx ↦ quadGaussIFS_contraction_two_one_half w hx⟩, ?_⟩
  · rw [quadGaussIFS_def]
    refine contDiffOn_const.div ((contDiffOn_id.add contDiffOn_const).pow 2) fun x hx ↦ ?_
    have hn := one_le_cast_pnat n
    have hpos : 0 < x + (n : ℝ) := by linarith [hx.1]
    exact pow_ne_zero 2 hpos.ne'
  · intro i j hij
    have hsub : ∀ k : ℕ+, quadGaussIFS k '' Set.Ioo 0 1 ⊆
        Set.Ioo (1 / ((k : ℝ) + 1) ^ 2) (1 / (k : ℝ) ^ 2) := by
      rintro k _ ⟨x, ⟨hx0, hx1⟩, rfl⟩
      have hk := one_le_cast_pnat k
      have hlo : (k : ℝ) ^ 2 < (x + (k : ℝ)) ^ 2 := by nlinarith
      have hhi : (x + (k : ℝ)) ^ 2 < ((k : ℝ) + 1) ^ 2 := by nlinarith
      rw [quadGaussIFS_apply]
      exact ⟨div_lt_div_of_pos_left zero_lt_one (by positivity) hhi,
        div_lt_div_of_pos_left zero_lt_one (by positivity) hlo⟩
    exact Disjoint.mono (hsub i) (hsub j) (disjoint_Ioo_inv_pow 2 hij)

/-- `Dynamics.quadGaussIFS` is a `3`-decaying infinite iterated function system on `[0, 1]`. -/
instance instIsDecayIFSQuadGaussIFSThree : IsDecayIFS quadGaussIFS 3 := by
  refine isDecayIFS_iff.mpr (isXiRegularIFS_of_pinch (c₁ := 1 / 4) (c₂ := 2)
    (by norm_num) (by norm_num) (fun n ↦ ?_) (fun n x hx ↦ ?_))
  · exact Real.one_le_rpow (one_le_cast_pnat n) (by norm_num)
  · rw [(hasDerivWithinAt_quadGaussIFS n hx).derivWithin (uniqueDiffOn_Icc_zero_one x hx)]
    have hn := one_le_cast_pnat n
    have hpos : 0 < x + (n : ℝ) := by linarith [hx.1]
    have hrpow : (((n : ℕ) : ℝ) ^ (3 : ℝ)) = (n : ℝ) ^ 3 := by
      simp
    rw [hrpow, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (pow_pos hpos 3)]
    have hlo : (n : ℝ) ≤ x + (n : ℝ) := by linarith [hx.1]
    have hhi : x + (n : ℝ) ≤ 2 * (n : ℝ) := by linarith [hx.2]
    have hcube_lo : (n : ℝ) ^ 3 ≤ (x + (n : ℝ)) ^ 3 := by gcongr
    have hcube_hi : (x + (n : ℝ)) ^ 3 ≤ (2 * (n : ℝ)) ^ 3 := by gcongr
    refine ⟨?_, div_le_div_of_nonneg_left (by norm_num) (by positivity) hcube_lo⟩
    calc
      (1 / 4 : ℝ) / (n : ℝ) ^ 3 = 2 / (2 * (n : ℝ)) ^ 3 := by ring
      _ ≤ 2 / (x + (n : ℝ)) ^ 3 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hcube_hi

/-- `Dynamics.quadGaussIFS` satisfies the Bounded Distortion Property on `[0, 1]`. -/
instance instIsBoundedDistortionIFSQuadGaussIFS : IsBoundedDistortionIFS quadGaussIFS := by
  refine isBoundedDistortionIFS_of_second_deriv_bound (M := 2) (C := 3)
    (fun n x hx ↦ hasDerivWithinAt_quadGaussIFS n hx)
    (fun n x hx ↦ hasDerivWithinAt_quadGaussIFS_deriv n hx)
    (fun n x hx ↦ ?_) (fun n x hx ↦ ?_) (fun n x hx ↦ ?_)
  · have hn := one_le_cast_pnat n
    have hpos : 0 < x + (n : ℝ) := by linarith [hx.1]
    exact div_ne_zero (by norm_num) (pow_ne_zero 3 hpos.ne')
  · have hn := one_le_cast_pnat n
    have h1 : 1 ≤ x + (n : ℝ) := by linarith [hx.1]
    have hcube : 1 ≤ (x + (n : ℝ)) ^ 3 := one_le_pow₀ h1
    rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by positivity)]
    exact (div_le_div_of_nonneg_left (by norm_num) zero_lt_one hcube).trans_eq (by norm_num)
  · have hn := one_le_cast_pnat n
    have h1 : 1 ≤ x + (n : ℝ) := by linarith [hx.1]
    have hpow : (x + (n : ℝ)) ^ 3 ≤ (x + (n : ℝ)) ^ 4 := pow_le_pow_right₀ h1 (by omega)
    rw [abs_of_pos (by positivity), abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by positivity)]
    calc
      6 / (x + (n : ℝ)) ^ 4 ≤ 6 / (x + (n : ℝ)) ^ 3 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
      _ = 3 * (2 / (x + (n : ℝ)) ^ 3) := by ring

/-- Right-inverse property `quadGaussMap (quadGaussIFS n x) = x` for every `n ∈ ℕ+` and
`x ∈ [0, 1)`. -/
theorem quadGaussMap_quadGaussIFS (n : ℕ+) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    quadGaussMap (quadGaussIFS n x) = x := by
  have hn := one_le_cast_pnat n
  have hpos : 0 < x + (n : ℝ) := by linarith [hx.1]
  have hy_ne : quadGaussIFS n x ≠ 0 := by
    rw [quadGaussIFS_apply]
    exact one_div_ne_zero (pow_ne_zero 2 hpos.ne')
  rw [quadGaussMap_of_ne_zero hy_ne, quadGaussIFS_apply, Real.sqrt_div zero_le_one, Real.sqrt_one,
    Real.sqrt_sq hpos.le, one_div_one_div, show (n : ℝ) = (((n : ℕ) : ℤ) : ℝ) by simp,
    Int.fract_add_intCast, Int.fract_eq_self.mpr hx]

end QuadraticGaussMap

/-! ### Section 5: Generalised Lüroth Series, Erratum Disproof, Repair, and Dyadic Witness -/

section GeneralisedLurothSeries

/-- A Generalised Lüroth Series (GLS) interval partition `{(l n, r n] : n ∈ ℕ+}` of `[0, 1]`,
consisting of pairwise disjoint non-degenerate subintervals `(l n, r n] ⊆ [0, 1]` whose lengths
`r n - l n` are non-increasing and sum to `1`. -/
class IsGLSPartition (l r : ℕ+ → ℝ) : Prop where
  /-- Every interval `(l n, r n]` lies in `[0, 1]` and has strictly positive length `l n < r n`. -/
  bounds : ∀ n : ℕ+, 0 ≤ l n ∧ l n < r n ∧ r n ≤ 1
  /-- The half-open intervals `(l n, r n]` are pairwise disjoint. -/
  pairwiseDisjoint : Pairwise fun i j : ℕ+ ↦ Disjoint (Set.Ioc (l i) (r i)) (Set.Ioc (l j) (r j))
  /-- The interval lengths `r n - l n` sum to `1`. -/
  hasSum_length : HasSum (fun n : ℕ+ ↦ r n - l n) 1
  /-- The interval lengths `n ↦ r n - l n` form a non-increasing sequence. -/
  antitone_length : Antitone fun n : ℕ+ ↦ r n - l n

/-- Logical characterization of `Dynamics.IsGLSPartition`. -/
@[grind =]
theorem isGLSPartition_iff {l r : ℕ+ → ℝ} :
    IsGLSPartition l r ↔
      (∀ n : ℕ+, 0 ≤ l n ∧ l n < r n ∧ r n ≤ 1) ∧
        (Pairwise fun i j : ℕ+ ↦ Disjoint (Set.Ioc (l i) (r i)) (Set.Ioc (l j) (r j))) ∧
        HasSum (fun n : ℕ+ ↦ r n - l n) 1 ∧
        Antitone fun n : ℕ+ ↦ r n - l n :=
  ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

namespace IsGLSPartition

/-- Every GLS partition interval has strictly positive length `0 < r n - l n`. -/
theorem length_pos {l r : ℕ+ → ℝ} [IsGLSPartition l r] (n : ℕ+) : 0 < r n - l n :=
  sub_pos.mpr (bounds (l := l) (r := r) n).2.1

/-- Every GLS partition interval has length strictly less than `1`. -/
theorem length_lt_one {l r : ℕ+ → ℝ} [IsGLSPartition l r] (n : ℕ+) : r n - l n < 1 := by
  have h12 : ({1, 2} : Finset ℕ+).sum (fun k ↦ r k - l k) ≤ 1 :=
    sum_le_hasSum {1, 2} (fun k _ ↦ (length_pos (l := l) (r := r) k).le)
      (hasSum_length (l := l) (r := r))
  rw [Finset.sum_pair (by decide : (1 : ℕ+) ≠ 2)] at h12
  have h2_pos : 0 < r 2 - l 2 := length_pos (l := l) (r := r) 2
  have hle : r n - l n ≤ r 1 - l 1 := antitone_length (l := l) (r := r) (one_le : (1 : ℕ+) ≤ n)
  linarith

/-- Every GLS partition interval length lies in `(0, 1)`. -/
theorem length_mem_Ioo {l r : ℕ+ → ℝ} [IsGLSPartition l r] (n : ℕ+) :
    r n - l n ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨length_pos n, length_lt_one n⟩

/-- At most one GLS partition interval can have left endpoint `l n = 0`. -/
theorem eq_of_left_eq_zero {l : ℕ+ → ℝ} (r : ℕ+ → ℝ) [IsGLSPartition l r] {i j : ℕ+}
    (hi : l i = 0) (hj : l j = 0) : i = j := by
  by_contra hij
  have hri : 0 < r i := hi ▸ (bounds (l := l) (r := r) i).2.1
  have hrj : 0 < r j := hj ▸ (bounds (l := l) (r := r) j).2.1
  let z : ℝ := min (r i) (r j)
  have hz_pos : 0 < z := lt_min hri hrj
  have hzi : z ∈ Set.Ioc (l i) (r i) := ⟨hi.symm ▸ hz_pos, min_le_left _ _⟩
  have hzj : z ∈ Set.Ioc (l j) (r j) := ⟨hj.symm ▸ hz_pos, min_le_right _ _⟩
  exact Set.disjoint_left.mp (pairwiseDisjoint hij) hzi hzj

/-- Every GLS partition admits an index `n ∈ ℕ+` with strictly positive left endpoint `0 < l n`. -/
theorem exists_left_pos (l r : ℕ+ → ℝ) [IsGLSPartition l r] : ∃ n : ℕ+, 0 < l n := by
  rcases eq_or_lt_of_le (bounds (l := l) (r := r) 1).1 with h1 | h1
  · refine ⟨2, lt_of_le_of_ne (bounds (l := l) (r := r) 2).1 fun h2 ↦ ?_⟩
    exact absurd (eq_of_left_eq_zero r h1.symm h2.symm) (by decide)
  · exact ⟨1, h1⟩

end IsGLSPartition

/-- Verbatim orientation-signed GLS branch formula from the source paper, with `- l n` on the
`ε n = 0` branch (`f_n(x) = -(r n - l n) * x + r n` if `ε n = 1`, else `(r n - l n) * x - l n`). -/
def glsVerbatimIFS (l r : ℕ+ → ℝ) (ε : ℕ+ → ℕ) (n : ℕ+) (x : ℝ) : ℝ :=
  if ε n = 1 then -(r n - l n) * x + r n else (r n - l n) * x - l n

/-- Function-level definitional unfolding of `Dynamics.glsVerbatimIFS`. -/
theorem glsVerbatimIFS_def (l r : ℕ+ → ℝ) (ε : ℕ+ → ℕ) (n : ℕ+) :
    glsVerbatimIFS l r ε n =
      fun x ↦ if ε n = 1 then -(r n - l n) * x + r n else (r n - l n) * x - l n := by
  rfl

@[simp, grind =]
theorem glsVerbatimIFS_apply (l r : ℕ+ → ℝ) (ε : ℕ+ → ℕ) (n : ℕ+) (x : ℝ) :
    glsVerbatimIFS l r ε n x =
      if ε n = 1 then -(r n - l n) * x + r n else (r n - l n) * x - l n := by
  rfl

/-- **Erratum disproof**: for EVERY GLS partition `l, r` (`[IsGLSPartition l r]`) and the valid
orientation sequence `ε = 0` in `{0, 1}`, the verbatim `- l n` formula `glsVerbatimIFS l r 0` fails
`IsInfiniteIFS` because `glsVerbatimIFS l r 0 n 0 = -l n < 0 ∉ [0, 1]` at an index `n` with
`0 < l n`. -/
theorem not_isInfiniteIFS_glsVerbatimIFS (l r : ℕ+ → ℝ) [IsGLSPartition l r] :
    ¬ IsInfiniteIFS (glsVerbatimIFS l r fun _ ↦ 0) := by
  intro hifs
  obtain ⟨n, hln⟩ := IsGLSPartition.exists_left_pos l r
  have hmem := (isInfiniteIFS_iff.mp hifs).1 n (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Set.Icc 0 1)
  have h0_le : 0 ≤ -l n := by simpa [glsVerbatimIFS_apply] using hmem.1
  linarith

/-- Orientation-preserving GLS map `T(x) = (x - l n) / (r n - l n)` on `x ∈ (l n, r n]`, vanishing
outside `⋃ n : ℕ+, (l n, r n]`. -/
noncomputable def glsMapT (l r : ℕ+ → ℝ) (x : ℝ) : ℝ := by
  classical
  exact if h : ∃ n : ℕ+, x ∈ Set.Ioc (l n) (r n) then
    (x - l (Classical.choose h)) / (r (Classical.choose h) - l (Classical.choose h))
  else 0

/-- Definitional unfolding of `Dynamics.glsMapT`. -/
theorem glsMapT_def (l r : ℕ+ → ℝ) (x : ℝ) :
    glsMapT l r x =
      @dite ℝ (∃ n : ℕ+, x ∈ Set.Ioc (l n) (r n)) (Classical.propDecidable _)
        (fun h ↦ (x - l (Classical.choose h)) / (r (Classical.choose h) - l (Classical.choose h)))
        (fun _ ↦ 0) := by
  rfl

/-- Orientation-reversing GLS map `S(x) = (r n - x) / (r n - l n)` on `x ∈ (l n, r n]`, vanishing
outside `⋃ n : ℕ+, (l n, r n]`. -/
noncomputable def glsMapS (l r : ℕ+ → ℝ) (x : ℝ) : ℝ := by
  classical
  exact if h : ∃ n : ℕ+, x ∈ Set.Ioc (l n) (r n) then
    (r (Classical.choose h) - x) / (r (Classical.choose h) - l (Classical.choose h))
  else 0

/-- Definitional unfolding of `Dynamics.glsMapS`. -/
theorem glsMapS_def (l r : ℕ+ → ℝ) (x : ℝ) :
    glsMapS l r x =
      @dite ℝ (∃ n : ℕ+, x ∈ Set.Ioc (l n) (r n)) (Classical.propDecidable _)
        (fun h ↦ (r (Classical.choose h) - x) / (r (Classical.choose h) - l (Classical.choose h)))
        (fun _ ↦ 0) := by
  rfl

/-- Piece-wise orientation indicator `ε(x) = ε n` on `x ∈ (l n, r n]`, vanishing outside
`⋃ n : ℕ+, (l n, r n]`. -/
noncomputable def glsEpsMap (l r : ℕ+ → ℝ) (ε : ℕ+ → ℕ) (x : ℝ) : ℝ := by
  classical
  exact if h : ∃ n : ℕ+, x ∈ Set.Ioc (l n) (r n) then (ε (Classical.choose h) : ℝ) else 0

/-- Definitional unfolding of `Dynamics.glsEpsMap`. -/
theorem glsEpsMap_def (l r : ℕ+ → ℝ) (ε : ℕ+ → ℕ) (x : ℝ) :
    glsEpsMap l r ε x =
      @dite ℝ (∃ n : ℕ+, x ∈ Set.Ioc (l n) (r n)) (Classical.propDecidable _)
        (fun h ↦ (ε (Classical.choose h) : ℝ)) (fun _ ↦ 0) := by
  rfl

/-- The Generalised Lüroth map `T_ε(x) = ε(x) S(x) + (1 - ε(x)) T(x)`. -/
noncomputable def glsMap (l r : ℕ+ → ℝ) (ε : ℕ+ → ℕ) (x : ℝ) : ℝ :=
  glsEpsMap l r ε x * glsMapS l r x + (1 - glsEpsMap l r ε x) * glsMapT l r x

/-- Function-level definitional unfolding of `Dynamics.glsMap`. -/
theorem glsMap_def (l r : ℕ+ → ℝ) (ε : ℕ+ → ℕ) :
    glsMap l r ε =
      fun x ↦ glsEpsMap l r ε x * glsMapS l r x + (1 - glsEpsMap l r ε x) * glsMapT l r x := by
  rfl

@[simp, grind =]
theorem glsMap_apply (l r : ℕ+ → ℝ) (ε : ℕ+ → ℕ) (x : ℝ) :
    glsMap l r ε x =
      glsEpsMap l r ε x * glsMapS l r x + (1 - glsEpsMap l r ε x) * glsMapT l r x := by
  rfl

private lemma choose_gls_interval_eq {l r : ℕ+ → ℝ} [IsGLSPartition l r] {n : ℕ+} {x : ℝ}
    (hx : x ∈ Set.Ioc (l n) (r n)) (h : ∃ k : ℕ+, x ∈ Set.Ioc (l k) (r k)) :
    Classical.choose h = n := by
  by_contra hne
  exact Set.disjoint_left.mp (IsGLSPartition.pairwiseDisjoint hne) (Classical.choose_spec h) hx

/-- On `(l n, r n]`, `glsMapT l r x` evaluates to `(x - l n) / (r n - l n)`. -/
theorem glsMapT_of_mem_Ioc {l r : ℕ+ → ℝ} [IsGLSPartition l r] {n : ℕ+} {x : ℝ}
    (hx : x ∈ Set.Ioc (l n) (r n)) :
    glsMapT l r x = (x - l n) / (r n - l n) := by
  have hex : ∃ k : ℕ+, x ∈ Set.Ioc (l k) (r k) := ⟨n, hx⟩
  simp only [glsMapT_def, hex, ↓reduceDIte, choose_gls_interval_eq hx hex]

/-- Outside `⋃ n : ℕ+, (l n, r n]`, `glsMapT l r x = 0`. -/
theorem glsMapT_of_notMem {l r : ℕ+ → ℝ} {x : ℝ} (hx : ∀ n : ℕ+, x ∉ Set.Ioc (l n) (r n)) :
    glsMapT l r x = 0 := by
  have hne : ¬ ∃ n : ℕ+, x ∈ Set.Ioc (l n) (r n) := fun ⟨n, hn⟩ ↦ hx n hn
  simp only [glsMapT_def, hne, ↓reduceDIte]

/-- On `(l n, r n]`, `glsMapS l r x` evaluates to `(r n - x) / (r n - l n)`. -/
theorem glsMapS_of_mem_Ioc {l r : ℕ+ → ℝ} [IsGLSPartition l r] {n : ℕ+} {x : ℝ}
    (hx : x ∈ Set.Ioc (l n) (r n)) :
    glsMapS l r x = (r n - x) / (r n - l n) := by
  have hex : ∃ k : ℕ+, x ∈ Set.Ioc (l k) (r k) := ⟨n, hx⟩
  simp only [glsMapS_def, hex, ↓reduceDIte, choose_gls_interval_eq hx hex]

/-- Outside `⋃ n : ℕ+, (l n, r n]`, `glsMapS l r x = 0`. -/
theorem glsMapS_of_notMem {l r : ℕ+ → ℝ} {x : ℝ} (hx : ∀ n : ℕ+, x ∉ Set.Ioc (l n) (r n)) :
    glsMapS l r x = 0 := by
  have hne : ¬ ∃ n : ℕ+, x ∈ Set.Ioc (l n) (r n) := fun ⟨n, hn⟩ ↦ hx n hn
  simp only [glsMapS_def, hne, ↓reduceDIte]

/-- On `(l n, r n]`, `glsEpsMap l r ε x` evaluates to `(ε n : ℝ)`. -/
theorem glsEpsMap_of_mem_Ioc {l r : ℕ+ → ℝ} [IsGLSPartition l r] (ε : ℕ+ → ℕ) {n : ℕ+} {x : ℝ}
    (hx : x ∈ Set.Ioc (l n) (r n)) :
    glsEpsMap l r ε x = (ε n : ℝ) := by
  have hex : ∃ k : ℕ+, x ∈ Set.Ioc (l k) (r k) := ⟨n, hx⟩
  simp only [glsEpsMap_def, hex, ↓reduceDIte, choose_gls_interval_eq hx hex]

/-- Outside `⋃ n : ℕ+, (l n, r n]`, `glsEpsMap l r ε x = 0`. -/
theorem glsEpsMap_of_notMem {l r : ℕ+ → ℝ} (ε : ℕ+ → ℕ) {x : ℝ}
    (hx : ∀ n : ℕ+, x ∉ Set.Ioc (l n) (r n)) :
    glsEpsMap l r ε x = 0 := by
  have hne : ¬ ∃ n : ℕ+, x ∈ Set.Ioc (l n) (r n) := fun ⟨n, hn⟩ ↦ hx n hn
  simp only [glsEpsMap_def, hne, ↓reduceDIte]

/-- The repaired Generalised Lüroth Series infinite IFS `glsIFS l r ε`, mapping `x ∈ [0, 1]` to
`-(r n - l n) * x + r n` if `ε n = 1` and `(r n - l n) * x + l n` otherwise. -/
def glsIFS (l r : ℕ+ → ℝ) (ε : ℕ+ → ℕ) (n : ℕ+) (x : ℝ) : ℝ :=
  if ε n = 1 then -(r n - l n) * x + r n else (r n - l n) * x + l n

/-- Function-level definitional unfolding of `Dynamics.glsIFS`. -/
theorem glsIFS_def (l r : ℕ+ → ℝ) (ε : ℕ+ → ℕ) (n : ℕ+) :
    glsIFS l r ε n =
      fun x ↦ if ε n = 1 then -(r n - l n) * x + r n else (r n - l n) * x + l n := by
  rfl

@[simp, grind =]
theorem glsIFS_apply (l r : ℕ+ → ℝ) (ε : ℕ+ → ℕ) (n : ℕ+) (x : ℝ) :
    glsIFS l r ε n x =
      if ε n = 1 then -(r n - l n) * x + r n else (r n - l n) * x + l n := by
  rfl

private lemma hasDerivWithinAt_glsIFS (l r : ℕ+ → ℝ) (ε : ℕ+ → ℕ) (n : ℕ+) (x : ℝ) :
    HasDerivWithinAt (glsIFS l r ε n)
      (if ε n = 1 then -(r n - l n) else r n - l n) (Set.Icc 0 1) x := by
  by_cases hε : ε n = 1
  · have hd := hasDerivWithinAt_affine (-(r n - l n)) (r n) (Set.Icc 0 1) x
    exact (hd.congr (fun y _ ↦ by simp [glsIFS_apply, hε])
      (by simp [glsIFS_apply, hε])).congr_deriv (by simp [hε])
  · have hd := hasDerivWithinAt_affine (r n - l n) (l n) (Set.Icc 0 1) x
    exact (hd.congr (fun y _ ↦ by simp [glsIFS_apply, hε])
      (by simp [glsIFS_apply, hε])).congr_deriv (by simp [hε])

private lemma abs_derivWithin_glsIFS {l r : ℕ+ → ℝ} [IsGLSPartition l r] (ε : ℕ+ → ℕ) (n : ℕ+)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |derivWithin (glsIFS l r ε n) (Set.Icc 0 1) x| = r n - l n := by
  rw [(hasDerivWithinAt_glsIFS l r ε n x).derivWithin (uniqueDiffOn_Icc_zero_one x hx)]
  have hlen : 0 < r n - l n := IsGLSPartition.length_pos n
  split_ifs
  · rw [abs_neg, abs_of_pos hlen]
  · exact abs_of_pos hlen

/-- Explicit one-step contraction bound (`m = 1`, `ρ = r 1 - l 1 ∈ (0, 1)`) for `Dynamics.glsIFS`
under `[IsGLSPartition l r]`. -/
theorem glsIFS_contraction {l r : ℕ+ → ℝ} [IsGLSPartition l r] (ε : ℕ+ → ℕ) :
    (r 1 - l 1) ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ (w : Fin 1 → ℕ+), ∀ x ∈ Set.Icc (0 : ℝ) 1,
        0 < |derivWithin (ifsWord (glsIFS l r ε) (List.ofFn w)) (Set.Icc 0 1) x| ∧
          |derivWithin (ifsWord (glsIFS l r ε) (List.ofFn w)) (Set.Icc 0 1) x| ≤ r 1 - l 1 := by
  refine ⟨IsGLSPartition.length_mem_Ioo 1, fun w x hx ↦ ?_⟩
  rw [list_ofFn_fin_one, ifsWord_singleton, abs_derivWithin_glsIFS ε (w 0) hx]
  exact ⟨IsGLSPartition.length_pos (w 0), IsGLSPartition.antitone_length (one_le : (1 : ℕ+) ≤ w 0)⟩

/-- For any GLS partition `l, r` and sequence `ε : ℕ+ → ℕ`, `Dynamics.glsIFS l r ε` forms an
infinite iterated function system on `[0, 1]`. -/
theorem isInfiniteIFS_glsIFS {l r : ℕ+ → ℝ} [IsGLSPartition l r] (ε : ℕ+ → ℕ) :
    IsInfiniteIFS (glsIFS l r ε) := by
  obtain ⟨hρ, hcontr⟩ := glsIFS_contraction (l := l) (r := r) ε
  refine isInfiniteIFS_iff.mpr ⟨fun n x hx ↦ ?_, fun n ↦ ?_, ⟨1, r 1 - l 1, hρ.1, hρ.2, hcontr⟩, ?_⟩
  · obtain ⟨hln, hlt, hrn⟩ := IsGLSPartition.bounds (l := l) (r := r) n
    rw [glsIFS_apply]
    split_ifs
    · exact ⟨by nlinarith [hx.2], by nlinarith [hx.1]⟩
    · exact ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  · rw [glsIFS_def]
    by_cases hε : ε n = 1
    · simp only [hε, ↓reduceIte]
      exact (contDiffOn_const.mul contDiffOn_id).add contDiffOn_const
    · simp only [hε, ↓reduceIte]
      exact (contDiffOn_const.mul contDiffOn_id).add contDiffOn_const
  · intro i j hij
    have hsub : ∀ k : ℕ+, glsIFS l r ε k '' Set.Ioo 0 1 ⊆ Set.Ioc (l k) (r k) := by
      rintro k _ ⟨x, ⟨hx0, hx1⟩, rfl⟩
      have hlen : 0 < r k - l k := IsGLSPartition.length_pos k
      rw [glsIFS_apply]
      split_ifs
      · exact ⟨by nlinarith, by nlinarith⟩
      · exact ⟨by nlinarith, by nlinarith⟩
    exact Disjoint.mono (hsub i) (hsub j) (IsGLSPartition.pairwiseDisjoint hij)

/-- Instance equipping `Dynamics.glsIFS l r ε` with `Dynamics.IsInfiniteIFS`. -/
instance instIsInfiniteIFSGlsIFS {l r : ℕ+ → ℝ} [IsGLSPartition l r] (ε : ℕ+ → ℕ) :
    IsInfiniteIFS (glsIFS l r ε) :=
  isInfiniteIFS_glsIFS ε

private lemma glsIFS_affine {l r : ℕ+ → ℝ} [IsGLSPartition l r] (ε : ℕ+ → ℕ) (n : ℕ+) :
    ∃ a b : ℝ, a ≠ 0 ∧ ∀ x ∈ Set.Icc (0 : ℝ) 1, glsIFS l r ε n x = a * x + b := by
  have hlen : r n - l n ≠ 0 := (IsGLSPartition.length_pos (l := l) (r := r) n).ne'
  by_cases hε : ε n = 1
  · exact ⟨-(r n - l n), r n, neg_ne_zero.mpr hlen, fun x _ ↦ by simp [glsIFS_apply, hε]⟩
  · exact ⟨r n - l n, l n, hlen, fun x _ ↦ by simp [glsIFS_apply, hε]⟩

/-- Explicit distortion constant `κ = 1` for `Dynamics.glsIFS l r ε` across all finite words and
`x, y ∈ [0, 1]`. -/
theorem glsIFS_bdp_one {l r : ℕ+ → ℝ} [IsGLSPartition l r] (ε : ℕ+ → ℕ) (w : List ℕ+)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |derivWithin (ifsWord (glsIFS l r ε) w) (Set.Icc 0 1) x| ≤
      1 * |derivWithin (ifsWord (glsIFS l r ε) w) (Set.Icc 0 1) y| := by
  obtain ⟨c, -, hdc⟩ := exists_hasDerivWithinAt_ifsWord_of_affine
    (isInfiniteIFS_iff.mp (isInfiniteIFS_glsIFS (l := l) (r := r) ε)).1
    (glsIFS_affine (l := l) (r := r) ε) w
  rw [(hdc x hx).derivWithin (uniqueDiffOn_Icc_zero_one x hx),
    (hdc y hy).derivWithin (uniqueDiffOn_Icc_zero_one y hy), one_mul]

/-- For any GLS partition `l, r` and sequence `ε : ℕ+ → ℕ`, `Dynamics.glsIFS l r ε` satisfies the
Bounded Distortion Property on `[0, 1]`. -/
theorem isBoundedDistortionIFS_glsIFS {l r : ℕ+ → ℝ} [IsGLSPartition l r] (ε : ℕ+ → ℕ) :
    IsBoundedDistortionIFS (glsIFS l r ε) :=
  isBoundedDistortionIFS_of_affine (glsIFS_affine (l := l) (r := r) ε)

/-- Instance equipping `Dynamics.glsIFS l r ε` with `Dynamics.IsBoundedDistortionIFS`. -/
instance instIsBoundedDistortionIFSGlsIFS {l r : ℕ+ → ℝ} [IsGLSPartition l r] (ε : ℕ+ → ℕ) :
    IsBoundedDistortionIFS (glsIFS l r ε) :=
  isBoundedDistortionIFS_glsIFS ε

/-- For any GLS partition `l, r` and sequence `ε : ℕ+ → ℕ`, `Dynamics.glsIFS l r ε` is `ξ`-regular
with weights `ξ n = 1 / (r n - l n)`. -/
theorem isXiRegularIFS_glsIFS {l r : ℕ+ → ℝ} [IsGLSPartition l r] (ε : ℕ+ → ℕ) :
    IsXiRegularIFS (glsIFS l r ε) (fun n : ℕ+ ↦ 1 / (r n - l n)) := by
  refine isXiRegularIFS_of_pinch (c₁ := 1) (c₂ := 1) zero_lt_one zero_lt_one (fun n ↦ ?_)
    (fun n x hx ↦ ?_)
  · obtain ⟨hpos, hlt1⟩ := IsGLSPartition.length_mem_Ioo (l := l) (r := r) n
    exact one_le_one_div hpos hlt1.le
  · rw [abs_derivWithin_glsIFS ε n hx, one_div_one_div]
    exact ⟨le_rfl, le_rfl⟩

/-- Instance equipping `Dynamics.glsIFS l r ε` with
`Dynamics.IsXiRegularIFS _ (fun n ↦ 1 / (r n - l n))`. -/
instance instIsXiRegularIFSGlsIFS {l r : ℕ+ → ℝ} [IsGLSPartition l r] (ε : ℕ+ → ℕ) :
    IsXiRegularIFS (glsIFS l r ε) (fun n : ℕ+ ↦ 1 / (r n - l n)) :=
  isXiRegularIFS_glsIFS ε

/-- Right-inverse property `glsMap l r ε (glsIFS l r ε n x) = x` on `(0, 1)` for any `{0, 1}`-valued
orientation sequence `ε`. -/
theorem glsMap_glsIFS {l r : ℕ+ → ℝ} [IsGLSPartition l r] {ε : ℕ+ → ℕ}
    (hε : ∀ n : ℕ+, ε n = 0 ∨ ε n = 1) (n : ℕ+) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    glsMap l r ε (glsIFS l r ε n x) = x := by
  have hlen : 0 < r n - l n := IsGLSPartition.length_pos n
  rcases hε n with h0 | h1
  · set y : ℝ := glsIFS l r ε n x
    have hy_eq : y = (r n - l n) * x + l n := by simp [y, glsIFS_apply, h0]
    have hy_mem : y ∈ Set.Ioc (l n) (r n) := ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
    rw [glsMap_apply, glsEpsMap_of_mem_Ioc ε hy_mem, glsMapT_of_mem_Ioc hy_mem, h0, Nat.cast_zero,
      zero_mul, sub_zero, one_mul, zero_add, hy_eq, add_sub_cancel_right,
      mul_div_cancel_left₀ x hlen.ne']
  · set y : ℝ := glsIFS l r ε n x
    have hy_eq : y = -(r n - l n) * x + r n := by simp [y, glsIFS_apply, h1]
    have hy_mem : y ∈ Set.Ioc (l n) (r n) := ⟨by nlinarith [hx.2], by nlinarith [hx.1]⟩
    rw [glsMap_apply, glsEpsMap_of_mem_Ioc ε hy_mem, glsMapS_of_mem_Ioc hy_mem, h1, Nat.cast_one,
      one_mul, sub_self, zero_mul, add_zero, hy_eq]
    field_simp [hlen.ne']
    ring

/-- Left endpoints `dyadicGLSL n = (1 / 2) ^ n` of the dyadic GLS partition on `[0, 1]`. -/
noncomputable def dyadicGLSL (n : ℕ+) : ℝ :=
  (1 / 2 : ℝ) ^ (n : ℕ)

/-- Function-level definitional unfolding of `Dynamics.dyadicGLSL`. -/
theorem dyadicGLSL_def : dyadicGLSL = fun n : ℕ+ ↦ (1 / 2 : ℝ) ^ (n : ℕ) := by
  rfl

@[simp, grind =]
theorem dyadicGLSL_apply (n : ℕ+) : dyadicGLSL n = (1 / 2 : ℝ) ^ (n : ℕ) := by
  rfl

/-- Right endpoints `dyadicGLSR n = (1 / 2) ^ (n - 1)` of the dyadic GLS partition on `[0, 1]`. -/
noncomputable def dyadicGLSR (n : ℕ+) : ℝ :=
  (1 / 2 : ℝ) ^ ((n : ℕ) - 1)

/-- Function-level definitional unfolding of `Dynamics.dyadicGLSR`. -/
theorem dyadicGLSR_def : dyadicGLSR = fun n : ℕ+ ↦ (1 / 2 : ℝ) ^ ((n : ℕ) - 1) := by
  rfl

@[simp, grind =]
theorem dyadicGLSR_apply (n : ℕ+) : dyadicGLSR n = (1 / 2 : ℝ) ^ ((n : ℕ) - 1) := by
  rfl

/-- Each dyadic GLS interval `(2⁻ⁿ, 2⁻ⁿ⁺¹]` has length `(1 / 2) ^ n`. -/
theorem dyadicGLSR_sub_dyadicGLSL (n : ℕ+) :
    dyadicGLSR n - dyadicGLSL n = (1 / 2 : ℝ) ^ (n : ℕ) := by
  rw [dyadicGLSR_apply, dyadicGLSL_apply]
  have hn : (n : ℕ) = ((n : ℕ) - 1) + 1 := (Nat.sub_add_cancel n.pos).symm
  conv_rhs => rw [hn, pow_succ]
  conv_lhs => rw [hn, pow_succ, Nat.add_sub_cancel]
  ring

/-- The dyadic intervals `{(2⁻ⁿ, 2⁻ⁿ⁺¹] : n ∈ ℕ+}` form a GLS partition of `[0, 1]`. -/
instance instIsGLSPartitionDyadic : IsGLSPartition dyadicGLSL dyadicGLSR := by
  refine isGLSPartition_iff.mpr ⟨fun n ↦ ?_, fun i j hij ↦ ?_, ?_, fun i j hij ↦ ?_⟩
  · have hdiff := dyadicGLSR_sub_dyadicGLSL n
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n : ℕ) := by positivity
    refine ⟨by rw [dyadicGLSL_apply]; positivity, by linarith, ?_⟩
    rw [dyadicGLSR_apply]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  · dsimp only
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hle_nat : (i : ℕ) ≤ (j : ℕ) - 1 := by
        have : (i : ℕ) + 1 ≤ (j : ℕ) := hlt
        omega
      have hpow : dyadicGLSR j ≤ dyadicGLSL i := by
        rw [dyadicGLSR_apply, dyadicGLSL_apply]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hle_nat
      linarith [hxi.1, hxj.2]
    · exact hij rfl
    · have hle_nat : (j : ℕ) ≤ (i : ℕ) - 1 := by
        have : (j : ℕ) + 1 ≤ (i : ℕ) := hgt
        omega
      have hpow : dyadicGLSR i ≤ dyadicGLSL j := by
        rw [dyadicGLSR_apply, dyadicGLSL_apply]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hle_nat
      linarith [hxj.1, hxi.2]
  · simp_rw [dyadicGLSR_sub_dyadicGLSL]
    rw [← Equiv.pnatEquivNat.symm.hasSum_iff]
    have hgeom : HasSum (fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k)
        ((1 / 2 : ℝ) * (1 - 1 / 2)⁻¹) :=
      (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (1 / 2)
    have hval : (1 / 2 : ℝ) * (1 - 1 / 2)⁻¹ = 1 := by norm_num
    rw [hval] at hgeom
    refine hgeom.congr_fun fun k ↦ ?_
    change (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k
    rw [pow_succ']
  · dsimp only
    rw [dyadicGLSR_sub_dyadicGLSL, dyadicGLSR_sub_dyadicGLSL]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hij

/-- For every orientation sequence `ε : ℕ+ → ℕ` and every exponent `d : ℝ`, the dyadic GLS system
`glsIFS dyadicGLSL dyadicGLSR ε` is `ξ`-regular (`instIsXiRegularIFSGlsIFS`) but NOT `d`-decaying
(`¬ IsDecayIFS (glsIFS dyadicGLSL dyadicGLSR ε) d`). -/
theorem not_isDecayIFS_dyadicGLS (ε : ℕ+ → ℕ) (d : ℝ) :
    ¬ IsDecayIFS (glsIFS dyadicGLSL dyadicGLSR ε) d := by
  intro hdec
  obtain ⟨-, -, hreg⟩ := isXiRegularIFS_iff.mp (isDecayIFS_iff.mp hdec)
  obtain ⟨c₁, hc₁, _, _, hbd⟩ := hreg 1 zero_lt_one
  let k : ℕ := ⌈max 0 (2 * d)⌉₊
  have hlim : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) ^ k / (2 : ℝ) ^ m) Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt k one_lt_two
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hc₁))
  let n : ℕ+ := ⟨max 1 N, by positivity⟩
  have hlt : ((n : ℕ) : ℝ) ^ k / (2 : ℝ) ^ (n : ℕ) < c₁ := hN (n : ℕ) (le_max_right 1 N)
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hlo := (hbd n 0 h0_mem).1
  rw [abs_derivWithin_glsIFS ε n h0_mem, dyadicGLSR_sub_dyadicGLSL, one_div_pow] at hlo
  have hrpow_mul : ((((n : ℕ) : ℝ) ^ d) ^ (1 + (1 : ℝ))) = ((n : ℕ) : ℝ) ^ (2 * d) := by
    rw [← Real.rpow_mul (Nat.cast_nonneg _), show d * (1 + (1 : ℝ)) = 2 * d by ring]
  rw [hrpow_mul] at hlo
  have hn1 := one_le_cast_pnat n
  have hk_ge : 2 * d ≤ (k : ℝ) := (le_max_right 0 (2 * d)).trans (Nat.le_ceil _)
  have hrpow_le : ((n : ℕ) : ℝ) ^ (2 * d) ≤ ((n : ℕ) : ℝ) ^ k := by
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hn1 hk_ge
  have hrpow_pos : (0 : ℝ) < ((n : ℕ) : ℝ) ^ (2 * d) := Real.rpow_pos_of_pos (by positivity) _
  have hpow2_pos : (0 : ℝ) < (2 : ℝ) ^ (n : ℕ) := by positivity
  have hge : c₁ ≤ ((n : ℕ) : ℝ) ^ (2 * d) / (2 : ℝ) ^ (n : ℕ) := by
    have hmul := (div_le_div_iff₀ hrpow_pos hpow2_pos).mp hlo
    exact (le_div_iff₀ hpow2_pos).mpr (by linarith)
  have hle_k : ((n : ℕ) : ℝ) ^ (2 * d) / (2 : ℝ) ^ (n : ℕ) ≤
      ((n : ℕ) : ℝ) ^ k / (2 : ℝ) ^ (n : ℕ) := by gcongr
  linarith

end GeneralisedLurothSeries

end Dynamics
