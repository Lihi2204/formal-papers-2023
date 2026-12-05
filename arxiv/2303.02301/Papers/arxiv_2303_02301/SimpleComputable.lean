module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alec Fox, Isaac Goldbring, Bradd Hart,
   "Locally universal C*-algebras with computable presentations", arXiv:2303.02301,
   https://arxiv.org/abs/2303.02301, DOI: https://doi.org/10.1016/j.jfa.2024.110652. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02301.FoxUpperNorm
public import PaperLib.Analysis.CStarAlgebra.CuntzSimplicity

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Fact 1: Computable Presentations of Simple c.e.-Presented C*-Algebras

This module proves Fact 1 (`\label{alec}`, `main.tex:259–261`) and its immediate consequence that
the standard presentation of the Cuntz algebra `𝒪_2` is computable (`main.tex:263`) of Fox,
Goldbring, and Hart, *Locally universal C\*-algebras with computable presentations*
(`arXiv:2303.02301`) under standard Lean axioms.

## Main results

* `Papers.arxiv_2303_02301.isComputablePresentation_of_isSimpleCStarAlgebra`: Fact 1
  (`\label{alec}`, `main.tex:259–261`): if `E.Algebra` is a simple unital C\*-algebra, then its
  c.e. presentation `E.toPresentation` is computable.
* `Papers.arxiv_2303_02301.cuntzFiniteCEPresentation` and
  `Papers.arxiv_2303_02301.isComputablePresentation_cuntzAlgebra_two`: the standard finitely c.e.
  presentation of `𝒪_2` is computable (`main.tex:263`).
-/

public section

namespace Papers.arxiv_2303_02301

open Filter Topology PaperLib PaperLib.CStarAlgebra

section UnivariateRationalPolynomials

/-- Evaluate a univariate rational polynomial `coeffs : List RatCode` (`c₀ + c₁ t + c₂ t² + ...`)
at `t : ℝ`. -/
def evalUniRatReal (coeffs : List RatCode) (t : ℝ) : ℝ :=
  coeffs.foldr (fun c acc ↦ (c.val : ℝ) + t * acc) 0

@[simp] private lemma evalUniRatReal_nil : evalUniRatReal [] = fun _ ↦ 0 := rfl

@[simp] private lemma evalUniRatReal_cons (c : RatCode) (tl : List RatCode) :
    evalUniRatReal (c :: tl) = fun t ↦ (c.val : ℝ) + t * evalUniRatReal tl t := rfl

@[simp] private lemma evalUniRatReal_nil_apply (t : ℝ) : evalUniRatReal [] t = 0 := rfl

@[simp] private lemma evalUniRatReal_cons_apply (c : RatCode) (tl : List RatCode) (t : ℝ) :
    evalUniRatReal (c :: tl) t = (c.val : ℝ) + t * evalUniRatReal tl t := rfl

@[simp]
theorem evalUniRatCode_coe (coeffs : List RatCode) (t : RatCode) :
    ((evalUniRatCode coeffs t).val : ℝ) = evalUniRatReal coeffs (t.val : ℝ) := by
  induction coeffs with
  | nil => simp
  | cons hd tl ih => simp [← ih, Rat.cast_add, Rat.cast_mul]

/-- Evaluate `coeffs : List RatCode` at a `RatStarPoly ℕ` argument `h`. -/
def evalUniRatStarPoly (coeffs : List RatCode) (h : RatStarPoly ℕ) : RatStarPoly ℕ :=
  coeffs.foldr
    (fun c acc ↦ RatStarPoly.add (RatStarPoly.const ⟨c.val, 0⟩) (RatStarPoly.mul h acc))
    (RatStarPoly.zero ℕ)

@[simp] private lemma evalUniRatStarPoly_nil (h : RatStarPoly ℕ) :
    evalUniRatStarPoly [] h = RatStarPoly.zero ℕ := rfl

@[simp] private lemma evalUniRatStarPoly_cons (c : RatCode) (tl : List RatCode)
    (h : RatStarPoly ℕ) :
    evalUniRatStarPoly (c :: tl) h =
      RatStarPoly.add (RatStarPoly.const ⟨c.val, 0⟩)
        (RatStarPoly.mul h (evalUniRatStarPoly tl h)) := rfl

private lemma continuous_evalUniRatReal (L : List RatCode) :
    Continuous (evalUniRatReal L) := by
  induction L with
  | nil => rw [evalUniRatReal_nil]; exact continuous_const
  | cons c tl ih =>
    rw [evalUniRatReal_cons]
    exact continuous_const.add (continuous_id.mul ih)

/-- Agreement between `evalUniRatStarPoly` and continuous functional calculus `cfc` on a
self-adjoint element `h = hPoly.eval g` in a unital C*-algebra. -/
theorem eval_evalUniRatStarPoly_eq_cfc {A : Type*} [CStarAlgebra A] (g : ℕ → A)
    (coeffs : List RatCode) (hPoly : RatStarPoly ℕ)
    (hsa : IsSelfAdjoint (hPoly.eval g)) :
    (evalUniRatStarPoly coeffs hPoly).eval g =
      cfc (evalUniRatReal coeffs) (hPoly.eval g) := by
  have hcont : ∀ L : List RatCode, Continuous (evalUniRatReal L) := continuous_evalUniRatReal
  induction coeffs with
  | nil =>
    rw [evalUniRatStarPoly_nil, evalUniRatReal_nil, RatStarPoly.eval_zero,
      cfc_const_zero ℝ (hPoly.eval g)]
  | cons c tl ih =>
    rw [evalUniRatStarPoly_cons, evalUniRatReal_cons, RatStarPoly.eval_add,
      RatStarPoly.eval_const, RatStarPoly.eval_mul, ih]
    have hc_coe : GaussianRat.toComplex ⟨c.val, 0⟩ = ((c.val : ℝ) : ℂ) := by simp
    rw [hc_coe]
    -- Use `cfc_const_add` and `cfc_mul`:
    have hmul_id : (fun t : ℝ ↦ t * evalUniRatReal tl t) =
        fun t : ℝ ↦ id t * evalUniRatReal tl t := rfl
    rw [cfc_const_add (c.val : ℝ) (fun t : ℝ ↦ t * evalUniRatReal tl t) (hPoly.eval g)
      (continuousOn_id.mul (hcont tl).continuousOn) hsa, hmul_id,
      cfc_mul id (evalUniRatReal tl) (hPoly.eval g) continuousOn_id (hcont tl).continuousOn,
      cfc_id ℝ (hPoly.eval g) hsa]
    congr 1
    rw [Complex.coe_smul, Algebra.algebraMap_eq_smul_one]

private lemma evalUniRatReal_eq_sum_zipIdx (coeffs : List RatCode) (t : ℝ) :
    evalUniRatReal coeffs t =
      ((coeffs.zipIdx).map fun (c, d) ↦ (c.val : ℝ) * t ^ d).sum := by
  suffices ∀ (L : List RatCode) (k : ℕ),
      t ^ k * evalUniRatReal L t =
        ((L.zipIdx k).map fun (c, d) ↦ (c.val : ℝ) * t ^ d).sum by
    simpa using this coeffs 0
  intro L
  induction L with
  | nil => intro k; simp
  | cons c tl ih =>
    intro k
    rw [evalUniRatReal_cons_apply, mul_add, ← mul_assoc, mul_comm (t ^ k) t, ← pow_succ',
      ih (k + 1), mul_comm (t ^ k)]
    rfl

private lemma abs_evalUniRatReal_sub_le (coeffs : List RatCode) {R : RatCode}
    (hR : 0 ≤ R.val) {t s : ℝ} (ht : t ∈ Set.Icc 0 (R.val : ℝ))
    (hs : s ∈ Set.Icc 0 (R.val : ℝ)) :
    |evalUniRatReal coeffs t - evalUniRatReal coeffs s| ≤
      ((uniRatLipBound coeffs R).val : ℝ) * |t - s| := by
  have hpow_lip : ∀ d : ℕ, |t ^ d - s ^ d| ≤ (if d = 0 then (0 : ℝ) else
      (d : ℝ) * (R.val : ℝ) ^ (d - 1)) * |t - s| := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      by_cases hd0 : d = 0
      · subst hd0; simp
      · rw [ite_eq_right (Nat.succ_ne_zero d), Nat.add_sub_cancel]
        rw [ite_eq_right hd0] at ih
        have hsplit : t ^ (d + 1) - s ^ (d + 1) = (t - s) * s ^ d + t * (t ^ d - s ^ d) := by
          ring
        rw [hsplit]
        have hs_pow : |s ^ d| ≤ (R.val : ℝ) ^ d := by
          rw [abs_of_nonneg (pow_nonneg hs.1 d)]
          exact pow_le_pow_left₀ hs.1 hs.2 d
        have ht_abs : |t| ≤ (R.val : ℝ) := by rw [abs_of_nonneg ht.1]; exact ht.2
        have hpow_step : (R.val : ℝ) * (R.val : ℝ) ^ (d - 1) = (R.val : ℝ) ^ d := by
          rw [← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hd0)]
        calc
          |(t - s) * s ^ d + t * (t ^ d - s ^ d)|
              ≤ |t - s| * |s ^ d| + |t| * |t ^ d - s ^ d| :=
                (abs_add_le _ _).trans (add_le_add (abs_mul _ _).le (abs_mul _ _).le)
          _ ≤ |t - s| * (R.val : ℝ) ^ d +
                (R.val : ℝ) * ((d : ℝ) * (R.val : ℝ) ^ (d - 1) * |t - s|) :=
            add_le_add (mul_le_mul_of_nonneg_left hs_pow (abs_nonneg _))
              (mul_le_mul ht_abs ih (abs_nonneg _) (by exact_mod_cast hR))
          _ = ((d + 1 : ℕ) : ℝ) * (R.val : ℝ) ^ d * |t - s| := by
            push_cast
            linear_combination ((d : ℝ) * |t - s|) * hpow_step
  rw [evalUniRatReal_eq_sum_zipIdx, evalUniRatReal_eq_sum_zipIdx, uniRatLipBound_val]
  generalize coeffs.zipIdx = Z
  induction Z with
  | nil => simp
  | cons cd tl ih =>
    rcases cd with ⟨c, d⟩
    simp only [List.map_cons, List.sum_cons, Rat.cast_add, add_mul]
    have hsplit : ((c.val : ℝ) * t ^ d + (tl.map fun x ↦ (x.1.val : ℝ) * t ^ x.2).sum) -
        ((c.val : ℝ) * s ^ d + (tl.map fun x ↦ (x.1.val : ℝ) * s ^ x.2).sum) =
        (c.val : ℝ) * (t ^ d - s ^ d) +
          ((tl.map fun x ↦ (x.1.val : ℝ) * t ^ x.2).sum -
            (tl.map fun x ↦ (x.1.val : ℝ) * s ^ x.2).sum) := by ring
    rw [hsplit]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    rw [abs_mul]
    by_cases hd0 : d = 0
    · subst hd0; simp
    · rw [ite_eq_right hd0]
      have h1 := hpow_lip d
      rw [ite_eq_right hd0] at h1
      calc
        |(c.val : ℝ)| * |t ^ d - s ^ d|
            ≤ |(c.val : ℝ)| * ((d : ℝ) * (R.val : ℝ) ^ (d - 1) * |t - s|) :=
              mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = ((((d : ℚ) * |c.val| * R.val ^ (d - 1) : ℚ) : ℝ)) * |t - s| := by
          push_cast; ring

/-- Soundness of `certUniSupBound`: bounds `|evalUniRatReal coeffs t|` for all `t ∈ [0, R]`. -/
theorem abs_evalUniRatReal_le_certUniSupBound (coeffs : List RatCode) {R : RatCode}
    (hR : 0 ≤ R.val) (N : ℕ) {t : ℝ} (ht : t ∈ Set.Icc 0 (R.val : ℝ)) :
    |evalUniRatReal coeffs t| ≤ ((certUniSupBound coeffs R N).val : ℝ) := by
  let Npos : ℕ := N + 1
  have hNpos_r : (0 : ℝ) < (Npos : ℝ) := by positivity
  have hR_r : (0 : ℝ) ≤ (R.val : ℝ) := by exact_mod_cast hR
  -- Pick `m ∈ {0, ..., Npos}` such that `|t - m * R / Npos| ≤ R / Npos`:
  obtain ⟨m, hm_le, hdist_m⟩ :
      ∃ m ≤ Npos, |t - ((m : ℝ) * (R.val : ℝ) / (Npos : ℝ))| ≤ (R.val : ℝ) / (Npos : ℝ) := by
    by_cases hR0 : (R.val : ℝ) = 0
    · refine ⟨0, Nat.zero_le _, ?_⟩
      have ht0 : t = 0 := le_antisymm (hR0 ▸ ht.2) ht.1
      simp [ht0, hR0]
    · have hR_pos : 0 < (R.val : ℝ) := lt_of_le_of_ne hR_r (Ne.symm hR0)
      let k := Nat.floor (t * (Npos : ℝ) / (R.val : ℝ))
      have hk_nn : 0 ≤ t * (Npos : ℝ) / (R.val : ℝ) :=
        div_nonneg (mul_nonneg ht.1 hNpos_r.le) hR_pos.le
      have hk_le_real : (k : ℝ) ≤ t * (Npos : ℝ) / (R.val : ℝ) := Nat.floor_le hk_nn
      have hk_lt_real : t * (Npos : ℝ) / (R.val : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      have hk_le_N : k ≤ Npos := by
        have h1 : (k : ℝ) ≤ (Npos : ℝ) :=
          hk_le_real.trans ((div_le_iff₀ hR_pos).mpr
            (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left ht.2 hNpos_r.le))
        exact_mod_cast h1
      refine ⟨k, hk_le_N, ?_⟩
      have hlo : (k : ℝ) * (R.val : ℝ) / (Npos : ℝ) ≤ t := by
        rw [div_le_iff₀ hNpos_r]
        have := (le_div_iff₀ hR_pos).mp hk_le_real
        linarith
      have hhi : t ≤ ((k : ℝ) + 1) * (R.val : ℝ) / (Npos : ℝ) := by
        rw [le_div_iff₀ hNpos_r]
        have := (div_lt_iff₀ hR_pos).mp hk_lt_real
        linarith
      rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
      linarith [show ((k : ℝ) + 1) * (R.val : ℝ) / (Npos : ℝ) -
        (k : ℝ) * (R.val : ℝ) / (Npos : ℝ) = (R.val : ℝ) / (Npos : ℝ) by ring]
  let sm : RatCode := ⟨(m : ℚ) * R.val / (Npos : ℚ)⟩
  have hsm_mem : (sm.val : ℝ) ∈ Set.Icc 0 (R.val : ℝ) := by
    dsimp [sm]
    push_cast
    refine ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg m) hR_r) hNpos_r.le, ?_⟩
    rw [div_le_iff₀ hNpos_r]
    have hm_r : (m : ℝ) ≤ (Npos : ℝ) := Nat.cast_le.mpr hm_le
    nlinarith
  have hgrid_le : |evalUniRatReal coeffs (sm.val : ℝ)| ≤
      ((((List.range (Npos + 1)).map fun (j : ℕ) ↦
        |(evalUniRatCode coeffs ⟨(j : ℚ) * R.val / (Npos : ℚ)⟩).val|).foldr max 0 : ℚ) : ℝ) := by
    rw [← evalUniRatCode_coe, ← Rat.cast_abs]
    exact_mod_cast (by
      have hmem_m : |(evalUniRatCode coeffs sm).val| ∈
          (List.range (Npos + 1)).map fun (j : ℕ) ↦
            |(evalUniRatCode coeffs ⟨(j : ℚ) * R.val / (Npos : ℚ)⟩).val| :=
        List.mem_map.mpr ⟨m, List.mem_range.mpr (Nat.lt_succ_of_le hm_le), rfl⟩
      generalize (List.range (Npos + 1)).map
        (fun (j : ℕ) ↦ |(evalUniRatCode coeffs ⟨(j : ℚ) * R.val / (Npos : ℚ)⟩).val|) = L at hmem_m
      induction L with
      | nil => simp at hmem_m
      | cons hd tl ih =>
        rcases List.mem_cons.mp hmem_m with rfl | htl
        · exact le_max_left _ _
        · exact (ih htl).trans (le_max_right _ _))
  have hlip_nn : 0 ≤ ((uniRatLipBound coeffs R).val : ℝ) := by
    rw [uniRatLipBound_val]
    generalize coeffs.zipIdx = Z
    induction Z with
    | nil => simp
    | cons cd tl ih =>
      simp only [List.map_cons, List.sum_cons, Rat.cast_add]
      refine add_nonneg ?_ ih
      by_cases hd0 : cd.2 = 0
      · simp [hd0]
      · rw [ite_eq_right hd0]
        have hq : (0 : ℚ) ≤ (cd.2 : ℚ) * |cd.1.val| * R.val ^ (cd.2 - 1) := by positivity
        exact_mod_cast hq
  calc
    |evalUniRatReal coeffs t|
        = |(evalUniRatReal coeffs t - evalUniRatReal coeffs (sm.val : ℝ)) +
            evalUniRatReal coeffs (sm.val : ℝ)| := by ring_nf
    _ ≤ |evalUniRatReal coeffs t - evalUniRatReal coeffs (sm.val : ℝ)| +
          |evalUniRatReal coeffs (sm.val : ℝ)| := abs_add_le _ _
    _ ≤ ((uniRatLipBound coeffs R).val : ℝ) * |t - (sm.val : ℝ)| +
          ((((List.range (Npos + 1)).map fun (j : ℕ) ↦
            |(evalUniRatCode coeffs ⟨(j : ℚ) * R.val / (Npos : ℚ)⟩).val|).foldr max 0 : ℚ) : ℝ) :=
      add_le_add (abs_evalUniRatReal_sub_le coeffs hR ht hsm_mem) hgrid_le
    _ ≤ ((uniRatLipBound coeffs R).val : ℝ) * ((R.val : ℝ) / (Npos : ℝ)) +
          ((((List.range (Npos + 1)).map fun (j : ℕ) ↦
            |(evalUniRatCode coeffs ⟨(j : ℚ) * R.val / (Npos : ℚ)⟩).val|).foldr max 0 : ℚ) : ℝ)
              := by
      gcongr
      simpa [sm] using hdist_m
    _ = ((certUniSupBound coeffs R N).val : ℝ) := by
      rw [certUniSupBound_val]
      dsimp [Npos]
      push_cast; ring

/-- Completeness of `certUniSupBound`: if `|evalUniRatReal coeffs t| < η` for all `t ∈ [0, R]`, then
for sufficiently large `N`, `(certUniSupBound coeffs R N).val < η`. -/
theorem exists_certUniSupBound_lt (coeffs : List RatCode) {R : RatCode} (hR : 0 ≤ R.val)
    {η : ℝ} (_hη : 0 < η)
    (hsup : ∀ t ∈ Set.Icc 0 (R.val : ℝ), |evalUniRatReal coeffs t| < η) :
    ∃ N : ℕ, ((certUniSupBound coeffs R N).val : ℝ) < η := by
  have hR_r : (0 : ℝ) ≤ (R.val : ℝ) := by exact_mod_cast hR
  -- Compactness of `[0, R]` gives a uniform gap `M₀ < η` on `[0, R]`:
  have hcont : Continuous (fun t : ℝ ↦ |evalUniRatReal coeffs t|) := by
    have hcont_L : ∀ L : List RatCode, Continuous (evalUniRatReal L) := by
      intro L
      induction L with
      | nil => rw [evalUniRatReal_nil]; exact continuous_const
      | cons c tl ih =>
        rw [evalUniRatReal_cons]; exact continuous_const.add (continuous_id.mul ih)
    exact continuous_abs.comp (hcont_L coeffs)
  have hne_Icc : (Set.Icc (0 : ℝ) (R.val : ℝ)).Nonempty := ⟨0, le_rfl, hR_r⟩
  obtain ⟨t_max, ht_max_mem, ht_max_ge⟩ :=
    isCompact_Icc.exists_isMaxOn hne_Icc hcont.continuousOn
  let M₀ : ℝ := |evalUniRatReal coeffs t_max|
  have hM₀_lt : M₀ < η := hsup t_max ht_max_mem
  have hM₀_nn : 0 ≤ M₀ := abs_nonneg _
  let L_r : ℝ := ((uniRatLipBound coeffs R).val : ℝ)
  obtain ⟨N, hN⟩ := exists_nat_gt ((L_r * (R.val : ℝ) + 1) / (η - M₀))
  refine ⟨N, ?_⟩
  let Npos : ℕ := N + 1
  have hNpos_r : (0 : ℝ) < (Npos : ℝ) := by positivity
  have hgrid_le_M₀ :
      ((((List.range (Npos + 1)).map fun (j : ℕ) ↦
        |(evalUniRatCode coeffs ⟨(j : ℚ) * R.val / (Npos : ℚ)⟩).val|).foldr max 0 : ℚ) : ℝ) ≤
          M₀ := by
    have hmem_le : ∀ j ∈ List.range (Npos + 1),
        ((|(evalUniRatCode coeffs ⟨(j : ℚ) * R.val / (Npos : ℚ)⟩).val| : ℚ) : ℝ) ≤ M₀ := by
      intro j hj
      have hj_le : (j : ℝ) ≤ (Npos : ℝ) :=
        Nat.cast_le.mpr (Nat.le_of_lt_succ (List.mem_range.mp hj))
      let sj : RatCode := ⟨(j : ℚ) * R.val / (Npos : ℚ)⟩
      have hsj_mem : (sj.val : ℝ) ∈ Set.Icc 0 (R.val : ℝ) := by
        dsimp [sj]; push_cast
        refine ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg j) hR_r) hNpos_r.le, ?_⟩
        rw [div_le_iff₀ hNpos_r]; nlinarith
      simp only [Rat.cast_abs, evalUniRatCode_coe]
      exact ht_max_ge hsj_mem
    revert hmem_le
    generalize List.range (Npos + 1) = JL
    intro hJL
    induction JL with
    | nil => simpa using hM₀_nn
    | cons j tl ih =>
      simp only [List.map_cons, List.foldr_cons, Rat.cast_max]
      exact max_le (hJL j List.mem_cons_self)
        (ih fun k hk ↦ hJL k (List.mem_cons_of_mem j hk))
  have hrem_lt : L_r * ((R.val : ℝ) / (Npos : ℝ)) < η - M₀ := by
    rw [← mul_div_assoc, div_lt_iff₀ hNpos_r]
    have hgap : 0 < η - M₀ := sub_pos.mpr hM₀_lt
    have h1 : L_r * (R.val : ℝ) + 1 < (N : ℝ) * (η - M₀) := (div_lt_iff₀ hgap).mp hN
    have hN_le : (N : ℝ) < (Npos : ℝ) := by dsimp [Npos]; push_cast; linarith
    nlinarith
  rw [certUniSupBound_val, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast]
  exact (add_lt_add_of_le_of_lt hgrid_le_M₀ hrem_lt).trans_eq (add_sub_cancel M₀ η)

private lemma exists_evalUniRatReal_near_of_continuousOn (K : ℝ) (hK : 0 < K)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc 0 K)) (ε : ℝ) (hε : 0 < ε) :
    ∃ coeffs : List RatCode, ∀ t ∈ Set.Icc 0 K, |evalUniRatReal coeffs t - f t| < ε := by
  obtain ⟨p_real, hp_real⟩ := exists_polynomial_near_of_continuousOn 0 K f hf (ε / 2) (half_pos hε)
  let D_deg : ℕ := p_real.natDegree + 1
  let roundTol : ℝ := ε / (2 * (D_deg : ℝ) * (K + 1) ^ D_deg)
  have hround_pos : 0 < roundTol := by positivity
  have hex_c : ∀ d : ℕ, ∃ c : RatCode, |p_real.coeff d - (c.val : ℝ)| < roundTol := fun d ↦ by
    obtain ⟨_, ⟨c_q, rfl⟩, hc⟩ := Metric.mem_closure_iff.mp
      (Rat.denseRange_cast (𝕜 := ℝ) (p_real.coeff d)) roundTol hround_pos
    rw [Real.dist_eq] at hc
    exact ⟨⟨c_q⟩, hc⟩
  let coeffs : List RatCode := (List.range D_deg).map fun d ↦ (hex_c d).choose
  have hlist_finset : ∀ (n : ℕ) (g : ℕ → ℝ),
      ((List.range n).map g).sum = ∑ d ∈ Finset.range n, g d := by
    intro n g
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
      simp
  refine ⟨coeffs, fun t ht ↦ ?_⟩
  have hcoeffs_sum : evalUniRatReal coeffs t =
      ∑ d ∈ Finset.range D_deg, (((hex_c d).choose.val : ℝ) * t ^ d) := by
    rw [evalUniRatReal_eq_sum_zipIdx]
    have hzip : (coeffs.zipIdx).map (fun (c, d) ↦ (c.val : ℝ) * t ^ d) =
        (List.range D_deg).map (fun d ↦ ((hex_c d).choose.val : ℝ) * t ^ d) := by
      apply List.ext_getElem
      · simp [coeffs]
      · intro d h1 h2
        simp [coeffs]
    rw [hzip, hlist_finset]
  have hdiff_p : |evalUniRatReal coeffs t - Polynomial.eval t p_real| < ε / 2 := by
    rw [hcoeffs_sum, Polynomial.eval_eq_sum_range' (lt_add_one p_real.natDegree) t,
      ← Finset.sum_sub_distrib]
    have htot_eq : (∑ _d ∈ Finset.range D_deg, (roundTol * (K + 1) ^ D_deg)) = ε / 2 := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      dsimp [roundTol]
      have hD_ne : (D_deg : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      field_simp [hD_ne]
    have hstrict :
        |∑ d ∈ Finset.range D_deg,
            (((hex_c d).choose.val : ℝ) * t ^ d - p_real.coeff d * t ^ d)| <
          ∑ _d ∈ Finset.range D_deg, (roundTol * (K + 1) ^ D_deg) := by
      have h0_mem : 0 ∈ Finset.range D_deg := Finset.mem_range.mpr (Nat.succ_pos _)
      refine (Finset.abs_sum_le_sum_abs _ _).trans_lt
        (Finset.sum_lt_sum (fun d hd ↦ ?_) ⟨0, h0_mem, ?_⟩)
      · have hd_lt : d < D_deg := Finset.mem_range.mp hd
        rw [← sub_mul, abs_mul, abs_sub_comm]
        have hpow_le : |t ^ d| ≤ (K + 1) ^ D_deg := by
          rw [abs_of_nonneg (pow_nonneg ht.1 d)]
          exact (pow_le_pow_left₀ ht.1 (by linarith [ht.2]) d).trans
            (pow_le_pow_right₀ (by linarith [ht.1, ht.2]) hd_lt.le)
        exact mul_le_mul ((hex_c d).choose_spec).le hpow_le (abs_nonneg _) hround_pos.le
      · simp only [pow_zero, mul_one]
        rw [abs_sub_comm]
        have h1_le_pow : (1 : ℝ) ≤ (K + 1) ^ D_deg := one_le_pow₀ (by linarith [hK])
        calc
          |p_real.coeff 0 - ((hex_c 0).choose.val : ℝ)|
              < roundTol := (hex_c 0).choose_spec
          _ = roundTol * 1 := (mul_one _).symm
          _ ≤ roundTol * (K + 1) ^ D_deg := mul_le_mul_of_nonneg_left h1_le_pow hround_pos.le
    exact hstrict.trans_eq htot_eq
  have hp_t : |Polynomial.eval t p_real - f t| < ε / 2 := hp_real t ht
  calc
    |evalUniRatReal coeffs t - f t|
        ≤ |evalUniRatReal coeffs t - Polynomial.eval t p_real| +
            |Polynomial.eval t p_real - f t| := by
          have : evalUniRatReal coeffs t - f t =
            (evalUniRatReal coeffs t - Polynomial.eval t p_real) +
              (Polynomial.eval t p_real - f t) := by ring
          rw [this]; exact abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hdiff_p hp_t
    _ = ε := add_halves ε

-- Computability of `evalUniRatStarPoly` and `certUniSupBound`
private lemma computable_evalUniRatStarPoly :
    _root_.Computable₂ evalUniRatStarPoly := by
  have hconst : _root_.Computable (fun r : RatCode ↦ RatStarPoly.const (ι := ℕ) ⟨r.val, 0⟩) :=
    RatStarPoly.primrec_const.to_comp.comp
      (GaussianRat.computable_mkCode.comp _root_.Computable.id
        (_root_.Computable.const (⟨0⟩ : RatCode)))
  have hstep : _root_.Computable
      (fun x : (List RatCode × RatStarPoly ℕ) × (RatCode × RatStarPoly ℕ) ↦
        RatStarPoly.add (RatStarPoly.const ⟨x.2.1.val, 0⟩) (RatStarPoly.mul x.1.2 x.2.2)) :=
    RatStarPoly.computable_add.comp
      (hconst.comp (_root_.Computable.fst.comp _root_.Computable.snd))
      (RatStarPoly.computable_mul.comp
        (_root_.Computable.snd.comp _root_.Computable.fst)
        (_root_.Computable.snd.comp _root_.Computable.snd))
  exact _root_.Computable.to₂ <|
    computable_list_foldr _root_.Computable.fst
      (_root_.Computable.const ([] : RatStarPoly ℕ)) (_root_.Computable.to₂ hstep)

end UnivariateRationalPolynomials

section Fact1SimpleComputable

private abbrev SimpleWitness : Type :=
  ℕ × List RatCode × ℕ × List IdealTerm

private def sumUV (terms : List IdealTerm) : RatCode :=
  ⟨(terms.map fun t ↦ t.2.2.1.val * t.2.2.2.val).sum⟩

private lemma computable_sumUV : _root_.Computable sumUV := by
  refine (computable_list_foldr _root_.Computable.id (_root_.Computable.const (⟨0⟩ : RatCode))
    (_root_.Computable.to₂ <|
      RatCode.computable_add.comp
        (RatCode.computable_mul.comp
          (_root_.Computable.fst.comp (_root_.Computable.snd.comp
            (_root_.Computable.snd.comp (_root_.Computable.fst.comp _root_.Computable.snd))))
          (_root_.Computable.snd.comp (_root_.Computable.snd.comp
            (_root_.Computable.snd.comp (_root_.Computable.fst.comp _root_.Computable.snd)))))
        (_root_.Computable.snd.comp _root_.Computable.snd))).of_eq fun terms ↦ ?_
  ext; dsimp [sumUV]
  induction terms with
  | nil => rfl
  | cons hd tl ih => simp [← ih]

private def buildIdealPoly (q : RatStarPoly ℕ) (coeffs : List RatCode) (terms : List IdealTerm) :
    RatStarPoly ℕ :=
  let Pqq := evalUniRatStarPoly coeffs (RatStarPoly.mul (RatStarPoly.starPoly q) q)
  RatStarPoly.sub (RatStarPoly.one ℕ)
    (terms.foldr (fun t acc ↦
      RatStarPoly.add (RatStarPoly.mul (RatStarPoly.mul t.1 Pqq) t.2.1) acc) [])

private lemma computable_buildIdealPoly :
    _root_.Computable (fun x : RatStarPoly ℕ × List RatCode × List IdealTerm ↦
      buildIdealPoly x.1 x.2.1 x.2.2) := by
  let X := RatStarPoly ℕ × List RatCode × List IdealTerm
  have hq : _root_.Computable (fun x : X ↦ x.1) := _root_.Computable.fst
  have hPqq : _root_.Computable (fun x : X ↦
      evalUniRatStarPoly x.2.1 (RatStarPoly.mul (RatStarPoly.starPoly x.1) x.1)) :=
    computable_evalUniRatStarPoly.comp (_root_.Computable.fst.comp _root_.Computable.snd)
      (RatStarPoly.computable_mul.comp (RatStarPoly.computable_starPoly.comp hq) hq)
  have hstepSum : _root_.Computable (fun x : X × (IdealTerm × RatStarPoly ℕ) ↦
      RatStarPoly.add
        (RatStarPoly.mul
          (RatStarPoly.mul x.2.1.1
            (evalUniRatStarPoly x.1.2.1 (RatStarPoly.mul (RatStarPoly.starPoly x.1.1) x.1.1)))
          x.2.1.2.1) x.2.2) :=
    RatStarPoly.computable_add.comp
      (RatStarPoly.computable_mul.comp
        (RatStarPoly.computable_mul.comp
          (_root_.Computable.fst.comp (_root_.Computable.fst.comp _root_.Computable.snd))
          (hPqq.comp _root_.Computable.fst))
        (_root_.Computable.fst.comp
          (_root_.Computable.snd.comp (_root_.Computable.fst.comp _root_.Computable.snd))))
      (_root_.Computable.snd.comp _root_.Computable.snd)
  have hsum : _root_.Computable (fun x : X ↦
      x.2.2.foldr (fun t acc ↦
        RatStarPoly.add
          (RatStarPoly.mul
            (RatStarPoly.mul t.1
              (evalUniRatStarPoly x.2.1 (RatStarPoly.mul (RatStarPoly.starPoly x.1) x.1)))
            t.2.1) acc) []) :=
    computable_list_foldr (_root_.Computable.snd.comp _root_.Computable.snd)
      (_root_.Computable.const ([] : RatStarPoly ℕ)) (_root_.Computable.to₂ hstepSum)
  exact RatStarPoly.computable_sub.comp (_root_.Computable.const (RatStarPoly.one ℕ)) hsum

private def halfCode : RatCode := ⟨(1 : ℚ) / 2⟩

private def checkSimpleWitness (c_up : Nat.Partrec.Code)
    (qr : RatStarPoly ℕ × RatCode) (w : SimpleWitness) : Prop :=
  qr.2.val < 0 ∨
    (0 ≤ qr.2.val ∧
      (certUniSupBound w.2.1 ⟨qr.2.val ^ 2⟩ w.2.2.1).val * (sumUV w.2.2.2).val ≤
        halfCode.val ∧
      (Nat.Partrec.Code.evaln w.1 c_up
        (primEncode (buildIdealPoly qr.1 w.2.1 w.2.2.2, halfCode))).isSome = true ∧
      ∀ t ∈ w.2.2.2,
        0 < t.2.2.1.val ∧ 0 < t.2.2.2.val ∧
        (Nat.Partrec.Code.evaln w.1 c_up (primEncode (t.1, t.2.2.1))).isSome = true ∧
        (Nat.Partrec.Code.evaln w.1 c_up (primEncode (t.2.1, t.2.2.2))).isSome = true)

private lemma computablePred_checkSimpleWitness (c_up : Nat.Partrec.Code) :
    ComputablePred (Function.uncurry (checkSimpleWitness c_up)) := by
  let X := (RatStarPoly ℕ × RatCode) × SimpleWitness
  have hq : _root_.Computable (fun x : X ↦ x.1.1) :=
    _root_.Computable.fst.comp _root_.Computable.fst
  have hr : _root_.Computable (fun x : X ↦ x.1.2) :=
    _root_.Computable.snd.comp _root_.Computable.fst
  have hstep : _root_.Computable (fun x : X ↦ x.2.1) :=
    _root_.Computable.fst.comp _root_.Computable.snd
  have hcoeffs : _root_.Computable (fun x : X ↦ x.2.2.1) :=
    _root_.Computable.fst.comp (_root_.Computable.snd.comp _root_.Computable.snd)
  have hN : _root_.Computable (fun x : X ↦ x.2.2.2.1) :=
    _root_.Computable.fst.comp
      (_root_.Computable.snd.comp (_root_.Computable.snd.comp _root_.Computable.snd))
  have hterms : _root_.Computable (fun x : X ↦ x.2.2.2.2) :=
    _root_.Computable.snd.comp
      (_root_.Computable.snd.comp (_root_.Computable.snd.comp _root_.Computable.snd))
  have hr_lt0 : ComputablePred (fun x : X ↦ x.1.2.val < 0) :=
    RatCode.computablePred_lt.comp
      (_root_.Computable.pair hr (_root_.Computable.const (⟨0⟩ : RatCode)))
  have hr_nn : ComputablePred (fun x : X ↦ 0 ≤ x.1.2.val) :=
    RatCode.computablePred_le.comp
      (_root_.Computable.pair (_root_.Computable.const (⟨0⟩ : RatCode)) hr)
  have hr2 : _root_.Computable (fun x : X ↦ (⟨x.1.2.val ^ 2⟩ : RatCode)) :=
    (RatCode.computable_mul.comp hr hr).of_eq fun x ↦ by ext; ring
  have hsup_le : ComputablePred (fun x : X ↦
      (certUniSupBound x.2.2.1 ⟨x.1.2.val ^ 2⟩ x.2.2.2.1).val * (sumUV x.2.2.2.2).val ≤
        halfCode.val) := by
    have hprod := RatCode.computable_mul.comp
      (computable_certUniSupBound.comp
        (_root_.Computable.pair (_root_.Computable.pair hcoeffs hr2) hN))
      (computable_sumUV.comp hterms)
    exact RatCode.computablePred_le.comp
      (_root_.Computable.pair hprod (_root_.Computable.const halfCode))
  have hideal_up : ComputablePred (fun x : X ↦
      (Nat.Partrec.Code.evaln x.2.1 c_up
        (primEncode (buildIdealPoly x.1.1 x.2.2.1 x.2.2.2.2, halfCode))).isSome = true) :=
    computablePred_of_bool <|
      Primrec.option_isSome.to_comp.comp
        (Nat.Partrec.Code.primrec_evaln.to_comp.comp
          (_root_.Computable.pair
            (_root_.Computable.pair hstep (_root_.Computable.const c_up))
            (computable_primEncode.comp
              (_root_.Computable.pair
                (computable_buildIdealPoly.comp
                  (_root_.Computable.pair hq (_root_.Computable.pair hcoeffs hterms)))
                (_root_.Computable.const halfCode)))))
  have hterms_ok : ComputablePred (fun x : X ↦
      ∀ t ∈ x.2.2.2.2,
        0 < t.2.2.1.val ∧ 0 < t.2.2.2.val ∧
        (Nat.Partrec.Code.evaln x.2.1 c_up (primEncode (t.1, t.2.2.1))).isSome = true ∧
        (Nat.Partrec.Code.evaln x.2.1 c_up (primEncode (t.2.1, t.2.2.2))).isSome =
          true) :=
    (computablePred_allTermsUp c_up).comp (_root_.Computable.pair hstep hterms)
  exact hr_lt0.or (hr_nn.and (hsup_le.and (hideal_up.and hterms_ok)))

/-- **Fact 1** (`\label{alec}`, `main.tex:259–261`; Fox): If `E` is a c.e. presentation whose
universal unital C*-algebra `E.Algebra` is simple (`IsSimpleCStarAlgebra E.Algebra`), then
`E.toPresentation` is computable (`IsComputablePresentation E.toPresentation`). -/
theorem isComputablePresentation_of_isSimpleCStarAlgebra (E : CEPresentation)
    (hsimple : IsSimpleCStarAlgebra E.Algebra) :
    IsComputablePresentation E.toPresentation := by
  have h_up0 : REPred (fun qr : RatStarPoly ℕ × RatCode ↦
      ‖qr.1.eval E.gen‖ < (qr.2.val : ℝ)) := rePred_norm_lt_of_cePresentation E
  have h_up : REPred (fun qr : RatStarPoly ℕ × RatCode ↦
      ‖qr.1.eval E.toPresentation.gen‖ < (qr.2.val : ℝ)) := by
    simpa using h_up0
  apply isComputablePresentation_of_rePred_upper_lower h_up
  obtain ⟨c_up, hc_up⟩ := rePred_iff_exists_code.mp h_up0
  have hring_simple : IsSimpleRing E.Algebra :=
    (isSimpleCStarAlgebra_iff_isSimpleRing E.Algebra).mp hsimple
  have _ : Nontrivial E.Algebra := (isSimpleRing_iff_isTwoSided_imp.mp hring_simple).1
  have hnorm1 : ‖(1 : E.Algebra)‖ = 1 := norm_one
  refine (ComputablePred.rePred_exists (computablePred_checkSimpleWitness c_up)).of_eq
    fun ⟨q, r⟩ ↦ ?_
  rw [E.toPresentation_gen]
  dsimp [Function.uncurry, checkSimpleWitness]
  let _ := CStarAlgebra.spectralOrder E.Algebra
  have _ := CStarAlgebra.spectralOrderedRing E.Algebra
  let h : E.Algebra := star (q.eval E.gen) * q.eval E.gen
  have hh_nn : 0 ≤ h := star_mul_self_nonneg _
  have hh_sa : IsSelfAdjoint h := hh_nn.isSelfAdjoint
  have hh_norm : ‖h‖ = ‖q.eval E.gen‖ ^ 2 := by rw [sq, CStarRing.norm_star_mul_self]
  constructor
  · -- Soundness:
    rintro ⟨⟨t_step, coeffs, N, terms⟩, hr_neg | ⟨hr_nn, hsup_le, hideal_some, hterms_all⟩⟩
    · exact (show (r.val : ℝ) < 0 by exact_mod_cast hr_neg).trans_le (norm_nonneg _)
    · dsimp only at hsup_le hideal_some hterms_all
      by_contra hnot_lt
      push Not at hnot_lt
      have hr_nn_r : (0 : ℝ) ≤ (r.val : ℝ) := by exact_mod_cast hr_nn
      have hh_le_r2 : ‖h‖ ≤ (r.val : ℝ) ^ 2 := by
        rw [hh_norm]
        exact pow_le_pow_left₀ (norm_nonneg _) hnot_lt 2
      -- Spectrum of `h` lies in `[0, r.val ^ 2]`:
      have hspec_sub : ∀ s ∈ spectrum ℝ h, s ∈ Set.Icc 0 ((⟨r.val ^ 2⟩ : RatCode).val : ℝ) := by
        intro s hs
        refine ⟨spectrum_nonneg_of_nonneg hh_nn hs, ?_⟩
        have habs : |s| ≤ ‖h‖ := by
          rw [← Real.norm_eq_abs]
          exact spectrum.norm_le_norm_of_mem hs
        rw [abs_of_nonneg (spectrum_nonneg_of_nonneg hh_nn hs)] at habs
        exact habs.trans (by simpa [Rat.cast_pow] using hh_le_r2)
      -- Bound `‖cfc (evalUniRatReal coeffs) h‖ ≤ certUniSupBound`:
      have hcfc_le : ‖cfc (evalUniRatReal coeffs) h‖ ≤
          ((certUniSupBound coeffs ⟨r.val ^ 2⟩ N).val : ℝ) := by
        have hM_nn : 0 ≤ ((certUniSupBound coeffs ⟨r.val ^ 2⟩ N).val : ℝ) := by
          have := abs_evalUniRatReal_le_certUniSupBound coeffs (sq_nonneg r.val) N
            ⟨le_rfl, by exact_mod_cast sq_nonneg r.val⟩
          linarith [abs_nonneg (evalUniRatReal coeffs 0)]
        refine norm_cfc_le hM_nn fun s hs ↦ ?_
        rw [Real.norm_eq_abs]
        exact abs_evalUniRatReal_le_certUniSupBound coeffs (sq_nonneg r.val) N (hspec_sub s hs)
      -- Decode the `c_up` certificates at `t_step`:
      obtain ⟨v₀, hv₀⟩ := Option.isSome_iff_exists.mp hideal_some
      have hideal_lt : ‖(buildIdealPoly q coeffs terms).eval E.gen‖ < (1 / 2 : ℝ) := by
        have hdom := Part.dom_iff_mem.mpr ⟨v₀, Nat.Partrec.Code.evaln_sound hv₀⟩
        simpa [halfCode] using (hc_up _).mpr hdom
      have hPqq_eval :
          (evalUniRatStarPoly coeffs (RatStarPoly.mul (RatStarPoly.starPoly q) q)).eval E.gen =
            cfc (evalUniRatReal coeffs) h := by
        have hqq : (RatStarPoly.mul (RatStarPoly.starPoly q) q).eval E.gen = h := by simp [h]
        rw [eval_evalUniRatStarPoly_eq_cfc E.gen coeffs _ (hqq ▸ hh_sa), hqq]
      have hsum_norm_le :
          ‖(terms.foldr (fun t acc ↦
              RatStarPoly.add
                (RatStarPoly.mul
                  (RatStarPoly.mul t.1
                    (evalUniRatStarPoly coeffs (RatStarPoly.mul (RatStarPoly.starPoly q) q)))
                  t.2.1) acc) []).eval E.gen‖ ≤
            ((certUniSupBound coeffs ⟨r.val ^ 2⟩ N).val : ℝ) * ((sumUV terms).val : ℝ) := by
        dsimp [sumUV]
        revert hterms_all
        clear hsup_le hideal_some hv₀ hideal_lt
        induction terms with
        | nil => intro _; simp
        | cons t tl ih =>
          intro hall
          obtain ⟨hU, hV, hu_some, hv_some⟩ := hall t List.mem_cons_self
          obtain ⟨vu, hvu⟩ := Option.isSome_iff_exists.mp hu_some
          obtain ⟨vv, hvv⟩ := Option.isSome_iff_exists.mp hv_some
          have hu_lt : ‖t.1.eval E.gen‖ < (t.2.2.1.val : ℝ) :=
            (hc_up _).mpr (Part.dom_iff_mem.mpr ⟨vu, Nat.Partrec.Code.evaln_sound hvu⟩)
          have hv_lt : ‖t.2.1.eval E.gen‖ < (t.2.2.2.val : ℝ) :=
            (hc_up _).mpr (Part.dom_iff_mem.mpr ⟨vv, Nat.Partrec.Code.evaln_sound hvv⟩)
          simp only [List.foldr_cons, RatStarPoly.eval_add, RatStarPoly.eval_mul, hPqq_eval,
            List.map_cons, List.sum_cons, Rat.cast_add, Rat.cast_mul, mul_add]
          refine (norm_add_le _ _).trans (add_le_add ?_ (ih fun s hs ↦
            hall s (List.mem_cons_of_mem t hs)))
          calc
            ‖t.1.eval E.gen * cfc (evalUniRatReal coeffs) h * t.2.1.eval E.gen‖
                ≤ ‖t.1.eval E.gen‖ * ‖cfc (evalUniRatReal coeffs) h‖ * ‖t.2.1.eval E.gen‖ :=
                  (norm_mul_le _ _).trans
                    (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
            _ ≤ (t.2.2.1.val : ℝ) * ((certUniSupBound coeffs ⟨r.val ^ 2⟩ N).val : ℝ) *
                  (t.2.2.2.val : ℝ) := by
              have hU_nn : 0 ≤ (t.2.2.1.val : ℝ) := by exact_mod_cast hU.le
              have hC_nn : 0 ≤ ((certUniSupBound coeffs ⟨r.val ^ 2⟩ N).val : ℝ) :=
                (norm_nonneg _).trans hcfc_le
              exact mul_le_mul
                (mul_le_mul hu_lt.le hcfc_le (norm_nonneg _) hU_nn)
                hv_lt.le (norm_nonneg _) (mul_nonneg hU_nn hC_nn)
            _ = ((certUniSupBound coeffs ⟨r.val ^ 2⟩ N).val : ℝ) *
                  ((t.2.2.1.val : ℝ) * (t.2.2.2.val : ℝ)) := by ring
      have hprod_le_half :
          ((certUniSupBound coeffs ⟨r.val ^ 2⟩ N).val : ℝ) * ((sumUV terms).val : ℝ) ≤ 1 / 2 := by
        have hq : (((certUniSupBound coeffs ⟨r.val ^ 2⟩ N).val * (sumUV terms).val : ℚ) : ℝ) ≤
            (((1 : ℚ) / 2 : ℚ) : ℝ) := Rat.cast_le.mpr hsup_le
        simpa [Rat.cast_mul] using hq
      have h1_lt : ‖(1 : E.Algebra)‖ < 1 := by
        dsimp [buildIdealPoly] at hideal_lt
        rw [RatStarPoly.eval_sub, RatStarPoly.eval_one] at hideal_lt
        let S_el := (terms.foldr (fun t acc ↦
          RatStarPoly.add
            (RatStarPoly.mul
              (RatStarPoly.mul t.1
                (evalUniRatStarPoly coeffs (RatStarPoly.mul (RatStarPoly.starPoly q) q)))
              t.2.1) acc) []).eval E.gen
        calc
          ‖(1 : E.Algebra)‖ = ‖((1 : E.Algebra) - S_el) + S_el‖ := by abel_nf
          _ ≤ ‖(1 : E.Algebra) - S_el‖ + ‖S_el‖ := norm_add_le _ _
          _ < 1 / 2 + 1 / 2 := add_lt_add_of_lt_of_le hideal_lt (hsum_norm_le.trans hprod_le_half)
          _ = 1 := by norm_num
      linarith
  · -- Completeness:
    intro hgt
    by_cases hr_lt0 : r.val < 0
    · exact ⟨(0, [], 0, []), Or.inl hr_lt0⟩
    push Not at hr_lt0
    have hr_nn_r : (0 : ℝ) ≤ (r.val : ℝ) := by exact_mod_cast hr_lt0
    have hr2_lt : (r.val : ℝ) ^ 2 < ‖h‖ := by
      rw [hh_norm]
      exact sq_lt_sq.mpr (by rw [abs_of_nonneg hr_nn_r, abs_of_nonneg (norm_nonneg _)]; exact hgt)
    -- Step 1: Bump function `f(t) = max 0 (t - (r² + ‖h‖) / 2)` vanishes on `[0, r²]` and
    -- satisfies `cfc f h ≠ 0`.
    let mid : ℝ := ((r.val : ℝ) ^ 2 + ‖h‖) / 2
    let f : ℝ → ℝ := fun t ↦ max 0 (t - mid)
    have hf_cont : Continuous f := continuous_const.max (continuous_id.sub continuous_const)
    have hcfc_ne0 : cfc f h ≠ 0 := by
      intro h0
      have hmem : ‖h‖ ∈ spectrum ℝ h := CStarAlgebra.norm_mem_spectrum_of_nonneg h hh_nn
      -- `|f ‖h‖| ≤ ‖cfc f h‖ = 0`:
      have hle := norm_apply_le_norm_cfc f h hmem hf_cont.continuousOn hh_sa
      rw [h0, norm_zero, Real.norm_eq_abs] at hle
      have hf_pos : 0 < f ‖h‖ := by
        dsimp [f, mid]
        exact lt_max_of_lt_right (by linarith)
      linarith [abs_of_pos hf_pos]
    -- Step 2: By `IsSimpleRing E.Algebra`, the two-sided ideal generated by `cfc f h` contains `1`!
    let y₀ : E.Algebra := cfc f h
    obtain ⟨L_ab, h1_eq⟩ : ∃ L_ab : List (E.Algebra × E.Algebra),
        (1 : E.Algebra) = (L_ab.map fun ab ↦ ab.1 * y₀ * ab.2).sum := by
      have _ : IsSimpleRing E.Algebra := hring_simple
      let I_ideal : TwoSidedIdeal E.Algebra :=
        TwoSidedIdeal.mk'
          {z : E.Algebra | ∃ L : List (E.Algebra × E.Algebra),
            z = (L.map fun ab ↦ ab.1 * y₀ * ab.2).sum}
          ⟨[], by simp⟩
          (by
            rintro _ _ ⟨L₁, rfl⟩ ⟨L₂, rfl⟩
            exact ⟨L₁ ++ L₂, by simp⟩)
          (by
            rintro _ ⟨L, rfl⟩
            refine ⟨L.map fun ab ↦ (-ab.1, ab.2), ?_⟩
            induction L with
            | nil => simp
            | cons hd tl ih =>
              rw [List.map_cons, List.sum_cons, neg_add, ih, List.map_cons, List.map_cons,
                List.sum_cons]
              dsimp only
              rw [neg_mul, neg_mul])
          (by
            rintro c _ ⟨L, rfl⟩
            refine ⟨L.map fun ab ↦ (c * ab.1, ab.2), ?_⟩
            induction L with
            | nil => simp
            | cons hd tl ih =>
              rw [List.map_cons, List.sum_cons, mul_add, ih, List.map_cons, List.map_cons,
                List.sum_cons]
              congr 1
              simp only [mul_assoc])
          (by
            rintro _ c ⟨L, rfl⟩
            refine ⟨L.map fun ab ↦ (ab.1, ab.2 * c), ?_⟩
            induction L with
            | nil => simp
            | cons hd tl ih =>
              rw [List.map_cons, List.sum_cons, add_mul, ih, List.map_cons, List.map_cons,
                List.sum_cons]
              congr 1
              simp only [mul_assoc])
      have hy₀_mem : y₀ ∈ I_ideal := by
        rw [TwoSidedIdeal.mem_mk']
        exact ⟨[(1, 1)], by simp⟩
      have h1_mem : (1 : E.Algebra) ∈ I_ideal :=
        IsSimpleRing.one_mem_of_ne_zero_mem I_ideal hcfc_ne0 hy₀_mem
      rwa [TwoSidedIdeal.mem_mk'] at h1_mem
    -- Step 3: Approximate each `(a_j, b_j) ∈ L_ab` by `(u_j, v_j) : RatStarPoly ℕ` so that
    -- `‖1 - ∑ u_j y₀ v_j‖ < 1 / 4`, and pick rational bounds `U_j > ‖u_j‖`, `V_j > ‖v_j‖`.
    have hy₀_pos : 0 < ‖y₀‖ := norm_pos_iff.mpr hcfc_ne0
    let m_len : ℝ := (L_ab.length : ℝ) + 1
    have hm_pos : 0 < m_len := by positivity
    have hex_uv : ∀ ab : E.Algebra × E.Algebra,
        ∃ (u v : RatStarPoly ℕ) (U V : RatCode),
          0 < U.val ∧ 0 < V.val ∧
          ‖u.eval E.gen‖ < (U.val : ℝ) ∧ ‖v.eval E.gen‖ < (V.val : ℝ) ∧
          ‖ab.1 * y₀ * ab.2 - u.eval E.gen * y₀ * v.eval E.gen‖ < 1 / (4 * m_len) := by
      rintro ⟨a, b⟩
      let Mb : ℝ := ‖b‖ + 2
      have hMb_pos : 0 < Mb := by positivity
      let δ_u : ℝ := min 1 (1 / (8 * m_len * ‖y₀‖ * Mb))
      have hδu_pos : 0 < δ_u := by positivity
      obtain ⟨_, ⟨u, rfl⟩, hu_dist⟩ := Metric.mem_closure_iff.mp
        (E.toPresentation.denseRange_eval a) δ_u hδu_pos
      rw [dist_eq_norm, E.toPresentation_gen] at hu_dist
      let Mu : ℝ := ‖u.eval E.gen‖ + 1
      have hMu_pos : 0 < Mu := by positivity
      let δ_v : ℝ := 1 / (8 * m_len * ‖y₀‖ * Mu)
      have hδv_pos : 0 < δ_v := by positivity
      obtain ⟨_, ⟨v, rfl⟩, hv_dist⟩ := Metric.mem_closure_iff.mp
        (E.toPresentation.denseRange_eval b) δ_v hδv_pos
      rw [dist_eq_norm, E.toPresentation_gen] at hv_dist
      -- Pick rationals `U > ‖u(E.gen)‖` and `V > ‖v(E.gen)‖`:
      obtain ⟨_, ⟨U_q, rfl⟩, hU_dist⟩ := Metric.mem_closure_iff.mp
        (Rat.denseRange_cast (𝕜 := ℝ) (‖u.eval E.gen‖ + 1)) (1 / 2) (by norm_num)
      obtain ⟨_, ⟨V_q, rfl⟩, hV_dist⟩ := Metric.mem_closure_iff.mp
        (Rat.denseRange_cast (𝕜 := ℝ) (‖v.eval E.gen‖ + 1)) (1 / 2) (by norm_num)
      rw [Real.dist_eq] at hU_dist hV_dist
      have hU_gt : ‖u.eval E.gen‖ < (U_q : ℝ) := by linarith [(abs_lt.mp hU_dist).2]
      have hV_gt : ‖v.eval E.gen‖ < (V_q : ℝ) := by linarith [(abs_lt.mp hV_dist).2]
      have hU_pos : (0 : ℚ) < U_q := by
        exact_mod_cast ((norm_nonneg _).trans_lt hU_gt)
      have hV_pos : (0 : ℚ) < V_q := by
        exact_mod_cast ((norm_nonneg _).trans_lt hV_gt)
      refine ⟨u, v, ⟨U_q⟩, ⟨V_q⟩, hU_pos, hV_pos, hU_gt, hV_gt, ?_⟩
      have hsplit : a * y₀ * b - u.eval E.gen * y₀ * v.eval E.gen =
          (a - u.eval E.gen) * y₀ * b + u.eval E.gen * y₀ * (b - v.eval E.gen) := by
        noncomm_ring
      rw [hsplit]
      have ht1 : ‖(a - u.eval E.gen) * y₀ * b‖ < 1 / (8 * m_len) := by
        have hu_ε : ‖a - u.eval E.gen‖ < 1 / (8 * m_len * ‖y₀‖ * Mb) :=
          hu_dist.trans_le (min_le_right _ _)
        have hb_le : ‖b‖ ≤ Mb := by dsimp [Mb]; linarith
        calc
          ‖(a - u.eval E.gen) * y₀ * b‖
              ≤ ‖a - u.eval E.gen‖ * ‖y₀‖ * ‖b‖ :=
                (norm_mul_le _ _).trans
                  (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          _ ≤ ‖a - u.eval E.gen‖ * (‖y₀‖ * Mb) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hb_le (norm_nonneg _)) (norm_nonneg _)
          _ < (1 / (8 * m_len * ‖y₀‖ * Mb)) * (‖y₀‖ * Mb) :=
            mul_lt_mul_of_pos_right hu_ε (mul_pos hy₀_pos hMb_pos)
          _ = 1 / (8 * m_len) := by field_simp
      have ht2 : ‖u.eval E.gen * y₀ * (b - v.eval E.gen)‖ < 1 / (8 * m_len) := by
        have hu_le : ‖u.eval E.gen‖ ≤ Mu := by dsimp [Mu]; linarith
        calc
          ‖u.eval E.gen * y₀ * (b - v.eval E.gen)‖
              ≤ ‖u.eval E.gen‖ * ‖y₀‖ * ‖b - v.eval E.gen‖ :=
                (norm_mul_le _ _).trans
                  (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
          _ ≤ (Mu * ‖y₀‖) * ‖b - v.eval E.gen‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hu_le (norm_nonneg _)) (norm_nonneg _)
          _ < (Mu * ‖y₀‖) * (1 / (8 * m_len * ‖y₀‖ * Mu)) :=
            mul_lt_mul_of_pos_left hv_dist (mul_pos hMu_pos hy₀_pos)
          _ = 1 / (8 * m_len) := by field_simp
      calc
        ‖(a - u.eval E.gen) * y₀ * b + u.eval E.gen * y₀ * (b - v.eval E.gen)‖
            ≤ ‖(a - u.eval E.gen) * y₀ * b‖ + ‖u.eval E.gen * y₀ * (b - v.eval E.gen)‖ :=
              norm_add_le _ _
        _ < 1 / (8 * m_len) + 1 / (8 * m_len) := add_lt_add ht1 ht2
        _ = 1 / (4 * m_len) := by simp only [one_div, mul_inv_rev]; ring
    obtain ⟨terms, hterms_spec, h1_approx_y₀⟩ : ∃ terms : List IdealTerm,
        (∀ t ∈ terms,
          0 < t.2.2.1.val ∧ 0 < t.2.2.2.val ∧
          ‖t.1.eval E.gen‖ < (t.2.2.1.val : ℝ) ∧
          ‖t.2.1.eval E.gen‖ < (t.2.2.2.val : ℝ)) ∧
        ‖(1 : E.Algebra) - (terms.map fun t ↦ t.1.eval E.gen * y₀ * t.2.1.eval E.gen).sum‖ <
          1 / 4 := by
      let terms₀ : List IdealTerm := L_ab.map fun ab ↦
        let u := (hex_uv ab).choose
        let s1 := (hex_uv ab).choose_spec
        let v := s1.choose
        let s2 := s1.choose_spec
        let U := s2.choose
        let V := s2.choose_spec.choose
        (u, v, U, V)
      refine ⟨terms₀, ?_, ?_⟩
      · intro t ht_mem
        rcases List.mem_map.mp ht_mem with ⟨ab, _, rfl⟩
        have hs := (hex_uv ab).choose_spec.choose_spec.choose_spec.choose_spec
        exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
      · rw [h1_eq]
        have hdiff_le : ∀ L : List (E.Algebra × E.Algebra),
            ‖(L.map fun ab ↦ ab.1 * y₀ * ab.2).sum -
              (L.map fun ab ↦
                (hex_uv ab).choose.eval E.gen * y₀ *
                  (hex_uv ab).choose_spec.choose.eval E.gen).sum‖ ≤
              (L.length : ℝ) * (1 / (4 * m_len)) := by
          intro L
          induction L with
          | nil => simp
          | cons ab tl ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
              add_mul, one_mul]
            rw [add_sub_add_comm, add_comm ((tl.length : ℝ) * (1 / (4 * m_len)))]
            have hab_err := (hex_uv ab).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2
            exact (norm_add_le _ _).trans (add_le_add hab_err.le ih)
        dsimp [terms₀]
        rw [List.map_map]
        calc
          ‖(L_ab.map fun ab ↦ ab.1 * y₀ * ab.2).sum - _‖
              ≤ (L_ab.length : ℝ) * (1 / (4 * m_len)) := hdiff_le L_ab
          _ < m_len * (1 / (4 * m_len)) :=
            mul_lt_mul_of_pos_right (by dsimp [m_len]; linarith) (by positivity)
          _ = 1 / 4 := by field_simp
    -- Step 4: Approximate `f` uniformly on `[0, ‖h‖ + 1]` by `evalUniRatReal coeffs` within
    -- `1 / (4 * (((sumUV terms).val : ℝ) + 1))` using Weierstrass!
    let S_UV : ℝ := ((sumUV terms).val : ℝ) + 1
    have hsumUV_nn : 0 ≤ ((sumUV terms).val : ℝ) := by
      dsimp [sumUV]
      revert hterms_spec
      clear h1_approx_y₀
      induction terms with
      | nil => intro _; simp
      | cons t tl ih =>
        intro hs
        obtain ⟨hU, hV, -, -⟩ := hs t List.mem_cons_self
        simp only [List.map_cons, List.sum_cons, Rat.cast_add, Rat.cast_mul]
        refine add_nonneg ?_ (ih fun x hx ↦ hs x (List.mem_cons_of_mem t hx))
        have hq : (0 : ℚ) < t.2.2.1.val * t.2.2.2.val := mul_pos hU hV
        exact_mod_cast hq.le
    have hSUV_pos : 0 < S_UV := by dsimp [S_UV]; linarith
    let K_hi : ℝ := ‖h‖ + 1
    have hKhi_pos : 0 < K_hi := by positivity
    obtain ⟨coeffs, hpoly_close⟩ := exists_evalUniRatReal_near_of_continuousOn K_hi hKhi_pos
      f hf_cont.continuousOn (1 / (4 * S_UV)) (by positivity)
    -- Step 5: Obtain `N : ℕ` so `certUniSupBound coeffs ⟨r.val^2⟩ N * sumUV terms ≤ 1/2`:
    have hsup_on_r2 : ∀ t ∈ Set.Icc 0 ((⟨r.val ^ 2⟩ : RatCode).val : ℝ),
        |evalUniRatReal coeffs t| < 1 / (2 * S_UV) := by
      intro t ht
      have ht_Khi : t ∈ Set.Icc 0 K_hi := by
        refine ⟨ht.1, ?_⟩
        have hr2_eq : ((⟨r.val ^ 2⟩ : RatCode).val : ℝ) = (r.val : ℝ) ^ 2 := by simp
        dsimp [K_hi]; linarith [ht.2, hr2_eq]
      have hft0 : f t = 0 := by
        dsimp [f, mid]
        have hr2_eq : ((⟨r.val ^ 2⟩ : RatCode).val : ℝ) = (r.val : ℝ) ^ 2 := by simp
        exact max_eq_left (by linarith [ht.2, hr2_eq])
      have hclose := hpoly_close t ht_Khi
      rw [hft0, sub_zero] at hclose
      calc
        |evalUniRatReal coeffs t| < 1 / (4 * S_UV) := hclose
        _ < 1 / (2 * S_UV) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          linarith
    obtain ⟨N, hN_lt⟩ := exists_certUniSupBound_lt coeffs (sq_nonneg r.val)
      (by positivity : (0 : ℝ) < 1 / (2 * S_UV)) hsup_on_r2
    have hsup_prod_le :
        (certUniSupBound coeffs ⟨r.val ^ 2⟩ N).val * (sumUV terms).val ≤ halfCode.val := by
      have hreal_le :
          ((certUniSupBound coeffs ⟨r.val ^ 2⟩ N).val : ℝ) * ((sumUV terms).val : ℝ) ≤ 1 / 2 := by
        have hC_nn : 0 ≤ ((certUniSupBound coeffs ⟨r.val ^ 2⟩ N).val : ℝ) := by
          have := abs_evalUniRatReal_le_certUniSupBound coeffs (sq_nonneg r.val) N
            ⟨le_rfl, by exact_mod_cast sq_nonneg r.val⟩
          linarith [abs_nonneg (evalUniRatReal coeffs 0)]
        calc
          ((certUniSupBound coeffs ⟨r.val ^ 2⟩ N).val : ℝ) * ((sumUV terms).val : ℝ)
              ≤ (1 / (2 * S_UV)) * S_UV :=
                mul_le_mul hN_lt.le (by dsimp [S_UV]; linarith) hsumUV_nn (by positivity)
          _ = 1 / 2 := by field_simp
      refine (Rat.cast_le (K := ℝ)).mp ?_
      dsimp [halfCode]
      push_cast
      exact hreal_le
    -- Step 6: Bound `‖(buildIdealPoly q coeffs terms).eval E.gen‖ < 1 / 2`:
    have hcfc_diff_le : ‖cfc (evalUniRatReal coeffs) h - y₀‖ ≤ 1 / (4 * S_UV) := by
      have hcont_p : Continuous (evalUniRatReal coeffs) := continuous_evalUniRatReal coeffs
      have hsub_cfc : cfc (evalUniRatReal coeffs) h - y₀ =
          cfc (fun t : ℝ ↦ evalUniRatReal coeffs t - f t) h :=
        (cfc_sub (evalUniRatReal coeffs) f h hcont_p.continuousOn hf_cont.continuousOn).symm
      rw [hsub_cfc]
      refine norm_cfc_le (by positivity) fun t ht ↦ ?_
      have ht_Khi : t ∈ Set.Icc 0 K_hi := by
        refine ⟨spectrum_nonneg_of_nonneg hh_nn ht, ?_⟩
        have habs : |t| ≤ ‖h‖ := by
          rw [← Real.norm_eq_abs]; exact spectrum.norm_le_norm_of_mem ht
        rw [abs_of_nonneg (spectrum_nonneg_of_nonneg hh_nn ht)] at habs
        dsimp [K_hi]; linarith
      rw [Real.norm_eq_abs]
      exact (hpoly_close t ht_Khi).le
    have hideal_lt_half : ‖(buildIdealPoly q coeffs terms).eval E.gen‖ < (halfCode.val : ℝ) := by
      have hPqq_eval :
          (evalUniRatStarPoly coeffs (RatStarPoly.mul (RatStarPoly.starPoly q) q)).eval E.gen =
            cfc (evalUniRatReal coeffs) h := by
        have hqq : (RatStarPoly.mul (RatStarPoly.starPoly q) q).eval E.gen = h := by simp [h]
        rw [eval_evalUniRatStarPoly_eq_cfc E.gen coeffs _ (hqq ▸ hh_sa), hqq]
      have hfold_eq :
          (terms.foldr (fun t acc ↦
            RatStarPoly.add
              (RatStarPoly.mul
                (RatStarPoly.mul t.1
                  (evalUniRatStarPoly coeffs (RatStarPoly.mul (RatStarPoly.starPoly q) q)))
                t.2.1) acc) []).eval E.gen =
          (terms.map fun t ↦
            t.1.eval E.gen * cfc (evalUniRatReal coeffs) h * t.2.1.eval E.gen).sum := by
        suffices ∀ L : List IdealTerm,
            (L.foldr (fun t acc ↦
              RatStarPoly.add
                (RatStarPoly.mul
                  (RatStarPoly.mul t.1
                    (evalUniRatStarPoly coeffs (RatStarPoly.mul (RatStarPoly.starPoly q) q)))
                  t.2.1) acc) []).eval E.gen =
            (L.map fun t ↦
              t.1.eval E.gen * cfc (evalUniRatReal coeffs) h * t.2.1.eval E.gen).sum from
          this terms
        intro L
        induction L with
        | nil => simp
        | cons t tl ih =>
          rw [List.foldr_cons, RatStarPoly.eval_add, RatStarPoly.eval_mul, RatStarPoly.eval_mul,
            hPqq_eval, ih, List.map_cons, List.sum_cons]
      have hdiff_sums :
          ‖(terms.map fun t ↦ t.1.eval E.gen * y₀ * t.2.1.eval E.gen).sum -
            (terms.map fun t ↦
              t.1.eval E.gen * cfc (evalUniRatReal coeffs) h * t.2.1.eval E.gen).sum‖ ≤
            (1 / (4 * S_UV)) * ((sumUV terms).val : ℝ) := by
        suffices ∀ L : List IdealTerm,
            (∀ t ∈ L,
              0 < t.2.2.1.val ∧ 0 < t.2.2.2.val ∧
              ‖t.1.eval E.gen‖ < (t.2.2.1.val : ℝ) ∧
              ‖t.2.1.eval E.gen‖ < (t.2.2.2.val : ℝ)) →
            ‖(L.map fun t ↦ t.1.eval E.gen * y₀ * t.2.1.eval E.gen).sum -
              (L.map fun t ↦
                t.1.eval E.gen * cfc (evalUniRatReal coeffs) h * t.2.1.eval E.gen).sum‖ ≤
              (1 / (4 * S_UV)) * ((sumUV L).val : ℝ) from
          this terms hterms_spec
        intro L
        dsimp [sumUV]
        induction L with
        | nil => intro _; simp
        | cons t tl ih =>
          intro hs
          obtain ⟨hU, hV, hu, hv⟩ := hs t List.mem_cons_self
          simp only [List.map_cons, List.sum_cons, Rat.cast_add, Rat.cast_mul, mul_add]
          have hsub_t : ∀ s₁ s₂ : E.Algebra,
              (t.1.eval E.gen * y₀ * t.2.1.eval E.gen + s₁) -
                (t.1.eval E.gen * cfc (evalUniRatReal coeffs) h * t.2.1.eval E.gen + s₂) =
                (t.1.eval E.gen * (y₀ - cfc (evalUniRatReal coeffs) h) * t.2.1.eval E.gen) +
                  (s₁ - s₂) := fun _ _ ↦ by noncomm_ring
          rw [hsub_t]
          refine (norm_add_le _ _).trans (add_le_add ?_ (ih fun x hx ↦
            hs x (List.mem_cons_of_mem t hx)))
          have hU_nn : 0 ≤ (t.2.2.1.val : ℝ) := by exact_mod_cast hU.le
          calc
            ‖t.1.eval E.gen * (y₀ - cfc (evalUniRatReal coeffs) h) * t.2.1.eval E.gen‖
                ≤ ‖t.1.eval E.gen‖ * ‖cfc (evalUniRatReal coeffs) h - y₀‖ * ‖t.2.1.eval E.gen‖ := by
                  rw [norm_sub_rev (cfc (evalUniRatReal coeffs) h)]
                  exact (norm_mul_le _ _).trans
                    (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
            _ ≤ (t.2.2.1.val : ℝ) * (1 / (4 * S_UV)) * (t.2.2.2.val : ℝ) :=
              mul_le_mul (mul_le_mul hu.le hcfc_diff_le (norm_nonneg _) hU_nn)
                hv.le (norm_nonneg _) (mul_nonneg hU_nn (by positivity))
            _ = (1 / (4 * S_UV)) * ((t.2.2.1.val : ℝ) * (t.2.2.2.val : ℝ)) := by ring
      dsimp [buildIdealPoly]
      rw [RatStarPoly.eval_sub, RatStarPoly.eval_one, hfold_eq]
      have hhalf_val : (halfCode.val : ℝ) = 1 / 2 := by dsimp [halfCode]; norm_num
      rw [hhalf_val]
      have hsplit : (1 : E.Algebra) -
          (terms.map fun t ↦
            t.1.eval E.gen * cfc (evalUniRatReal coeffs) h * t.2.1.eval E.gen).sum =
          ((1 : E.Algebra) - (terms.map fun t ↦ t.1.eval E.gen * y₀ * t.2.1.eval E.gen).sum) +
            ((terms.map fun t ↦ t.1.eval E.gen * y₀ * t.2.1.eval E.gen).sum -
              (terms.map fun t ↦
                t.1.eval E.gen * cfc (evalUniRatReal coeffs) h * t.2.1.eval E.gen).sum) := by abel
      rw [hsplit]
      have h2_lt : (1 / (4 * S_UV)) * ((sumUV terms).val : ℝ) < 1 / 4 := by
        calc
          (1 / (4 * S_UV)) * ((sumUV terms).val : ℝ)
              < (1 / (4 * S_UV)) * S_UV :=
                mul_lt_mul_of_pos_left (by dsimp [S_UV]; linarith) (by positivity)
          _ = 1 / 4 := by field_simp
      exact (norm_add_le _ _).trans_lt
        ((add_lt_add h1_approx_y₀ (hdiff_sums.trans_lt h2_lt)).trans_eq
        (by norm_num))
    -- Step 7: Pick a common `t_step : ℕ` where `c_up` halts on `buildIdealPoly` and all `(u_j,
    -- v_j)`:
    obtain ⟨v₀, hv₀⟩ := Part.dom_iff_mem.mp
      ((hc_up (buildIdealPoly q coeffs terms, halfCode)).mp hideal_lt_half)
    obtain ⟨t₀, ht₀⟩ := Nat.Partrec.Code.evaln_complete.mp hv₀
    have hex_t_all : ∃ t_all : ℕ, ∀ t ∈ terms,
        (Nat.Partrec.Code.evaln t_all c_up (primEncode (t.1, t.2.2.1))).isSome = true ∧
        (Nat.Partrec.Code.evaln t_all c_up (primEncode (t.2.1, t.2.2.2))).isSome = true := by
      suffices ∀ L : List IdealTerm,
          (∀ t ∈ L,
            0 < t.2.2.1.val ∧ 0 < t.2.2.2.val ∧
            ‖t.1.eval E.gen‖ < (t.2.2.1.val : ℝ) ∧
            ‖t.2.1.eval E.gen‖ < (t.2.2.2.val : ℝ)) →
          ∃ t_all : ℕ, ∀ t ∈ L,
            (Nat.Partrec.Code.evaln t_all c_up (primEncode (t.1, t.2.2.1))).isSome = true ∧
            (Nat.Partrec.Code.evaln t_all c_up (primEncode (t.2.1, t.2.2.2))).isSome = true from
        this terms hterms_spec
      intro L
      induction L with
      | nil => intro _; exact ⟨0, by simp⟩
      | cons t tl ih =>
        intro hs
        obtain ⟨-, -, hu, hv⟩ := hs t List.mem_cons_self
        obtain ⟨t_tl, htl⟩ := ih fun x hx ↦ hs x (List.mem_cons_of_mem t hx)
        obtain ⟨vu, hvu⟩ := Part.dom_iff_mem.mp ((hc_up (t.1, t.2.2.1)).mp hu)
        obtain ⟨tu, htu⟩ := Nat.Partrec.Code.evaln_complete.mp hvu
        obtain ⟨vv, hvv⟩ := Part.dom_iff_mem.mp ((hc_up (t.2.1, t.2.2.2)).mp hv)
        obtain ⟨tv, htv⟩ := Nat.Partrec.Code.evaln_complete.mp hvv
        let tmax := max t_tl (max tu tv)
        refine ⟨tmax, fun s hs_mem ↦ ?_⟩
        rcases List.mem_cons.mp hs_mem with rfl | hs_tl
        · exact ⟨Option.isSome_iff_exists.mpr
              ⟨vu, Nat.Partrec.Code.evaln_mono ((le_max_left tu tv).trans (le_max_right _ _)) htu⟩,
            Option.isSome_iff_exists.mpr
              ⟨vv, Nat.Partrec.Code.evaln_mono ((le_max_right tu tv).trans (le_max_right _ _)) htv⟩⟩
        · obtain ⟨h1, h2⟩ := htl s hs_tl
          obtain ⟨w1, hw1⟩ := Option.isSome_iff_exists.mp h1
          obtain ⟨w2, hw2⟩ := Option.isSome_iff_exists.mp h2
          exact ⟨Option.isSome_iff_exists.mpr
              ⟨w1, Nat.Partrec.Code.evaln_mono (le_max_left _ _) hw1⟩,
            Option.isSome_iff_exists.mpr
              ⟨w2, Nat.Partrec.Code.evaln_mono (le_max_left _ _) hw2⟩⟩
    obtain ⟨t_all, ht_all⟩ := hex_t_all
    let t_step := max t₀ t_all
    refine ⟨(t_step, coeffs, N, terms), Or.inr ⟨hr_lt0, hsup_prod_le, ?_, ?_⟩⟩
    · exact Option.isSome_iff_exists.mpr
        ⟨v₀, Nat.Partrec.Code.evaln_mono (le_max_left _ _) ht₀⟩
    · intro t ht
      obtain ⟨hU, hV, -, -⟩ := hterms_spec t ht
      obtain ⟨h1, h2⟩ := ht_all t ht
      obtain ⟨w1, hw1⟩ := Option.isSome_iff_exists.mp h1
      obtain ⟨w2, hw2⟩ := Option.isSome_iff_exists.mp h2
      exact ⟨hU, hV,
        Option.isSome_iff_exists.mpr ⟨w1, Nat.Partrec.Code.evaln_mono (le_max_right _ _) hw1⟩,
        Option.isSome_iff_exists.mpr ⟨w2, Nat.Partrec.Code.evaln_mono (le_max_right _ _) hw2⟩⟩

/-- Transport `IsComputablePresentation` along an isometric `⋆`-isomorphism that intertwines
presentations on generators. -/
theorem isComputablePresentation_of_starAlgEquiv {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    {PA : Presentation A} {PB : Presentation B} (e : A ≃⋆ₐ[ℂ] B)
    (hgen : ∀ n : ℕ, e (PA.gen n) = PB.gen n)
    (hPA : IsComputablePresentation PA) : IsComputablePresentation PB := by
  obtain ⟨approx, hcomp, hspec⟩ := hPA
  refine ⟨approx, hcomp, fun p k ↦ ?_⟩
  have heval : e (p.eval PA.gen) = p.eval PB.gen := by
    change e.toStarAlgHom (p.eval PA.gen) = p.eval PB.gen
    rw [RatStarPoly.map_eval]
    congr 1; funext n; exact hgen n
  have hnorm : ‖p.eval PB.gen‖ = ‖p.eval PA.gen‖ := by
    rw [← heval]
    exact StarAlgEquiv.norm_map e (p.eval PA.gen)
  rw [hnorm]
  exact hspec p k

/-- Standard finitely c.e. presentation of the Cuntz algebra `𝒪_n` (`n` generators, `n² + 1`
relations `s_i* s_j - δ_{ij} 1 = 0` and `∑_i s_i s_i* - 1 = 0`, generator bounds `1`). -/
def cuntzFiniteCEPresentation (n : ℕ) : FiniteCEPresentation n (n * n + 1) where
  rels idx :=
    if h : idx.val < n * n then
      let i : Fin n := ⟨idx.val / n, Nat.div_lt_of_lt_mul (by linarith)⟩
      let j : Fin n := ⟨idx.val % n, Nat.mod_lt _ (by
        by_contra hn0; push Not at hn0
        have : n = 0 := Nat.le_zero.mp hn0
        subst this; simp at h)⟩
      RatStarPoly.sub (RatStarPoly.mul (RatStarPoly.starVar i) (RatStarPoly.var j))
        (if i = j then RatStarPoly.one (Fin n) else RatStarPoly.zero (Fin n))
    else
      RatStarPoly.sub
        ((List.finRange n).foldr (fun i acc ↦
          RatStarPoly.add (RatStarPoly.mul (RatStarPoly.var i) (RatStarPoly.starVar i)) acc) [])
        (RatStarPoly.one (Fin n))
  bounds _ := ⟨1, 0⟩

@[simp] theorem cuntzFiniteCEPresentation_bounds (n : ℕ) (k : Fin n) :
    (cuntzFiniteCEPresentation n).bounds k = ⟨1, 0⟩ := by unfold cuntzFiniteCEPresentation; rfl

theorem cuntzFiniteCEPresentation_rels_lt {n : ℕ} (idx : Fin (n * n + 1)) (h : idx.val < n * n) :
    (cuntzFiniteCEPresentation n).rels idx =
      let i : Fin n := ⟨idx.val / n, Nat.div_lt_of_lt_mul (by linarith)⟩
      let j : Fin n := ⟨idx.val % n, Nat.mod_lt _ (by
        by_contra hn0; push Not at hn0
        have : n = 0 := Nat.le_zero.mp hn0; subst this; simp at h)⟩
      RatStarPoly.sub (RatStarPoly.mul (RatStarPoly.starVar i) (RatStarPoly.var j))
        (if i = j then RatStarPoly.one (Fin n) else RatStarPoly.zero (Fin n)) := by
  unfold cuntzFiniteCEPresentation; exact dite_eq_left h

theorem cuntzFiniteCEPresentation_rels_not_lt {n : ℕ} (idx : Fin (n * n + 1))
    (h : ¬ idx.val < n * n) :
    (cuntzFiniteCEPresentation n).rels idx =
      RatStarPoly.sub
        ((List.finRange n).foldr (fun i acc ↦
          RatStarPoly.add (RatStarPoly.mul (RatStarPoly.var i) (RatStarPoly.starVar i)) acc) [])
        (RatStarPoly.one (Fin n)) := by
  unfold cuntzFiniteCEPresentation; exact dite_eq_right h

/-- Canonical `⋆`-isomorphism between `(cuntzFiniteCEPresentation n).Algebra` and
`PaperLib.CStarAlgebra.CuntzAlgebra n`. -/
noncomputable def equivCuntzAlgebra (n : ℕ) :
    (cuntzFiniteCEPresentation n).Algebra ≃⋆ₐ[ℂ] CuntzAlgebra n := by
  let P := cuntzFiniteCEPresentation n
  have hsum_fold : ∀ {B : Type} [CStarAlgebra B] (s : Fin n → B),
      ((List.finRange n).foldr (fun i acc ↦
        RatStarPoly.add (RatStarPoly.mul (RatStarPoly.var i) (RatStarPoly.starVar i)) acc) []).eval
        s = ∑ i : Fin n, s i * star (s i) := by
    intro B _ s
    rw [← List.sum_ofFn]
    have hfn : List.ofFn (fun i : Fin n ↦ s i * star (s i)) =
        (List.finRange n).map (fun i ↦ s i * star (s i)) := by
      apply List.ext_getElem <;> simp
    rw [hfn]
    generalize List.finRange n = L
    induction L with
    | nil => simp
    | cons i tl ih => simp [ih]
  let toCuntz : P.Algebra →⋆ₐ[ℂ] CuntzAlgebra n :=
    P.lift (CuntzAlgebra.gen n)
      (fun i ↦ by
        rw [cuntzFiniteCEPresentation_bounds]
        simpa using CuntzAlgebra.norm_wordIso_le_one [i])
      (fun idx ↦ by
        by_cases h : idx.val < n * n
        · rw [cuntzFiniteCEPresentation_rels_lt idx h]
          simp only [RatStarPoly.eval_sub, RatStarPoly.eval_mul, RatStarPoly.eval_starVar,
            RatStarPoly.eval_var, CuntzAlgebra.star_gen_mul_gen]
          by_cases hij : idx.val / n = idx.val % n <;> simp [Fin.ext_iff, hij]
        · rw [cuntzFiniteCEPresentation_rels_not_lt idx h, RatStarPoly.eval_sub, hsum_fold,
            RatStarPoly.eval_one, CuntzAlgebra.sum_gen_mul_star_gen, sub_self])
  let fromCuntz : CuntzAlgebra n →⋆ₐ[ℂ] P.Algebra :=
    CuntzAlgebra.lift P.gen
      (fun i j ↦ by
        have hn_pos : 0 < n := i.pos
        have hlt : i.val * n + j.val < n * n := by
          have hi := i.isLt
          have hj := j.isLt
          nlinarith
        let idx : Fin (n * n + 1) := ⟨i.val * n + j.val, Nat.lt_succ_of_lt hlt⟩
        have hrel := P.eval_rels_gen idx
        rw [cuntzFiniteCEPresentation_rels_lt idx hlt] at hrel
        dsimp [idx] at hrel
        have hdiv : (i.val * n + j.val) / n = i.val := by
          rw [Nat.mul_comm i.val n, Nat.mul_add_div hn_pos, Nat.div_eq_zero_iff.mpr (Or.inr j.isLt),
            add_zero]
        have hmod : (i.val * n + j.val) % n = j.val := by
          rw [Nat.mul_comm i.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
        have hi_lt : (i.val * n + j.val) / n < n := hdiv.symm ▸ i.isLt
        have hj_lt : (i.val * n + j.val) % n < n := hmod.symm ▸ j.isLt
        have hi_eq : (⟨(i.val * n + j.val) / n, hi_lt⟩ : Fin n) = i := Fin.ext hdiv
        have hj_eq : (⟨(i.val * n + j.val) % n, hj_lt⟩ : Fin n) = j := Fin.ext hmod
        rw [hi_eq, hj_eq] at hrel
        simp only [RatStarPoly.eval_sub, RatStarPoly.eval_mul, RatStarPoly.eval_starVar,
          RatStarPoly.eval_var] at hrel
        by_cases hij : i = j
        · rw [ite_eq_left hij, RatStarPoly.eval_one] at hrel
          rw [ite_eq_left hij]
          exact sub_eq_zero.mp hrel
        · rw [ite_eq_right hij, RatStarPoly.eval_zero, sub_zero] at hrel
          rw [ite_eq_right hij]
          exact hrel)
      (by
        let idx : Fin (n * n + 1) := ⟨n * n, Nat.lt_succ_self _⟩
        have hrel := P.eval_rels_gen idx
        rw [cuntzFiniteCEPresentation_rels_not_lt idx (lt_irrefl _), RatStarPoly.eval_sub,
          hsum_fold, RatStarPoly.eval_one] at hrel
        exact sub_eq_zero.mp hrel)
  have hleft : fromCuntz.comp toCuntz = StarAlgHom.id ℂ P.Algebra := by
    apply UniversalCStarAlgebra.hom_ext
    intro i; change fromCuntz (toCuntz (P.gen i)) = P.gen i
    simp [toCuntz, fromCuntz]
  have hright : toCuntz.comp fromCuntz = StarAlgHom.id ℂ (CuntzAlgebra n) := by
    apply UniversalCStarAlgebra.hom_ext
    intro i; change toCuntz (fromCuntz (CuntzAlgebra.gen n i)) = CuntzAlgebra.gen n i
    simp [toCuntz, fromCuntz]
  exact
    { toCuntz with
      invFun := fromCuntz
      left_inv := fun a ↦ DFunLike.congr_fun hleft a
      right_inv := fun b ↦ DFunLike.congr_fun hright b
      map_smul' := map_smul toCuntz }

@[simp] theorem equivCuntzAlgebra_gen (n : ℕ) (i : Fin n) :
    equivCuntzAlgebra n ((cuntzFiniteCEPresentation n).gen i) = CuntzAlgebra.gen n i := by
  unfold equivCuntzAlgebra; exact (cuntzFiniteCEPresentation n).lift_gen _ _ _ i

/-- Standard `Presentation` of `CuntzAlgebra n` (`main.tex:255, 263`). -/
noncomputable def cuntzStandardPresentation (n : ℕ) : Presentation (CuntzAlgebra n) where
  gen m := if h : m < n then CuntzAlgebra.gen n ⟨m, h⟩ else 0
  denseRange_eval := by
    intro x
    rw [Metric.mem_closure_iff]
    intro ε hε
    let e := equivCuntzAlgebra n
    obtain ⟨_, ⟨p, rfl⟩, hp⟩ := Metric.mem_closure_iff.mp
      ((cuntzFiniteCEPresentation n).toPresentation.denseRange_eval (e.symm x)) ε hε
    rw [(cuntzFiniteCEPresentation n).toPresentation_gen] at hp
    refine ⟨p.eval (fun m ↦ if h : m < n then CuntzAlgebra.gen n ⟨m, h⟩ else 0), ⟨p, rfl⟩, ?_⟩
    have heval : e (p.eval (cuntzFiniteCEPresentation n).natGen) =
        p.eval (fun m ↦ if h : m < n then CuntzAlgebra.gen n ⟨m, h⟩ else 0) := by
      change e.toStarAlgHom (p.eval (cuntzFiniteCEPresentation n).natGen) = _
      rw [RatStarPoly.map_eval]
      congr 1; funext m
      by_cases hm : m < n
      · simp [e, hm]
      · simp [hm]
    rw [dist_eq_norm, ← heval]
    have hxe : x = e (e.symm x) := (e.apply_symm_apply x).symm
    conv_lhs => rw [hxe]
    rw [← map_sub, StarAlgEquiv.norm_map]
    simpa [dist_eq_norm] using hp

@[simp] theorem cuntzStandardPresentation_gen_lt (n : ℕ) {m : ℕ} (h : m < n) :
    (cuntzStandardPresentation n).gen m = CuntzAlgebra.gen n ⟨m, h⟩ := by
  unfold cuntzStandardPresentation; exact dite_eq_left h

@[simp] theorem cuntzStandardPresentation_gen_not_lt (n : ℕ) {m : ℕ} (h : ¬ m < n) :
    (cuntzStandardPresentation n).gen m = 0 := by
  unfold cuntzStandardPresentation; exact dite_eq_right h

/-- The canonical isomorphism `equivCuntzAlgebra n` between `(cuntzFiniteCEPresentation n).Algebra`
and `CuntzAlgebra n` is a computable isomorphism between their standard presentations. -/
theorem isComputableIso_equivCuntzAlgebra (n : ℕ) :
    IsComputableIso (cuntzFiniteCEPresentation n).toPresentation
      (cuntzStandardPresentation n) (equivCuntzAlgebra n) := by
  refine ⟨fun p _ ↦ p, _root_.Computable.fst.to₂, fun p k ↦ ?_⟩
  have heval :
      (equivCuntzAlgebra n).toStarAlgHom
        (p.eval (cuntzFiniteCEPresentation n).toPresentation.gen) =
        p.eval (cuntzStandardPresentation n).gen := by
    rw [RatStarPoly.map_eval]
    congr 1
    funext m
    by_cases hm : m < n <;> simp [hm]
  rw [heval, sub_self, norm_zero]
  positivity

/-- Every finitely c.e. presentation `P` whose algebra `P.Algebra` is simple is computable
(`main.tex:259–263`). -/
theorem FiniteCEPresentation.isComputablePresentation_of_isSimpleCStarAlgebra {l m : ℕ}
    (P : FiniteCEPresentation l m) (hsimple : IsSimpleCStarAlgebra P.Algebra) :
    IsComputablePresentation P.toPresentation := by
  let e := P.equivCEAlgebra
  have hsimple_CE : IsSimpleCStarAlgebra P.toCEPresentation.Algebra := by
    rw [isSimpleCStarAlgebra_iff_isSimpleRing] at hsimple ⊢
    exact IsSimpleRing.of_ringEquiv e.toRingEquiv hsimple
  have hcomp_CE :=
    Papers.arxiv_2303_02301.isComputablePresentation_of_isSimpleCStarAlgebra P.toCEPresentation
      hsimple_CE
  refine isComputablePresentation_of_starAlgEquiv e.symm (fun n ↦ ?_) hcomp_CE
  simp [e]

/-- Consequence of Fact 1 (`main.tex:263`): the standard presentation of the Cuntz algebra `𝒪_2`
is computable (`IsComputablePresentation (cuntzStandardPresentation 2)`). -/
theorem isComputablePresentation_cuntzAlgebra_two :
    IsComputablePresentation (cuntzStandardPresentation 2) := by
  let P := cuntzFiniteCEPresentation 2
  let e := equivCuntzAlgebra 2
  have hsimple_O2 : IsSimpleCStarAlgebra (CuntzAlgebra 2) :=
    CuntzAlgebra.isSimpleCStarAlgebra (by decide)
  have hsimple_P : IsSimpleCStarAlgebra P.Algebra := by
    rw [isSimpleCStarAlgebra_iff_isSimpleRing] at hsimple_O2 ⊢
    exact IsSimpleRing.of_ringEquiv e.symm.toRingEquiv hsimple_O2
  have hcomp_P := P.isComputablePresentation_of_isSimpleCStarAlgebra hsimple_P
  refine isComputablePresentation_of_starAlgEquiv e (fun m ↦ ?_) hcomp_P
  by_cases hm : m < 2 <;> simp [P, e, hm]

end Fact1SimpleComputable

end Papers.arxiv_2303_02301
